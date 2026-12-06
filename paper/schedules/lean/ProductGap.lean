import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Curveball: the product kernel of a forced split (Lemma 3, spectral half; Theorem 5 mechanism)

Paper (Exact time changes for Curveball shuffles): after Lemma 3,
`P_d = (1-α-β) Id + α (P_U ⊗ Id) + β (Id ⊗ P_B)`; Theorem 5 uses that the spectral gap of this operator is
`min (α g_U, β g_B)` and that its eigenvalues are `1 - α(1-s) - β(1-s')`.

Trust boundary.  `P_U`, `P_B` are ARBITRARY real square matrices `QU`, `QB` with: symmetric, row sums `1`,
positive semidefinite `1 - Q` (all three hold for the Curveball kernels: each pair update is a symmetric
orthogonal projection, see paper Section 1; they are HYPOTHESES here, not proved from graphs).  The "gap" is
the variational (Poincaré) one: the largest `γ` with `γ ‖f‖² ≤ ⟨f,(1-Q)f⟩` on mean-zero `f`.  For a symmetric
matrix this equals `1 - λ₂` (second largest eigenvalue, 1 simple), which is the paper's spectral gap, by the
spectral theorem; that equivalence is NOT formalised.  The identity `P_d = ...` itself is Lemma 3 (not modelled
here; see the first part of `CurveballTheorem1.lean` for the graph-level definitions).

Declarations: `prodK_eq_kron` (the explicit kernel is the Kronecker expression), `energy_prod`,
`poinc_prod` (gap >= min), `isGap_prod` (gap = min, both bounds), `prod_eigen` (eigenvalue rule).
Round 2 added the section `composition` at the end (closure of the three properties, normalised gaps,
list recursion for Corollary 6); its docstring states what is and is not modelled.
-/

open Matrix BigOperators Finset Kronecker

namespace CurveballLean

section prod
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Dirichlet form `⟨f,(I-Q)f⟩`. -/
def energy {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ :=
  f ⬝ᵥ ((1 - Q) *ᵥ f)

/-- Poincaré inequality with constant `γ` on mean-zero functions. -/
def Poinc {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  ∀ f : ι → ℝ, ∑ i, f i = 0 → γ * (f ⬝ᵥ f) ≤ energy Q f

/-- `γ` is exactly the variational spectral gap: the Poincaré inequality holds and is attained. -/
def IsGap {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  Poinc Q γ ∧ ∃ f : ι → ℝ, ∑ i, f i = 0 ∧ f ≠ 0 ∧ energy Q f = γ * (f ⬝ᵥ f)

/-- the kernel `(1-a-b) Id + a (QU ⊗ Id) + b (Id ⊗ QB)` of Lemma 3 -/
def prodK (a b : ℝ) (QU : Matrix ι ι ℝ) (QB : Matrix κ κ ℝ) : Matrix (ι × κ) (ι × κ) ℝ :=
  Matrix.of fun p q => (1 - a - b) * (if p = q then 1 else 0) + a * QU p.1 q.1 * (if p.2 = q.2 then 1 else 0)
    + b * (if p.1 = q.1 then 1 else 0) * QB p.2 q.2

/-- the explicit kernel is the Kronecker expression of the paper -/
theorem prodK_eq_kron (a b : ℝ) (QU : Matrix ι ι ℝ) (QB : Matrix κ κ ℝ) :
    prodK a b QU QB = (1 - a - b) • (1 : Matrix (ι × κ) (ι × κ) ℝ) + a • (QU ⊗ₖ (1 : Matrix κ κ ℝ))
      + b • ((1 : Matrix ι ι ℝ) ⊗ₖ QB) := by
  ext ⟨x, y⟩ ⟨x', y'⟩
  simp only [prodK, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, kronecker_apply,
    smul_eq_mul, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2]

theorem sub_prodK_apply (a b : ℝ) (QU : Matrix ι ι ℝ) (QB : Matrix κ κ ℝ) (p q : ι × κ) :
    (1 - prodK a b QU QB) p q = a * ((1 - QU) p.1 q.1) * (if p.2 = q.2 then 1 else 0)
      + b * (if p.1 = q.1 then 1 else 0) * ((1 - QB) p.2 q.2) := by
  obtain ⟨x, y⟩ := p
  obtain ⟨x', y'⟩ := q
  simp only [prodK, Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Prod.mk.injEq]
  by_cases h1 : x = x' <;> by_cases h2 : y = y' <;> simp [h1, h2] <;> ring

theorem mulVec_prod (a b : ℝ) (QU : Matrix ι ι ℝ) (QB : Matrix κ κ ℝ) (f : ι × κ → ℝ) (x : ι) (y : κ) :
    ((1 - prodK a b QU QB) *ᵥ f) (x, y) =
      a * ((1 - QU) *ᵥ (fun x' => f (x', y))) x + b * ((1 - QB) *ᵥ (fun y' => f (x, y'))) y := by
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  simp only [sub_prodK_apply, add_mul, Finset.sum_add_distrib]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_eq_single y]
    · simp [mul_assoc]
    · intro y' _ hne; simp [Ne.symm hne]
    · simp
  · simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    rw [Finset.sum_eq_single x]
    · refine Finset.sum_congr rfl fun y' _ => ?_
      simp [mul_assoc]
    · intro x' _ hne; simp [Ne.symm hne]
    · simp

/-- energy of the product kernel splits along the two coordinates -/
theorem energy_prod (a b : ℝ) (QU : Matrix ι ι ℝ) (QB : Matrix κ κ ℝ) (f : ι × κ → ℝ) :
    energy (prodK a b QU QB) f =
      a * ∑ y, energy QU (fun x => f (x, y)) + b * ∑ x, energy QB (fun y => f (x, y)) := by
  unfold energy
  simp only [dotProduct, Fintype.sum_prod_type, mulVec_prod, mul_add, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

end prod

section lemmas
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem bil_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u v : ι → ℝ) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hA, dotProduct_comm]

theorem sub_symm {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) : (1 - Q)ᵀ = 1 - Q := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, hQ]

/-- a constant shift does not change the energy (rows of `Q` sum to `1`, `Q` symmetric) -/
theorem energy_shift {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (h1 : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (g : ι → ℝ) (c : ℝ) : energy Q (fun x => g x + c) = energy Q g := by
  have hA1 : (1 - Q) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1]; simp
  have hc : (1 - Q) *ᵥ (fun _ : ι => c) = 0 := by
    have : (fun _ : ι => c) = c • (fun _ : ι => (1 : ℝ)) := by ext; simp
    rw [this, Matrix.mulVec_smul, hA1]; simp
  have e1 : (fun x => g x + c) = g + (fun _ => c) := rfl
  unfold energy
  rw [e1, Matrix.mulVec_add, hc, add_zero, add_dotProduct]
  have : (fun _ : ι => c) ⬝ᵥ ((1 - Q) *ᵥ g) = 0 := by
    rw [bil_symm (sub_symm hQ), hc]; simp
  rw [this, add_zero]

theorem energy_const {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (h1 : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (c : ℝ) :
    energy Q (fun _ => c) = 0 := by
  have := energy_shift hQ h1 (fun _ => 0) c
  simp only [zero_add] at this
  rw [this]; simp [energy]

/-- Jensen for a positive semidefinite form: `n · q(m) ≤ Σ_y q(g_y)` when `Σ_y g_y = n · m`. -/
theorem jensen {Q : Matrix ι ι ℝ} (hQ : Qᵀ = Q) (hpsd : ∀ g, 0 ≤ energy Q g) (g : κ → ι → ℝ) (m : ι → ℝ)
    (hm : ∀ x, ∑ y, g y x = (Fintype.card κ : ℝ) * m x) :
    (Fintype.card κ : ℝ) * energy Q m ≤ ∑ y, energy Q (g y) := by
  have hs := sub_symm hQ
  have key : ∀ y, energy Q (g y - m) = energy Q (g y) - 2 * (m ⬝ᵥ (1 - Q) *ᵥ g y) + energy Q m := by
    intro y
    unfold energy
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [bil_symm hs (g y) m]
    ring
  have hsum : ∑ y, (m ⬝ᵥ (1 - Q) *ᵥ g y) = (Fintype.card κ : ℝ) * energy Q m := by
    have hg : (∑ y, g y) = (Fintype.card κ : ℝ) • m := by
      ext x
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hm x
    rw [← dotProduct_sum, ← Matrix.mulVec_sum, hg, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul]
    rfl
  have h0 : 0 ≤ ∑ y, energy Q (g y - m) := Finset.sum_nonneg fun y _ => hpsd _
  simp only [key, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum] at h0
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h0
  linarith

end lemmas

section main
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

theorem dot_self_nonneg' {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

/-- **Lemma 3 / Theorem 5, spectral half, lower bound**: the Poincaré constant of the product kernel is at least
`min (a γ_U, b γ_B)`. -/
theorem poinc_prod [Nonempty κ] {a b gU gB : ℝ} {QU : Matrix ι ι ℝ} {QB : Matrix κ κ ℝ}
    (hU : QUᵀ = QU) (hU1 : QU *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hUpsd : ∀ g, 0 ≤ energy QU g)
    (hB : QBᵀ = QB) (hB1 : QB *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (pU : Poinc QU gU) (pB : Poinc QB gB) :
    Poinc (prodK a b QU QB) (min (a * gU) (b * gB)) := by
  intro f hf
  set n : ℝ := (Fintype.card κ : ℝ) with hn
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set m : ι → ℝ := fun x => (∑ y, f (x, y)) / n with hm
  set r : ι → κ → ℝ := fun x y => f (x, y) - m x with hr
  have hmsum : ∑ x, m x = 0 := by
    simp only [hm, div_eq_mul_inv, ← Finset.sum_mul]
    rw [← Fintype.sum_prod_type (f := f), hf, zero_mul]
  have hrsum : ∀ x, ∑ y, r x y = 0 := by
    intro x
    simp only [hr, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hm]
    rw [← hn]; field_simp; ring
  have hmy : ∀ x, ∑ y, (fun y x => f (x, y)) y x = n * m x := by
    intro x
    simp only [hm]; field_simp
  have jj := jensen hU hUpsd (fun y x => f (x, y)) m (fun x => hmy x)
  have bterm : ∀ x, gB * (r x ⬝ᵥ r x) ≤ energy QB (fun y => f (x, y)) := by
    intro x
    have : (fun y => f (x, y)) = fun y => r x y + m x := by ext y; simp [hr]
    rw [this, energy_shift hB hB1]
    exact pB (r x) (hrsum x)
  have uterm : gU * (m ⬝ᵥ m) ≤ energy QU m := pU m hmsum
  have hff : f ⬝ᵥ f = n * (m ⬝ᵥ m) + ∑ x, r x ⬝ᵥ r x := by
    have h1 : ∀ x, ∑ y, f (x, y) * f (x, y) = n * (m x * m x) + r x ⬝ᵥ r x := by
      intro x
      have : ∀ y, f (x, y) * f (x, y) = r x y * r x y + 2 * m x * r x y + m x * m x := by
        intro y; simp only [hr]; ring
      simp only [this, Finset.sum_add_distrib, ← Finset.mul_sum, hrsum x, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, dotProduct]
      rw [← hn]; ring
    simp only [dotProduct, Fintype.sum_prod_type, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [energy_prod, hff]
  have hmm : 0 ≤ m ⬝ᵥ m := dot_self_nonneg' m
  have hrr : 0 ≤ ∑ x, r x ⬝ᵥ r x := Finset.sum_nonneg fun x _ => dot_self_nonneg' _
  have h1 : a * (n * (gU * (m ⬝ᵥ m))) ≤ a * ∑ y, energy QU (fun x => f (x, y)) := by
    apply mul_le_mul_of_nonneg_left _ ha
    calc n * (gU * (m ⬝ᵥ m)) ≤ n * energy QU m := mul_le_mul_of_nonneg_left uterm hnpos.le
      _ ≤ _ := jj
  have h2 : b * (gB * ∑ x, r x ⬝ᵥ r x) ≤ b * ∑ x, energy QB (fun y => f (x, y)) := by
    apply mul_le_mul_of_nonneg_left _ hb
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => bterm x
  have h3 : min (a * gU) (b * gB) * (n * (m ⬝ᵥ m)) ≤ a * (n * (gU * (m ⬝ᵥ m))) := by
    have := mul_le_mul_of_nonneg_right (min_le_left (a * gU) (b * gB)) (mul_nonneg hnpos.le hmm)
    nlinarith [this]
  have h4 : min (a * gU) (b * gB) * (∑ x, r x ⬝ᵥ r x) ≤ b * (gB * ∑ x, r x ⬝ᵥ r x) := by
    have := mul_le_mul_of_nonneg_right (min_le_right (a * gU) (b * gB)) hrr
    nlinarith [this]
  nlinarith [h1, h2, h3, h4]

theorem energy_prod_left {a b : ℝ} {QU : Matrix ι ι ℝ} {QB : Matrix κ κ ℝ} (hB : QBᵀ = QB)
    (hB1 : QB *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (u : ι → ℝ) :
    energy (prodK a b QU QB) (fun p => u p.1) = a * ((Fintype.card κ : ℝ) * energy QU u) := by
  rw [energy_prod]
  simp [energy_const hB hB1]

theorem energy_prod_right {a b : ℝ} {QU : Matrix ι ι ℝ} {QB : Matrix κ κ ℝ} (hU : QUᵀ = QU)
    (hU1 : QU *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (v : κ → ℝ) :
    energy (prodK a b QU QB) (fun p => v p.2) = b * ((Fintype.card ι : ℝ) * energy QB v) := by
  rw [energy_prod]
  simp [energy_const hU hU1]

theorem dot_prod_left (u : ι → ℝ) : (fun p : ι × κ => u p.1) ⬝ᵥ (fun p : ι × κ => u p.1) =
    (Fintype.card κ : ℝ) * (u ⬝ᵥ u) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.mul_sum]

theorem dot_prod_right (v : κ → ℝ) : (fun p : ι × κ => v p.2) ⬝ᵥ (fun p : ι × κ => v p.2) =
    (Fintype.card ι : ℝ) * (v ⬝ᵥ v) := by
  simp only [dotProduct, Fintype.sum_prod_type, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

/-- **Lemma 3 / Theorem 5, spectral half**: the variational gap of the product kernel is exactly
`min (a γ_U, b γ_B)` (both inequalities). -/
theorem isGap_prod [Nonempty ι] [Nonempty κ] {a b gU gB : ℝ} {QU : Matrix ι ι ℝ} {QB : Matrix κ κ ℝ}
    (hU : QUᵀ = QU) (hU1 : QU *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (hUpsd : ∀ g, 0 ≤ energy QU g)
    (hB : QBᵀ = QB) (hB1 : QB *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (gapU : IsGap QU gU) (gapB : IsGap QB gB) :
    IsGap (prodK a b QU QB) (min (a * gU) (b * gB)) := by
  refine ⟨poinc_prod hU hU1 hUpsd hB hB1 ha hb gapU.1 gapB.1, ?_⟩
  rcases le_total (a * gU) (b * gB) with h | h
  · obtain ⟨_, u, hu0, hune, hue⟩ := gapU
    refine ⟨fun p => u p.1, ?_, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [← Finset.mul_sum, hu0, mul_zero]
    · intro h0
      apply hune
      ext x
      obtain ⟨y⟩ := ‹Nonempty κ›
      have := congrFun h0 (x, y)
      simpa using this
    · rw [energy_prod_left hB hB1, dot_prod_left, hue, min_eq_left h]; ring
  · obtain ⟨_, v, hv0, hvne, hve⟩ := gapB
    refine ⟨fun p => v p.2, ?_, ?_, ?_⟩
    · rw [Fintype.sum_prod_type]
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hv0, mul_zero, Finset.sum_const_zero]
    · intro h0
      apply hvne
      ext y
      obtain ⟨x⟩ := ‹Nonempty ι›
      have := congrFun h0 (x, y)
      simpa using this
    · rw [energy_prod_right hU hU1, dot_prod_right, hve, min_eq_right h]; ring

/-- eigenvalue rule for the product kernel: `P (v ⊗ w) = (1 - a(1-s) - b(1-s')) (v ⊗ w)`. -/
theorem prod_eigen {a b s s' : ℝ} {QU : Matrix ι ι ℝ} {QB : Matrix κ κ ℝ} {v : ι → ℝ} {w : κ → ℝ}
    (hv : QU *ᵥ v = s • v) (hw : QB *ᵥ w = s' • w) :
    (prodK a b QU QB) *ᵥ (fun p => v p.1 * w p.2) =
      (1 - a * (1 - s) - b * (1 - s')) • (fun p => v p.1 * w p.2) := by
  ext ⟨x, y⟩
  have h := mulVec_prod a b QU QB (fun p => v p.1 * w p.2) x y
  have e : (prodK a b QU QB) *ᵥ (fun p => v p.1 * w p.2) =
      (fun p => v p.1 * w p.2) - (1 - prodK a b QU QB) *ᵥ (fun p => v p.1 * w p.2) := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  rw [e, Pi.sub_apply, h]
  have e1 : (fun x' => v x' * w y) = w y • v := by ext; simp [mul_comm]
  have e2 : (fun y' => v x * w y') = v x • w := by ext; simp
  rw [e1, e2, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.sub_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.one_mulVec, hv, hw]
  simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

end main


section composition
/-! ### Round 2: the composition step of Corollary 6 / Theorem 5 (abstract recursion)

`Good Q` collects the three properties of a Curveball kernel used above (symmetric, row sums `1`, `1 - Q` positive
semidefinite).  `NG n G` says: some finite nonempty state space carries a kernel with `Good` whose variational gap is
`G / C(n,2)` (the NORMALISED gap `G = C(n,2) · gap`; `n` is only a label, the number of vertices of the graph piece).
Closure lemmas: a split `U ⊔ B` (`ng_split`, `n = n_U + n_B`, both `≥ 2`) has normalised gap `min G_U G_B`; adding a
forced vertex (`ng_forced`, Theorem 1) leaves the normalised gap unchanged.  `ng_chain` iterates the split over a
list of blocks, `cor6_abstract` adds forced vertices, `minG_*` say the result is the minimum over the blocks and
`minG_eq_two_iff` is the arithmetic of "gap `2/C(n,2)` iff some block has normalised gap 2".  For a block of `t+2`
vertices with gap `1/(t+1)` (Lemma 4, imported) the normalised gap is `(t+2)/2` (`ng_block`), i.e. the gap
`(t+2)/(n(n-1))` of Corollary 6.
NOT modelled: that the graph kernels ARE the `prodK` / `lazyK` combinations (Lemma 3 and Theorem 1 at graph level;
Theorem 1 is `CurveballTheorem1.lean`), the number of realizations `∏ C(t_b,p_b)`, and Lemma 4 itself. -/

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- the three properties of a block kernel -/
def Good {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : Matrix ι ι ℝ) : Prop :=
  Qᵀ = Q ∧ Q *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) ∧ ∀ g, 0 ≤ energy Q g

theorem good_prodK {a b : ℝ} {QU : Matrix ι ι ℝ} {QB : Matrix κ κ ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hU : Good QU) (hB : Good QB) : Good (prodK a b QU QB) := by
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨x, y⟩ ⟨x', y'⟩
    have h1 := congrFun (congrFun hU.1 x) x'
    have h2 := congrFun (congrFun hB.1 y) y'
    simp only [Matrix.transpose_apply] at h1 h2 ⊢
    simp only [prodK, Matrix.of_apply, Prod.mk.injEq]
    rw [h1, h2]
    by_cases hx : x = x' <;> by_cases hy : y = y' <;> simp [hx, hy, eq_comm]
  · have hz : ∀ (Q : Matrix ι ι ℝ), Q *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
        (1 - Q) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      intro Q h
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, h]; simp
    have hzB : ∀ (Q : Matrix κ κ ℝ), Q *ᵥ (fun _ => (1 : ℝ)) = (fun _ => 1) →
        (1 - Q) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
      intro Q h
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, h]; simp
    ext ⟨x, y⟩
    have h := mulVec_prod a b QU QB (fun _ => (1 : ℝ)) x y
    have e : (prodK a b QU QB) *ᵥ (fun _ : ι × κ => (1 : ℝ)) =
        (fun _ => (1 : ℝ)) - (1 - prodK a b QU QB) *ᵥ (fun _ : ι × κ => (1 : ℝ)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [e, Pi.sub_apply, h]
    have z1 := congrFun (hz QU hU.2.1) x
    have z2 := congrFun (hzB QB hB.2.1) y
    simp only [Pi.zero_apply] at z1 z2
    simp [z1, z2]
  · intro f
    rw [energy_prod]
    have h1 := Finset.sum_nonneg (fun y (_ : y ∈ (Finset.univ : Finset κ)) => hU.2.2 (fun x => f (x, y)))
    have h2 := Finset.sum_nonneg (fun x (_ : x ∈ (Finset.univ : Finset ι)) => hB.2.2 (fun y => f (x, y)))
    exact add_nonneg (mul_nonneg ha h1) (mul_nonneg hb h2)

/-- lazy factor `(1-a) Id + a Q` -/
def lazyK (a : ℝ) (Q : Matrix ι ι ℝ) : Matrix ι ι ℝ := (1 - a) • (1 : Matrix ι ι ℝ) + a • Q

theorem sub_lazyK (a : ℝ) (Q : Matrix ι ι ℝ) : 1 - lazyK a Q = a • (1 - Q) := by
  unfold lazyK
  ext i j
  by_cases h : i = j <;> simp [h, Matrix.one_apply] <;> ring

theorem energy_lazyK (a : ℝ) (Q : Matrix ι ι ℝ) (f : ι → ℝ) : energy (lazyK a Q) f = a * energy Q f := by
  unfold energy
  rw [sub_lazyK, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem good_lazyK {a : ℝ} (ha : 0 ≤ a) {Q : Matrix ι ι ℝ} (hQ : Good Q) : Good (lazyK a Q) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold lazyK
    rw [Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, hQ.1]
  · unfold lazyK
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hQ.2.1]
    ext i; simp
  · intro f
    rw [energy_lazyK]
    exact mul_nonneg ha (hQ.2.2 f)

theorem isGap_lazyK {a g : ℝ} (ha : 0 < a) {Q : Matrix ι ι ℝ} (h : IsGap Q g) : IsGap (lazyK a Q) (a * g) := by
  obtain ⟨hp, f, hf0, hfne, hfe⟩ := h
  refine ⟨?_, f, hf0, hfne, ?_⟩
  · intro u hu
    rw [energy_lazyK]
    have := hp u hu
    nlinarith
  · rw [energy_lazyK, hfe]; ring

/-- `NG n G`: some finite nonempty state space carries a `Good` kernel whose variational gap is `G / C(n,2)`. -/
def NG (n : ℕ) (G : ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nonempty ι) (Q : Matrix ι ι ℝ),
    Good Q ∧ IsGap Q (G / (n.choose 2 : ℝ))

theorem choose_two_pos' {n : ℕ} (h : 2 ≤ n) : (0 : ℝ) < (n.choose 2 : ℝ) := by
  exact_mod_cast Nat.choose_pos h

/-- **Lemma 3 / Theorem 5 in normalised form**: the normalised gap of a split `U ⊔ B` is the minimum of the two. -/
theorem ng_split {nU nB : ℕ} (hU2 : 2 ≤ nU) (hB2 : 2 ≤ nB) {GU GB : ℝ} (hU : NG nU GU) (hB : NG nB GB) :
    NG (nU + nB) (min GU GB) := by
  obtain ⟨ι, _, _, _, QU, hUg, hUgap⟩ := hU
  obtain ⟨κ, _, _, _, QB, hBg, hBgap⟩ := hB
  have cn := choose_two_pos' (show 2 ≤ nU + nB by omega)
  have cU := choose_two_pos' hU2
  have cB := choose_two_pos' hB2
  have ha : (0 : ℝ) ≤ (nU.choose 2 : ℝ) / ((nU + nB).choose 2 : ℝ) := by positivity
  have hb : (0 : ℝ) ≤ (nB.choose 2 : ℝ) / ((nU + nB).choose 2 : ℝ) := by positivity
  refine ⟨ι × κ, inferInstance, inferInstance, inferInstance,
    prodK ((nU.choose 2 : ℝ) / ((nU + nB).choose 2 : ℝ)) ((nB.choose 2 : ℝ) / ((nU + nB).choose 2 : ℝ)) QU QB,
    good_prodK ha hb hUg hBg, ?_⟩
  have key := isGap_prod hUg.1 hUg.2.1 hUg.2.2 hBg.1 hBg.2.1 ha hb hUgap hBgap
  have e1 : (nU.choose 2 : ℝ) / ((nU + nB).choose 2 : ℝ) * (GU / (nU.choose 2 : ℝ)) =
      GU / ((nU + nB).choose 2 : ℝ) := by field_simp
  have e2 : (nB.choose 2 : ℝ) / ((nU + nB).choose 2 : ℝ) * (GB / (nB.choose 2 : ℝ)) =
      GB / ((nU + nB).choose 2 : ℝ) := by field_simp
  rw [e1, e2, min_div_div_right cn.le] at key
  exact key

/-- **Theorem 1 in normalised form**: a forced vertex leaves the normalised gap unchanged
(`α = C(m,2)/C(m+1,2) = (m-1)/(m+1)`). -/
theorem ng_forced {m : ℕ} (hm : 2 ≤ m) {G : ℝ} (h : NG m G) : NG (m + 1) G := by
  obtain ⟨ι, _, _, _, Q, hg, hgap⟩ := h
  have cn := choose_two_pos' (show 2 ≤ m + 1 by omega)
  have cm := choose_two_pos' hm
  have ha : (0 : ℝ) < (m.choose 2 : ℝ) / ((m + 1).choose 2 : ℝ) := by positivity
  refine ⟨ι, inferInstance, inferInstance, inferInstance, lazyK ((m.choose 2 : ℝ) / ((m + 1).choose 2 : ℝ)) Q,
    good_lazyK ha.le hg, ?_⟩
  have key := isGap_lazyK ha hgap
  have e : (m.choose 2 : ℝ) / ((m + 1).choose 2 : ℝ) * (G / (m.choose 2 : ℝ)) = G / ((m + 1).choose 2 : ℝ) := by
    field_simp
  rw [e] at key
  exact key

theorem ng_forced_iter {m : ℕ} (hm : 2 ≤ m) {G : ℝ} (h : NG m G) (k : ℕ) : NG (m + k) G := by
  induction k with
  | zero => simpa using h
  | succ k ih => exact ng_forced (le_trans hm (Nat.le_add_right m k)) ih

/-- the minimum of the normalised gaps of the items `p, l₁, …` -/
def minG (p : ℕ × ℝ) (l : List (ℕ × ℝ)) : ℝ := l.foldr (fun q r => min q.2 r) p.2

/-- the total number of vertices of the items -/
def totN (p : ℕ × ℝ) (l : List (ℕ × ℝ)) : ℕ := p.1 + (l.map Prod.fst).sum

/-- iterating `ng_split` over a list of blocks (each with `n ≥ 2`) -/
theorem ng_chain (p : ℕ × ℝ) (l : List (ℕ × ℝ)) (hp : 2 ≤ p.1 ∧ NG p.1 p.2)
    (hl : ∀ q ∈ l, 2 ≤ q.1 ∧ NG q.1 q.2) : NG (totN p l) (minG p l) := by
  induction l with
  | nil => simpa [totN, minG] using hp.2
  | cons q l ih =>
    have ih' := ih (fun r hr => hl r (List.mem_cons_of_mem _ hr))
    have hq := hl q (List.mem_cons_self ..)
    have h2 : 2 ≤ totN p l := by unfold totN; have := hp.1; omega
    have := ng_split hq.1 h2 hq.2 ih'
    have e : totN p (q :: l) = q.1 + totN p l := by unfold totN; simp; ring
    rw [e]
    simpa [minG] using this

/-- **Corollary 6, abstract form**: blocks `p, l₁, …` (each with a kernel of normalised gap `G_b`, `n_b ≥ 2`)
together with `k` forced single vertices: a `Good` kernel of normalised gap `min_b G_b` on `n = Σ n_b + k`. -/
theorem cor6_abstract (p : ℕ × ℝ) (l : List (ℕ × ℝ)) (hp : 2 ≤ p.1 ∧ NG p.1 p.2)
    (hl : ∀ q ∈ l, 2 ≤ q.1 ∧ NG q.1 q.2) (k : ℕ) : NG (totN p l + k) (minG p l) := by
  refine ng_forced_iter ?_ (ng_chain p l hp hl) k
  unfold totN; have := hp.1; omega

theorem minG_le_head (p : ℕ × ℝ) (l : List (ℕ × ℝ)) : minG p l ≤ p.2 := by
  induction l with
  | nil => simp [minG]
  | cons q l ih => simp only [minG, List.foldr_cons] at ih ⊢; exact (min_le_right _ _).trans ih

theorem minG_le (p : ℕ × ℝ) (l : List (ℕ × ℝ)) {q : ℕ × ℝ} (hq : q ∈ l) : minG p l ≤ q.2 := by
  induction l with
  | nil => simp at hq
  | cons r l ih =>
    simp only [minG, List.foldr_cons] at ih ⊢
    rcases List.mem_cons.1 hq with h | h
    · rw [h]; exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem minG_mem (p : ℕ × ℝ) (l : List (ℕ × ℝ)) : minG p l = p.2 ∨ ∃ q ∈ l, minG p l = q.2 := by
  induction l with
  | nil => left; simp [minG]
  | cons r l ih =>
    simp only [minG, List.foldr_cons] at ih ⊢
    rcases le_total r.2 (l.foldr (fun q r => min q.2 r) p.2) with h | h
    · right; exact ⟨r, List.mem_cons_self .., min_eq_left h⟩
    · rw [min_eq_right h]
      rcases ih with h' | ⟨q, hq, h'⟩
      · left; exact h'
      · right; exact ⟨q, List.mem_cons_of_mem _ hq, h'⟩

theorem le_minG (p : ℕ × ℝ) (l : List (ℕ × ℝ)) {c : ℝ} (hp : c ≤ p.2) (hl : ∀ q ∈ l, c ≤ q.2) :
    c ≤ minG p l := by
  induction l with
  | nil => simpa [minG] using hp
  | cons r l ih =>
    simp only [minG, List.foldr_cons]
    exact le_min (hl r (List.mem_cons_self ..)) (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)))

/-- gap `2/C(n,2)`, i.e. normalised gap `2`, occurs iff some block has normalised gap `2`
(blocks have normalised gap `(t+2)/2 ≥ 2`, equal to `2` iff `t = 2`). -/
theorem minG_eq_two_iff (p : ℕ × ℝ) (l : List (ℕ × ℝ)) (hp : 2 ≤ p.2) (hl : ∀ q ∈ l, 2 ≤ q.2) :
    minG p l = 2 ↔ (p.2 = 2 ∨ ∃ q ∈ l, q.2 = 2) := by
  constructor
  · intro h
    rcases minG_mem p l with h' | ⟨q, hq, h'⟩
    · left; rw [← h']; exact h
    · right; exact ⟨q, hq, by rw [← h']; exact h⟩
  · rintro (h | ⟨q, hq, h⟩)
    · exact le_antisymm ((minG_le_head p l).trans h.le) (le_minG p l hp (fun q hq => hl q hq))
    · exact le_antisymm ((minG_le p l hq).trans h.le) (le_minG p l hp (fun q hq => hl q hq))

/-- a block of `t+2` vertices with gap `1/(t+1)` (Lemma 4, imported) has normalised gap `(t+2)/2`. -/
theorem ng_block {t : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {Q : Matrix ι ι ℝ}
    (hg : Good Q) (hgap : IsGap Q (1 / ((t : ℝ) + 1))) : NG (t + 2) (((t : ℝ) + 2) / 2) := by
  refine ⟨ι, inferInstance, inferInstance, inferInstance, Q, hg, ?_⟩
  have e : (((t : ℝ) + 2) / 2) / (((t + 2).choose 2 : ℕ) : ℝ) = 1 / ((t : ℝ) + 1) := by
    rw [Nat.cast_choose_two]
    push_cast
    have h1 : (t : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (t : ℝ) + 2 ≠ 0 := by positivity
    have e3 : (t : ℝ) + 2 - 1 = t + 1 := by ring
    rw [e3]
    field_simp
  rw [e]; exact hgap

end composition

end CurveballLean

#print axioms CurveballLean.prodK_eq_kron
#print axioms CurveballLean.energy_prod
#print axioms CurveballLean.poinc_prod
#print axioms CurveballLean.isGap_prod
#print axioms CurveballLean.prod_eigen
#print axioms CurveballLean.good_prodK
#print axioms CurveballLean.good_lazyK
#print axioms CurveballLean.isGap_lazyK
#print axioms CurveballLean.ng_split
#print axioms CurveballLean.ng_forced
#print axioms CurveballLean.ng_chain
#print axioms CurveballLean.cor6_abstract
#print axioms CurveballLean.minG_eq_two_iff
#print axioms CurveballLean.ng_block
#print axioms CurveballLean.ng_forced_iter
#print axioms CurveballLean.minG_le
#print axioms CurveballLean.minG_mem
#print axioms CurveballLean.le_minG
