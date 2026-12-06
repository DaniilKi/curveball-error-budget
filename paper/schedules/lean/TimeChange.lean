import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Curveball exact time change: the abstract linear algebra (paper: Theorem 1, Corollary 2)

Trust boundary.  This file models ONLY the algebra that follows once the identity
`P_d = (1-α) Id + α P_core` is known (that identity is Theorem 1 itself; its graph-theoretic proof is in
`CurveballTheorem1.lean`; the fibre model is in the first part of `CurveballTheorem1.lean`)
Toolchain: Lean 4.35.0-rc3, Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e (inputRev in the lake manifest of the project used by tools/leanrun.sh)..  Here a "kernel" is any square matrix over a commutative ring / the reals; no
graph, no degree sequence, no Markov property is used except where stated.

Paper statements covered:
* Corollary 2, binomial mixture:      `lazy_pow`
* Theorem 1 remark, telescoping:      `lazy_comp`, `alpha_prod`, `alpha_step`
* Corollary 2(a), eigenvalue map:     `lazy_mulVec_eigen`, `lazy_eigen_iff`, `lazy_eigenspace_eq`
* Corollary 2(a), gap = α · gap:      `energy_lazy`, `poinc_lazy`, `isGap_lazy`
-/

open Matrix BigOperators Finset

namespace CurveballLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- the lazy factor `(1-a) Id + a Q` -/
def lazy {R : Type*} [CommRing R] (a : R) (Q : Matrix ι ι R) : Matrix ι ι R :=
  (1 - a) • (1 : Matrix ι ι R) + a • Q

section binomial
variable {R : Type*} [CommRing R]

/-- Corollary 2: `((1-a)I + aQ)^t = Σ_j C(t,j) a^j (1-a)^(t-j) Q^j`. -/
theorem lazy_pow (a : R) (Q : Matrix ι ι R) (t : ℕ) :
    (lazy a Q) ^ t = ∑ j ∈ range (t + 1), ((t.choose j : R) * a ^ j * (1 - a) ^ (t - j)) • Q ^ j := by
  have hc : Commute (a • Q) ((1 - a) • (1 : Matrix ι ι R)) := by
    refine Commute.smul_left (Commute.smul_right ?_ _) _
    exact Commute.one_right _
  have h := hc.add_pow t
  unfold lazy
  rw [add_comm, h]
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [smul_pow, smul_pow, one_pow]
  ext x y
  simp [Matrix.mul_apply, Matrix.smul_apply, Matrix.natCast_apply]
  ring

/-- composition of lazy factors: `(1-a)I + a((1-b)I + bQ) = (1-ab)I + abQ`. -/
theorem lazy_comp (a b : R) (Q : Matrix ι ι R) : lazy a (lazy b Q) = lazy (a * b) Q := by
  unfold lazy
  ext i j
  simp [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
  split_ifs <;> ring

end binomial

section telescoping

/-- one step: `C(k-1,2)/C(k,2) = (k-2)/k` for `k ≥ 2` (paper: `α = (n-2)/n`). -/
theorem alpha_step (k : ℕ) (hk : 2 ≤ k) :
    ((k - 1).choose 2 : ℚ) / (k.choose 2 : ℚ) = ((k : ℚ) - 2) / k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have h1 : ((m + 2 - 1).choose 2 : ℚ) = ((m + 1 : ℕ) : ℚ) * ((m + 1 : ℕ) - 1 : ℚ) / 2 := by
    rw [show m + 2 - 1 = m + 1 by omega, Nat.cast_choose_two]
  have h2 : (((m + 2).choose 2 : ℕ) : ℚ) = ((m + 2 : ℕ) : ℚ) * ((m + 2 : ℕ) - 1 : ℚ) / 2 := by
    rw [Nat.cast_choose_two]
  rw [h1, h2]
  push_cast
  have e : ((m : ℚ) + 2 - 1) = m + 1 := by ring
  have e' : ((m : ℚ) + 1 - 1) = m := by ring
  have e'' : ((m : ℚ) + 2 - 2) = m := by ring
  rw [e, e', e'']
  have h3 : ((m : ℚ) + 1) ≠ 0 := by positivity
  have h4 : ((m : ℚ) + 2) ≠ 0 := by positivity
  field_simp

/-- telescoping of the forced-vertex factors: `∏_{k=m+1}^{n} C(k-1,2)/C(k,2) = C(m,2)/C(n,2)`
(for `2 ≤ m ≤ n`). -/
theorem alpha_prod (m : ℕ) (hm : 2 ≤ m) (n : ℕ) (hn : m ≤ n) :
    ∏ k ∈ Finset.Ioc m n, (((k - 1).choose 2 : ℚ) / (k.choose 2 : ℚ)) =
      (m.choose 2 : ℚ) / (n.choose 2 : ℚ) := by
  induction n, hn using Nat.le_induction with
  | base =>
    have : (m.choose 2 : ℚ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm).ne'
    simp only [Finset.Ioc_self, Finset.prod_empty]
    rw [div_self this]
  | succ n hmn ih =>
    rw [Finset.prod_Ioc_succ_top hmn, ih]
    have hn2 : 2 ≤ n + 1 := by omega
    have hpos : ((n.choose 2 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < n.choose 2 := Nat.choose_pos (by omega)
      exact_mod_cast this.ne'
    have hpos' : (((n + 1).choose 2 : ℕ) : ℚ) ≠ 0 := by
      have : 0 < (n + 1).choose 2 := Nat.choose_pos (by omega)
      exact_mod_cast this.ne'
    simp only [Nat.add_sub_cancel]
    field_simp

end telescoping

section spectrum
variable {K : Type*} [Field K]

/-- eigenvector map (Corollary 2(a)). -/
theorem lazy_mulVec_eigen {a θ : K} {Q : Matrix ι ι K} {v : ι → K} (h : Q *ᵥ v = θ • v) :
    (lazy a Q) *ᵥ v = (1 - a + a * θ) • v := by
  unfold lazy
  rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h, smul_smul, add_smul]

/-- for `a ≠ 0` the converse holds, so eigenvalues correspond one to one (with the same eigenspaces). -/
theorem lazy_eigen_iff {a μ : K} (ha : a ≠ 0) {Q : Matrix ι ι K} {v : ι → K} :
    (lazy a Q) *ᵥ v = μ • v ↔ Q *ᵥ v = ((μ - (1 - a)) / a) • v := by
  have key : (lazy a Q) *ᵥ v = (1 - a) • v + a • (Q *ᵥ v) := by
    unfold lazy; rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec]
  constructor
  · intro h
    rw [key] at h
    have h2 : a • (Q *ᵥ v) = (μ - (1 - a)) • v := by
      rw [sub_smul]; exact eq_sub_of_add_eq' h
    apply smul_right_injective _ ha
    simp only [smul_smul]
    rw [h2, mul_div_cancel₀ _ ha]
  · intro h
    rw [key, h, smul_smul, mul_div_cancel₀ _ ha, ← add_smul]
    congr 1; ring

theorem lazy_eigenspace_eq {a θ : K} (ha : a ≠ 0) (Q : Matrix ι ι K) :
    {v : ι → K | (lazy a Q) *ᵥ v = (1 - a + a * θ) • v} = {v : ι → K | Q *ᵥ v = θ • v} := by
  ext v
  simp only [Set.mem_setOf_eq]
  rw [lazy_eigen_iff ha]
  have : ((1 - a + a * θ) - (1 - a)) / a = θ := by field_simp; ring
  rw [this]

end spectrum

section energy

/-- Dirichlet form `⟨f,(I-Q)f⟩`. -/
def energy (Q : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ := f ⬝ᵥ ((1 - Q) *ᵥ f)

/-- Poincaré inequality with constant `γ` on mean-zero functions (`f ⊥ 1`). -/
def Poinc (Q : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  ∀ f : ι → ℝ, ∑ i, f i = 0 → γ * (f ⬝ᵥ f) ≤ energy Q f

/-- `γ` is exactly the spectral gap in variational form: the Poincaré inequality holds and is attained. -/
def IsGap (Q : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  Poinc Q γ ∧ ∃ f : ι → ℝ, ∑ i, f i = 0 ∧ f ≠ 0 ∧ energy Q f = γ * (f ⬝ᵥ f)

theorem energy_lazy (a : ℝ) (Q : Matrix ι ι ℝ) (f : ι → ℝ) :
    energy (lazy a Q) f = a * energy Q f := by
  unfold energy lazy
  have : (1 - ((1 - a) • (1 : Matrix ι ι ℝ) + a • Q)) = a • (1 - Q) := by
    ext i j
    simp [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> ring
  rw [this, smul_mulVec, dotProduct_smul, smul_eq_mul]

theorem poinc_lazy {a γ : ℝ} (ha : 0 ≤ a) {Q : Matrix ι ι ℝ} (h : Poinc Q γ) : Poinc (lazy a Q) (a * γ) := by
  intro f hf
  rw [energy_lazy, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h f hf) ha

/-- Corollary 2(a), gap part: the (variational) spectral gap of `(1-a)I + aQ` is `a` times that of `Q`. -/
theorem isGap_lazy {a γ : ℝ} (ha : 0 < a) {Q : Matrix ι ι ℝ} (h : IsGap Q γ) : IsGap (lazy a Q) (a * γ) := by
  obtain ⟨hP, f, hf0, hfne, hfe⟩ := h
  refine ⟨poinc_lazy ha.le hP, f, hf0, hfne, ?_⟩
  rw [energy_lazy, hfe, mul_assoc]

end energy

end CurveballLean

#print axioms CurveballLean.lazy_comp
#print axioms CurveballLean.lazy_pow
#print axioms CurveballLean.alpha_step
#print axioms CurveballLean.alpha_prod
#print axioms CurveballLean.lazy_mulVec_eigen
#print axioms CurveballLean.lazy_eigen_iff
#print axioms CurveballLean.lazy_eigenspace_eq
#print axioms CurveballLean.energy_lazy
#print axioms CurveballLean.poinc_lazy
#print axioms CurveballLean.isGap_lazy
