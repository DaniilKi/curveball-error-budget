import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Curveball: total variation after a forced-vertex time change (paper: Proposition 2')

Paper statements covered (Proposition 2' of `exact-time-changes.md`, parts 1, 2, 3; part 4, the strict example
`d = (2,2,2,1,1,0)`, `t = 3`, is an exact Python computation only, `checks/tv_equality.py`, `strict_example.py`):

* part 1, `tv_mixture_eq_iff`: `TV_n(x,t) = Σ_j w_j TV_c(x,j)` iff for every state `y` the numbers
  `P_core^j(x,y) - 1/N`, `0 ≤ j ≤ t`, are all `≥ 0` or all `≤ 0`   (and `tv_mixture_le`, Corollary 2(b));
* part 2, `tv_single_eigenvalue`: if the core kernel is `θ Id + (1-θ) Π` (entrywise `θ δ + (1-θ)/N`, `θ ≥ 0`)
  then `TV_n(x,t) = (1 - 1/N) λ^t`, `λ = 1-α+αθ`, and it equals the mixture;
* part 3, `tv_eigen_lower`: an eigenfunction `f` of the core for `θ` with `Σ f = 0`, `‖f‖_∞ ≤ 1` gives
  `TV_n(x,t) ≥ (1/2) |λ|^t |f x|`.

Trust boundary.  `Pc` is an ARBITRARY real square matrix on a finite state type `S`; the stationary law is the
uniform law `1/N`, `N = card S`.  Nothing about graphs or Markov kernels is assumed except where a hypothesis
says so; the identity `P_d = lazy α P_core` (Theorem 1) is not used here, it is only the definition of
`lazy α Pc`, and `P_d^t = Σ w_j P_core^j` is `lazy_pow` (also proved in `TimeChange.lean`, repeated here so the file
is self-contained).  Total variation is `tv M x = (1/2) Σ_y |M x y - 1/N|` (a row of `M` against the uniform law).
Toolchain: Lean 4.35.0-rc3, Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e.
-/

open Matrix BigOperators Finset

namespace CurveballLean

section abs_sum

/-- equality case of the weighted triangle inequality: for positive weights, `|Σ w a| = Σ w |a|` iff all the `a`
have a common weak sign. -/
theorem abs_wsum_eq_iff {ι : Type*} (s : Finset ι) (w a : ι → ℝ) (hw : ∀ i ∈ s, 0 < w i) :
    |∑ i ∈ s, w i * a i| = ∑ i ∈ s, w i * |a i| ↔ ((∀ i ∈ s, 0 ≤ a i) ∨ (∀ i ∈ s, a i ≤ 0)) := by
  constructor
  · intro h
    have hP0 : 0 ≤ ∑ i ∈ s, w i * max (a i) 0 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (le_max_right _ _)
    have hN0 : 0 ≤ ∑ i ∈ s, w i * max (-a i) 0 :=
      Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (le_max_right _ _)
    have e1 : ∑ i ∈ s, w i * a i = (∑ i ∈ s, w i * max (a i) 0) - ∑ i ∈ s, w i * max (-a i) 0 := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (a i) with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    have e2 : ∑ i ∈ s, w i * |a i| = (∑ i ∈ s, w i * max (a i) 0) + ∑ i ∈ s, w i * max (-a i) 0 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rcases le_total 0 (a i) with h0 | h0
      · rw [abs_of_nonneg h0, max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos h0, max_eq_right h0, max_eq_left (by linarith)]; ring
    rw [e1, e2] at h
    have hcase : (∑ i ∈ s, w i * max (a i) 0) = 0 ∨ (∑ i ∈ s, w i * max (-a i) 0) = 0 := by
      rcases le_total (∑ i ∈ s, w i * max (-a i) 0) (∑ i ∈ s, w i * max (a i) 0) with hle | hle
      · rw [abs_of_nonneg (by linarith)] at h; right; linarith
      · rw [abs_of_nonpos (by linarith)] at h; left; linarith
    rcases hcase with h0 | h0
    · right
      intro i hi
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (hw j hj).le (le_max_right (a j) 0))).1 h0 i hi
      have hm : max (a i) 0 = 0 := by
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 (hw i hi).ne'
        · exact h2
      exact max_eq_right_iff.1 hm
    · left
      intro i hi
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => mul_nonneg (hw j hj).le (le_max_right (-a j) 0))).1 h0 i hi
      have hm : max (-a i) 0 = 0 := by
        rcases mul_eq_zero.1 h1 with h2 | h2
        · exact absurd h2 (hw i hi).ne'
        · exact h2
      have := max_eq_right_iff.1 hm
      linarith
  · rintro (h | h)
    · rw [abs_of_nonneg (Finset.sum_nonneg fun i hi => mul_nonneg (hw i hi).le (h i hi))]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonneg (h i hi)]
    · have hs : ∑ i ∈ s, w i * a i ≤ 0 :=
        Finset.sum_nonpos fun i hi => by have := hw i hi; have := h i hi; nlinarith
      rw [abs_of_nonpos hs, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [abs_of_nonpos (h i hi)]; ring

end abs_sum

section tv
variable {S : Type*} [Fintype S] [DecidableEq S]

/-- the lazy factor `(1-a) Id + a Q` -/
def lazy (a : ℝ) (Q : Matrix S S ℝ) : Matrix S S ℝ := (1 - a) • (1 : Matrix S S ℝ) + a • Q

/-- Corollary 2: `((1-a)I + aQ)^t = Σ_j C(t,j) a^j (1-a)^(t-j) Q^j` (as in `TimeChange.lean`). -/
theorem lazy_pow (a : ℝ) (Q : Matrix S S ℝ) (t : ℕ) :
    (lazy a Q) ^ t = ∑ j ∈ range (t + 1), ((t.choose j : ℝ) * a ^ j * (1 - a) ^ (t - j)) • Q ^ j := by
  have hc : Commute (a • Q) ((1 - a) • (1 : Matrix S S ℝ)) := by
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

/-- binomial weights `w_j = C(t,j) α^j (1-α)^(t-j)` -/
def wt (α : ℝ) (t j : ℕ) : ℝ := (t.choose j : ℝ) * α ^ j * (1 - α) ^ (t - j)

theorem wt_sum (α : ℝ) (t : ℕ) : ∑ j ∈ range (t + 1), wt α t j = 1 := by
  have h := add_pow α (1 - α) t
  rw [show α + (1 - α) = 1 by ring, one_pow] at h
  rw [h]
  exact Finset.sum_congr rfl fun j _ => by unfold wt; ring

theorem wt_pos {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (t : ℕ) {j : ℕ} (hj : j ∈ range (t + 1)) : 0 < wt α t j := by
  have hjt : j ≤ t := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  have : (0 : ℝ) < (t.choose j : ℝ) := by exact_mod_cast Nat.choose_pos hjt
  have h2 : 0 < 1 - α := by linarith
  unfold wt
  positivity

/-- total variation of a row of `M` against the uniform law -/
noncomputable def tv (M : Matrix S S ℝ) (x : S) : ℝ :=
  (1 / 2) * ∑ y, |M x y - 1 / (Fintype.card S : ℝ)|

theorem lazy_pow_entry (α : ℝ) (Pc : Matrix S S ℝ) (t : ℕ) (x y : S) :
    ((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ) =
      ∑ j ∈ range (t + 1), wt α t j * ((Pc ^ j) x y - 1 / (Fintype.card S : ℝ)) := by
  have h1 : ((lazy α Pc) ^ t) x y = ∑ j ∈ range (t + 1), wt α t j * (Pc ^ j) x y := by
    rw [lazy_pow, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [Matrix.smul_apply, wt]
  have h2 : ∑ j ∈ range (t + 1), wt α t j * ((Pc ^ j) x y - 1 / (Fintype.card S : ℝ)) =
      (∑ j ∈ range (t + 1), wt α t j * (Pc ^ j) x y) - 1 / (Fintype.card S : ℝ) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, wt_sum]
    ring
  rw [h1, h2]

/-- Corollary 2(b): total variation is at most the binomial mixture of the core's total variations. -/
theorem tv_mixture_le {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (Pc : Matrix S S ℝ) (t : ℕ) (x : S) :
    tv ((lazy α Pc) ^ t) x ≤ ∑ j ∈ range (t + 1), wt α t j * tv (Pc ^ j) x := by
  have hw : ∀ j ∈ range (t + 1), 0 < wt α t j := fun j hj => wt_pos h0 h1 t hj
  have key : ∀ y, |∑ j ∈ range (t + 1), wt α t j * ((Pc ^ j) x y - 1 / (Fintype.card S : ℝ))| ≤
      ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
    rw [abs_mul, abs_of_pos (hw j hj)]
  unfold tv
  have : ∑ j ∈ range (t + 1), wt α t j * ((1 / 2) * ∑ y, |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)|) =
      (1 / 2) * ∑ y, ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [this]
  have hs : ∑ y, |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| ≤
      ∑ y, ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [lazy_pow_entry]
    exact key y
  linarith

/-- **Proposition 2', part 1**: equality in Corollary 2(b) iff, for every state `y`, the numbers
`P_core^j(x,y) - 1/N` (`0 ≤ j ≤ t`) have a common weak sign. -/
theorem tv_mixture_eq_iff {α : ℝ} (h0 : 0 < α) (h1 : α < 1) (Pc : Matrix S S ℝ) (t : ℕ) (x : S) :
    tv ((lazy α Pc) ^ t) x = ∑ j ∈ range (t + 1), wt α t j * tv (Pc ^ j) x ↔
      ∀ y, ((∀ j ∈ range (t + 1), 0 ≤ (Pc ^ j) x y - 1 / (Fintype.card S : ℝ)) ∨
        (∀ j ∈ range (t + 1), (Pc ^ j) x y - 1 / (Fintype.card S : ℝ) ≤ 0)) := by
  have hw : ∀ j ∈ range (t + 1), 0 < wt α t j := fun j hj => wt_pos h0 h1 t hj
  have mix : ∑ j ∈ range (t + 1), wt α t j * tv (Pc ^ j) x =
      (1 / 2) * ∑ y, ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
    unfold tv
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  have key : ∀ y, |∑ j ∈ range (t + 1), wt α t j * ((Pc ^ j) x y - 1 / (Fintype.card S : ℝ))| ≤
      ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
    intro y
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine le_of_eq (Finset.sum_congr rfl fun j hj => ?_)
    rw [abs_mul, abs_of_pos (hw j hj)]
  rw [mix]
  unfold tv
  have hle : ∀ y ∈ (Finset.univ : Finset S), |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| ≤
      ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
    intro y _
    rw [lazy_pow_entry]
    exact key y
  constructor
  · intro h y
    have h' : ∑ y, |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| =
        ∑ y, ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by linarith
    have := (Finset.sum_eq_sum_iff_of_le hle).1 h' y (Finset.mem_univ y)
    rw [lazy_pow_entry] at this
    exact (abs_wsum_eq_iff _ _ _ hw).1 this
  · intro h
    have h' : ∑ y, |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| =
        ∑ y, ∑ j ∈ range (t + 1), wt α t j * |(Pc ^ j) x y - 1 / (Fintype.card S : ℝ)| := by
      refine (Finset.sum_eq_sum_iff_of_le hle).2 fun y _ => ?_
      rw [lazy_pow_entry]
      exact (abs_wsum_eq_iff _ _ _ hw).2 (h y)
    rw [h']

/-- a kernel `c δ + (1-c)/N` (a multiple of the identity plus the projection on constants) has
`M^t = c^t δ + (1-c^t)/N`, and total variation `(1 - 1/N) c^t` from every start (`c ≥ 0`). -/
theorem pow_const_kernel (c : ℝ) (M : Matrix S S ℝ)
    (hM : ∀ x y, M x y = c * (if x = y then 1 else 0) + (1 - c) / (Fintype.card S : ℝ)) (t : ℕ) (x y : S) :
    (M ^ t) x y = c ^ t * (if x = y then 1 else 0) + (1 - c ^ t) / (Fintype.card S : ℝ) := by
  have hN : (Fintype.card S : ℝ) ≠ 0 := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨x⟩
    exact_mod_cast this.ne'
  induction t generalizing x y with
  | zero => simp [Matrix.one_apply]
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    have e : ∀ z, (M ^ t) x z * M z y = c ^ t * c * ((if x = z then (1 : ℝ) else 0) * (if z = y then 1 else 0)) +
        c ^ t * ((1 - c) / (Fintype.card S : ℝ)) * (if x = z then 1 else 0) +
        ((1 - c ^ t) / (Fintype.card S : ℝ)) * c * (if z = y then 1 else 0) +
        ((1 - c ^ t) / (Fintype.card S : ℝ)) * ((1 - c) / (Fintype.card S : ℝ)) := by
      intro z
      rw [ih x z, hM z y]; ring
    simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum]
    have s1 : ∑ z, ((if x = z then (1 : ℝ) else 0) * (if z = y then 1 else 0)) = if x = y then 1 else 0 := by
      simp [Finset.sum_ite_eq]
    have s2 : ∑ z : S, (if x = z then (1 : ℝ) else 0) = 1 := by simp
    have s3 : ∑ z : S, (if z = y then (1 : ℝ) else 0) = 1 := by simp
    rw [s1, s2, s3]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
    ring

theorem tv_const_kernel {c : ℝ} (hc : 0 ≤ c) (M : Matrix S S ℝ)
    (hM : ∀ x y, M x y = c * (if x = y then 1 else 0) + (1 - c) / (Fintype.card S : ℝ)) (t : ℕ) (x : S) :
    tv (M ^ t) x = (1 - 1 / (Fintype.card S : ℝ)) * c ^ t := by
  have hNpos : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨x⟩
  have hN : (0 : ℝ) < (Fintype.card S : ℝ) := by exact_mod_cast hNpos
  have hN1 : (1 : ℝ) ≤ (Fintype.card S : ℝ) := by exact_mod_cast hNpos
  have e : ∀ y, |(M ^ t) x y - 1 / (Fintype.card S : ℝ)| =
      c ^ t * |(if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card S : ℝ)| := by
    intro y
    rw [pow_const_kernel c M hM t x y]
    have : c ^ t * (if x = y then (1 : ℝ) else 0) + (1 - c ^ t) / (Fintype.card S : ℝ) - 1 / (Fintype.card S : ℝ) =
        c ^ t * ((if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card S : ℝ)) := by
      field_simp; ring
    rw [this, abs_mul, abs_of_nonneg (pow_nonneg hc t)]
  unfold tv
  simp only [e, ← Finset.mul_sum]
  have hs : ∑ y, |(if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card S : ℝ)| =
      2 * (1 - 1 / (Fintype.card S : ℝ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ x)]
    have h1 : ∑ y ∈ Finset.univ.erase x, |(if x = y then (1 : ℝ) else 0) - 1 / (Fintype.card S : ℝ)| =
        ∑ y ∈ Finset.univ.erase x, (1 / (Fintype.card S : ℝ)) := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hne : x ≠ y := (Finset.ne_of_mem_erase hy).symm
      simp [hne, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (Fintype.card S : ℝ))]
    rw [h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, nsmul_eq_mul]
    have hcast : ((Fintype.card S - 1 : ℕ) : ℝ) = (Fintype.card S : ℝ) - 1 := by
      rw [Nat.cast_sub hNpos]; simp
    rw [hcast]
    simp only [if_true]
    rw [abs_of_nonneg (by
      have : 1 / (Fintype.card S : ℝ) ≤ 1 := by rw [div_le_one hN]; exact hN1
      linarith)]
    field_simp
    ring
  rw [hs]; ring

/-- **Proposition 2', part 2**: if the core kernel is `θ Id + (1-θ)Π` with `θ ≥ 0` and `λ = 1-α+αθ ≥ 0`, then
`TV_n(x,t) = (1 - 1/N) λ^t` and it equals the binomial mixture of the core total variations (equality in Cor 2(b)). -/
theorem tv_single_eigenvalue {α θ : ℝ} (h0 : 0 < α) (h1 : α < 1) (hθ : 0 ≤ θ) (hl : 0 ≤ 1 - α + α * θ)
    (Pc : Matrix S S ℝ)
    (hP : ∀ x y, Pc x y = θ * (if x = y then 1 else 0) + (1 - θ) / (Fintype.card S : ℝ)) (t : ℕ) (x : S) :
    tv ((lazy α Pc) ^ t) x = (1 - 1 / (Fintype.card S : ℝ)) * (1 - α + α * θ) ^ t ∧
      tv ((lazy α Pc) ^ t) x = ∑ j ∈ range (t + 1), wt α t j * tv (Pc ^ j) x := by
  have hN : (Fintype.card S : ℝ) ≠ 0 := by
    have : 0 < Fintype.card S := Fintype.card_pos_iff.2 ⟨x⟩
    exact_mod_cast this.ne'
  have hD : ∀ x y, (lazy α Pc) x y =
      (1 - α + α * θ) * (if x = y then 1 else 0) + (1 - (1 - α + α * θ)) / (Fintype.card S : ℝ) := by
    intro x y
    simp only [lazy, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hP]
    by_cases hxy : x = y <;> simp [hxy] <;> field_simp <;> ring
  have A := tv_const_kernel hl (lazy α Pc) hD t x
  refine ⟨A, ?_⟩
  rw [A]
  have B : ∀ j, tv (Pc ^ j) x = (1 - 1 / (Fintype.card S : ℝ)) * θ ^ j := fun j => tv_const_kernel hθ Pc hP j x
  simp only [B]
  have hb := add_pow (α * θ) (1 - α) t
  have : ∑ j ∈ range (t + 1), wt α t j * ((1 - 1 / (Fintype.card S : ℝ)) * θ ^ j) =
      (1 - 1 / (Fintype.card S : ℝ)) * ∑ j ∈ range (t + 1), (α * θ) ^ j * (1 - α) ^ (t - j) * (t.choose j : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold wt; ring
  rw [this, ← hb]
  ring_nf

/-- eigenvector map of the lazy factor (as `lazy_mulVec_eigen` in `TimeChange.lean`) -/
theorem lazy_pow_eigen (α θ : ℝ) (Pc : Matrix S S ℝ) (f : S → ℝ) (h : Pc *ᵥ f = θ • f) (t : ℕ) :
    ((lazy α Pc) ^ t) *ᵥ f = (1 - α + α * θ) ^ t • f := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hl : (lazy α Pc) *ᵥ f = (1 - α + α * θ) • f := by
      unfold lazy
      rw [add_mulVec, smul_mulVec, smul_mulVec, one_mulVec, h, smul_smul, add_smul]
    rw [pow_succ, ← Matrix.mulVec_mulVec, hl, Matrix.mulVec_smul, ih, smul_smul, pow_succ]
    congr 1; ring

/-- **Proposition 2', part 3**: an eigenfunction of the core with `Σ f = 0`, `|f| ≤ 1` bounds the total variation
from below by `(1/2) |λ|^t |f x|`. -/
theorem tv_eigen_lower (α θ : ℝ) (Pc : Matrix S S ℝ) (f : S → ℝ) (hf : Pc *ᵥ f = θ • f) (h0 : ∑ y, f y = 0)
    (hb : ∀ y, |f y| ≤ 1) (t : ℕ) (x : S) :
    (1 / 2) * |1 - α + α * θ| ^ t * |f x| ≤ tv ((lazy α Pc) ^ t) x := by
  have hev := lazy_pow_eigen α θ Pc f hf t
  have hx : (1 - α + α * θ) ^ t * f x = ∑ y, (((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)) * f y := by
    have := congrFun hev x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, h0]
    simp
  have hle : |(1 - α + α * θ) ^ t * f x| ≤ ∑ y, |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| := by
    rw [hx]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    rw [abs_mul]
    calc |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| * |f y|
        ≤ |((lazy α Pc) ^ t) x y - 1 / (Fintype.card S : ℝ)| * 1 :=
          mul_le_mul_of_nonneg_left (hb y) (abs_nonneg _)
      _ = _ := mul_one _
  rw [abs_mul, abs_pow] at hle
  unfold tv
  linarith

end tv

end CurveballLean

#print axioms CurveballLean.abs_wsum_eq_iff
#print axioms CurveballLean.tv_mixture_le
#print axioms CurveballLean.tv_mixture_eq_iff
#print axioms CurveballLean.tv_const_kernel
#print axioms CurveballLean.tv_single_eigenvalue
#print axioms CurveballLean.tv_eigen_lower
