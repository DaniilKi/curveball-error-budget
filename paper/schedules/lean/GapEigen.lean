import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

/-!
# Curveball: the variational gap is `1 - θ₂` (closes the "variational vs spectral gap" caveat of the Lean table)

Paper: "The spectral gap is `1 - θ₂`" (Section 1), used throughout.  `ProductGap.lean` and `TimeChange.lean`
work with the VARIATIONAL gap (`IsGap Q γ`: the Poincaré inequality `γ ‖f‖² ≤ ⟨f,(1-Q)f⟩` on mean-zero `f` holds and
is attained).  This file proves, without the spectral theorem, that for `Q` symmetric with row sums `1`:

* `gap_is_second_eigenvalue`: if `IsGap Q γ` then `1-γ` is an eigenvalue of `Q` with a mean-zero eigenvector, and every
  eigenvalue of `Q` with a mean-zero eigenvector is `≤ 1-γ`.  So `1-γ` is the largest eigenvalue of `Q` on the
  orthogonal complement of the constants, which is `θ₂` of the paper (second largest eigenvalue with multiplicity;
  `θ₂ = 1` exactly when the chain is reducible, then `γ = 0`).

Not formalised: that the spectrum of `Q` is `{1}` together with the spectrum of `Q` on the mean-zero subspace (an
invariant-subspace decomposition, standard), and irreducibility of the Curveball chain (so `γ > 0`).
Toolchain: Lean 4.35.0-rc3, Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e.
-/

open Matrix BigOperators Finset

namespace CurveballLean

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Dirichlet form `⟨f,(I-Q)f⟩` (same definition as in `ProductGap.lean`). -/
def energy (Q : Matrix ι ι ℝ) (f : ι → ℝ) : ℝ := f ⬝ᵥ ((1 - Q) *ᵥ f)

/-- Poincaré inequality with constant `γ` on mean-zero functions. -/
def Poinc (Q : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  ∀ f : ι → ℝ, ∑ i, f i = 0 → γ * (f ⬝ᵥ f) ≤ energy Q f

/-- `γ` is the variational gap: Poincaré holds and is attained at a nonzero mean-zero function. -/
def IsGap (Q : Matrix ι ι ℝ) (γ : ℝ) : Prop :=
  Poinc Q γ ∧ ∃ f : ι → ℝ, ∑ i, f i = 0 ∧ f ≠ 0 ∧ energy Q f = γ * (f ⬝ᵥ f)

theorem bil_symm {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u v : ι → ℝ) : u ⬝ᵥ A *ᵥ v = v ⬝ᵥ A *ᵥ u := by
  rw [dotProduct_mulVec, ← Matrix.vecMul_transpose, hA, dotProduct_comm]

theorem sum_eq_dot_one (v : ι → ℝ) : ∑ i, v i = (fun _ => (1 : ℝ)) ⬝ᵥ v := by
  simp [dotProduct]

theorem dot_self_eq_zero' {v : ι → ℝ} (h : v ⬝ᵥ v = 0) : v = 0 := by
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => mul_self_nonneg (v i))).1 h
  ext i
  exact mul_self_eq_zero.1 (this i (Finset.mem_univ i))

/-- if `A` is symmetric then the quadratic form expands as usual -/
theorem form_add {A : Matrix ι ι ℝ} (hA : Aᵀ = A) (u w : ι → ℝ) (t : ℝ) :
    (u + t • w) ⬝ᵥ A *ᵥ (u + t • w) =
      u ⬝ᵥ A *ᵥ u + 2 * t * (w ⬝ᵥ A *ᵥ u) + t ^ 2 * (w ⬝ᵥ A *ᵥ w) := by
  have hs := bil_symm hA u w
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  rw [hs]
  ring

theorem dot_add {u w : ι → ℝ} (t : ℝ) :
    (u + t • w) ⬝ᵥ (u + t • w) = u ⬝ᵥ u + 2 * t * (w ⬝ᵥ u) + t ^ 2 * (w ⬝ᵥ w) := by
  simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [dotProduct_comm u w]
  ring

/-- **The variational gap is `1 - θ₂`**: see the file header. -/
theorem gap_is_second_eigenvalue {Q : Matrix ι ι ℝ} {γ : ℝ} (hQ : Qᵀ = Q)
    (h1 : Q *ᵥ (fun _ => (1 : ℝ)) = fun _ => 1) (h : IsGap Q γ) :
    (∃ f : ι → ℝ, ∑ i, f i = 0 ∧ f ≠ 0 ∧ Q *ᵥ f = (1 - γ) • f) ∧
    (∀ (g : ι → ℝ) (θ : ℝ), ∑ i, g i = 0 → g ≠ 0 → Q *ᵥ g = θ • g → θ ≤ 1 - γ) := by
  obtain ⟨hp, f, hf0, hfne, hfe⟩ := h
  have hAs : (1 - Q)ᵀ = 1 - Q := by rw [Matrix.transpose_sub, Matrix.transpose_one, hQ]
  have hA1 : (1 - Q) *ᵥ (fun _ => (1 : ℝ)) = 0 := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, h1]; simp
  refine ⟨?_, ?_⟩
  · -- r = (1-Q) f - γ f is zero
    set r : ι → ℝ := (1 - Q) *ᵥ f - γ • f with hr
    have e1 : (fun _ => (1 : ℝ)) ⬝ᵥ ((1 - Q) *ᵥ f) = 0 := by rw [bil_symm hAs, hA1]; simp
    have e2 : (fun _ => (1 : ℝ)) ⬝ᵥ f = 0 := by rw [← sum_eq_dot_one]; exact hf0
    have hr0 : ∑ i, r i = 0 := by
      rw [sum_eq_dot_one, hr, dotProduct_sub, dotProduct_smul, e1, e2]; simp
    have hAf' : (1 - Q) *ᵥ f = r + γ • f := by rw [hr]; exact (sub_add_cancel _ _).symm
    have hrr : r ⬝ᵥ (1 - Q) *ᵥ f = r ⬝ᵥ r + γ * (r ⬝ᵥ f) := by
      rw [hAf', dotProduct_add, dotProduct_smul, smul_eq_mul]
    have hq : ∀ t : ℝ, 0 ≤ 2 * t * (r ⬝ᵥ r) +
        t ^ 2 * (energy Q r - γ * (r ⬝ᵥ r)) := by
      intro t
      have hmean : ∑ i, (f + t • r) i = 0 := by
        simp [Finset.sum_add_distrib, ← Finset.mul_sum, hf0, hr0]
      have hpt := hp _ hmean
      unfold energy at hpt hfe
      rw [form_add hAs, dot_add, hrr] at hpt
      unfold energy
      nlinarith [hpt, hfe]
    -- R = r·r = 0
    have hR : r ⬝ᵥ r = 0 := by
      by_contra hne
      have hRpos : 0 < r ⬝ᵥ r := lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (r i))
        (Ne.symm hne)
      set R := r ⬝ᵥ r with hRdef
      set c := energy Q r - γ * R with hc
      have hD : 0 < |c| + R := by positivity
      have := hq (-R / (|c| + R))
      have e : 2 * (-R / (|c| + R)) * R + (-R / (|c| + R)) ^ 2 * c =
          R ^ 2 * (c - 2 * (|c| + R)) / (|c| + R) ^ 2 := by
        field_simp
        ring
      rw [e] at this
      have h2 : R ^ 2 * (c - 2 * (|c| + R)) < 0 := by
        have : c - 2 * (|c| + R) < 0 := by linarith [le_abs_self c, abs_nonneg c]
        exact mul_neg_of_pos_of_neg (by positivity) this
      have h3 : R ^ 2 * (c - 2 * (|c| + R)) / (|c| + R) ^ 2 < 0 := div_neg_of_neg_of_pos h2 (by positivity)
      linarith
    have hr_zero : r = 0 := dot_self_eq_zero' hR
    refine ⟨f, hf0, hfne, ?_⟩
    have hAf : (1 - Q) *ᵥ f = γ • f := by
      have := sub_eq_zero.1 hr_zero
      exact this
    have : Q *ᵥ f = f - (1 - Q) *ᵥ f := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
    rw [this, hAf, sub_smul, one_smul]
  · intro g θ hg0 hgne hg
    have hAg : (1 - Q) *ᵥ g = (1 - θ) • g := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec, hg, sub_smul, one_smul]
    have hgg : 0 < g ⬝ᵥ g := by
      refine lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (g i)) ?_
      intro h0
      exact hgne (dot_self_eq_zero' h0.symm)
    have := hp g hg0
    unfold energy at this
    rw [hAg, dotProduct_smul, smul_eq_mul] at this
    nlinarith [this, hgg]

end CurveballLean

#print axioms CurveballLean.form_add
#print axioms CurveballLean.gap_is_second_eigenvalue
