import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Curveball: the arithmetic of Lemma 3, Lemma 4 and Theorem 5 (exact identities, no matrices)

Paper statements:
* Lemma 3, count of identity pairs: `C(u+b,2) = C(u,2) + C(b,2) + u b` (`choose_two_add`), so that the weights
  `α = C(|U|,2)/C(n,2)`, `β = C(|B|,2)/C(n,2)` satisfy `1 - α - β = |U||B|/C(n,2) ≥ 0` (`identity_weight`).
* Lemma 4, eigenvalue arithmetic: with `Q` the block kernel, `N = C(t+2,2) = C(t,2) + 2t + 1`, and the
  Johnson eigenvalue `(p-j)(t-p-j) - j` of the adjacency operator:
  `N θ_j = 2t + C(t,2) + (1/2)[(p-j)(t-p-j) - j - p(t-p)] = 2t + C(t,2) - j(t+1-j)/2`
  (`block_eigen_alg`), hence `N - Nθ_j = a(t,j) = 1 + j(t+1-j)/2`, increasing for `1 ≤ j ≤ t/2`
  (`a_mono`), with `a(t,1) = (t+2)/2` and `a(t,1)/N = 1/(t+1)` (`gap_single_block`).
* Theorem 5: the single-term gap `a(t,1)/C(n,2) = (t+2)/(n(n-1))` (`gap_term`) and the sum of the block
  weights `Σ C(t_b+2,2) ≤ C(n,2)`, `n = Σ (t_b+2)` (`weights_le_one`).

Trust boundary: these are the numerical identities used in the hand proofs.  The Johnson-scheme spectrum itself
(the eigenvalues `(p-j)(t-p-j)-j` of the Johnson graph and their multiplicities) is imported (Brouwer-Haemers
1.1.9, Godsil-Royle 6.5) and is NOT formalised here.
-/

open Finset

namespace CurveballLean

/-- `C(u+b,2) = C(u,2) + C(b,2) + u b` (pairs inside `U`, inside `B`, and across) -/
theorem choose_two_add (u b : ℕ) : (u + b).choose 2 = u.choose 2 + b.choose 2 + u * b := by
  have h : ((u + b).choose 2 : ℚ) = (u.choose 2 : ℚ) + (b.choose 2 : ℚ) + (u : ℚ) * b := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  exact_mod_cast h

/-- weight of the identity part in Lemma 3 -/
theorem identity_weight (u b : ℕ) (h : 0 < (u + b).choose 2) :
    1 - ((u.choose 2 : ℚ) / ((u + b).choose 2 : ℚ)) - ((b.choose 2 : ℚ) / ((u + b).choose 2 : ℚ)) =
      ((u : ℚ) * b) / ((u + b).choose 2 : ℚ) := by
  have hne : ((u + b).choose 2 : ℚ) ≠ 0 := by exact_mod_cast h.ne'
  have := choose_two_add u b
  have h' : ((u + b).choose 2 : ℚ) = (u.choose 2 : ℚ) + (b.choose 2 : ℚ) + (u : ℚ) * b := by exact_mod_cast this
  field_simp
  linarith

/-- Lemma 4: `a(t,j)`. -/
def aBlock (t j : ℚ) : ℚ := 1 + j * (t + 1 - j) / 2

/-- Lemma 4: `N θ_j = 2t + C(t,2) + (1/2)[(p-j)(t-p-j) - j - p(t-p)]` equals `2t + C(t,2) - j(t+1-j)/2`, and
`N - Nθ_j = a(t,j)` with `N = C(t,2) + 2t + 1`. -/
theorem block_eigen_alg (t p j : ℚ) :
    (2 * t + t * (t - 1) / 2 + ((p - j) * (t - p - j) - j - p * (t - p)) / 2) =
        2 * t + t * (t - 1) / 2 - j * (t + 1 - j) / 2 ∧
    (t * (t - 1) / 2 + 2 * t + 1) - (2 * t + t * (t - 1) / 2 - j * (t + 1 - j) / 2) = aBlock t j := by
  unfold aBlock
  constructor <;> ring

theorem a_mono {t j j' : ℚ} (hj : 1 ≤ j) (hjj : j ≤ j') (ht : 2 * j' ≤ t) : aBlock t j ≤ aBlock t j' := by
  unfold aBlock
  nlinarith

theorem a_one (t : ℚ) : aBlock t 1 = (t + 2) / 2 := by unfold aBlock; ring

/-- the spectral gap of a single block is `a(t,1)/N = 1/(t+1)` for every `p` -/
theorem gap_single_block (t : ℕ) : aBlock t 1 / (((t + 2).choose 2 : ℕ) : ℚ) = 1 / ((t : ℚ) + 1) := by
  rw [a_one, Nat.cast_choose_two]
  push_cast
  have : (t : ℚ) + 1 ≠ 0 := by positivity
  have h2 : (t : ℚ) + 2 ≠ 0 := by positivity
  rw [show ((t : ℚ) + 2 - 1) = t + 1 by ring]
  field_simp

/-- Theorem 5: the single-term gap `a(t,1)/C(n,2) = (t+2)/(n(n-1))` -/
theorem gap_term (t n : ℕ) (hn : 2 ≤ n) :
    aBlock t 1 / ((n.choose 2 : ℕ) : ℚ) = ((t : ℚ) + 2) / ((n : ℚ) * ((n : ℚ) - 1)) := by
  rw [a_one, Nat.cast_choose_two]
  have h1 : (n : ℚ) ≠ 0 := by positivity
  have h2 : (n : ℚ) - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ n := by exact_mod_cast hn
    linarith
  field_simp

/-- Theorem 5: the block weights add up to at most one: `Σ_b C(s_b,2) ≤ C(Σ s_b, 2)` -/
theorem weights_le_one {ι : Type*} (s : Finset ι) (f : ι → ℕ) :
    ∑ i ∈ s, (f i).choose 2 ≤ (∑ i ∈ s, f i).choose 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, choose_two_add]
    omega

end CurveballLean

#print axioms CurveballLean.choose_two_add
#print axioms CurveballLean.identity_weight
#print axioms CurveballLean.block_eigen_alg
#print axioms CurveballLean.a_mono
#print axioms CurveballLean.gap_single_block
#print axioms CurveballLean.gap_term
#print axioms CurveballLean.weights_le_one
