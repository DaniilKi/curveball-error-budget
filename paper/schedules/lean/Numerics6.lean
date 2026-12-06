import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Curveball: the explicit numbers on at most six states (finite checks)

Paper statements: the example `(1,1,1,1,0,0)` (7 core attempts, 19 attempts on six labels, total variation
`(2/3)(4/5)^t`), and Section 4: the six-graph comparison `53, 19, 17` (and `16` impossible) for the degree
sequence `(6,6,1,1,3,3,3,3)`.
Scope of the three numbers: `ordinary_53` is the first time of the ordinary kernel; `fixed_p_19` is the first time at the single
block probability `p = 3/5` only (that `3/5` is the best fixed `p` comes from the schedules note, not from Lean); `sched_16`
(every split of 16 attempts fails) and `sched_17_only`/`sched_17_ten_seven` (17 attempts succeed exactly for 10 L-attempts and
7 R-attempts) concern the predetermined schedules.  Toolchain: Lean 4.35.0-rc3, Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e (inputRev in the lake manifest of the project used by tools/leanrun.sh).

Trust boundary.  The kernels are written down as explicit rational matrices.  They are the Curveball kernels
by the paper's hand arguments (Lemma 3 gives `P = (1-α-β)Id + α(Q_L ⊗ Id) + β(Id ⊗ Q_R)`, with `Q_L` the
block `(2,1)` kernel `[[5/6,1/6],[1/6,5/6]]` and `Q_R` the perfect-matching kernel on `K_4`); that identification is NOT
re-proved here (see `CurveballTheorem1.lean` (its first part holds the fibre model) for the graph-level statements that are formalised).  What IS checked in Lean: the
total-variation numbers of those matrices, by kernel evaluation (`decide +kernel`: no `native_decide`, no new axioms),
and the monotonicity of total variation, which turns "first time" into two evaluations.
-/

open Matrix BigOperators Finset

namespace CurveballLean

section tv
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- total variation distance of the row `x` of `M` from the uniform law -/
def tvRow (M : Matrix ι ι ℚ) (x : ι) : ℚ := (∑ y, |M x y - 1 / (Fintype.card ι : ℚ)|) / 2

/-- every row is within `ε` of uniform -/
def tvMaxLe (M : Matrix ι ι ℚ) (ε : ℚ) : Prop := ∀ x, tvRow M x ≤ ε

instance (M : Matrix ι ι ℚ) (ε : ℚ) : Decidable (tvMaxLe M ε) := by
  unfold tvMaxLe; infer_instance

structure DoublyStochastic (P : Matrix ι ι ℚ) : Prop where
  nonneg : ∀ x y, 0 ≤ P x y
  row : ∀ x, ∑ y, P x y = 1
  col : ∀ y, ∑ x, P x y = 1

/-- one step of a doubly stochastic kernel does not increase the distance of a row from uniform. -/
theorem tvRow_mul_le {P : Matrix ι ι ℚ} (hP : DoublyStochastic P) (M : Matrix ι ι ℚ) (x : ι) :
    tvRow (M * P) x ≤ tvRow M x := by
  unfold tvRow
  set c : ℚ := 1 / (Fintype.card ι : ℚ) with hc
  have key : ∀ y, (M * P) x y - c = ∑ z, (M x z - c) * P z y := by
    intro y
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hP.col y, mul_one, Matrix.mul_apply]
  have h1 : ∑ y, |(M * P) x y - c| ≤ ∑ y, ∑ z, |M x z - c| * P z y := by
    refine Finset.sum_le_sum fun y _ => ?_
    rw [key y]
    calc |∑ z, (M x z - c) * P z y| ≤ ∑ z, |(M x z - c) * P z y| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ z, |M x z - c| * P z y :=
        Finset.sum_congr rfl fun z _ => by rw [abs_mul, abs_of_nonneg (hP.nonneg z y)]
  rw [Finset.sum_comm] at h1
  simp only [← Finset.mul_sum, hP.row, mul_one] at h1
  linarith

theorem tvMaxLe_mul {P : Matrix ι ι ℚ} (hP : DoublyStochastic P) {M : Matrix ι ι ℚ} {ε : ℚ}
    (h : tvMaxLe M ε) : tvMaxLe (M * P) ε := fun x => (tvRow_mul_le hP M x).trans (h x)

theorem tvMaxLe_pow_succ {P : Matrix ι ι ℚ} (hP : DoublyStochastic P) {ε : ℚ} {t : ℕ}
    (h : tvMaxLe (P ^ t) ε) : tvMaxLe (P ^ (t + 1)) ε := by
  rw [pow_succ]; exact tvMaxLe_mul hP h

theorem tvMaxLe_pow_of_le {P : Matrix ι ι ℚ} (hP : DoublyStochastic P) {ε : ℚ} {s t : ℕ} (hst : s ≤ t)
    (h : tvMaxLe (P ^ s) ε) : tvMaxLe (P ^ t) ε := by
  induction t, hst using Nat.le_induction with
  | base => exact h
  | succ n _ ih => exact tvMaxLe_pow_succ hP ih

/-- "the first time within `ε` of uniform from every start is `T`" -/
def FirstTime (P : Matrix ι ι ℚ) (ε : ℚ) (T : ℕ) : Prop :=
  tvMaxLe (P ^ T) ε ∧ ∀ t < T, ¬ tvMaxLe (P ^ t) ε

/-- two evaluations (times `T` and `T-1`) suffice for a doubly stochastic kernel -/
theorem firstTime_of_mono {P : Matrix ι ι ℚ} (hP : DoublyStochastic P) {ε : ℚ} {T : ℕ}
    (h1 : tvMaxLe (P ^ (T + 1)) ε) (h2 : ¬ tvMaxLe (P ^ T) ε) : FirstTime P ε (T + 1) := by
  refine ⟨h1, fun t ht h => h2 ?_⟩
  exact tvMaxLe_pow_of_le hP (by omega) h

end tv

/-! ## The three matchings of `K_4` and the example `(1,1,1,1,0,0)` -/

/-- core kernel: perfect matchings of `K_4` (six pairs; a pair of a matching switches with probability 1/2) -/
def Qm : Matrix (Fin 3) (Fin 3) ℚ := Matrix.of fun i j => if i = j then 2 / 3 else 1 / 6

/-- kernel on six labels: `(1-α) Id + α Qm` with `α = C(4,2)/C(6,2) = 2/5` -/
def P6 : Matrix (Fin 3) (Fin 3) ℚ := (1 - 2 / 5 : ℚ) • (1 : Matrix (Fin 3) (Fin 3) ℚ) + (2 / 5 : ℚ) • Qm

/-- exact first times: 7 core attempts and 19 attempts on six labels -/
theorem core_first_time : FirstTime Qm (1 / 100) 7 := by
  unfold FirstTime; constructor <;> decide +kernel

theorem six_labels_first_time : FirstTime P6 (1 / 100) 19 := by
  unfold FirstTime; constructor <;> decide +kernel

theorem P6_apply (x y : Fin 3) : P6 x y = if x = y then 13 / 15 else 1 / 15 := by
  unfold P6 Qm
  fin_cases x <;> fin_cases y <;> simp [Matrix.one_apply] <;> norm_num

/-- closed form of the rows: `P6^t = 1/3 + θ^t (δ - 1/3)` with `θ = 4/5`, so that the distance is `(2/3) θ^t`. -/
theorem P6_pow_entry (t : ℕ) :
    ∀ x y : Fin 3, (P6 ^ t) x y = 1 / 3 + (4 / 5 : ℚ) ^ t * ((if x = y then 1 else 0) - 1 / 3) := by
  induction t with
  | zero => intro x y; fin_cases x <;> fin_cases y <;> simp [Matrix.one_apply]
  | succ n ih =>
    intro x y
    rw [pow_succ, Matrix.mul_apply]
    simp only [ih, P6_apply, Fin.sum_univ_three]
    fin_cases x <;> fin_cases y <;> simp <;> ring

theorem P6_tv (t : ℕ) (x : Fin 3) : tvRow (P6 ^ t) x = 2 / 3 * (4 / 5 : ℚ) ^ t := by
  unfold tvRow
  have hθ : (0 : ℚ) ≤ (4 / 5 : ℚ) ^ t := by positivity
  have e : ∀ y, (P6 ^ t) x y - 1 / (Fintype.card (Fin 3) : ℚ) =
      (4 / 5 : ℚ) ^ t * ((if x = y then 1 else 0) - 1 / 3) := by
    intro y; rw [P6_pow_entry]; simp
  simp only [e, abs_mul, abs_of_nonneg hθ, Fin.sum_univ_three]
  fin_cases x <;> norm_num [abs_of_nonneg, abs_of_nonpos] <;> ring

/-! ## The six-graph comparison `53, 19, 17`: degrees `(6,6,1,1,3,3,3,3)` -/

abbrev St := Fin 2 × Fin 3

/-- block `(2,1)` kernel (two states): `(1/6)(J + 4 Id + (1/2) Id + (1/2) swap)` -/
def QL : Matrix (Fin 2) (Fin 2) ℚ := Matrix.of fun i j => if i = j then 5 / 6 else 1 / 6

/-- `Q_L ⊗ Id` : the six pairs inside the first four labels (normalised by 6) -/
def LL : Matrix St St ℚ := Matrix.of fun x y => QL x.1 y.1 * (if x.2 = y.2 then 1 else 0)

/-- `Id ⊗ Q_R` : the six pairs inside the last four labels (normalised by 6) -/
def RR : Matrix St St ℚ := Matrix.of fun x y => (if x.1 = y.1 then 1 else 0) * Qm x.2 y.2

/-- ordinary kernel: `(1 - α - β) Id + α L + β R`, `α = β = C(4,2)/C(8,2) = 3/14` -/
def Pord : Matrix St St ℚ :=
  (1 - 3 / 14 - 3 / 14 : ℚ) • (1 : Matrix St St ℚ) + (3 / 14 : ℚ) • LL + (3 / 14 : ℚ) • RR

/-- the block kernels commute -/
theorem LL_RR_comm : LL * RR = RR * LL := by decide +kernel

/-- ordinary Curveball: 53 attempts -/
theorem ordinary_53 : FirstTime Pord (1 / 100) 53 := by
  unfold FirstTime; constructor <;> decide +kernel

/-- fixed block probability `p = 3/5`: 19 attempts -/
def Kp (p : ℚ) : Matrix St St ℚ := p • LL + (1 - p) • RR

theorem fixed_p_19 : FirstTime (Kp (3 / 5)) (1 / 100) 19 := by
  unfold FirstTime Kp; constructor <;> decide +kernel

/-- predetermined schedules: no order of 16 block attempts reaches 1%, and among 17 only (10 `L`, 7 `R`) does. -/
theorem sched_16 : ∀ a < 17, ¬ tvMaxLe (LL ^ a * RR ^ (16 - a)) (1 / 100) := by decide +kernel

theorem sched_17_only : ∀ a < 18, a ≠ 10 → ¬ tvMaxLe (LL ^ a * RR ^ (17 - a)) (1 / 100) := by decide +kernel

theorem sched_17_ten_seven : tvMaxLe (LL ^ 10 * RR ^ 7) (1 / 100) := by decide +kernel

/-! spectrum of the six-graph kernel (paper, Section 4: `13/14, 25/28, 23/28`) -/

/-- the minimal polynomial divides `(x-1)(x-13/14)(x-25/28)(x-23/28)`: spectrum inside this set (diagonalisable) -/
theorem Pord_annihilated :
    (Pord - (1 : ℚ) • 1) * (Pord - (13 / 14 : ℚ) • 1) * (Pord - (25 / 28 : ℚ) • 1) * (Pord - (23 / 28 : ℚ) • 1) = 0 := by
  decide +kernel

/-- multiplicities `1, 1, 2, 2` via traces of the powers `0..3` (a Vandermonde system with distinct nodes) -/
theorem Pord_traces : ∀ k < 4, Matrix.trace (Pord ^ k) =
    1 + (13 / 14 : ℚ) ^ k + 2 * (25 / 28 : ℚ) ^ k + 2 * (23 / 28 : ℚ) ^ k := by
  decide +kernel

/-- an eigenvector for `13/14` orthogonal to the constants: the sign of the first coordinate -/
theorem Pord_eigvec :
    Pord.mulVec (fun x : St => if x.1 = 0 then (1 : ℚ) else -1) = (13 / 14 : ℚ) • (fun x : St => if x.1 = 0 then (1 : ℚ) else -1) := by
  decide +kernel

end CurveballLean

#print axioms CurveballLean.core_first_time
#print axioms CurveballLean.six_labels_first_time
#print axioms CurveballLean.P6_tv
#print axioms CurveballLean.LL_RR_comm
#print axioms CurveballLean.ordinary_53
#print axioms CurveballLean.fixed_p_19
#print axioms CurveballLean.sched_16
#print axioms CurveballLean.sched_17_only
#print axioms CurveballLean.sched_17_ten_seven
#print axioms CurveballLean.Pord_annihilated
#print axioms CurveballLean.Pord_traces
#print axioms CurveballLean.Pord_eigvec
