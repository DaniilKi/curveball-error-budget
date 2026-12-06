import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Tauto

/-!
# Forced structure from a degree-sum identity (the counting step of Lemma 3)

Paper, Lemma 3: if `V = K ⊔ I ⊔ B` and `Σ_K d - Σ_I d = k(k-1) + k|B|` then in every realization `K` is a clique,
`I` is independent, `K` is joined to `B` and `I` has no neighbour in `B`.

Here the statement is proved for an arbitrary symmetric `{0,1}`-valued matrix `e` with zero diagonal (the adjacency
matrix), with row sums in place of degrees.  The graph form (row sums = `deg`) is NOT in Lean (the graph-level statement is Lemma 3 of the paper; its `|U|=1` case is `CurveballTheorem1.lean`; the abstract product step, `Qk_product`, is in the first part of `CurveballTheorem1.lean`).
Toolchain: Lean 4.35.0-rc3, Mathlib revision c55e6e786f49471c72fbddbec5415808896aec1e (inputRev in the lake manifest of the project used by tools/leanrun.sh).
-/

open Finset

namespace CurveballLean

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem sum_split3 (K I : Finset V) (hKI : Disjoint K I) (f : V → ℤ) :
    ∑ w, f w = ∑ w ∈ K, f w + ∑ w ∈ I, f w + ∑ w ∈ univ.filter (fun w => w ∉ K ∧ w ∉ I), f w := by
  have h1 : (univ : Finset V) = K ∪ I ∪ univ.filter (fun w => w ∉ K ∧ w ∉ I) := by
    ext w; simp only [mem_univ, mem_union, mem_filter, true_and]; tauto
  have d2 : Disjoint (K ∪ I) (univ.filter (fun w => w ∉ K ∧ w ∉ I)) := by
    rw [Finset.disjoint_left]
    intro w hw hwB
    simp only [mem_filter, mem_univ, true_and] at hwB
    rcases mem_union.1 hw with h | h <;> tauto
  rw [Finset.sum_congr h1 (fun _ _ => rfl), Finset.sum_union d2, Finset.sum_union hKI]

theorem forced_abstract (K I : Finset V) (hKI : Disjoint K I) (e : V → V → ℤ)
    (h0 : ∀ v w, 0 ≤ e v w) (h1 : ∀ v w, e v w ≤ 1) (hs : ∀ v w, e v w = e w v) (hd : ∀ v, e v v = 0)
    (hdeg : ∑ v ∈ K, ∑ w, e v w =
      ∑ v ∈ I, ∑ w, e v w + (K.card : ℤ) * ((K.card : ℤ) - 1) +
        (K.card : ℤ) * ((univ.filter (fun w => w ∉ K ∧ w ∉ I)).card : ℤ)) :
    (∀ v ∈ K, ∀ w ∈ K, v ≠ w → e v w = 1) ∧
    (∀ v ∈ K, ∀ w, w ∉ K → w ∉ I → e v w = 1) ∧
    (∀ v ∈ I, ∀ w, w ∉ K → e v w = 0) := by
  set B := univ.filter (fun w => w ∉ K ∧ w ∉ I) with hB
  have eK : ∀ v, ∑ w, e v w = ∑ w ∈ K, e v w + ∑ w ∈ I, e v w + ∑ w ∈ B, e v w :=
    fun v => sum_split3 K I hKI (e v)
  simp only [eK] at hdeg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib] at hdeg
  have hX : ∑ v ∈ K, ∑ w ∈ I, e v w = ∑ v ∈ I, ∑ w ∈ K, e v w := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun _ _ => Finset.sum_congr rfl (fun _ _ => hs _ _))
  -- bounds
  have bKKterm : ∀ v ∈ K, ∑ w ∈ K, e v w ≤ (K.card : ℤ) - 1 := by
    intro v hv
    have hc : 1 ≤ K.card := Finset.card_pos.2 ⟨v, hv⟩
    have : ∑ w ∈ K, e v w = ∑ w ∈ K.erase v, e v w := by
      rw [← Finset.add_sum_erase K _ hv, hd v, zero_add]
    rw [this]
    calc ∑ w ∈ K.erase v, e v w ≤ ∑ w ∈ K.erase v, (1 : ℤ) := Finset.sum_le_sum (fun w _ => h1 v w)
      _ = ((K.erase v).card : ℤ) := by simp
      _ = (K.card : ℤ) - 1 := by rw [Finset.card_erase_of_mem hv]; omega
  have bKBterm : ∀ v ∈ K, ∑ w ∈ B, e v w ≤ (B.card : ℤ) := by
    intro v hv
    calc ∑ w ∈ B, e v w ≤ ∑ w ∈ B, (1 : ℤ) := Finset.sum_le_sum (fun w _ => h1 v w)
      _ = (B.card : ℤ) := by simp
  have bKK : ∑ v ∈ K, ∑ w ∈ K, e v w ≤ (K.card : ℤ) * ((K.card : ℤ) - 1) := by
    calc ∑ v ∈ K, ∑ w ∈ K, e v w ≤ ∑ v ∈ K, ((K.card : ℤ) - 1) := Finset.sum_le_sum bKKterm
      _ = (K.card : ℤ) * ((K.card : ℤ) - 1) := by simp; ring
  have bKB : ∑ v ∈ K, ∑ w ∈ B, e v w ≤ (K.card : ℤ) * (B.card : ℤ) := by
    calc ∑ v ∈ K, ∑ w ∈ B, e v w ≤ ∑ v ∈ K, (B.card : ℤ) := Finset.sum_le_sum bKBterm
      _ = (K.card : ℤ) * (B.card : ℤ) := by simp
  have nII : 0 ≤ ∑ v ∈ I, ∑ w ∈ I, e v w := Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => h0 v w))
  have nIB : 0 ≤ ∑ v ∈ I, ∑ w ∈ B, e v w := Finset.sum_nonneg (fun v _ => Finset.sum_nonneg (fun w _ => h0 v w))
  have eII : ∑ v ∈ I, ∑ w ∈ I, e v w = 0 := by linarith
  have eIB : ∑ v ∈ I, ∑ w ∈ B, e v w = 0 := by linarith
  have eKK : ∑ v ∈ K, ∑ w ∈ K, e v w = (K.card : ℤ) * ((K.card : ℤ) - 1) := by linarith
  have eKB : ∑ v ∈ K, ∑ w ∈ B, e v w = (K.card : ℤ) * (B.card : ℤ) := by linarith
  refine ⟨?_, ?_, ?_⟩
  · -- K is a clique
    intro v hv w hw hvw
    have hout : ∑ v ∈ K, ∑ w ∈ K, e v w = ∑ v ∈ K, ((K.card : ℤ) - 1) := by
      rw [eKK]; simp; ring
    have hin := (Finset.sum_eq_sum_iff_of_le bKKterm).1 hout v hv
    have hin' : ∑ w ∈ K.erase v, e v w = ∑ w ∈ K.erase v, (1 : ℤ) := by
      have hc : 1 ≤ K.card := Finset.card_pos.2 ⟨v, hv⟩
      have h2 : ∑ w ∈ K, e v w = ∑ w ∈ K.erase v, e v w := by
        rw [← Finset.add_sum_erase K _ hv, hd v, zero_add]
      rw [← h2, hin]; simp [Finset.card_erase_of_mem hv]; omega
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ => h1 v w)).1 hin' w (Finset.mem_erase.2 ⟨hvw.symm, hw⟩)
  · -- K joined to B
    intro v hv w hwK hwI
    have hwB : w ∈ B := by simp [hB, hwK, hwI]
    have hout : ∑ v ∈ K, ∑ w ∈ B, e v w = ∑ v ∈ K, (B.card : ℤ) := by rw [eKB]; simp
    have hin := (Finset.sum_eq_sum_iff_of_le bKBterm).1 hout v hv
    have hin' : ∑ w ∈ B, e v w = ∑ w ∈ B, (1 : ℤ) := by rw [hin]; simp
    exact (Finset.sum_eq_sum_iff_of_le (fun w _ => h1 v w)).1 hin' w hwB
  · -- I has no neighbour outside K
    intro v hv w hwK
    by_cases hwI : w ∈ I
    · have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => Finset.sum_nonneg (fun w _ => h0 v w))).1 eII v hv
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => h0 v w)).1 this w hwI
    · have hwB : w ∈ B := by simp [hB, hwK, hwI]
      have := (Finset.sum_eq_zero_iff_of_nonneg
        (fun v _ => Finset.sum_nonneg (fun w _ => h0 v w))).1 eIB v hv
      exact (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => h0 v w)).1 this w hwB

end CurveballLean

#print axioms CurveballLean.forced_abstract
