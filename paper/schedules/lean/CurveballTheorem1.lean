import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Rat.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option

/-!
# The Curveball kernel on labelled graphs (Lean model) : definitions, Lemma 0, abstract product lemma

Paper: "Exact time changes for Curveball shuffles".

## The model (trust boundary)

* A graph is a `SimpleGraph V` on a finite vertex type `V`; `deg G v` is its degree.
* `InOmega d G` : `G` has degree vector `d` (the state space `Ω_d`).
* `SameFibre i j G H` : the *fibre relation* of the pair `{i,j}`: `G` and `H` agree on all edges not meeting
  `{i,j}`, on the edge `ij`, and every outside vertex `x` has, in `H`, the same set of neighbours inside `{i,j}`
  up to... precisely: `x` is adjacent to `i` or `j` in `G` iff in `H`, and adjacent to both in `G` iff in `H`.
  This is the description "the graphs that agree with `G` away from `i,j`, on `ij`, on `N_i ∩ N_j` and on
  `N_i ∪ N_j`" of Section 1 of the paper; the redistribution description (draw a uniform `s`-subset of
  `E = N_i Δ N_j` for `i`) is equivalent to it and is NOT re-proved in Lean (it is checked by exact
  computation: `checks/independent_rebuild.py`, `test_equivalence_and_lemma0`).
* `Q d i j G H` = the pair update: jump to a uniform element of the fibre of `G` inside `Ω_d`
  (`1/|fibre|` if `H` is in it, else `0`).
* `P d G H` = the ordinary Curveball kernel: uniform ordered pair of distinct labels `(i,j)` followed by `Q`.
  (`Q d i j = Q d j i` is proved (`Q_comm`), so this equals the uniform *unordered* pair of the paper.)
  `P` is meaningful for `G, H ∈ Ω_d`.

Not modelled here: irreducibility of the chain (for `gap = 1 - λ₂` with `1` simple), laziness conventions of
other chains, real-valued probabilities (all kernels are `ℚ`-valued).

Paper statements: Section 1 definitions; **Lemma 0** (`Q_nested`).
-/

open Finset
open scoped Classical

namespace CurveballLean

noncomputable section

/-! ## Abstract kernel of an equivalence-type relation, and the product lemma -/
section abstract
variable {α β γ : Type*}

/-- uniform jump inside the `R`-class of `G`, restricted to the state set `S` -/
def Qk (S : α → Prop) (R : α → α → Prop) (G H : α) : ℚ :=
  if S H ∧ R G H then 1 / (Nat.card {H' // S H' ∧ R G H'} : ℚ) else 0

/-- If the state set is a product (`f, g` coordinates) and the relation is "relation in the first coordinate,
equality in the second", then the jump kernel is the product of the first-coordinate kernel with the identity. -/
theorem Qk_product (S : α → Prop) (S₁ : β → Prop) (S₂ : γ → Prop) (f : α → β) (g : α → γ)
    (R : α → α → Prop) (R₁ : β → β → Prop)
    (hinj : ∀ x y, S x → S y → f x = f y → g x = g y → x = y)
    (hsurj : ∀ b c, S₁ b → S₂ c → ∃ x, S x ∧ f x = b ∧ g x = c)
    (hmaps : ∀ x, S x → S₁ (f x) ∧ S₂ (g x))
    (hR : ∀ x y, S x → S y → (R x y ↔ R₁ (f x) (f y) ∧ g x = g y))
    {x y : α} (hx : S x) (hy : S y) :
    Qk S R x y = if g x = g y then Qk S₁ R₁ (f x) (f y) else 0 := by
  have hcard : Nat.card {H' // S H' ∧ R x H'} = Nat.card {b // S₁ b ∧ R₁ (f x) b} := by
    refine Nat.card_congr (Equiv.ofBijective
      (fun H' : {H' // S H' ∧ R x H'} =>
        (⟨f H'.1, (hmaps _ H'.2.1).1, ((hR _ _ hx H'.2.1).1 H'.2.2).1⟩ : {b // S₁ b ∧ R₁ (f x) b}))
      ⟨?_, ?_⟩)
    · rintro ⟨H1, h1s, h1r⟩ ⟨H2, h2s, h2r⟩ h
      have h' : f H1 = f H2 := congrArg Subtype.val h
      have g1 := ((hR _ _ hx h1s).1 h1r).2
      have g2 := ((hR _ _ hx h2s).1 h2r).2
      exact Subtype.ext (hinj _ _ h1s h2s h' (g1.symm.trans g2))
    · rintro ⟨b, hbs, hbr⟩
      obtain ⟨H', hHs, hfH, hgH⟩ := hsurj b (g x) hbs (hmaps x hx).2
      refine ⟨⟨H', hHs, (hR _ _ hx hHs).2 ⟨by rw [hfH]; exact hbr, hgH.symm⟩⟩, ?_⟩
      exact Subtype.ext hfH
  unfold Qk
  by_cases h : g x = g y
  · rw [if_pos h, hcard]
    have : (S y ∧ R x y) ↔ (S₁ (f y) ∧ R₁ (f x) (f y)) := by
      constructor
      · rintro ⟨_, hr⟩; exact ⟨(hmaps y hy).1, ((hR _ _ hx hy).1 hr).1⟩
      · rintro ⟨_, hr⟩; exact ⟨hy, (hR _ _ hx hy).2 ⟨hr, h⟩⟩
    simp only [this]
  · rw [if_neg h]
    have : ¬ (S y ∧ R x y) := fun ⟨_, hr⟩ => h ((hR _ _ hx hy).1 hr).2
    simp [this]

end abstract

/-! ## Graphs, fibres, the kernel -/
section graph
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- degree of `v` in `G` -/
def deg (G : SimpleGraph V) (v : V) : ℕ := (univ.filter fun w => G.Adj v w).card

/-- `G ∈ Ω_d` : `G` has degree vector `d` -/
def InOmega (d : V → ℕ) (G : SimpleGraph V) : Prop := ∀ v, deg G v = d v

/-- fibre relation of the pair `{i,j}` -/
def SameFibre (i j : V) (G H : SimpleGraph V) : Prop :=
  (∀ x y, x ≠ i → x ≠ j → y ≠ i → y ≠ j → (G.Adj x y ↔ H.Adj x y)) ∧
  (G.Adj i j ↔ H.Adj i j) ∧
  (∀ x, x ≠ i → x ≠ j → (G.Adj i x ∨ G.Adj j x ↔ H.Adj i x ∨ H.Adj j x)) ∧
  (∀ x, x ≠ i → x ≠ j → (G.Adj i x ∧ G.Adj j x ↔ H.Adj i x ∧ H.Adj j x))

/-- pair update at `(i,j)`: uniform jump inside the fibre, within `Ω_d` -/
def Q (d : V → ℕ) (i j : V) (G H : SimpleGraph V) : ℚ := Qk (InOmega d) (SameFibre i j) G H

/-- ordinary Curveball kernel: uniform ordered pair of distinct labels, then the pair update -/
def P (d : V → ℕ) (G H : SimpleGraph V) : ℚ :=
  (∑ i, ∑ j, if i = j then 0 else Q d i j G H) / ((Fintype.card V : ℚ) * ((Fintype.card V : ℚ) - 1))

theorem SameFibre.refl (i j : V) (G : SimpleGraph V) : SameFibre i j G G :=
  ⟨fun _ _ _ _ _ _ => Iff.rfl, Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl⟩

theorem SameFibre.swap {i j : V} {G H : SimpleGraph V} (h : SameFibre i j G H) : SameFibre j i G H := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨fun x y a b c e => h1 x y b a e c, ?_, fun x a b => ?_, fun x a b => ?_⟩
  · rw [G.adj_comm, H.adj_comm]; exact h2
  · have := h3 x b a; tauto
  · have := h4 x b a; tauto

theorem sameFibre_comm (i j : V) : SameFibre i j = SameFibre j i := by
  funext G H
  exact propext ⟨SameFibre.swap, SameFibre.swap⟩

theorem Q_comm (d : V → ℕ) (i j : V) : Q d i j = Q d j i := by
  funext G H
  unfold Q
  rw [sameFibre_comm i j]

/-- outside neighbourhood of `i` with respect to the pair `{i,j}` -/
def outN (X : SimpleGraph V) (i j : V) : Finset V := univ.filter fun x => x ≠ i ∧ x ≠ j ∧ X.Adj i x

theorem mem_outN {X : SimpleGraph V} {i j x : V} : x ∈ outN X i j ↔ x ≠ i ∧ x ≠ j ∧ X.Adj i x := by
  simp [outN]

theorem deg_split (G : SimpleGraph V) {i j : V} (hij : i ≠ j) :
    deg G i = (outN G i j).card + if G.Adj i j then 1 else 0 := by
  unfold deg
  by_cases h : G.Adj i j
  · have : (univ.filter fun w => G.Adj i w) = insert j (outN G i j) := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_insert, mem_outN]
      constructor
      · intro hx
        by_cases hxj : x = j
        · exact Or.inl hxj
        · exact Or.inr ⟨(G.ne_of_adj hx).symm, hxj, hx⟩
      · rintro (rfl | ⟨_, _, hx⟩)
        · exact h
        · exact hx
    rw [this, Finset.card_insert_of_notMem (by simp [mem_outN])]
    simp [h]
  · have : (univ.filter fun w => G.Adj i w) = outN G i j := by
      ext x
      simp only [mem_filter, mem_univ, true_and, mem_outN]
      constructor
      · intro hx
        refine ⟨(G.ne_of_adj hx).symm, ?_, hx⟩
        rintro rfl; exact h hx
      · rintro ⟨_, _, hx⟩; exact hx
    rw [this]; simp [h]

/-- **Lemma 0 (nested lists)**, graph form: if every outside neighbour of `i` is a neighbour of `j`, the fibre of
`G` in `Ω_d` is `{G}`. -/
theorem fibre_eq_of_nested {d : V → ℕ} {i j : V} (hij : i ≠ j) {G H : SimpleGraph V}
    (hG : InOmega d G) (hH : InOmega d H) (hs : SameFibre i j G H)
    (hsub : ∀ x, x ≠ i → x ≠ j → G.Adj i x → G.Adj j x) : H = G := by
  obtain ⟨h1, h2, h3, h4⟩ := hs
  have hcI : (outN H i j).card = (outN G i j).card := by
    have a := deg_split G hij
    have b := deg_split H hij
    rw [hG i] at a; rw [hH i] at b
    by_cases hg : G.Adj i j
    · have hh := h2.1 hg
      simp [hg, hh] at a b; omega
    · have hh : ¬ H.Adj i j := fun hh => hg (h2.2 hh)
      simp [hg, hh] at a b; omega
  have hcJ : (outN H j i).card = (outN G j i).card := by
    have a := deg_split G hij.symm
    have b := deg_split H hij.symm
    rw [hG j] at a; rw [hH j] at b
    by_cases hg : G.Adj j i
    · have hh : H.Adj j i := by rw [H.adj_comm]; exact h2.1 (by rwa [G.adj_comm])
      simp [hg, hh] at a b; omega
    · have hh : ¬ H.Adj j i := fun hh => hg (by rw [G.adj_comm]; exact h2.2 (by rwa [H.adj_comm]))
      simp [hg, hh] at a b; omega
  have S1 : outN G i j ⊆ outN H i j := by
    intro x hx
    rw [mem_outN] at hx ⊢
    obtain ⟨a, b, c⟩ := hx
    exact ⟨a, b, ((h4 x a b).1 ⟨c, hsub x a b c⟩).1⟩
  have S2 : outN H j i ⊆ outN G j i := by
    intro x hx
    rw [mem_outN] at hx ⊢
    obtain ⟨a, b, c⟩ := hx
    refine ⟨a, b, ?_⟩
    have := (h3 x b a).2 (Or.inr c)
    rcases this with h | h
    · exact hsub x b a h
    · exact h
  have E1 : outN G i j = outN H i j := Finset.eq_of_subset_of_card_le S1 (by omega)
  have E2 : outN H j i = outN G j i := Finset.eq_of_subset_of_card_le S2 (by omega)
  have EH1 : ∀ x, x ≠ i → x ≠ j → (H.Adj i x ↔ G.Adj i x) := by
    intro x a b
    have := Finset.ext_iff.1 E1 x
    simp only [mem_outN] at this
    constructor
    · intro h; exact (this.2 ⟨a, b, h⟩).2.2
    · intro h; exact (this.1 ⟨a, b, h⟩).2.2
  have EH2 : ∀ x, x ≠ i → x ≠ j → (H.Adj j x ↔ G.Adj j x) := by
    intro x a b
    have := Finset.ext_iff.1 E2 x
    simp only [mem_outN] at this
    constructor
    · intro h; exact (this.1 ⟨b, a, h⟩).2.2
    · intro h; exact (this.2 ⟨b, a, h⟩).2.2
  ext x y
  by_cases hxi : x = i
  · subst hxi
    by_cases hyi : y = x
    · subst hyi; simp
    by_cases hyj : y = j
    · subst hyj; exact h2.symm
    · exact EH1 y hyi hyj
  by_cases hxj : x = j
  · subst hxj
    by_cases hyi : y = i
    · subst hyi; rw [H.adj_comm, G.adj_comm]; exact h2.symm
    by_cases hyj : y = x
    · subst hyj; simp
    · exact EH2 y hyi hyj
  by_cases hyi : y = i
  · subst hyi; rw [H.adj_comm, G.adj_comm]; exact EH1 x hxi hxj
  by_cases hyj : y = j
  · subst hyj; rw [H.adj_comm, G.adj_comm]; exact EH2 x hxi hxj
  · exact (h1 x y hxi hxj hyi hyj).symm

/-- graph form of **Lemma 0**: a pair update with nested outside neighbourhoods is the identity on `Ω_d`. -/
theorem Q_nested {d : V → ℕ} {i j : V} (hij : i ≠ j) {G : SimpleGraph V} (hG : InOmega d G)
    (hsub : ∀ x, x ≠ i → x ≠ j → G.Adj i x → G.Adj j x) (H : SimpleGraph V) :
    Q d i j G H = if H = G then 1 else 0 := by
  unfold Q Qk
  have hcard : Nat.card {H' // InOmega d H' ∧ SameFibre i j G H'} = 1 := by
    rw [Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun a b => Subtype.ext ?_⟩, ⟨⟨G, hG, SameFibre.refl i j G⟩⟩⟩
    exact (fibre_eq_of_nested hij hG a.2.1 a.2.2 hsub).trans (fibre_eq_of_nested hij hG b.2.1 b.2.2 hsub).symm
  rw [hcard]
  by_cases h : H = G
  · subst h; simp [hG, SameFibre.refl]
  · have : ¬ (InOmega d H ∧ SameFibre i j G H) := fun ⟨a, b⟩ => h (fibre_eq_of_nested hij hG a b hsub)
    simp [this, h]

theorem Q_nested' {d : V → ℕ} {i j : V} (hij : i ≠ j) {G : SimpleGraph V} (hG : InOmega d G)
    (hsub : ∀ x, x ≠ i → x ≠ j → G.Adj j x → G.Adj i x) (H : SimpleGraph V) :
    Q d i j G H = if H = G then 1 else 0 := by
  rw [Q_comm]; exact Q_nested hij.symm hG (fun x a b h => hsub x b a h) H

end graph

end

end CurveballLean


/-!
# Theorem 1 (forced vertex), graph level

Paper: Theorem 1.  Labels are `Option W`, the forced vertex is `none` (this is no loss of generality: `P_d`
only depends on the isomorphism type of the labelled setting).  `c = False` is the case `d_v = 0`, `c = True`
the case `d_v = n - 1 = card W`.  `res G = G - v`, `dres` is the degree vector `d'` of the paper.

Statements proved:
* `forced_vertex_bijection` : `G ↦ G - v` is a bijection `Ω_d → Ω_{d'}` (injective, surjective).
* `forced_vertex_kernel` : for `G, H ∈ Ω_d` and `m = card W ≥ 2`,
  `P d G H = (1 - α) [H = G] + α P d' (G - v) (H - v)`, `α = (n-2)/n = (m-1)/(m+1)`.
* `forced_vertex_isolated`, `forced_vertex_dominating` : the two cases, hypotheses `d_v = 0`, `d_v = n-1`.

Trust boundary: `Q` is the fibre average of the fibre model in the first part of this file (paper Section 1 says it equals the redistribution
rule; that equivalence is checked by exact computation, not here).  The paper's `n >= 3` is `m >= 2`.
-/

namespace CurveballLean
open scoped Classical
noncomputable section

section forced
variable {W : Type*} [Fintype W] [DecidableEq W]

/-- adjacency on `Option W`: `H` on `W`, and `none` adjacent to every `some a` iff `c`. -/
def extAdj (c : Prop) (H : SimpleGraph W) : Option W → Option W → Prop
  | some a, some b => H.Adj a b
  | none, some _ => c
  | some _, none => c
  | none, none => False

def extG (c : Prop) (H : SimpleGraph W) : SimpleGraph (Option W) where
  Adj := extAdj c H
  symm := ⟨fun a b h => by
    rcases a with _ | a <;> rcases b with _ | b <;> simp only [extAdj] at h ⊢ <;>
      first | exact h | exact (H.adj_comm _ _).1 h⟩
  loopless := ⟨fun a h => by
    rcases a with _ | a
    · exact h
    · exact H.irrefl h⟩

/-- the vertex `none` is joined to all (`c`) or to none (`¬c`) -/
def Forced (c : Prop) (G : SimpleGraph (Option W)) : Prop := ∀ w, G.Adj none (some w) ↔ c

/-- `G - v` -/
def res (G : SimpleGraph (Option W)) : SimpleGraph W := G.comap some

/-- the degree vector `d'` of Theorem 1 -/
def dres (c : Prop) (d : Option W → ℕ) : W → ℕ := fun w => d (some w) - (if c then 1 else 0)

theorem forced_swap {c : Prop} {G : SimpleGraph (Option W)} (hF : Forced c G) (a : W) :
    G.Adj (some a) none ↔ c := by
  rw [G.adj_comm]; exact hF a

theorem ext_res {c : Prop} {G : SimpleGraph (Option W)} (hF : Forced c G) : extG c (res G) = G := by
  refine SimpleGraph.ext (funext fun x => funext fun y => propext ?_)
  rcases x with _ | x <;> rcases y with _ | y
  · exact ⟨fun h => False.elim h, fun h => (G.irrefl h).elim⟩
  · exact (hF y).symm
  · exact (forced_swap hF x).symm
  · exact Iff.rfl

theorem res_ext (c : Prop) (H : SimpleGraph W) : res (extG c H) = H :=
  SimpleGraph.ext (funext fun a => funext fun b => rfl)

theorem forced_ext (c : Prop) (H : SimpleGraph W) : Forced c (extG c H) := fun _ => Iff.rfl

theorem deg_some {c : Prop} {G : SimpleGraph (Option W)} (hF : Forced c G) (w : W) :
    deg G (some w) = deg (res G) w + (if c then 1 else 0) := by
  unfold deg
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option]
  have h := forced_swap hF w
  have : (if G.Adj (some w) none then 1 else 0 : ℕ) = if c then 1 else 0 := by
    by_cases hc : c <;> simp [h, hc]
  rw [this, add_comm]
  rfl

theorem deg_none (G : SimpleGraph (Option W)) :
    deg G none = (Finset.univ.filter fun w : W => G.Adj none (some w)).card := by
  unfold deg
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_option]
  have : ¬ G.Adj none none := G.irrefl
  simp [this]

theorem forced_of_deg_zero {G : SimpleGraph (Option W)} (h : deg G none = 0) : Forced False G := by
  intro w
  rw [deg_none, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
  exact ⟨fun hw => absurd hw (h (Finset.mem_univ w)), False.elim⟩

theorem forced_of_deg_full {G : SimpleGraph (Option W)} (h : deg G none = Fintype.card W) : Forced True G := by
  intro w
  rw [deg_none] at h
  have := Finset.eq_univ_of_card _ h
  have hw : w ∈ (Finset.univ.filter fun w : W => G.Adj none (some w)) := by rw [this]; exact Finset.mem_univ w
  simpa using hw

theorem inOmega_res {c : Prop} {d : Option W → ℕ} {G : SimpleGraph (Option W)} (hF : Forced c G)
    (hG : InOmega d G) : InOmega (dres c d) (res G) := by
  intro w
  have h1 := deg_some hF w
  rw [hG (some w)] at h1
  unfold dres
  by_cases hc : c <;> simp only [hc, if_true, if_false] at h1 ⊢ <;> omega

theorem deg_ext_some (c : Prop) (H : SimpleGraph W) (w : W) :
    deg (extG c H) (some w) = deg H w + (if c then 1 else 0) := by
  have := deg_some (forced_ext c H) w
  rwa [res_ext] at this

theorem deg_ext_none (c : Prop) (H : SimpleGraph W) :
    deg (extG c H) none = if c then Fintype.card W else 0 := by
  rw [deg_none]
  by_cases hc : c
  · rw [if_pos hc]
    have : (Finset.univ.filter fun w : W => (extG c H).Adj none (some w)) = Finset.univ := by
      ext w; simp [extG, extAdj, hc]
    rw [this]; simp
  · rw [if_neg hc]
    have : (Finset.univ.filter fun w : W => (extG c H).Adj none (some w)) = ∅ := by
      ext w; simp [extG, extAdj, hc]
    rw [this]; simp

theorem inOmega_ext {c : Prop} {d : Option W → ℕ} {H : SimpleGraph W}
    (hdn : d none = if c then Fintype.card W else 0) (hd1 : ∀ w, (if c then 1 else 0) ≤ d (some w))
    (hH : InOmega (dres c d) H) : InOmega d (extG c H) := by
  intro x
  rcases x with _ | w
  · rw [deg_ext_none, hdn]
  · rw [deg_ext_some, hH w]
    have := hd1 w
    unfold dres
    by_cases hc : c <;> simp only [hc, if_true, if_false] at this ⊢ <;> omega

theorem sameFibre_res {c : Prop} {G H : SimpleGraph (Option W)} (hF : Forced c G) (hF' : Forced c H) (i j : W) :
    SameFibre (some i) (some j) G H ↔ SameFibre i j (res G) (res H) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨fun x y a b c' e => h1 (some x) (some y) (by simpa using a) (by simpa using b) (by simpa using c')
      (by simpa using e), h2, fun x a b => h3 (some x) (by simpa using a) (by simpa using b),
      fun x a b => h4 (some x) (by simpa using a) (by simpa using b)⟩
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, h2, ?_, ?_⟩
    · intro x y a b c' e
      rcases x with _ | x <;> rcases y with _ | y
      · exact ⟨fun h => (G.irrefl h).elim, fun h => (H.irrefl h).elim⟩
      · exact (hF y).trans (hF' y).symm
      · rw [G.adj_comm, H.adj_comm]; exact (hF x).trans (hF' x).symm
      · exact h1 x y (by simpa using a) (by simpa using b) (by simpa using c') (by simpa using e)
    · intro x a b
      rcases x with _ | x
      · rw [forced_swap hF i, forced_swap hF j, forced_swap hF' i, forced_swap hF' j]
      · exact h3 x (by simpa using a) (by simpa using b)
    · intro x a b
      rcases x with _ | x
      · rw [forced_swap hF i, forced_swap hF j, forced_swap hF' i, forced_swap hF' j]
      · exact h4 x (by simpa using a) (by simpa using b)

variable {c : Prop} {d : Option W → ℕ}

theorem forced_vertex_bijection (hdn : d none = if c then Fintype.card W else 0)
    (hforced : ∀ G, InOmega d G → Forced c G) :
    (∀ G H, InOmega d G → InOmega d H → res G = res H → G = H) ∧
    (∀ G, InOmega d G → InOmega (dres c d) (res G)) ∧
    (∀ B, InOmega (dres c d) B → (∀ w, (if c then 1 else 0) ≤ d (some w)) →
      ∃ G, InOmega d G ∧ res G = B) := by
  refine ⟨fun G H hG hH h => ?_, fun G hG => inOmega_res (hforced G hG) hG, fun B hB hd1 => ?_⟩
  · rw [← ext_res (hforced G hG), ← ext_res (hforced H hH), h]
  · exact ⟨extG c B, inOmega_ext hdn hd1 hB, res_ext c B⟩

theorem Q_res (hdn : d none = if c then Fintype.card W else 0) (hforced : ∀ G, InOmega d G → Forced c G)
    (hd1 : ∀ w, (if c then 1 else 0) ≤ d (some w)) {G H : SimpleGraph (Option W)} (hG : InOmega d G)
    (hH : InOmega d H) (i j : W) :
    Q d (some i) (some j) G H = Q (dres c d) i j (res G) (res H) := by
  have hinj : ∀ x y, InOmega d x → InOmega d y → res x = res y → () = () → x = y := by
    intro x y hx hy hxy _
    rw [← ext_res (hforced x hx), ← ext_res (hforced y hy), hxy]
  have hsurj : ∀ b (c' : Unit), InOmega (dres c d) b → True → ∃ x, InOmega d x ∧ res x = b ∧ () = c' := by
    intro b c' hb _
    exact ⟨extG c b, inOmega_ext hdn hd1 hb, res_ext c b, rfl⟩
  have hmaps : ∀ x, InOmega d x → InOmega (dres c d) (res x) ∧ True :=
    fun x hx => ⟨inOmega_res (hforced x hx) hx, trivial⟩
  have hR : ∀ x y, InOmega d x → InOmega d y →
      (SameFibre (some i) (some j) x y ↔ SameFibre i j (res x) (res y) ∧ () = ()) := by
    intro x y hx hy
    rw [sameFibre_res (hforced x hx) (hforced y hy)]
    exact ⟨fun h => ⟨h, rfl⟩, fun h => h.1⟩
  have := Qk_product (InOmega d) (InOmega (dres c d)) (fun _ : Unit => True) res (fun _ => ())
    (SameFibre (some i) (some j)) (SameFibre i j) hinj
    (fun b c' hb hc' => hsurj b c' hb hc') hmaps hR hG hH
  unfold Q
  rw [this]
  simp

theorem Q_none_some (hforced : ∀ G, InOmega d G → Forced c G) {G : SimpleGraph (Option W)} (hG : InOmega d G)
    (b : W) (H : SimpleGraph (Option W)) :
    Q d none (some b) G H = (if H = G then 1 else 0) ∧ Q d (some b) none G H = (if H = G then 1 else 0) := by
  have hF := hforced G hG
  by_cases hc : c
  · have h2 : Q d (some b) none G H = if H = G then 1 else 0 := by
      refine Q_nested (by simp) hG ?_ H
      intro x _ hx0 _
      rcases x with _ | x
      · exact absurd rfl hx0
      · exact (hF x).2 hc
    exact ⟨by rw [Q_comm]; exact h2, h2⟩
  · have h1 : Q d none (some b) G H = if H = G then 1 else 0 := by
      refine Q_nested (by simp) hG ?_ H
      intro x hx0 _ h
      rcases x with _ | x
      · exact absurd rfl hx0
      · exact absurd ((hF x).1 h) hc
    exact ⟨h1, by rw [Q_comm]; exact h1⟩

/-- **Theorem 1 (graph level)**: `P_d = (1-α) Id + α P_{d'}` on `Ω_d ≅ Ω_{d'}`, `α = (n-2)/n`, `n = m+1`. -/
theorem forced_vertex_kernel (hdn : d none = if c then Fintype.card W else 0)
    (hforced : ∀ G, InOmega d G → Forced c G) (hm : 2 ≤ Fintype.card W)
    {G H : SimpleGraph (Option W)} (hG : InOmega d G) (hH : InOmega d H) :
    P d G H = (1 - ((Fintype.card W : ℚ) - 1) / ((Fintype.card W : ℚ) + 1)) * (if H = G then 1 else 0)
      + ((Fintype.card W : ℚ) - 1) / ((Fintype.card W : ℚ) + 1) * P (dres c d) (res G) (res H) := by
  have hd1 : ∀ w, (if c then 1 else 0) ≤ d (some w) := by
    intro w
    have h := deg_some (hforced G hG) w
    rw [hG (some w)] at h
    omega
  set δ : ℚ := if H = G then 1 else 0 with hδ
  have e1 : ∀ b : W, (if (none : Option W) = some b then (0 : ℚ) else Q d none (some b) G H) = δ := by
    intro b; simp [hδ, (Q_none_some hforced hG b H).1]
  have e2 : ∀ a : W, (∑ j : Option W, if some a = j then (0 : ℚ) else Q d (some a) j G H) =
      δ + ∑ b : W, if a = b then (0 : ℚ) else Q (dres c d) a b (res G) (res H) := by
    intro a
    rw [Fintype.sum_option]
    have h3 : ∀ b : W, (if some a = some b then (0 : ℚ) else Q d (some a) (some b) G H) =
        if a = b then 0 else Q (dres c d) a b (res G) (res H) := by
      intro b
      by_cases hab : a = b
      · simp [hab]
      · simp [hab, Q_res hdn hforced hd1 hG hH a b]
    simp only [h3]
    simp [hδ, (Q_none_some hforced hG a H).2]
  set m : ℚ := (Fintype.card W : ℚ) with hmdef
  have hT : (∑ i : Option W, ∑ j : Option W, if i = j then (0 : ℚ) else Q d i j G H) =
      2 * m * δ + ∑ a : W, ∑ b : W, if a = b then (0 : ℚ) else Q (dres c d) a b (res G) (res H) := by
    rw [Fintype.sum_option]
    simp only [e2]
    rw [Fintype.sum_option (f := fun j => if (none : Option W) = j then (0 : ℚ) else Q d none j G H)]
    simp only [e1]
    simp [Finset.sum_add_distrib, hmdef]
    ring
  have hm2 : (2 : ℚ) ≤ m := by rw [hmdef]; exact_mod_cast hm
  unfold P
  rw [hT]
  simp only [Fintype.card_option]
  push_cast
  rw [← hmdef]
  have hm0 : m ≠ 0 := by linarith
  have hm1 : m - 1 ≠ 0 := by linarith
  have hm3 : m + 1 ≠ 0 := by linarith
  set T' := ∑ a : W, ∑ b : W, if a = b then (0 : ℚ) else Q (dres c d) a b (res G) (res H)
  rw [show m + 1 - 1 = m by ring]
  field_simp
  ring

theorem forced_vertex_isolated (hd : d none = 0) (hm : 2 ≤ Fintype.card W)
    {G H : SimpleGraph (Option W)} (hG : InOmega d G) (hH : InOmega d H) :
    P d G H = (1 - ((Fintype.card W : ℚ) - 1) / ((Fintype.card W : ℚ) + 1)) * (if H = G then 1 else 0)
      + ((Fintype.card W : ℚ) - 1) / ((Fintype.card W : ℚ) + 1) * P (dres False d) (res G) (res H) :=
  forced_vertex_kernel (c := False) (by simpa using hd)
    (fun G' hG' => forced_of_deg_zero (by rw [hG' none]; exact hd)) hm hG hH

theorem forced_vertex_dominating (hd : d none = Fintype.card W) (hm : 2 ≤ Fintype.card W)
    {G H : SimpleGraph (Option W)} (hG : InOmega d G) (hH : InOmega d H) :
    P d G H = (1 - ((Fintype.card W : ℚ) - 1) / ((Fintype.card W : ℚ) + 1)) * (if H = G then 1 else 0)
      + ((Fintype.card W : ℚ) - 1) / ((Fintype.card W : ℚ) + 1) * P (dres True d) (res G) (res H) :=
  forced_vertex_kernel (c := True) (by simpa using hd)
    (fun G' hG' => forced_of_deg_full (by rw [hG' none]; exact hd)) hm hG hH

end forced

end

end CurveballLean

#print axioms CurveballLean.forced_vertex_bijection
#print axioms CurveballLean.forced_vertex_kernel
#print axioms CurveballLean.forced_vertex_isolated
#print axioms CurveballLean.forced_vertex_dominating
#print axioms CurveballLean.Qk_product
#print axioms CurveballLean.Q_nested
#print axioms CurveballLean.Q_nested'
#print axioms CurveballLean.Q_comm
