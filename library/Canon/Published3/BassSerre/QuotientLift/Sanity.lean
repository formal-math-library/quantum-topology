/-
Tests for the quotient graph of groups.
-/
import Canon.Lemmas.Links3.BassSerre.ExistsLift
import Canon.Lemmas.Links3.BassSerre.Structure
import Canon.Published3.BassSerre.QuotientLift
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Data.Int.SuccPred

/-!
# Tests for the quotient graph of groups

* `exists_lift_iff`: for a connected graph there is a lift of the quotient graph over a maximal tree
  if and only if the group acts without inversion.
* `exists_mulEquiv`: the structure theorem, a group that acts without inversion on a tree is the
  fundamental group of the quotient graph of groups.
* `exists_mulEquiv_iff`: for other graphs this is false.
* `map_α`, `map_ω`: the homomorphisms of the groups of the edges.
* `line`: the translations of the line.
-/

namespace Published3.BassSerre.QuotientLiftSanity

universe u

/-- For a connected graph there is a lift of the quotient graph over a maximal tree if and only if
the group acts without inversion. -/
theorem exists_lift_iff {G V : Type u} [Group G] [MulAction G V] {X : SimpleGraph V}
    (hX : X.Connected) :
    ((∀ (g : G) (x y : V), X.Adj x y → X.Adj (g • x) (g • y)) ∧
      ∀ (g : G) (x y : V), X.Adj x y → ¬ (g • x = y ∧ g • y = x)) ↔
    ∃ (Y E : Type u) (tail head : E → Y) (T : Set E),
      IsMaximalTree tail head T ∧ Nonempty (QuotientLift G X tail head T) := by
  constructor
  · exact fun h => exists_quotientLift hX (fun g {x y} => h.1 g x y)
      fun g {x y} hxy h1 h2 => h.2 g x y hxy ⟨h1, h2⟩
  · rintro ⟨Y, E, tail, head, T, -, ⟨L⟩⟩
    have h1 : ∀ (g : G) (x y : V), X.Adj x y → X.Adj (g • x) (g • y) := fun g x y h => by
      obtain ⟨e, k, h⟩ := (L.adj_iff x y).1 h
      refine (L.adj_iff _ _).2 ⟨e, g * k, ?_⟩
      simpa [mul_smul] using congrArg (Sym2.map (g • ·)) h
    refine ⟨h1, fun g x y hxy ⟨h2, h3⟩ => ?_⟩
    obtain ⟨e, k, h⟩ := (L.adj_iff x y).1 hxy
    have hne : L.vertex (tail e) ≠ L.γ e • L.vertex (head e) :=
      SimpleGraph.Adj.ne ((L.adj_iff _ _).2 ⟨e, 1, by rw [one_smul, one_smul]⟩)
    have h4 : (k⁻¹ * g * k) • L.vertex (tail e) = L.γ e • L.vertex (head e) ∧
        (k⁻¹ * g * k) • L.γ e • L.vertex (head e) = L.vertex (tail e) := by
      rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp only [mul_smul, inv_smul_eq_iff, h2, h3, and_self]
    exact hne ((L.edge_unique e e _ (by rw [h4.1, h4.2, Sym2.eq_swap])).2.symm.trans h4.1)

variable {G Y E : Type u} {V : Type*} [Group G] [MulAction G V] {X : SimpleGraph V}
  {tail head : E → Y} {T : Set E}

/-- The structure theorem: a group that acts without inversion on a tree is the fundamental group of
the quotient graph of groups. -/
theorem exists_mulEquiv (L : QuotientLift G X tail head T) (hT : IsMaximalTree tail head T)
    (hX : X.IsTree) : ∃ F : FundamentalGroup (L.graphOfGroups hT) T ≃* G,
      (∀ (v : Y) (g : MulAction.stabilizer G (L.vertex v)),
        F (ofVertex (Γ := L.graphOfGroups hT) T v g) = g) ∧
      ∀ e : E, F (stableLetter (Γ := L.graphOfGroups hT) T (e, true)) = L.γ e :=
  ⟨MulEquiv.ofBijective (L.realisation hT).toHom
      (((L.realisation hT).bijective_toHom_iff hT hX.connected).2 hX),
    (L.realisation hT).toHom_ofVertex, (L.realisation hT).toHom_stableLetter⟩

/-- For connected graphs that are not trees the theorem, as we read and formalise it, fails in Lean. -/
theorem isTree_of_mulEquiv (L : QuotientLift G X tail head T) (hT : IsMaximalTree tail head T)
    (hX : X.Connected) (F : FundamentalGroup (L.graphOfGroups hT) T ≃* G)
    (hv : ∀ (v : Y) (g : MulAction.stabilizer G (L.vertex v)),
      F (ofVertex (Γ := L.graphOfGroups hT) T v g) = g)
    (he : ∀ e : E, F (stableLetter (Γ := L.graphOfGroups hT) T (e, true)) = L.γ e) :
    X.IsTree := by
  have : (L.realisation hT).toHom = F.toMonoidHom := hom_ext
    (fun v g => ((L.realisation hT).toHom_ofVertex v g).trans (hv v g).symm)
    fun e => ((L.realisation hT).toHom_stableLetter e).trans (he e).symm
  refine ((L.realisation hT).bijective_toHom_iff hT hX).1 ?_
  rw [this]
  exact F.bijective

/-- The group of an edge lies in the group of its tail. -/
theorem map_α (L : QuotientLift G X tail head T) (hT : IsMaximalTree tail head T) (e : E)
    (g : (L.graphOfGroups hT).edgeGroup e) :
    (((L.graphOfGroups hT).α e g : MulAction.stabilizer G (L.vertex (tail e))) : G) = g.1 :=
  rfl

/-- The group of an edge is mapped to the group of its head by a conjugation. -/
theorem map_ω (L : QuotientLift G X tail head T) (hT : IsMaximalTree tail head T) (e : E)
    (g : (L.graphOfGroups hT).edgeGroup e) :
    (((L.graphOfGroups hT).ω e g : MulAction.stabilizer G (L.vertex (head e))) : G) =
      (L.γ e)⁻¹ * g.1 * L.γ e :=
  rfl

/-- The translations of the line: the quotient graph is a loop, and the translation by `1` moves the
start of an edge to its end. -/
def line : QuotientLift (Multiplicative ℤ) (SimpleGraph.hasse ℤ) (fun _ : Unit => ())
    (fun _ : Unit => ()) ∅ where
  vertex _ := 0
  γ _ := .ofAdd 1
  existsUnique_vertex x := ⟨(), ⟨.ofAdd x, add_zero x⟩, fun _ _ => rfl⟩
  adj_iff x y := by
    have h : ∀ (g : Multiplicative ℤ) (n : ℤ), g • n = g.toAdd + n := fun _ _ => rfl
    rw [SimpleGraph.hasse_adj, Order.covBy_iff_add_one_eq, Order.covBy_iff_add_one_eq]
    simp only [h, toAdd_ofAdd, add_zero, Sym2.eq_iff]
    constructor
    · rintro (rfl | rfl)
      exacts [⟨(), .ofAdd x, .inl ⟨rfl, rfl⟩⟩, ⟨(), .ofAdd y, .inr ⟨rfl, rfl⟩⟩]
    · rintro ⟨-, g, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      exacts [.inl rfl, .inr rfl]
  edge_unique e e' g h := by
    have h' : ∀ (g : Multiplicative ℤ) (n : ℤ), g • n = g.toAdd + n := fun _ _ => rfl
    simp only [h', toAdd_ofAdd, add_zero, Sym2.eq_iff] at h ⊢
    exact ⟨trivial, by omega⟩
  γ_eq_one _ h := h.elim

end Published3.BassSerre.QuotientLiftSanity
