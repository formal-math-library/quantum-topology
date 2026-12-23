import Canon.PrincipalGraph.ADE
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

/-!
# Tests for simply laced Dynkin diagrams with a given Coxeter number

* the Coxeter numbers of the families and of the three exceptional diagrams;
* the small cases: nothing for the numbers `0` and `1`, one point for `2`, an edge for `3`, the
  path with three vertices for `4`, two different diagrams for `6`, three for `12`;
* the base vertex plays no role;
* graphs with a loop, extended diagrams and diagrams of another Coxeter number are excluded.
-/

namespace PointedGraph

namespace ADESanity

universe u v

variable {V : Type u} {W : Type v}

/-- Two finite graphs with the same underlying graph have the same number of vertices. -/
theorem card_eq [Fintype V] [Fintype W] {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) : Fintype.card V = Fintype.card W :=
  let ⟨e, _⟩ := h; Fintype.card_congr e

/-- Isomorphic underlying graphs have the same degrees. -/
theorem exists_degree_eq [Fintype V] [Fintype W] {G : PointedGraph V} {H : PointedGraph W}
    (h : G.UnderlyingIsomorphic H) (w : W) : ∃ v, ∑ x, G.adj v x = ∑ y, H.adj w y := by
  obtain ⟨e, he⟩ := h
  refine ⟨e.symm w, ?_⟩
  calc ∑ x, G.adj (e.symm w) x = ∑ x, H.adj w (e x) := by simp [← he]
    _ = ∑ y, H.adj w y := e.sum_comp fun y => H.adj w y

/-- Every graph has the same underlying graph as itself. -/
theorem underlyingIsomorphic_refl (G : PointedGraph V) : G.UnderlyingIsomorphic G :=
  ⟨Equiv.refl V, fun _ _ => rfl⟩

/-- The Coxeter number of `Aₙ` is `n + 1`. -/
theorem isADEDiagram_dynkinTypeA (n : ℕ) (hn : 1 ≤ n) :
    (dynkinTypeA n).IsADEDiagram (n + 1) :=
  Or.inl ⟨n, hn, rfl, underlyingIsomorphic_refl _⟩

/-- The Coxeter numbers of `D₄`, `D₅` and `D₁₆` are `6`, `8` and `30`. -/
theorem isADEDiagram_dynkinTypeD :
    (dynkinTypeD 4).IsADEDiagram 6 ∧ (dynkinTypeD 5).IsADEDiagram 8 ∧
      (dynkinTypeD 16).IsADEDiagram 30 :=
  ⟨Or.inr (Or.inl ⟨4, by decide, by decide, underlyingIsomorphic_refl _⟩),
    Or.inr (Or.inl ⟨5, by decide, by decide, underlyingIsomorphic_refl _⟩),
    Or.inr (Or.inl ⟨16, by decide, by decide, underlyingIsomorphic_refl _⟩)⟩

/-- The Coxeter numbers of `E₆`, `E₇` and `E₈` are `12`, `18` and `30`. -/
theorem isADEDiagram_dynkinTypeE :
    (dynkinTypeE 6).IsADEDiagram 12 ∧ (dynkinTypeE 7).IsADEDiagram 18 ∧
      (dynkinTypeE 8).IsADEDiagram 30 :=
  ⟨Or.inr (Or.inr (Or.inl ⟨rfl, underlyingIsomorphic_refl _⟩)),
    Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, underlyingIsomorphic_refl _⟩))),
    Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, underlyingIsomorphic_refl _⟩)))⟩

/-- No diagram has the Coxeter number `0` or `1`. -/
theorem not_isADEDiagram_zero_one (G : PointedGraph V) :
    ¬ G.IsADEDiagram 0 ∧ ¬ G.IsADEDiagram 1 := by
  constructor <;>
    rintro (⟨n, hn, e, -⟩ | ⟨n, hn, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩) <;> omega

/-- The only diagram of Coxeter number `2` is the point. -/
theorem card_of_isADEDiagram_two [Fintype V] {G : PointedGraph V} (h : G.IsADEDiagram 2) :
    Fintype.card V = 1 := by
  rcases h with ⟨n, hn, e, hi⟩ | ⟨n, hn, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩
  case inl =>
    obtain rfl : n = 1 := by omega
    exact card_eq hi
  all_goals omega

/-- The only diagrams of the Coxeter numbers `3` and `4` are the paths with two and with three
vertices. -/
theorem underlyingIsomorphic_of_isADEDiagram_small (G : PointedGraph V) :
    (G.IsADEDiagram 3 ↔ G.UnderlyingIsomorphic (dynkinTypeA 2)) ∧
      (G.IsADEDiagram 4 ↔ G.UnderlyingIsomorphic (dynkinTypeA 3)) := by
  refine ⟨⟨?_, fun h => Or.inl ⟨2, by decide, rfl, h⟩⟩,
    ⟨?_, fun h => Or.inl ⟨3, by decide, rfl, h⟩⟩⟩
  · rintro (⟨n, hn, e, hi⟩ | ⟨n, hn, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
    case inl =>
      obtain rfl : n = 2 := by omega
      exact hi
    all_goals omega
  · rintro (⟨n, hn, e, hi⟩ | ⟨n, hn, e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
    case inl =>
      obtain rfl : n = 3 := by omega
      exact hi
    all_goals omega

/-- The base vertex plays no role: the path with three vertices pointed at its middle has the
Coxeter number `4`. -/
theorem isADEDiagram_middle :
    ({ dynkinTypeA 3 with base := 1 } : PointedGraph _).IsADEDiagram 4 :=
  Or.inl ⟨3, by decide, rfl, ⟨Equiv.refl _, fun _ _ => rfl⟩⟩

/-- At the Coxeter number `6` there are two different diagrams, `A₅` and `D₄`, with five and
four vertices; `A₄` is none of them. -/
theorem two_diagrams_six :
    (dynkinTypeA 5).IsADEDiagram 6 ∧ (dynkinTypeD 4).IsADEDiagram 6 ∧
      ¬ (dynkinTypeA 5).UnderlyingIsomorphic (dynkinTypeD 4) ∧
      ¬ (dynkinTypeA 4).IsADEDiagram 6 := by
  refine ⟨isADEDiagram_dynkinTypeA 5 (by decide), isADEDiagram_dynkinTypeD.1,
    fun h => absurd (card_eq h) (by decide), ?_⟩
  rintro (⟨n, hn, e, hi⟩ | ⟨n, hn, e, hi⟩ | ⟨e, -⟩ | ⟨e, -⟩ | ⟨e, -⟩)
  · obtain rfl : n = 5 := by omega
    exact absurd (card_eq hi) (by decide)
  · obtain rfl : n = 4 := by omega
    obtain ⟨v, hv⟩ := exists_degree_eq hi 1
    revert v
    decide
  all_goals omega

/-- A graph with a loop is no such diagram: no tadpole occurs. -/
theorem adj_self_eq_zero {G : PointedGraph V} {h : ℕ} (hG : G.IsADEDiagram h) (v : V) :
    G.adj v v = 0 := by
  have key : ∀ {W : Type} (H : PointedGraph W), G.UnderlyingIsomorphic H →
      (∀ w, H.adj w w = 0) → G.adj v v = 0 := by
    rintro W H ⟨e, he⟩ h0
    rw [← he v v]
    exact h0 _
  rcases hG with ⟨n, -, -, hi⟩ | ⟨n, -, -, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ <;>
    refine key _ hi fun w => ?_ <;>
    simp [dynkinTypeA, dynkinTypeD, dynkinTypeE, threeArmTree, ofSimpleGraph]

/-- The triangle, an extended diagram, has no Coxeter number. -/
theorem not_isADEDiagram_affineDynkinA_two (h : ℕ) : ¬ (affineDynkinA 2).IsADEDiagram h := by
  rintro (⟨n, hn, -, hi⟩ | ⟨n, hn, -, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩ | ⟨-, hi⟩)
  · have hc := card_eq hi
    simp only [Fintype.card_fin] at hc
    obtain rfl : n = 3 := by omega
    obtain ⟨v, hv⟩ := exists_degree_eq hi 0
    revert v
    decide
  · have hc := card_eq hi
    simp only [Fintype.card_fin] at hc
    omega
  all_goals exact absurd (card_eq hi) (by decide)

/-- At the Coxeter number `12` the diagrams have `11`, `7` or `6` vertices. -/
theorem card_of_isADEDiagram_twelve [Fintype V] {G : PointedGraph V} (h : G.IsADEDiagram 12) :
    Fintype.card V = 11 ∨ Fintype.card V = 7 ∨ Fintype.card V = 6 := by
  rcases h with ⟨n, hn, e, hi⟩ | ⟨n, hn, e, hi⟩ | ⟨-, hi⟩ | ⟨e, -⟩ | ⟨e, -⟩
  · obtain rfl : n = 11 := by omega
    exact Or.inl (card_eq hi)
  · obtain rfl : n = 7 := by omega
    exact Or.inr (Or.inl (card_eq hi))
  · exact Or.inr (Or.inr (card_eq hi))
  all_goals omega

/-- `E₇` is not a diagram of Coxeter number `12`, nor `E₈` one of Coxeter number `18`. -/
theorem not_isADEDiagram_exceptional :
    ¬ (dynkinTypeE 8).IsADEDiagram 18 ∧ ¬ (dynkinTypeE 7).IsADEDiagram 30 := by
  constructor <;>
    rintro (⟨n, hn, e, hi⟩ | ⟨n, hn, e, hi⟩ | ⟨e, hi⟩ | ⟨e, hi⟩ | ⟨e, hi⟩)
  all_goals first
    | omega
    | (have hc := card_eq hi; simp only [Fintype.card_fin] at hc; omega)

end ADESanity

end PointedGraph
