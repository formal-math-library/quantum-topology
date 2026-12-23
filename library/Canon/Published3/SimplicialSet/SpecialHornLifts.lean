/-
Maps of simplicial sets that lift outer horns whose extreme edge is an equivalence.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct
import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
import Mathlib.AlgebraicTopology.SimplicialSet.Horn

/-!
# Lifts of special outer horns

The lifting condition of Joyal on the outer horns `Λ[n, 0]` whose edge `0 → 1` is an equivalence and
on the outer horns `Λ[n, n]` whose edge `n - 1 → n` is one, an edge being an equivalence when its
class is an isomorphism of the homotopy category.  It is the form for maps of
`Export.HasEquivalenceHornFillers`; isofibrations between quasicategories have it.

## Main definitions

* `Published3.HasEquivalenceHornLifts p`: the map `p` lifts special outer horns.
-/

universe u

open CategoryTheory Simplicial

namespace Published3

variable {X Y : SSet.{u}}

/-- The map `p` lifts the horns `Λ[n + 2, i]` whose edge `a → b` is an equivalence: every
commutative square from `Λ[n + 2, i] ⊂ Δ[n + 2]` to `p`, in which the horn in `X` takes this edge to
one whose class is an isomorphism of the homotopy category, has a lift `Δ[n + 2] ⟶ X`. -/
def LiftsHornsWithEquivalence (p : X ⟶ Y) (n : ℕ) (i a b : Fin (n + 3)) (hab : a ≤ b)
    (h : Finset.card {i, a, b} ≤ n + 2) : Prop :=
  ∀ (f : (Λ[n + 2, i] : SSet.{u}) ⟶ X) (k : Δ[n + 2] ⟶ Y), f ≫ p = Λ[n + 2, i].ι ≫ k →
    IsIso (SSet.Truncated.HomotopyCategory.homMk
      (SSet.Edge.mk' (f.app _ (SSet.horn.edge (n + 2) i a b hab h))).toTruncated) →
    ∃ g : Δ[n + 2] ⟶ X, Λ[n + 2, i].ι ≫ g = f ∧ g ≫ p = k

/-- A map `p : X ⟶ Y` of simplicial sets **lifts special outer horns** if for every `n ≥ 1` every
commutative square from `Λ[n, 0] ⊂ Δ[n]` to `p`, in which the edge `0 → 1` is an equivalence, and
every commutative square from `Λ[n, n] ⊂ Δ[n]` to `p`, in which the edge `n - 1 → n` is an
equivalence, has a lift `Δ[n] ⟶ X` that takes this edge to an equivalence. For `n = 1` the horn is a
single vertex and the edge is given in `Y` alone: every equivalence of `Y` lifts to an equivalence
of `X` that begins, or ends, at a given vertex.

Original citation: Riehl, Verity (2022), Elements of ∞-Category Theory, p.23.
See more: Riehl–Verity, The 2-category theory of quasi-categories, arXiv:1306.5144, Notation 2.3.6,
Recall 2.3.8; Dugger–Spivak, Mapping spaces in quasi-categories, arXiv:0911.0469, Appendix B;
Riehl–Verity, Cartesian exponentiation and monadicity, arXiv:2101.09853
Convention: for any map of simplicial sets, with Mathlib's homotopy category of the 2-truncation; for `n ≥ 2` the edge is an equivalence in `X`, and its image in `Y` is then one too. -/
structure HasEquivalenceHornLifts (p : X ⟶ Y) : Prop where
  /-- The horns of dimension `1`: the vertex is the beginning of the edge for `j = 1`, and its end
  for `j = 0`. -/
  exists_edge_lift : ∀ (j : Fin 2) (x : X _⦋0⦌) (e : Y _⦋1⦌), Y.δ j e = p.app _ x →
    IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' e).toTruncated) →
    ∃ e' : X _⦋1⦌, X.δ j e' = x ∧ p.app _ e' = e ∧
      IsIso (SSet.Truncated.HomotopyCategory.homMk (SSet.Edge.mk' e').toTruncated)
  /-- The horns `Λ[n, n]` of dimension at least `2`. -/
  right : ∀ n, LiftsHornsWithEquivalence p n (Fin.last (n + 2)) (Fin.last (n + 1)).castSucc
    (Fin.last (n + 2)) (Fin.le_last _) (by
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))]
      exact Finset.card_le_two.trans (Nat.le_add_left 2 n))
  /-- The horns `Λ[n, 0]` of dimension at least `2`. -/
  left : ∀ n, LiftsHornsWithEquivalence p n 0 0 1 (Fin.zero_le _) (by
    rw [Finset.insert_eq_of_mem (Finset.mem_insert_self _ _)]
    exact Finset.card_le_two.trans (Nat.le_add_left 2 n))

end Published3
