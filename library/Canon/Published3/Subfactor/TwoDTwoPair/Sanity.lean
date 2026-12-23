import Canon.Lemmas.TopologicalTheories.Subfactor.Uniqueness.TwoDTwoSquare
import Canon.Published3.PrincipalGraph.OcneanuGraph
import Canon.Published3.Subfactor.TwoDTwoFusion
import Canon.Published3.Subfactor.TwoDTwoPair

/-!
# Tests for the pair of principal graphs of the 2D2 subfactor

The six vertices of even depth in the first graph are the objects `1, T, S, TS, ST, TST` of the
fusion rules, and `X = 1 + TST` is the algebra of the subfactor.

* duality is the one of the fusion rules: a product contains the trivial object only when its
  factors are dual to each other;
* paths of two edges in the first graph are the products with `X` on the right, and those through
  the second graph are the products with `X` on the left;
* comparison with the square `FarTopology.Subfactor.twoDTwoGraded`.
-/

namespace Published3.TwoDTwoPairSanity

open Published3.Subfactor

/-- Value. Two objects are dual to each other exactly when their product contains the trivial
one. -/
theorem dual_eq_iff (i j : Fin 6) :
    twoDTwoPair.dual ⟨true, ![0, 5, 8, 7, 6, 2] i⟩ = ⟨true, ![0, 5, 8, 7, 6, 2] j⟩ ↔
      twoDTwoFusion i j 0 = 1 := by
  revert i j
  decide

/-- Value. Paths of two edges in the first graph count the products with `1 + TST` on the right. -/
theorem sum_plus (i j : Fin 6) :
    ∑ v, twoDTwoPair.ocneanuGraph.adj ⟨true, ![0, 5, 8, 7, 6, 2] i⟩ ⟨true, v⟩ *
        twoDTwoPair.ocneanuGraph.adj ⟨true, v⟩ ⟨true, ![0, 5, 8, 7, 6, 2] j⟩ =
      (if i = j then 1 else 0) + twoDTwoFusion i 5 j := by
  revert i j
  decide +kernel

/-- Value. Paths of two edges through the second graph count the products with `1 + TST` on the
left. -/
theorem sum_minus (i j : Fin 6) :
    ∑ w, twoDTwoPair.ocneanuGraph.adj ⟨true, ![0, 5, 8, 7, 6, 2] i⟩ ⟨false, w⟩ *
        twoDTwoPair.ocneanuGraph.adj ⟨false, w⟩ ⟨true, ![0, 5, 8, 7, 6, 2] j⟩ =
      (if i = j then 1 else 0) + twoDTwoFusion 5 i j := by
  revert i j
  decide +kernel

/-- Comparison. The four graphs of the square `twoDTwoGraded` are those of the four-partite
graph. -/
theorem exists_naming : ∃ (p : Fin 6 ⊕ Fin 4 ≃ Fin 10) (q : Fin 4 ⊕ Fin 4 ≃ Fin 8),
    (∀ x z, (FarTopology.Subfactor.twoDTwoGraded.left x z).toNat =
      twoDTwoPair.ocneanuGraph.adj ⟨true, p (.inl x)⟩ ⟨true, p (.inr z)⟩) ∧
    (∀ x y, (FarTopology.Subfactor.twoDTwoGraded.top x y).toNat =
      twoDTwoPair.ocneanuGraph.adj ⟨true, p (.inl x)⟩ ⟨false, q (.inr y)⟩) ∧
    (∀ z u, (FarTopology.Subfactor.twoDTwoGraded.bottom z u).toNat =
      twoDTwoPair.ocneanuGraph.adj ⟨true, p (.inr z)⟩ ⟨false, q (.inl u)⟩) ∧
    ∀ y u, (FarTopology.Subfactor.twoDTwoGraded.right y u).toNat =
      twoDTwoPair.ocneanuGraph.adj ⟨false, q (.inr y)⟩ ⟨false, q (.inl u)⟩ := by
  refine ⟨⟨Sum.elim ![0, 2, 8, 6, 7, 5] ![1, 3, 4, 9], ![.inl 0, .inr 0, .inl 1, .inr 1, .inr 2,
    .inl 5, .inl 3, .inl 4, .inl 2, .inr 3], by decide, by decide⟩,
    ⟨Sum.elim ![0, 2, 5, 7] ![1, 4, 3, 6], ![.inl 0, .inr 0, .inl 1, .inr 2, .inr 1, .inl 2, .inr 3,
      .inl 3], by decide, by decide⟩, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

end Published3.TwoDTwoPairSanity
