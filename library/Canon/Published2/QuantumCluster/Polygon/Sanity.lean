import Canon.Cluster.SaturatedMorphism
import Canon.Lemmas.Cluster.FeedExamples
import Canon.Published2.QuantumCluster.Polygon
import Canon.RingTheory.ClusterAlgebra.RankTwoCoxeter.Sanity

/-!
# Tests for the polygon relations

* The polygon transformations of the library are those of these pairs, with this number of rounds.
* The number of rounds is the order of the product of the two simple reflections plus two.
* For type `A₂` both orders of the indices give a pentagon, for type `B₂` one order a hexagon; the
  Kronecker quiver has no relation.
-/

namespace Published2.QuantumCluster.PolygonSanity

open Cluster

universe u

/-- **Polygon transformations** of the library. -/
theorem isPolygonTransformation_iff {I : FintypeCat.{u}} [DecidableEq I] (i j : I) (p : Fin 4)
    (f g : RationalFeed I) (w : Quiver.Path (⟨I, f⟩ : IndexedFeed.{u}) ⟨I, g⟩) :
    IsPolygonTransformation i j p f g w ↔
      IsPolygonPair f p i j ∧ IsPolygonWalk i j (polygonLength p) f g w := by
  simp only [IsPolygonTransformation, IsPolygonPair, polygonLength, and_assoc]

/-- **The Coxeter number.** The number of rounds is that of the Cartan matrix with the off-diagonal
entries `-|ε i j|` and `-|ε j i|`, plus two. -/
theorem polygonLength_eq_coxeterNumber {I : Type*} [Finite I] {f : RationalFeed I} {p : Fin 4}
    {i j : I} (h : IsPolygonPair f p i j) :
    (polygonLength p : ℕ∞) = RankTwoWeylGroup.coxeterNumber |f.ε i j| |f.ε j i| + 2 := by
  obtain ⟨-, h1, h2⟩ := h
  have h3 : f.ε i j = 0 → f.ε j i = 0 := fun h0 => by
    have h4 := f.skew i j
    rw [h0, Int.cast_zero, zero_div, eq_comm, neg_eq_zero] at h4
    exact_mod_cast (div_eq_zero_iff.1 h4).resolve_right (f.d_pos i).ne'
  have h5 : |f.ε i j| = (p : ℕ) * |f.ε j i| := by
    rw [h1, abs_neg, abs_mul, Nat.abs_cast]
  rw [h2] at h5 ⊢
  fin_cases p
  · rw [h3 (by simpa using h1), abs_zero]
    exact congrArg (· + 2) RankTwoCoxeterSanity.coxeterNumber_zero_zero.symm
  · rw [show |f.ε j i| = 1 by simpa using h5.symm]
    exact congrArg (· + 2) RankTwoCoxeterSanity.coxeterNumber_one_one.symm
  · rw [show |f.ε j i| = 1 by simpa using h5.symm]
    exact congrArg (· + 2) RankTwoCoxeterSanity.coxeterNumber_two_one.symm
  · rw [show |f.ε j i| = 1 by simpa using h5.symm]
    exact congrArg (· + 2) RankTwoCoxeterSanity.coxeterNumber_three_one.symm

/-- **Type `A₂`.** Both orders of the two indices give a pentagon. -/
theorem isPolygonPair_typeA2 :
    IsPolygonPair RationalFeed.typeA2 1 0 1 ∧ IsPolygonPair RationalFeed.typeA2 1 1 0 := by
  simp [IsPolygonPair, RationalFeed.typeA2]

/-- **Type `B₂`.** There is a hexagon in one order of the indices, and no relation in the other. -/
theorem isPolygonPair_typeB2 :
    IsPolygonPair RationalFeed.typeB2 2 1 0 ∧ ∀ p, ¬IsPolygonPair RationalFeed.typeB2 p 0 1 := by
  refine ⟨by simp [IsPolygonPair, RationalFeed.typeB2], fun p h => ?_⟩
  have h1 := h.2.1
  simp [RationalFeed.typeB2] at h1
  omega

/-- **The Kronecker quiver** has no polygon relation. -/
theorem not_isPolygonPair_kronecker :
    ¬∃ (f : RationalFeed (Fin 2)) (p : Fin 4), f.ε = !![0, 2; -2, 0] ∧ IsPolygonPair f p 0 1 := by
  rintro ⟨f, p, hf, -, h1, h2⟩
  simp [hf] at h1 h2
  omega

/-- **The polygons**: the square, the pentagon, the hexagon and the octagon. -/
theorem polygonLength_values : List.ofFn polygonLength = [4, 5, 6, 8] := by
  decide

end Published2.QuantumCluster.PolygonSanity
