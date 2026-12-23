import Canon.Published3.Jacobi.IsolatedChord
import Canon.Jacobi.Product
import Canon.Lemmas.Jacobi.LegCount
import Canon.Lemmas.Jacobi.ProductLaws
import Canon.Lemmas.Jacobi.SmallDiagrams
import Canon.Lemmas.Jacobi.StringLinkAlgebra

/-!
# Tests for the isolated chord on a strand

The isolated chord `Published3.isolatedChord` has degree one, is no multiple of the unit, and
differs from strand to strand. Multiplying by it is the connected sum with the circle with one
chord. A chord that joins two different strands is not central.
-/

namespace Published3.IsolatedChordSanity

open Jacobi

variable (k : Type*) [CommRing k] (n : ℕ)

/-- Property. The isolated chord has degree one. -/
theorem isolatedChord_mem_degreePart (i : Fin n) :
    (isolatedChord k n i : stringLinkAlgebra k n) ∈
      TangleSpace.degreePart k (stringLinkKinds n) 1 :=
  Submodule.subset_span ⟨SmallDiagram.strandChord i i, by
    change (Fintype.card Empty + Fintype.card (Fin 2)) / 2 = 1
    decide, rfl⟩

/-- Value. A functional that counts the legs sees one chord with two feet on the strand `i` and none
on the other strands. -/
theorem legCount_isolatedChord (i : Fin n) (g : (Fin n → ℕ) → k) :
    TangleSpace.legCount k (stringLinkKinds n) g (isolatedChord k n i : stringLinkAlgebra k n) =
      g fun j => if j = i then 2 else 0 := by
  refine (TangleSpace.legCount_of k (stringLinkKinds n) g (SmallDiagram.strandChord i i)).trans
    ((if_pos rfl).trans (congrArg g (funext fun j => ?_)))
  change ((if j = i then [(0 : Fin 2)] else []) ++ if j = i then [1] else []).length = _
  by_cases hj : j = i
  · rw [if_pos hj, if_pos hj, if_pos hj]
    rfl
  · rw [if_neg hj, if_neg hj, if_neg hj]
    rfl

/-- Value. The isolated chord is not a multiple of the unit, in particular not zero. -/
theorem isolatedChord_ne_smul_one [Nontrivial k] (i : Fin n) (c : k) :
    (isolatedChord k n i : stringLinkAlgebra k n) ≠ c • 1 :=
  stringLinkAlgebra.of_strandChord_ne_smul_one k n i i c

/-- Value. The isolated chords on two different strands are different elements. -/
theorem isolatedChord_injective [Nontrivial k] : Function.Injective (isolatedChord k n) := by
  intro i j h
  by_contra hij
  refine TangleSpace.of_ne_of_numLegs_ne k (stringLinkKinds n) (SmallDiagram.strandChord i i)
    (SmallDiagram.strandChord j j) rfl rfl (fun h0 => ?_) (congrArg Subtype.val h)
  have h1 := congrFun h0 i
  change ((if i = i then [(0 : Fin 2)] else []) ++ if i = i then [1] else []).length =
    ((if i = j then [(0 : Fin 2)] else []) ++ if i = j then [1] else []).length at h1
  rw [if_pos rfl, if_pos rfl, if_neg hij, if_neg hij] at h1
  exact absurd h1 (by decide)

/-- Something else. The chord between the first two of three strands is not central: it does not
commute with the chord between the last two. -/
theorem chord_between_strands_notMem_center [Nontrivial k] :
    (TangleSpace.of k (stringLinkKinds 3) (SmallDiagram.strandChord 0 1) : stringLinkAlgebra k 3) ∉
      Subalgebra.center k (stringLinkAlgebra k 3) := fun h =>
  stringLinkAlgebra.of_strandChord_mul_of_strandChord_ne k (Subalgebra.mem_center_iff.mp h _).symm

/-- Link. The product with the isolated chord on the strand `i` is the connected sum, along this
strand, with the closed diagram that consists of a circle with one chord. -/
theorem isolatedChord_mul [Invertible (2 : k)] (i : Fin n) (x : stringLinkAlgebra k n) :
    (isolatedChord k n i : stringLinkAlgebra k n) * x =
      TangleSpace.connSum k (stringLinkKinds n) i (Or.inl rfl)
        (TangleSpace.of k _ SmallDiagram.strut) x := by
  refine LinearMap.congr_fun (f := TangleSpace.stack k (stringLinkKinds n) (stringLinkKinds_free n)
    (TangleSpace.of k _ (SmallDiagram.strandChord i i))) (TangleSpace.hom_ext fun E => ?_) x
  rw [TangleSpace.stack_of_of, TangleSpace.connSum_of_of]
  refine congrArg (TangleSpace.of k (stringLinkKinds n))
    (TangleDiagram.mk_legs_congr _ (funext fun t => ?_) ..)
  change ((if t = i then [(0 : Fin 2)] else []) ++ if t = i then [1] else []).map Sum.inl ++
    (E.legs t).map Sum.inr = (if t = i then [(0 : Fin 2), 1].map Sum.inl else []) ++
      (E.legs t).map Sum.inr
  by_cases ht : t = i
  · rw [if_pos ht, if_pos ht, if_pos ht]
    rfl
  · rw [if_neg ht, if_neg ht, if_neg ht]
    rfl

end Published3.IsolatedChordSanity
