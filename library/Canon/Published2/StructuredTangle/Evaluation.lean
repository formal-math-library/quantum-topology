import Canon.Lemmas.HigherCat.Pointed
import Canon.Lemmas.Tangle.Higher.PointBoundary
import Canon.Published2.StructuredTangle.Empty
import Canon.Published2.StructuredTangle.Point

/-!
# Evaluation of pointed functors on tangles with a structure

The point with the structure `p` is a `k`-endomorphism of the empty tangle, so a pointed functor on
the tangles with a `(P, θ)`-structure has a `k`-endomorphism as its value there.

## Main definitions

* `Published2.StructuredTangle.evPoint p hp C x`: evaluation at the point with the structure `p`.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherTangle

namespace Published2.StructuredTangle

variable {P : Type} [TopologicalSpace P]

/-- The faces of the point in the first `e` directions are empty tangles. -/
private theorem cellBoundary_point {r e n : ℕ}
    {θ : C(P, RealGrassmannian (r + e) (EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))))} (p : P)
    (hp : θ p = basePoint r e n) :
    representableBoundaryι (cellIndex (e + n) e) ≫ representable.desc (point p hp) =
      (representableBoundaryι (cellIndex (e + n) e) ≫
        representable.desc (Tang.pointIntervals e n)) ≫ empty θ := by
  ext m L f
  obtain ⟨f, hf'⟩ := f
  obtain ⟨i, hi, hf⟩ := (mem_cubeBoundary_iff f).1 hf'
  have h := (congrArg (TangSimplex.spatial (L.unop.const ⦋0⦌ 0).toOrderHom)
    (TangSimplex.point_reindex (r := r) (l := 0) (fun i => (f.down i).toOrderHom) i hi
      (by simp [cellIndex, hi]) hf)).trans (TangSimplex.spatial_empty _ _)
  exact Simplex.ext_lift (congrArg TangSimplex.toPBordSimplex h) fun _ _ _ hv => hv.elim

/-- **Evaluation at the point** with the structure `p` of the pointed functors on the
`n`-dimensional tangles of codimension `k` with a `(P, θ)`-structure, for a point `p` of `P` over
the base plane: a functor to `C` that has the value `x` on the empty tangles goes to its value at
the origin of `ℝ^k` with the structure `p`, a `k`-endomorphism of `x`.

See more: ayala-francis-cobordism-hypothesis p.22
See more: lurie-classification-tft-cobordism-hypothesis p.109
Convention: the first source has the framed tangles, the second allows any structure; pointed functors and endomorphisms are those of the evaluation of framed tangles in the library, `C` is any multisimplicial space. -/
noncomputable def evPoint {k n : ℕ}
    {θ : C(P, RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))} (p : P)
    (hp : θ p = basePoint 0 k n) (C : NUpleSimplicialSpace.{0} (k + n)) (x : C.Obj) :
    pointedMapSpace (empty θ) C x ⟶ kEnd k C x :=
  pointedMapSpace.map
    (representableBoundaryι (cellIndex (k + n) k) ≫ representable.desc (Tang.pointIntervals k n))
    (representable.desc (point p hp)) (cellBoundary_point p hp) C x

end Published2.StructuredTangle
