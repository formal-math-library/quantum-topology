import Canon.Bordism.Higher.FramedAction
import Canon.HigherCat.SingularAction
import Canon.Published2.SimplicialAction.BalancedProduct

/-!
# Orbits of framed bordisms

The orthogonal group `O(n)` turns the framings of bordisms.  Bordisms with a tangential structure
that comes from a group over `O(n)` are the homotopy orbits of the framed ones: the orbits of the
pairs of a framed bordism and a point of a space on which `O(n)` acts freely.  For the structure
given by a vector bundle this is the space of the orthonormal frames of its fibres.

## Main definitions

* `Published2.StructuredBordism.framedOrbits n d P`: the orbits of the pairs of a framed bordism and
  a point of `P`.
* `Published2.StructuredBordism.framedOrbits.mk p β`: the orbit of a pair.
-/

open CategoryTheory HigherBord HigherCat

namespace Published2.StructuredBordism

/-- The **orbits of framed bordisms with a point of `P`**, for a space `P` on which the orthogonal
group `O(n)` acts: families of framed bordisms with a family of points of `P`, up to families of
orthogonal matrices that turn the framings and move the points.  They form a `Γ`-object in `d`-uple
simplicial spaces, as framed bordisms do.  If `P` is contractible and `O(n)` acts freely on it,
these are the homotopy orbits of the framed bordisms; for the space of orthonormal frames of a
vector bundle they are the orbits of the pairs of a framed bordism and a frame.

See more: schommer-pries-dualizability-low-dimensional p.27
See more: schommer-pries-dualizability-low-dimensional p.28
Convention: the orbits are taken on the simplices, before any completion; a point of `P` is chosen for a whole tuple of bordisms; a group `G` over `O(n)` is the case of the space `O(n) ×_G EG`. -/
noncomputable def framedOrbits (n d : ℕ) (P : Type) [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] :
    SegalGamma ⥤ (Fin d → SimplexCategory)ᵒᵖ ⥤ SSet.{0} :=
  PBordFrGamma.mod n d ⋙ (Functor.whiskeringRight _ _ _).obj
    (SimplicialAction.balancedProduct _ (ContinuousMap.yonedaPresheaf extSimplexTop P))

/-- The orbit of a family of tuples of framed bordisms with a family of points of `P`. -/
noncomputable def framedOrbits.mk {n d : ℕ} {P : Type} [TopologicalSpace P]
    [MulAction (Matrix.orthogonalGroup (Fin n) ℝ) P]
    [ContinuousSMul (Matrix.orthogonalGroup (Fin n) ℝ) P] {m : SegalGamma}
    {K : (Fin d → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
    (p : (((PBordFrGamma n d).obj m).obj K).obj L) (β : C(ExtSimplex L.unop.len, P)) :
    (((framedOrbits n d P).obj m).obj K).obj L :=
  Quot.mk _ (p, β)

end Published2.StructuredBordism
