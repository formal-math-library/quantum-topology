import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.FreeBoundary

/-!
# The framed cobordism hypothesis with boundary conditions, for targets of any size

A symmetric monoidal `(∞, n + 1)`-category is presented by a symmetric monoidal complete
`(n + 1)`-fold Segal space whose levels lie in an arbitrary universe, to which the framed bordisms
with free boundary and the standard half-interval are lifted. For a target with duals, a field
theory on these bordisms is a boundary condition: a 1-morphism out of the unit, its value at the
half-interval.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis with boundary conditions, for targets of any size**, in
dimension `n + 1`. Let `C` be a symmetric monoidal `(∞, n + 1)`-category with duals, of whatever
universe. The symmetric monoidal functors from the lifted framed bordisms with free boundary to
`C` form an `∞`-groupoid; evaluation at the lift of the standard framed half-interval is a weak
homotopy equivalence onto the space of 1-morphisms of `C` with source identified with the unit;
and for every choice `e` of the unit this space is, by the comparison map, weakly equivalent to
the homotopy fibre over that unit object of the map that takes the source of a 1-morphism.

Catalogue: qt-thm-w-std-anysize-free-boundary

See more: lurie-classification-tft-cobordism-hypothesis p.104
See more: lurie-classification-tft-cobordism-hypothesis p.103
Convention: the framed variation, equivariance dropped; the source's n ≥ 1 is n + 1; C is a symmetric monoidal complete (n+1)-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem free_boundary (n : ℕ)
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} (n + 1)) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (freeBoundaryBord n)) C) ∧
      IsWeakEquivalence (liftedEvalHalfInterval n C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber C e) :=
  sorry

end StandardForms.AnySize
