import Canon.HigherCat.Duals
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.NFold
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.FreeBoundary

/-!
# The framed cobordism hypothesis with boundary conditions in dimension two, any size

A symmetric monoidal `(∞, 2)`-category is presented by a symmetric monoidal complete two-fold Segal
space whose levels lie in an arbitrary universe, to which the framed bordisms with free boundary of
dimension two and the standard half-interval are lifted.
-/

universe w

open CategoryTheory HigherCat CobordismLurie CobordismProgram

namespace StandardForms.AnySize

/-- **The framed cobordism hypothesis with boundary conditions in dimension two, for targets of any
size.** Let `C` be a symmetric monoidal `(∞, 2)`-category with duals, of whatever universe. The
symmetric monoidal functors from the lifted framed bordisms with free boundary of dimension two to
`C` form an `∞`-groupoid; evaluation at the lift of the standard framed half-interval is a weak
homotopy equivalence onto the space of 1-morphisms of `C` with source identified with the unit; and
for every choice `e` of the unit this space is, by the comparison map, weakly equivalent to the
homotopy fibre over that unit object of the map that takes the source of a 1-morphism.

Catalogue: qt-thm-w-std-anysize-free-boundary-two

See more: lurie-classification-tft-cobordism-hypothesis p.104
Convention: the case n = 2 of Example 4.3.22 in framed form; C is a symmetric monoidal complete 2-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed. -/
theorem free_boundary_two
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C)
    (hD : HasDuals C) :
    IsEssentiallyConstant (symmMonoidalFun (liftGamma.{w} (freeBoundaryBord 1)) C) ∧
      IsWeakEquivalence (liftedEvalHalfInterval 1 C) ∧
        ∀ e : (C.obj (0 : ℕ)).Obj, IsWeakEquivalence (unitSourceArrows.ofFiber (n := 1) C e) :=
  sorry

end StandardForms.AnySize
