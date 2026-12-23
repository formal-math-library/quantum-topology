import Canon.CobordismLurie.AnyUniverse
import Canon.CobordismProgram.Noncompact
import Canon.HigherCat.GammaComplete
import Canon.HigherCat.MonoidalFun
import Canon.HigherCat.WeakEquivalence
import Canon.StandardForms.AnySize.HalfDualizable
import Canon.StandardForms.AnySize.NoncompactFramed

/-!
# The noncompact cobordism hypothesis for framed surfaces, for targets of any size

Symmetric monoidal functors out of the noncompact part of the 2-framed bordisms correspond to half
dualizable objects of the target, a symmetric monoidal complete 2-fold Segal space whose levels lie
in an arbitrary universe, to which the bordisms are lifted.
-/

universe w

open CategoryTheory HigherCat
open CobordismLurie (liftGamma)
open CobordismProgram (PBordFrNcGamma)

namespace StandardForms.AnySize

/-- **The noncompact cobordism hypothesis for framed surfaces, for targets of any size.** Let `C`
be a symmetric monoidal `(∞,2)`-category, of whatever universe. Evaluation at the standard framed
point is a weak homotopy equivalence from the space of symmetric monoidal functors from the lifted
noncompact part of the 2-framed bordisms to `C` onto the union of the components of half
dualizable objects in the space of objects of `C`.

Catalogue: qt-thm-w-std-anysize-noncompact-framed

See more: lurie-classification-tft-cobordism-hypothesis p.94
Convention: C is a symmetric monoidal complete 2-fold Segal space in any universe, to which the small bordisms are lifted; bordisms as in Calaque–Scheimbauer, not completed (same functors into complete C); the space of functors is the level (0, 0) of the space of symmetric monoidal functors. -/
theorem noncompact_framed
    (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2) (hC : IsSymmetricMonoidalComplete C) :
    ∃ φ : (symmMonoidalFun (liftGamma.{w} PBordFrNcGamma) C).core ⟶
        (halfDualizableCore hC : SSet.{w}),
      φ ≫ (halfDualizableCore hC).ι = liftedEvalNcPoint C ∧ IsWeakEquivalence φ :=
  sorry

end StandardForms.AnySize
