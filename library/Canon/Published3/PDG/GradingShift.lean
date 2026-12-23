/-
The shift of the grading on p-DG modules and on their homotopy and derived categories.
-/
import Canon.Lemmas.PDG.Derived.Shift
import Mathlib.CategoryTheory.Shift.Localization

/-!
# The grading shift of p-DG modules

The shift `M ↦ M{t}` of the grading is an action of the integers on the category of p-DG modules:
`M{0}` is `M`, and `M{s + t}` is `M{s}{t}`.  It respects homotopies and quasi-isomorphisms, so the
integers act on the homotopy category and on the derived category too.

## Main definitions

* `Published3.PDG.gradingShift A`: the grading shift on p-DG modules.
* `Published3.PDG.homotopyGradingShift A`: the grading shift on the homotopy category.
* `Published3.PDG.derivedGradingShift A`: the grading shift on the derived category.
-/

noncomputable section

open CategoryTheory

namespace Published3.PDG

universe u

variable {k : Type u} [CommRing k] {p : ℕ} {δ : ℤ}

open _root_.PDG

/-- The identification of two shifts of a p-DG module by equal integers is the identity of the
underlying module. -/
theorem eqToHom_shift {A : Alg k p δ} (M : Mod A) {s t : ℤ} (h : s = t)
    (h' : M.shift s = M.shift t) (m : M.carrier) :
    Mod.Hom.toLinearMap (eqToHom h' : M.shift s ⟶ M.shift t) m = m := by
  subst h
  rfl

/-- The *grading shift* on p-DG modules, as an action of the integers: the functors `M ↦ M{t}` with
the isomorphisms of `M{0}` with `M` and of `M{s + t}` with `M{s}{t}` that are the identity of the
underlying modules.

See more: khovanov-qi-approach-categorification-some p.7 -/
@[instance_reducible]
def gradingShift (A : Alg k p δ) : HasShift (Mod A) ℤ :=
  hasShiftMk (Mod A) ℤ
    { F := Mod.shiftFunctor A
      zero := Mod.shiftFunctorZeroIso A
      add := fun s t => (Mod.shiftFunctorCompIso A s t (s + t) (add_comm t s)).symm
      assoc_hom_app := fun r s t M => Mod.hom_ext fun m =>
        (eqToHom_shift M (add_assoc r s t) _ m).symm
      zero_add_hom_app := fun t M => Mod.hom_ext fun m => (eqToHom_shift M (zero_add t) _ m).symm
      add_zero_hom_app := fun t M => Mod.hom_ext fun m => (eqToHom_shift M (add_zero t) _ m).symm }

instance (A : Alg k p δ) {D : Type*} [Category* D] :
    ((Functor.whiskeringLeft (Mod A) (HomotopyCategory A) D).obj (toHomotopy A)).Full :=
  inferInstanceAs ((Functor.whiskeringLeft (Mod A) (Quotient (homotopic A)) D).obj
    (Quotient.functor (homotopic A))).Full

instance (A : Alg k p δ) {D : Type*} [Category* D] :
    ((Functor.whiskeringLeft (Mod A) (HomotopyCategory A) D).obj (toHomotopy A)).Faithful :=
  inferInstanceAs ((Functor.whiskeringLeft (Mod A) (Quotient (homotopic A)) D).obj
    (Quotient.functor (homotopic A))).Faithful

/-- The *grading shift* on the homotopy category of p-DG modules, as an action of the integers: the
functors and isomorphisms induced by those of p-DG modules.

See more: khovanov-qi-approach-categorification-some p.15 -/
@[instance_reducible]
def homotopyGradingShift (A : Alg k p δ) : HasShift (HomotopyCategory A) ℤ :=
  letI := gradingShift A
  HasShift.induced (toHomotopy A) ℤ (homotopyShift A) fun _ => Quotient.lift.isLift _ _ _

/-- The *grading shift* on the derived category of a p-DG algebra, as an action of the integers: the
functors and isomorphisms induced by those of the homotopy category.

See more: standard textbooks -/
@[instance_reducible]
def derivedGradingShift (A : Alg k p δ) : HasShift (DerivedCategory A) ℤ :=
  letI := homotopyGradingShift A
  haveI := Localization.full_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)
  haveI := Localization.faithful_whiskeringLeft (derivedQ A) (quasiIso A) (DerivedCategory A)
  HasShift.induced (derivedQ A) ℤ (derivedShift A) fun t =>
    Localization.Lifting.iso (derivedQ A) (quasiIso A) (homotopyShift A t ⋙ derivedQ A)
      (derivedShift A t)

end Published3.PDG

end
