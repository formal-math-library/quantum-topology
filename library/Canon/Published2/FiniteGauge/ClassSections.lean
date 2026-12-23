/-
The invariant sections of a hermitian line bundle over a groupoid as sections over the set of the
isomorphism classes.
-/
import Canon.FiniteGauge.InvariantSection
import Mathlib.CategoryTheory.IsomorphismClasses

/-!
# Invariant sections and isomorphism classes

Let `C` be a groupoid, such as the groupoid of the principal bundles with finite group on a closed
manifold, and `F` a hermitian line bundle over `C`, a functor to the metrized lines.  It passes to a
line bundle over the set of the isomorphism classes of `C`, whose fibre over a class consists of the
invariant sections of `F` on the objects of the class; this line bundle is possibly degenerate, as a
fibre can be zero.  Its sections are the invariant sections of `F`.  In finite gauge theory this is
the space that the quantum theory attaches to a closed manifold.

## Main definitions

* `Published2.FiniteGauge.classFibre F q`: the fibre over the isomorphism class `q`.
* `Published2.FiniteGauge.classSectionEquiv F`: the linear equivalence of the families of elements
  of the fibres, one for every isomorphism class, with the invariant sections.
-/

universe u v w

open CategoryTheory

namespace Published2.FiniteGauge

open _root_.FiniteGauge

variable {C : Type u} [Category.{v} C] [IsGroupoid C] (F : C ⥤ HermitianSpace.{w})

/-- The **fibre over an isomorphism class** `q` of the line bundle that a hermitian line bundle `F`
over a groupoid induces on the set of the isomorphism classes: the space of the invariant sections
of `F` over the objects of the class, the families of vectors `s Q` of `F Q`, one for every object
`Q` of the class `q`, with `F ψ (s Q) = s Q'` for every morphism `ψ : Q ⟶ Q'` of such objects.

See more: freed-quinn-finite-gauge-group p.8
Convention: `F` is any functor to the hermitian vector spaces, where the source has the lines of the principal bundles on a closed manifold; the fibre is taken as a vector space, without its inner product. -/
def classFibre (q : Quotient (isIsomorphicSetoid C)) :
    Submodule ℂ (∀ Q : ObjectProperty.FullSubcategory fun Q : C => ⟦Q⟧ = q, F.obj Q.obj) :=
  ModuleCat.sectionsSubmodule
    (ObjectProperty.ι (fun Q : C => ⟦Q⟧ = q) ⋙ F ⋙ forget₂ HermitianSpace (ModuleCat ℂ))

omit [IsGroupoid C] in
/-- The value of a section over the isomorphism classes at an object does not depend on the name of
the class of the object. -/
theorem classFibre_apply_eq (s : ∀ q, classFibre F q) {q : Quotient (isIsomorphicSetoid C)} (Q : C)
    (h : ⟦Q⟧ = q) : (s ⟦Q⟧).1 ⟨Q, rfl⟩ = (s q).1 ⟨Q, h⟩ := by
  subst h
  rfl

/-- **The sections over the isomorphism classes are the invariant sections.**  Let `F` be a
hermitian line bundle over a groupoid.  A family `s` of elements of the fibres of the induced line
bundle, one for every isomorphism class of objects, is sent to the invariant section of `F` whose
value at an object `Q` is the value at `Q` of the element `s [Q]`; this is a linear equivalence.

For the groupoid of the principal `Γ`-bundles on a closed oriented manifold `Y`, with `Γ` a finite
group, and for the functor `Q ↦ L_Q` of a cocycle, the space on the left is the space `L²` of the
sections of the induced line bundle over the finite set of the classes of bundles, the vector space
of `Y` in the twisted theory, and the space on the right is the space of the invariant sections of
`Q ↦ L_Q`.

See more: freed-quinn-finite-gauge-group p.11
See more: freed-quinn-finite-gauge-group p.8
Convention: `F` is a functor from any groupoid to the hermitian vector spaces, of any dimension, where the source has the lines of the principal bundles on a closed manifold; the equivalence is one of vector spaces, without the inner product. -/
def classSectionEquiv : (∀ q, classFibre F q) ≃ₗ[ℂ]
    ModuleCat.sectionsSubmodule (F ⋙ forget₂ HermitianSpace (ModuleCat ℂ)) where
  toFun s := ⟨fun Q => (s ⟦Q⟧).1 ⟨Q, rfl⟩, fun {Q Q'} ψ => by
    have h : (⟦Q⟧ : Quotient (isIsomorphicSetoid C)) = ⟦Q'⟧ := Quotient.sound ⟨asIso ψ⟩
    exact (congrArg (F.map ψ) (classFibre_apply_eq F s Q h)).trans
      ((s ⟦Q'⟧).2 (j := ⟨Q, h⟩) (j' := ⟨Q', rfl⟩) (ObjectProperty.homMk ψ))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t := fun _ => ⟨fun Q => t.1 Q.obj, fun ψ => t.2 ψ.hom⟩
  left_inv s := funext fun _ => Subtype.ext <| funext fun Q =>
    classFibre_apply_eq F s Q.obj Q.property
  right_inv _ := rfl

end Published2.FiniteGauge
