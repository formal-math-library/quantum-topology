import Canon.CategoryTheory.Monoidal.Graphical.Soundness
import Canon.CategoryTheory.Monoidal.Graphical.Soundness.Sanity

open CategoryTheory MonoidalCategory FreeMonoidalCategory

namespace QT.Witnesses.CategoryTheory.Monoidal.Graphical.Soundness

/-- The wire labelled `true` of the signature with one morphism variable `false → true`. -/
def arrowWire : CategoricalSignature.arrowBoolSig.Wire := ⟨true⟩

/-- The wire `true` is the codomain of the morphism variable: there is an arrow into it. -/
theorem arrowWire_hom :
    Nonempty ((⟨false⟩ : CategoricalSignature.arrowBoolSig.Wire) ⟶ arrowWire) :=
  ⟨⟨(), rfl, rfl⟩⟩

/-- Selinger's signature of a monoid: one object variable `A`; boxes `true = m : A ⊗ A → A`
and `false = e : I → A`. -/
abbrev monoidSig : MonoidalSignature.{0} :=
  ⟨Unit, Bool, fun b => cond b (.tensor (.of ()) (.of ())) .unit, fun _ => .of ()⟩

/-- The boundary of three parallel wires `A A A`. -/
def monoidBoundary : monoidSig.Boundary := ⟨[(), (), ()]⟩

/-- The layer `m ⊗ id_A` from `A A A` to `A A`: the multiplication on the two lower wires. -/
def monoidLayer : monoidSig.Layer monoidBoundary ⟨[(), ()]⟩ :=
  ⟨[], true, [()], rfl, rfl⟩

/-- The graphical calculus of monoidal categories over the signature of a monoid: terms up to
the monoidal laws, progressive diagrams up to interchange. -/
def monoidCalculus : GraphicalCalculus monoidSig.Term monoidSig.Diagram :=
  MonoidalSignature.graphicalCalculus monoidSig

/-- In `monoidCalculus`, the term `m ⊗ id_A` is drawn as the one-layer diagram `monoidLayer`. -/
theorem monoidCalculus_draw_mul_tensor_id :
    monoidCalculus.draw (A := ((FreeMonoidalCategory.of ()).tensor (.of ())).tensor (.of ()))
      (B := (FreeMonoidalCategory.of ()).tensor (.of ()))
      (.tensor (.gen (S := monoidSig) true) (.id (S := monoidSig) (.of ()))) =
      Quiver.Hom.toPath (V := monoidSig.Boundary) monoidLayer := by
  rfl

end QT.Witnesses.CategoryTheory.Monoidal.Graphical.Soundness

