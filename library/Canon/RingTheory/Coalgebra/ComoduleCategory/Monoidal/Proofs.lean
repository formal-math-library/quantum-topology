/-
Coquasitriangular forms and braidings on comodules: the proof.
-/
import Canon.Lemmas.RingTheory.ComoduleBraidedCategory
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal.Statements

/-!
# Coquasitriangular forms are the braidings of the comodule category: proof
-/

open CategoryTheory MonoidalCategory TensorProduct Coalgebra

universe u

namespace ComodCat

/-- Coquasitriangular forms on a bialgebra over a field are the braidings of its category of left
comodules.

Route: the book leaves the proof to the reader. A form gives a braiding by
`ComodCat.exists_braidedCategory`: colinearity is the exchange axiom, the hexagons are the two
multiplicativity axioms, the convolution inverse gives the inverse maps. A braiding gives a form
by `ComodCat.exists_form_of_braidedCategory`: naturality in the matrix coefficient morphisms to
the regular comodule (`ComodCat.eq_braidMap_of_family`) determines every component from the one at
`H, H`. The form is recovered from that component by `ComodCat.counit_counit_braiding`.
Departure: bialgebras in place of Hopf algebras, as stated. -/
theorem exists_equiv_braidedCategory_proved (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
    ∃ Φ : {r : H →ₗ[k] H →ₗ[k] k // HopfAlgebra.IsCoquasitriangular r} ≃
        BraidedCategory (ComodCat.{u} k H),
      (∀ (r : {r : H →ₗ[k] H →ₗ[k] k // HopfAlgebra.IsCoquasitriangular r})
          (X Y : ComodCat.{u} k H),
        ((Φ r).braiding X Y).hom.1 = LeftComodule.braiding r.1 X.comodule Y.comodule) ∧
      ∀ (c : BraidedCategory (ComodCat.{u} k H)) (a b : H),
        let HH : ComodCat.{u} k H := ⟨ModuleCat.of k H, LeftComodule.self k H⟩
        (Φ.symm c).1 a b =
          LinearMap.mul' k k (TensorProduct.map counit counit
            ((c.braiding HH HH).hom.1 (b ⊗ₜ[k] a))) := by
  choose F hF using fun r : {r : H →ₗ[k] H →ₗ[k] k // HopfAlgebra.IsCoquasitriangular r} =>
    exists_braidedCategory r.1 r.2
  choose G hG₁ hG₂ using fun c : BraidedCategory (ComodCat.{u} k H) =>
    exists_form_of_braidedCategory c
  have read : ∀ (c : BraidedCategory (ComodCat.{u} k H)) (r : H →ₗ[k] H →ₗ[k] k),
      (∀ X Y, (c.braiding X Y).hom.1 = LeftComodule.braiding r X.comodule Y.comodule) →
      ∀ a b : H, let HH : ComodCat.{u} k H := ⟨ModuleCat.of k H, LeftComodule.self k H⟩
        r a b = LinearMap.mul' k k (TensorProduct.map counit counit
          ((c.braiding HH HH).hom.1 (b ⊗ₜ[k] a))) := fun c r h a b => by
    intro HH
    rw [h HH HH]
    exact (counit_counit_braiding r a b).symm
  refine ⟨⟨F, fun c => ⟨G c, hG₁ c⟩, fun r => Subtype.ext ?_, fun c => ?_⟩, hF,
    fun c a b => read c (G c) (hG₂ c) a b⟩
  · refine LinearMap.ext fun a => LinearMap.ext fun b => ?_
    exact (read (F r) (G (F r)) (hG₂ _) a b).trans (read (F r) r.1 (hF r) a b).symm
  · have e : (F ⟨G c, hG₁ c⟩).braiding = c.braiding := funext fun X => funext fun Y =>
      Iso.ext (hom_ext_val ((hF ⟨G c, hG₁ c⟩ X Y).trans (hG₂ c X Y).symm))
    generalize hd : F ⟨G c, hG₁ c⟩ = d at e
    cases c
    cases d
    cases e
    rfl

end ComodCat
