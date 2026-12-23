/-
Statement: coquasitriangular forms and braidings on comodules.
-/
import Canon.RingTheory.Bialgebra.Coquasitriangular
import Canon.RingTheory.Coalgebra.Comodule.Braiding
import Canon.RingTheory.Coalgebra.ComoduleCategory.Monoidal
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# Coquasitriangular forms are the braidings of the comodule category: statement
-/

open CategoryTheory MonoidalCategory TensorProduct Coalgebra

universe u

namespace ComodCat

/-- For a bialgebra `H` over a field, the coquasitriangular forms on `H` correspond bijectively
to the braidings of the monoidal category of all left comodules: a form `r` goes to the braiding
`x ⊗ y ↦ ∑ r y₋₁ x₋₁ • y₀ ⊗ x₀`, and a braiding `c` to the form
`(a, b) ↦ (ε ⊗ ε) (c (b ⊗ a))`, the component at `H` and `H`, coacting by its comultiplication.

First proved or stated (we believe): Larson, Towber (1991), Two dual classes of bialgebras related to the concepts of "quantum group" and "quantum Lie algebra"; Majid (1991), Representations, duals and quantum doubles of monoidal categories; Joyal, Street (1991), An introduction to Tannaka duality and quantum groups.
See more: egno-tensor-categories p.218
Catalogue: qt-thm-w-coquasitriangular-forms-are-the-same-as-braiding -/
theorem exists_equiv_braidedCategory (k H : Type u) [Field k] [Ring H] [Bialgebra k H] :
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
  sorry

end ComodCat
