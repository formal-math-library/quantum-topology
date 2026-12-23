import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty
import Mathlib.Geometry.Diffeology.Basic
import Mathlib.Topology.Category.DeltaGenerated
import Mathlib.Topology.Homotopy.HomotopyGroup

universe u

open CategoryTheory HomotopicalAlgebra Topology Topology.Homotopy unitInterval

namespace DeltaGenerated

def weakHomotopyEquivalences : MorphismProperty DeltaGenerated.{u} := fun X Y f =>
  Function.Bijective (ZerothHomotopy.lift (ZerothHomotopy.mk ∘ f.hom.hom)
    fun _ _ p => ZerothHomotopy.sound (p.map f.hom.hom.continuous)) ∧
  ∀ (n : ℕ) (x : X), Function.Bijective (Quotient.map' (s₁ := GenLoop.Homotopic.setoid (Fin n) x)
    (s₂ := GenLoop.Homotopic.setoid (Fin n) (f.hom.hom x))
    (fun p => (⟨f.hom.hom.comp p.1, fun t ht => congrArg f.hom.hom (p.2 t ht)⟩ :
      Ω^ (Fin n) Y (f.hom.hom x)))
    (fun _ _ ⟨H⟩ => ⟨H.compContinuousMap f.hom.hom⟩) : π_ n X x → π_ n Y (f.hom.hom x))

def serreFibrations : MorphismProperty DeltaGenerated.{u} := fun X Y p =>
  ∀ (n : ℕ) (g : C(I^(Fin n), X)) (H : C((I^(Fin n)) × I, Y)),
    (∀ c, H (c, 0) = p.hom.hom (g c)) →
      ∃ G : C((I^(Fin n)) × I, X), (∀ c, G (c, 0) = g c) ∧ p.hom.hom.comp G = H

def cofibrations : MorphismProperty DeltaGenerated.{u} :=
  (weakHomotopyEquivalences ⊓ serreFibrations).llp

namespace modelCategoryQuillen

scoped instance instCategoryWithWeakEquivalences :
    CategoryWithWeakEquivalences DeltaGenerated.{u} where
  weakEquivalences := weakHomotopyEquivalences

scoped instance instCategoryWithFibrations : CategoryWithFibrations DeltaGenerated.{u} where
  fibrations := serreFibrations

scoped instance instCategoryWithCofibrations : CategoryWithCofibrations DeltaGenerated.{u} where
  cofibrations := DeltaGenerated.cofibrations

@[simp]
lemma weakEquivalences_eq :
    HomotopicalAlgebra.weakEquivalences DeltaGenerated.{u} = weakHomotopyEquivalences :=
  rfl

@[simp]
lemma fibrations_eq : HomotopicalAlgebra.fibrations DeltaGenerated.{u} = serreFibrations :=
  rfl

@[simp]
lemma cofibrations_eq :
    HomotopicalAlgebra.cofibrations DeltaGenerated.{u} = DeltaGenerated.cofibrations :=
  rfl

end modelCategoryQuillen

end DeltaGenerated
