import Canon.Other.Proofs.Category.ScalarEnd
import Canon.Other.Proofs.Category.Spherical
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.QuantumInvariant.StateSum.Contraction
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.LinearAlgebra.DirectSum.TensorProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# The tetrahedral data of a spherical category

Finite semisimple spherical categories in the sense of Barrett and Westbury, the state spaces of
labelled triangles and the functionals of the two oriented labelled tetrahedra.

Composition is written in diagrammatic order, as in the source.
-/

open CategoryTheory MonoidalCategory TensorProduct

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]

/-- A complete family of simple objects: non-zero, pairwise non-isomorphic objects such that
composition identifies every space of morphisms with the direct sum, over the family, of the
tensor products of the morphisms into and out of a member.

-/
structure IsCompleteSimpleFamily {ι : Type*} [DecidableEq ι] (J : ι → C) : Prop where
  /-- The members are non-zero. -/
  id_ne_zero : ∀ i, 𝟙 (J i) ≠ 0
  /-- Different members are not isomorphic. -/
  not_iso : ∀ i j, i ≠ j → IsEmpty (J i ≅ J j)
  /-- Composition through the members of the family is bijective. -/
  composition_bijective : ∀ X Y : C, Function.Bijective
    (DirectSum.toModule k ι (X ⟶ Y) fun i =>
      TensorProduct.lift
        (Linear.comp X (J i) Y : (X ⟶ J i) →ₗ[k] (J i ⟶ Y) →ₗ[k] (X ⟶ Y)))

variable (C) [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RightRigidCategory C] [PivotalCategory C]

/-- A finite semisimple spherical category over a field: an additive spherical category which is
non-degenerate and has a finite complete family of simple objects.


-/
class IsFiniteSemisimpleSpherical : Prop extends IsAdditiveSpherical k C where
  /-- Trace pairings are non-degenerate. -/
  nondegenerate : IsNondegenerateSpherical C
  /-- There is a finite complete family of simple objects. -/
  exists_completeSimpleFamily : ∃ (n : ℕ) (J : Fin n → C), IsCompleteSimpleFamily k J

namespace StateSum

section AdditiveSpherical

variable [IsAdditiveSpherical k C]

instance (priority := 100) finite_hom (X Y : C) : Module.Finite k (X ⟶ Y) :=
  IsAdditiveSpherical.finiteDimensional X Y

instance (priority := 100) hasScalarEnd_tensorUnit : HasScalarEnd_o k (𝟙_ C) :=
  ⟨IsAdditiveSpherical.unit_bijective⟩

variable {C}

/-- The trace pairing of the morphisms `X ⟶ Y` with the morphisms `Y ⟶ X` of an additive
spherical category: the scalar of the trace of the composite. It may be degenerate.

-/
noncomputable def homTracePairing (X Y : C) : (X ⟶ Y) →ₗ[k] (Y ⟶ X) →ₗ[k] k :=
  LinearMap.mk₂ k (fun f g => endScalar k (catTrace (f ≫ g)))
    (fun f f' g => by rw [Preadditive.add_comp, catTrace_add]; exact endScalar_add _ _)
    (fun c f g => by rw [Linear.smul_comp, catTrace_smul]; exact endScalar_smul _ _)
    (fun f g g' => by rw [Preadditive.comp_add, catTrace_add]; exact endScalar_add _ _)
    (fun c f g => by rw [Linear.comp_smul, catTrace_smul]; exact endScalar_smul _ _)

end AdditiveSpherical

variable [IsFiniteSemisimpleSpherical k C] {C}

theorem homTracePairing_flip_injective (X Y : C) :
    Function.Injective (homTracePairing k X Y).flip := by
  refine (injective_iff_map_eq_zero _).2 fun g hg =>
    IsFiniteSemisimpleSpherical.nondegenerate k g fun f => ?_
  exact (endScalar_eq_iff.1 (LinearMap.congr_fun hg f)).trans (zero_smul k _)

theorem homTracePairing_flip_bijective (X Y : C) :
    Function.Bijective (homTracePairing k X Y).flip := by
  have h₁ := LinearMap.finrank_le_finrank_of_injective (homTracePairing_flip_injective k X Y)
  have h₂ := LinearMap.finrank_le_finrank_of_injective (homTracePairing_flip_injective k Y X)
  rw [Subspace.dual_finrank_eq] at h₁ h₂
  exact ⟨homTracePairing_flip_injective k X Y,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
      rw [Subspace.dual_finrank_eq]; exact le_antisymm h₁ h₂)).1
        (homTracePairing_flip_injective k X Y)⟩

/-- The state space `H(a, b, c)` of a positively oriented triangle whose edges opposite its
vertices `0`, `1`, `2` are labelled `a`, `b`, `c`. -/
abbrev triangleSpace (a b c : C) : Type v :=
  b ⟶ a ⊗ c

/-- The morphisms that represent the dual of `H(a, b, c)` under the trace pairing; they label a
negatively oriented triangle. -/
abbrev dualTriangleSpace (a b c : C) : Type v :=
  a ⊗ c ⟶ b

/-- The functional of the positively oriented tetrahedron with edge labels `a = e₀₁`, `b = e₀₂`,
`c = e₁₂`, `d = e₂₃`, `e = e₁₃`, `f = e₀₃`. Its arguments are states of the faces `023`, `012`
and dual states of `123`, `013`.


-/
noncomputable def tetrahedronPos {a b c d e f : C} (β : triangleSpace d f b)
    (δ : triangleSpace c b a) (α : dualTriangleSpace d e c) (γ : dualTriangleSpace e f a) : k :=
  endScalar k (catTrace (β ≫ d ◁ δ ≫ (α_ d c a).inv ≫ α ▷ a ≫ γ))

/-- The functional of the negatively oriented tetrahedron with the same edge labels. Its
arguments are states of the faces `123`, `013` and dual states of `023`, `012`.


-/
noncomputable def tetrahedronNeg {a b c d e f : C} (α : triangleSpace d e c)
    (γ : triangleSpace e f a) (β : dualTriangleSpace d f b) (δ : dualTriangleSpace c b a) : k :=
  endScalar k (catTrace (γ ≫ α ▷ a ≫ (α_ d c a).hom ≫ d ◁ δ ≫ β))

end StateSum

end Canon
