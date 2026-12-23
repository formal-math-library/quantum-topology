import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Absorb

/-!
# The colour of the source absorbs its own constituents

A simple object with a non-zero coefficient in the image of the colour of the dimensions of a
spherical category under a pivotal functor is a retract of the image of some object, so that colour
absorbs it.

## Main results

* `HandleCalculus.absorbs_of_imageWeight_ne_zero`
-/

open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal Functor.OplaxMonoidal
open Canon Canon.StateSum

namespace HandleCalculus

universe w v u v' u' i i'

variable {k : Type w} [Field k] {D : Type u'} [Category.{v'} D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [IsFiniteSemisimpleSpherical k D]
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → D}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Canon.PivotalCategory C] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]
  (F : C ⥤ D) [F.Monoidal] [F.Additive] [F.Linear k]
  {ι₀ : Type i'} [Fintype ι₀] [DecidableEq ι₀] {J₀ : ι₀ → C}

/-- The image of the colour of the dimensions absorbs every simple object that occurs in it. -/
theorem absorbs_of_imageWeight_ne_zero
    (hF : ∀ X : C, ∃ φ : F.obj (Xᘁ) ⟶ (F.obj X)ᘁ,
      φ ▷ F.obj X ≫ ε_ (F.obj X) (F.obj X)ᘁ =
          μ F Xᘁ X ≫ F.map (ε_ X Xᘁ) ≫ Functor.OplaxMonoidal.η F ∧
        F.obj X ◁ φ ≫ pivotalEvaluation (F.obj X) =
          μ F X Xᘁ ≫ F.map (pivotalEvaluation X) ≫ Functor.OplaxMonoidal.η F)
    (hJ₀ : IsCompleteSimpleFamily k J₀) (hJ : IsCompleteSimpleFamily k J) {a : ι}
    (ha : imageWeight (k := k) F J₀ J a ≠ 0) :
    Absorbs J (imageWeight (k := k) F J₀ J) (J a) := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  have hn : Module.finrank k (J a ⟶ F.obj (J₀ x)) ≠ 0 := fun h => hx (by simp [h])
  let b := Module.finBasis k (J a ⟶ F.obj (J₀ x))
  let j : Fin (Module.finrank k (J a ⟶ F.obj (J₀ x))) := ⟨0, Nat.pos_of_ne_zero hn⟩
  have := hJ.hasScalarEnd a
  exact (absorbs_image F hF hJ₀ hJ (J₀ x)).retract (b j) (qdim k (J a) • traceDual b j)
    (by rw [Linear.comp_smul, basis_comp_traceDual, if_pos rfl, smul_smul,
      mul_inv_cancel₀ (qdim_ne_zero_of_hasScalarEnd (k := k) _), one_smul])

end HandleCalculus
