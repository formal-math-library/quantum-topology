import Canon.Skein.Algebra.Stacking.Widening.Surjective

noncomputable section

open Set Kauffman
open scoped Manifold ContDiff

local notation "𝕀" => Ioo (-1 : ℝ) 1

namespace StackingSurjective

attribute [local instance] fact_finrank_plane

/-- The empty surface: the empty open subset of the plane `ℝ × ℝ`. -/
abbrev EmptyPlane : Type := ↥(⊥ : TopologicalSpace.Opens (ℝ × ℝ))

/-- The empty surface has no point. -/
theorem isEmpty_emptyPlane : IsEmpty EmptyPlane :=
  ⟨fun x => TopologicalSpace.Opens.mem_bot.mp x.2⟩

/-- The open thickening of the empty surface has no point. -/
theorem isEmpty_emptyPlane_thick : IsEmpty (EmptyPlane × 𝕀) :=
  ⟨fun x => isEmpty_emptyPlane.false x.1⟩

variable (o : ManifoldOrientation (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ, ℝ)) (EmptyPlane × 𝕀))

/-- On the thickened empty surface there is no Kauffman relation. -/
theorem skeinRelations_emptyPlane : skeinRelations (EmptyPlane × 𝕀) o = ∅ :=
  eq_empty_of_forall_notMem fun _ hx => by
    rcases hx with ⟨β, -⟩ | ⟨β, -⟩ <;>
      exact (isEmpty_emptyPlane_thick.false (β SkeinCube.center)).elim

/-- On the thickened empty surface all framed link classes are equal. -/
theorem subsingleton_framedLinkClass_emptyPlane :
    Subsingleton (FramedLinkClass (EmptyPlane × 𝕀)) := by
  refine ⟨fun a b => ?_⟩
  induction a using Quot.ind
  induction b using Quot.ind
  rename_i L L'
  refine Quot.sound ⟨ContinuousMap.id _,
    ContinuousMap.HomotopicWith.refl _ ⟨Homeomorph.refl _, rfl⟩, ?_⟩
  have := isEmpty_emptyPlane_thick
  exact Subsingleton.elim _ _

/-- The character `[L] ↦ 1` of the skein algebra of the empty surface. -/
def emptyCharacter : SkeinAlgebra EmptyPlane o ℂ (-1) →ₐ[ℂ] ℂ :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ fun _ => 1, by
    rintro x y (⟨L₁, L₂, L, -, -, -, rfl, rfl⟩ | ⟨L, -, rfl, rfl⟩ | ⟨z, hz, rfl, rfl⟩)
    · simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_one]
    · simp only [FreeAlgebra.lift_ι_apply, map_one]
    · rw [skeinRelations_emptyPlane, image_empty, Submodule.span_empty,
        Submodule.mem_bot] at hz
      simp only [hz, map_zero]⟩

/-- The due's statement at its smallest case: on the empty surface, for every orientation `o` of
its thickening, `SkeinAlgebra.ofSkeinModule EmptyPlane o ℂ (-1)` is bijective. -/
theorem ofSkeinModule_negOne_bijective_emptyPlane :
    Function.Bijective (SkeinAlgebra.ofSkeinModule EmptyPlane o ℂ (-1)) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx => ?_,
    ofSkeinModule_negOne_surjective EmptyPlane o⟩
  have := subsingleton_framedLinkClass_emptyPlane
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  set e : FramedLinkClass (EmptyPlane × 𝕀) := Quot.mk _ (FramedLink.empty _)
  have hf : f = Finsupp.single e (f e) :=
    Finsupp.ext fun c => by rw [Subsingleton.elim c e, Finsupp.single_eq_same]
  have h1 := congrArg (emptyCharacter o) hx
  rw [hf] at h1
  simp only [SkeinAlgebra.ofSkeinModule, Submodule.liftQ_apply, LinearMap.comp_apply,
    Finsupp.linearCombination_single, AlgHom.toLinearMap_apply, map_smul, map_zero,
    emptyCharacter, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply,
    smul_eq_mul, mul_one] at h1
  rw [hf, h1, Finsupp.single_zero, Submodule.Quotient.mk_zero]

end StackingSurjective
