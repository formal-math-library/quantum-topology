/-
Diagrams in a linear category with enough compact projectives have enough compact projectives.
-/
import Canon.Lemmas.PrTensor.CompactGenerators
import Canon.Lemmas.PrTensor.CompactProjectiveAbelian
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Linear.FunctorCategory

/-!
# Compact projective diagrams

The free diagram on a compact projective object at one place of the shape is compact projective,
and these generate.

* `RigidField.hasEnoughCompactProjectives_functor`: diagrams of a small shape in a category with
  enough compact projectives have enough compact projectives.
* `RigidField.isLocallyPresentable_functor`: they form a locally presentable category.
-/

universe u

namespace BraidedDualizability.RigidField

open CategoryTheory CategoryTheory.Limits Opposite PrTensor

variable (k : Type u) [Field k] {J : Type u} [SmallCategory J]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]

/-- The free diagram on a compact projective object is compact projective. -/
theorem isCompactProjective_evaluationLeftAdjoint [HasColimitsOfSize.{u, u} M] {m : M}
    (hm : IsCompactProjective k m) (j : J) :
    IsCompactProjective k ((evaluationLeftAdjoint M j).obj m) := by
  unfold IsCompactProjective at hm ⊢
  let adj := evaluationAdjunctionRight M j
  let e : (linearCoyoneda k (J ⥤ M)).obj (op ((evaluationLeftAdjoint M j).obj m)) ≅
      (evaluation J M).obj j ⋙ (linearCoyoneda k M).obj (op m) :=
    NatIso.ofComponents (fun X => LinearEquiv.toModuleIso
      { toFun := fun f => adj.homEquiv m X f
        invFun := (adj.homEquiv m X).symm
        map_add' := fun f g => by simp [Adjunction.homEquiv_apply]
        map_smul' := fun r f => by simp [Adjunction.homEquiv_apply]
        left_inv := (adj.homEquiv m X).symm_apply_apply
        right_inv := (adj.homEquiv m X).apply_symm_apply })
      (fun {X Y} φ => by ext f; exact adj.homEquiv_naturality_right f φ)
  exact preservesColimits_of_natIso e.symm

variable {k}

/-- In an abelian category, a class of objects that is closed under coequalisers and maps
epimorphically to every object contains every object. -/
theorem eq_top_of_forall_exists_epi {A : Type*} [Category* A] [Abelian A] (P : ObjectProperty A)
    [P.IsClosedUnderColimitsOfShape WalkingParallelPair]
    (h : ∀ X, ∃ (Y : A) (π : Y ⟶ X), P Y ∧ Epi π) : P = ⊤ := by
  refine top_unique fun X _ => ?_
  obtain ⟨Y, π, hY, hπ⟩ := h X
  obtain ⟨Z, ρ, hZ, hρ⟩ := h (kernel π)
  have hc := isCokernelEpiComp (Abelian.epiIsCokernelOfKernel
    (KernelFork.ofι (kernel.ι π) (kernel.condition π)) (kernelIsKernel π)) ρ rfl
  exact P.prop_of_isColimit hc (by rintro ⟨⟩ <;> assumption)

/-- Diagrams of a small shape in a category with enough compact projectives have enough compact
projectives. -/
theorem hasEnoughCompactProjectives_functor (h : HasEnoughCompactProjectives k M) :
    HasEnoughCompactProjectives k (J ⥤ M) := by
  obtain ⟨hM, ι, G, hG, hgen⟩ := h
  let G' : J × ι → (J ⥤ M) := fun p => (evaluationLeftAdjoint M p.1).obj (G p.2)
  refine ⟨inferInstance, J × ι, G',
    fun p => isCompactProjective_evaluationLeftAdjoint k (hG p.2) p.1, ?_⟩
  let := PrTensorLemmas.CompactGenerators.abelian (k := k) (G := G) ⟨hG, hgen⟩
  have hclosed := PrTensorLemmas.isClosedUnderColimitsOfShape_colimitsClosure G'
  have := hclosed (ULiftHom.{u} (ULift.{u} WalkingParallelPair))
  have := ObjectProperty.IsClosedUnderColimitsOfShape.of_equivalence
    (P := (ObjectProperty.ofObj G').colimitsClosure (fun J : Cat.{u, u} => (J : Type u)))
    (ULiftHomULiftCategory.equiv.{u, u} WalkingParallelPair).symm
  refine eq_top_of_forall_exists_epi _ fun X => ?_
  let S : Type u := Σ p : J × ι, (G p.2 ⟶ X.obj p.1)
  let π : (∐ fun s : S => G' s.1) ⟶ X := Sigma.desc fun s =>
    ((evaluationAdjunctionRight M s.1.1).homEquiv _ X).symm s.2
  refine ⟨_, π, (hclosed (Discrete S)).1 _ ⟨⟨⟨_, _, colimit.isColimit _⟩, fun s =>
    ObjectProperty.colimitsClosure.of_mem _ (ObjectProperty.ofObj_apply _ s.as.1)⟩⟩,
    ⟨fun {Y} a b hab => ?_⟩⟩
  ext j
  refine (PrTensorLemmas.isStrongGenerator_of_colimitsClosure_eq_top _ hgen).1 _ _ ?_
  rintro _ ⟨i⟩ g
  have h1 := congrArg (fun t => Sigma.ι (fun s : S => G' s.1) ⟨(j, i), g⟩ ≫ t) hab
  simp only [π, Sigma.ι_desc_assoc] at h1
  have h2 := congrArg ((evaluationAdjunctionRight M j).homEquiv (G i) Y) h1
  simpa [Adjunction.homEquiv_naturality_right] using h2

/-- Diagrams of a small shape in a category with enough compact projectives form a locally
presentable category. -/
theorem isLocallyPresentable_functor (h : HasEnoughCompactProjectives k M) :
    IsLocallyPresentable.{u} (J ⥤ M) := by
  obtain ⟨hJ, ι, G, hG, hgen⟩ := hasEnoughCompactProjectives_functor (J := J) h
  have := PrTensorLemmas.isLocallyFinitelyPresentable_of_colimitsClosure_eq_top k G hG hgen
  exact ⟨⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, this⟩⟩

end BraidedDualizability.RigidField
