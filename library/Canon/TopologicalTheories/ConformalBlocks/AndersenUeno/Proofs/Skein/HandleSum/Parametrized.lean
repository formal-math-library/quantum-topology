/-
Handle cobordisms of all labels are bijective together.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleSum.Dimension
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Field
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Lagrangian
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# The handles of all labels are bijective together

Let a finite set of labels colour by objects which represent every simple class once.  For one
gluing of parametrised circles, any handle cobordisms of these colours between any models, with
isomorphisms on their arcs, give together a bijection onto the space of the glued surface: they
span, and the dimensions are those of the gluing maps of the simple classes.

## Main results

* `FarTopology.ConformalBlocks.SkeinHandle.bijective_handle_sum`.
-/

open scoped Manifold ContDiff DirectSum
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open BordismPresentation.ModularFunctor Function TensorCat Module

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinHandle

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C} {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T}
  {X : SmoothModel S} {Y : SmoothModel T} {Λ : Type} [Fintype Λ]

/-- **The handles of all labels are bijective together.** -/
theorem bijective_handle_sum (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (σ : Λ ≃ TensorCat.SimpleClass C) {l : T.index → C}
    (lab : T.index → TensorCat.SimpleClass C) (ψl : ∀ j, l j ≅ (lab j).out) {V V' : Λ → C}
    (ψ : ∀ μ, V μ ≅ (σ μ).out) {σ' : Λ → TensorCat.SimpleClass C}
    (ψ' : ∀ μ, V' μ ≅ (σ' μ).out) (φ : ∀ μ, V μ ≅ (V' μ)ᘁ) {lS : Λ → S.index → C}
    (ha : ∀ μ, lS μ a = V μ) (hb : ∀ μ, lS μ b = V' μ) (hl : ∀ μ j, lS μ (G.keep j) = l j)
    (W : ∀ μ, DecoratedCobordism (X.decorate (lS μ)) (Y.decorate l))
    (hW : ∀ μ, IsHandle G X Y
      (RibbonDiagramB.coupon (.of (V μ, true)) (.of (V' μ, false)) (φ μ).hom) (W μ)) :
    Bijective fun x : ∀ μ, Th.functor.obj (⟨X.decorate (lS μ)⟩ : Cob (cobordismLaws C)) =>
      ∑ μ, Th.functor.map (Cob.homMk (S := (⟨X.decorate (lS μ)⟩ : Cob (cobordismLaws C)))
        (T := ⟨Y.decorate l⟩) (W μ) (hW μ).isAdmissible) (x μ) := by
  classical
  have := h.1.1
  let Φ : (∀ μ, Th.functor.obj (⟨X.decorate (lS μ)⟩ : Cob (cobordismLaws C))) →ₗ[ℂ]
      Th.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C)) :=
    ∑ μ, (Th.functor.map (Cob.homMk (S := (⟨X.decorate (lS μ)⟩ : Cob (cobordismLaws C)))
      (T := ⟨Y.decorate l⟩) (W μ) (hW μ).isAdmissible)).hom.hom ∘ₗ LinearMap.proj μ
  suffices hb' : Bijective Φ by
    refine (congrArg Bijective (funext fun x => ?_)).mp hb'
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  -- the class at the second foot is the dual
  have hσ : ∀ μ, σ' μ = TensorCat.SimpleClass.dual ℂ (σ μ) := fun μ => by
    let e : (σ μ).out ≅ ((σ' μ).out)ᘁ := (ψ μ).symm ≪≫ φ μ ≪≫
      ⟨rightAdjointMate (ψ' μ).inv, rightAdjointMate (ψ' μ).hom,
        by rw [← comp_rightAdjointMate, (ψ' μ).hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, (ψ' μ).inv_hom_id, rightAdjointMate_id]⟩
    have h0 : e.inv ≠ 0 := fun h0 =>
      TensorCat.SimpleClass.id_out_ne_zero (σ μ) (by rw [← e.hom_inv_id, h0, Limits.comp_zero])
    have : σ μ = TensorCat.SimpleClass.dual ℂ (σ' μ) :=
      by_contra fun hne => h0 (dual_hom_eq_zero hne e.inv)
    rw [this, TensorCat.SimpleClass.dual_dual]
  -- they span
  have hsur : Surjective Φ := by
    obtain ⟨Y₀, B, q, hq⟩ := exists_isHandleMap G X
    obtain ⟨W₀, hW₀, hs⟩ := exists_surjective_handle_sum h hD hT hq
      (V := fun p => V (σ.symm p)) (V' := fun p => V' (σ.symm p))
      (fun p => ψ (σ.symm p) ≪≫ eqToIso (congrArg TensorCat.SimpleClass.out (σ.apply_symm_apply p)))
      (fun p => φ (σ.symm p)) (lS := fun p => lS (σ.symm p)) (fun p => ha _) (fun p => hb _)
      fun p j => hl _ j
    have hiso := isIso_cylinderMor Y₀ Y (Morphism.id T) l
    let c : (⟨Y₀.decorate l⟩ : Cob (cobordismLaws C)) ⟶ ⟨Y.decorate l⟩ :=
      cylinderMor Y₀ Y (Morphism.id T) l
    have key : ∀ p, Cob.homMk (S := (⟨X.decorate (lS (σ.symm p))⟩ : Cob (cobordismLaws C)))
        (T := ⟨Y₀.decorate l⟩) (W₀ p) (hW₀ p).isAdmissible ≫ c =
        Cob.homMk (S := (⟨X.decorate (lS (σ.symm p))⟩ : Cob (cobordismLaws C)))
          (T := ⟨Y.decorate l⟩) (W (σ.symm p)) (hW _).isAdmissible := fun p => by
      have e := glueClass_eq (hW (σ.symm p)) (hW₀ p) (hW _).carriesLagrangians
        (hW₀ p).carriesLagrangians X Y
      simp only [glueClass, cylinderMor_id] at e
      exact ((Category.id_comp _).symm.trans e).trans
        ((Category.id_comp _).trans (Category.comp_id _))
    intro y
    obtain ⟨y₀, hy₀⟩ :=
      (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (@asIso _ _ _ _ c hiso))).surjective y
    obtain ⟨x, hx⟩ := hs y₀
    let E := Equiv.piCongrLeft'
      (fun μ => Th.functor.obj (⟨X.decorate (lS μ)⟩ : Cob (cobordismLaws C))) σ
    obtain ⟨x', hx'⟩ : ∃ x' : ∀ μ, Th.functor.obj (⟨X.decorate (lS μ)⟩ :
        Cob (cobordismLaws C)), ∀ p, x' (σ.symm p) = x p :=
      ⟨E.symm x, fun p => congrFun (E.apply_symm_apply x) p⟩
    refine ⟨x', Eq.trans ?_ hy₀⟩
    rw [← hx, map_sum]
    simp only [Φ, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rw [← σ.symm.sum_comp]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hx' p, ← key p, Th.functor.map_comp]
    rfl
  -- the dimensions are those of the gluing maps of the classes
  have hdim : finrank ℂ (∀ μ, Th.functor.obj (⟨X.decorate (lS μ)⟩ : Cob (cobordismLaws C))) =
      finrank ℂ (Th.functor.obj (⟨Y.decorate l⟩ : Cob (cobordismLaws C))) := by
    obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
    let G' := swapGluing G
    have hex : ∀ p : TensorCat.SimpleClass C,
        ∃ c : (TensorCat.SimpleClass.dual ℂ p).out ⊗ p.out ⟶ 𝟙_ C, c ≠ 0 := fun p => by
      obtain ⟨c, hc⟩ := mate_surjective (p := p.out) (q := (TensorCat.SimpleClass.dual ℂ p).out)
        (dualOutIso p).inv
      refine ⟨c, fun h0 => TensorCat.SimpleClass.id_out_ne_zero
        (TensorCat.SimpleClass.dual ℂ p) ?_⟩
      rw [← (dualOutIso p).inv_hom_id, ← hc, h0,
        show mate (0 : (TensorCat.SimpleClass.dual ℂ p).out ⊗ p.out ⟶ 𝟙_ C) = 0 from
          map_zero (mateHom p.out _), Limits.zero_comp]
    choose c hc using hex
    rw [finrank_decorate_congr h hD hT Y l lab ψl,
      ← (LinearEquiv.ofBijective _
        (hT.bijective_toModule_glueMap h hD M G' lab _ c hc)).finrank_eq,
      Module.finrank_pi_fintype, Module.finrank_directSum]
    let e : Λ ≃ TensorCat.SimpleClass C :=
      σ.trans ((TensorCat.SimpleClass.dual_involutive (C := C) ℂ).toPerm)
    rw [← e.sum_comp]
    refine Finset.sum_congr rfl fun μ _ => ?_
    show _ = finrank ℂ (Th.space S (glueLab G' (TensorCat.SimpleClass.dual ℂ (σ μ))
      (TensorCat.SimpleClass.dual ℂ (TensorCat.SimpleClass.dual ℂ (σ μ))) lab))
    rw [TensorCat.SimpleClass.dual_dual, ← hσ]
    refine (finrank_decorate_congr h hD hT X (lS μ) (glueLab G (σ μ) (σ' μ) lab) fun j =>
      Classical.choice ?_).trans
      (congrArg (fun L => finrank ℂ (Th.space S L)) (funext fun j => ?_))
    · rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
      · exact ⟨eqToIso (hl μ k) ≪≫ ψl k ≪≫
          eqToIso (congrArg TensorCat.SimpleClass.out (Labels.glueLab_keep G _ _ lab k).symm)⟩
      · exact ⟨eqToIso (ha μ) ≪≫ ψ μ ≪≫
          eqToIso (congrArg TensorCat.SimpleClass.out (Labels.glueLab_fst G _ _ lab).symm)⟩
      · exact ⟨eqToIso (hb μ) ≪≫ ψ' μ ≪≫
          eqToIso (congrArg TensorCat.SimpleClass.out (Labels.glueLab_snd G _ _ lab).symm)⟩
    · rcases Labels.keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
      · exact (Labels.glueLab_keep G _ _ lab k).trans (Labels.glueLab_keep G' _ _ lab k).symm
      · exact (Labels.glueLab_fst G _ _ lab).trans (Labels.glueLab_snd G' _ _ lab).symm
      · exact (Labels.glueLab_snd G _ _ lab).trans (Labels.glueLab_fst G' _ _ lab).symm
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).2 hsur, hsur⟩

end FarTopology.ConformalBlocks.SkeinHandle

end
