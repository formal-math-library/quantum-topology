/-
The gluing maps span and the cutting maps separate.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Diagonal
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Bijective
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Sphere.SphereIso
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Theory.RespectsEval

/-!
# Gluings span and cuttings separate

For the coupons of dual classes a weighted sum of cuttings followed by gluings is bijective, so
the images of the gluing maps span and only zero is killed by all cutting maps.

## Main results

* `BordismPresentation.ModularFunctor.HasInvariantValue.hasSpanningGluings`,
  `HasInvariantValue.hasSeparatingCuttings`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory TensorCat
open DGGPR DGGPR.Spanning RibbonGraphB Set Function

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)]

/-- The dual of the representative of the dual class is the representative. -/
def outDualIso [IsFusion ℂ C] (p : TensorCat.SimpleClass C) : p.out ≅
    ((TensorCat.SimpleClass.dual ℂ p).out)ᘁ :=
  (dualOutIso (TensorCat.SimpleClass.dual ℂ p) ≪≫
    eqToIso (congrArg TensorCat.SimpleClass.out (TensorCat.SimpleClass.dual_dual ℂ p))).symm

variable (h : IsModular ℂ θ) {I : InvariantData θ} {D : ℂ} (hD : D ^ 2 = premodularDim ℂ θ)
  {Th : GraphTheory C} (hT : HasInvariantValue I D Th)

include h hD hT

/-- **Gluing and cutting along one circle give together a bijection**, between some models. -/
theorem HasInvariantValue.exists_sum_glue_coglue {S T : ParametrizedSurface} {a b : S.index}
    (G : Gluing S a b T) (l : T.index → TensorCat.SimpleClass C) :
    have := h.1.1
    ∃ (Y : SmoothModel T) (z : TensorCat.SimpleClass C → ℂ)
      (c : ∀ p : TensorCat.SimpleClass C, p.out ⊗ (TensorCat.SimpleClass.dual ℂ p).out ⟶ 𝟙_ C)
      (g : ∀ p, Th.space S (glueLab G (TensorCat.SimpleClass.dual ℂ p) p l) →ₗ[ℂ]
        Th.functor.obj ⟨Y.decorate fun j => (l j).out⟩)
      (k : ∀ p, Th.functor.obj ⟨Y.decorate fun j => (l j).out⟩ →ₗ[ℂ]
        Th.space S (glueLab G (TensorCat.SimpleClass.dual ℂ p) p l))
      (e : Th.space T l ≃ₗ[ℂ] Th.functor.obj ⟨Y.decorate fun j => (l j).out⟩),
      (∀ p x, e (Th.glueMap G l _ p (c p) x) = g p x) ∧
      (∀ p x, Th.coglueMap G l _ p (outDualIso p).inv x = k p (e x)) ∧
      Bijective fun v => ∑ p, z p • g p (k p v) := by
  have := h.1.1
  obtain ⟨Y, B, q, hq⟩ := exists_isHandleMap (swapGluing G) (model S)
  obtain ⟨z, W, W', hW, hW', hbij⟩ := hT.exists_bijective_handle_sum h hD hq
    (l := fun j => (l j).out) (σ' := fun p => (TensorCat.SimpleClass.dual ℂ p).out) outDualIso
    (lS := fun p i => (glueLab G (TensorCat.SimpleClass.dual ℂ p) p l i).out)
    (fun p => congrArg TensorCat.SimpleClass.out (Labels.glueLab_snd G _ p l))
    (fun p => congrArg TensorCat.SimpleClass.out (Labels.glueLab_fst G _ p l))
    (fun p j => congrArg TensorCat.SimpleClass.out (Labels.glueLab_keep G _ p l j))
  choose c hc using fun p : TensorCat.SimpleClass C => mate_surjective _ _ (outDualIso p).hom
  let L : T.index → C := fun j => (l j).out
  let e : Th.space T l ≃ₗ[ℂ] Th.functor.obj ⟨Y.decorate L⟩ :=
    FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (@asIso _ _ _ _
      (cylinderMor (model T) Y (Morphism.id T) L)
      (isIso_cylinderMor (model T) Y (Morphism.id T) L)))
  have he : ∀ x, e x = Th.functor.map (cylinderMor (model T) Y (Morphism.id T) L) x := fun _ => rfl
  refine ⟨Y, z, c, fun p => (Th.functor.map (Cob.homMk (W p) (hW p).isAdmissible)).hom.hom,
    fun p => (Th.functor.map (Cob.homMk (W' p) (hW' p).isAdmissible)).hom.hom, e,
    fun p x => ?_, fun p x => ?_, hbij⟩
  · rw [he]
    refine (map_map_apply Th _ _ x).trans (congrArg (fun φ => Th.functor.map φ x) ?_)
    have hW₀ : IsHandle (swapGluing G) (model S) Y (RibbonDiagramB.coupon (.of (p.out, true))
        (.of ((TensorCat.SimpleClass.dual ℂ p).out, false)) (mate (c p))) (W p) :=
          (hc p).symm ▸ hW p
    rw [← glueMor_eq G _ _ _ (c p) hW₀, glueClass, cylinderMor_id (model S)]
    refine (eq_whisker (Category.id_comp _) _).trans ((Category.assoc _ _ _).trans ?_)
    refine (whisker_eq _ ((cylinderMor_comp_id Y (model T) Y (Morphism.id T) L).trans
      (cylinderMor_id Y L))).trans (Category.comp_id _)
  · rw [he]
    refine Eq.trans ?_ (map_map_apply Th _ _ x).symm
    refine congrArg (fun φ => Th.functor.map φ x) ?_
    rw [← coglueMor_eq G _ _ _ _ (hW' p), coglueClass, cylinderMor_id (model S)]
    exact congrArg _ (Category.comp_id _)

/-- **The gluing maps span.** -/
theorem HasInvariantValue.hasSpanningGluings : Th.HasSpanningGluings := by
  intro S T a b G l N hN
  obtain ⟨Y, z, c, g, k, e, hg, -, hbij⟩ := hT.exists_sum_glue_coglue h hD G l
  refine eq_top_iff.2 fun x _ => ?_
  obtain ⟨v, hv⟩ := hbij.2 (e x)
  have hx : x = ∑ p, z p • Th.glueMap G l _ p (c p) (k p v) := e.injective (by
    simp only [map_sum, map_smul, hg]
    exact hv.symm)
  rw [hx]
  exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ _ (hN _ _ _ _)

/-- **The cutting maps separate.** -/
theorem HasInvariantValue.hasSeparatingCuttings : Th.HasSeparatingCuttings := by
  intro S T a b G l x hx
  obtain ⟨Y, z, c, g, k, e, -, hk, hbij⟩ := hT.exists_sum_glue_coglue h hD G l
  refine e.injective ((hbij.1 ?_).trans (map_zero e).symm)
  simp only [← hk, hx, map_zero, smul_zero]

end BordismPresentation.ModularFunctor

end
