/-
The dimensions of decorated surfaces with simple colours depend on the classes alone.
-/
import Canon.TopologicalTheories.ConformalBlocks.AndersenUeno.Proofs.Skein.HandleSum.Span
import Canon.Lemmas.CGP.UnitBall.Model
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.Spanning

/-!
# Dimensions and isomorphic colours

A sphere with two holes glued at one circle gives a surface back, and the handles of one gluing
span.  As the space of that sphere is at most a line, and is zero unless its colours are dual, the
dimension of the space of a surface with simple colours does not change when one colour is
replaced by an isomorphic one.

## Main results

* `FarTopology.ConformalBlocks.SkeinHandle.finrank_decorate_congr`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open BordismPresentation.ModularFunctor Function TensorCat Module

noncomputable section

namespace FarTopology.ConformalBlocks.SkeinHandle

variable {C : Type 1} [Category.{0} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C]
  {θ : 𝟭 C ≅ 𝟭 C} [Fintype (TensorCat.SimpleClass C)] {I : InvariantData θ} {D : ℂ}
  {Th : GraphTheory C} {S : ParametrizedSurface}

omit [Preadditive C] [Linear ℂ C] [BraidedCategory C] [MonoidalPreadditive C]
  [MonoidalLinear ℂ C] [Fintype (TensorCat.SimpleClass C)] in
/-- Any two models give spaces of one dimension. -/
theorem finrank_decorate_model (Th : GraphTheory C) (X Y : SmoothModel S) (l : S.index → C) :
    finrank ℂ (Th.functor.obj ⟨X.decorate l⟩) = finrank ℂ (Th.functor.obj ⟨Y.decorate l⟩) :=
  (FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (modelIso X Y l))).finrank_eq

/-- The space of a sphere with two holes is the morphisms from the unit into the two colours. -/
theorem finrank_decorate_pair (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) {R : ParametrizedSurface} (Q : StandardSphere R 2)
    (m : R.index → C) {p r : TensorCat.SimpleClass C} (ψ₀ : m (Q.order 0) ≅ p.out)
    (ψ₁ : m (Q.order 1) ≅ r.out) :
    finrank ℂ (Th.functor.obj ⟨(model R).decorate m⟩) =
      finrank ℂ (𝟙_ C ⟶ tensorWord [p.out, r.out]) := by
  obtain ⟨M⟩ := CGP.UnitBall.nonempty_model
  rw [← (LinearEquiv.ofBijective _ (hT.bijective_sphereVec h hD M
    (hT.respectsEval (θ := θ) h) (allProjective h) Q m)).finrank_eq]
  have hw : (List.ofFn fun k => m (Q.order k)) = [m (Q.order 0), m (Q.order 1)] := by
    simp [List.ofFn_succ]
  exact (Linear.homCongr ℂ (Iso.refl (𝟙_ C)) (eqToIso (congrArg tensorWord hw) ≪≫
    tensorIso ψ₀ (tensorIso ψ₁ (Iso.refl (𝟙_ C))))).finrank_eq

/-- **One colour may be replaced by an isomorphic one without losing dimensions.** -/
theorem finrank_decorate_le (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (i : S.index) (l : S.index → C) (W : C)
    (r : TensorCat.SimpleClass C) (ψ : l i ≅ r.out) (ψW : W ≅ r.out) :
    open Classical in
    finrank ℂ (Th.functor.obj ⟨(model S).decorate l⟩) ≤
      finrank ℂ (Th.functor.obj ⟨(model S).decorate (update l i W)⟩) := by
  classical
  have := h.1.1
  obtain ⟨E, hE, hEe, hEd⟩ := exists_extendedDiscs S
  let G₁ := plugGluing hE hEe hEd i
    (isDiscHomeo_refl : IsDiscHomeo (S := pairSphere) (T := pairSphere) (_root_.Equiv.refl _)
      (Homeomorph.refl _))
  let G := swapGluing G₁
  -- the colour at the foot of the surface
  let p₀ := TensorCat.SimpleClass.dual ℂ r
  let σ' : TensorCat.SimpleClass C → C := fun p =>
    if p = p₀ then W else (TensorCat.SimpleClass.dual ℂ p).out
  have hφ : ∀ p : TensorCat.SimpleClass C, Nonempty (p.out ≅ (σ' p)ᘁ) := fun p => by
    obtain ⟨e⟩ : Nonempty ((TensorCat.SimpleClass.dual ℂ p).out ≅ σ' p) := by
      by_cases hp : p = p₀
      · exact ⟨eqToIso (congrArg TensorCat.SimpleClass.out (by
          rw [hp]; exact TensorCat.SimpleClass.dual_dual ℂ r)) ≪≫ ψW.symm ≪≫
            eqToIso (if_pos hp).symm⟩
      · exact ⟨eqToIso (if_neg hp).symm⟩
    exact ⟨outDualIso p ≪≫
      ⟨rightAdjointMate e.inv, rightAdjointMate e.hom,
        by rw [← comp_rightAdjointMate, e.hom_inv_id, rightAdjointMate_id],
        by rw [← comp_rightAdjointMate, e.inv_hom_id, rightAdjointMate_id]⟩⟩
  let φ : ∀ p : TensorCat.SimpleClass C, p.out ≅ (σ' p)ᘁ := fun p => (hφ p).some
  let lS : TensorCat.SimpleClass C → (bandUnion S).index → C := fun p =>
    glueLab G p.out (σ' p) l
  obtain ⟨Y, B, q, hq⟩ := exists_isHandleMap G (model (bandUnion S))
  obtain ⟨_, hH, hsur⟩ := exists_surjective_handle_sum h hD hT hq
    (fun p => Iso.refl p.out) φ (lS := lS) (fun p => Labels.glueLab_fst G _ _ l)
    (fun p => Labels.glueLab_snd G _ _ l) fun p j => Labels.glueLab_keep G _ _ l j
  -- the spaces of the summands
  have hsplit : ∀ p, finrank ℂ (Th.functor.obj ⟨(model (bandUnion S)).decorate (lS p)⟩) =
      finrank ℂ (Th.functor.obj ⟨(model S).decorate (update l i (σ' p))⟩) *
        finrank ℂ (𝟙_ C ⟶ tensorWord [p.out, r.out]) := fun p => by
    let P := bandUnionSplit S
    let m : pairSphere.index → C := fun k => lS p (Sum.inr k)
    have hS : ∀ j, lS p (Sum.inl j) = update l i (σ' p) j := fun j => by
      by_cases hj : j = i
      · subst hj
        exact (Labels.glueLab_snd G _ _ l).trans (update_self (f := l) _ _).symm
      · have e : G.keep j = Sum.inl j := if_neg hj
        rw [update_of_ne hj, ← e]
        exact Labels.glueLab_keep G _ _ l j
    have hn : lS p = unionLab P (update l i (σ' p)) m := funext fun x => by
      rcases x with j | k
      · exact hS j
      · rfl
    have hm0 : m (pairStandard.order 0) = p.out := Labels.glueLab_fst G _ _ l
    have hm1 : m (pairStandard.order 1) = l i := by
      have e : G.keep i = Sum.inr 1 := if_pos rfl
      show lS p (Sum.inr 1) = _
      rw [← e]
      exact Labels.glueLab_keep G _ _ l i
    rw [(FGModuleCat.isoToLinearEquiv (Th.functor.mapIso (unionCob P (model S) (model pairSphere)
        (model (bandUnion S)) hn) ≪≫ (Th.monoidal.μIso _ _).symm)).finrank_eq,
      ← finrank_decorate_pair h hD hT pairStandard m (eqToIso hm0) (eqToIso hm1 ≪≫ ψ)]
    exact Module.finrank_tensorProduct
  -- they span, and at most one of them is not zero
  have hle := LinearMap.finrank_le_finrank_of_surjective (f :=
    ∑ p, (Th.functor.map (Cob.homMk (S := (⟨(model (bandUnion S)).decorate (lS p)⟩ :
      Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) _ (hH p).isAdmissible)).hom.hom ∘ₗ
        LinearMap.proj p) fun y => by
    obtain ⟨x, hx⟩ := hsur y
    refine ⟨x, Eq.trans ?_ hx⟩
    simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply]
    rfl
  rw [Module.finrank_pi_fintype] at hle
  rw [finrank_decorate_model Th (model S) Y l]
  refine hle.trans ?_
  rw [Finset.sum_eq_single p₀ (fun p _ hp => ?_) (by simp), hsplit]
  · refine ((Nat.mul_le_mul_left _ (finrank_pairWord_le_one _ _)).trans_eq (mul_one _)).trans_eq ?_
    rw [show σ' p₀ = W from if_pos rfl]
  · have hr : r ≠ TensorCat.SimpleClass.dual ℂ p := fun e => hp (by
      simp only [p₀, e, TensorCat.SimpleClass.dual_dual])
    have : Subsingleton (𝟙_ C ⟶ tensorWord [p.out, r.out]) :=
      ⟨fun u v => (hom_pairWord_eq_zero hr u).trans (hom_pairWord_eq_zero hr v).symm⟩
    rw [hsplit, Module.finrank_zero_of_subsingleton (R := ℂ) (M := 𝟙_ C ⟶ _), mul_zero]

/-- One colour may be replaced by an isomorphic one. -/
theorem finrank_decorate_update (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (i : S.index) (l : S.index → C) (W : C)
    (r : TensorCat.SimpleClass C) (ψ : l i ≅ r.out) (ψW : W ≅ r.out) :
    open Classical in
    finrank ℂ (Th.functor.obj ⟨(model S).decorate l⟩) =
      finrank ℂ (Th.functor.obj ⟨(model S).decorate (update l i W)⟩) := by
  classical
  refine le_antisymm (finrank_decorate_le h hD hT i l W r ψ ψW) ?_
  have h' := finrank_decorate_le h hD hT i (update l i W) (l i) r
    (eqToIso (update_self (f := l) i W) ≪≫ ψW) ψ
  rwa [update_idem, update_eq_self] at h'

/-- **The dimension depends on the classes of the colours alone.** -/
theorem finrank_decorate_congr (h : IsModular ℂ θ) (hD : D ^ 2 = premodularDim ℂ θ)
    (hT : HasInvariantValue I D Th) (X : SmoothModel S) (l : S.index → C)
    (lab : S.index → TensorCat.SimpleClass C) (ψ : ∀ j, l j ≅ (lab j).out) :
    finrank ℂ (Th.functor.obj ⟨X.decorate l⟩) = finrank ℂ (Th.space S lab) := by
  classical
  have := Fintype.ofFinite S.index
  have key : ∀ s : Finset S.index, finrank ℂ (Th.functor.obj ⟨(model S).decorate l⟩) =
      finrank ℂ (Th.functor.obj ⟨(model S).decorate
        (fun j => if j ∈ s then (lab j).out else l j)⟩) := fun s => by
    induction s using Finset.induction_on with
    | empty =>
      refine congrArg (fun c : S.index → C =>
        finrank ℂ (Th.functor.obj ⟨(model S).decorate c⟩)) (funext fun j => ?_)
      exact (if_neg (Finset.notMem_empty j)).symm
    | insert a s ha ih =>
      refine ih.trans ((finrank_decorate_update h hD hT a
        (fun j => if j ∈ s then (lab j).out else l j) (lab a).out (lab a)
        (eqToIso (if_neg ha) ≪≫ ψ a) (Iso.refl _)).trans ?_)
      refine congrArg (fun c : S.index → C =>
        finrank ℂ (Th.functor.obj ⟨(model S).decorate c⟩)) (funext fun j => ?_)
      by_cases hj : j = a
      · subst hj
        simp
      · simp [hj]
  rw [finrank_decorate_model Th X (model S) l, key Finset.univ]
  exact congrArg (fun c : S.index → C =>
    finrank ℂ (Th.functor.obj ⟨(model S).decorate c⟩))
      (funext fun j => if_pos (Finset.mem_univ j))

end FarTopology.ConformalBlocks.SkeinHandle

end
