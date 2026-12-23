/-
The linear maps of cutting between the spaces of simply labelled surfaces.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Bijective.CoglueMor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.ArcFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Linear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Glue
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Fields

/-!
# The linear maps of cutting

Reversed handle cobordisms on one space with different expressions on the arc are a cube family,
in the chart of the column with the height reflected.  So the map that a theory respecting
evaluations gives to the cutting morphism of `f` depends linearly on `f`.

## Main definitions

* `BordismPresentation.ModularFunctor.GraphTheory.coglueMap G l p q f`: the map of cutting.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.isCubeFamily_cohandle`.
* `BordismPresentation.ModularFunctor.RespectsEval.sum_smul_map_coglueMor_eq_zero`.
* `BordismPresentation.ModularFunctor.GraphTheory.coglueMap_smul`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open RibbonGraphB Metric Set Filter TensorCat
open CGP.UnitBall (flipHeight contDiff_flipHeight flipHeight_flipHeight preservesAt_neg_flipHeight)

noncomputable section

universe w v u

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
  {q : X.surface.carrier × ℝ → B.carrier}
  {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- **Reversed handle cobordisms on one space are a cube family in the reflected column.** -/
theorem IsHandleMap.isCubeFamily_cohandle (hq : IsHandleMap G X Y B q (1 / 4))
    {lS : S.index → C} {l : T.index → C} {V V' : C} {ι : Type w}
    {E : ι → RibbonDiagramB C (.of (V', false)) (.of (V, true))}
    {K : ι → CobordismGraph (S := Y.decorate l) (S' := X.decorate lS) (BordismB.reverse B)}
    (hK : ∀ i, (K i).figure = cohandleFigure X a b q (range G.keep) lS (1 / 4) (E i)) :
    IsCubeFamily (fun i => (⟨BordismB.reverse B, K i, 0⟩ :
      DecoratedCobordism (Y.decorate l) (X.decorate lS))) E := by
  have hin : ∀ p ∈ flipHeight ⁻¹' arcDomain (1 / 4),
      arcPlace (1 / 4) (flipHeight p) ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (0 : ℝ) 2 := fun p hp => hp
  have hd : ∀ p ∈ flipHeight ⁻¹' arcDomain (1 / 4), ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ (2 + 1)) ∞
      (arcChart X a b q (1 / 4)) (flipHeight p) := fun p hp =>
    ContMDiffAt.comp (flipHeight p) ((hq.regular_arc _ (hin p hp)).contMDiffAt.of_le le_rfl)
      (contDiff_arcPlace _).contDiffAt.contMDiffAt
  refine ⟨BordismB.reverse B, arcChart X a b q (1 / 4) ∘ flipHeight,
    flipHeight ⁻¹' arcDomain (1 / 4),
    verticalPart ((fun i => X.mark i (lS i)) '' range G.keep) (Ioo 0 1)
        (fun t x => q (x, 1 - t)) ⊔
      verticalPart {X.mark a V, X.mark b V'} (Ico (3 / 4) 1) fun t x => q (x, 1 - t), 0,
    (isOpen_arcDomain _).preimage contDiff_flipHeight.continuous,
    fun p hp => arcPlace_mem hq.radius_pos (flipHeight_mem_column hp), fun p hp => ?_,
    hq.injOn_arcChart.comp (Function.LeftInverse.injective flipHeight_flipHeight).injOn
      (mapsTo_preimage _ _),
    fun p hp => ?_, fun z hz => ?_, ?_,
    fun i => ⟨Diffeomorph.refl _ _ _, CGP.isBordismEquiv_refl _, rfl, ?_⟩⟩
  · exact (ContMDiffAt.comp p (hd p hp) contDiff_flipHeight.contMDiff.contMDiffAt).contMDiffWithinAt
  · exact (Manifold.Orientation.preservesAt_neg_neg_iff.2 (hq.preservesAt_arcChart hp)).comp
      (preservesAt_neg_flipHeight p) ((hd p hp).mdifferentiableAt (by simp))
      (hasFDerivAt_flipHeight p).differentiableAt.mdifferentiableAt
  · rintro ⟨p, hp, hpz⟩
    have hflip : flipHeight p ∈ columnSlab :=
      ⟨hp.1, show (1 - p.2.2) ∈ Ioo (-1 : ℝ) 2 from ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩
    have key : ∀ {I J : Set ℝ} {M : Set (MarkedPoint C X.surface)},
        (∀ p ∈ M, ∃ i U, p = X.mark i U) → I ⊆ Ioo 0 1 → (∀ t, t ∈ I ↔ 1 - t ∈ J) →
        z ∈ (verticalPart M J fun t x => q (x, 1 - t)).1 →
        ∃ z' ∈ (verticalPart M I fun t x => q (x, t)).1, z'.1 = z.1 := by
      intro I J M hM hI hIJ hz
      rw [← hq.image_negTangent_verticalPart hM hI hIJ] at hz
      obtain ⟨z', hz', rfl⟩ := hz
      exact ⟨z', hz', rfl⟩
    obtain ⟨z', hz', he⟩ : ∃ z' ∈ (verticalPart ((fun i => X.mark i (lS i)) '' range G.keep)
        (Ioo 0 1) (fun t x => q (x, t)) ⊔
        verticalPart {X.mark a V, X.mark b V'} (Ioc 0 (1 / 4)) fun t x => q (x, t)).1,
        z'.1 = z.1 := by
      rcases hz with hz | hz
      · obtain ⟨z', hz', he⟩ := key (I := Ioo 0 1) (J := Ioo 0 1)
          (fun p hp => by obtain ⟨i, -, rfl⟩ := hp; exact ⟨i, _, rfl⟩) Subset.rfl
          (fun t => ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
            fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩) hz
        exact ⟨z', Or.inl hz', he⟩
      · obtain ⟨z', hz', he⟩ := key (I := Ioc 0 (1 / 4)) (J := Ico (3 / 4) 1)
          (fun p hp => by rcases hp with rfl | rfl <;> exact ⟨_, _, rfl⟩)
          (fun t ht => ⟨ht.1, by linarith [ht.2]⟩)
          (fun t => ⟨fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩,
            fun ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩⟩) hz
        exact ⟨z', Or.inr hz', he⟩
    exact hq.notMem_column_of_mem_verticals hz' ⟨_, hflip, hpz.trans he.symm⟩
  · rintro w (hw | hw) <;> exact absurd hw (notMem_empty w)
  · rw [Diffeomorph.coe_refl, BordismFigure.map_id_eq]
    exact hK i

variable [Preadditive C] [Linear ℂ C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C}

/-- **Linearity.**  A linear relation between morphisms holds between the maps of their cutting
morphisms. -/
theorem RespectsEval.sum_smul_map_coglueMor_eq_zero (h : RespectsEval θ Th) (G : Gluing S a b T)
    {lS : S.index → C} {l : T.index → C} {p q : C} (ha : lS a = p) (hb : lS b = q)
    (hl : ∀ j, lS (G.keep j) = l j) {ι : Type} [Fintype ι] (z : ι → ℂ)
    (f : ι → (pᘁ ⟶ q)) (hsum : ∑ i, z i • f i = 0)
    (x : Th.functor.obj ⟨(model T).decorate l⟩) :
    ∑ i, z i • Th.functor.map (coglueMor G ha hb hl (f i)) x = 0 := by
  obtain ⟨Y, B, r, hr⟩ := exists_isHandleMap (swapGluing G) (model S)
  subst ha hb
  choose K hK using fun i => hr.exists_cohandleGraph lS l hl (f i)
  have hW : ∀ i, IsCohandle (swapGluing G) (model S) Y
      (RibbonDiagramB.coupon (.of (lS a, false)) (.of (lS b, true)) (f i))
      (⟨BordismB.reverse B, K i, 0⟩ : DecoratedCobordism (Y.decorate l) ((model S).decorate lS)) :=
    fun i => ⟨rfl, rfl, hl, rfl, r, ⟨hr.radius_pos, hr.radius_le, hr.continuousOn, hr.surjOn,
      hr.eq_iff, hr.bottom, hr.top_body, hr.top_disc, hr.eq_inCollar, hr.eq_outCollar,
      hr.regular_keep, hr.regular_arc⟩, hK i⟩
  let Q := cylinderMor (model T) Y (Morphism.id T) l
  have hm : ∀ i, coglueMor G rfl rfl hl (f i) = Q ≫
      Cob.homMk (S := (⟨Y.decorate l⟩ : Cob (cobordismLaws C)))
        (T := ⟨(model S).decorate lS⟩) _ (hW i).isAdmissible := fun i => by
    rw [← coglueMor_eq G rfl rfl hl (f i) (hW i), coglueClass, cylinderMor_id (model S)]
    exact congrArg _ (Category.comp_id _)
  have e : ∀ {A B D : Cob (cobordismLaws C)} (φ : A ⟶ B) (ψ : B ⟶ D) (y : Th.functor.obj A),
      Th.functor.map (φ ≫ ψ) y = Th.functor.map ψ (Th.functor.map φ y) := fun φ ψ y => by
    rw [Functor.map_comp]
    rfl
  have h0 : ∑ i, z i • RibbonDiagramB.eval θ
      (RibbonDiagramB.coupon (.of (lS a, false)) (.of (lS b, true)) (f i)) = 0 := hsum
  exact (Finset.sum_congr rfl fun i _ =>
    congrArg (z i • ·) ((congrArg (fun φ => Th.functor.map φ x) (hm i)).trans (e _ _ x))).trans
      (h.sum_smul_map_eq_zero z (by simp [RibbonDiagramB.ends]) h0
        (hr.isCubeFamily_cohandle hK) (fun i => (hW i).isAdmissible) _)

namespace GraphTheory

variable (Th : GraphTheory C)

/-- The map of cutting with the labels `p`, `q` at the two new circles, for `f : pᘁ ⟶ q`. -/
def coglueMap (G : Gluing S a b T) (l : T.index → SimpleClass C) (p q : SimpleClass C)
    (f : p.outᘁ ⟶ q.out) : Th.space T l →ₗ[ℂ] Th.space S (glueLab G p q l) :=
  (Th.functor.map (coglueMor G (lS := fun i => (glueLab G p q l i).out)
    (l := fun j => (l j).out) (congrArg SimpleClass.out (Labels.glueLab_fst G p q l))
    (congrArg SimpleClass.out (Labels.glueLab_snd G p q l))
    (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q l j)) f)).hom.hom

/-- It is homogeneous. -/
theorem coglueMap_smul (h : RespectsEval θ Th) (G : Gluing S a b T) (l : T.index → SimpleClass C)
    (p q : SimpleClass C) (z : ℂ) (f : p.outᘁ ⟶ q.out) :
    Th.coglueMap G l p q (z • f) = z • Th.coglueMap G l p q f := by
  refine LinearMap.ext fun x => ?_
  have h0 := h.sum_smul_map_coglueMor_eq_zero G (lS := fun i => (glueLab G p q l i).out)
    (l := fun j => (l j).out) (congrArg SimpleClass.out (Labels.glueLab_fst G p q l))
    (congrArg SimpleClass.out (Labels.glueLab_snd G p q l))
    (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q l j)) ![1, -z] ![z • f, f]
    (by simp [Fin.sum_univ_two]) x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

end GraphTheory

end BordismPresentation.ModularFunctor

end
