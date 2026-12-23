import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Lemmas.Skein.TangleMap

/-!
# Moving a tangle by diffeomorphisms that depend on the height

A smooth family of diffeomorphisms of the surface, read at a smooth function of the height, moves
the thickened surface while keeping all heights. Where that function is locally constant, or the
family fixes a neighbourhood, this is the map over one diffeomorphism. So if this holds at the ends
of a tangle, the tangle is moved by an isotopy.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma SameBoundaryEdge.mem_boundary {x y : F} (h : SameBoundaryEdge x y) :
    x ∈ (𝓡∂ 2).boundary F :=
  connectedComponentIn_nonempty_iff.1 ⟨y, h⟩

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma SameBoundaryEdge.symm {x y : F} (h : SameBoundaryEdge x y) : SameBoundaryEdge y x := by
  show x ∈ connectedComponentIn _ y
  rw [← connectedComponentIn_eq h]
  exact mem_connectedComponentIn h.mem_boundary

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma SameBoundaryEdge.trans {x y z : F} (h : SameBoundaryEdge x y) (h' : SameBoundaryEdge y z) :
    SameBoundaryEdge x z := by
  show z ∈ connectedComponentIn _ x
  rw [connectedComponentIn_eq h]
  exact h'

/-- The diffeomorphism of the family at the value of `ρ` at the height, applied at that height. -/
def layerMap {P : Type*} (Φ : P → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (ρ : ℝ → P) (z : F × ℝ) : F × ℝ :=
  (Φ (ρ z.2) z.1, z.2)

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  {Φ : P → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F} {ρ : ℝ → P}

/-- At a point where it is the map over one diffeomorphism. -/
def IsLayerPoint (Φ : P → F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F) (ρ : ℝ → P) (z : F × ℝ) : Prop :=
  (∀ᶠ h in 𝓝 z.2, ρ h = ρ z.2) ∨ ∀ᶠ x in 𝓝 z.1, ∀ s, Φ s x = x

omit [IsManifold (𝓡∂ 2) ∞ F] [NormedAddCommGroup P] [NormedSpace ℝ P] in
lemma IsLayerPoint.eventuallyEq {z : F × ℝ} (h : IsLayerPoint Φ ρ z) :
    layerMap Φ ρ =ᶠ[𝓝 z] thickMap (Φ (ρ z.2)) := by
  rcases h with h | h
  · filter_upwards [continuous_snd.continuousAt.eventually h] with w hw
    show (Φ (ρ w.2) w.1, w.2) = (Φ (ρ z.2) w.1, w.2)
    rw [hw]
  · filter_upwards [continuous_fst.continuousAt.eventually h] with w hw
    show (Φ (ρ w.2) w.1, w.2) = (Φ (ρ z.2) w.1, w.2)
    rw [hw, hw]

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma IsLayerPoint.smul {z : F × ℝ} (h : IsLayerPoint Φ ρ z) (c : ℝ) :
    IsLayerPoint Φ (fun u => c • ρ u) z :=
  h.imp (fun h => h.mono fun _ e => congrArg (c • ·) e) id

variable (hΦ : ContMDiff (𝓘(ℝ, P).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ fun p : P × F => Φ p.1 p.2)
  (hρ : ContDiff ℝ ∞ ρ)
include hΦ hρ

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma contMDiff_layerMap : ContMDiff thickeningModel thickeningModel ∞ (layerMap Φ ρ) :=
  (hΦ.comp ((hρ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).prodMk contMDiff_snd

omit [IsManifold (𝓡∂ 2) ∞ F] [NormedAddCommGroup P] [NormedSpace ℝ P] hΦ hρ in
lemma injective_layerMap : Injective (layerMap Φ ρ) := fun z w h => by
  have h2 : z.2 = w.2 := (congrArg Prod.snd h :)
  have h1 : Φ (ρ z.2) z.1 = Φ (ρ w.2) w.1 := (congrArg Prod.fst h :)
  rw [h2] at h1
  exact Prod.ext ((Φ _).injective h1) h2

omit [IsManifold (𝓡∂ 2) ∞ F] in
lemma injective_mfderiv_layerMap (z : F × ℝ) :
    Injective (mfderiv thickeningModel thickeningModel (layerMap Φ ρ) z) := by
  set g : F × ℝ → F := fun w => Φ (ρ w.2) w.1
  have hg : MDifferentiableAt thickeningModel (𝓡∂ 2) g z :=
    (hΦ.comp ((hρ.contMDiff.comp contMDiff_snd).prodMk contMDiff_fst)).mdifferentiableAt (by simp)
  have e : ∀ v : EuclideanSpace ℝ (Fin 2) × ℝ,
      mfderiv thickeningModel thickeningModel (layerMap Φ ρ) z v =
        (mfderiv thickeningModel (𝓡∂ 2) g z v, v.2) := fun v => by
    show mfderiv thickeningModel thickeningModel (fun w => (g w, w.2)) z v = _
    rw [mfderiv_prodMk hg mdifferentiableAt_snd, mfderiv_snd]
    rfl
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  have hv' : ((mfderiv thickeningModel (𝓡∂ 2) g z v, v.2) : EuclideanSpace ℝ (Fin 2) × ℝ) = 0 :=
    (e v).symm.trans hv
  have h2 : v.2 = 0 := congrArg Prod.snd hv'
  have h1 : mfderiv thickeningModel (𝓡∂ 2) g z v = 0 := congrArg Prod.fst hv'
  rw [mfderiv_prod_eq_add_apply hg] at h1
  have h3 : mfderiv (𝓡∂ 2) (𝓡∂ 2) (Φ (ρ z.2)) z.1 v.1 = 0 := by
    refine Eq.trans ?_ h1
    refine (add_zero _).symm.trans (congrArg (mfderiv (𝓡∂ 2) (𝓡∂ 2) (Φ (ρ z.2)) z.1 v.1 + ·) ?_)
    exact ((congrArg (mfderiv 𝓘(ℝ) (𝓡∂ 2) (fun w => g (z.1, w)) z.2) h2).trans (map_zero _)).symm
  exact Prod.ext (((Φ (ρ z.2)).mfderivToContinuousLinearEquiv (by simp) z.1).injective
    (h3.trans (map_zero _).symm)) h2

omit [IsManifold (𝓡∂ 2) ∞ F] hΦ hρ in
lemma sameBoundaryEdge_layerMap (hc : ∀ x, Continuous fun s => Φ s x) (h0 : ∀ x, Φ 0 x = x)
    {z : F × ℝ} (hz : (𝓡∂ 2).IsBoundaryPoint z.1) :
    SameBoundaryEdge z.1 (layerMap Φ ρ z).1 := by
  refine (isPreconnected_range (hc z.1)).subset_connectedComponentIn ⟨0, h0 z.1⟩ ?_
    ⟨ρ z.2, rfl⟩
  rintro _ ⟨s, rfl⟩
  exact (isBoundaryPoint_diffeomorph (Φ s) z.1).2 hz

variable (h0 : ∀ x, Φ 0 x = x) (T : Tangle F)
  (hT : ∀ p : T.End, IsLayerPoint Φ ρ (T.endPoint p).proj)
include h0 hT

/-- The curves of a tangle moved by a layered map form a tangle. -/
lemma isTangleBand_layerMap : IsTangleBand
    (fun i t => tangentMap thickeningModel thickeningModel (layerMap Φ ρ) (T.loop i t))
    (fun i t => tangentMap thickeningModel thickeningModel (layerMap Φ ρ) (T.arc i t)) := by
  have hb := T.isTangleBand
  have hG := contMDiff_layerMap hΦ hρ
  have hcurve : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (T.arc i u).proj) (Icc 0 1) t :=
    fun i t ht => (((Bundle.contMDiff_proj (IB := thickeningModel)
      (TangentSpace thickeningModel : F × ℝ → Type _)).comp_contMDiffOn (hb.smooth i))
        t ht).mdifferentiableWithinAt (by simp)
  refine ⟨hb.loops.map hG injective_layerMap (injective_mfderiv_layerMap hΦ hρ),
    fun i => (hG.contMDiff_tangentMap (by simp)).comp_contMDiffOn (hb.smooth i),
    fun i j s hs t ht h => hb.injective i j s hs t ht (injective_layerMap h),
    fun i j s t ht h => hb.disjoint i j s t ht (injective_layerMap h),
    hb.loop_height, hb.arc_height,
    fun i t => (isInteriorPoint_diffeomorph _ _).2 (hb.loop_interior i t),
    fun i t ht => (isInteriorPoint_diffeomorph _ _).2 (hb.arc_interior i t ht),
    fun i b => (isBoundaryPoint_diffeomorph _ _).2 (hb.end_boundary i b),
    fun i b => ?_, fun i t ht => ?_, fun i b => ?_, fun p q hpq h => hb.heights_ne p q hpq ?_⟩
  · have he := (hT (i, b)).eventuallyEq
    set ψ := Φ (ρ (T.endPoint (i, b)).proj.2)
    refine fun h => (T.map ψ).isTangleBand.transverse i b (Eq.trans ?_ h)
    have hc : (layerMap Φ ρ ∘ fun u => (T.arc i u).proj) =ᶠ[𝓝[Icc 0 1] (endTime b)]
        (thickMap ψ ∘ fun u => (T.arc i u).proj) :=
      he.comp_tendsto (hcurve i _ (by cases b <;> simp [endTime])).continuousWithinAt.tendsto
    show (mfderivWithin 𝓘(ℝ) thickeningModel (thickMap ψ ∘ fun u => (T.arc i u).proj) (Icc 0 1)
      (endTime b) (1 : ℝ)).1 0 = (mfderivWithin 𝓘(ℝ) thickeningModel
        (layerMap Φ ρ ∘ fun u => (T.arc i u).proj) (Icc 0 1) (endTime b) (1 : ℝ)).1 0
    rw [hc.mfderivWithin_eq he.self_of_nhds]
    rfl
  · show LinearIndependent ℝ ![arcVelocity (layerMap Φ ρ ∘ fun u => (T.arc i u).proj) t,
      mfderiv thickeningModel thickeningModel (layerMap Φ ρ) (T.arc i t).proj (T.arc i t).vector]
    have ev : arcVelocity (layerMap Φ ρ ∘ fun u => (T.arc i u).proj) t =
        mfderiv thickeningModel thickeningModel (layerMap Φ ρ) (T.arc i t).proj
          (arcVelocity (fun u => (T.arc i u).proj) t) := by
      show mfderivWithin 𝓘(ℝ) thickeningModel (layerMap Φ ρ ∘ fun u => (T.arc i u).proj) (Icc 0 1)
        t (1 : ℝ) = _
      rw [mfderiv_comp_mfderivWithin t (hG.mdifferentiableAt (by simp)) (hcurve i t ht)
        ((uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt)]
      rfl
    rw [ev]
    refine LinearIndependent.pair_iff.2 fun a b hab =>
      LinearIndependent.pair_iff.1 (hb.independent i t ht) a b
        (injective_mfderiv_layerMap hΦ hρ (T.arc i t).proj ?_)
    exact (map_add _ _ _).trans ((congrArg₂ (· + ·) (map_smul _ a _) (map_smul _ b _)).trans
      (hab.trans (map_zero _).symm))
  · have he := (hT (i, b)).eventuallyEq
    obtain ⟨c, hc, e⟩ := (T.map (Φ (ρ (T.endPoint (i, b)).proj.2))).isTangleBand.vertical i b
    refine ⟨c, hc, Eq.trans ?_ e⟩
    show mfderiv thickeningModel thickeningModel (layerMap Φ ρ) (T.arc i (endTime b)).proj
      (T.arc i (endTime b)).vector = _
    exact DFunLike.congr_fun he.mfderiv_eq (T.arc i (endTime b)).vector
  · have hc : ∀ x, Continuous fun s => Φ s x := fun x =>
      hΦ.continuous.comp (continuous_id.prodMk continuous_const)
    exact (sameBoundaryEdge_layerMap hc h0 (hb.end_boundary p.1 p.2)).trans
      (h.trans (sameBoundaryEdge_layerMap hc h0 (hb.end_boundary q.1 q.2)).symm)

/-- A tangle moved by a layered map. -/
def layerTangle : Tangle F where
  numLoops := T.numLoops
  numArcs := T.numArcs
  loop i t := tangentMap thickeningModel thickeningModel (layerMap Φ ρ) (T.loop i t)
  arc i t := tangentMap thickeningModel thickeningModel (layerMap Φ ρ) (T.arc i t)
  isTangleBand := isTangleBand_layerMap hΦ hρ h0 T hT

/-- Where the family fixes a neighbourhood the moved tangle has the same framed points. -/
lemma mem_support_layerTangle_iff {z : FramedPoint F}
    (hz : ∀ᶠ x in 𝓝 z.proj.1, ∀ s, Φ s x = x) :
    z ∈ (layerTangle hΦ hρ h0 T hT).support ↔ z ∈ T.support := by
  have he : layerMap Φ ρ =ᶠ[𝓝 z.proj] id := by
    filter_upwards [continuous_fst.continuousAt.eventually hz] with w hw
    exact Prod.ext (hw _) rfl
  have hfix : tangentMap thickeningModel thickeningModel (layerMap Φ ρ) z = z := by
    refine Bundle.TotalSpace.ext he.self_of_nhds (heq_of_eq ?_)
    show mfderiv thickeningModel thickeningModel (layerMap Φ ρ) z.proj z.2 = z.2
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  have hsupp : (layerTangle hΦ hρ h0 T hT).support =
      tangentMap thickeningModel thickeningModel (layerMap Φ ρ) '' T.support := by
    simp only [Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
    rfl
  rw [hsupp]
  refine ⟨?_, fun h => ⟨z, h, hfix⟩⟩
  rintro ⟨w, hw, e⟩
  obtain ⟨a, v⟩ := w
  obtain rfl : a = z.proj :=
    injective_layerMap ((congrArg Bundle.TotalSpace.proj e).trans he.self_of_nhds.symm)
  have hv : mfderiv thickeningModel thickeningModel (layerMap Φ ρ) z.proj v = v := by
    rw [he.mfderiv_eq, mfderiv_id]
    rfl
  rwa [show (⟨z.proj, v⟩ : FramedPoint F) = z from
    Bundle.TotalSpace.ext rfl (heq_of_eq (hv.symm.trans
      (eq_of_heq (Bundle.TotalSpace.mk.inj e).2)))] at hw

/-- A stated tangle moved by a layered map is isotopic to the stated tangle. -/
theorem isIsotopic_layerTangle (state : T.End → ℤˣ) :
    StatedTangle.IsIsotopic ⟨T, state⟩ ⟨layerTangle hΦ hρ h0 T hT, state⟩ := by
  have hg : ContMDiff (𝓘(ℝ).prod thickeningModel) thickeningModel ∞
      fun p : ℝ × (F × ℝ) => layerMap Φ (fun u => p.1 • ρ u) p.2 :=
    (hΦ.comp ((((contDiff_fst.smul (hρ.comp contDiff_snd)).contMDiff (n := ∞)).comp
      (contMDiff_fst.prodMk_space (contMDiff_snd.comp contMDiff_snd))).prodMk
        (contMDiff_fst.comp contMDiff_snd))).prodMk (contMDiff_snd.comp contMDiff_snd)
  have hfam := contMDiff_tangentMap_family (g := fun s => layerMap Φ (fun u => s • ρ u)) hg
  have hid : ∀ q : FramedPoint F, tangentMap thickeningModel thickeningModel
      (layerMap Φ (fun u => (0 : ℝ) • ρ u)) q = q := fun q => by
    rw [show layerMap Φ (fun u => (0 : ℝ) • ρ u) = id from funext fun z => Prod.ext (by
      show Φ ((0 : ℝ) • ρ z.2) z.1 = z.1
      rw [zero_smul, h0]) rfl, tangentMap_id]
    rfl
  have hone : (fun u => (1 : ℝ) • ρ u) = ρ := funext fun u => one_smul _ _
  refine .rel _ _ ⟨Equiv.refl _, fun _ => false, ⟨Equiv.refl _, fun _ => false,
    fun i p => tangentMap thickeningModel thickeningModel (layerMap Φ fun u => p.1 • ρ u)
      (T.loop i p.2),
    fun i p => tangentMap thickeningModel thickeningModel (layerMap Φ fun u => p.1 • ρ u)
      (T.arc i p.2),
    fun i => hfam.comp (contDiff_fst.contMDiff.prodMk
      ((T.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff)),
    fun i => hfam.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2)),
    fun s => isTangleBand_layerMap hΦ (contDiff_const.smul hρ) h0 T fun p => (hT p).smul s,
    fun i t => hid _, fun i t _ => hid _,
    fun i t => by simp only [hone]; rfl, fun i t _ => by simp only [hone]; rfl⟩, fun i b => ?_⟩
  cases b <;> rfl

end Canon.Skein

end
