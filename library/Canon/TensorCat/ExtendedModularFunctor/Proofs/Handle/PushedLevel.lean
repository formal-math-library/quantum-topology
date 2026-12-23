/-
A compact level surface moved across itself is a bicollar.
-/
import Canon.Bordism.Basic
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Line
import Canon.Lemmas.Manifold.Orientation.ModelChange
import Canon.Lemmas.Manifold.RegularLevelTube.LevelSet
import Canon.Lemmas.Manifold.RegularLevelTube.Orientation

/-!
# Level surfaces with a transverse family

Let `g` be a smooth function on an oriented 3-manifold without boundary with compact zero set,
and let `Φ` be a smooth family of maps, the identity at time `0`, along which `g` decreases at
every zero.  Then the zero set is a closed oriented surface `L` and `(s, y) ↦ Φ s y` is a
bicollar of it, which reverses orientation and points into `g ≤ 0`.  The family is prescribed, so
that the bicollar is known where the family is.

## Main results

* `BordismPresentation.ModularFunctor.exists_pushedLevel`.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter Module BordismB

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace (2 + 1)) X] [IsManifold (𝓡∂ (2 + 1)) ∞ X]
  [BoundarylessManifold (𝓡∂ (2 + 1)) X]

omit [T2Space X] [BoundarylessManifold (𝓡∂ (2 + 1)) X] in
/-- The inclusion of a regular zero set has injective differential. -/
theorem injective_mfderiv_zeroSet_val {f : Fin 1 → X → ℝ}
    (h : Manifold.IsRegularZeroSet (𝓡∂ (2 + 1)) 2 f) (y : Manifold.zeroSet f) :
    letI := h.chartedSpace
    Injective (mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (Subtype.val : Manifold.zeroSet f → X) y) := by
  let _ := h.chartedSpace
  have := h.isManifold
  let d := Classical.choice (h.nonempty_zeroSetChart y)
  have hy : y ∈ d.chart.source := d.mem_source
  have hb : Bijective (mfderiv (𝓡 2) (𝓡 2) d.chart y) :=
    (mdifferentiable_of_mem_atlas (I := 𝓡 2) (show d.chart ∈ atlas (EuclideanSpace ℝ (Fin 2))
      (Manifold.zeroSet f) from ⟨y, d, rfl⟩)).mfderiv_bijective hy
  let Ψ : X → EuclideanSpace ℝ (Fin 2) := fun x => (d.toFlat x).2
  have hΨ : MDifferentiableAt (𝓡∂ (2 + 1)) (𝓡 2) Ψ y.1 :=
    (contDiff_snd.contMDiff.contMDiffAt.comp y.1 ((d.toFlat.contMDiffOn _ d.mem_source).contMDiffAt
      (d.toFlat.open_source.mem_nhds d.mem_source))).mdifferentiableAt (n := ∞) (by simp)
  rw [show (d.chart : Manifold.zeroSet f → _) = Ψ ∘ Subtype.val from rfl,
    mfderiv_comp y hΨ ((h.contMDiff_val y).mdifferentiableAt (by simp))] at hb
  intro u v huv
  exact hb.1 (congrArg (mfderiv (𝓡∂ (2 + 1)) (𝓡 2) Ψ y.1) huv)

/-- **A compact level surface with a transverse family is a bicollared surface.** -/
theorem exists_pushedLevel (o : Manifold.Orientation (𝓡∂ (2 + 1)) X) {g : X → ℝ}
    {Φ : ℝ × X → X} (hg : ContMDiff (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) ∞ g)
    (hΦ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ (2 + 1))) (𝓡∂ (2 + 1)) ∞ Φ) (hΦ0 : ∀ x, Φ (0, x) = x)
    (hZ : IsCompact {x | g x = 0})
    (hdec : ∀ x, g x = 0 → ∃ d < (0 : ℝ), HasDerivAt (fun s => g (Φ (s, x))) d 0) :
    ∃ (L : ClosedOrientedManifold 2) (ι : L.carrier → X),
      ContMDiff (𝓡 2) (𝓡∂ (2 + 1)) ∞ ι ∧ Injective ι ∧ range ι = {x | g x = 0} ∧
      ∃ δ > (0 : ℝ),
        (∀ p : ℝ × L.carrier, |p.1| < δ → IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2))
            (𝓡∂ (2 + 1)) ∞ (fun q : ℝ × L.carrier => Φ (q.1, ι q.2)) p) ∧
        InjOn (fun q : ℝ × L.carrier => Φ (q.1, ι q.2)) {p | |p.1| < δ} ∧
        (∀ p : ℝ × L.carrier, |p.1| < δ → (Manifold.lineOrientation.prod L.orientation).PreservesAt
            (-o) (fun q : ℝ × L.carrier => Φ (q.1, ι q.2)) p) ∧
        ∀ p : ℝ × L.carrier, |p.1| < δ → (g (Φ (p.1, ι p.2)) ≤ 0 ↔ 0 ≤ p.1) := by
  let f : Fin 1 → X → ℝ := fun _ => g
  have hline : ∀ x, MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Φ (s, x)) 0 := fun x =>
    ((hΦ.comp (contMDiff_id.prodMk contMDiff_const)) 0).mdifferentiableAt (by simp)
  have hvel : ∀ x, g x = 0 → ∃ d < (0 : ℝ), ∀ a : ℝ, mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) g x
      (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Φ (s, x)) 0 a) = (a * d : ℝ) := by
    intro x hx
    obtain ⟨d, hd, hd'⟩ := hdec x hx
    refine ⟨d, hd, fun a => ?_⟩
    have h1 := congrArg (fun L => L a) (mfderiv_comp (0 : ℝ)
      (g := g) ((hg _).mdifferentiableAt (by simp)) (hline x))
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (g ∘ fun s => Φ (s, x)) 0 a = (a * d : ℝ) := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun s => g (Φ (s, x))) 0 a = a * d
      rw [hd'.hasFDerivAt.fderiv]
      simp
    rw [← h2]
    refine Eq.trans ?_ h1.symm
    show _ = mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) g (Φ (0, x)) _
    rw [hΦ0]
    rfl
  have hreg : Manifold.IsRegularZeroSet (𝓡∂ (2 + 1)) 2 f := by
    refine ⟨fun _ => hg, fun x _ => BoundarylessManifold.isInteriorPoint,
      finrank_euclideanSpace_fin, fun x hx w => ?_⟩
    obtain ⟨d, hd, hd'⟩ := hvel x (hx 0)
    refine ⟨mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun s => Φ (s, x)) 0 (w 0 / d), fun l => ?_⟩
    rw [Subsingleton.elim l 0]
    exact (hd' _).trans (div_mul_cancel₀ _ hd.ne)
  let _ := hreg.chartedSpace
  have := hreg.isManifold
  have hzs : Manifold.zeroSet f = {x | g x = 0} := by
    ext x
    exact ⟨fun h => h 0, fun h _ => h⟩
  have : CompactSpace (Manifold.zeroSet f) := isCompact_iff_compactSpace.1 (hzs ▸ hZ)
  have : LocallyConnectedSpace (Manifold.zeroSet f) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 2)) (Manifold.zeroSet f)
  let β : ℝ × Manifold.zeroSet f → X := fun q => Φ (q.1, q.2.1)
  have hβs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β :=
    hΦ.comp (contMDiff_fst.prodMk (hreg.contMDiff_val.comp contMDiff_snd))
  have hgβs : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ (g ∘ β) := hg.comp hβs
  -- the differential of the family at time `0`
  have hbij : ∀ y, Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) β (0, y)) ∧
      Bijective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2))
        (fun q => (g (β q), q.2)) (0, y)) := by
    intro y
    obtain ⟨d, hd, hd'⟩ := hvel y.1 (y.2 0)
    have hslice : (fun z : Manifold.zeroSet f => β (0, z)) = Subtype.val :=
      funext fun z => hΦ0 z.1
    have hker : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) ((0 : ℝ), y),
        mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) (g ∘ β) (0, y) v = (v.1 * d : ℝ) := by
      intro v
      rw [mfderiv_prod_eq_add_apply ((hgβs _).mdifferentiableAt (by simp))]
      have h0 : (fun z : Manifold.zeroSet f => (g ∘ β) (0, z)) = fun _ => (0 : ℝ) :=
        funext fun z => (congrArg g (hΦ0 z.1)).trans (z.2 0)
      rw [h0, mfderiv_const]
      refine (add_zero _).trans ?_
      have h1 := congrArg (fun L => L v.1) (mfderiv_comp (0 : ℝ)
        (g := g) ((hg _).mdifferentiableAt (by simp)) (hline y.1))
      refine h1.trans (Eq.trans ?_ (hd' v.1))
      show mfderiv (𝓡∂ (2 + 1)) 𝓘(ℝ, ℝ) g (Φ (0, y.1)) _ = _
      rw [hΦ0]
      rfl
    have hinjβ : Injective (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) β (0, y)) := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have ha : v.1 = 0 := by
        have h1 := hker v
        rw [mfderiv_comp ((0 : ℝ), y) ((hg _).mdifferentiableAt (by simp))
          ((hβs _).mdifferentiableAt (by simp))] at h1
        have h2 : (0 : ℝ) = v.1 * d := by
          refine Eq.trans ?_ h1
          rw [ContinuousLinearMap.comp_apply, hv, map_zero]
          rfl
        exact (mul_eq_zero.1 h2.symm).resolve_right hd.ne
      rw [mfderiv_prod_eq_add_apply ((hβs _).mdifferentiableAt (by simp)), hslice] at hv
      have hz : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t : ℝ => β (t, y)) 0 v.1 = 0 :=
        (congrArg _ ha).trans (map_zero _)
      refine Prod.ext ha (injective_mfderiv_zeroSet_val hreg y (Eq.trans ?_ (map_zero _).symm))
      let A : EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ (2 + 1)) (fun t : ℝ => β (t, y)) 0 v.1
      let B : EuclideanSpace ℝ (Fin (2 + 1)) :=
        mfderiv (𝓡 2) (𝓡∂ (2 + 1)) (Subtype.val : Manifold.zeroSet f → X) y v.2
      show B = 0
      have h3 : A + B = 0 := hv
      rwa [show A = 0 from hz, zero_add] at h3
    refine ⟨⟨hinjβ, ?_⟩, ?_⟩
    · exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := (mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) β (0, y)).toLinearMap)
        (show finrank ℝ (ℝ × EuclideanSpace ℝ (Fin 2)) =
          finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) by simp)).1 hinjβ
    · have hprod : ∀ v : TangentSpace (𝓘(ℝ, ℝ).prod (𝓡 2)) ((0 : ℝ), y),
          mfderiv (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) (fun q => (g (β q), q.2)) (0, y) v =
            (((v.1 * d : ℝ), v.2) : ℝ × EuclideanSpace ℝ (Fin 2)) := by
        intro v
        refine (congrArg (fun L => L v) (mfderiv_prodMk (f := g ∘ β)
          ((hgβs _).mdifferentiableAt (by simp)) mdifferentiableAt_snd)).trans ?_
        refine Prod.ext (hker v) ?_
        exact congrArg (fun L => L v) mfderiv_snd
      refine ⟨fun u v huv => ?_, fun w => ⟨((w.1 / d : ℝ), w.2), ?_⟩⟩
      · rw [hprod, hprod] at huv
        exact Prod.ext (mul_right_cancel₀ hd.ne (congrArg Prod.fst huv)) (congrArg Prod.snd huv :)
      · exact (hprod _).trans (Prod.ext (div_mul_cancel₀ _ hd.ne) rfl)
  have hld : ∀ y, IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β (0, y) ∧
      IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (fun q => (g (β q), q.2)) (0, y) := fun y =>
    ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun q => hβs q) (hbij y).1,
      Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
        BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun q => (hgβs.prodMk contMDiff_snd) q) (hbij y).2⟩
  -- a uniform width
  have hcpt : IsCompact (({0} : Set ℝ) ×ˢ (univ : Set (Manifold.zeroSet f))) :=
    isCompact_singleton.prod isCompact_univ
  have hi₁ : InjOn β (({0} : Set ℝ) ×ˢ (univ : Set (Manifold.zeroSet f))) := by
    rintro ⟨s, y⟩ ⟨hs, -⟩ ⟨s', y'⟩ ⟨hs', -⟩ h
    rw [mem_singleton_iff] at hs hs'
    subst hs hs'
    exact Prod.ext rfl (Subtype.ext (by simpa [β, hΦ0] using h))
  have hi₂ : InjOn (fun q => (g (β q), q.2)) (({0} : Set ℝ) ×ˢ (univ : Set (Manifold.zeroSet f))) :=
    fun p hp q hq h => Prod.ext ((mem_singleton_iff.1 hp.1).trans (mem_singleton_iff.1 hq.1).symm)
      (congrArg Prod.snd h :)
  obtain ⟨U₁, hU₁, hinj₁⟩ := hi₁.exists_mem_nhdsSet hcpt (fun q _ => hβs.continuous.continuousAt)
    fun q hq => by
      obtain ⟨E, hE, heq⟩ := (hld q.2).1
      rw [show ((0 : ℝ), q.2) = q from Prod.ext (mem_singleton_iff.1 hq.1).symm rfl] at hE
      exact ⟨E.source, E.open_source.mem_nhds hE, heq.injOn_iff.2 E.toPartialEquiv.injOn⟩
  obtain ⟨U₂, hU₂, hinj₂⟩ := hi₂.exists_mem_nhdsSet hcpt
    (fun q _ => (hgβs.prodMk contMDiff_snd).continuous.continuousAt) fun q hq => by
      obtain ⟨E, hE, heq⟩ := (hld q.2).2
      rw [show ((0 : ℝ), q.2) = q from Prod.ext (mem_singleton_iff.1 hq.1).symm rfl] at hE
      exact ⟨E.source, E.open_source.mem_nhds hE, heq.injOn_iff.2 E.toPartialEquiv.injOn⟩
  set U₃ := {q : ℝ × Manifold.zeroSet f |
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ β q}
  have hU₃ : U₃ ∈ 𝓝ˢ (({0} : Set ℝ) ×ˢ (univ : Set (Manifold.zeroSet f))) := by
    refine mem_nhdsSet_iff_forall.2 fun q hq => ?_
    obtain ⟨E, hE, heq⟩ := (hld q.2).1
    rw [show ((0 : ℝ), q.2) = q from Prod.ext (mem_singleton_iff.1 hq.1).symm rfl] at hE
    exact mem_of_superset (E.open_source.mem_nhds hE) fun z hz => ⟨E, hz, heq⟩
  obtain ⟨V, hVo, hV0, hV⟩ := mem_nhdsSet_iff_exists.1 (inter_mem (inter_mem hU₁ hU₂) hU₃)
  obtain ⟨u, v, huo, -, hu, hv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ hVo hV0
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 huo 0 (hu rfl)
  have hsub : ∀ q : ℝ × Manifold.zeroSet f, |q.1| < δ → q ∈ (U₁ ∩ U₂) ∩ U₃ := fun q hq =>
    hV (huv ⟨hball (by simpa using hq), hv (mem_univ _)⟩)
  -- the orientation
  let e : ℝ ≃L[ℝ] (Fin 1 → ℝ) := (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  obtain ⟨w₁, hw₁, -⟩ := Manifold.Orientation.existsUnique_preserves_diffeomorph
    (n := ∞) (by simp) Manifold.lineOrientation e.toDiffeomorph
  let Θ : (ℝ × Manifold.zeroSet f) ≃ₘ^∞⟮𝓘(ℝ, ℝ).prod (𝓡 2), 𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)⟯
      ((Fin 1 → ℝ) × Manifold.zeroSet f) := e.toDiffeomorph.prodCongr (Diffeomorph.refl _ _ _)
  have hT : ∀ q : (Fin 1 → ℝ) × Manifold.zeroSet f, (∀ l, |q.1 l| < δ) →
      IsLocalDiffeomorphAt (𝓘(ℝ, Fin 1 → ℝ).prod (𝓡 2)) (𝓡∂ (2 + 1)) ∞ (β ∘ Θ.symm) q :=
    fun q hq => IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) X (Θ.symm.isLocalDiffeomorph q)
      (hsub (Θ.symm q) (hq 0)).2
  obtain ⟨R, hR⟩ := Manifold.Orientation.exists_preservesAt_cube_prod (-o) w₁ hδ hT
  refine ⟨{ carrier := Manifold.zeroSet f, orientation := R }, Subtype.val, hreg.contMDiff_val,
    Subtype.val_injective, Subtype.range_coe.trans hzs, δ, hδ, fun p hp => (hsub p hp).2,
    fun p hp q hq h => hinj₁ (hsub p hp).1.1 (hsub q hq).1.1 h, fun p hp => ?_, fun p hp => ?_⟩
  · have h1 : ((β ∘ Θ.symm) ∘ Θ) = β := funext fun q => congrArg β (Θ.symm_apply_apply q)
    have hΘo : (Manifold.lineOrientation.prod R).PreservesAt (w₁.prod R) Θ p :=
      (hw₁ p.1).prodMap (Manifold.Orientation.preservesAt_id R p.2)
        ((e.toDiffeomorph.mdifferentiable (by simp)) p.1) mdifferentiableAt_id
    exact Manifold.Orientation.PreservesAt.congr_of_eventuallyEq
      (Manifold.Orientation.PreservesAt.comp (g := β ∘ Θ.symm) (f := Θ)
        (hR _ fun l => hp) hΘo ((hT _ fun l => hp).mdifferentiableAt (by simp))
        ((Θ.mdifferentiable (by simp)) p)) (EventuallyEq.of_eq h1)
  · obtain ⟨s, y⟩ := p
    obtain ⟨δ', hsδ, hδ'⟩ := exists_between hp
    have hδ'0 : 0 < δ' := (abs_nonneg s).trans_lt hsδ
    have hI : ∀ t ∈ Icc (-δ') δ', |t| < δ := fun t ht =>
      (abs_le.2 ht).trans_lt hδ'
    have hinjy : InjOn (fun t => g (β (t, y))) (Icc (-δ') δ') := fun a ha b hb h =>
      congrArg Prod.fst (hinj₂ (hsub (a, y) (hI a ha)).1.2 (hsub (b, y) (hI b hb)).1.2
        (Prod.ext h rfl))
    have hcont : ContinuousOn (fun t => g (β (t, y))) (Icc (-δ') δ') :=
      (hgβs.continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
    have hzero : g (β (0, y)) = 0 := (congrArg g (hΦ0 y.1)).trans (y.2 0)
    have hanti : StrictAntiOn (fun t => g (β (t, y))) (Icc (-δ') δ') := by
      refine (hcont.strictMonoOn_of_injOn_Icc' (by linarith) hinjy).resolve_left fun hm => ?_
      obtain ⟨d, hd, hd'⟩ := hdec y.1 (y.2 0)
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), slope (fun s => g (Φ (s, y.1))) 0 t < 0 :=
        (hd'.tendsto_slope.mono_left (nhdsWithin_mono _ fun t ht => ne_of_gt ht)).eventually
          (gt_mem_nhds hd)
      obtain ⟨t, ht, ht'⟩ := (h1.and (Ioo_mem_nhdsGT hδ'0)).exists
      rw [slope_def_field] at ht
      have h2 : g (β (0, y)) < g (β (t, y)) := hm ⟨by linarith, by linarith⟩
        ⟨by linarith [ht'.1], ht'.2.le⟩ ht'.1
      have h3 : 0 < (g (Φ (t, y.1)) - g (Φ (0, y.1))) / (t - 0) :=
        div_pos (sub_pos.2 h2) (by linarith [ht'.1])
      exact lt_asymm ht h3
    have h0 : (0 : ℝ) ∈ Icc (-δ') δ' := ⟨by linarith, hδ'0.le⟩
    have hs' : s ∈ Icc (-δ') δ' := abs_le.1 hsδ.le
    show g (β (s, y)) ≤ 0 ↔ 0 ≤ s
    conv_lhs => rw [← hzero]
    exact hanti.le_iff_ge hs' h0

end BordismPresentation.ModularFunctor

end
