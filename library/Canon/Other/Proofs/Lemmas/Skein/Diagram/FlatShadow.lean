import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Shadow
import Canon.Other.Proofs.Lemmas.Skein.VerticalShadow.Lift

/-!
# Flat links and their shadows

A link of a thickened surface is flat when it is vertically framed and its projection to the
surface has no double point. Such a link is determined up to isotopy by its shadow, the set of
points of the surface under it, and follows every isotopy of the surface.

## Main definitions

* `Canon.FramedLink.shadow`: the projection of the points of a link;
* `Canon.FramedLink.IsFlat`;
* `Canon.FramedLink.IsShadowTransverse`: transversality of the shadow to a curve.

## Main results

* `Canon.FramedLink.IsFlat.isIsotopic_of_shadow_eq`
* `Canon.FramedLink.IsVerticallyFramed.exists_isIsotopic_move`
-/

noncomputable section

open Set Function Bundle
open scoped Manifold ContDiff

namespace Canon.FramedLink

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]
  [IsManifold I ∞ F] {L L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- The points of the surface under a link of the thickening. -/
def shadow (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Set F := Prod.fst '' L.image

lemma mem_shadow {x : F} : x ∈ L.shadow ↔ ∃ i t, (L.curve i t).1 = x := by
  refine ⟨fun ⟨y, hy, e⟩ => ?_, fun ⟨i, t, h⟩ => ⟨_, L.proj_band_mem_image i t, h⟩⟩
  obtain ⟨i, t, rfl⟩ := FramedLink.mem_image.1 hy
  exact ⟨i, t, e⟩

/-- The shadow of a link is compact. -/
theorem isCompact_shadow (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) :
    IsCompact L.shadow := by
  have he : L.shadow = ⋃ i, (fun t => (L.curve i t).1) '' Icc 0 1 := by
    ext x
    simp only [mem_shadow, mem_iUnion, mem_image]
    refine exists_congr fun i => ⟨fun ⟨t, h⟩ => ⟨Int.fract t,
      ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩, fun ⟨t, _, h⟩ => ⟨t, h⟩⟩
    show (L.curve i (Int.fract t)).1 = x
    rw [← h, show Int.fract t = t - ⌊t⌋ * 1 by rw [mul_one, Int.self_sub_floor],
      (L.periodic_band_proj i).sub_int_mul_eq]
  rw [he]
  exact isCompact_iUnion fun i =>
    isCompact_Icc.image (L.contMDiff_curve_fst i).continuous

/-- A link is flat when it is vertically framed and no two of its points lie over one point of
the surface. -/
structure IsFlat (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval)) : Prop where
  isVerticallyFramed : L.IsVerticallyFramed
  injOn_fst : InjOn Prod.fst L.image

/-- The shadow of the link is transverse to the curve. -/
def IsShadowTransverse (L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
    (γ : SimpleClosedCurve I F) : Prop :=
  ∀ i s t, (L.curve i s).1 = γ t →
    LinearIndependent ℝ ![L.shadowVelocity I Prod.fst i s, γ.velocity t]

/-- Vertically framed links with the same curves on the surface have no double point there
together. -/
lemma IsFlat.of_fst_eq (hL : L.IsFlat) (hL' : L'.IsVerticallyFramed)
    (e : Fin L.numComponents ≃ Fin L'.numComponents) {g : F → F} (hg : Injective g)
    (he : ∀ i t, (L'.curve (e i) t).1 = g (L.curve i t).1)
    (h : ∀ i j s t, L.curve i s = L.curve j t → L'.curve (e i) s = L'.curve (e j) t) :
    L'.IsFlat := by
  refine ⟨hL', fun x hx y hy hxy => ?_⟩
  obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hx
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hy
  obtain ⟨i, rfl⟩ := e.surjective i
  obtain ⟨j, rfl⟩ := e.surjective j
  refine h i j s t (hL.injOn_fst (L.proj_band_mem_image i s) (L.proj_band_mem_image j t) (hg ?_))
  show g (L.curve i s).1 = g (L.curve j t).1
  rw [← he, ← he]
  exact hxy

/-- A flat link has no crossing. -/
lemma IsFlat.shadowCrossings_eq_empty (hL : L.IsFlat) :
    L.shadowCrossings (Prod.fst : F × openUnitInterval → F) = ∅ :=
  eq_empty_of_forall_notMem fun _ ⟨_, hy, _, hz, hne, ey, ez⟩ =>
    hne (hL.injOn_fst hy hz (ey.trans ez.symm))

/-- The shadow of a flat link of a thickened surface without boundary is regular. -/
lemma IsFlat.isRegularShadow [I.Boundaryless] (hL : L.IsFlat) :
    L.IsRegularShadow I (Prod.fst : F × openUnitInterval → F) :=
  ⟨fun _ _ => BoundarylessManifold.isInteriorPoint,
    hL.isVerticallyFramed.curveVelocity_fst_ne_zero,
    fun i j s t e hne => absurd
      (hL.injOn_fst (L.proj_band_mem_image i s) (L.proj_band_mem_image j t) e) hne,
    fun _ hy _ hz _ _ e _ => .inl (hL.injOn_fst hy hz e)⟩

/-- The framing of a vertically framed link lies along the fibres. -/
lemma IsVerticallyFramed.differential_fst_eq_zero (hL : L.IsVerticallyFramed)
    {z : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval)} (hz : z ∈ L.support) :
    differential (I.prod 𝓘(ℝ)) I (Prod.fst : F × openUnitInterval → F) z.proj z.2 = 0 := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hz
  obtain ⟨k, -, hk⟩ := hL i t
  show mfderiv (I.prod 𝓘(ℝ)) I Prod.fst (L.band i t).proj (L.band i t).2 = 0
  rw [mfderiv_fst, hk]
  rfl

/-- The lift of a set at one height with one positive vertical vector is flat over that set. -/
theorem isFlat_of_support_eq {X : Set F} {z : openUnitInterval} {k : ℝ} (hk : 0 < k)
    (h : L.support = (fun x => liftPoint I x z k) '' X) :
    L.IsFlat ∧ L.shadow = X ∧ L.image = (fun x => (x, z)) '' X := by
  have himg : L.image = (fun x => (x, z)) '' X := by
    rw [FramedLink.image, h, image_image]
    rfl
  refine ⟨⟨fun i t => ?_, fun y hy y' hy' e => ?_⟩, ?_, himg⟩
  · obtain ⟨x, -, e⟩ := h.subset (mem_iUnion.2 ⟨i, t, rfl⟩)
    exact ⟨k, hk, (congrArg (fun p : TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) =>
      (p.2 : E × ℝ)) e).symm⟩
  · rw [himg] at hy hy'
    obtain ⟨x, -, rfl⟩ := hy
    obtain ⟨x', -, rfl⟩ := hy'
    exact Prod.ext e rfl
  · rw [FramedLink.shadow, himg, image_image, image_id']

variable [FiniteDimensional ℝ E]

/-- A flat link is isotopic to the flat link over the same points at any constant height. -/
theorem IsFlat.exists_isIsotopic_const (hL : L.IsFlat) (z : openUnitInterval) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧ L'.IsFlat ∧
      L'.image = L.shadow ×ˢ {z} := by
  obtain ⟨L', hiso, hv, himg⟩ := hL.isVerticallyFramed.exists_isIsotopic_heights (η := fun _ => z)
    (fun _ _ => contMDiffAt_const) fun x hx y hy e h => absurd h (by rw [hL.injOn_fst hx hy e]; simp)
  have himg' : L'.image = L.shadow ×ˢ {z} := by
    rw [himg, shadow, prod_singleton, image_image]
  refine ⟨L', hiso, ⟨hv, fun x hx y hy e => ?_⟩, himg'⟩
  rw [himg'] at hx hy
  exact Prod.ext e (hx.2.trans hy.2.symm)

/-- A flat link is determined up to isotopy by its shadow. -/
theorem IsFlat.isIsotopic_of_shadow_eq [T2Space F] (hL : L.IsFlat) (hL' : L'.IsFlat)
    (h : L.shadow = L'.shadow) : L.IsIsotopic L' := by
  obtain ⟨K, hK, hKf, hKi⟩ := hL.exists_isIsotopic_const middleHeight
  obtain ⟨K', hK', hKf', hKi'⟩ := hL'.exists_isIsotopic_const middleHeight
  exact .trans _ _ _ hK (.trans _ _ _
    (hKf.isVerticallyFramed.isIsotopic_of_image_eq hKf'.isVerticallyFramed
      (by rw [hKi, hKi', h])) (.symm _ _ hK'))

/-- A vertically framed link follows a smooth family of injective immersions of the surface. -/
theorem IsVerticallyFramed.exists_isIsotopic_move [T2Space F] (hL : L.IsVerticallyFramed)
    {g : ℝ → F → F} (hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × F => g p.1 p.2)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s x, Injective (mfderiv I I (g s) x))
    (h0 : ∀ x, g 0 x = x) :
    ∃ (L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval))
      (e : Fin L.numComponents ≃ Fin L'.numComponents), L.IsIsotopic L' ∧
      L'.IsVerticallyFramed ∧
      ∀ i t, L'.curve (e i) t = (g 1 (L.curve i t).1, (L.curve i t).2) := by
  let Φ : Fin L.numComponents → ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ)) (F × openUnitInterval) :=
    fun i p => liftPoint I (g p.1 (L.curve i p.2).1) (L.curve i p.2).2 1
  have hcur : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun p : ℝ × ℝ => g p.1 (L.curve i p.2).1 := fun i =>
    hg.comp ((contDiff_fst.contMDiff).prodMk
      ((L.contMDiff_curve_fst i).comp contDiff_snd.contMDiff))
  have hslice : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hband : ∀ s, IsFramedLinkBand fun i t => Φ i (s, t) := fun s =>
    isFramedLinkBand_liftPoint (fun i => (hslice s).comp (L.contMDiff_curve_fst i))
      (fun i t => congrArg (fun x : F × openUnitInterval => g s x.1) (L.periodic_band_proj i t))
      (fun i t h => hL.curveVelocity_fst_ne_zero i t (himm s _ (by
        rw [map_zero]
        refine (Eq.trans ?_ h :)
        show _ = mfderiv 𝓘(ℝ) I (g s ∘ fun u => (L.curve i u).1) t (1 : ℝ)
        rw [mfderiv_comp t ((hslice s).mdifferentiableAt (by simp))
          ((L.contMDiff_curve_fst i).mdifferentiableAt (by simp))]
        rfl)))
      (fun i => L.contDiff_curve_snd i)
      (fun i t => congrArg Prod.snd (L.periodic_band_proj i t))
      (fun i j a b hxy hz => L.isFramedLinkBand.injective i j a b (Prod.ext (hinj s hxy) hz))
      one_ne_zero
  let K : ℝ → FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval) := fun s => ⟨_, _, hband s⟩
  have hK : ∀ s, (K s).IsVerticallyFramed := fun s i t => ⟨1, one_pos, rfl⟩
  refine ⟨K 1, Equiv.refl _, .trans _ _ _ (hL.isIsotopic_of_image_eq (hK 0) ?_)
    (.rel _ _ ⟨Equiv.refl _, fun _ => false, Φ, fun i => ?_, hband, fun _ _ => rfl,
      fun _ _ => rfl⟩), hK 1, fun _ _ => rfl⟩
  · ext x
    simp only [FramedLink.mem_image]
    have hc : ∀ i t, (K 0).curve i t = L.curve i t := fun i t => Prod.ext (h0 _) rfl
    exact exists_congr fun i => exists_congr fun t => (Eq.congr_left (hc i t)).symm
  · exact contMDiff_liftPoint (h := fun p : ℝ × ℝ => (L.curve i p.2).2) (hcur i)
      ((L.contDiff_curve_snd i).comp contDiff_snd) 1

/-- A flat link follows a smooth family of injective immersions of the surface. -/
theorem IsFlat.exists_isIsotopic_move [T2Space F] (hL : L.IsFlat)
    {g : ℝ → F → F} (hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × F => g p.1 p.2)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s x, Injective (mfderiv I I (g s) x))
    (h0 : ∀ x, g 0 x = x) :
    ∃ L' : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.IsIsotopic L' ∧ L'.IsFlat ∧
      L'.shadow = g 1 '' L.shadow := by
  obtain ⟨L', e, hiso, hv, he⟩ := hL.isVerticallyFramed.exists_isIsotopic_move hg hinj himm h0
  refine ⟨L', hiso, hL.of_fst_eq hv e (hinj 1) (fun i t => congrArg Prod.fst (he i t))
    (fun i j s t h => by rw [he, he, h]), ?_⟩
  ext x
  rw [mem_shadow]
  constructor
  · rintro ⟨j, t, rfl⟩
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨_, mem_shadow.2 ⟨i, t, rfl⟩, by rw [he]⟩
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨i, t, rfl⟩ := mem_shadow.1 hy
    exact ⟨e i, t, by rw [he]⟩

end Canon.FramedLink

end
