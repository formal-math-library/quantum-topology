import Canon.Other.Proofs.Lemmas.Manifold.TangentMapFamily
import Canon.Other.Proofs.Skein.RibbonDrawing

/-!
# Moving ribbon graphs by injective immersions

A smooth injective immersion carries a ribbon graph to a ribbon graph, the framing by the
derivative, and the picture of the image is the image of the picture. A smooth family of such maps
of a manifold into itself that starts with the identity gives an isotopy from a closed graph to
its image.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type w'} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {f : M → N}

namespace EmbeddedRibbonGraph

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [FiniteDimensional ℝ E'] [IsManifold J ∞ N] in
/-- The velocity of a curve followed by a differentiable map. -/
lemma mfderivWithin_comp_curve {γ : ℝ → M} {s : Set ℝ} {t : ℝ} (hf : MDifferentiable I J f)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) I γ s t) (hs : UniqueMDiffWithinAt 𝓘(ℝ) s t) :
    (mfderivWithin 𝓘(ℝ) J (f ∘ γ) s t (1 : ℝ) : E') =
      mfderiv I J f (γ t) (mfderivWithin 𝓘(ℝ) I γ s t (1 : ℝ)) := by
  rw [mfderiv_comp_mfderivWithin t (hf (γ t)) hγ hs]
  rfl

omit [FiniteDimensional ℝ E] in
/-- The core of an arc is differentiable within the unit interval. -/
lemma mdifferentiableWithinAt_edge (T : EmbeddedRibbonGraph κ Coupon I M) (i : Fin T.numEdges)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    MDifferentiableWithinAt 𝓘(ℝ) I (fun u => (T.edge i u).proj) (Icc 0 1) t :=
  (((Bundle.contMDiff_proj (IB := I) (TangentSpace I : M → Type _)).comp_contMDiffOn
    (T.smooth_edge i)) t ht).mdifferentiableWithinAt (by simp)

variable (T : EmbeddedRibbonGraph κ Coupon I M)

/-- The image of a ribbon graph under a smooth injective immersion, framed by the derivative. -/
def map (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x)) :
    EmbeddedRibbonGraph κ Coupon J N where
  numLoops := T.numLoops
  numEdges := T.numEdges
  numCoupons := T.numCoupons
  numEnds := T.numEnds
  loop i t := tangentMap I J f (T.loop i t)
  edge i t := tangentMap I J f (T.edge i t)
  coupon c := f ∘ T.coupon c
  loopColour := T.loopColour
  edgeColour := T.edgeColour
  label := T.label
  endpoint := T.endpoint
  isFramedLinkBand := T.isFramedLinkBand.map hf hinj himm
  smooth_edge i := (hf.contMDiff_tangentMap (by simp)).comp_contMDiffOn (T.smooth_edge i)
  independent_edge i t ht := by
    have hli := (T.independent_edge i t ht).map' (mfderiv I J f (T.edge i t).proj).toLinearMap
      (LinearMap.ker_eq_bot.2 (himm _))
    show LinearIndependent ℝ (M := TangentSpace J (f (T.edge i t).proj))
      ![mfderivWithin 𝓘(ℝ) J (f ∘ fun u => (T.edge i u).proj) (Icc 0 1) t (1 : ℝ),
        mfderiv I J f (T.edge i t).proj (T.edge i t).2]
    have e : (![mfderiv I J f (T.edge i t).proj
          (mfderivWithin 𝓘(ℝ) I (fun u => (T.edge i u).proj) (Icc 0 1) t (1 : ℝ)),
        mfderiv I J f (T.edge i t).proj (T.edge i t).2] :
        Fin 2 → TangentSpace J (f (T.edge i t).proj)) =
        (mfderiv I J f (T.edge i t).proj).toLinearMap ∘
          ![mfderivWithin 𝓘(ℝ) I (fun u => (T.edge i u).proj) (Icc 0 1) t (1 : ℝ),
            (T.edge i t).2] := by
      funext j; fin_cases j <;> rfl
    rw [mfderivWithin_comp_curve (hf.mdifferentiable (by simp))
      (T.mdifferentiableWithinAt_edge i ht) ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)]
    exact e.symm ▸ hli
  smooth_coupon c := hf.comp (T.smooth_coupon c)
  immersed_coupon c p hp := by
    rw [differential, mfderiv_comp p (hf.mdifferentiable (by simp) _)
      ((T.smooth_coupon c).mdifferentiable (by simp) p)]
    exact (himm _).comp (T.immersed_coupon c p hp)
  injOn_edge p hp q hq h := T.injOn_edge hp hq (hinj h)
  injOn_coupon p hp q hq h := T.injOn_coupon hp hq (hinj h)
  loop_ne_edge i j s t ht h := T.loop_ne_edge i j s t ht (hinj h)
  loop_notMem_coupon i s c := by
    rintro ⟨p, hp, h⟩
    exact T.loop_notMem_coupon i s c ⟨p, hp, hinj h⟩
  edge_notMem_coupon i t ht c := by
    rintro ⟨p, hp, h⟩
    exact T.edge_notMem_coupon i t ht c ⟨p, hp, hinj h⟩
  end_notMem_coupon i b e he c := by
    rintro ⟨p, hp, h⟩
    exact T.end_notMem_coupon i b e he c ⟨p, hp, hinj h⟩
  attached i b c p h := by
    obtain ⟨hcol, hdir, hpt, a, e, ha, hae, hv, hn⟩ := T.attached i b c p h
    have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
    have hd : ∀ w, differential 𝓘(ℝ, ℝ × ℝ) J (f ∘ T.coupon c) ((T.label c).portPoint p) w =
        mfderiv I J f (T.edge i ((b : ℕ) : ℝ)).proj
          (differential 𝓘(ℝ, ℝ × ℝ) I (T.coupon c) ((T.label c).portPoint p) w) := fun w => by
      rw [differential, mfderiv_comp _ (hf.mdifferentiable (by simp) _)
        ((T.smooth_coupon c).mdifferentiable (by simp) _), hpt]
      rfl
    refine ⟨hcol, hdir, congrArg f hpt, a, e, ha, hae, ?_, ?_⟩
    · show (mfderivWithin 𝓘(ℝ) J (f ∘ fun u => (T.edge i u).proj) (Icc 0 1)
          ((b : ℕ) : ℝ) (1 : ℝ) : E') = _
      rw [mfderivWithin_comp_curve (hf.mdifferentiable (by simp))
        (T.mdifferentiableWithinAt_edge i hb) ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn _ hb),
            hd]
      exact (congrArg _ hv).trans (map_smul _ _ _)
    · show (mfderiv I J f (T.edge i ((b : ℕ) : ℝ)).proj (T.edge i ((b : ℕ) : ℝ)).2 : E') = _
      rw [hd]
      exact (congrArg _ hn).trans (map_smul _ _ _)

variable (hf : ContMDiff I J ∞ f) (hinj : Injective f) (himm : ∀ x, Injective (mfderiv I J f x))

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The core of a strand of the image. -/
lemma curve_map (e : T.Strand) (t : ℝ) : (T.map hf hinj himm).curve e t = f (T.curve e t) := by
  rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- A strand of the image, with its framing. -/
lemma band_map (e : T.Strand) (t : ℝ) :
    (T.map hf hinj himm).band e t = tangentMap I J f (T.band e t) := by
  rcases e with i | i <;> rfl

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The velocity of a strand of the image. -/
lemma velocity_map (e : T.Strand) {t : ℝ} (ht : t ∈ T.domain e) :
    (T.map hf hinj himm).velocity e t = mfderiv I J f (T.curve e t) (T.velocity e t) := by
  rcases e with i | i
  · exact mfderivWithin_comp_curve (γ := fun u => (T.loop i u).proj)
      (hf.mdifferentiable (by simp))
      ((T.isFramedLinkBand.contMDiff_proj i).mdifferentiable (by simp) t).mdifferentiableWithinAt
      (uniqueMDiffWithinAt_univ 𝓘(ℝ))
  · exact mfderivWithin_comp_curve (hf.mdifferentiable (by simp))
      (T.mdifferentiableWithinAt_edge i ht) ((uniqueDiffOn_Icc zero_lt_one).uniqueMDiffOn t ht)

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The image covers the image of what the graph covers. -/
lemma image_map : (T.map hf hinj himm).image = f '' T.image := by
  simp only [image, image_union, image_iUnion, image_image]
  congr 1
  exact iUnion_congr fun e => image_congr fun t _ => T.curve_map hf hinj himm e t

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- The picture of the image is the image of the picture. -/
theorem ofGraph_map :
    Skein.RibbonPicture.ofGraph (T.map hf hinj himm) =
      (Skein.RibbonPicture.ofGraph T).map f := by
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩)
    (range_comp (fun c : (Icc (0 : ℝ × ℝ) 1 → M) × CouponLabel κ Coupon => (f ∘ c.1, c.2))
      fun c : Fin T.numCoupons => ((fun p : Icc (0 : ℝ × ℝ) 1 => T.coupon c p), T.label c))
  · rintro ⟨e, t, ht, r, hr, rfl⟩
    refine ⟨_, ⟨e, t, ht, r, hr, rfl⟩, ?_⟩
    refine Prod.ext (T.band_map hf hinj himm e t).symm (Prod.ext ?_ ?_)
    · refine Bundle.TotalSpace.ext (T.curve_map hf hinj himm e t).symm (heq_of_eq ?_)
      show mfderiv I J f (T.curve e t) (r • T.velocity e t) = r • _
      rw [velocity_map T hf hinj himm e ht]
      exact map_smul _ _ _
    · rcases e with i | i <;> rfl
  · rintro ⟨_, ⟨e, t, ht, r, hr, rfl⟩, rfl⟩
    refine ⟨e, t, ht, r, hr, Prod.ext (T.band_map hf hinj himm e t).symm (Prod.ext ?_ ?_)⟩
    · refine Bundle.TotalSpace.ext (T.curve_map hf hinj himm e t).symm (heq_of_eq ?_)
      show mfderiv I J f (T.curve e t) (r • T.velocity e t) = r • _
      rw [velocity_map T hf hinj himm e ht]
      exact map_smul _ _ _
    · rcases e with i | i <;> rfl

end EmbeddedRibbonGraph

namespace ClosedEmbeddedRibbonGraph

/-- The image of a closed ribbon graph under a smooth injective immersion. -/
def map (T : ClosedEmbeddedRibbonGraph κ Coupon I M) (hf : ContMDiff I J ∞ f) (hinj : Injective f)
    (himm : ∀ x, Injective (mfderiv I J f x)) : ClosedEmbeddedRibbonGraph κ Coupon J N :=
  ⟨T.1.map hf hinj himm, T.2⟩

variable {g : ℝ → M → M}

omit [FiniteDimensional ℝ E] in
/-- A smooth family of injective immersions that starts with the identity carries a closed graph
to an isotopic one. -/
theorem isIsotopic_map (T : ClosedEmbeddedRibbonGraph κ Coupon I M)
    (hg : ContMDiff (𝓘(ℝ).prod I) I ∞ fun p : ℝ × M => g p.1 p.2)
    (hinj : ∀ s, Injective (g s)) (himm : ∀ s x, Injective (mfderiv I I (g s) x))
    (h0 : ∀ x, g 0 x = x) :
    T.IsIsotopic (T.map (hg.comp (contMDiff_const (c := (1 : ℝ)).prodMk contMDiff_id))
      (hinj 1) (himm 1)) := by
  have hsm : ∀ s, ContMDiff I I ∞ (g s) := fun s =>
    hg.comp (contMDiff_const.prodMk contMDiff_id)
  have hF := contMDiff_tangentMap_family hg
  have hzero : ∀ b : TangentBundle I M, tangentMap I I (g 0) b = b := fun b => by
    rw [show g 0 = id from funext h0, tangentMap_id]
    rfl
  refine .rel _ _ ⟨fun i p => tangentMap I I (g p.1) (T.1.loop i p.2),
    fun i p => tangentMap I I (g p.1) (T.1.edge i p.2),
    fun c p => g p.1 (T.1.coupon c p.2), fun i => ?_, fun i => ?_, fun c => ?_,
    fun s => ⟨T.map (hsm s) (hinj s) (himm s), Equiv.refl _, Equiv.refl _, Equiv.refl _,
      fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl⟩,
    fun i t => hzero _, fun i t _ => hzero _, fun c p _ => h0 _,
    ⟨Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
      fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩⟩
  · exact hF.comp (contDiff_fst.contMDiff.prodMk
      ((T.1.isFramedLinkBand.smooth i).comp contDiff_snd.contMDiff))
  · exact hF.comp_contMDiffOn (contDiff_fst.contMDiff.contMDiffOn.prodMk
      ((T.1.smooth_edge i).comp contDiff_snd.contMDiff.contMDiffOn fun p hp => hp.2))
  · exact hg.comp (contDiff_fst.contMDiff.prodMk
      ((T.1.smooth_coupon c).comp contDiff_snd.contMDiff))

end ClosedEmbeddedRibbonGraph

end Canon
