/-
Images of transverse multicurves under diffeomorphisms of marked surfaces.
-/
import Canon.Published2.MarkedSurface.TransverseMulticurve
import Mathlib.Geometry.Manifold.LocalDiffeomorph

/-!
# Images of transverse multicurves

A diffeomorphism of surfaces which carries the marked points onto the marked points carries arcs to
arcs, loops to loops and transverse multicurves to transverse multicurves.  This is how the
automorphisms of a marked surface act on its diagrams, and through them on its skein algebra.

## Main definition

* `Published2.TransverseMulticurve.map f hf X`: the image of the transverse multicurve `X` under the
  diffeomorphism `f`.
-/

open Set Skein Skein.HomotopicMulticurves
open scoped Manifold ContDiff

noncomputable section

namespace Published2.TransverseMulticurve

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I ∞ S] {M : Set S}
  {E' H' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [Fact (Module.finrank ℝ E' = 2)]
  [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S']
  [ChartedSpace H' S'] [IsManifold I' ∞ S'] {M' : Set S'}

omit [Fact (Module.finrank ℝ E' = 2)] [IsManifold I' ∞ S'] in
/-- The derivative of a diffeomorphism carries the velocity of a curve to the velocity of the image
of the curve. -/
private theorem mfderivWithin_comp_toFun (f : S ≃ₘ^∞⟮I, I'⟯ S') (c : MarkedCurve I S M) {t : ℝ}
    (ht : t ∈ MarkedCurve.domain c.loop) :
    mfderivWithin 𝓘(ℝ) I' (f ∘ c.toFun) (MarkedCurve.domain c.loop) t =
      (mfderiv I I' f (c.toFun t)).comp
        (mfderivWithin 𝓘(ℝ) I c.toFun (MarkedCurve.domain c.loop) t) := by
  have hu : UniqueDiffOn ℝ (MarkedCurve.domain c.loop) := by
    unfold MarkedCurve.domain
    split_ifs
    exacts [uniqueDiffOn_univ, uniqueDiffOn_Icc zero_lt_one]
  exact mfderiv_comp_mfderivWithin t (f.contMDiff.mdifferentiable (by simp) _)
    ((c.2.2.2.1 t ht).mdifferentiableWithinAt (by simp)) (hu t ht).uniqueMDiffWithinAt

/-- The image of a curve under a diffeomorphism which carries marked points to marked points. -/
def mapCurve (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (c : MarkedCurve I S M) :
    MarkedCurve I' S' M' :=
  ⟨(c.loop, f ∘ c.toFun), by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := c.2
    refine ⟨fun h t => congrArg f (h₁ h t), fun h t => congrArg f (h₂ h t),
      f.contMDiff.comp_contMDiffOn h₃, fun t ht h => h₄ t ht ?_, fun h => ?_, fun t ht => ?_⟩
    · have hd := (mfderivWithin_comp_toFun f c ht).symm.trans h
      refine ContinuousLinearMap.ext fun v => ?_
      refine (f.mfderivToContinuousLinearEquiv (by simp) (c.toFun t)).injective ?_
      exact (DFunLike.congr_fun hd v).trans (map_zero _).symm
    · exact hf ▸ ⟨mem_image_of_mem f (h₅ h).1, mem_image_of_mem f (h₅ h).2⟩
    · rw [← hf]
      exact fun h => h₆ t ht (f.injective.mem_set_image.1 h)⟩

/-- The image of a curve leaves a point along the image of the vector along which the curve leaves
it. -/
private theorem outward_mapCurve (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (c : MarkedCurve I S M)
    {t : ℝ} (ht : t ∈ MarkedCurve.params c.loop) :
    (mapCurve f hf c).outward t =
      f.mfderivToContinuousLinearEquiv (by simp) (c.toFun t) (c.outward t) := by
  have ht' : t ∈ MarkedCurve.domain c.loop := by
    unfold MarkedCurve.params at ht
    unfold MarkedCurve.domain
    split_ifs at ht ⊢
    exacts [mem_univ t, ht]
  have h := DFunLike.congr_fun (mfderivWithin_comp_toFun f c ht') (1 : ℝ)
  let L := f.mfderivToContinuousLinearEquiv (by simp) (c.toFun t)
  rcases eq_or_ne t 1 with h1 | h1
  · exact (if_pos h1).trans ((congrArg Neg.neg h).trans
      ((map_neg L _).symm.trans (congrArg L (if_pos h1).symm)))
  · exact (if_neg h1).trans (h.trans (congrArg L (if_neg h1).symm))

/-- A diffeomorphism carries the curves of a transverse multicurve to those of another one. -/
private theorem isTransverseMulticurve_map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M')
    {X : Multiset (MarkedCurve I S M)} (hX : IsTransverseMulticurve X) :
    IsTransverseMulticurve (X.map (mapCurve f hf)) := by
  classical
  intro p'
  obtain ⟨p, rfl⟩ : ∃ p, f p = p' := f.surjective p'
  have hp : f p ∈ M' ↔ p ∈ M := hf ▸ f.injective.mem_set_image
  let e := (X.mapEquiv (mapCurve f hf)).prodCongr (Equiv.refl ℝ)
  have he : ∀ s, (e s).1.1 = mapCurve f hf s.1.1 := fun s => X.mapEquiv_apply _ s.1
  have hs : multicurveStrands (X.map (mapCurve f hf)) (f p) = e '' multicurveStrands X p := by
    ext s'
    obtain ⟨s, rfl⟩ := e.surjective s'
    rw [e.injective.mem_set_image]
    show (e s).2 ∈ MarkedCurve.params (e s).1.1.loop ∧ (e s).1.1.toFun (e s).2 = f p ↔ _
    rw [he]
    exact and_congr_right fun _ => f.injective.eq_iff
  let L : E ≃L[ℝ] E' := f.mfderivToContinuousLinearEquiv (by simp) p
  have ho : ∀ s ∈ multicurveStrands X p, (e s).1.1.outward (e s).2 = L (s.1.1.outward s.2) := by
    rintro s ⟨ht, rfl⟩
    rw [he]
    exact outward_mapCurve f hf _ ht
  rw [hs, e.injective.injOn.encard_image, hp]
  refine ⟨?_, (hX p).2⟩
  rintro _ ⟨s, h, rfl⟩ _ ⟨s', h', rfl⟩ hne
  rw [ho s h, ho s' h']
  have hd := (hX p).1 s h s' h' fun h => hne (congrArg e h)
  refine ⟨fun hM hray => hd.1 hM (L.injective.sameRay_map_iff.1 hray), fun hM hspan => hd.2 hM ?_⟩
  refine Submodule.map_injective_of_injective L.injective (f := L.toLinearMap) ?_
  rw [Submodule.map_span, Submodule.map_span, image_singleton, image_singleton]
  exact hspan

/-- The **image of a transverse multicurve** `X` under a diffeomorphism `f` of surfaces which
carries the set `M` of marked points onto the set `M'` of marked points: every curve `c` of `X` is
replaced by the curve `f ∘ c`.  In this way the automorphisms of a marked surface act on its
diagrams.

See more: fkl-dimension-trace p.16
See more: thurston-positive-basis-skein p.1
Convention: the multicurves are chosen curves, not isotopy classes, and are moved by diffeomorphisms, in the source by mapping classes; an orientation need not be preserved. -/
def map (f : S ≃ₘ^∞⟮I, I'⟯ S') (hf : f '' M = M') (X : TransverseMulticurve I M) :
    TransverseMulticurve I' M' where
  curves := X.curves.map (mapCurve f hf)
  transverse := isTransverseMulticurve_map f hf X.transverse

end Published2.TransverseMulticurve
