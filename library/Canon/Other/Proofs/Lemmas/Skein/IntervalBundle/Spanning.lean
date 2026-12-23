import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.ChoiceOfFraming
import Canon.Other.Proofs.Lemmas.Skein.IntervalBundle.Descent
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.InnerCircle
import Canon.Other.Proofs.Lemmas.Skein.RelativeFreeness.SpanningContraction
import Canon.Other.Proofs.Skein.SkeinModule.Lift

/-!
# Framed lifts of diagrams span the skein module of an interval bundle

The class in the skein module is an invariant of links pinned outside the whole surface, that is
with no pins. So it is a combination of classes of links in the zero section without trivial
circles: crossings are resolved, the rest is contracted onto the section and trivial circles are
removed. These links are framed lifts of simple diagrams, which therefore span, with any choice
of lifts.
-/

noncomputable section

open Set Filter Function Module Bundle
open scoped Manifold ContDiff Topology

namespace Canon.SkeinModule

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {s : F → M} {R : Type*} [CommRing R] {A : Rˣ}

omit [FiniteDimensional ℝ E] [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  [T2Space F] in
/-- The class in the skein module is an invariant of links without pins. -/
theorem isPinnedSkeinInvariant_mk :
    FramedLink.IsPinnedSkeinInvariant o p univ ∅ A fun L => mk o R A L where
  step _ _ _ h := mk_eq_mk_of_isIsotopic h.isIsotopic
  triple φ K _ _ _ hφ _ h hA hB _ := mk_kauffmanTriple ⟨φ, K, hφ, h, hA, hB⟩
  circle φ _ _ hφ _ h _ := mk_trivialCircleExtension ⟨φ, hφ, h⟩

variable (hF : finrank ℝ E = 2) (hps : IsIntervalBundleWithZeroSection I J p s)
  {c : Multicurve I F → FramedLink J M}
  (hc : ∀ q, ∃ D : SimpleDiagram I F, (Quot.mk _ D : Multicurve I F) = q ∧ D.IsFramedLift s (c q))
include hF hps hc

omit [IsManifold I ∞ F] [T2Space F] in
/-- A link in the zero section with immersed shadow, none of whose components bounds a disc, is
a framing multiple of a chosen lift. -/
theorem mk_mem_span_of_subset_section (L : FramedLink J M)
    (hsec : ∀ i t, L.curve i t = s (p (L.curve i t)))
    (himm : ∀ i t, L.shadowVelocity I p i t ≠ 0)
    (hdisc : ∀ i (f : Metric.closedBall (0 : ℂ) 1 → F), Topology.IsEmbedding f →
      f '' {z | ‖(z : ℂ)‖ = 1} ≠ L.shadowRange p i) :
    mk o R A L ∈ Submodule.span R (range fun q => mk o R A (c q)) := by
  let γ : Fin L.numComponents → SimpleClosedCurve I F := fun i =>
    { toFun := fun t => p (L.curve i t)
      contMDiff_toFun := hps.1.comp (L.contMDiff_curve i)
      periodic := fun t => congrArg p (L.periodic_curve i t)
      injective_mod := fun a b h => (L.isFramedLinkBand.injective i i a b (by
        show L.curve i a = L.curve i b
        rw [hsec i a, hsec i b, h])).2
      immersion := himm i }
  let D : SimpleDiagram I F :=
    { numComponents := L.numComponents
      component := γ
      disjoint := fun i j hij => Set.disjoint_left.2 fun x ⟨a, ha⟩ ⟨b, hb⟩ => hij
        (L.isFramedLinkBand.injective i j a b (by
          show L.curve i a = L.curve j b
          rw [hsec i a, hsec j b, show p (L.curve i a) = p (L.curve j b) from
            ha.trans hb.symm])).1
      not_boundsDisc := fun i ⟨f, hf, hfi⟩ => hdisc i f hf hfi }
  obtain ⟨D', hD', hlift⟩ := hc (Quot.mk _ D)
  obtain ⟨k, hk⟩ : IsFramingMultiple o R A (mk o R A L) (mk o R A (c (Quot.mk _ D))) :=
    isFramingMultiple_of_isFramedLift hF hps hD'.symm ⟨⟨p, hps⟩, Equiv.refl _, hsec⟩ hlift
  exact hk ▸ Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

/-- A link with regular shadow is a combination of framed lifts. -/
theorem mk_mem_span_of_isRegularShadow (L : FramedLink J M) (hr : L.IsRegularShadow I p) :
    mk o R A L ∈ Submodule.span R (range fun q => mk o R A (c q)) := by
  have hg := isPinnedSkeinInvariant_mk (o := o) (p := p) (R := R) (A := A)
  have hpin : ∀ L' : FramedLink J M, L'.IsPinned p univ ∅ := fun L' => by
    simp [FramedLink.IsPinned]
  have hflat : ∀ L' : FramedLink J M, L'.IsFlatOutside p s univ := fun L' y _ h =>
    absurd trivial h
  refine Submodule.span_le.2 ?_
    (hg.mem_span_of_isRegularShadow hF hps isOpen_univ (hpin L) (hflat L) hr)
  rintro _ ⟨L₁, ⟨-, -, hr₁, h0⟩, rfl⟩
  obtain ⟨L₂, hs, hr₂, -, hsec⟩ :=
    FramedLink.exists_isPinnedStep_section hps isOpen_univ (hflat L₁) hr₁ h0
  rw [SetLike.mem_coe, mk_eq_mk_of_isIsotopic hs.isIsotopic]
  refine Submodule.span_le.2 ?_
    (hg.mem_span_of_subset_section hF hps isOpen_univ (hpin L₂) hsec hr₂)
  rintro _ ⟨L₃, ⟨-, hr₃, hsec₃, hd⟩, rfl⟩
  exact mk_mem_span_of_subset_section hF hps hc L₃ hsec₃ hr₃.immersed
    fun i f hf => hd i f hf (subset_univ _)

/-- **Spanning.** The framed lifts of simple diagrams, one for each multicurve, span the skein
module of an interval bundle. -/
theorem span_framedLifts_eq_top :
    Submodule.span R (range fun q => mk o R A (c q)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  induction x using SkeinModule.induction_on with
  | h0 => exact zero_mem _
  | hmk r L =>
    obtain ⟨L', hiso, hr⟩ := FramedLink.exists_isIsotopic_isRegularShadow hF hps o L
    rw [mk_eq_mk_of_isIsotopic hiso]
    exact Submodule.smul_mem _ r (mk_mem_span_of_isRegularShadow hF hps hc L' hr)
  | hadd x y hx hy => exact add_mem hx hy

end Canon.SkeinModule
