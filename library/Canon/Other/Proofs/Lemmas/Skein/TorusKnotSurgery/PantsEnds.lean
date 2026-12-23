import Canon.Other.Proofs.Lemmas.KnotPolynomial.ExteriorPairing.CoreExterior
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.PunctureRotation
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.SectionLoops
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.TubeEnds

/-!
# Finiteness from three tubes with the product of the circle and a pair of pants between them

Let the product of the circle and the plane without two points be embedded off the cores of three
tubes, with the three ends linear on the angles. The relation of the twice-punctured disc, pushed
off the thin tubes, reduces large powers of each core. So if the products of powers of the cores
span and the sum of the slopes of the ends is not zero, finitely many of them span.

## Main definitions

* `Canon.Skein.IsPantsEnds`

## Main results

* `Canon.Skein.IsPantsEnds.finite`
-/

noncomputable section

open Real Set Function Filter Polynomial
open Canon.SolidTorus (coverPoint radialShift pushMap coreComplement shearedCurve tube)
open Canon.Skein.PantsCircle
open scoped Topology ContDiff Manifold

namespace Canon.Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The product of the circle and the plane without two points, embedded off the cores of three
tubes with an end in each. -/
structure IsPantsEnds (o : ManifoldOrientation I M) (τ : Fin 3 → Circle × ℂ → M)
    (F : Circle × ℂ → M) (α β γ δ : Fin 3 → ℤ) : Prop where
  triple : IsDisjointTriple SolidTorus.orientation o τ
  smooth : ∀ x ∈ ambient, ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ F x
  injOn : InjOn F (ambient : Set (Circle × ℂ))
  oriented : ∀ x ∈ ambient, PreservesOrientationAt SolidTorus.orientation o F x
  offCores : ∀ x ∈ ambient, ∀ i, F x ∈ coreComplement (τ i)
  ends : ∀ k, IsTubeEnd (τ k) F (punctureChart k) (α k) (β k) (γ k) (δ k)

/-- The push off the three thin tubes. -/
def pushAll (τ : Fin 3 → Circle × ℂ → M) : M → M :=
  pushMap (τ 2) ∘ pushMap (τ 1) ∘ pushMap (τ 0)

namespace IsPantsEnds

variable {o : ManifoldOrientation I M} {τ : Fin 3 → Circle × ℂ → M} {F : Circle × ℂ → M}
  {α β γ δ : Fin 3 → ℤ}

omit [I.Boundaryless] [T2Space M] in
/-- A push of one tube fixes the other tubes. -/
lemma pushMap_apply_of_ne (h : IsDisjointTriple SolidTorus.orientation o τ) {i j : Fin 3}
    (hij : i ≠ j) (p : Circle × ℂ) : pushMap (τ i) (τ j p) = τ j p := by
  rw [pushMap, if_neg]
  exact fun hp => disjoint_left.1 (h.disjoint hij) hp ⟨p, rfl⟩

omit [I.Boundaryless] in
/-- A push keeps the complement of the cores and the closed thin tubes that a point avoids. -/
lemma pushMap_step (h : IsDisjointTriple SolidTorus.orientation o τ) (i : Fin 3) {x : M}
    (hx : ∀ j, x ∈ coreComplement (τ j)) :
    (∀ j, pushMap (τ i) x ∈ coreComplement (τ j)) ∧
      pushMap (τ i) x ∉ closure (range (τ i ∘ tube)) ∧
      ∀ j, x ∉ closure (range (τ j ∘ tube)) →
        pushMap (τ i) x ∉ closure (range (τ j ∘ tube)) := by
  have hc := (h.smooth i).continuous
  have hout : pushMap (τ i) x ∉ closure (range (τ i ∘ tube)) := fun hm =>
    SolidTorus.pushMap_mem_outside (h.smooth i) (h.injective i) (hx i) hm
  rcases SolidTorus.pushMap_cases (h.smooth i) (h.injective i) (hx i) with ⟨-, e⟩ | ⟨p, hp, -, e⟩
  · exact ⟨fun j => e.symm ▸ hx j, hout, fun j hj => e.symm ▸ hj⟩
  have hne := SolidTorus.radialShift_snd_ne_zero SolidTorus.isRadialProfile_push hp
  have hq : ∀ j, j ≠ i → τ i (radialShift Torus.push p) ∉ range (τ j) := fun j hj hm =>
    disjoint_left.1 (h.disjoint hj) hm ⟨_, rfl⟩
  refine ⟨fun j => ?_, hout, fun j _ => ?_⟩
  · rw [e]
    rcases eq_or_ne j i with rfl | hj
    · exact SolidTorus.apply_mem_coreComplement hc (h.injective j) hne
    · exact (SolidTorus.mem_coreComplement (h.smooth j).continuous).2 fun ⟨z, hz⟩ =>
        hq j hj ⟨_, hz⟩
  · rcases eq_or_ne j i with rfl | hj
    · exact hout
    · rw [e]
      intro hm
      obtain ⟨q, -, hq'⟩ := KnotPolynomial.closure_range_comp_tube_subset (h.smooth j).continuous hm
      exact hq j hj ⟨q, hq'⟩

omit [I.Boundaryless] in
/-- The push of all three tubes leaves the closed thin tubes. -/
lemma pushAll_notMem (h : IsDisjointTriple SolidTorus.orientation o τ) {x : M}
    (hx : ∀ j, x ∈ coreComplement (τ j)) : pushAll τ x ∈ ThreeTubes.middle τ := by
  obtain ⟨a0, b0, -⟩ := pushMap_step h 0 hx
  obtain ⟨a1, b1, c1⟩ := pushMap_step h 1 a0
  obtain ⟨-, b2, c2⟩ := pushMap_step h 2 a1
  intro hm
  obtain ⟨j, hj⟩ := mem_iUnion.1 hm
  fin_cases j
  exacts [c2 0 (c1 0 b0) hj, c2 1 b1 hj, b2 hj]

omit [I.Boundaryless] [T2Space M] in
/-- The push of all three tubes on a tube. -/
lemma pushAll_apply (h : IsDisjointTriple SolidTorus.orientation o τ) (i : Fin 3)
    (p : Circle × ℂ) : pushAll τ (τ i p) = τ i (radialShift Torus.push p) := by
  fin_cases i <;>
    simp [pushAll, SolidTorus.pushMap_apply (h.injective _), pushMap_apply_of_ne h]

/-- Off the cores the push of all three tubes is smooth, preserves the orientation and is
injective. -/
lemma pushAll_spec (h : IsDisjointTriple SolidTorus.orientation o τ) :
    (∀ x, (∀ j, x ∈ coreComplement (τ j)) →
      ContMDiffAt I I ∞ (pushAll τ) x ∧ PreservesOrientationAt o o (pushAll τ) x) ∧
      InjOn (pushAll τ) {x | ∀ j, x ∈ coreComplement (τ j)} := by
  have hp := fun i x hx => SolidTorus.contMDiffAt_pushMap_and_preservesOrientationAt (h.smooth i)
    (h.injective i) (h.oriented i) (x := x) hx
  refine ⟨fun x hx => ?_, fun x hx y hy e => ?_⟩
  · obtain ⟨a0, -, -⟩ := pushMap_step h 0 hx
    obtain ⟨a1, -, -⟩ := pushMap_step h 1 a0
    obtain ⟨s0, o0⟩ := hp 0 x (hx 0)
    obtain ⟨s1, o1⟩ := hp 1 _ (a0 1)
    obtain ⟨s2, o2⟩ := hp 2 _ (a1 2)
    have o01 := o1.comp o0 (s1.mdifferentiableAt (by simp)) (s0.mdifferentiableAt (by simp))
    have s01 := s1.comp x s0
    exact ⟨s2.comp x s01, PreservesOrientationAt.comp (f := pushMap (τ 1) ∘ pushMap (τ 0)) o2 o01
      (s2.mdifferentiableAt (by simp)) (s01.mdifferentiableAt (by simp))⟩
  · obtain ⟨x0, -, -⟩ := pushMap_step h 0 hx
    obtain ⟨y0, -, -⟩ := pushMap_step h 0 hy
    obtain ⟨x1, -, -⟩ := pushMap_step h 1 x0
    obtain ⟨y1, -, -⟩ := pushMap_step h 1 y0
    have inj := fun i => SolidTorus.pushMap_injOn (h.smooth i) (h.injective i)
    exact inj 0 (hx 0) (hy 0) (inj 1 (x0 1) (y0 1) (inj 2 (x1 2) (y1 2) e))

variable (h : IsPantsEnds o τ F α β γ δ)

/-- The product over the plane without the punctures, pushed off the thin tubes. -/
def pushedEnds (x : ambient) : ThreeTubes.middle τ :=
  ⟨pushAll τ (F x), pushAll_notMem h.triple (h.offCores x x.2)⟩

/-- The pushed product is smooth. -/
lemma contMDiff_pushedEnds : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ h.pushedEnds :=
  (ContMDiff.subtypeVal_comp_iff _ _).1 fun x =>
    (((pushAll_spec h.triple).1 _ (h.offCores x x.2)).1.comp x.1 (h.smooth x x.2)).comp x
      (contMDiff_subtype_val x)

/-- The pushed product is injective. -/
lemma pushedEnds_injective : Injective h.pushedEnds := fun x y e =>
  Subtype.ext (h.injOn x.2 y.2 ((pushAll_spec h.triple).2 (h.offCores x x.2) (h.offCores y y.2)
    (congrArg Subtype.val e)))

/-- The pushed product preserves the orientation. -/
lemma isOrientationPreserving_pushedEnds :
    IsOrientationPreserving ambientOrientation (o.restrict (ThreeTubes.middle τ)) h.pushedEnds :=
  IsOrientationPreserving.codRestrict (f := fun x : ambient => pushAll τ (F x))
    (fun x => (((pushAll_spec h.triple).1 _ (h.offCores x x.2)).1.comp x.1 (h.smooth x x.2)).comp x
      (contMDiff_subtype_val x))
    (fun x => by
      obtain ⟨hs, ho⟩ := (pushAll_spec h.triple).1 _ (h.offCores x x.2)
      have hF := h.smooth x x.2
      exact (ho.comp (h.oriented x x.2) (hs.mdifferentiableAt (by simp))
        (hF.mdifferentiableAt (by simp))).comp
        (SolidTorus.orientation.isOrientationPreserving_restrict ambient x)
        ((hs.comp x.1 hF).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))) _ _

omit [I.Boundaryless] [T2Space M] in
/-- A winding loop gives a knot outside the closed tube. -/
lemma exists_outerKnot {a c : ℤ} {V : ℤ × ℤ} {Θ P Ψ : ℝ → ℝ}
    (hl : IsWindingLoop a c V Θ P Ψ) :
    ∃ L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid,
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val '' L.support =
        range fun t => coverPoint (loopPoint Θ P Ψ t) (loopFraming a c P Ψ 1 0 t) := by
  have hb := (hl.isCoverLink (c := 1) (κ := 0) (.inl one_ne_zero)).isFramedLinkBand
  obtain ⟨L, hL⟩ := FramedLink.exists_map_eq_of_image_subset contMDiff_subtype_val
    Subtype.val_injective
    (ManifoldOrientation.bijective_differential_val (I := (𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid)
    ⟨1, _, hb⟩ fun x hx => by
      obtain ⟨_, hv, rfl⟩ := hx
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hv |>.imp fun i h => mem_range.1 h
      refine ⟨⟨_, ?_⟩, rfl⟩
      show 1 < ‖Complex.exp _‖
      rw [Complex.norm_exp, Real.one_lt_exp_iff]
      simpa using hl.log_pos t
  have hs := congrArg FramedLink.support hL
  rw [FramedLink.support_map] at hs
  exact ⟨L, hs.trans (by simp only [FramedLink.support]; exact Torus.iUnion_fin_one _)⟩

/-- The union of three collars is the class of any link with the union of their images. -/
lemma collarUnion_mk (R : Type*) [CommRing R] (A : Rˣ)
    (ht : IsDisjointTriple SolidTorus.orientation o τ)
    {L₀ L₁ L₂ : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid}
    {X : FramedLink I (ThreeTubes.middle τ)}
    (hX : tangentMap I I (Subtype.val : ThreeTubes.middle τ → M) '' X.support =
      ⋃ i, tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ i) ''
        (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val ''
          (![L₀, L₁, L₂] i).support)) :
    ThreeTubes.collarUnion R A ht (SkeinModule.mk _ R A L₀) (SkeinModule.mk _ R A L₁)
      (SkeinModule.mk _ R A L₂) = SkeinModule.mk _ R A X := by
  have hd := ManifoldOrientation.bijective_differential_val (I := I) (ThreeTubes.middle τ)
  refine (ThreeTubes.isDisjointTriple_outerPiece ht).tripleUnion_mk
    ((injective_tangentMap Subtype.val_injective fun p => (hd p).injective).image_injective
      (hX.trans ?_))
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  simp only [image_image]
  refine image_congr' fun v => ?_
  rw [← tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (((ThreeTubes.isDisjointTriple_outerPiece ht).smooth i).mdifferentiableAt (by simp)),
    ← tangentMap_comp_at v ((ht.smooth i).mdifferentiableAt (by simp))
      ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
  rfl

include h in
/-- Small circles about a puncture go to winding loops in the collar of its tube. -/
lemma exists_radius (R : Type*) [CommRing R] (A : Rˣ) (k : Fin 3) :
    ∃ ε, ε ∈ Ioc 0 (punctureRadius k) ∧
    ∀ (e : ℤ × ℤ) (a : ℝ), ∃ L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid,
      (SkeinModule.mk outerOrientation R A L =
        outerShellMap R A (shearedCurve A 0
          (α k * punctureTurns e k + β k, γ k * punctureTurns e k + δ k))) ∧
      tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (τ k) ''
          (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Subtype.val '' L.support) =
        range fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (pushAll τ ∘ F)
          (coverPoint (punctureLoop e k a ε t) (2 * π, 0)) := by
  have hR : 0 < punctureRadius k := by fin_cases k <;> norm_num [punctureRadius]
  have hG := (h.ends k).push (P := pushAll τ) fun p _ => pushAll_apply h.triple k p
  have hev : ∀ᶠ w in 𝓝[≠] (0 : ℂ), ∀ u : Circle,
      ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℂ)) I ∞ (pushAll τ ∘ F) (u, punctureChart k w) ∧
        (pushAll τ ∘ F) (u, punctureChart k w) ∉ closure (range (τ k ∘ tube)) := by
    filter_upwards [nhdsWithin_le_nhds (Metric.closedBall_mem_nhds (0 : ℂ) hR),
      self_mem_nhdsWithin] with w hw h0 u
    have hm : (u, punctureChart k w) ∈ ambient :=
      punctureChart_ne h0 (mem_closedBall_zero_iff.1 hw)
    exact ⟨((pushAll_spec h.triple).1 _ (h.offCores _ hm)).1.comp _ (h.smooth _ hm),
      fun hc => pushAll_notMem h.triple (h.offCores _ hm) (mem_iUnion.2 ⟨k, hc⟩)⟩
  obtain ⟨ε, hε, hεr⟩ := ((hG.exists_isWindingLoop (h.triple.smooth k) hev).and
    (Filter.eventually_of_mem (Ioc_mem_nhdsGT hR) fun _ hx => hx)).exists
  refine ⟨ε, hεr, fun e a => ?_⟩
  obtain ⟨Θ, P, Ψ, hl, htan⟩ := hε (fun t => (punctureLoop e k a ε t).1) (punctureTurns e k)
    (contDiff_fst.comp (contDiff_iff_contDiffAt.2 fun t =>
      (contDiffAt_punctureLoop e k a (p := (ε, t)) hεr).comp t
        (contDiffAt_const.prodMk contDiffAt_id)))
    fun t => by simp only [punctureLoop, circleAt_add_one]; ring
  obtain ⟨L, hL⟩ := exists_outerKnot hl
  refine ⟨L, hl.mk_eq_outerMap hL R A, ?_⟩
  rw [hL, ← range_comp]
  exact congrArg range (funext fun t => (htan t).symm)

include h in
/-- The image of the skein of a link of small circles in the part outside the thin tubes. -/
lemma image_support_map_pushedEnds {m : ℕ} {Φ : Fin m → ℝ → TangentBundle ((𝓡 1).prod 𝓘(ℝ, ℂ))
    (Circle × ℂ)} {W : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) ambient}
    (hW : tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Subtype.val : ambient → Circle × ℂ) '' W.support = ⋃ i, range (Φ i)) :
    tangentMap I I (Subtype.val : ThreeTubes.middle τ → M) ''
        (W.map h.contMDiff_pushedEnds h.pushedEnds_injective
          h.isOrientationPreserving_pushedEnds.injective_mfderiv).support =
      ⋃ i, range fun t => tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (pushAll τ ∘ F) (Φ i t) := by
  rw [FramedLink.support_map, image_image]
  trans tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) I (pushAll τ ∘ F) ''
    (tangentMap ((𝓡 1).prod 𝓘(ℝ, ℂ)) ((𝓡 1).prod 𝓘(ℝ, ℂ))
      (Subtype.val : ambient → Circle × ℂ) '' W.support)
  · rw [image_image]
    refine image_congr' fun v => ?_
    rw [← tangentMap_comp_at v ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
      (h.contMDiff_pushedEnds.mdifferentiableAt (by simp)),
      ← tangentMap_comp_at v ((((pushAll_spec h.triple).1 _ (h.offCores _ v.proj.2)).1.comp _
        (h.smooth _ v.proj.2)).mdifferentiableAt (by simp))
        ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))]
    rfl
  · rw [hW, image_iUnion]
    simp only [← range_comp]
    rfl

omit [I.Boundaryless] [T2Space M] in
include h in
/-- The three ends cyclically shifted are those of the rotated map. -/
lemma rotate : IsPantsEnds o (fun i => τ (i + 1)) (F ∘ PantsCircle.rotate) (fun i => α (i + 1))
    (fun i => β (i + 1)) (fun i => γ (i + 1)) fun i => δ (i + 1) where
  triple :=
    ⟨fun i => h.triple.smooth _, fun i => h.triple.injective _, fun i => h.triple.oriented _,
      fun i j hij => h.triple.disjoint fun e => hij (add_right_cancel e)⟩
  smooth x hx := (h.smooth _ (rotate_mem_ambient hx)).comp x
    (contMDiffAt_rotate_and_preservesOrientationAt hx).1
  injOn _ hx _ hy e := rotate_injOn hx hy
    (h.injOn (rotate_mem_ambient hx) (rotate_mem_ambient hy) e)
  oriented x hx := (h.oriented _ (rotate_mem_ambient hx)).comp
    (contMDiffAt_rotate_and_preservesOrientationAt hx).2
    ((h.smooth _ (rotate_mem_ambient hx)).mdifferentiableAt (by simp))
    ((contMDiffAt_rotate_and_preservesOrientationAt hx).1.mdifferentiableAt (by simp))
  offCores x hx i := h.offCores _ (rotate_mem_ambient hx) _
  ends k := by
    obtain ⟨h0, hs, hdet⟩ := rotateChart_spec k
    exact (h.ends (k + 1)).comp hs h0 hdet ((eventually_punctureChart_rotate k).mono
      fun w hw u => congrArg (fun z => F (u, z)) hw)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space M] [IsManifold I ∞ M] in
/-- The class of the empty skein outside the closed tube. -/
lemma exists_outerEmpty (R : Type*) [CommRing R] (A : Rˣ) :
    ∃ L : FramedLink ((𝓡 1).prod 𝓘(ℝ, ℂ)) outerSolid, L.support = ∅ ∧
      outerShellMap R A 1 = SkeinModule.mk outerOrientation R A L := by
  refine ⟨_, ?_, (congrArg (outerShellMap R A) (SkeinAlgebra.one_eq_mk Torus.orientation R A)).trans
    (SkeinModule.map_mk contMDiff_outerShell outerShell_injective
      isOrientationPreserving_outerShell _)⟩
  simp [FramedLink.support, FramedLink.emptyLink]
  exact fun i => i.elim0

variable (R : Type*) [CommRing R] (A : Rˣ)

/-- A skein of the product over the disc as one outside the thin tubes. -/
def pushedHom : SkeinModule PantsCircle.orientation R A →ₗ[R]
    SkeinModule (o.restrict (ThreeTubes.middle τ)) R A :=
  (SkeinModule.map R A h.contMDiff_pushedEnds h.pushedEnds_injective
    h.isOrientationPreserving_pushedEnds).comp
    (SkeinModule.map R A contMDiff_toAmbient toAmbient_injective isOrientationPreserving_toAmbient)

/-- The inner loops of a section go to curves in the first two collars. -/
lemma pushedHom_inner (e : ℤ × ℤ) :
    h.pushedHom R A (PantsCircle.sectionHom R A e
        (SkeinAlgebra.mk _ R A TwicePuncturedDisc.loopLeft.flatLift *
          SkeinAlgebra.mk _ R A TwicePuncturedDisc.loopRight.flatLift)) =
      ThreeTubes.collarUnion R A h.triple
        (outerShellMap R A (shearedCurve A 0 (α 0 * e.1 + β 0, γ 0 * e.1 + δ 0)))
        (outerShellMap R A (shearedCurve A 0 (α 1 * e.2 + β 1, γ 1 * e.2 + δ 1)))
        (outerShellMap R A 1) := by
  choose ε hε hL using exists_radius h R A
  obtain ⟨one₀, hzero, hone⟩ := exists_outerEmpty R A
  obtain ⟨W, hW, eW⟩ := exists_sectionHom_inner R A e (ε := fun i => ε (![0, 1] i))
    fun i => hε _
  obtain ⟨L₀, e₀, s₀⟩ := hL 0 e (2 * π * (3 / 4))
  obtain ⟨L₁, e₁, s₁⟩ := hL 1 e (2 * π * (1 / 4))
  rw [pushedHom, LinearMap.comp_apply, eW, hone]
  erw [SkeinModule.map_mk]
  rw [show (α 0 * e.1 + β 0, γ 0 * e.1 + δ 0) =
      (α 0 * punctureTurns e 0 + β 0, γ 0 * punctureTurns e 0 + δ 0) from rfl,
    show (α 1 * e.2 + β 1, γ 1 * e.2 + δ 1) =
      (α 1 * punctureTurns e 1 + β 1, γ 1 * punctureTurns e 1 + δ 1) from rfl, ← e₀, ← e₁]
  refine (collarUnion_mk R A h.triple ?_).symm
  rw [image_support_map_pushedEnds h hW]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, hzero, image_empty,
    mem_empty_iff_false, or_false, s₀, s₁, Fin.succ_zero_eq_one]

/-- The outer loop of a section goes to a curve in the third collar. -/
lemma pushedHom_outer (e : ℤ × ℤ) :
    h.pushedHom R A (PantsCircle.sectionHom R A e
        (SkeinAlgebra.mk _ R A TwicePuncturedDisc.loopOuter.flatLift)) =
      ThreeTubes.collarUnion R A h.triple (outerShellMap R A 1) (outerShellMap R A 1)
        (outerShellMap R A (shearedCurve A 0
          (α 2 * -(e.1 + e.2) + β 2, γ 2 * -(e.1 + e.2) + δ 2))) := by
  choose ε hε hL using exists_radius h R A
  obtain ⟨one₀, hzero, hone⟩ := exists_outerEmpty R A
  obtain ⟨W, hW, eW⟩ := exists_sectionHom_outer R A e (ε := fun _ => ε 2) fun _ => hε _
  obtain ⟨L₂, e₂, s₂⟩ := hL 2 e π
  rw [pushedHom, LinearMap.comp_apply, eW, hone]
  erw [SkeinModule.map_mk]
  rw [show (α 2 * -(e.1 + e.2) + β 2, γ 2 * -(e.1 + e.2) + δ 2) =
      (α 2 * punctureTurns e 2 + β 2, γ 2 * punctureTurns e 2 + δ 2) from rfl, ← e₂]
  refine (collarUnion_mk R A h.triple ?_).symm
  rw [image_support_map_pushedEnds h hW]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ, hzero, image_empty,
    mem_empty_iff_false, or_false, false_or, s₂, Fin.succ_one_eq_two, Fin.succ_zero_eq_one]

include h in
/-- Large exponents of the third core reduce. -/
theorem exists_forall_le_mem_below {w : Fin 3 → ℕ} {P : ℕ} (hP : 0 < P)
    (hα : ∀ i, α i ≠ 0) (hw : ∀ i, (α i).natAbs * w i = P)
    (he : ∑ i, (α i).sign * β i * w i ≠ 0) :
    ∃ G, ∀ r : Fin 3 → ℕ, G ≤ r 2 →
      WeightReduction.monomialValue (ThreeTubes.coreProduct R A h.triple) r ∈
        WeightReduction.below (ThreeTubes.coreProduct R A h.triple) w
          (WeightReduction.weight w r) := by
  refine ThreeTubes.exists_forall_le_mem_below R A h.triple (h.pushedHom R A)
    (fun k a => (α k * a + β k, γ k * a + δ k)) (h.pushedHom_inner R A) (h.pushedHom_outer R A)
    (s := fun i => (α i).natAbs) (t := fun i => -((α i).sign * β i)) (fun i a => ?_) hP hw ?_
  · rw [show ((α i).natAbs : ℤ) * a - -((α i).sign * β i) = (α i).sign * (α i * a + β i) by
      rw [mul_add, ← mul_assoc, Int.sign_mul_self_eq_natAbs]; ring, Int.natAbs_mul,
      Int.natAbs_sign_of_ne_zero (hα i), one_mul]
  · simpa [Finset.sum_neg_distrib] using he

/-- The products of polynomials in the cores, cyclically shifted. -/
lemma coreProduct_rotate {τ' : Fin 3 → Circle × ℂ → M}
    (ht : IsDisjointTriple SolidTorus.orientation o τ)
    (ht' : IsDisjointTriple SolidTorus.orientation o τ') (hτ' : ∀ i, τ' i = τ (i + 1))
    (f g k : R[X]) :
    ThreeTubes.coreProduct R A ht' g k f = ThreeTubes.coreProduct R A ht f g k := by
  simp only [ThreeTubes.coreProduct, LinearMap.compr₂_apply, LinearMap.compl₁₂_apply,
    LinearMap.lcomp_apply', LinearMap.comp_apply]
  generalize coreSkeinOf R A f = x, coreSkeinOf R A g = y, coreSkeinOf R A k = z
  induction x using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk a L₀ =>
  induction y using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk b L₁ =>
  induction z using SkeinModule.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
  | hmk c L₂ =>
  obtain ⟨L, hL, e⟩ := ht.exists_tripleUnion_mk (R := R) (A := A) ![L₀, L₁, L₂]
  simp only [Matrix.cons_val] at e
  simp only [map_smul, LinearMap.smul_apply, e]
  rw [ht'.tripleUnion_mk (L := L) ?_]
  · simp only [smul_smul]
    congr 1
    ring
  rw [hL]
  ext x
  simp only [mem_iUnion, Fin.exists_fin_succ, Fin.exists_fin_zero, hτ']
  simp
  exact or_comm.trans or_assoc

/-- A reduction for permuted products of powers is one for the products. -/
lemma transfer_below {S : Type*} [AddCommGroup S] [Module R S] (σ : Equiv.Perm (Fin 3))
    {Ψ Ψ' : R[X] →ₗ[R] R[X] →ₗ[R] R[X] →ₗ[R] S} {w : Fin 3 → ℕ}
    (hv : ∀ r, WeightReduction.monomialValue Ψ' (r ∘ σ) = WeightReduction.monomialValue Ψ r)
    (hwt : ∀ r, WeightReduction.weight (w ∘ σ) (r ∘ σ) = WeightReduction.weight w r) {G : ℕ}
    (hG : ∀ r : Fin 3 → ℕ, G ≤ r 2 → WeightReduction.monomialValue Ψ' r ∈
      WeightReduction.below Ψ' (w ∘ σ) (WeightReduction.weight (w ∘ σ) r))
    {r : Fin 3 → ℕ} (hr : G ≤ r (σ 2)) :
    WeightReduction.monomialValue Ψ r ∈
      WeightReduction.below Ψ w (WeightReduction.weight w r) := by
  have := hG (r ∘ σ) hr
  rw [hv, hwt] at this
  refine Submodule.span_le.2 ?_ this
  rintro _ ⟨r', hr', rfl⟩
  have e : r' = (r' ∘ σ.symm) ∘ σ := funext fun j => by simp
  rw [e, hv]
  rw [mem_ofPred_eq, e, hwt] at hr'
  exact Submodule.subset_span ⟨_, hr', rfl⟩

include h in
/-- If the sum of the slopes of the ends is not zero and the products of powers of the cores span,
the skein module is finite. -/
theorem finite (hα : ∀ i, α i ≠ 0)
    (he : β 0 * (α 1 * α 2) + β 1 * (α 2 * α 0) + β 2 * (α 0 * α 1) ≠ 0)
    (hspan : Submodule.span R
      (range (WeightReduction.monomialValue (ThreeTubes.coreProduct R A h.triple))) = ⊤) :
    Module.Finite R (SkeinModule o R A) := by
  set w : Fin 3 → ℕ := fun i => (α (i + 1)).natAbs * (α (i + 2)).natAbs with hw
  have hwα : ∀ i, (α i).natAbs * w i = (α 0).natAbs * (α 1).natAbs * (α 2).natAbs := fun i => by
    fin_cases i <;> simp [hw] <;> ring
  have hP : 0 < (α 0).natAbs * (α 1).natAbs * (α 2).natAbs := by
    simp [Nat.pos_iff_ne_zero, hα]
  have hsum : ∑ i, (α i).sign * β i * w i ≠ 0 := fun e => he <| by
    simp only [hw, Fin.sum_univ_three, Nat.cast_mul, Fin.isValue, Fin.reduceAdd,
      ← Int.sign_mul_self_eq_natAbs] at e
    have hs : ∀ i, (α i).sign ≠ 0 := fun i e => hα i (Int.sign_eq_zero_iff_zero.1 e)
    refine (mul_eq_zero.1 ?_).resolve_left (mul_ne_zero (mul_ne_zero (hs 0) (hs 1)) (hs 2))
    linear_combination e
  refine WeightReduction.finite_of_forall_exists (w := w) hspan fun i => ?_
  have h₁ := h.rotate
  have h₂ := h₁.rotate
  have hc₁ := coreProduct_rotate R A h.triple h₁.triple fun _ => rfl
  have hc₂ := coreProduct_rotate R A h₁.triple h₂.triple fun _ => rfl
  fin_cases i
  · obtain ⟨G, hG⟩ := exists_forall_le_mem_below h₁ R A hP (fun j => hα _) (fun j => hwα _)
      (fun e => hsum (by simp [Fin.sum_univ_three] at e ⊢; linear_combination e))
    exact ⟨G, fun r hr => transfer_below R (w := w) (Equiv.addRight 1) (fun r => hc₁ _ _ _)
      (fun r => by simp [WeightReduction.weight]; ring) hG hr⟩
  · obtain ⟨G, hG⟩ := exists_forall_le_mem_below h₂ R A hP (fun j => hα _) (fun j => hwα _)
      (fun e => hsum (by simp [Fin.sum_univ_three] at e ⊢; linear_combination e))
    exact ⟨G, fun r hr => transfer_below R (w := w) ((Equiv.addRight 1).trans (Equiv.addRight 1))
      (fun r => (hc₂ _ _ _).trans (hc₁ _ _ _))
      (fun r => by simp [WeightReduction.weight]; ring) hG hr⟩
  · exact exists_forall_le_mem_below h R A hP hα hwα hsum

end IsPantsEnds

end Canon.Skein

end
