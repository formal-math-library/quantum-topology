/-
The tube of the loop through two halves of a handle and the lines beside it.
-/
import Canon.Bridge.Proofs.Bordism.OfOther
import Canon.Bridge.Proofs.Bordism.SurgeryGluing
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BordismSurgeryExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedUnknotZero
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Rod
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Span.Loop
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The tube of the loop and the lines of the circles which stay

In a handle space read backwards and followed by the same handle space the loop through the two
arcs has a tube, framed by `-i`, and each circle which stays has a line through both halves, off
the tube.  Surgery along the tube, turned over if this is needed for the orientation, is again a
bordism of the glued surface with itself.

## Main definitions

* `BordismPresentation.ModularFunctor.loopTube`: the tube of the loop.
* `BordismPresentation.ModularFunctor.keepLine`, `keepFigure`: the lines and their ribbons.

## Main results

* `BordismPresentation.ModularFunctor.IsHandleMap.exists_loopSurgery`.
* `BordismPresentation.ModularFunctor.IsHandleMap.regular_keepLine`.
* `BordismPresentation.ModularFunctor.IsHandleMap.keepLine_ne_loopLine`.
-/

open scoped Manifold ContDiff Topology
open BordismB BordismB.ParametrizedSurface Metric Set Filter Function Manifold
open Canon.Link (tubeCover)

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {S T : ParametrizedSurface} {a b : S.index} {G : Gluing S a b T} {X : SmoothModel S}
  {Y : SmoothModel T} {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
  {j₁ : (BordismB.reverse B).carrier → Z.carrier} {j₂ : B.carrier → Z.carrier}
  {q : X.surface.carrier × ℝ → B.carrier}

/-- The place in loop coordinates of a point of the universal cover of the tube: the plane is
squeezed into the disc of radius `1/8` and its first direction goes to `-i`. -/
def loopPlace : PartialDiffeomorph 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℂ × ℝ) (ℝ × ℂ) (ℂ × ℝ) ∞ where
  toFun p := (-Complex.I * OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) p.2, 4 * p.1)
  invFun p := (p.2 / 4, (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)).symm (Complex.I * p.1))
  source := univ
  target := ball (0 : ℂ) (1 / 8) ×ˢ univ
  map_source' p _ := ⟨by
    rw [mem_ball_zero_iff, norm_mul, norm_neg, Complex.norm_I, one_mul, ← mem_ball_zero_iff,
      ← OpenPartialHomeomorph.univBall_target (0 : ℂ) (show (0 : ℝ) < 1 / 8 by norm_num)]
    exact OpenPartialHomeomorph.map_source _
      (by simp [OpenPartialHomeomorph.univBall_source]), trivial⟩
  map_target' _ _ := trivial
  left_inv' p _ := by
    refine Prod.ext (by show 4 * p.1 / 4 = p.1; ring) ?_
    show (OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)).symm
      (Complex.I * (-Complex.I * OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) p.2)) = p.2
    rw [← mul_assoc, mul_neg, Complex.I_mul_I, neg_neg, one_mul]
    exact OpenPartialHomeomorph.left_inv _ (by simp [OpenPartialHomeomorph.univBall_source])
  right_inv' p hp := by
    refine Prod.ext ?_ (by show 4 * (p.2 / 4) = p.2; ring)
    show -Complex.I * OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)
      ((OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8)).symm (Complex.I * p.1)) = p.1
    rw [OpenPartialHomeomorph.right_inv _ (by
        rw [OpenPartialHomeomorph.univBall_target _ (show (0 : ℝ) < 1 / 8 by norm_num),
          mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul]
        exact mem_ball_zero_iff.1 hp.1),
      ← mul_assoc, neg_mul, Complex.I_mul_I, neg_neg, one_mul]
  open_source := isOpen_univ
  open_target := isOpen_ball.prod isOpen_univ
  contMDiffOn_toFun := by
    rw [contMDiffOn_iff_contDiffOn]
    exact ((contDiff_const.mul (OpenPartialHomeomorph.contDiff_univBall.comp contDiff_snd)).prodMk
      (contDiff_const.mul contDiff_fst)).contDiffOn
  contMDiffOn_invFun := by
    rw [contMDiffOn_iff_contDiffOn]
    refine ContDiffOn.prodMk (contDiff_snd.div_const _).contDiffOn ?_
    refine OpenPartialHomeomorph.contDiffOn_univBall_symm.comp
      (contDiff_const.mul contDiff_fst).contDiffOn fun p hp => ?_
    show Complex.I * p.1 ∈ ball (0 : ℂ) (1 / 8)
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_I, one_mul]
    exact mem_ball_zero_iff.1 hp.1

/-- The places are in the disc of radius `1/8`. -/
theorem loopPlace_fst_mem (p : ℝ × ℂ) : (loopPlace p).1 ∈ ball (0 : ℂ) (1 / 8) :=
  (loopPlace.map_source' (x := p) (mem_univ _)).1

/-- The axis goes to the axis. -/
theorem loopPlace_zero (s : ℝ) : loopPlace (s, 0) = (0, 4 * s) := by
  refine Prod.ext ?_ rfl
  show -Complex.I * OpenPartialHomeomorph.univBall (0 : ℂ) (1 / 8) 0 = 0
  rw [OpenPartialHomeomorph.univBall_apply_zero, mul_zero]

/-- The tube of the loop, framed by `-i`. -/
def loopTube (X : SmoothModel S) {Y : SmoothModel T} {B : BordismB X.surface Y.surface}
    {Z : BordismB Y.surface Y.surface} (a b : S.index) (q : X.surface.carrier × ℝ → B.carrier)
    (j₁ : (BordismB.reverse B).carrier → Z.carrier) (j₂ : B.carrier → Z.carrier)
    (p : Circle × ℂ) : Z.carrier :=
  loopLine X a b q j₁ j₂ (loopPlace ((p.1 : ℂ).arg / (2 * Real.pi), p.2))

/-- The tube read on its universal cover. -/
theorem loopTube_tubeCover (p : ℝ × ℂ) :
    loopTube X a b q j₁ j₂ (tubeCover p) = loopLine X a b q j₁ j₂ (loopPlace p) := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp (2 * Real.pi * p.1)))
  have e : (Circle.exp (2 * Real.pi * p.1) : ℂ).arg / (2 * Real.pi) = p.1 + n := by
    rw [hn]
    field_simp
  show loopLine X a b q j₁ j₂ ((loopPlace p).1,
    4 * ((Circle.exp (2 * Real.pi * p.1) : ℂ).arg / (2 * Real.pi))) = _
  rw [e, show (4 : ℝ) * (p.1 + n) = 4 * p.1 + n * 4 by ring, loopLine_add_period]
  rfl

/-- The core of the tube is the axis of the loop. -/
theorem coreCircle_loopTube :
    Canon.coreCircle (loopTube X a b q j₁ j₂) =
      range fun h : ℝ => loopLine X a b q j₁ j₂ (0, h) := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    exact ⟨4 * ((c : ℂ).arg / (2 * Real.pi)),
      (congrArg (loopLine X a b q j₁ j₂) (loopPlace_zero _)).symm⟩
  · rintro _ ⟨h, rfl⟩
    refine ⟨Circle.exp (2 * Real.pi * (h / 4)), (loopTube_tubeCover (h / 4, 0)).trans ?_⟩
    rw [loopPlace_zero, mul_div_cancel₀ _ (show (4 : ℝ) ≠ 0 by norm_num)]

/-- The coordinates about the line of a circle which stays, through both halves. -/
def keepLine (X : SmoothModel S) {Y : SmoothModel T} (G : Gluing S a b T)
    {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
    (q : X.surface.carrier × ℝ → B.carrier) (j₁ : (BordismB.reverse B).carrier → Z.carrier)
    (j₂ : B.carrier → Z.carrier) (j : T.index) (p : ℂ × ℝ) : Z.carrier :=
  if p.2 ≤ 0 then j₁ (q (X.disc (G.keep j) p.1, -p.2))
  else j₂ (q (X.disc (G.keep j) p.1, p.2))

/-- The first half of a line. -/
theorem keepLine_of_nonpos (j : T.index) (z : ℂ) {h : ℝ} (hh : h ≤ 0) :
    keepLine X G q j₁ j₂ j (z, h) = j₁ (q (X.disc (G.keep j) z, -h)) :=
  if_pos hh

/-- The ribbons along the lines of the circles which stay, coloured by `l`. -/
def keepFigure {C : Type*} [CategoryTheory.Category C] (X : SmoothModel S)
    {Y : SmoothModel T} (G : Gluing S a b T)
    {B : BordismB X.surface Y.surface} {Z : BordismB Y.surface Y.surface}
    (q : X.surface.carrier × ℝ → B.carrier) (j₁ : (BordismB.reverse B).carrier → Z.carrier)
    (j₂ : B.carrier → Z.carrier) (l : T.index → C) : DGGPR.BordismFigure C Z.carrier :=
  (⋃ j, rod (keepLine X G q j₁ j₂ j) (Ioo (-1) 1) (l j), ∅)

variable (hg : IsGluing (BordismB.reverse B) B Z j₁ j₂) (hq : IsHandleMap G X Y B q (1 / 4))

include hg hq

/-- The second half of a line. -/
theorem IsHandleMap.keepLine_of_nonneg (j : T.index) (z : ℂ) {h : ℝ} (hh : 0 ≤ h) :
    keepLine X G q j₁ j₂ j (z, h) = j₂ (q (X.disc (G.keep j) z, h)) := by
  rcases hh.lt_or_eq with h0 | rfl
  · exact if_neg (not_le.2 h0)
  · rw [keepLine_of_nonpos j z le_rfl, neg_zero, hq.bottom]
    exact apply_inEnd_eq hg _

/-- The lines are regular between the ends. -/
theorem IsHandleMap.regular_keepLine (j : T.index) {p : ℂ × ℝ}
    (hp : p ∈ ball (0 : ℂ) (1 / 4) ×ˢ Ioo (-1 : ℝ) 1) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡∂ (2 + 1)) ∞ (keepLine X G q j₁ j₂ j) p := by
  obtain ⟨z, h⟩ := p
  obtain ⟨hz, hh⟩ := hp
  have hoff : ∀ t ∈ Ioo (0 : ℝ) 1, q (X.disc (G.keep j) z, t) ∉ range B.inEnd := fun t ht =>
    hq.notMem_range_inEnd (p := (X.disc (G.keep j) z, t)) ⟨ht.1, ht.2.le⟩
  rcases lt_trichotomy h 0 with h0 | rfl | h0
  · let d : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℂ × ℝ)⟯ (ℂ × ℝ) :=
      ((ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.neg ℝ)).toDiffeomorph
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier (d.isLocalDiffeomorph (z, h))
        (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
          (hq.regular_keep j (z, -h) ⟨hz, neg_pos.2 h0, by linarith [hh.1]⟩)
          (hg.isLocalDiffeomorphAt_left _ fun hm => by
            obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
            exact hoff (-h) ⟨neg_pos.2 h0, by linarith [hh.1]⟩ ⟨y, hy.symm⟩))) ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Iic_mem_nhds (show (z, h).2 < 0 from h0))] with w hw
    exact (keepLine_of_nonpos j w.1 hw).symm
  · obtain ⟨δ, hδ, hin⟩ := hq.eq_inCollar
    let d : (ℂ × ℝ) ≃ₘ^∞⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)⟯ (ℝ × ℂ) :=
      { toFun := fun p => (p.2, p.1)
        invFun := fun p => (p.2, p.1)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        contMDiff_toFun := (contDiff_snd.contMDiff).prodMk contDiff_fst.contMDiff
        contMDiff_invFun := contMDiff_snd.prodMk_space contMDiff_fst }
    have hsm : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓘(ℝ, ℝ).prod (𝓡 2)) ∞
        (Prod.map id (X.disc (G.keep j))) ((0 : ℝ), z) :=
      ((Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph (0 : ℝ)).prodMap
        (X.smooth (G.keep j) z (ball_subset_ball (by norm_num) hz))
    refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (IsLocalDiffeomorphAt.comp (𝓘(ℝ, ℝ).prod (𝓡 2)) (ℝ × X.surface.carrier)
          (d.isLocalDiffeomorph (z, 0)) hsm)
        (g := bicollar (BordismB.reverse B) B j₁ j₂) (hg.isLocalDiffeomorphAt_bicollar _)) ?_
    filter_upwards [(isOpen_ball.prod (isOpen_Ioo (a := -δ) (b := δ))).mem_nhds
      (show (z, (0 : ℝ)) ∈ _ from ⟨hz, neg_lt_zero.2 hδ, hδ⟩)] with w hw
    rcases lt_or_ge w.2 0 with hn | hn
    · show bicollar (BordismB.reverse B) B j₁ j₂ (w.2, X.disc (G.keep j) w.1) = _
      rw [IsGluing.bicollar_of_nonpos hn.le, keepLine_of_nonpos j w.1 hn.le,
        hin _ w.1 hw.1 (-w.2) ⟨by linarith, by linarith [hw.2.1]⟩]
      rfl
    · show bicollar (BordismB.reverse B) B j₁ j₂ (w.2, X.disc (G.keep j) w.1) = _
      rw [hg.bicollar_of_nonneg hn, hq.keepLine_of_nonneg hg j w.1 hn,
        hin _ w.1 hw.1 w.2 ⟨hn, hw.2.2⟩]
  · refine isLocalDiffeomorphAt_congr_of_eventuallyEq
      (IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
        (hq.regular_keep j (z, h) ⟨hz, h0, hh.2⟩)
        (hg.isLocalDiffeomorphAt_right _ fun hm => by
          obtain ⟨y, hy⟩ := (mem_image_collar_zero_iff _ _).1 hm
          exact hoff h ⟨h0, hh.2⟩ ⟨y, hy.symm⟩)) ?_
    filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
      (Ici_mem_nhds (show 0 < (z, h).2 from h0))] with w hw
    exact (hq.keepLine_of_nonneg hg j w.1 hw).symm

/-- The lines of the circles which stay miss the loop. -/
theorem IsHandleMap.keepLine_ne_loopLine (j : T.index) {z z' : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) (hz' : z' ∈ ball (0 : ℂ) 1) {h : ℝ} (hh : h ∈ Icc (-1 : ℝ) 1)
    (h' : ℝ) : keepLine X G q j₁ j₂ j (z, h) ≠ loopLine X a b q j₁ j₂ (z', h') := by
  obtain ⟨n, s, hs, rfl⟩ : ∃ (n : ℤ) (s : ℝ), s ∈ Ico (0 : ℝ) 4 ∧ h' = s + n * 4 :=
    ⟨toIcoDiv (zero_lt_four (α := ℝ)) 0 h', toIcoMod (zero_lt_four (α := ℝ)) 0 h',
      by simpa using toIcoMod_mem_Ico (zero_lt_four (α := ℝ)) 0 h',
      by rw [← zsmul_eq_mul, toIcoMod_add_toIcoDiv_zsmul]⟩
  rw [loopLine_add_period]
  have hk := ball_subset_closedBall hz
  have hoff : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 2,
      q (X.disc (G.keep j) z, t) ≠ arcMap X a b q (z', u) := fun t ht u hu e => by
    have key : ∀ (i : S.index) (w : ℂ) (t' : ℝ), i = a ∨ i = b → w ∈ closedBall (0 : ℂ) 1 →
        t' ∈ Icc (0 : ℝ) 1 → q (X.disc (G.keep j) z, t) ≠ q (X.disc i w, t') := by
      intro i w t' hi hw ht' e
      have hne : G.keep j ≠ i := by
        rcases hi with rfl | rfl
        exacts [(keep_ne_glued G j).1, (keep_ne_glued G j).2]
      rcases (hq.eq_iff _ ⟨trivial, ht⟩ _ ⟨trivial, ht'⟩).1 e with e | ⟨-, -, e⟩
      · exact hne ((X.disc_eq_iff hk hw).1 (Prod.ext_iff.1 e).1).1
      · exact not_or.2 (keep_ne_glued G j) (CapPair.mem_pair hk e).1
    simp only [arcMap] at e
    split_ifs at e with hu1
    · exact key a z' u (Or.inl rfl) (ball_subset_closedBall hz') ⟨hu.1, hu1⟩ e
    · exact key b _ (2 - u) (Or.inr rfl)
        (ball_subset_closedBall (by simpa [norm_seamReflection] using hz'))
        ⟨by linarith [hu.2], by linarith [not_le.1 hu1]⟩ e
  have hcross : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u ∈ Icc (0 : ℝ) 2,
      j₁ (q (X.disc (G.keep j) z, t)) ≠ j₂ (arcMap X a b q (z', u)) ∧
        j₂ (q (X.disc (G.keep j) z, t)) ≠ j₁ (arcMap X a b q (z', u)) := fun t ht u hu => by
    refine ⟨fun e => ?_, fun e => ?_⟩
    · obtain ⟨x, h1, h2⟩ := (hg.eq_iff _ _).1 e
      exact hoff t ht u hu (h1.trans h2.symm)
    · obtain ⟨x, h1, h2⟩ := (hg.eq_iff _ _).1 e.symm
      exact hoff t ht u hu (h2.trans h1.symm)
  intro e
  rcases le_or_gt h 0 with h0 | h0 <;> rcases le_or_gt s 2 with hs2 | hs2
  · rw [keepLine_of_nonpos j z h0, loopLine_of_mem_second z' ⟨hs.1, hs2⟩] at e
    exact (hcross (-h) ⟨by linarith, by linarith [hh.1]⟩ s ⟨hs.1, hs2⟩).1 e
  · rw [keepLine_of_nonpos j z h0, hq.loopLine_of_mem_first hg z' ⟨hs2.le, hs.2.le⟩] at e
    exact hoff (-h) ⟨by linarith, by linarith [hh.1]⟩ (4 - s) ⟨by linarith [hs.2], by linarith⟩
      (hg.injective_left e)
  · rw [hq.keepLine_of_nonneg hg j z h0.le, loopLine_of_mem_second z' ⟨hs.1, hs2⟩] at e
    exact hoff h ⟨h0.le, hh.2⟩ s ⟨hs.1, hs2⟩ (hg.injective_right e)
  · rw [hq.keepLine_of_nonneg hg j z h0.le,
      hq.loopLine_of_mem_first hg z' ⟨hs2.le, hs.2.le⟩] at e
    exact (hcross h ⟨h0.le, hh.2⟩ (4 - s) ⟨by linarith [hs.2], by linarith⟩).2 e

/-- The tube is a local diffeomorphism. -/
theorem IsHandleMap.isLocalDiffeomorph_loopTube :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡∂ (2 + 1)) ∞ (loopTube X a b q j₁ j₂) := by
  intro c
  obtain ⟨p, rfl⟩ := Canon.Link.surjective_tubeCover c
  refine (Canon.CircleSurgery.isLocalDiffeomorph_tubeCover p).of_comp_right ?_
  rw [show loopTube X a b q j₁ j₂ ∘ tubeCover = loopLine X a b q j₁ j₂ ∘ loopPlace from
    funext loopTube_tubeCover]
  exact IsLocalDiffeomorphAt.comp (𝓡∂ (2 + 1)) Z.carrier
    (loopPlace.isLocalDiffeomorphAt _ _ _ (mem_univ p))
    (hq.regular_loopLine hg (ball_subset_ball (by norm_num) (loopPlace_fst_mem p)))

/-- The tube is injective. -/
theorem IsHandleMap.injective_loopTube : Injective (loopTube X a b q j₁ j₂) := by
  intro c c' e
  obtain ⟨p, rfl⟩ := Canon.Link.surjective_tubeCover c
  obtain ⟨p', rfl⟩ := Canon.Link.surjective_tubeCover c'
  rw [loopTube_tubeCover, loopTube_tubeCover] at e
  obtain ⟨h1, n, h2⟩ := (hq.loopLine_eq_iff hg
    (ball_subset_ball (by norm_num) (loopPlace_fst_mem p))
    (ball_subset_ball (by norm_num) (loopPlace_fst_mem p'))).1 e
  have hs : p.1 = p'.1 + n := by
    have h2' : 4 * p.1 = 4 * p'.1 + n * 4 := h2
    linarith
  have hx : p.2 = p'.2 := by
    have := loopPlace.injOn (mem_univ (p'.1, p.2)) (mem_univ (p'.1, p'.2))
      (Prod.ext h1 rfl)
    exact (Prod.ext_iff.1 this).2
  refine Prod.ext (Circle.exp_eq_exp.2 ⟨n, ?_⟩) hx
  rw [hs]
  ring

/-- **Surgery along the loop.**  Along the tube of the loop, or that tube turned over, there is a
surgery: a bordism of the glued surface with itself. -/
theorem IsHandleMap.exists_loopSurgery :
    ∃ (τ : Circle × ℂ → Z.carrier) (W : BordismB Y.surface Y.surface)
      (σ : Fin 1 → Circle × ℂ → W.carrier) (ψ : Z.carrier → W.carrier),
      (τ = loopTube X a b q j₁ j₂ ∨ τ = loopTube X a b q j₁ j₂ ∘ Canon.discConj) ∧
      Z.toOther.IsSurgeryAlong W.toOther (fun _ p => Z.toOtherPoint (τ p))
        (fun i p => W.toOtherPoint (σ i p))
        (fun x => W.toOtherPoint (ψ (Z.toOtherPoint.symm x))) := by
  set τ₀ : Circle × ℂ → Z.toOther.carrier :=
    Z.toOtherDiffeomorph ∘ loopTube X a b q j₁ j₂ with hτ₀
  have hl : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.collarModel 2) ∞ τ₀ := fun p =>
    (hq.isLocalDiffeomorph_loopTube hg p).comp _ _ (Z.toOtherDiffeomorph.isLocalDiffeomorph _)
  have hi : Injective τ₀ := Z.toOtherDiffeomorph.injective.comp (hq.injective_loopTube hg)
  have he := IsLocalHomeomorph.isOpenEmbedding_of_injective hl.isLocalHomeomorph hi
  obtain ⟨τ, hτ, htube⟩ : ∃ τ : Circle × ℂ → Z.carrier,
      (τ = loopTube X a b q j₁ j₂ ∨ τ = loopTube X a b q j₁ j₂ ∘ Canon.discConj) ∧
      Canon.IsOrientedTube Z.toOther.orientation
        (Canon.coreCircle fun p => Z.toOtherPoint (τ p)) (fun p => Z.toOtherPoint (τ p)) := by
    rcases Canon.isOrientedTube_or_discConj (o := Z.toOther.orientation) he hl rfl with h | h
    · exact ⟨_, Or.inl rfl, h⟩
    · refine ⟨_, Or.inr rfl, ?_⟩
      have e : (Canon.coreCircle fun p => Z.toOtherPoint
          ((loopTube X a b q j₁ j₂ ∘ Canon.discConj) p)) =
          range fun z : Circle => τ₀ (z, 0) := by
        rw [Canon.coreCircle]
        exact congrArg range (funext fun z => congrArg (fun w => τ₀ (z, w))
          (map_zero Complex.conjCLE))
      rw [e]
      exact h
  have hlτ : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ, ℂ)) (Canon.collarModel 2) ∞
      fun p => Z.toOtherPoint (τ p) := htube.isLocalDiffeomorph
  have hint : range (fun p => Z.toOtherPoint (τ p)) ⊆
      (Canon.collarModel 2).interior Z.toOther.carrier := by
    rintro _ ⟨p, rfl⟩
    exact ((hlτ p).isInteriorPoint_iff (by simp)).1 BoundarylessManifold.isInteriorPoint
  have hlink : Canon.IsFramedLinkTubes Z.toOther.orientation
      (fun (_ : Fin 1) p => Z.toOtherPoint (τ p)) :=
    ⟨fun _ => htube, fun i j hij => absurd (Subsingleton.elim i j) hij, inferInstance⟩
  obtain ⟨δ, hδ, hex⟩ := Z.toOther.exists_isSurgeryAlong hlink fun _ => hint
  obtain ⟨W, σ, ψ, h, -, -⟩ := hex δ ⟨hδ, le_rfl⟩
  refine ⟨τ, ofOther W, fun i p => ofOtherDiffeomorph W (σ i p),
    fun x => ofOtherDiffeomorph W (ψ (Z.toOtherPoint x)), hτ, ?_⟩
  have h' := h.map (Diffeomorph.refl (Canon.collarModel 2) Z.toOther.carrier ∞) (roundTrip W)
    (Canon.isOrientationPreserving_id _) (isOrientationPreserving_roundTrip W)
    (fun _ => Eventually.of_forall fun _ => rfl) (fun _ => Eventually.of_forall fun _ => rfl)
    (fun _ => Eventually.of_forall fun _ => roundTrip_inCollar W _)
    (fun _ => Eventually.of_forall fun _ => roundTrip_outCollar W _)
  simp only [Equiv.apply_symm_apply]
  exact h'

end BordismPresentation.ModularFunctor

end
