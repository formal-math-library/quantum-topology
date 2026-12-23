import Canon.Other.Proofs.Lemmas.Manifold.Graph.MeridianUnique
import Canon.Other.Proofs.Lemmas.Manifold.ProfileMeridian
import Canon.Other.Proofs.Lemmas.Topology.TubeClassExtension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.BoxWinding
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.Extended.ModificationImage

/-!
# Small turns round the short legs of a modification

In the box of a modification every strand rises. Where one runs through height two it is a short
leg, and small loops round it in that level are meridians, homologous to each other.

## Main definitions

* `Canon.ColouredTriple.IsSmallTurn`

## Main results

* `Canon.ColouredTriple.IsModificationBox.exists_middle_meridian`
-/

noncomputable section

open CategoryTheory Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon.ColouredTriple

open ModifiedStrand UnrolledWeightModule SlicedTangle

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Two functions on the circle that are small and have the signs of the two coordinates: the
loop they make winds once round the origin. -/
structure IsSmallTurn (A B : C(Circle, ℝ)) : Prop where
  lt : ∀ w, |A w| < 1 / 12 ∧ |B w| < 1 / 12
  im_pos : ∀ w : Circle, (w : ℂ).im ≠ 0 → 0 < (w : ℂ).im * B w
  re_pos : ∀ w : Circle, (w : ℂ).im = 0 → B w = 0 ∧ 0 < (w : ℂ).re * A w

/-- The arctangents of the coordinates, scaled, make a small turn. -/
lemma isSmallTurn_arctan {δ : ℝ} (hδ : 0 < δ) (hδ' : δ ≤ 1 / 12) :
    IsSmallTurn ⟨fun w => δ / 2 * Real.arctan (w : ℂ).re, by fun_prop⟩
      ⟨fun w => δ / 2 * Real.arctan (w : ℂ).im, by fun_prop⟩ := by
  have hsign : ∀ u : ℝ, u ≠ 0 → 0 < u * (δ / 2 * Real.arctan u) := fun u hu => by
    rcases lt_or_gt_of_ne hu with h | h
    · have := mul_pos_of_neg_of_neg h (Real.arctan_zero ▸ Real.arctan_strictMono h)
      nlinarith
    · have := mul_pos h (Real.arctan_zero ▸ Real.arctan_strictMono h)
      nlinarith
  refine ⟨fun w => ?_, fun w hw => hsign _ hw, fun w hw => ⟨by simp [hw], hsign _ fun h0 => ?_⟩⟩
  · have hb : ∀ u, |δ / 2 * Real.arctan u| < 1 / 12 := fun u => by
      rw [abs_mul, abs_of_pos (half_pos hδ)]
      have : |Real.arctan u| < 2 := lt_of_lt_of_le (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan _,
        Real.arctan_lt_pi_div_two _⟩) (by linarith [Real.pi_le_four])
      nlinarith
    exact ⟨hb _, hb _⟩
  · exact Circle.coe_ne_zero w (Complex.ext h0 hw)

namespace IsSmallTurn

variable {A B A' B' : C(Circle, ℝ)} {t : ℝ}

lemma ne_zero (h : IsSmallTurn A B) (w : Circle) : ¬(A w = 0 ∧ B w = 0) := by
  rintro ⟨hA, hB⟩
  by_cases hw : (w : ℂ).im = 0
  · simpa [hA] using (h.re_pos w hw).2
  · simpa [hB] using h.im_pos w hw

/-- Between two small turns lie only small turns. -/
lemma segment (h : IsSmallTurn A B) (h' : IsSmallTurn A' B') (ht : t ∈ Icc (0 : ℝ) 1) :
    IsSmallTurn ((1 - t) • A + t • A') ((1 - t) • B + t • B') := by
  have key : ∀ {p q : ℝ}, 0 < p → 0 < q → 0 < (1 - t) * p + t * q := fun {p q} hp hq => by
    rcases ht.1.eq_or_lt with rfl | h0
    · simpa using hp
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [ht.2]) hp.le) (mul_pos h0 hq)
  refine ⟨fun w => ?_, fun w hw => ?_, fun w hw => ⟨?_, ?_⟩⟩
  · obtain ⟨⟨a1, a2⟩, b1, b2⟩ := And.imp abs_lt.1 abs_lt.1 (h.lt w)
    obtain ⟨⟨a1', a2'⟩, b1', b2'⟩ := And.imp abs_lt.1 abs_lt.1 (h'.lt w)
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul, abs_lt]
    rcases ht.1.eq_or_lt with rfl | h0
    · simp; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> nlinarith [ht.2]
  · have := key (h.im_pos w hw) (h'.im_pos w hw)
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    nlinarith
  · simp [(h.re_pos w hw).1, (h'.re_pos w hw).1]
  · have := key (h.re_pos w hw).2 (h'.re_pos w hw).2
    simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
    nlinarith

end IsSmallTurn

/-- Loops that are small turns round one point of the level two, in the coordinates `ψ`, in a set
that every small turn there avoids, are homologous in it. -/
theorem loopHomologyClass_eq_of_smallTurn {M : Type} [TopologicalSpace M] {ψ : E3 → M}
    (hψ : Continuous ψ) {S : Set M} {m : ℝ}
    (hS : ∀ a b : ℝ, |a| < 1 / 12 → |b| < 1 / 12 → ¬(a = 0 ∧ b = 0) → ψ !₂[m + a, b, 2] ∈ S)
    {A B A' B' : C(Circle, ℝ)} (h : IsSmallTurn A B) (h' : IsSmallTurn A' B')
    {γ γ' : C(Circle, ↥S)} (hγ : ∀ w, (γ w : M) = ψ !₂[m + A w, B w, 2])
    (hγ' : ∀ w, (γ' w : M) = ψ !₂[m + A' w, B' w, 2]) :
    loopHomologyClass γ = loopHomologyClass γ' := by
  have hm : ∀ p : unitInterval × Circle, ψ !₂[m + ((1 - (p.1 : ℝ)) * A p.2 + p.1 * A' p.2),
      (1 - (p.1 : ℝ)) * B p.2 + p.1 * B' p.2, 2] ∈ S := fun p => by
    have hseg := h.segment h' p.1.2
    exact hS _ _ (by simpa using (hseg.lt p.2).1) (by simpa using (hseg.lt p.2).2)
      (by simpa using hseg.ne_zero p.2)
  refine loopHomologyClass_eq_of_homotopic ⟨
    { toFun := fun p => ⟨_, hm p⟩
      continuous_toFun := Continuous.subtype_mk (hψ.comp ((PiLp.continuous_toLp 2 _).comp
        (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop))) _
      map_zero_left := fun w => Subtype.ext (by simp [hγ])
      map_one_left := fun w => Subtype.ext (by simp [hγ']) }⟩

variable {r : ℕ} [r.AtLeastTwo] {X : ColouredTriple r}
  {φ : E3 → X.manifold.carrier} {P V W : UnrolledWeightModule r}
  {f : CouponColour (UnrolledWeightModule r) [(P, true)] [(V, true), (W, true)]}
  {g : CouponColour (UnrolledWeightModule r) [(V, true), (W, true)] [(P, true)]}
  {G : EmbeddedRibbonGraph (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))
    (𝓡 3) X.manifold.carrier}

namespace IsModificationBox

variable (h : X.IsModificationBox P φ)
include h

lemma isOrientationPreserving_coordinates : IsOrientationPreserving (standardOrientation 3)
    X.manifold.orientation (boxCoordinates φ) := fun x => by
  have hτ : HasFDerivAt (fun y : E3 => y - !₂[0, 0, 1]) (ContinuousLinearMap.id ℝ E3) x :=
    (hasFDerivAt_id x).sub_const _
  refine PreservesOrientationAt.comp (f := fun y : E3 => y - !₂[0, 0, 1]) (g := φ)
    (h.isOrientationPreserving _) ?_ ((h.isLocalDiffeomorphAt _).mdifferentiableAt (by simp))
    hτ.differentiableAt.mdifferentiableAt
  show PreservesOrientation _ (euclideanOrientation 3) (euclideanOrientation 3)
  rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv, hτ.fderiv]
  show 0 < LinearMap.det (LinearMap.id : E3 →ₗ[ℝ] E3)
  simp

/-- A small punctured square round the straight strand in the level two misses the old graph. -/
lemma notMem_image_turn {m a b : ℝ} (hm : m = 1 ∨ m = 2) (ha : |a| < 1 / 12) (hb : |b| < 1 / 12)
    (hab : ¬(a = 0 ∧ b = 0)) : boxCoordinates φ !₂[m + a, b, 2] ∉ X.graph.image := fun hmem => by
  obtain ⟨ha1, ha2⟩ := abs_lt.1 ha
  obtain ⟨hb1, hb2⟩ := abs_lt.1 hb
  have hbox : (!₂[m + a, b, 2] : E3) ∈ boxNear 0 := by
    simp [boxNear]
    rcases hm with rfl | rfl <;>
      exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, by norm_num⟩
  obtain ⟨-, e⟩ := h.eq_segment hbox hmem
  have e0 : m + a = 1 := by simpa using congrArg (fun p : E3 => p 0) e
  have e1 : b = 0 := by simpa using congrArg (fun p : E3 => p 1) e
  rcases hm with rfl | rfl
  · exact hab ⟨by linarith, e1⟩
  · linarith

variable (hs : G.strandsAlong (𝓡 3) id (φ '' modificationBox) =
    placeStrand φ '' (modificationDiagram f g).drawnStrands)
include hs

/-- In the box a strand carries what a leg carries. -/
lemma exists_leg {e : G.Strand} {t : ℝ} (ht : t ∈ G.domain e) {x : E3} (hx : x ∈ boxNear 0)
    (hc : G.curve e t = boxCoordinates φ x) :
    ∃ q ∈ legs P V W 1, q.1 = G.strandColour e ∧ q.2.1 = x ∧ ∃ a : ℝ, 0 < a ∧
      G.velocity e t = a • differential (𝓡 3) (𝓡 3) (boxCoordinates φ) x q.2.2 := by
  have hid : ∀ (p : X.manifold.carrier) (w : E3),
      differential (𝓡 3) (𝓡 3) id p w = w := fun p w => by
    rw [differential, mfderiv_id]
    rfl
  obtain ⟨q, hq, heq⟩ := hs.subset ⟨e, t, ht,
    hc ▸ boxCoordinates_image φ ▸ mem_image_of_mem _ hx, rfl⟩
  rw [show (modificationDiagram f g).drawnStrands = legs P V W 0 from drawnStrands_inserted f g]
    at hq
  simp only [placeStrand, id_eq, Prod.mk.injEq] at heq
  obtain ⟨hcol, hband, hray⟩ := heq
  have hp : q.2.1 = x - !₂[0, 0, 1] := h.injective
    ((congrArg (fun q : TangentBundle (𝓡 3) X.manifold.carrier => q.proj) hband :).trans hc)
  obtain ⟨a, ha, hav⟩ := hray.symm.subset ⟨1, mem_Ioi.2 one_pos, rfl⟩
  refine ⟨raise q, raise_legs P V W ▸ mem_image_of_mem raise hq, hcol,
    by simp [raise, hp], a, ha, ?_⟩
  rw [h.differential_coordinates, ← hp]
  simpa [hid, raise] using hav.symm

omit hs in
/-- The height along a curve through the coordinates changes with the velocity. -/
lemma hasDerivAt_height {e : G.Strand} {t : ℝ} (ht : t ∈ interior (G.domain e)) {x v : E3}
    (hc : G.curve e t = boxCoordinates φ x) {a : ℝ}
    (hv : G.velocity e t = a • differential (𝓡 3) (𝓡 3) (boxCoordinates φ) x v) :
    ContinuousAt (fun u => invFun (boxCoordinates φ) (G.curve e u)) t ∧
      HasDerivAt (fun u => invFun (boxCoordinates φ) (G.curve e u) 2) (a * v 2) t := by
  set ψ := boxCoordinates φ
  have hψ := h.isLocalDiffeomorph_coordinates
  have hψi := h.injective_coordinates
  have hinv : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (invFun ψ) (G.curve e t) :=
    (hψ.toPartialDiffeomorphOfInjective hψi).contMDiffOn_invFun.contMDiffAt
      (hψ.isOpen_range.mem_nhds ⟨x, hc.symm⟩)
  have hleft : invFun ψ ∘ ψ = _root_.id := funext (leftInverse_invFun hψi)
  have hcurve : MDifferentiableAt 𝓘(ℝ) (𝓡 3) (G.curve e) t :=
    (((G.contMDiffOn_curve e) t (interior_subset ht)).contMDiffAt
      (mem_interior_iff_mem_nhds.1 ht)).mdifferentiableAt (by simp)
  refine ⟨hinv.continuousAt.comp hcurve.continuousAt, ?_⟩
  have hd := ((hinv.mdifferentiableAt (by simp)).hasMFDerivAt.comp t hcurve.hasMFDerivAt)
  have hback : mfderiv (𝓡 3) (𝓡 3) (invFun ψ) (G.curve e t)
      (differential (𝓡 3) (𝓡 3) ψ x v) = v := by
    have hcomp := mfderiv_comp (I'' := 𝓡 3) x
      (hc ▸ hinv.mdifferentiableAt (by simp)) ((hψ x).mdifferentiableAt (by simp))
    rw [hleft, mfderiv_id] at hcomp
    rw [hc]
    exact (DFunLike.congr_fun hcomp v).symm
  have hvel : mfderiv 𝓘(ℝ) (𝓡 3) (G.curve e) t (1 : ℝ) = G.velocity e t := by
    show _ = mfderivWithin 𝓘(ℝ) (𝓡 3) (G.curve e) (G.domain e) t (1 : ℝ)
    rw [mfderivWithin_of_mem_nhds (mem_interior_iff_mem_nhds.1 ht)]
  have hf : HasFDerivAt (fun u => invFun ψ (G.curve e u))
      ((mfderiv (𝓡 3) (𝓡 3) (invFun ψ) (G.curve e t)).comp
        (mfderiv 𝓘(ℝ) (𝓡 3) (G.curve e) t) : ℝ →L[ℝ] E3) t :=
    hasMFDerivAt_iff_hasFDerivAt.1 hd
  have hfd : HasDerivAt (fun u => invFun ψ (G.curve e u)) (a • v) t := by
    suffices hf' : HasFDerivAt (fun u => invFun ψ (G.curve e u))
        (ContinuousLinearMap.toSpanSingleton ℝ (a • v) : ℝ →L[ℝ] E3) t by
      simpa using hf'.hasDerivAt
    refine hf.congr_fderiv (ContinuousLinearMap.ext_ring ?_)
    show mfderiv (𝓡 3) (𝓡 3) (invFun ψ) (G.curve e t)
      (mfderiv 𝓘(ℝ) (𝓡 3) (G.curve e) t (1 : ℝ)) = _
    rw [hvel, hv]
    refine (map_smul _ a _).trans ((congrArg (a • ·) hback).trans ?_)
    exact (one_smul ℝ (a • v)).symm
  exact ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t hfd).congr_deriv
    (by simp)

variable (hk : G.couponsAlong id = X.graph.couponsAlong id ∪
    (fun q ↦ (q.1, φ ∘ q.2)) '' (modificationDiagram f g).drawnCoupons)
include hk

omit hs in
/-- An end of an arc in the box lies at the height of a coupon. -/
lemma height_of_end (hG : G.numEnds = 0) (i : Fin G.numEdges) (j : Fin 2) {x : E3}
    (hx : x ∈ boxNear 0) (hcx : (G.edge i ((j : ℕ) : ℝ)).proj = boxCoordinates φ x) :
    x 2 ∈ Icc (4 / 3 : ℝ) (5 / 3) ∪ Icc (7 / 3) (8 / 3) := by
  rcases hq : G.endpoint (i, j) with ⟨co, p⟩ | e
  · have hp : G.coupon co ((G.label co).portPoint p) = boxCoordinates φ x :=
      (G.attached i j co p hq).2.2.1.symm.trans hcx
    rcases hk.subset ⟨co, rfl⟩ with ⟨co', hk'⟩ | ⟨q, hq', hk'⟩
    · refine absurd (boxCoordinates_image φ ▸ mem_image_of_mem (boxCoordinates φ) hx)
        (disjoint_left.1 (h.disjoint_coupon co') ?_)
      exact ⟨_, (G.label co).portPoint_mem p,
        (congrFun (congrArg Prod.snd hk') ⟨_, (G.label co).portPoint_mem p⟩).trans hp⟩
    · have hx' : q.2 ⟨_, (G.label co).portPoint_mem p⟩ = x - !₂[0, 0, 1] :=
        h.injective ((congrFun (congrArg Prod.snd hk') ⟨_, (G.label co).portPoint_mem p⟩).trans hp)
      obtain ⟨k, s, hs', -, hC⟩ := hq'
      have h2 := congrArg (fun y : E3 => y 2) ((hC _).symm.trans hx')
      obtain ⟨⟨-, h3⟩, -, h4⟩ := (G.label co).portPoint_mem p
      rcases k with _ | _ | k
      · simp [SlicedTangle.couponBox] at h2 h3 h4
        exact .inl ⟨by linarith, by linarith⟩
      · simp [SlicedTangle.couponBox] at h2 h3 h4
        exact .inr ⟨by linarith, by linarith⟩
      · cases hs'
  · exact absurd e.2 (by simp [hG])

include hs

/-- A strand through height two in the box is a short leg, of the colour `V` over `x₀ = 1` or `W`
over `x₀ = 2`, and a small turn there is a meridian of it. -/
theorem exists_middle_meridian {e : G.Strand} {t₀ : ℝ} (ht₀ : t₀ ∈ interior (G.domain e))
    {x : E3} (hx : x ∈ boxNear 0) (hcx : G.curve e t₀ = boxCoordinates φ x) (hx2 : x 2 = 2) :
    ∃ m : ℝ, ((m = 1 ∧ G.strandColour e = V) ∨ (m = 2 ∧ G.strandColour e = W)) ∧ x 0 = m ∧
      ∃ (A B : C(Circle, ℝ)) (γ : C(Circle, ↥G.imageᶜ)), IsSmallTurn A B ∧
        IsMeridianLoop X.manifold.orientation G.image (G.curve e) (G.domain e) γ ∧
        ∀ w, (γ w : X.manifold.carrier) = boxCoordinates φ !₂[m + A w, B w, 2] := by
  set ψ := boxCoordinates φ
  have hψ := h.isLocalDiffeomorph_coordinates
  have hψi := h.injective_coordinates
  obtain ⟨q₀, hq₀, hcol, hq₀x, -⟩ := h.exists_leg hs (interior_subset ht₀) hx hcx
  obtain ⟨-, hside₀⟩ := legs_middle hq₀ (by rw [hq₀x, hx2]; norm_num)
  have hl := shortLeft_two
  have hr := shortRight_two
  rw [hq₀x, hx2, hl, hr, hcol] at hside₀
  obtain ⟨k, hk', hkside, hk2⟩ : ∃ k : ℝ → ℝ, ContDiff ℝ ∞ k ∧
      (k = shortLeft ∨ k = shortRight) ∧
      ((k 2 = 1 ∧ G.strandColour e = V) ∨ (k 2 = 2 ∧ G.strandColour e = W)) ∧ x 0 = k 2 := by
    have hb : ∀ p q : ℝ, ContDiff ℝ ∞ fun z => p + q * bulge (3 * z - 5) := fun p q =>
      contDiff_const.add (contDiff_const.mul (contDiff_bulge.comp (by fun_prop)))
    rcases hside₀ with ⟨e', e0⟩ | ⟨e', e0⟩
    · exact ⟨shortLeft, hb _ _, .inl rfl, .inl ⟨hl, e'⟩, hl.symm ▸ e0⟩
    · exact ⟨shortRight, hb _ _, .inr rfl, .inr ⟨hr, e'⟩, hr.symm ▸ e0⟩
  obtain ⟨hkcol, hxk⟩ := hk2
  have hm : k 2 = 1 ∨ k 2 = 2 := hkcol.imp And.left And.left
  set c : ℝ → E3 := fun u => invFun ψ (G.curve e u)
  obtain ⟨q', -, -, -, a₀, -, hv₀⟩ := h.exists_leg hs (interior_subset ht₀) hx hcx
  obtain ⟨hcc, -⟩ := h.hasDerivAt_height ht₀ hcx hv₀
  have hc₀ : c t₀ = x := by simp only [c, hcx]; exact leftInverse_invFun hψi x
  have hp : ∀ i, Continuous fun y : E3 => y i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).continuous
  -- an interval about `t₀` that runs along this leg
  set O : Set E3 := {y | |y 0 - k (y 2)| < 1 / 12 ∧ |y 1| < 1 / 2 ∧ |y 2 - 2| < 1 / 12}
  have hO : IsOpen O :=
    (isOpen_lt ((hp 0).sub (hk'.continuous.comp (hp 2))).abs continuous_const).inter
      ((isOpen_lt (hp 1).abs continuous_const).inter
        (isOpen_lt ((hp 2).sub continuous_const).abs continuous_const))
  have hy₀ : x 1 = 0 := by simpa [hq₀x] using (legs_cases hq₀).2.2.1
  have hx₀O : c t₀ ∈ O := by rw [hc₀]; simp [O, hxk, hx2, hy₀]
  have hev : ∀ᶠ u in 𝓝 t₀, u ∈ interior (G.domain e) ∧ c u ∈ O ∧ G.curve e u ∈ range ψ :=
    (isOpen_interior.eventually_mem ht₀).and (Filter.Eventually.and
      (hcc.preimage_mem_nhds (hO.mem_nhds hx₀O))
      (((G.contMDiffOn_curve e).continuousOn.continuousAt (mem_interior_iff_mem_nhds.1 ht₀))
        |>.preimage_mem_nhds (hψ.isOpen_range.mem_nhds ⟨x, hcx.symm⟩)))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  set t₁ := t₀ - ε / 2
  set t₂ := t₀ + ε / 2
  have hI : ∀ u ∈ Icc t₁ t₂, u ∈ interior (G.domain e) ∧ c u 2 ∈ Ioo (4 / 3 : ℝ) (8 / 3) ∧
      G.curve e u = ψ (c u) ∧ c u 0 = k (c u 2) ∧ c u 1 = 0 ∧
      ∃ d, 0 < d ∧ HasDerivAt (fun v => c v 2) d u := by
    intro u hu
    obtain ⟨hu1, ⟨o0, o1, o2⟩, hu3⟩ := hball (y := u) (by
      rw [Real.dist_eq, abs_lt]
      simp only [t₁, t₂, mem_Icc] at hu
      constructor <;> linarith [hu.1, hu.2])
    have hcu : G.curve e u = ψ (c u) := (invFun_eq hu3).symm
    have hz := abs_lt.1 o2
    have hbox : c u ∈ boxNear 0 := by
      have hkm : k (c u 2) ∈ Icc (5 / 12 : ℝ) 2 := by
        have hb := bulge_mem (3 * c u 2 - 5)
        rcases hkside with rfl | rfl <;> simp only [shortLeft, shortRight] <;>
          constructor <;> linarith [hb.1, hb.2]
      obtain ⟨o0, o0'⟩ := abs_lt.1 o0
      obtain ⟨o1, o1'⟩ := abs_lt.1 o1
      simp only [boxNear, neg_zero, add_zero, sub_zero]
      exact ⟨⟨by linarith [hkm.1], by linarith [hkm.2]⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    obtain ⟨q, hq, -, hqx, a, ha, hv⟩ := h.exists_leg hs (interior_subset hu1) hbox hcu
    have hzI : c u 2 ∈ Ioo (4 / 3 : ℝ) (8 / 3) := ⟨by linarith, by linarith⟩
    obtain ⟨-, hside⟩ := legs_middle hq (hqx.symm ▸ hzI)
    rw [hqx] at hside
    refine ⟨hu1, hzI, hcu, ?_, by simpa [hqx] using (legs_cases hq).2.2.1, _,
      mul_pos ha (legs_rising hq), (h.hasDerivAt_height hu1 hcu hv).2⟩
    have hgap := shortGap (c u 2)
    obtain ⟨o0, o0'⟩ := abs_lt.1 o0
    rcases hkside with rfl | rfl <;> rcases hside with ⟨-, e'⟩ | ⟨-, e'⟩ <;> first
      | exact e'
      | (exfalso; linarith)
  have hlt : t₁ < t₂ := by simp only [t₁, t₂]; linarith
  have hzc : ContinuousOn (fun u => c u 2) (Icc t₁ t₂) := fun u hu => by
    obtain ⟨-, -, -, -, -, d, -, hd⟩ := hI u hu
    exact hd.continuousAt.continuousWithinAt
  have hzm : StrictMonoOn (fun u => c u 2) (Icc t₁ t₂) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) hzc fun u hu => ?_
    obtain ⟨-, -, -, -, -, d, hd0, hd⟩ := hI u (interior_subset hu)
    rw [hd.deriv]
    exact hd0
  have hmem₀ : t₀ ∈ Icc t₁ t₂ := ⟨by simp only [t₁]; linarith, by simp only [t₂]; linarith⟩
  have hlo : c t₁ 2 < 2 := by
    rw [← hx2, ← hc₀]
    exact hzm (left_mem_Icc.2 hlt.le) hmem₀ (by simp only [t₁]; linarith)
  have hhi : 2 < c t₂ 2 := by
    rw [← hx2, ← hc₀]
    exact hzm hmem₀ (right_mem_Icc.2 hlt.le) (by simp only [t₂]; linarith)
  set δ := min (1 / 12) (min (2 - c t₁ 2) (c t₂ 2 - 2))
  have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) (by linarith))
  have hδ1 : δ ≤ 1 / 12 := min_le_left _ _
  have hK : ∀ u v z : ℝ, |u| < δ → |v| < δ → |z - 2| < δ →
      (ψ !₂[k z + u, v, z] ∈ G.image ↔ u = 0 ∧ v = 0) := by
    intro u v z hu hv hz
    obtain ⟨hu1, hu2⟩ := abs_lt.1 (hu.trans_le hδ1)
    obtain ⟨hv1, hv2⟩ := abs_lt.1 (hv.trans_le hδ1)
    obtain ⟨hz1, hz2⟩ := abs_lt.1 (hz.trans_le hδ1)
    have hkm : k z ∈ Icc (5 / 12 : ℝ) 2 := by
      have hb := bulge_mem (3 * z - 5)
      rcases hkside with rfl | rfl <;> simp only [shortLeft, shortRight] <;>
        constructor <;> linarith [hb.1, hb.2]
    have hbox : (!₂[k z + u, v, z] : E3) ∈ boxNear 0 := by
      simp only [boxNear, mem_ofPred_eq, neg_zero, add_zero, sub_zero, Matrix.cons_val]
      exact ⟨⟨by linarith [hkm.1], by linarith [hkm.2]⟩, ⟨by linarith, by linarith⟩,
        by linarith, by linarith⟩
    rw [h.mem_image_iff_of_eq hs hk hbox]
    constructor
    · rintro (⟨q, hq, hqe⟩ | ⟨j, p, hp', hpe⟩)
      · obtain ⟨-, hside⟩ := legs_middle hq (by rw [hqe]; simp; constructor <;> linarith)
        have hy : v = 0 := by simpa [hqe] using (legs_cases hq).2.2.1
        rw [hqe] at hside
        simp at hside
        refine ⟨?_, hy⟩
        have := shortGap z
        rcases hkside with rfl | rfl <;> rcases hside with ⟨-, e'⟩ | ⟨-, e'⟩ <;> linarith
      · have h2 := (box_mem (c := j) hp').2
        rw [hpe] at h2
        fin_cases j <;> simp at h2 <;> linarith [h2.1, h2.2]
    · rintro ⟨rfl, rfl⟩
      obtain ⟨⟨q, hq, hqe⟩, ⟨q', hq', hqe'⟩⟩ := exists_mem_legs_short P V W
        (z := z) ⟨by linarith, by linarith⟩
      rcases hkside with rfl | rfl
      · exact .inl ⟨q, hq, by simpa using hqe⟩
      · exact .inl ⟨q', hq', by simpa using hqe'⟩
  have ha : ∀ u ∈ Icc t₁ t₂, |c u 2 - 2| < δ →
      G.curve e u = ψ !₂[k (c u 2), 0, c u 2] := by
    intro u hu _
    obtain ⟨-, -, hcu, hx0, hx1, -⟩ := hI u hu
    rw [hcu]
    refine congrArg ψ ?_
    ext i; fin_cases i <;> simp [hx0, hx1]
  obtain ⟨γ, hγ, hγe⟩ := exists_isMeridianLoop_profile (ψ := ψ) (o := X.manifold.orientation) hψ
    hψi h.isOrientationPreserving_coordinates (g := k) hk' (z₀ := 2) hδ (K := G.image) hK
    (a := G.curve e) (D := G.domain e) (zf := fun u => c u 2) hlt.le hzc hzm
    (by linarith [(min_le_right (1 / 12 : ℝ) _).trans (min_le_left (2 - c t₁ 2) (c t₂ 2 - 2))])
    (by linarith [(min_le_right (1 / 12 : ℝ) _).trans (min_le_right (2 - c t₁ 2) (c t₂ 2 - 2))])
    (fun u hu => interior_subset (hI u hu).1) ha
  exact ⟨k 2, hkcol, hxk, _, _, γ, isSmallTurn_arctan hδ hδ1, hγ, fun w => hγe w⟩

end IsModificationBox

end Canon.ColouredTriple

end
