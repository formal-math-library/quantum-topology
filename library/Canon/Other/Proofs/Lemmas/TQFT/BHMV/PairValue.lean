import Canon.Other.Proofs.Lemmas.Skein.HorizontalLoop.Bands
import Canon.Other.Proofs.Lemmas.Skein.Threading.LoopTube
import Canon.Other.Proofs.Lemmas.Skein.Threading.ColouredSupport
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutPair

/-!
# A meridian and a longitude of one hole threaded alike

If a polynomial threaded along the core and a meridian of the solid torus gives a multiple of the
empty link, then stacks of meridians and of longitudes of one hole with the coefficients of the
polynomial give the same multiple of any link which the stacks avoid: the meridian is shrunk into
a tube round which the longitude is an oval.

## Main results

* `Canon.BHMVPlanar.threadEach_cutPair_eq_smul`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

section

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Along a family of links of space inside an open piece a polynomial threaded along all components
keeps its skein. -/
lemma FramedLink.IsSmoothFamily.exists_threadEach_eq
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} [Nonempty W] {n : ℕ}
    {Φ : Fin n → ℝ × ℝ → TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))}
    (hΦ : FramedLink.IsSmoothFamily Φ) (hW : ∀ s, (hΦ.member s).image ⊆ W) :
    ∃ L' : FramedLink (𝓡 3) W,
      tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' L'.support =
        (hΦ.member 1).support ∧
      ∀ (P : Polynomial R) (L : FramedLink (𝓡 3) W),
        tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' L.support =
          (hΦ.member 0).support →
        SkeinModule.threadEach ((standardOrientation 3).restrict W) A L (fun _ => P) =
          SkeinModule.threadEach ((standardOrientation 3).restrict W) A L' (fun _ => P) := by
  have hd := ManifoldOrientation.bijective_differential_val (I := 𝓡 3) W
  obtain ⟨Ψ, hΨ, hm⟩ := hΦ.exists_lift contMDiff_subtype_val Subtype.val_injective hd
    fun s => (hW s).trans_eq Subtype.range_coe.symm
  refine ⟨hΨ.member 1, hm 1, fun P L hL => ?_⟩
  refine (SkeinModule.threadEach_eq_of_support_eq ((injective_tangentMap Subtype.val_injective
    fun p => (hd p).injective).image_injective (hL.trans (hm 0).symm)) _ (fun _ => P)
      fun _ _ _ _ => rfl).trans ?_
  exact hΨ.threadEach_eq _ 0 1

end

namespace BHMVPlanar

open Skein (LoopShape)

variable {genera : List ℕ} {k : Fin genera.length} {j : Fin genera[k]}

/-- The oval at the level of the middle of a shape round the point of the half as large loop. -/
def cutOval (k : Fin genera.length) (j : Fin genera[k]) (S : LoopShape) {ε : ℝ} (hε : 0 < ε) :
    LoopShape where
  fst x := holeX k j + ε / 4 * x
  snd x := S.fst (-LoopShape.tubeSize (-x))
  height := S.snd 0
  contDiff_fst := contDiff_const.add (contDiff_const.mul contDiff_id)
  contDiff_snd := S.contDiff_fst.comp (LoopShape.contDiff_tubeSize.comp contDiff_id.neg).neg
  deriv_fst_pos x := by
    simp [hε]
  deriv_snd_pos x := by
    have h : HasDerivAt (fun x => -LoopShape.tubeSize (-x))
        (deriv LoopShape.tubeSize (-x)) x :=
      (((LoopShape.contDiff_tubeSize.differentiable (by simp) (-x)).hasDerivAt.comp x
        (hasDerivAt_neg x)).fun_neg).congr_deriv (by ring)
    rw [show deriv (fun x => S.fst (-LoopShape.tubeSize (-x))) x = _ from
      ((S.contDiff_fst.differentiable (by simp) _).hasDerivAt.comp x h).deriv]
    exact mul_pos (S.deriv_fst_pos _) (LoopShape.deriv_tubeSize_pos _)

/-- The meridian of half the size of a shape does not meet a loop between the circle round the hole
and the oval, at a middle level. -/
lemma disjoint_meridian_oval {S : LoopShape} (hS : IsCutShape k j S) {a ε : ℝ} (ha : a ≤ 1 / 16)
    (ha0 : 0 ≤ a) (hε : 0 < ε) (hF : 5 / 4 ∈ Ioo (S.fst (-a)) (S.fst a)) {h : ℝ}
    (hh : h ∈ Icc (S.snd (-a)) (S.snd a)) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {T : LoopShape}
    (hTh : T.height = h) (hTf : ∀ x, T.fst x = holeX k j + ((1 - u) * (5 / 4) + u * (ε / 4)) * x)
    (hTs : ∀ x, T.snd x = (1 - u) * (5 / 4 * x) + u * S.fst (-LoopShape.tubeSize (-x))) :
    Disjoint (turnAxes '' (S.shrink (1 / 2) one_half_pos).curve) T.curve := by
  refine disjoint_left.2 ?_
  rintro _ ⟨q, ⟨s, t, hst, q0, q1, q2⟩, rfl⟩ ⟨s', t', hst', e0, e1, e2⟩
  simp only [LoopShape.shrink] at q0 q1 q2
  simp only [turnAxes_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at e0 e1 e2
  have hpos : 0 < (1 - u) * (5 / 4) + u * (ε / 4) := by
    rcases hu.2.eq_or_lt with h | h
    · rw [h]; linarith
    · have := mul_pos (sub_pos.2 h) (by norm_num : (0 : ℝ) < 5 / 4)
      have := mul_nonneg hu.1 (by linarith : (0 : ℝ) ≤ ε / 4)
      linarith
  rw [q2, hS.height_eq, hTf] at e0
  have hs' : s' = 0 := (mul_eq_zero.1 (by linarith : ((1 - u) * (5 / 4) + u * (ε / 4)) * s' = 0)
    ).resolve_left hpos.ne'
  rw [q1, hTh] at e2
  rw [← e2] at hh
  have ht1 := S.strictMono_snd.le_iff_le.1 hh.1
  have ht2 := S.strictMono_snd.le_iff_le.1 hh.2
  have hs2 : (49 / 50) ^ 2 < s ^ 2 := by nlinarith
  have hs1 : s ∈ Icc (-1 : ℝ) 1 := abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (by nlinarith))
  have hu0 : 0 ≤ 1 - u := sub_nonneg.2 hu.2
  have hv : ∀ x : ℝ, |x| ≤ 1 → LoopShape.tubeSize x = 1 / 2 + x / 8 := fun x hx => by
    rw [LoopShape.tubeSize, Skein.Torus.squash_eq_self hx]
  rw [q0, hTs] at e1
  have hmono := S.strictMono_fst.monotone
  have hone := (hS.inside (-(5 / 8)) ⟨by norm_num, by norm_num⟩).1
  have h2 : t' ^ 2 = 1 := by rw [← hst', hs']; ring
  rcases mul_eq_zero.1 (show (t' - 1) * (t' + 1) = 0 by linear_combination h2) with h | h
  · obtain rfl : t' = 1 := by linarith
    rw [hv _ (by norm_num), show -((1 : ℝ) / 2 + -1 / 8) = -(3 / 8) by norm_num, mul_one] at e1
    rcases le_or_gt s 0 with hs0 | hs0
    · have hlt := S.strictMono_fst (show 1 / 2 * s < -(3 / 8) by nlinarith)
      have hle := hmono (show -(3 / 8 : ℝ) ≤ -a by linarith)
      have := convex_Ioi (S.fst (1 / 2 * s)) (show S.fst (1 / 2 * s) < 5 / 4 by linarith [hF.1])
        hlt hu0 hu.1 (sub_add_cancel _ _)
      simp only [mem_Ioi, smul_eq_mul] at this
      linarith
    · have hle := hmono (show a ≤ 1 / 2 * s by nlinarith)
      have hlt := S.strictMono_fst (show -(3 / 8 : ℝ) < 1 / 2 * s by linarith)
      have := convex_Iio (S.fst (1 / 2 * s)) (show 5 / 4 < S.fst (1 / 2 * s) by linarith [hF.2])
        hlt hu0 hu.1 (sub_add_cancel _ _)
      simp only [mem_Iio, smul_eq_mul] at this
      linarith
  · obtain rfl : t' = -1 := by linarith
    rw [neg_neg, hv _ (by norm_num), show -((1 : ℝ) / 2 + 1 / 8) = -(5 / 8) by norm_num] at e1
    have hlt := S.strictMono_fst (show -(5 / 8 : ℝ) < 1 / 2 * s by linarith [hs1.1])
    have := convex_Iio (S.fst (1 / 2 * s))
      (show 5 / 4 * (-1 : ℝ) < S.fst (1 / 2 * s) by linarith) hlt hu0 hu.1 (sub_add_cancel _ _)
    simp only [mem_Iio, smul_eq_mul] at this
    linarith

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- A meridian of half the size of a cut shape and a longitude above everything else near the hole
have, threaded alike, the value of the core and a meridian. -/
theorem threadEach_cutPair_eq_smul {S : LoopShape} (hS : IsCutShape k j S) {a ε h₀ h : ℝ}
    (ha0 : 0 ≤ a) (ha : a ≤ 1 / 16) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hF : 5 / 4 ∈ Ioo (S.fst (-a)) (S.fst a)) (hh : h ∈ Icc (S.snd (-a)) (S.snd a))
    (hh₀ : h₀ ≤ h) {K : Set (EuclideanSpace ℝ (Fin 3))} (hK : EnclosesNear k j S a ε K)
    (hK' : ∀ x ∈ K, x ∈ nearHole k j → x 2 < h₀)
    {W : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} (hW : Kᶜ ⊆ W)
    {P : Polynomial R} {c : R}
    (hP : SkeinModule.threadEach SolidTorus.orientation A (SolidTorus.coreMeridian 1 one_pos)
      (fun _ => P) = c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _))
    {L : FramedLink (𝓡 3) W}
    (hL : tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' L.support =
      (meridianKind k j).support (S.shrink (1 / 2) one_half_pos) ∪
        Skein.Closure.lift '' (circleShape k j h).curve) :
    SkeinModule.threadEach ((standardOrientation 3).restrict W) A L (fun _ => P) =
      c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  set S₀ := S.shrink (1 / 2) one_half_pos
  set O := cutOval k j S hε
  have hmem : ∀ {p}, p ∉ K → p ∈ W := fun hp => hW hp
  have hha : ∀ x : ℝ, |x| ≤ a → S.snd x ∈ Icc (S.snd (-a)) (S.snd a) := fun x hx =>
    ⟨S.strictMono_snd.monotone (abs_le.1 hx).1, S.strictMono_snd.monotone (abs_le.1 hx).2⟩
  have hsq : ∀ {r : ℝ}, 1 / 8 ≤ r → 2 * a ^ 2 ≤ r ^ 2 := fun hr => by nlinarith
  -- the tube
  have hlevel : ∀ {x : ℝ}, x ∈ Icc (S.snd (-a)) (S.snd a) →
      x - 2 * (k : ℝ) ∈ Ioo (0 : ℝ) 1 := fun {x} hx => by
    obtain ⟨-, -, h1⟩ := hS.inside (-a) ⟨by linarith, by linarith⟩
    obtain ⟨-, -, h2⟩ := hS.inside a ⟨by linarith, by linarith⟩
    exact ⟨by linarith [h1.1, hx.1], by linarith [h2.2, hx.2]⟩
  have htube : ∀ x, turnAxes (S.tube ε x) ∈ W := fun x => hmem <| by
    obtain ⟨hp, r, hr, s, t, hst, e0, e1⟩ := S.exists_of_mem_range_tube hε ⟨x, rfl⟩
    refine hK.notMem_of_blend hS (r := r) (r' := r) (u := 0) ⟨?_, ?_⟩ ⟨?_, ?_⟩ (hsq hr.1.le)
      (hsq hr.1.le) (left_mem_Icc.2 zero_le_one) hst ?_ ?_ ?_
    iterate 2
      · linarith [hr.1]
      · linarith [hr.2]
    · rw [← hS.height_eq]; simpa using hp.le
    · simpa using e0
    · simpa using e1
  obtain ⟨Lt, hLt, hLtP⟩ := S.exists_threadEach_tube hε turnAxes.contDiff.contMDiff
    turnAxes.injective isOrientationPreserving_turnAxes htube
  have hne : Nonempty W := ⟨⟨_, htube (1, 0)⟩⟩
  have hturn : ∀ v : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)),
      tangentMap (𝓡 3) (𝓡 3) turnAxes v =
        (⟨turnAxes v.proj, turnAxes v.2⟩ : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
    fun v => by
    refine Bundle.TotalSpace.ext rfl (heq_of_eq ?_)
    show mfderiv (𝓡 3) (𝓡 3) turnAxes v.proj v.2 = turnAxes v.2
    rw [mfderiv_eq_fderiv, turnAxes.fderiv]
    rfl
  have hoval : tangentMap (𝓡 3) (𝓡 3) turnAxes '' range (S.ovalBand ε) =
      Skein.Closure.lift '' O.curve := by
    have key : ∀ t, tangentMap (𝓡 3) (𝓡 3) turnAxes (S.ovalBand ε t) =
        Skein.Closure.lift !₂[O.fst (Skein.Closure.sn t), O.snd (-Skein.Closure.cn t), O.height] :=
      fun t => by
      rw [hturn]
      refine Bundle.TotalSpace.ext (PiLp.ext fun i => ?_) (heq_of_eq (PiLp.ext fun i => ?_))
      · fin_cases i <;> simp [LoopShape.ovalBand, Skein.Closure.lift, O, cutOval, hS.height_eq]
      · fin_cases i <;> simp [LoopShape.ovalBand, Skein.Closure.lift]
    ext v
    constructor
    · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
      refine ⟨_, ⟨Skein.Closure.sn t, -Skein.Closure.cn t, ?_, rfl, rfl, rfl⟩, (key t).symm⟩
      linarith [Skein.Closure.sn_sq_add_cn_sq t]
    · rintro ⟨p, ⟨x, y, hxy, p0, p1, p2⟩, rfl⟩
      obtain ⟨t, hs, hc⟩ := Skein.Closure.exists_sn_cn (S := x) (C := -y) (by linarith [neg_sq y])
      refine ⟨_, ⟨t, rfl⟩, (key t).trans (congrArg _ ?_)⟩
      refine PiLp.ext fun i => ?_
      fin_cases i <;> simp [hs, hc, p0, p1, p2]
  rw [image_union, hoval] at hLt
  -- one loop moves beside the meridian
  have hM : ((meridianKind k j).link S₀).image ⊆ W := by
    rw [LoopKind.image_link]
    rintro _ ⟨q, ⟨s, t, hst, q0, q1, q2⟩, rfl⟩
    refine hmem (hK.notMem_of_blend hS (r := 1 / 2) (r' := 1 / 2) (u := 0)
      ⟨by norm_num, by norm_num⟩
      ⟨by norm_num, by norm_num⟩ (hsq (by norm_num)) (hsq (by norm_num))
      (left_mem_Icc.2 zero_le_one) hst ?_ ?_ ?_)
    · show |turnAxes q 0 - _| ≤ ε
      simp [q2, S₀, LoopShape.shrink, hS.height_eq, hε.le]
    · show turnAxes q 1 = _
      simp [q0, S₀, LoopShape.shrink]
    · show turnAxes q 2 = _
      simp [q1, S₀, LoopShape.shrink]
  have hmove : ∀ T T' : LoopShape, (∀ s, (T.blend T' s).curve ⊆ W) →
      (∀ s, Disjoint ((meridianKind k j).link S₀).image (T.blend T' s).curve) →
      (∀ L' : FramedLink (𝓡 3) W,
        tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' L'.support =
          (meridianKind k j).support S₀ ∪ Skein.Closure.lift '' T'.curve →
        SkeinModule.threadEach ((standardOrientation 3).restrict W) A L' (fun _ => P) =
          c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _)) →
      ∀ L' : FramedLink (𝓡 3) W,
        tangentMap (𝓡 3) (𝓡 3) (Subtype.val : W → EuclideanSpace ℝ (Fin 3)) '' L'.support =
          (meridianKind k j).support S₀ ∪ Skein.Closure.lift '' T.curve →
        SkeinModule.threadEach ((standardOrientation 3).restrict W) A L' (fun _ => P) =
          c • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := fun T T' hTW hTd hT' L' hL' => by
    have hb := LoopShape.isSmoothFamily_blend (n := 1) (S := ![T]) (T := ![T']) fun s =>
      LoopShape.isSeparated_of_subsingleton _
    have hbs : ∀ s, (hb.member s).support =
        Skein.Closure.lift '' (T.blend T' s).curve := fun s => by
      rw [← LoopShape.range_band]
      ext x
      simp [FramedLink.support, FramedLink.IsSmoothFamily.member]
    have hbi : ∀ s, (hb.member s).image = (T.blend T' s).curve := fun s => by
      rw [FramedLink.image, hbs, Skein.Closure.proj_image_lift]
    have hall := (FramedLink.isSmoothFamily_const ((meridianKind k j).link S₀)).append hb
      fun s => (hbi s).symm ▸ hTd s
    have hsupp : ∀ s, (hall.member s).support = (meridianKind k j).support S₀ ∪
        Skein.Closure.lift '' (T.blend T' s).curve := fun s => by
      rw [← hbs, ← LoopKind.support_link]
      ext x
      simp only [FramedLink.support, FramedLink.IsSmoothFamily.member, mem_union, mem_iUnion]
      constructor
      · rintro ⟨i, hi⟩
        induction i using Fin.addCases with
        | left i => exact .inl ⟨i, by simpa using hi⟩
        | right i => exact .inr ⟨i, by simpa using hi⟩
      · rintro (⟨i, hi⟩ | ⟨i, hi⟩)
        exacts [⟨Fin.castAdd 1 i, by simpa using hi⟩, ⟨Fin.natAdd _ i, by simpa using hi⟩]
    obtain ⟨L₁, hL₁, heq⟩ := hall.exists_threadEach_eq (R := R) (A := A) (W := W) fun s => by
      rw [FramedLink.image, hsupp, image_union, Skein.Closure.proj_image_lift,
        LoopKind.proj_support, ← LoopKind.image_link]
      exact union_subset hM (hTW s)
    rw [heq P L' (by rw [hL', hsupp, LoopShape.blend_zero])]
    exact hT' L₁ (by rw [hL₁, hsupp, LoopShape.blend_one])
  have hu : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine hmove (circleShape k j h) (O.atHeight h) (fun s => ?_) (fun s => ?_)
    (hmove (O.atHeight h) O (fun s => ?_) (fun s => ?_) fun L' hL' => ?_) L hL
  · rintro p ⟨x, y, hxy, p0, p1, p2⟩
    refine hmem fun hp => (hK' p hp ?_).not_ge ?_
    · simp only [LoopShape.blend, circleShape, LoopShape.atHeight, O, cutOval] at p0 p2
      refine ⟨?_, ?_⟩
      · obtain ⟨hu0, hu1⟩ := hu s
        have hx := abs_le_one_iff_mul_self_le_one.2 (show x * x ≤ 1 by nlinarith)
        rw [p0, show (1 - Real.smoothTransition s) * (holeX k j + 5 / 4 * x) +
            Real.smoothTransition s * (holeX k j + ε / 4 * x) - holeX k j =
            ((1 - Real.smoothTransition s) * (5 / 4) + Real.smoothTransition s * (ε / 4)) * x by
          ring, abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) hx).trans (abs_le.2 ⟨?_, ?_⟩) <;> nlinarith
      · rw [p2, ← add_mul, sub_add_cancel, one_mul]
        exact hlevel hh
    · simp only [LoopShape.blend, circleShape, LoopShape.atHeight] at p2
      rw [p2, ← add_mul, sub_add_cancel, one_mul]
      exact hh₀
  · rw [LoopKind.image_link]
    refine disjoint_meridian_oval hS ha ha0 hε hF hh (hu s) ?_ (fun x => ?_) fun x => ?_ <;>
      simp [LoopShape.blend, circleShape, LoopShape.atHeight, O, cutOval] <;> ring
  · rintro p ⟨x, y, hxy, p0, p1, p2⟩
    simp only [LoopShape.blend, LoopShape.atHeight, O, cutOval] at p0 p1 p2
    rw [← add_mul, sub_add_cancel, one_mul] at p0 p1
    refine hmem fun hp => ?_
    have hx := abs_le_one_iff_mul_self_le_one.2 (show x * x ≤ 1 by nlinarith)
    have hy := abs_le_one_iff_mul_self_le_one.2 (show y * y ≤ 1 by nlinarith)
    have hv : LoopShape.tubeSize (-y) = 1 / 2 + -y / 8 := by
      rw [LoopShape.tubeSize, Skein.Torus.squash_eq_self (by rwa [abs_neg])]
    obtain ⟨hy1, hy2⟩ := abs_le.1 hy
    have hle := S.strictMono_fst.monotone (show -LoopShape.tubeSize (-y) ≤ -a by linarith)
    have hp2 : p 2 ∈ Icc (S.snd (-a)) (S.snd a) := p2 ▸ convex_Icc _ _ hh
      (hha 0 (by rwa [abs_zero])) (sub_nonneg.2 (hu s).2) (hu s).1 (sub_add_cancel _ _)
    obtain ⟨⟨h1, -⟩, -⟩ := hK p hp
      (by rw [p0, add_sub_cancel_left, abs_mul, abs_of_pos (by linarith : 0 < ε / 4)]; nlinarith)
      (p1 ▸ (hS.inside _ ⟨by linarith, by linarith⟩).1) (hlevel hp2)
    linarith [p1]
  · rw [LoopKind.image_link]
    refine disjoint_meridian_oval hS ha ha0 hε hF
      (h := (1 - Real.smoothTransition s) * h + Real.smoothTransition s * S.snd 0)
      (convex_Icc _ _ hh (hha 0 (by rwa [abs_zero])) (sub_nonneg.2 (hu s).2) (hu s).1
        (sub_add_cancel _ _)) (u := 1) (right_mem_Icc.2 zero_le_one) ?_
        (fun x => ?_) fun x => ?_ <;>
      simp [LoopShape.blend, LoopShape.atHeight, O, cutOval] <;> ring
  · refine (SkeinModule.threadEach_eq_of_support_eq ((injective_tangentMap Subtype.val_injective
      fun p => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3) W p).injective
      ).image_injective (hL'.trans hLt.symm)) _ (fun _ => P) fun _ _ _ _ => rfl).trans ?_
    exact hLtP P c hP

end BHMVPlanar

end Canon
