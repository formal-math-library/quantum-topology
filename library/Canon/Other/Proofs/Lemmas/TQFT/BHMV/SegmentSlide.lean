import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopKind
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.PlanarRegion

/-!
# Upright loops over sliding segments

An upright loop over a segment of the planar region of the standard handlebody meets the middle
level only over the end points of the segment. So it slides, beside a link in that level, as the
segment slides with its end points off the shadow of the link; on the way its framing, a multiple
of the normal of the upright plane, may change sign by turning through the radial field.

## Main results

* `Canon.SegmentSlide.isSpaceKnot_uprightLoop`: the framed upright loop;
* `Canon.SegmentSlide.isIsotopic_of_slide`: the slide.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.SegmentSlide

open Skein (spaceFramedPoint IsSpaceKnot)
open Skein.Closure (cn sn contDiff_cn contDiff_sn hasDerivAt_cn hasDerivAt_sn exists_eq_add_int
  sn_sq_add_cn_sq cn_add_one sn_add_one)
open BHMVPlanar (planarRegion mem_union_singleton inSpace)

/-- The upright loop over the segment from `p` to `q` with the shapes `N` across and `Z` up. -/
def uprightLoop (N Z : ℝ → ℝ) (p q : ℝ × ℝ) (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1 + N (cn t) * (q.1 - p.1), p.2 + N (cn t) * (q.2 - p.2), Z (sn t)]

/-- A field along the upright loop: `a` times the normal of its plane plus `b` times the radial
field in the plane. -/
def uprightField (p q : ℝ × ℝ) (a b t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[a * (q.2 - p.2) + b * cn t * (q.1 - p.1), -(a * (q.1 - p.1)) + b * cn t * (q.2 - p.2),
    b * sn t]

/-- The framed points of the upright loop with `c` times the normal of its plane. -/
def uprightSupport (N Z : ℝ → ℝ) (p q : ℝ × ℝ) (c : ℝ) :
    Set (TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3))) :=
  range fun t => spaceFramedPoint (uprightLoop N Z p q t) (c • !₂[q.2 - p.2, -(q.1 - p.1), 0])

theorem uprightField_zero (p q : ℝ × ℝ) (c t : ℝ) :
    uprightField p q c 0 t = c • !₂[q.2 - p.2, -(q.1 - p.1), 0] := by
  ext i
  fin_cases i <;> simp [uprightField]
  ring

variable {N Z : ℝ → ℝ} (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) {p q : ℝ × ℝ}
include hN hN' hZ hZ'

/-- The upright loop over a segment of two points, framed across its plane or by a mixture of the
normal and the radial field, is a framed knot. -/
theorem isSpaceKnot_uprightLoop (hpq : p ≠ q) {a b : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    IsSpaceKnot (uprightLoop N Z p q) (uprightField p q a b) := by
  have hd : q.1 - p.1 ≠ 0 ∨ q.2 - p.2 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not, sub_eq_zero] at h
    exact hpq (Prod.ext h.1.symm h.2.symm)
  have hNc := hN.comp contDiff_cn
  have hs : ContDiff ℝ ∞ (uprightLoop N Z p q) := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [contDiff_const.add (hNc.mul contDiff_const),
      contDiff_const.add (hNc.mul contDiff_const), hZ.comp contDiff_sn]
  refine ⟨hs, contDiff_piLp' 2 fun i => ?_, fun t => ⟨?_, ?_⟩, fun s t h => ?_, fun t => ?_⟩
  · fin_cases i
    exacts [contDiff_const.add ((contDiff_const.mul contDiff_cn).mul contDiff_const),
      contDiff_const.add ((contDiff_const.mul contDiff_cn).mul contDiff_const),
      contDiff_const.mul contDiff_sn]
  · simp [uprightLoop, cn_add_one, sn_add_one]
  · simp [uprightField, cn_add_one, sn_add_one]
  · have h0 : N (cn s) * (q.1 - p.1) = N (cn t) * (q.1 - p.1) :=
      add_left_cancel (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h)
    have h1 : N (cn s) * (q.2 - p.2) = N (cn t) * (q.2 - p.2) :=
      add_left_cancel (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h)
    have hNst : N (cn s) = N (cn t) :=
      hd.elim (fun e => mul_right_cancel₀ e h0) fun e => mul_right_cancel₀ e h1
    exact exists_eq_add_int ((strictMono_of_deriv_pos hZ').injective
      (congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h))
      ((strictMono_of_deriv_pos hN').injective hNst)
  · set α := deriv N (cn t) * -(2 * π * sn t)
    set β := deriv Z (sn t) * (2 * π * cn t)
    have hn : HasDerivAt (fun u => N (cn u)) α t :=
      ((hN.differentiable (by simp)) _).hasDerivAt.comp t (hasDerivAt_cn t)
    have hz : HasDerivAt (fun u => Z (sn u)) β t :=
      ((hZ.differentiable (by simp)) _).hasDerivAt.comp t (hasDerivAt_sn t)
    have hi : ∀ i : Fin 3, deriv (uprightLoop N Z p q) t i =
        deriv (fun u => uprightLoop N Z p q u i) t := fun i =>
      ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt t
        ((hs.differentiable (by simp)) t).hasDerivAt).deriv.symm
    have v0 : deriv (uprightLoop N Z p q) t 0 = α * (q.1 - p.1) :=
      (hi 0).trans ((hn.mul_const (q.1 - p.1)).const_add p.1).deriv
    have v1 : deriv (uprightLoop N Z p q) t 1 = α * (q.2 - p.2) :=
      (hi 1).trans ((hn.mul_const (q.2 - p.2)).const_add p.2).deriv
    have v2 : deriv (uprightLoop N Z p q) t 2 = β := (hi 2).trans hz.deriv
    -- the velocity turns against the radial field
    have hdet : α * sn t - β * cn t < 0 := by
      have h1 := mul_nonneg (hN' (cn t)).le (sq_nonneg (sn t))
      have h2 := mul_nonneg (hZ' (sn t)).le (sq_nonneg (cn t))
      have h3 : 0 < deriv N (cn t) * sn t ^ 2 + deriv Z (sn t) * cn t ^ 2 := by
        rcases eq_or_ne (sn t) 0 with e | e
        · have : cn t ^ 2 = 1 := by have := sn_sq_add_cn_sq t; rw [e] at this; linarith
          simpa [e, this] using hZ' 0
        · linarith [mul_pos (hN' (cn t)) (sq_pos_of_ne_zero e)]
      rw [show α * sn t - β * cn t =
        -(2 * π) * (deriv N (cn t) * sn t ^ 2 + deriv Z (sn t) * cn t ^ 2) by
          simp only [α, β]; ring]
      exact mul_neg_of_neg_of_pos (by linarith [Real.pi_pos]) h3
    refine LinearIndependent.pair_iff.2 fun l m hlm => ?_
    have e0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) hlm
    have e1 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) hlm
    have e2 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) hlm
    simp [v0, v1, v2, uprightField] at e0 e1 e2
    have hd2 : 0 < (q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2 := by
      rcases hd with e | e
      · linarith [sq_pos_of_ne_zero e, sq_nonneg (q.2 - p.2)]
      · linarith [sq_pos_of_ne_zero e, sq_nonneg (q.1 - p.1)]
    have hma : m * a = 0 := (mul_eq_zero.1 (show m * a * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) = 0 by
      linear_combination (q.2 - p.2) * e0 - (q.1 - p.1) * e1)).resolve_right hd2.ne'
    have hplane : l * α + m * b * cn t = 0 :=
      (mul_eq_zero.1 (show (l * α + m * b * cn t) * ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2) = 0 by
        linear_combination (q.1 - p.1) * e0 + (q.2 - p.2) * e1)).resolve_right hd2.ne'
    have hmb : m * b = 0 := (mul_eq_zero.1 (show m * b * (α * sn t - β * cn t) = 0 by
      linear_combination α * e2 - β * hplane)).resolve_right hdet.ne
    have hl : l = 0 := (mul_eq_zero.1 (show l * (α * sn t - β * cn t) = 0 by
      linear_combination sn t * hplane - cn t * e2)).resolve_right hdet.ne
    exact ⟨hl, hab.elim (fun ha => (mul_eq_zero.1 hma).resolve_right ha)
      fun hb => (mul_eq_zero.1 hmb).resolve_right hb⟩

/-- An upright loop over a segment slides, beside a link in the middle level, with the segment as
long as the segment stays in the planar region and its end points miss the shadow of the link.
The framing may be any non-zero multiple of the normal at either end. -/
theorem isIsotopic_of_slide {g : ℕ} {P Q : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
    (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, P s ≠ Q s)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, segment ℝ (P s) (Q s) ⊆ planarRegion g)
    {K : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hK : ∀ x ∈ (inSpace K).image, x 2 = 1 / 2)
    (hPK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ P s)
    (hQK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ Q s)
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) {L L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = uprightSupport N Z (P 0) (Q 0) c ∪ (inSpace K).support)
    (hL' : (inSpace L').support = uprightSupport N Z (P 1) (Q 1) c' ∪ (inSpace K).support) :
    L.IsIsotopic L' := by
  let X : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => uprightLoop N Z (P x.1) (Q x.1) x.2
  let W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
    uprightField (P x.1) (Q x.1) ((1 - x.1) * c + x.1 * c') (x.1 * (1 - x.1)) x.2
  have hp : ∀ {f : ℝ → ℝ × ℝ}, ContDiff ℝ ∞ f →
      ContDiff ℝ ∞ (fun x : ℝ × ℝ => (f x.1).1) ∧ ContDiff ℝ ∞ (fun x : ℝ × ℝ => (f x.1).2) :=
    fun hf => ⟨(hf.comp contDiff_fst).fst, (hf.comp contDiff_fst).snd⟩
  obtain ⟨hP1, hP2⟩ := hp hP
  obtain ⟨hQ1, hQ2⟩ := hp hQ
  have hcn : ContDiff ℝ ∞ fun x : ℝ × ℝ => cn x.2 := contDiff_cn.comp contDiff_snd
  have hsn : ContDiff ℝ ∞ fun x : ℝ × ℝ => sn x.2 := contDiff_sn.comp contDiff_snd
  have hX : ContDiff ℝ ∞ X := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [hP1.add ((hN.comp hcn).mul (hQ1.sub hP1)), hP2.add ((hN.comp hcn).mul (hQ2.sub hP2)),
      hZ.comp hsn]
  have ha : ContDiff ℝ ∞ fun x : ℝ × ℝ => (1 - x.1) * c + x.1 * c' := by fun_prop
  have hb : ContDiff ℝ ∞ fun x : ℝ × ℝ => x.1 * (1 - x.1) := by fun_prop
  have hW : ContDiff ℝ ∞ W := contDiff_piLp' 2 fun i => by
    fin_cases i
    exacts [(ha.mul (hQ2.sub hP2)).add ((hb.mul hcn).mul (hQ1.sub hP1)),
      (ha.mul (hQ1.sub hP1)).neg.add ((hb.mul hcn).mul (hQ2.sub hP2)), hb.mul hsn]
  have hknot : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceKnot (fun t => X (u, t)) fun t => W (u, t) :=
    fun u hu => isSpaceKnot_uprightLoop hN hN' hZ hZ' (hne u hu) (a := (1 - u) * c + u * c')
      (b := u * (1 - u)) (by
      by_contra h
      simp only [not_or, not_not] at h
      rcases mul_eq_zero.1 h.2 with e | e
      · exact hc (by simpa [e] using h.1)
      · exact hc' (by simpa [show u = 1 by linarith] using h.1))
  have hF := Skein.isSmoothFamily_spaceKnot X W hX hW hknot
  have hmem : ∀ s, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  have hcn1 : ∀ t, cn t ∈ Icc (-1 : ℝ) 1 := fun t => ⟨Real.neg_one_le_cos _, Real.cos_le_one _⟩
  -- the loops stay in the handlebody
  have hU : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t, X (u, t) ∈ standardHandlebodyUnion [g] := fun u hu t => by
    refine mem_union_singleton.2 ⟨hseg u hu ?_, ?_⟩
    · rw [segment_eq_image']
      refine ⟨N (cn t), ⟨?_, ?_⟩, ?_⟩
      · exact hN0 ▸ (strictMono_of_deriv_pos hN').monotone (hcn1 t).1
      · exact hN1 ▸ (strictMono_of_deriv_pos hN').monotone (hcn1 t).2
      · ext <;> simp [X, uprightLoop]
    · simpa [X, uprightLoop] using hZmem (sn t) ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hmemberImage : ∀ s, (hF.member s).image = range fun t => X (Real.smoothTransition s, t) :=
    fun s => by
      ext x
      simp [FramedLink.mem_image, FramedLink.IsSmoothFamily.member, spaceFramedPoint,
        eq_comm]
  have : Nonempty (standardHandlebodyUnion [g]) := ⟨⟨_, hU _ (hmem 0) 0⟩⟩
  have hval := ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
    (standardHandlebodyUnion [g])
  obtain ⟨Ψ, hΨ, hm⟩ := hF.exists_lift contMDiff_subtype_val Subtype.val_injective hval fun s => by
    rw [hmemberImage]
    rintro _ ⟨t, rfl⟩
    exact ⟨⟨_, hU _ (hmem s) t⟩, rfl⟩
  have himg : ∀ s, Subtype.val '' (hΨ.member s).image = (hF.member s).image := fun s => by
    rw [FramedLink.image, FramedLink.image, ← hm, image_image, image_image]
    rfl
  -- they meet the middle level over the moving end points only
  have hd : ∀ s, Disjoint (hΨ.member s).image K.image := fun s => by
    rw [← disjoint_image_iff Subtype.val_injective, himg, hmemberImage,
      show Subtype.val '' K.image = (inSpace K).image from (FramedLink.image_map ..).symm]
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩ hx
    have h0 : sn t = 0 := (strictMono_of_deriv_pos hZ').injective (by
      rw [hZ0]; simpa [X, uprightLoop] using hK _ hx)
    rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by
      have := sn_sq_add_cn_sq t; rw [h0] at this; linarith) with e | e
    · exact hQK _ (hmem s) _ hx (Prod.ext (by simp [X, uprightLoop, e, hN1])
        (by simp [X, uprightLoop, e, hN1]))
    · exact hPK _ (hmem s) _ hx (Prod.ext (by simp [X, uprightLoop, e, hN0])
        (by simp [X, uprightLoop, e, hN0]))
  have hinj := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective (p := (· ∈ standardHandlebodyUnion [g]))) fun p => (hval p).injective
  have key : ∀ (L₁ : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (s u c₁ : ℝ),
      Real.smoothTransition s = u → (1 - u) * c + u * c' = c₁ → u * (1 - u) = 0 →
      (inSpace L₁).support = uprightSupport N Z (P u) (Q u) c₁ ∪ (inSpace K).support →
      L₁.IsIsotopic ((hΨ.member s).union K (hd s)) := fun L₁ s u c₁ hu hc₁ hb₁ h₁ => by
    refine FramedLink.isIsotopic_of_support_eq (hinj.image_injective ?_)
    have hmap : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = (inSpace L).support := fun L =>
      (FramedLink.support_map ..).symm
    rw [FramedLink.support_union, image_union, hm, hmap, h₁, hmap]
    refine congrArg (· ∪ _) ?_
    ext x
    simp [uprightSupport, FramedLink.support, FramedLink.IsSmoothFamily.member, X, W, hu, hc₁,
      hb₁, uprightField_zero]
  exact .trans _ _ _ (key L 0 0 c Real.smoothTransition.zero (by ring) (by ring) hL)
    (.trans _ _ _ (hΨ.isIsotopic_union K hd)
      (.symm _ _ (key L' 1 1 c' Real.smoothTransition.one (by ring) (by ring) hL')))

end Canon.SegmentSlide

end
