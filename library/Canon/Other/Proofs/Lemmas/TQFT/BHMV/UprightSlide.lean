import Canon.Other.Proofs.Lemmas.Analysis.IncreasingThrough
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutLoops
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SegmentSlide

/-!
# Added upright loops slid along the middle level

An operator that adds the upright loops of a plane across the first axis adds any upright loop of
the plane over a segment whose interior holds the cut of a link in the middle level. Slid with its
end points off the shadow of the link, such a loop gives one vector of the state space.

## Main results

* `Canon.SegmentSlide.exists_slide_vector`: the slide as an equality of vectors;
* `Canon.SegmentSlide.exists_upright_of_adds`: the loop that an operator adds over a segment.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff Real

namespace Canon.SegmentSlide

open Skein (spaceFramedPoint IsSpaceKnot LoopShape)
open Skein.Closure (cn sn sn_sq_add_cn_sq)
open BHMVPlanar (planarRegion mem_union_singleton inSpace exists_inSpace_eq LoopKind turnAxes)

variable {g : ℕ} {R : Type*} [CommRing R] {A : Rˣ} {N Z : ℝ → ℝ} {p q : ℝ × ℝ}
  {K : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}

/-- An upright loop read backwards is the loop over the reversed segment with the opposite
framing. -/
theorem uprightSupport_reverse (N Z : ℝ → ℝ) (p q : ℝ × ℝ) (c : ℝ) :
    uprightSupport (fun a => 1 - N (-a)) Z q p (-c) = uprightSupport N Z p q c := by
  have hcn : ∀ t, cn (1 / 2 - t) = -cn t := fun t => by
    rw [cn, cn, show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring]
    exact Real.cos_pi_sub _
  have hsn : ∀ t, sn (1 / 2 - t) = sn t := fun t => by
    rw [sn, sn, show 2 * π * (1 / 2 - t) = π - 2 * π * t by ring]
    exact Real.sin_pi_sub _
  have key : ∀ t, spaceFramedPoint (uprightLoop (fun a => 1 - N (-a)) Z q p (1 / 2 - t))
      ((-c) • !₂[p.2 - q.2, -(p.1 - q.1), 0]) =
      spaceFramedPoint (uprightLoop N Z p q t) (c • !₂[q.2 - p.2, -(q.1 - p.1), 0]) := fun t => by
    simp only [uprightLoop, hcn, hsn, neg_neg]
    refine congrArg₂ spaceFramedPoint ?_ ?_ <;> ext i <;> fin_cases i <;> simp <;> ring
  ext x
  constructor
  · rintro ⟨t, rfl⟩
    exact ⟨1 / 2 - t, (key _).symm.trans (by rw [sub_sub_cancel])⟩
  · rintro ⟨t, rfl⟩
    exact ⟨1 / 2 - t, key t⟩

variable (hN : ContDiff ℝ ∞ N) (hN' : ∀ x, 0 < deriv N x) (hZ : ContDiff ℝ ∞ Z)
  (hZ' : ∀ x, 0 < deriv Z x) (hN0 : N (-1) = 0) (hN1 : N 1 = 1) (hZ0 : Z 0 = 1 / 2)
  (hZmem : ∀ x ∈ Icc (-1 : ℝ) 1, Z x ∈ Ioo (0 : ℝ) 1) (hK : ∀ x ∈ (inSpace K).image, x 2 = 1 / 2)
include hN hN' hZ hZ' hN0 hN1 hZ0 hZmem hK

omit hK hZ hZ' hN hZ0 in
/-- An upright loop over a segment of the region lies in the handlebody. -/
theorem uprightLoop_mem (hseg : segment ℝ p q ⊆ planarRegion g) (t : ℝ) :
    uprightLoop N Z p q t ∈ standardHandlebodyUnion [g] := by
  refine mem_union_singleton.2 ⟨hseg ?_, ?_⟩
  · rw [segment_eq_image']
    refine ⟨N (cn t), ⟨?_, ?_⟩, ?_⟩
    · exact hN0 ▸ (strictMono_of_deriv_pos hN').monotone (Real.neg_one_le_cos _)
    · exact hN1 ▸ (strictMono_of_deriv_pos hN').monotone (Real.cos_le_one _)
    · ext <;> simp [uprightLoop]
  · simpa [uprightLoop] using hZmem (sn t) ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩

omit hN hN' hZ hZmem in
/-- An upright loop meets the middle level over the end points of its segment only. -/
theorem uprightLoop_notMem (hp : ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ p)
    (hq : ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ q) (t : ℝ) :
    uprightLoop N Z p q t ∉ (inSpace K).image := fun hx => by
  have h0 : sn t = 0 := (strictMono_of_deriv_pos hZ').injective (by
    rw [hZ0]; simpa [uprightLoop] using hK _ hx)
  rcases sq_eq_one_iff.1 (show cn t ^ 2 = 1 by
    have := sn_sq_add_cn_sq t; rw [h0] at this; linarith) with e | e
  · exact hq _ hx (Prod.ext (by simp [uprightLoop, e, hN1]) (by simp [uprightLoop, e, hN1]))
  · exact hp _ hx (Prod.ext (by simp [uprightLoop, e, hN0]) (by simp [uprightLoop, e, hN0]))

/-- The slid loop gives the same vector. -/
theorem exists_slide_vector {P Q : ℝ → ℝ × ℝ} (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, P s ≠ Q s)
    (hseg : ∀ s ∈ Icc (0 : ℝ) 1, segment ℝ (P s) (Q s) ⊆ planarRegion g)
    (hPK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ P s)
    (hQK : ∀ s ∈ Icc (0 : ℝ) 1, ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ Q s)
    {c c' : ℝ} (hc : c ≠ 0) (hc' : c' ≠ 0) {L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])}
    (hL : (inSpace L).support = uprightSupport N Z (P 0) (Q 0) c ∪ (inSpace K).support) :
    ∃ L' : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      (inSpace L').support = uprightSupport N Z (P 1) (Q 1) c' ∪ (inSpace K).support ∧
        bhmvStateSpace.vector R A L = bhmvStateSpace.vector R A L' := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hk := isSpaceKnot_uprightLoop hN hN' hZ hZ' (hne 1 h1) (a := c') (b := 0) (.inl hc')
  obtain ⟨M, hM⟩ := exists_inSpace_eq (K := Skein.spaceKnot hk) (by
    rw [Skein.image_spaceKnot]
    rintro _ ⟨t, rfl⟩
    exact uprightLoop_mem hN' hN0 hN1 hZmem (hseg 1 h1) t)
  have hd : Disjoint M.image K.image := by
    rw [← disjoint_image_iff Subtype.val_injective,
      show Subtype.val '' M.image = (inSpace M).image from (FramedLink.image_map ..).symm,
      show Subtype.val '' K.image = (inSpace K).image from (FramedLink.image_map ..).symm, hM,
      Skein.image_spaceKnot]
    refine disjoint_left.2 ?_
    rintro _ ⟨t, rfl⟩
    exact uprightLoop_notMem hZ' hN0 hN1 hZ0 hK (hPK 1 h1) (hQK 1 h1) t
  have hL' : (inSpace (M.union K hd)).support =
      uprightSupport N Z (P 1) (Q 1) c' ∪ (inSpace K).support := by
    have hmap : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = (inSpace L).support := fun L =>
      (FramedLink.support_map ..).symm
    rw [← hmap, FramedLink.support_union, image_union, hmap, hmap, hM, Skein.support_spaceKnot]
    simp only [uprightField_zero]
    rfl
  exact ⟨_, hL', congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic
    (isIsotopic_of_slide hN hN' hZ hZ' hP hQ hN0 hN1 hZ0 hZmem hne hseg hK hPK hQK hc hc' hL hL'))⟩

/-- An operator that adds the upright loops of a plane adds the loop over any segment of the plane
which holds the cut of a link of the middle level. -/
theorem exists_upright_of_adds {κ : LoopKind [g]} (hκ : κ.toFun = turnAxes)
    {T : Module.End R (bhmvStateSpace R A [g])} (hT : κ.Adds T) {h p q a b : ℝ}
    (hpa : p < a) (hab : a ≤ b) (hbq : b < q)
    (hallowed : ∀ S : LoopShape, S.height = h → (∀ t ∈ Icc (-1 : ℝ) 1,
      S.fst t ∈ Icc p q ∧ S.snd t ∈ Ioo (0 : ℝ) 1) → κ.Allowed S)
    (havoid : ∀ S : LoopShape, S.height = h → Icc a b ⊆ Ioo (S.fst (-(7 / 10))) (S.fst (7 / 10)) →
      (1 / 2 : ℝ) ∈ Ioo (S.snd (-(7 / 10))) (S.snd (7 / 10)) → κ.Avoids S (inSpace K).image)
    (hp : ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ (h, p))
    (hq : ∀ x ∈ (inSpace K).image, (x 0, x 1) ≠ (h, q)) :
    ∃ (L : FramedLink (𝓡 3) (standardHandlebodyUnion [g])) (c : ℝ), c ≠ 0 ∧
      (inSpace L).support = uprightSupport N Z (h, p) (h, q) c ∪ (inSpace K).support ∧
        T (bhmvStateSpace.vector R A K) = bhmvStateSpace.vector R A L := by
  obtain ⟨f, hf, hfd, hfv⟩ := exists_increasing_through 3 ![-1, -(7 / 10), 7 / 10, 1]
    ![p, (p + a) / 2, (b + q) / 2, q]
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
    (Fin.strictMono_iff_lt_succ.2 fun i => by
      fin_cases i <;> simp [Matrix.cons_val_two] <;> linarith)
  let S : LoopShape := ⟨f, Z, h, hf, hZ, hfd, hZ'⟩
  have hL : p < q := by linarith
  let S' : LoopShape := ⟨fun t => p + N t * (q - p), Z, h,
    contDiff_const.add (hN.mul contDiff_const), hZ, fun t => by
      rw [deriv_const_add, deriv_mul_const (hN.differentiable (by simp) t)]
      exact mul_pos (hN' t) (sub_pos.2 hL), hZ'⟩
  have hSpq : S.fst (-1) = p ∧ S.fst 1 = q := ⟨hfv 0, hfv 3⟩
  have hS'pq : S'.fst (-1) = p ∧ S'.fst 1 = q := by simp [S', hN0, hN1]
  have hAll : ∀ U : LoopShape, U.height = h → U.fst (-1) = p → U.fst 1 = q → U.snd = Z →
      κ.Allowed U := fun U hU h0 h1 h2 => hallowed U hU fun t ht =>
    ⟨⟨h0 ▸ U.strictMono_fst.monotone ht.1, h1 ▸ U.strictMono_fst.monotone ht.2⟩, h2 ▸ hZmem t ht⟩
  have hSA := hAll S rfl hSpq.1 hSpq.2 rfl
  have hS'A := hAll S' rfl hS'pq.1 hS'pq.2 rfl
  have hav : κ.Avoids S (inSpace K).image := by
    refine havoid S rfl (fun y hy => ?_) ⟨hZ0 ▸ S.strictMono_snd (by norm_num),
      hZ0 ▸ S.strictMono_snd (by norm_num)⟩
    rw [show S.fst (-(7 / 10)) = (p + a) / 2 from hfv 1,
      show S.fst (7 / 10) = (b + q) / 2 from hfv 2]
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  obtain ⟨L₀, hL₀, hTL⟩ := hT K S hSA hav
  -- every blend meets the middle level over the two end points only
  have hd : ∀ U : LoopShape, U.height = h → U.fst (-1) = p → U.fst 1 = q → U.snd = Z →
      Disjoint (κ.toFun '' U.curve) (inSpace K).image := fun U hU h0 h1 h2 => by
    refine disjoint_left.2 ?_
    rintro _ ⟨x, ⟨s, t, hst, e0, e1, e2⟩, rfl⟩ hx
    have hz := hK _ hx
    rw [hκ] at hz hx
    have ht : t = 0 := (strictMono_of_deriv_pos hZ').injective (by
      rw [hZ0, ← h2, ← e1]; simpa using hz)
    rcases sq_eq_one_iff.1 (show s ^ 2 = 1 by rw [ht] at hst; linarith) with e | e
    · exact hq _ hx (Prod.ext (by simp [e2, hU]) (by simp [e0, e, h1]))
    · exact hp _ hx (Prod.ext (by simp [e2, hU]) (by simp [e0, e, h0]))
  have hblend : ∀ s, (S.blend S' s).height = h ∧ (S.blend S' s).fst (-1) = p ∧
      (S.blend S' s).fst 1 = q ∧ (S.blend S' s).snd = Z := fun s => by
    refine ⟨?_, ?_, ?_, funext fun t => ?_⟩
    · show (1 - _) * h + _ * h = h
      ring
    · show (1 - _) * S.fst (-1) + _ * S'.fst (-1) = p
      rw [hSpq.1, hS'pq.1]; ring
    · show (1 - _) * S.fst 1 + _ * S'.fst 1 = q
      rw [hSpq.2, hS'pq.2]; ring
    · show (1 - _) * Z t + _ * Z t = Z t
      ring
  -- the loops as links of the handlebody
  have hmap : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      tangentMap (𝓡 3) (𝓡 3) Subtype.val '' L.support = (inSpace L).support := fun L =>
    (FramedLink.support_map ..).symm
  have himg : ∀ L : FramedLink (𝓡 3) (standardHandlebodyUnion [g]),
      Subtype.val '' L.image = (inSpace L).image := fun L => (FramedLink.image_map ..).symm
  have hloop : ∀ U : LoopShape, κ.Allowed U → U.height = h → U.fst (-1) = p → U.fst 1 = q →
      U.snd = Z → ∃ (M : FramedLink (𝓡 3) (standardHandlebodyUnion [g]))
        (d : Disjoint M.image K.image),
        tangentMap (𝓡 3) (𝓡 3) Subtype.val '' M.support = κ.support U ∧
          (inSpace (M.union K d)).support = κ.support U ∪ (inSpace K).support :=
    fun U hU h₁ h₂ h₃ h₄ => by
      obtain ⟨M, hM⟩ := exists_inSpace_eq (K := κ.link U)
        (by rw [LoopKind.image_link]; exact κ.image_subset hU)
      have hs : tangentMap (𝓡 3) (𝓡 3) Subtype.val '' M.support = κ.support U := by
        rw [hmap, hM, LoopKind.support_link]
      refine ⟨M, ?_, hs, ?_⟩
      · rw [← disjoint_image_iff Subtype.val_injective, himg, himg, hM, LoopKind.image_link]
        exact hd U h₁ h₂ h₃ h₄
      · rw [← hmap, FramedLink.support_union, image_union, hs, hmap]
  obtain ⟨M, dM, hM, hMK⟩ := hloop S hSA rfl hSpq.1 hSpq.2 rfl
  obtain ⟨M', dM', hM', hMK'⟩ := hloop S' hS'A rfl hS'pq.1 hS'pq.2 rfl
  have : Nonempty (standardHandlebodyUnion [g]) :=
    ⟨⟨_, κ.image_subset hSA (mem_image_of_mem _ (S.proj_band_mem_curve 0))⟩⟩
  have hiso : (M.union K dM).IsIsotopic (M'.union K dM') :=
    κ.isIsotopic_of_blend contMDiff_subtype_val Subtype.val_injective
      (ManifoldOrientation.bijective_differential_val _)
      (fun s => (κ.image_subset (κ.allowed_blend hSA hS'A s)).trans fun x hx => ⟨⟨x, hx⟩, rfl⟩)
      hM hM' K (fun s => by
        rw [himg]
        obtain ⟨b1, b2, b3, b4⟩ := hblend s
        exact hd _ b1 b2 b3 b4) dM dM'
  have hinj := injective_tangentMap (I := 𝓡 3) (J := 𝓡 3)
    (Subtype.val_injective (p := (· ∈ standardHandlebodyUnion [g])))
    fun x => (ManifoldOrientation.bijective_differential_val (I := 𝓡 3)
      (standardHandlebodyUnion [g]) x).1
  refine ⟨M'.union K dM', 1 / (q - p), one_div_ne_zero (sub_pos.2 hL).ne', ?_, hTL.trans ?_⟩
  · rw [hMK', LoopKind.support, hκ, ← LoopShape.range_band, ← range_comp]
    refine congrArg (· ∪ _) (congrArg range (funext fun t => ?_))
    refine Bundle.TotalSpace.ext ?_ (heq_of_eq ?_)
    · show turnAxes ((S'.band t).proj) = uprightLoop N Z (h, p) (h, q) t
      ext i
      fin_cases i <;>
        simp [LoopShape.band, Skein.Closure.vband, Skein.Closure.lift, uprightLoop, S']
    · show mfderiv (𝓡 3) (𝓡 3) turnAxes ((S'.band t).proj) (EuclideanSpace.single 2 1) =
        (1 / (q - p)) • (!₂[q - p, -(h - h), 0] : EuclideanSpace ℝ (Fin 3))
      rw [mfderiv_eq_fderiv, turnAxes.fderiv]
      show turnAxes (EuclideanSpace.single 2 1) = _
      ext i
      have := (sub_pos.2 hL).ne'
      fin_cases i <;> simp [this]
  · exact congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic (.trans _ _ _
      (FramedLink.isIsotopic_of_support_eq
        (hinj.image_injective (by rw [hmap, hmap, hL₀, hMK]))) hiso))

end Canon.SegmentSlide

end
