import Canon.Other.Proofs.Lemmas.KnotPolynomial.ColoredJonesExponents
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.CutSign
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.LoopStacks

/-!
# Making the crossings of a cut even by longitudes

A longitude round a hole crosses the cut through that hole once and misses all other cuts. If an
odd polynomial in the operator adding a longitude is the identity, as the colour `p - 2` is for odd
`p`, every link that crosses the cut an odd number of times is a combination of links that cross
it an even number of times, and no other cut is touched.

## Main results

* `Canon.BHMVPlanar.freeSpan_le_iSup_cutSpan`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon.BHMVPlanar

open Skein (LoopShape)
open Skein.Closure (cn sn hasDerivAt_cn)

variable {genera : List ℕ}

/-- The longitude round a hole crosses the cut through it in one point and misses the other
cuts. -/
lemma eq_of_mem_circleShape_of_mem_cutPlane {q p : Hole genera} {h : ℝ}
    (hh : h - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∈ (circleShape q.1 q.2 h).curve) (hp : x ∈ cutPlane p.1 p.2) :
    p = q ∧ x = !₂[holeX q.1 q.2, 5 / 4, h] := by
  obtain ⟨a, b, hab, h0, h1, h2⟩ := hx
  obtain ⟨p0, p1, p2⟩ := hp
  simp only [circleShape] at h0 h1 h2
  have hk : p.1 = q.1 := by
    rw [h2] at p2
    have e1 : ((p.1 : ℕ) : ℝ) < (q.1 : ℕ) + 1 := by linarith [hh.2, p2.1]
    have e2 : ((q.1 : ℕ) : ℝ) < (p.1 : ℕ) + 1 := by linarith [hh.1, p2.2]
    exact Fin.ext (by norm_cast at e1 e2; omega)
  obtain ⟨pk, pj⟩ := p
  obtain ⟨qk, qj⟩ := q
  obtain rfl : pk = qk := hk
  have ha : -1 ≤ a ∧ a ≤ 1 :=
    abs_le.1 (abs_le_one_iff_mul_self_le_one.2 (show a * a ≤ 1 by nlinarith))
  have hj : pj = qj := by
    have e : (3 : ℝ) * ((pj : ℕ) + 1) = 3 * ((qj : ℕ) + 1) + 5 / 4 * a := p0.symm.trans h0
    have e1 : ((pj : ℕ) : ℝ) < (qj : ℕ) + 1 := by linarith [ha.2]
    have e2 : ((qj : ℕ) : ℝ) < (pj : ℕ) + 1 := by linarith [ha.1]
    exact Fin.ext (by norm_cast at e1 e2; omega)
  subst hj
  have ha0 : a = 0 := by linarith [p0.symm.trans h0]
  subst ha0
  have hb : b = 1 := by
    rcases mul_self_eq_one_iff.1 (show b * b = 1 by linarith) with hb | hb
    · exact hb
    · rw [hb] at h1; linarith
  subst hb
  refine ⟨rfl, PiLp.ext fun i => ?_⟩
  fin_cases i <;> simp [h0, h1, h2]

/-- The top point of a longitude lies on it and in the cut through its hole. -/
lemma mem_circleShape_inter_cutPlane {q : Hole genera} {h : ℝ}
    (hh : h - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1) :
    (!₂[holeX q.1 q.2, 5 / 4, h] : EuclideanSpace ℝ (Fin 3)) ∈
      (circleShape q.1 q.2 h).curve ∩ cutPlane q.1 q.2 :=
  ⟨⟨0, 1, by norm_num, by simp [circleShape], by simp [circleShape], by simp [circleShape]⟩,
    rfl, by norm_num, hh⟩

variable (q : Hole genera)

/-- A stack of longitudes in the handlebodies crosses the cut through its hole transversally,
once in each loop, and misses the other cuts. -/
lemma exists_circleStack {n : ℕ} {h : Fin n → ℝ} (hh : ∀ i, h i - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1)
    (hinj : Injective h) :
    ∃ C : FramedLink (𝓡 3) (standardHandlebodyUnion genera),
      (inSpace C).support = (⋃ i, (longitudeKind q.1 q.2).support (circleShape q.1 q.2 (h i))) ∧
        (∀ p, p ≠ q → Disjoint (inSpace C).image (cutPlane p.1 p.2)) ∧
        ((inSpace C).image ∩ cutPlane q.1 q.2).encard = n ∧
        IsTransversalAt q (inSpace C) := by
  let S : Fin n → LoopShape := fun i => circleShape q.1 q.2 (h i)
  have hsep : LoopShape.IsSeparated S := fun i j hij => disjoint_left.2 fun x hi hj => by
    obtain ⟨_, _, -, -, -, hi⟩ := hi
    obtain ⟨_, _, -, -, -, hj⟩ := hj
    exact hij (hinj (hi.symm.trans hj))
  obtain ⟨C, hC⟩ := exists_inSpace_eq (genera := genera) (K := LoopShape.link S hsep) <| by
    rw [LoopShape.image_link]
    refine iUnion_subset fun i => ?_
    simpa [longitudeKind] using
      (longitudeKind q.1 q.2).image_subset (S := S i) ⟨h i, hh i, rfl⟩
  have himg : (inSpace C).image = ⋃ i, (S i).curve := by rw [hC, LoopShape.image_link]
  refine ⟨C, ?_, fun p hp => ?_, ?_, ?_⟩
  · rw [hC, LoopShape.support_link, image_iUnion]
    refine iUnion_congr fun i => ?_
    simp only [LoopKind.support, longitudeKind, tangentMap_id, image_id]
    rfl
  · rw [himg, disjoint_iUnion_left]
    exact fun i => disjoint_left.2 fun x hx hxp =>
      hp (eq_of_mem_circleShape_of_mem_cutPlane (hh i) hx hxp).1
  · have hpts : (inSpace C).image ∩ cutPlane q.1 q.2 =
        range fun i => (!₂[holeX q.1 q.2, 5 / 4, h i] : EuclideanSpace ℝ (Fin 3)) := by
      rw [himg, iUnion_inter]
      refine Subset.antisymm (iUnion_subset fun i x hx =>
        ⟨i, (eq_of_mem_circleShape_of_mem_cutPlane (hh i) hx.1 hx.2).2.symm⟩) ?_
      rintro _ ⟨i, rfl⟩
      exact mem_iUnion.2 ⟨i, mem_circleShape_inter_cutPlane (hh i)⟩
    have hf : Injective fun i => (!₂[holeX q.1 q.2, 5 / 4, h i] : EuclideanSpace ℝ (Fin 3)) :=
      fun i j e => hinj (by simpa using congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) e)
    rw [hpts, ← image_univ, hf.encard_image, encard_univ]
    simp
  · rw [hC]
    intro i t hmem
    have hcurve : (fun u => (LoopShape.link S hsep).curve i u 0) =
        fun u => holeX q.1 q.2 + 5 / 4 * cn u := funext fun u => by
      show ((S i).band u).proj 0 = _
      simp [S, LoopShape.band, circleShape, Skein.Closure.vband, Skein.Closure.lift]
    rw [hcurve, (((hasDerivAt_cn t).const_mul (5 / 4)).const_add _).deriv]
    have h1 : (1 : ℝ) < ((S i).band t).proj 1 := hmem.2.1
    have hb : ((S i).band t).proj 1 = 5 / 4 * sn t := by
      simp [S, LoopShape.band, circleShape, Skein.Closure.vband, Skein.Closure.lift]
    have hs : (0 : ℝ) < sn t := by rw [hb] at h1; linarith
    have := Real.pi_pos
    intro e
    nlinarith [mul_pos hs Real.pi_pos]

variable {q} {K : Type*} [CommRing K] {A : Kˣ}

/-- A power of an operator adding a longitude adds a stack of longitudes, which crosses the cut
through the hole transversally once in each loop and misses the other cuts. -/
lemma exists_pow_apply_eq_union {T : Module.End K (bhmvStateSpace K A genera)}
    (hT : (longitudeKind q.1 q.2).Adds T)
    (L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)) (k : ℕ) :
    ∃ (M C : FramedLink (𝓡 3) (standardHandlebodyUnion genera))
      (d : Disjoint C.image L.image),
      (T ^ k) (bhmvStateSpace.vector K A L) = bhmvStateSpace.vector K A M ∧
        M.IsIsotopic (C.union L d) ∧
        (inSpace M).image = (inSpace C).image ∪ (inSpace L).image ∧
        (∀ p, p ≠ q → Disjoint (inSpace C).image (cutPlane p.1 p.2)) ∧
        ((inSpace C).image ∩ cutPlane q.1 q.2).encard = k ∧ IsTransversalAt q (inSpace C) := by
  obtain ⟨δ, hδ, hδ2, hkey⟩ :=
    exists_margin q.1 q.2 (FramedLink.isCompact_image _) (image_inSpace_subset L)
  -- heights above the link
  let h : Fin k → ℝ := fun i => 2 * (q.1 : ℝ) + 1 - δ + δ * (((i : ℕ) + 1) / (k + 1))
  have hpos : ∀ i : Fin k, 0 < δ * (((i : ℕ) + 1) / ((k : ℝ) + 1)) := fun i => by positivity
  have hlt : ∀ i : Fin k, δ * (((i : ℕ) + 1) / ((k : ℝ) + 1)) < δ := fun i =>
    mul_lt_of_lt_one_right hδ ((div_lt_one (by positivity)).2 (by exact_mod_cast by omega))
  have hh : ∀ i, h i - 2 * (q.1 : ℝ) ∈ Ioo (0 : ℝ) 1 := fun i => by
    constructor <;> simp only [h] <;> linarith [hpos i, hlt i]
  have hmono : StrictMono h := fun i j hij => by
    have : ((i : ℕ) : ℝ) < (j : ℕ) := mod_cast hij
    simp only [h]
    gcongr
  have hbelow : ∀ i, (longitudeKind q.1 q.2).Avoids (circleShape q.1 q.2 (h i))
      (inSpace L).image := fun i x hx hz => by
    show x 2 < h i
    simp only [h]
    linarith [(hkey x hx hz).1.2, hpos i]
  obtain ⟨C, hCsupp, hCmiss, hCn, hCt⟩ := exists_circleStack q hh hmono.injective
  obtain ⟨M, hM, hTM⟩ := LoopKind.Adds.exists_apply_pow hT k (fun i => circleShape q.1 q.2 (h i))
    L (fun i => ⟨h i, hh i, rfl⟩) hbelow fun i j hij => by
      rintro x ⟨y, ⟨_, _, -, -, -, hy⟩, rfl⟩ -
      show y 2 < h i
      rw [hy]
      exact hmono hij
  have hCL : Disjoint (inSpace C).image (inSpace L).image := by
    rw [FramedLink.image, hCsupp, image_iUnion, disjoint_iUnion_left]
    intro i
    rw [LoopKind.proj_support]
    exact (longitudeKind q.1 q.2).disjoint ⟨h i, hh i, rfl⟩ (hbelow i)
  have d : Disjoint C.image L.image := by
    rw [← disjoint_image_iff Subtype.val_injective]
    simpa [inSpace, FramedLink.image_map] using hCL
  have hMsupp : (inSpace M).support = (inSpace C).support ∪ (inSpace L).support := by
    rw [hM, hCsupp]
  have hiso : M.IsIsotopic (C.union L d) := by
    refine FramedLink.isIsotopic_of_support_eq ?_
    refine (injective_tangentMap Subtype.val_injective
      (isOrientationPreserving_standardHandlebodyOrientation
        genera).injective_mfderiv).image_injective ?_
    rw [FramedLink.support_union, image_union]
    simpa [inSpace, FramedLink.support_map] using hMsupp
  have hMimg : (inSpace M).image = (inSpace C).image ∪ (inSpace L).image := by
    rw [FramedLink.image, FramedLink.image, FramedLink.image, hMsupp, image_union]
  exact ⟨M, C, d, hTM, hiso, hMimg, hCmiss, hCn, hCt⟩

/-- An odd power of an operator adding a longitude sends a link that crosses the cut an odd
number of times to one that crosses it an even number of times. -/
lemma pow_apply_vector_mem_iSup_cutSpan {S : Finset (Hole genera)} (hq : q ∉ S)
    {T : Module.End K (bhmvStateSpace K A genera)} (hT : (longitudeKind q.1 q.2).Adds T)
    {L : FramedLink (𝓡 3) (standardHandlebodyUnion genera)} (hS : MissesCuts S (inSpace L))
    (hL : IsTransversalAt q (inSpace L)) (hsign : L.windingSign (holeAngle q) = -1) {k : ℕ}
    (hk : Odd k) :
    (T ^ k) (bhmvStateSpace.vector K A L) ∈ ⨆ n, cutSpan q K A S n 1 := by
  obtain ⟨M, C, d, hTM, hiso, hMimg, hCmiss, hCn, hCt⟩ := exists_pow_apply_eq_union hT L k
  obtain ⟨m, hm⟩ := (finite_image_inter_cutPlane L hL).exists_encard_eq_coe
  rw [hTM]
  refine le_iSup (fun n => cutSpan q K A S n 1) (k + m) (Submodule.subset_span
    ⟨M, ⟨fun p hp => ?_, ?_, ?_⟩, rfl⟩)
  · rw [hMimg, disjoint_union_left]
    exact ⟨hCmiss p (ne_of_mem_of_not_mem hp hq), hS p hp⟩
  · rw [hMimg, union_inter_distrib_right]
    refine (encard_union_le _ _).trans ?_
    rw [hCn, hm]
    simp
  · rw [FramedLink.windingSign_eq_of_isIsotopic (continuous_holeAngle q) hiso,
      FramedLink.windingSign_union, windingSign_holeAngle_eq q C hCt hCn, hsign, hk.neg_one_pow]
    rfl

/-- If an odd colour of an operator adding a longitude round a hole is the identity, the links
missing given cuts are combinations of those that also cross the cut through the hole an even
number of times. -/
theorem freeSpan_le_iSup_cutSpan {S : Finset (Hole genera)} (hq : q ∉ S) {p : ℕ} (hp : Odd p)
    {T : Module.End K (bhmvStateSpace K A genera)} (hT : (longitudeKind q.1 q.2).Adds T)
    (hcol : aeval T (Chebyshev.S K ((p : ℤ) - 2)) = 1) :
    freeSpan K A S ≤ ⨆ n, cutSpan q K A S n 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨L₀, hL₀, rfl⟩
  obtain ⟨L, hiso, hS, hL⟩ := exists_transversal L₀ q hL₀
  rw [SetLike.mem_coe, show bhmvStateSpace.vector K A L₀ = bhmvStateSpace.vector K A L from
    congrArg Submodule.Quotient.mk (SkeinModule.mk_eq_mk_of_isIsotopic hiso)]
  obtain ⟨m, hm⟩ := (finite_image_inter_cutPlane L hL).exists_encard_eq_coe
  rcases Int.units_eq_one_or (L.windingSign (holeAngle q)) with hs | hs
  · exact le_iSup (fun n => cutSpan q K A S n 1) m
      (Submodule.subset_span ⟨L, ⟨hS, hm.le, hs⟩, rfl⟩)
  · rw [show bhmvStateSpace.vector K A L =
        aeval T (Chebyshev.S K ((p : ℤ) - 2)) (bhmvStateSpace.vector K A L) by rw [hcol]; rfl,
      aeval_eq_sum_range, LinearMap.sum_apply]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [LinearMap.smul_apply]
    by_cases hc : (Chebyshev.S K ((p : ℤ) - 2)).coeff k = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · refine Submodule.smul_mem _ _ (pow_apply_vector_mem_iSup_cutSpan hq hT hS hL hs ?_)
      rw [← Chebyshev.map_S (Int.castRingHom K), coeff_map] at hc
      obtain ⟨a, ha⟩ := two_dvd_of_coeff_chebyshevS_ne_zero ((p : ℤ) - 2) k
        fun e => hc (by rw [e, map_zero])
      obtain ⟨b, rfl⟩ := hp
      exact Nat.odd_iff.2 (by omega)

end Canon.BHMVPlanar
