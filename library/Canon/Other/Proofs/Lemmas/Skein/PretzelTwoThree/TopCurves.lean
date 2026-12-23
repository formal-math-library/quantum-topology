import Canon.Other.Proofs.Lemmas.CharacterVariety.PretzelTwoThree.Traces
import Canon.Other.Proofs.Lemmas.Knot.PretzelTwoThree.TopShadow
import Canon.Other.Proofs.Lemmas.Skein.PretzelTwoThree.CoreLink

/-!
# Loops of the top level beside the cores in the twice-punctured disc

A shadow that winds `K` times in the class `d`, beside circles of generic radii, has regular
shadow. With `k` of the `m` circles inside the radius of the right puncture it meets the ray
`m + K` times and the segment `k + K - d` times, so it lies in the span of the monomials with
these bounds, and its word is `(w a) ^ d * w ^ (K - d)`. The three shadows that resolve the curled
curve of the second relation give its trace equation.

## Main definitions

* `Canon.PretzelTwoThree.topLink`: the link of the circles and a shadow.

## Main results

* `Canon.PretzelTwoThree.mk_topLink_mem_span`
* `Canon.PretzelTwoThree.map_symm_mk_topLink_relation`
* `Canon.PretzelTwoThree.mk_map_union_topLink_isFramingMultiple`
* `Canon.PretzelTwoThree.exists_topShadows`
-/

noncomputable section

open Real Set Function MvPolynomial
open scoped Manifold ContDiff MatrixGroups
open Canon.Skein Canon.Skein.TwicePuncturedDisc Canon.AxisPunctures

namespace Canon.PretzelTwoThree

variable {m K d : ℕ} {a : ℤ} {h : ℝ → ℝ} {c : Fin m → ℝ}

/-- The circles avoid the radii of the crossings of the shadow and of its points on the axis. -/
def IsApart (c : Fin m → ℝ) (h : ℝ → ℝ) : Prop :=
  ∀ i t, shadowRadius t = c i → (∀ j : ℤ, 2 * h t ≠ j) ∧ ∀ k : ℤ, h t - h (-t) ≠ k

lemma IsShadow.add_int (hh : IsShadow K d a h) (t : ℝ) (j : ℤ) : h (t + j) = h t + j * K := by
  have := hh.isGraph.add_int t j
  simp [shadowGraph, mul_add, mul_comm (2 * π) (j : ℝ), sin_add_int_mul_two_pi] at this
  linarith

/-- At the angles of a quarter turn the shadow is off the angles one half. -/
lemma IsShadow.avoids (hh : IsShadow K d a h) (t : ℝ) (ht : shadowRadius t = 4 / 5) (k : ℤ) :
    h t ≠ 1 / 2 + k := by
  intro e
  obtain ⟨i, hi⟩ := cos_eq_zero_iff.1 (shadowRadius_eq_iff.1 ht)
  have ht' : t = (2 * (i : ℝ) + 1) / 4 := mul_left_cancel₀ two_pi_pos.ne' (by rw [hi]; ring)
  rcases i.even_or_odd' with ⟨l, rfl | rfl⟩
  · rw [ht', show (2 * ((2 * l : ℤ) : ℝ) + 1) / 4 = 1 / 4 + (l : ℝ) by push_cast; ring,
      hh.add_int] at e
    exact int_add_ne_of_mem (c := 1 / 2) (m := a) (k := k - l * K)
      ⟨hh.quarter.1, by linarith [hh.quarter.2]⟩ (by push_cast; linarith)
  · rw [ht', show (2 * ((2 * l + 1 : ℤ) : ℝ) + 1) / 4 = 3 / 4 + (l : ℝ) by push_cast; ring,
      hh.add_int] at e
    exact int_add_ne_of_mem (c := 1 / 2) (x := h (3 / 4)) (m := a + d) (k := k - l * K)
      ⟨by push_cast; linarith [hh.threeQuarters.1], by push_cast; linarith [hh.threeQuarters.2]⟩
      (by push_cast; linarith)

lemma IsShadow.isAnnulusLoop (hh : IsShadow K d a h) : IsAnnulusLoop h shadowRadius K where
  continuous := hh.smooth.continuous
  continuous_radius := contDiff_shadowRadius.continuous
  add_one := hh.add_one
  periodic := shadowRadius_periodic
  radius_mem := shadowRadius_mem
  avoids := hh.avoids

/-- The shadow passes the angles one half first on the outer turns. -/
lemma IsShadow.passesHalves (hh : IsShadow K d a h) (hdK : d ≤ K) :
    PassesHalves h shadowRadius (a + d - K + 1) K (K - d) := by
  intro i hi t ht
  obtain ⟨q1, q2⟩ := hh.quarter
  obtain ⟨r1, r2⟩ := hh.threeQuarters
  have hm : h (-1 / 4) = h (3 / 4) - K := by
    have := hh.add_int (3 / 4) (-1)
    rw [show (3 / 4 : ℝ) + ((-1 : ℤ) : ℝ) = -1 / 4 by norm_num] at this
    push_cast at this
    linarith
  push_cast at ht
  split_ifs with hlt
  · rw [shadowRadius_lt_iff]
    have hle : (i : ℝ) + 1 ≤ K - d := by
      have : ((i + 1 : ℕ) : ℝ) ≤ ((K - d : ℕ) : ℝ) := Nat.cast_le.2 hlt
      rw [Nat.cast_sub hdK] at this
      push_cast at this
      linarith
    have t1 : -1 / 4 < t := hh.strictMono.lt_iff_lt.1 (by
      rw [ht, hm]; linarith [Nat.cast_nonneg (α := ℝ) i])
    have t2 : t < 1 / 4 := hh.strictMono.lt_iff_lt.1 (by rw [ht]; linarith)
    exact cos_pos_of_mem_Ioo ⟨by nlinarith [pi_pos], by nlinarith [pi_pos]⟩
  · rw [lt_shadowRadius_iff]
    have hge : (K : ℝ) - d ≤ i := by
      have : ((K - d : ℕ) : ℝ) ≤ (i : ℝ) := Nat.cast_le.2 (not_lt.1 hlt)
      rwa [Nat.cast_sub hdK] at this
    have hiK : (i : ℝ) + 1 ≤ K := by exact_mod_cast hi
    have t1 : 1 / 4 < t := hh.strictMono.lt_iff_lt.1 (by rw [ht]; linarith)
    have t2 : t < 3 / 4 := hh.strictMono.lt_iff_lt.1 (by rw [ht]; linarith)
    exact cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [pi_pos]) (by nlinarith [pi_pos])

/-- A circle passes the angle one half once. -/
lemma IsCoreRadii.passesHalves (hc : IsCoreRadii c) (i : Fin m) :
    PassesHalves id (fun _ => c i) 0 1 (if c i < 4 / 5 then 1 else 0) := fun j hj t _ => by
  obtain rfl : j = 0 := by omega
  split_ifs with h1 h2
  · exact h1
  · simp at h2
  · exact lt_of_le_of_ne (not_lt.1 h1) (hc.ne i).symm

/-- Two points of one shadow over one point are one point, or a crossing. -/
lemma IsShadow.eq_or_crossing (hh : IsShadow K d a h) {s t : ℝ}
    (e : annulusPoint (h s) (shadowRadius s) = annulusPoint (h t) (shadowRadius t)) :
    (∃ k : ℤ, t = s + k) ∨ (∃ k : ℤ, t = -s + k) ∧ ∃ j : ℤ, h s - h (-s) = j := by
  obtain ⟨e₁, j, e₂⟩ := (annulusPoint_eq_iff (shadowRadius_mem s) (shadowRadius_mem t)).1 e
  obtain ⟨k, hk | hk⟩ := exists_int_of_shadowRadius_eq e₁
  · exact .inl ⟨k, hk⟩
  · refine .inr ⟨⟨k, hk⟩, k * K - j, ?_⟩
    rw [hk, hh.add_int] at e₂
    push_cast
    linarith

/-- The coordinates of the circles and of the shadow, the shadow last. -/
def topCoord (c : Fin m → ℝ) (h : ℝ → ℝ) : Fin (m + 1) → ℝ → ℝ × ℝ :=
  Fin.snoc (coreCoord c) fun t => annulusPoint (h t) (shadowRadius t)

/-- The heights of the circles and of the shadow. -/
def topHeight (m : ℕ) : Fin (m + 1) → ℝ → ℝ := Fin.snoc (fun _ _ => 1 / 2) shadowHeight

@[simp] lemma topCoord_castSucc (i : Fin m) : topCoord c h i.castSucc = coreCoord c i :=
  Fin.snoc_castSucc _ _ i

@[simp] lemma topCoord_last :
    topCoord c h (Fin.last m) = fun t => annulusPoint (h t) (shadowRadius t) :=
  Fin.snoc_last _ _

@[simp] lemma topHeight_castSucc (i : Fin m) : topHeight m i.castSucc = fun _ => 1 / 2 :=
  Fin.snoc_castSucc (α := fun _ => ℝ → ℝ) _ _ i

@[simp] lemma topHeight_last : topHeight m (Fin.last m) = shadowHeight :=
  Fin.snoc_last (α := fun _ => ℝ → ℝ) _ _

variable (hc : IsCoreRadii c) (hh : IsShadow K d a h)
include hc hh

omit hh in
lemma radius_eq_of_core_shadow {i : Fin m} {s t : ℝ}
    (e : coreCoord c i s = annulusPoint (h t) (shadowRadius t)) : shadowRadius t = c i :=
  ((annulusPoint_eq_iff (hc.mem_unit i) (shadowRadius_mem t)).1 e).1.symm

theorem isDiscLink_topCoord : IsDiscLink (topCoord c h) (topHeight m) := by
  have hcore := hc.isDiscLink
  have hkey : ∀ (i : Fin m) (s t : ℝ), coreCoord c i s = annulusPoint (h t) (shadowRadius t) →
      1 / 2 ≠ shadowHeight t := fun i s t e ez =>
    shadowRadius_notMem (shadowHeight_eq_half_iff.1 ez.symm)
      (radius_eq_of_core_shadow hc e ▸ hc.mem i)
  refine ⟨fun i => ?_, fun i => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_, fun i t => ?_,
    fun i j s t e ez => ?_, fun i t => ?_⟩
  · cases i using Fin.lastCases with
    | last => simpa using contDiff_annulusPoint hh.smooth contDiff_shadowRadius shadowRadius_mem
    | cast i => simpa using hcore.smooth i
  · cases i using Fin.lastCases with
    | last => simpa using contDiff_shadowHeight
    | cast i => simpa using hcore.smooth_height i
  · cases i using Fin.lastCases with
    | last => simpa using annulusPoint_mem (shadowRadius_mem t) (hh.avoids t)
    | cast i => simpa using hcore.mem i t
  · cases i using Fin.lastCases with
    | last => simpa using shadowHeight_mem t
    | cast i => simpa using hcore.height_mem i t
  · cases i using Fin.lastCases with
    | last =>
      simp only [topCoord_last]
      exact (annulusPoint_eq_iff (shadowRadius_mem _) (shadowRadius_mem t)).2
        ⟨shadowRadius_periodic t, -K, by rw [hh.add_one]; push_cast; ring⟩
    | cast i => simpa using hcore.periodic i t
  · cases i using Fin.lastCases with
    | last => simpa using shadowHeight_periodic t
    | cast i => simp
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [topCoord_last, topHeight_last] at e ez
        refine ⟨rfl, (hh.eq_or_crossing e).elim id fun ⟨⟨k, hk⟩, _⟩ => ?_⟩
        have hs := shadowHeight_eq_iff.1 ez
        rw [hk, show 2 * π * (-s + k) = -(2 * π * s) + (k : ℝ) * (2 * π) by ring,
          sin_add_int_mul_two_pi, sin_neg] at hs
        rcases sin_two_pi_mul_eq_zero_iff.1 (by linarith : sin (2 * π * s) = 0) with ⟨l, hl⟩ |
          ⟨l, hl⟩
        · exact ⟨k - 2 * l, by rw [hk, hl]; push_cast; ring⟩
        · exact ⟨k - 2 * l - 1, by rw [hk, hl]; push_cast; ring⟩
      | cast j =>
        simp only [topCoord_last, topCoord_castSucc, topHeight_last, topHeight_castSucc] at e ez
        exact absurd ez.symm (hkey j t s e.symm)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [topCoord_last, topCoord_castSucc, topHeight_last, topHeight_castSucc] at e ez
        exact absurd ez (hkey i s t e)
      | cast j =>
        simp only [topCoord_castSucc] at e
        obtain ⟨rfl, hk⟩ := hcore.injective i j s t e rfl
        exact ⟨rfl, hk⟩
  · cases i using Fin.lastCases with
    | last =>
      simp only [topCoord_last]
      obtain ⟨ρ', hρ, -⟩ := exists_hasDerivAt_shadowRadius t
      exact deriv_annulusPoint_ne_zero ((hh.smooth.differentiable (by simp)) t).hasDerivAt hρ
        (shadowRadius_mem t) (.inl (hh.turning t).ne')
    | cast i => simpa using hcore.immersion i t

/-- The circles with the shadow, framed vertically. -/
def topLink : FramedLink discModel (twicePuncturedDisc × openUnitInterval) :=
  discLink 1 one_ne_zero (isDiscLink_topCoord hc hh)

lemma curve_topLink_castSucc (i : Fin m) (t : ℝ) :
    (topLink hc hh).curve (Fin.castSucc i) t = (coreLink hc).curve i t := by
  show (toDisc _, Skein.Torus.toHeight _) = (toDisc _, Skein.Torus.toHeight _)
  simp

lemma curve_topLink_last (t : ℝ) :
    (topLink hc hh).curve (Fin.last m) t =
      spaceToDisc (topDiscPoint (graphLoop (shadowGraph h) t)) := by
  show (toDisc _, Skein.Torus.toHeight _) = _
  rw [topDiscPoint_graphLoop]
  simp [spaceToDisc, annulusPoint, annulusCoord]

/-- The link goes to the union of the image of the circles and the straight band on the graph, up to
a power of `-A³`. -/
theorem mk_map_union_topLink_isFramingMultiple {n : ℤ}
    {ν : FramedLink (𝓡 3) (modelKnot n).sphereComplement}
    (hν : IsStraightBand n ν (levelCurve (18 / 100) (graphLoop (shadowGraph h))))
    (hd : Disjoint ((coreLink hc).map (contMDiff_handlebodyEmbedding n)
      (injective_handlebodyEmbedding n)
      (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).image ν.image)
    {R : Type*} [CommRing R] (A : Rˣ) :
    Skein.IsFramingMultiple (modelKnot n).complementOrientation R A
      (SkeinModule.mk (modelKnot n).complementOrientation R A
        (((coreLink hc).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv).union ν hd))
      (SkeinModule.mk (modelKnot n).complementOrientation R A
        ((topLink hc hh).map (contMDiff_handlebodyEmbedding n) (injective_handlebodyEmbedding n)
          (isOrientationPreserving_handlebodyEmbedding n).injective_mfderiv)) :=
  mk_map_union_isFramingMultiple hh.isGraph.isLevelLoop.free (D := topLink hc hh)
    (D₀ := coreLink hc) finSumFinEquiv (curve_topLink_castSucc hc hh)
    (curve_topLink_last hc hh) hν hd A

theorem isRegularShadow_topLink (hap : IsApart c h) :
    (topLink hc hh).IsRegularShadow 𝓘(ℝ, ℝ × ℝ)
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc) := by
  have hd := fun t => ((hh.smooth.differentiable (by simp)) t).hasDerivAt
  have hcs : ∀ (i : Fin m) (s t : ℝ), coreCoord c i s = annulusPoint (h t) (shadowRadius t) →
      LinearIndependent ℝ ![deriv (coreCoord c i) s,
        deriv (fun t => annulusPoint (h t) (shadowRadius t)) t] := fun i s t e => by
    obtain ⟨ρ', hρ, hne⟩ := exists_hasDerivAt_shadowRadius t
    refine linearIndependent_deriv_annulusPoint (hasDerivAt_id s) (hasDerivAt_const s (c i))
      (hc.mem_unit i) (hd t) hρ e (shadowRadius_mem t) ?_
    rw [one_mul, mul_zero, sub_zero]
    exact hne fun h0 => shadowRadius_notMem h0 (radius_eq_of_core_shadow hc e ▸ hc.mem i)
  refine isRegularShadow_discLink one_ne_zero _ (fun i j s t e hne => ?_)
    fun i j k r s t e e' => ?_
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        simp only [topCoord_last, topHeight_last] at e hne ⊢
        rcases hh.eq_or_crossing e with ⟨k, rfl⟩ | ⟨⟨k, rfl⟩, -⟩
        · refine absurd (shadowHeight_eq_iff.2 ?_) hne
          rw [show 2 * π * (s + k) = 2 * π * s + (k : ℝ) * (2 * π) by ring, sin_add_int_mul_two_pi]
        · obtain ⟨ρs, hs, hns⟩ := exists_hasDerivAt_shadowRadius s
          obtain ⟨ρt, ht, -⟩ := exists_hasDerivAt_shadowRadius (-s + k)
          have hρt : ρt = -ρs := by
            have hrefl : (fun x => shadowRadius (k - x)) = shadowRadius := funext fun x => by
              rw [show (k : ℝ) - x = -x + k by ring, ← shadowRadius_neg x]
              simpa using shadowRadius_periodic.int_mul k (-x)
            rw [show -s + (k : ℝ) = k - s by ring] at ht
            have h2 := ht.comp s (((hasDerivAt_id s).const_sub (k : ℝ)))
            replace h2 := h2.congr_of_eventuallyEq (f₁ := shadowRadius) (.of_eq hrefl.symm)
            linarith [h2.unique hs]
          refine linearIndependent_deriv_annulusPoint (hd s) hs (shadowRadius_mem s)
            (hd (-s + k)) ht e (shadowRadius_mem _) ?_
          have hsn : sin (2 * π * s) ≠ 0 := fun h0 => hne (shadowHeight_eq_iff.2 (by
            rw [show 2 * π * (-s + k) = -(2 * π * s) + (k : ℝ) * (2 * π) by ring,
              sin_add_int_mul_two_pi, sin_neg, h0, neg_zero]))
          rw [hρt, show deriv h s * -ρs - deriv h (-s + k) * ρs =
            -((deriv h s + deriv h (-s + k)) * ρs) by ring, neg_ne_zero]
          exact mul_ne_zero (add_pos (hh.turning s) (hh.turning _)).ne' (hns hsn)
      | cast j =>
        simp only [topCoord_last, topCoord_castSucc] at e ⊢
        exact LinearIndependent.pair_symm_iff.1 (hcs j t s e.symm)
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        simp only [topCoord_last, topCoord_castSucc] at e ⊢
        exact hcs i s t e
      | cast j =>
        simp only [topHeight_castSucc, ne_eq, not_true_eq_false] at hne
  · have hsin : ∀ {x y : ℝ}, (∃ l : ℤ, y = x + l) → shadowHeight x = shadowHeight y :=
      fun {x y} ⟨l, hl⟩ => shadowHeight_eq_iff.2 (by
        rw [hl, show 2 * π * (x + l) = 2 * π * x + (l : ℝ) * (2 * π) by ring,
          sin_add_int_mul_two_pi])
    have hcore : ∀ {i : Fin m} {x y z : ℝ}, coreCoord c i x = annulusPoint (h y) (shadowRadius y) →
        annulusPoint (h y) (shadowRadius y) = annulusPoint (h z) (shadowRadius z) →
        shadowHeight y = shadowHeight z := fun {i x y z} e₁ e₂ =>
      (hh.eq_or_crossing e₂).elim hsin fun ⟨_, l, hl⟩ =>
        absurd hl ((hap i y (radius_eq_of_core_shadow hc e₁)).2 l)
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last =>
        cases k using Fin.lastCases with
        | last =>
          simp only [topCoord_last, topHeight_last] at e e' ⊢
          rcases hh.eq_or_crossing e with hs | ⟨⟨l, hl⟩, -⟩
          · exact .inl (hsin hs)
          rcases hh.eq_or_crossing e' with ht | ⟨⟨l', hl'⟩, -⟩
          · exact .inr (.inl (hsin ht))
          exact .inr (.inr (hsin ⟨l' - l, by rw [hl, hl']; push_cast; ring⟩))
        | cast k =>
          simp only [topCoord_last, topCoord_castSucc, topHeight_last] at e e' ⊢
          exact .inl (hcore e'.symm e)
      | cast j =>
        cases k using Fin.lastCases with
        | last =>
          simp only [topCoord_last, topCoord_castSucc, topHeight_last] at e e' ⊢
          exact .inr (.inl (hcore e.symm e'))
        | cast k =>
          exact .inr (.inr (by simp))
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        cases k using Fin.lastCases with
        | last =>
          simp only [topCoord_last, topCoord_castSucc, topHeight_last] at e e' ⊢
          exact .inr (.inr (hcore e (e.symm.trans e')))
        | cast k => exact .inr (.inl (by simp))
      | cast j => exact .inl (by simp)

/-- No crossing lies on the ray or on the segment. -/
theorem disjoint_shadowCrossings_topLink (hap : IsApart c h) :
    Disjoint ((topLink hc hh).shadowCrossings
      (Prod.fst : twicePuncturedDisc × openUnitInterval → twicePuncturedDisc))
      (leftRay ∪ middleSegment) := by
  have hD := isDiscLink_topCoord hc hh
  rw [disjoint_left]
  rintro _ ⟨y, hy, z, hz, hne, rfl, e⟩ hx
  obtain ⟨i, s, rfl⟩ := FramedLink.mem_image.1 hy
  obtain ⟨j, t, rfl⟩ := FramedLink.mem_image.1 hz
  have eV : topCoord c h i s = topCoord c h j t := by
    rw [← coe_toDisc (hD.mem i s), ← coe_toDisc (hD.mem j t)]
    exact congrArg Subtype.val e.symm
  have eZ : topHeight m i s ≠ topHeight m j t := fun eZ => hne (by
    show (toDisc _, Skein.Torus.toHeight _) = (toDisc _, Skein.Torus.toHeight _)
    rw [eV, eZ])
  have half : ∀ {u : ℝ}, toDisc (annulusPoint (h u) (shadowRadius u)) ∈ leftRay ∪ middleSegment →
      ∃ l : ℤ, 2 * h u = l := fun {u} hu => by
    rcases hu with hu | hu
    · obtain ⟨l, hl⟩ := (toDisc_annulusPoint_mem_leftRay_iff (shadowRadius_mem u)
        (hh.avoids u)).1 hu
      exact ⟨2 * l, by rw [hl]; push_cast; ring⟩
    · obtain ⟨-, l, hl⟩ := (toDisc_annulusPoint_mem_middleSegment_iff (shadowRadius_mem u)
        (hh.avoids u)).1 hu
      exact ⟨2 * l + 1, by rw [hl]; push_cast; ring⟩
  change toDisc (topCoord c h i s) ∈ _ at hx
  cases i using Fin.lastCases with
  | last =>
    rw [topCoord_last] at eV hx
    obtain ⟨l, hl⟩ := half hx
    cases j using Fin.lastCases with
    | last =>
      simp only [topCoord_last, topHeight_last] at eV eZ
      rcases hh.eq_or_crossing eV with ⟨k, rfl⟩ | ⟨-, hj⟩
      · exact eZ (shadowHeight_eq_iff.2 (by
          rw [show 2 * π * (s + k) = 2 * π * s + (k : ℝ) * (2 * π) by ring,
            sin_add_int_mul_two_pi]))
      · exact hh.generic s hj l hl
    | cast j =>
      rw [topCoord_castSucc] at eV
      exact (hap j s (radius_eq_of_core_shadow hc eV.symm)).1 l hl
  | cast i =>
    cases j using Fin.lastCases with
    | last =>
      rw [eV, topCoord_last] at hx
      obtain ⟨l, hl⟩ := half hx
      simp only [topCoord_last, topCoord_castSucc] at eV
      exact (hap i t (radius_eq_of_core_shadow hc eV)).1 l hl
    | cast j => simp at eZ

/-- The link lies in the span of the monomials that its crossings with the ray and with the
segment allow. -/
theorem mk_topLink_mem_span (hap : IsApart c h) (hK : K ≠ 0) (hdK : d ≤ K) (R : Type*) [CommRing R]
    (A : Rˣ) :
    SkeinAlgebra.mk orientation R A (topLink hc hh) ∈ Submodule.span R (loopMonomial R A ''
      {n | n 0 + n 2 ≤ m + K ∧ n 0 + n 2 ≡ m + K [MOD 2] ∧
        n 0 + n 1 ≤ (Finset.univ.filter fun i => c i < 4 / 5).card + (K - d)}) := by
  obtain ⟨hray, hseg⟩ := encard_annulusLoop_inter_le hh.isAnnulusLoop hh.strictMono hK
    (hh.passesHalves hdK)
  have hcore := fun i => encard_annulusLoop_inter_le (hc.isAnnulusLoop i) strictMono_id one_ne_zero
    (hc.passesHalves i)
  have hshadow : (topLink hc hh).shadow =
      (⋃ i, range (annulusLoop id fun _ => c i)) ∪ range (annulusLoop h shadowRadius) := by
    ext x
    simp only [FramedLink.mem_shadow, mem_union, mem_iUnion, mem_range]
    constructor
    · rintro ⟨i, t, rfl⟩
      cases i using Fin.lastCases with
      | last => exact .inr ⟨t, congrArg toDisc (congrFun topCoord_last t).symm⟩
      | cast i => exact .inl ⟨i, t, congrArg toDisc (congrFun (topCoord_castSucc i) t).symm⟩
    · rintro (⟨i, t, rfl⟩ | ⟨t, rfl⟩)
      · exact ⟨Fin.castSucc i, t, congrArg toDisc (congrFun (topCoord_castSucc i) t)⟩
      · exact ⟨Fin.last m, t, congrArg toDisc (congrFun topCoord_last t)⟩
  have count : ∀ (O : Set twicePuncturedDisc) (k : Fin m → ℕ) (k' : ℕ),
      (∀ i, (range (annulusLoop id fun _ => c i) ∩ O).encard ≤ k i) →
      (range (annulusLoop h shadowRadius) ∩ O).encard ≤ k' →
      ((topLink hc hh).shadow ∩ O).encard ≤ ((∑ i, k i) + k' : ℕ) := fun O k k' hk hk' => by
    rw [hshadow, union_inter_distrib_right, iUnion_inter, Nat.cast_add, Nat.cast_sum]
    refine (encard_union_le _ _).trans (add_le_add (le_trans ?_
      (Finset.sum_le_sum fun i _ => hk i)) hk')
    simpa using Set.encard_iUnion_le_of_fintype
      (s := fun i => range (annulusLoop id fun _ => c i) ∩ O)
  refine mk_mem_span_loopMonomial R A _ (isRegularShadow_topLink hc hh hap)
    (disjoint_shadowCrossings_topLink hc hh hap) ?_ ?_ ?_
  · refine (count leftRay (fun _ => 1) K (fun i => (hcore i).1) hray).trans_eq ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
  · refine (count middleSegment (fun i => if c i < 4 / 5 then 1 else 0) (K - d)
      (fun i => (hcore i).2) hseg).trans_eq ?_
    rw [Finset.card_filter]
  · show ∏ i : Fin (m + 1), _ = _
    rw [Fin.prod_univ_castSucc, pow_add]
    congr 1
    · rw [Finset.prod_congr rfl fun i _ => ?_, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      rw [← pow_one (-1 : ℤˣ), ← loopSign_left_annulusLoop (hc.isAnnulusLoop i)]
      congr 1
      funext t
      show punctureDirection _ (toDisc (topCoord c h i.castSucc t)) = _
      rw [topCoord_castSucc]
      rfl
    · rw [← loopSign_left_annulusLoop hh.isAnnulusLoop]
      congr 1
      funext t
      show punctureDirection _ (toDisc (topCoord c h (Fin.last m) t)) = _
      rw [topCoord_last]
      rfl

omit hh in
/-- The word of a circle. -/
lemma loopRepresents_core (i : Fin m) :
    LoopRepresents (fun t => toAxisPlane (annulusLoop id (fun _ => c i) t))
      (FreeGroup.lift (lasso 2)
        (if c i < 4 / 5 then FreeGroup.of 0 else FreeGroup.of 0 * FreeGroup.of 1)) := by
  have := loopRepresents_annulusLoop (J := 0) (m := if c i < 4 / 5 then 1 else 0)
    (hc.isAnnulusLoop i) strictMono_id one_ne_zero (by split_ifs <;> simp) (hc.passesHalves i)
  split_ifs at this ⊢ <;> simpa using this

/-- The value of the link at parameter `-1`. -/
theorem eval_map_symm_mk_topLink (hdK : d ≤ K) (hK : K ≠ 0) {R : Type*} [CommRing R] {A : Rˣ}
    (φ : R →+* ℂ) (hφ : φ A = -1)
    (e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A)
    (he₀ : e (X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift)
    (he₁ : e (X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift)
    (he₂ : e (X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift) (W V : SL(2, ℂ)) :
    eval ![-slTrace W, -slTrace V, -slTrace (W * V)]
        (map φ (e.symm (SkeinAlgebra.mk orientation R A (topLink hc hh)))) =
      (-slTrace W) ^ (Finset.univ.filter fun i => c i < 4 / 5).card *
        (-slTrace (W * V)) ^ (Finset.univ.filter fun i => 4 / 5 < c i).card *
          -slTrace ((W * V) ^ d * W ^ (K - d)) := by
  let g : Fin (m + 1) → FreeGroup (Fin 2) :=
    Fin.snoc (fun i => if c i < 4 / 5 then FreeGroup.of 0 else FreeGroup.of 0 * FreeGroup.of 1)
      ((FreeGroup.of 0 * FreeGroup.of 1) ^ d * FreeGroup.of 0 ^ (K - d))
  have hg : ∀ i : Fin (topLink hc hh).numComponents,
      LoopRepresents (fun t => toAxisPlane ((topLink hc hh).curve i t).1)
        (FreeGroup.lift (lasso 2) (g i)) := by
    intro (i : Fin (m + 1))
    show LoopRepresents (fun t => toAxisPlane (toDisc (topCoord c h i t))) _
    cases i using Fin.lastCases with
    | last =>
      rw [topCoord_last, show g (Fin.last m) = _ from Fin.snoc_last _ _]
      have := loopRepresents_annulusLoop hh.isAnnulusLoop hh.strictMono hK (Nat.sub_le K d)
        (hh.passesHalves hdK)
      rwa [Nat.sub_sub_self hdK] at this
    | cast i =>
      rw [topCoord_castSucc, show g i.castSucc = _ from Fin.snoc_castSucc _ _ i]
      exact loopRepresents_core hc i
  rw [eval_map, eval₂_symm_mk φ hφ e he₀ he₁ he₂ _ g hg W V]
  show ∏ i : Fin (m + 1), _ = _
  have hR : ∀ i, 4 / 5 < c i ↔ ¬c i < 4 / 5 := fun i =>
    ⟨fun h' => h'.not_gt, fun h' => lt_of_le_of_ne (not_lt.1 h') (hc.ne i).symm⟩
  rw [Fin.prod_univ_castSucc]
  simp only [g, Fin.snoc_castSucc, Fin.snoc_last, map_mul, map_pow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, hR]
  congr 1
  rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ fun i => c i < 4 / 5]
  congr 1 <;>
  · rw [Finset.prod_congr rfl fun i hi => ?_, Finset.prod_const]
    simp only [Finset.mem_filter] at hi
    simp [hi.2]

omit hh

/-- The three shadows of the second relation give its trace equation. -/
theorem map_symm_mk_topLink_relation {n : ℕ} (hn : 3 ≤ n) {b₁ b₂ b₃ : ℤ} {h₁ h₂ h₃ : ℝ → ℝ}
    (H₁ : IsShadow (n - 1) 2 b₁ h₁) (H₂ : IsShadow n 1 b₂ h₂) (H₃ : IsShadow n 2 b₃ h₃)
    {R : Type*} [CommRing R] {A : Rˣ} (φ : R →+* ℂ) (hφ : φ A = -1)
    (e : MvPolynomial (Fin 3) R ≃ₐ[R] SkeinAlgebra orientation R A)
    (he₀ : e (X 0) = SkeinAlgebra.mk orientation R A loopLeft.flatLift)
    (he₁ : e (X 1) = SkeinAlgebra.mk orientation R A loopRight.flatLift)
    (he₂ : e (X 2) = SkeinAlgebra.mk orientation R A loopOuter.flatLift) :
    map φ (e.symm (SkeinAlgebra.mk orientation R A (topLink hc H₁))) +
        X 1 * map φ (e.symm (SkeinAlgebra.mk orientation R A (topLink hc H₂))) +
        map φ (e.symm (SkeinAlgebra.mk orientation R A (topLink hc H₃))) =
      X 0 ^ (Finset.univ.filter fun i => c i < 4 / 5).card *
        X 2 ^ (Finset.univ.filter fun i => 4 / 5 < c i).card *
          relationPoly (n : ℤ) (-X 1) (-X 0) (-X 2) := by
  refine eq_of_eval_slTrace fun W V => ?_
  have ev : ∀ {K d : ℕ} {b : ℤ} {f : ℝ → ℝ} (H : IsShadow K d b f), d ≤ K → K ≠ 0 → _ :=
    fun H hdK hK => eval_map_symm_mk_topLink hc H hdK hK φ hφ e he₀ he₁ he₂ W V
  simp only [map_add, map_mul, map_pow, map_relationPoly]
  rw [ev H₁ (by omega) (by omega), ev H₂ (by omega) (by omega), ev H₃ (by omega) (by omega)]
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 3 := ⟨n - 3, by omega⟩
  have t := trace_relation_mul_a V W ((j + 3 : ℕ) : ℤ)
  rw [trace_mul_comm' V W, zpow_natCast] at t
  have hE : (W ^ (j + 3) * wordE V W * V).1.trace =
      V.1.trace * (W * V * W ^ (j + 2)).1.trace -
        ((W * V) ^ 2 * W ^ (j + 1)).1.trace := by
    rw [wordE, show W ^ (j + 3) * (V * W * V⁻¹ * W⁻¹ * V⁻¹) * V =
        (W⁻¹)⁻¹ * (W ^ (j + 2) * V * W * V⁻¹) * W⁻¹ by group, trace_inv_mul_mul, trace_mul_inv,
      show W ^ (j + 2) * V * W * V = W ^ (j + 1) * (W * V * (W * V)) by group,
      trace_mul_comm' (W ^ (j + 1)), sq, show W ^ (j + 2) * V * W = W ^ (j + 2) * (V * W) by group,
      trace_mul_comm' (W ^ (j + 2)), show W * V * W ^ (j + 2) = W * (V * W ^ (j + 2)) by group,
      trace_mul_comm' W, show V * W ^ (j + 2) * W = V * W * W ^ (j + 2) by group]
    ring
  have hF : (wordF V W * W ^ (j + 3) * V).1.trace = ((W * V) ^ 2 * W ^ j).1.trace := by
    rw [wordF, show V⁻¹ * W⁻¹ * V * W * V * W⁻¹ * W ^ (j + 3) * V =
        V⁻¹ * (W⁻¹ * (V * W * V * W ^ (j + 1)) * W) * V by group, trace_inv_mul_mul,
      trace_inv_mul_mul, sq, show W * V * (W * V) * W ^ j = W * (V * W * V * W ^ j) by group,
      trace_mul_comm' W, show V * W * V * W ^ j * W = V * W * V * W ^ (j + 1) by group]
  rw [hE, hF] at t
  simp only [show j + 3 - 1 = j + 2 by omega, show j + 3 - 2 = j + 1 by omega,
    show j + 2 - 2 = j by omega, pow_one, eval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, map_neg, neg_neg]
  simp only [slTrace] at t ⊢
  linear_combination ((-W.1.trace) ^ (Finset.univ.filter fun i => c i < 4 / 5).card *
    (-(W * V).1.trace) ^ (Finset.univ.filter fun i => 4 / 5 < c i).card) * t

omit hc

/-- For `n ≥ 3` there are the three shadows and circles apart from all three, with any numbers
inside and outside the radius of the right puncture. -/
theorem exists_topShadows {n : ℕ} (hn : 3 ≤ n) (k l : ℕ) (b₁ b₂ b₃ : ℤ) :
    ∃ (c : Fin (k + l) → ℝ) (h₁ h₂ h₃ : ℝ → ℝ), IsCoreRadii c ∧
      (Finset.univ.filter fun i => c i < 4 / 5).card = k ∧
      (Finset.univ.filter fun i => 4 / 5 < c i).card = l ∧
      (IsShadow (n - 1) 2 b₁ h₁ ∧ IsApart c h₁) ∧ (IsShadow n 1 b₂ h₂ ∧ IsApart c h₂) ∧
      (IsShadow n 2 b₃ h₃ ∧ IsApart c h₃) := by
  obtain ⟨h₁, H₁⟩ := exists_isShadow (K := n - 1) (d := 2) (by omega) (by omega) b₁
  obtain ⟨h₂, H₂⟩ := exists_isShadow (K := n) (d := 1) le_rfl (by omega) b₂
  obtain ⟨h₃, H₃⟩ := exists_isShadow (K := n) (d := 2) (by omega) (by omega) b₃
  let S : (ℝ → ℝ) → Set ℝ := fun f => shadowRadius ''
    ((fun t => 2 * f t) ⁻¹' range ((↑) : ℤ → ℝ) ∪
      (fun t => f t - f (-t)) ⁻¹' range ((↑) : ℤ → ℝ))
  have hS : ∀ {K d : ℕ} {b : ℤ} {f : ℝ → ℝ}, IsShadow K d b f → (S f).Countable := fun {K d b f} H
      => by
    refine (Countable.union ?_ ?_).image _
    · exact (countable_range _).preimage fun x y e =>
        H.strictMono.injective (mul_left_cancel₀ two_ne_zero e)
    · exact (countable_range _).preimage
        (StrictMono.injective (f := fun t => f t - f (-t)) fun x y hxy =>
          sub_lt_sub (H.strictMono hxy) (H.strictMono (neg_lt_neg hxy)))
  set B := S h₁ ∪ S h₂ ∪ S h₃
  have hB : B.Countable := ((hS H₁).union (hS H₂)).union (hS H₃)
  have hinf : ∀ {p q : ℝ}, p < q → (Ioo p q \ B).Infinite := fun {p q} hpq hf => by
    obtain ⟨x, hx, hxI⟩ := ((hB.union hf.countable).dense_compl ℝ).exists_mem_open isOpen_Ioo
      (nonempty_Ioo.2 hpq)
    exact hx (.inr ⟨hxI, fun hxB => hx (.inl hxB)⟩)
  let u := (hinf (show (2 / 3 : ℝ) < 4 / 5 by norm_num)).natEmbedding
  let v := (hinf (show (4 / 5 : ℝ) < 8 / 9 by norm_num)).natEmbedding
  let c : Fin (k + l) → ℝ := Fin.append (fun i => (u i : ℝ)) fun i => (v i : ℝ)
  have hu : ∀ i, c (Fin.castAdd l i) = u i := fun i => Fin.append_left _ _ i
  have hv : ∀ i, c (Fin.natAdd k i) = v i := fun i => Fin.append_right _ _ i
  have hu' : ∀ i, c (Fin.castAdd l i) < 4 / 5 := fun i => hu i ▸ (u i).2.1.2
  have hv' : ∀ i, 4 / 5 < c (Fin.natAdd k i) := fun i => hv i ▸ (v i).2.1.1
  have hB' : ∀ i, c i ∉ B := fun i => by
    induction i using Fin.addCases with
    | left i => exact hu i ▸ (u i).2.2
    | right i => exact hv i ▸ (v i).2.2
  have hap : ∀ {f}, S f ⊆ B → IsApart c f := fun {f} hf i t e =>
    ⟨fun j hj => hB' i (hf ⟨t, .inl ⟨j, hj.symm⟩, e⟩),
      fun j hj => hB' i (hf ⟨t, .inr ⟨j, hj.symm⟩, e⟩)⟩
  refine ⟨c, h₁, h₂, h₃, ⟨fun i j e => ?_, fun i => ?_, fun i => ?_⟩, ?_, ?_,
    ⟨H₁, hap fun x hx => .inl (.inl hx)⟩, ⟨H₂, hap fun x hx => .inl (.inr hx)⟩,
    ⟨H₃, hap fun x hx => .inr hx⟩⟩
  · induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j => rw [hu, hu] at e; rw [Fin.val_inj.1 (u.injective (Subtype.ext e))]
      | right j => linarith [hu' i, hv' j]
    | right i =>
      induction j using Fin.addCases with
      | left j => linarith [hu' j, hv' i]
      | right j => rw [hv, hv] at e; rw [Fin.val_inj.1 (v.injective (Subtype.ext e))]
  · induction i using Fin.addCases with
    | left i => exact hu i ▸ ⟨(u i).2.1.1, (u i).2.1.2.trans (by norm_num)⟩
    | right i => exact hv i ▸
        ⟨(show (2 / 3 : ℝ) < 4 / 5 by norm_num).trans (v i).2.1.1, (v i).2.1.2⟩
  · induction i using Fin.addCases with
    | left i => exact (hu' i).ne
    | right i => exact (hv' i).ne'
  · rw [Finset.card_filter, Fin.sum_univ_add]
    simp [hu', fun i => (hv' i).not_gt, -Finset.sum_boole]
  · rw [Finset.card_filter, Fin.sum_univ_add]
    simp [hv', fun i => (hu' i).not_gt, -Finset.sum_boole]

end Canon.PretzelTwoThree

end
