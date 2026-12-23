import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.Union
import Canon.Other.Proofs.Lemmas.Skein.MarkedDiagram
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.ShiftValue

/-!
# The value of a superposition

The value of a superposition is the product of the values: it is homotopic to the union of the two
links with the heights of the first above those of the second, whose slid tangle is a stack.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.shiftValue_mul`
-/

noncomputable section

open Set
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

open Skein

variable {S : MarkedSurface}

/-- The squashing keeps the signs of differences. -/
lemma sign_squash_sub (x y : ℝ) : SignType.sign (squash x - squash y) = SignType.sign (x - y) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [sign_neg (sub_neg.2 h), sign_neg (sub_neg.2 (squash_strictMono h))]
  · simp
  · rw [sign_pos (sub_pos.2 h), sign_pos (sub_pos.2 (squash_strictMono h))]

namespace Link

open Classical in
/-- The contribution of a pair of ends to the twist less the number of pairs plus twice the
inversions of the heights `h`. -/
def pairWeight (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) (a b : L.ends) : ℤ :=
  if L.endPoint a = L.endPoint b ∧ IsPositiveFrame (L.endPoint a) (L.endVec a) (L.endVec b) then
    ((SignType.sign (L.endHeight a - L.endHeight b) : SignType) : ℤ) - 1 +
      if h a.1.1 (endParam a.1.2) < h b.1.1 (endParam b.1.2) then 2 else 0
  else 0

lemma sum_pairWeight (L : Link S) (h : Fin L.numCurves → ℝ → ℝ) :
    ∑ a : L.ends, ∑ b : L.ends, L.pairWeight h a b =
      L.endpointTwist - L.numEndPairs + 2 * (L.inversions h).card := by
  classical
  rw [endpointTwist_eq_sum, numEndPairs, inversions, Finset.card_filter, Finset.card_filter,
    Fintype.sum_prod_type, Fintype.sum_prod_type, Nat.cast_sum, Nat.cast_sum, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Nat.cast_sum, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [pairWeight]
  split_ifs <;> first | (exfalso; tauto) | simp

end Link

open CurveDiagram (IsInGeneralPosition)

variable {X Y : Link S} (hG : X.toCurveDiagram.IsInGeneralPosition Y.toCurveDiagram)

/-- The union of two links, the first with all heights above those of the second. -/
def unionLink : Link S where
  toCurveDiagram := hG.union
  height := Fin.append (fun i t => squash (X.height i t) + 1) fun j t => squash (Y.height j t)
  continuous_height i := by
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact (contDiff_squash.continuous.comp (X.continuous_height i)).add continuous_const
    | right j =>
      simp only [Fin.append_right]
      exact contDiff_squash.continuous.comp (Y.continuous_height j)
  periodic_height i hi t := by
    induction i using Fin.addCases with
    | left i =>
      simp only [IsInGeneralPosition.union, Fin.append_left] at hi ⊢
      rw [X.periodic_height i hi t]
    | right j =>
      simp only [IsInGeneralPosition.union, Fin.append_right] at hi ⊢
      rw [Y.periodic_height j hi t]
  height_ne i j s hs t ht he hne := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [IsInGeneralPosition.union, Fin.append_left] at hs ht he ⊢
        exact fun e => X.height_ne i j s hs t ht he (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
          (squash_strictMono.injective (add_right_cancel e))
      | right j =>
        simp only [Fin.append_left, Fin.append_right]
        linarith [(squash_mem (X.height i s)).1, (squash_mem (Y.height j t)).2]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [Fin.append_left, Fin.append_right]
        linarith [(squash_mem (X.height j t)).1, (squash_mem (Y.height i s)).2]
      | right j =>
        simp only [IsInGeneralPosition.union, Fin.append_right] at hs ht he ⊢
        exact fun e => Y.height_ne i j s hs t ht he (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
          (squash_strictMono.injective e)

lemma image_unionLink : (unionLink hG).image = X.image ∪ Y.image := hG.image_union

lemma isStrandDirection_unionLink_left {i : Fin X.numCurves} {t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} :
    (unionLink hG).IsStrandDirection (Fin.castAdd _ i) t u ↔ X.IsStrandDirection i t u := by
  simp [CurveDiagram.IsStrandDirection, unionLink, IsInGeneralPosition.union]

lemma isStrandDirection_unionLink_right {j : Fin Y.numCurves} {t : ℝ}
    {u : EuclideanSpace ℝ (Fin 2)} :
    (unionLink hG).IsStrandDirection (Fin.natAdd _ j) t u ↔ Y.IsStrandDirection j t u := by
  simp [CurveDiagram.IsStrandDirection, unionLink, IsInGeneralPosition.union]

/-- The union has the crossing data of a superposition. -/
lemma unionLink_isOver (x : S.carrier) (u w : EuclideanSpace ℝ (Fin 2)) :
    (unionLink hG).IsOver x u w ↔
      X.IsOver x u w ∨ Y.IsOver x u w ∨ (u ∈ X.directions x ∧ w ∈ Y.directions x) := by
  constructor
  · rintro ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩
    induction i using Fin.addCases with
    | left i =>
      rw [isStrandDirection_unionLink_left] at hu
      simp only [unionLink, IsInGeneralPosition.union, Fin.append_left] at hs hi
      induction j using Fin.addCases with
      | left j =>
        rw [isStrandDirection_unionLink_left] at hw
        simp only [unionLink, IsInGeneralPosition.union, Fin.append_left] at ht hj hlt
        exact .inl ⟨i, s, hs, j, t, ht, hi, hj,
          squash_strictMono.lt_iff_lt.1 (lt_of_add_lt_add_right hlt), hu, hw⟩
      | right j =>
        rw [isStrandDirection_unionLink_right] at hw
        simp only [unionLink, IsInGeneralPosition.union, Fin.append_right] at ht hj
        exact .inr (.inr ⟨⟨i, s, hs, hi, hu⟩, ⟨j, t, ht, hj, hw⟩⟩)
    | right i =>
      rw [isStrandDirection_unionLink_right] at hu
      simp only [unionLink, IsInGeneralPosition.union, Fin.append_right] at hs hi
      induction j using Fin.addCases with
      | left j =>
        simp only [unionLink, IsInGeneralPosition.union, Fin.append_left, Fin.append_right] at hlt
        linarith [(squash_mem (X.height j t)).1, (squash_mem (Y.height i s)).2]
      | right j =>
        rw [isStrandDirection_unionLink_right] at hw
        simp only [unionLink, IsInGeneralPosition.union, Fin.append_right] at ht hj hlt
        exact .inr (.inl ⟨i, s, hs, j, t, ht, hi, hj, squash_strictMono.lt_iff_lt.1 hlt, hu, hw⟩)
  · rintro (⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩ |
      ⟨i, s, hs, j, t, ht, hi, hj, hlt, hu, hw⟩ | ⟨⟨i, s, hs, hi, hu⟩, ⟨j, t, ht, hj, hw⟩⟩)
    · exact ⟨Fin.castAdd _ i, s, by simpa [unionLink, IsInGeneralPosition.union] using hs,
        Fin.castAdd _ j, t, by simpa [unionLink, IsInGeneralPosition.union] using ht,
        by simpa [unionLink, IsInGeneralPosition.union] using hi,
        by simpa [unionLink, IsInGeneralPosition.union] using hj,
        by simpa [unionLink, IsInGeneralPosition.union] using squash_strictMono hlt,
        (isStrandDirection_unionLink_left hG).2 hu, (isStrandDirection_unionLink_left hG).2 hw⟩
    · exact ⟨Fin.natAdd _ i, s, by simpa [unionLink, IsInGeneralPosition.union] using hs,
        Fin.natAdd _ j, t, by simpa [unionLink, IsInGeneralPosition.union] using ht,
        by simpa [unionLink, IsInGeneralPosition.union] using hi,
        by simpa [unionLink, IsInGeneralPosition.union] using hj,
        by simpa [unionLink, IsInGeneralPosition.union] using squash_strictMono hlt,
        (isStrandDirection_unionLink_right hG).2 hu, (isStrandDirection_unionLink_right hG).2 hw⟩
    · refine ⟨Fin.castAdd _ i, s, by simpa [unionLink, IsInGeneralPosition.union] using hs,
        Fin.natAdd _ j, t, by simpa [unionLink, IsInGeneralPosition.union] using ht,
        by simpa [unionLink, IsInGeneralPosition.union] using hi,
        by simpa [unionLink, IsInGeneralPosition.union] using hj, ?_,
        (isStrandDirection_unionLink_left hG).2 hu, (isStrandDirection_unionLink_right hG).2 hw⟩
      simp only [unionLink, Fin.append_left, Fin.append_right]
      linarith [(squash_mem (X.height i s)).1, (squash_mem (Y.height j t)).2]

/-- Heights for the union from heights for the two links. -/
def unionHeight (hX : Fin X.numCurves → ℝ → ℝ) (hY : Fin Y.numCurves → ℝ → ℝ) :
    Fin (unionLink hG).numCurves → ℝ → ℝ :=
  Fin.append (fun i t => squash (hX i t) + 1) fun j t => squash (hY j t)

variable {hX : Fin X.numCurves → ℝ → ℝ} {hY : Fin Y.numCurves → ℝ → ℝ}

lemma isLinkHeight_unionHeight (HX : IsLinkHeight X hX) (HY : IsLinkHeight Y hY) :
    IsLinkHeight (unionLink hG) (unionHeight hG hX hY) where
  contDiffOn i := by
    induction i using Fin.addCases with
    | left i =>
      simpa [unionHeight, unionLink, IsInGeneralPosition.union] using
        (contDiff_squash.comp_contDiffOn (HX.contDiffOn i)).add contDiffOn_const
    | right j =>
      simpa [unionHeight, unionLink, IsInGeneralPosition.union, Function.comp_def] using
        contDiff_squash.comp_contDiffOn (HY.contDiffOn j)
  periodic i hi t := by
    induction i using Fin.addCases with
    | left i =>
      simp only [unionHeight, unionLink, IsInGeneralPosition.union, Fin.append_left] at hi ⊢
      rw [HX.periodic i hi t]
    | right j =>
      simp only [unionHeight, unionLink, IsInGeneralPosition.union, Fin.append_right] at hi ⊢
      rw [HY.periodic j hi t]
  crossing i j s hs t ht he hne := by
    have key : ∀ {p q r r' : ℝ}, 0 < (p - q) * (r - r') →
        0 < (squash p - squash q) * (squash r - squash r') := fun {p q r r'} h => by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨a, b⟩ | ⟨a, b⟩
      · exact mul_pos (sub_pos.2 (squash_strictMono (sub_pos.1 a)))
          (sub_pos.2 (squash_strictMono (sub_pos.1 b)))
      · exact mul_pos_of_neg_of_neg (sub_neg.2 (squash_strictMono (sub_neg.1 a)))
          (sub_neg.2 (squash_strictMono (sub_neg.1 b)))
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionHeight, unionLink, IsInGeneralPosition.union, Fin.append_left,
          add_sub_add_right_eq_sub] at hs ht he ⊢
        exact key (HX.crossing i j s hs t ht he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
      | right j =>
        simp only [unionHeight, unionLink, Fin.append_left, Fin.append_right]
        refine mul_pos ?_ ?_
        · linarith [(squash_mem (hX i s)).1, (squash_mem (hY j t)).2]
        · linarith [(squash_mem (X.height i s)).1, (squash_mem (Y.height j t)).2]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionHeight, unionLink, Fin.append_left, Fin.append_right]
        refine mul_pos_of_neg_of_neg ?_ ?_
        · linarith [(squash_mem (hX j t)).1, (squash_mem (hY i s)).2]
        · linarith [(squash_mem (X.height j t)).1, (squash_mem (Y.height i s)).2]
      | right j =>
        simp only [unionHeight, unionLink, IsInGeneralPosition.union, Fin.append_right]
          at hs ht he ⊢
        exact key (HY.crossing i j s hs t ht he fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
  end_ne i hi a j hj b he hne := by
    induction i using Fin.addCases with
    | left i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionHeight, unionLink, IsInGeneralPosition.union, Fin.append_left]
          at hi hj he ⊢
        exact fun e => HX.end_ne i hi a j hj b he (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
          (squash_strictMono.injective (add_right_cancel e))
      | right j =>
        simp only [unionHeight, Fin.append_left, Fin.append_right]
        linarith [(squash_mem (hX i (endParam a))).1, (squash_mem (hY j (endParam b))).2]
    | right i =>
      induction j using Fin.addCases with
      | left j =>
        simp only [unionHeight, Fin.append_left, Fin.append_right]
        linarith [(squash_mem (hX j (endParam b))).1, (squash_mem (hY i (endParam a))).2]
      | right j =>
        simp only [unionHeight, unionLink, IsInGeneralPosition.union, Fin.append_right]
          at hi hj he ⊢
        exact fun e => HY.end_ne i hi a j hj b he (fun hh => hne ⟨congrArg _ hh.1, hh.2⟩)
          (squash_strictMono.injective e)

namespace ShiftBoxes

variable (B : ShiftBoxes S)

/-- The stack of two slid tangles is isotopic to the slid tangle of the union. -/
lemma shiftTangle_union_isIsotopic (HX : IsLinkHeight X hX) (HY : IsLinkHeight Y hY) :
    (B.shiftTangle _ _ (isLinkHeight_unionHeight hG HX HY)).IsIsotopic
      ((B.shiftTangle X hX HX).stack (B.shiftTangle Y hY HY)) := by
  let U := unionLink hG
  let h : Fin U.numCurves → ℝ → ℝ := unionHeight hG hX hY
  have H : IsLinkHeight U h := isLinkHeight_unionHeight hG HX HY
  change (B.shiftTangle U h H).IsIsotopic _
  set α := B.shiftTangle U h H
  have hval : ∀ i t, h i t ∈ Ioo (0 : ℝ) 2 := fun i t => by
    induction i using Fin.addCases with
    | left i =>
      have := squash_mem (hX i t)
      simp only [h, unionHeight, Fin.append_left, mem_Ioo]
      constructor <;> linarith [this.1, this.2]
    | right j =>
      have := squash_mem (hY j t)
      simp only [h, unionHeight, Fin.append_right, mem_Ioo]
      constructor <;> linarith [this.1, this.2]
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun t => h i t / 2) (paramDomain (U.isArc i)) := fun i =>
    (H.contDiffOn i).div_const 2
  let idx : α.toTangle.Param → Fin U.numCurves × ℝ :=
    Sum.elim (fun a => (loopOf U a.1, a.2)) fun a => (arcOf U a.1, (a.2 : ℝ))
  have hdom : ∀ p, (idx p).2 ∈ paramDomain (U.isArc (idx p).1) := fun p => by
    rcases p with a | a
    · exact (congrArg paramDomain (loopOf_isArc U a.1)).ge (mem_univ a.2)
    · exact (congrArg paramDomain (arcOf_isArc U a.1)).ge a.2.2
  have hpt : ∀ p, α.toTangle.pointAt p = B.shiftBand U h (idx p).1 (idx p).2 := fun p => by
    rcases p with a | a <;> rfl
  let K : α.toTangle.Heights :=
    { loopHeight := fun i t => h (loopOf U i) t / 2
      loopLength := fun _ _ => 1 / 8
      arcHeight := fun i t => h (arcOf U i) t / 2
      arcLength := fun _ _ => 1 / 8
      contDiff_loopHeight := fun i => by
        have hd := hsm (loopOf U i)
        rw [loopOf_isArc U i] at hd
        exact contDiffOn_univ.1 hd
      contDiff_loopLength := fun _ => contDiff_const
      contDiffOn_arcHeight := fun i => by
        have hd := hsm (arcOf U i)
        rw [arcOf_isArc U i] at hd
        exact hd
      contDiffOn_arcLength := fun _ => contDiffOn_const
      periodic_loopHeight := fun i t => by simp only [H.periodic _ (loopOf_isArc U i) t]
      periodic_loopLength := fun _ _ => rfl
      loopHeight_mem := fun i t => by
        have := hval (loopOf U i) t
        constructor <;> linarith [this.1, this.2]
      arcHeight_mem := fun i t _ => by
        have := hval (arcOf U i) t
        constructor <;> linarith [this.1, this.2]
      loopLength_pos := fun _ _ => by norm_num
      arcLength_pos := fun _ _ _ => by norm_num
      mul_pos := fun p q hne hor => by
        rw [hpt, hpt] at hne hor ⊢
        have key := B.shiftBand_mul_pos H H (hdom p) (hdom q) hne hor
          fun hi a ha hj b hb hc hne' => by
            rw [ha, hb]
            exact mul_self_pos.2 (sub_ne_zero.2 (H.end_ne _ hi a _ hj b hc hne'))
        have hne2 : h (idx p).1 (idx p).2 ≠ h (idx q).1 (idx q).2 := fun e => by
          rw [e, sub_self, zero_mul] at key
          exact lt_irrefl _ key
        have key2 : 0 < (squash (h (idx p).1 (idx p).2) - squash (h (idx q).1 (idx q).2)) *
            (h (idx p).1 (idx p).2 / 2 - h (idx q).1 (idx q).2 / 2) := by
          rcases hne2.lt_or_gt with h1 | h1
          · exact mul_pos_of_neg_of_neg (sub_neg.2 (squash_strictMono h1)) (by linarith)
          · exact mul_pos (sub_pos.2 (squash_strictMono h1)) (by linarith)
        rcases p with a | a <;> rcases q with b | b <;> exact key2 }
  have hv := B.isVertical_shiftTangle H
  refine (Tangle.Heights.isIsotopic α K hv).trans _ _ _
    (StatedTangle.isIsotopic_of_support_eq ?_ fun z w _ => ?_)
  · show (K.tangle hv).support = _
    have hband : ∀ x hh : ℝ, ∀ z : S.punctured,
        heightMap (1/2) x (vertPoint z hh (1 / 4)) = vertPoint z (1 / 2 * hh + x) (1 / 8) :=
      fun x hh z =>
      framedPoint_ext rfl (Prod.ext rfl (show (1 / 2 : ℝ) * (1 / 4) = 1 / 8 by norm_num))
    have hsup : (K.tangle hv).support = ⋃ i : Fin (X.numCurves + Y.numCurves),
        (fun t => vertPoint (B.slidePunctured U.toCurveDiagram i t) (h i t / 2) (1 / 8)) ''
          paramDomain (U.isArc i) := by
      rw [← Tangle.range_pointAt]
      refine Subset.antisymm ?_ (iUnion_subset fun i => ?_)
      · rintro _ ⟨p, rfl⟩
        refine mem_iUnion.2 ⟨(idx p).1, (idx p).2, hdom p, ?_⟩
        refine ((K.pointAt_tangle hv p).trans ?_).symm
        rcases p with a | a <;> rfl
      · rintro _ ⟨t, ht, rfl⟩
        rcases hi : U.isArc i with _ | _
        · refine ⟨Sum.inl (Fintype.equivFin (LoopIndex U) ⟨i, hi⟩, t), ?_⟩
          refine (K.pointAt_tangle hv _).trans ?_
          show vertPoint (B.slidePunctured U.toCurveDiagram (loopOf U _) t) (h (loopOf U _) t / 2)
            (1 / 8) = _
          simp [loopOf]
        · refine ⟨Sum.inr (Fintype.equivFin (ArcIndex U) ⟨i, hi⟩, ⟨t, by
            rwa [hi] at ht⟩), ?_⟩
          refine (K.pointAt_tangle hv _).trans ?_
          show vertPoint (B.slidePunctured U.toCurveDiagram (arcOf U _) t) (h (arcOf U _) t / 2)
            (1 / 8) = _
          simp [arcOf]
    rw [hsup, StatedTangle.support_stack, B.support_shiftTangle, B.support_shiftTangle,
      image_iUnion, image_iUnion]
    have hleft : ∀ (i : Fin X.numCurves),
        (fun t => vertPoint (B.slidePunctured U.toCurveDiagram (Fin.castAdd _ i) t)
          (h (Fin.castAdd _ i) t / 2) (1 / 8)) '' paramDomain (U.isArc (Fin.castAdd _ i)) =
        heightMap (1/2) (1/2) '' (B.shiftBand X hX i '' paramDomain (X.isArc i)) := fun i => by
      rw [image_image]
      have hA : U.isArc (Fin.castAdd _ i) = X.isArc i := Fin.append_left _ _ i
      rw [hA]
      refine image_congr fun t _ => ?_
      rw [shiftBand, hband]
      congr 1
      · refine Subtype.ext ?_
        simp [slidePunctured, slideCurve, U, unionLink, IsInGeneralPosition.union]
      · simp [h, unionHeight]
        ring
    have hright : ∀ (j : Fin Y.numCurves),
        (fun t => vertPoint (B.slidePunctured U.toCurveDiagram (Fin.natAdd _ j) t)
          (h (Fin.natAdd _ j) t / 2) (1 / 8)) '' paramDomain (U.isArc (Fin.natAdd _ j)) =
        heightMap (1/2) 0 '' (B.shiftBand Y hY j '' paramDomain (Y.isArc j)) := fun j => by
      rw [image_image]
      have hA : U.isArc (Fin.natAdd _ j) = Y.isArc j := Fin.append_right _ _ j
      rw [hA]
      refine image_congr fun t _ => ?_
      rw [shiftBand, hband]
      congr 1
      · refine Subtype.ext ?_
        simp [slidePunctured, slideCurve, U, unionLink, IsInGeneralPosition.union]
      · simp [h, unionHeight]
        ring
    simp only [← hleft, ← hright]
    ext z
    simp only [mem_iUnion, mem_union]
    constructor
    · rintro ⟨i, hz⟩
      induction i using Fin.addCases with
      | left i => exact .inl ⟨i, hz⟩
      | right j => exact .inr ⟨j, hz⟩
    · rintro (⟨i, hz⟩ | ⟨j, hz⟩)
      exacts [⟨Fin.castAdd _ i, hz⟩, ⟨Fin.natAdd _ j, hz⟩]
  · obtain ⟨i, b⟩ := w
    induction i using Fin.addCases with
    | left i =>
      show Fin.append (fun _ _ => (1 : ℤˣ)) (fun _ _ => (1 : ℤˣ)) (Fin.castAdd _ i) b = 1
      rw [Fin.append_left]
    | right i =>
      show Fin.append (fun _ _ => (1 : ℤˣ)) (fun _ _ => (1 : ℤˣ)) (Fin.natAdd _ i) b = 1
      rw [Fin.append_right]

/-- The weights of the pairs of ends of the union add up to those of the two links. -/
lemma sum_pairWeight_unionLink (HX : IsShiftHeight B X hX) (HY : IsShiftHeight B Y hY) :
    ∑ a, ∑ b, (unionLink hG).pairWeight (unionHeight hG hX hY) a b =
      (X.endpointTwist - X.numEndPairs) + (Y.endpointTwist - Y.numEndPairs) := by
  classical
  let g : X.ends ⊕ Y.ends → (unionLink hG).ends := Sum.elim
    (fun c => ⟨(Fin.castAdd _ c.1.1, c.1.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Fin.append_left _ _ _).trans (CurveDiagram.isArc_of_mem_ends c)⟩⟩)
    fun c => ⟨(Fin.natAdd _ c.1.1, c.1.2), Finset.mem_filter.2 ⟨Finset.mem_univ _,
      (Fin.append_right _ _ _).trans (CurveDiagram.isArc_of_mem_ends c)⟩⟩
  have hg : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · intro x y e
      have e1 := congrArg (fun z : (unionLink hG).ends => z.1.1.val) e
      have e2 := congrArg (fun z : (unionLink hG).ends => z.1.2) e
      rcases x with c | c <;> rcases y with d | d <;> simp [g] at e1 e2
      · exact congrArg Sum.inl (Subtype.ext (Prod.ext (Fin.ext e1) e2))
      · have := c.1.1.isLt
        omega
      · have := d.1.1.isLt
        omega
      · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Fin.ext e1) e2))
    · rintro ⟨⟨i, b⟩, ha⟩
      have hi := CurveDiagram.isArc_of_mem_ends (D := (unionLink hG).toCurveDiagram) ⟨(i, b), ha⟩
      induction i using Fin.addCases with
      | left i =>
        exact ⟨.inl ⟨(i, b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Fin.append_left _ _ _).symm.trans hi⟩⟩, rfl⟩
      | right j =>
        exact ⟨.inr ⟨(j, b), Finset.mem_filter.2 ⟨Finset.mem_univ _,
          (Fin.append_right _ _ _).symm.trans hi⟩⟩, rfl⟩
  rw [← (Equiv.ofBijective g hg).sum_comp]
  simp only [Equiv.ofBijective_apply, fun a => ((Equiv.ofBijective g hg).sum_comp
    (fun b => (unionLink hG).pairWeight (unionHeight hG hX hY) a b)).symm, Fintype.sum_sum_type]
  have hXX : ∀ c d, (unionLink hG).pairWeight (unionHeight hG hX hY) (g (.inl c)) (g (.inl d)) =
      X.pairWeight hX c d := fun c d => by
    simp [g, Link.pairWeight, unionLink, unionHeight, IsInGeneralPosition.union,
      CurveDiagram.endPoint, CurveDiagram.endVec, Link.endHeight, squash_strictMono.lt_iff_lt,
      sign_squash_sub]
    congr 1
  have hYY : ∀ c d, (unionLink hG).pairWeight (unionHeight hG hX hY) (g (.inr c)) (g (.inr d)) =
      Y.pairWeight hY c d := fun c d => by
    simp [g, Link.pairWeight, unionLink, unionHeight, IsInGeneralPosition.union,
      CurveDiagram.endPoint, CurveDiagram.endVec, Link.endHeight, squash_strictMono.lt_iff_lt,
      sign_squash_sub]
    congr 1
  have hXY : ∀ c d, (unionLink hG).pairWeight (unionHeight hG hX hY) (g (.inl c)) (g (.inr d)) =
      0 := fun c d => by
    have h1 : squash (Y.height d.1.1 (endParam d.1.2)) <
        squash (X.height c.1.1 (endParam c.1.2)) + 1 := by
      linarith [(squash_mem (X.height c.1.1 (endParam c.1.2))).1,
        (squash_mem (Y.height d.1.1 (endParam d.1.2))).2]
    have h2 : ¬squash (hX c.1.1 (endParam c.1.2)) + 1 < squash (hY d.1.1 (endParam d.1.2)) := by
      linarith [(squash_mem (hX c.1.1 (endParam c.1.2))).1,
        (squash_mem (hY d.1.1 (endParam d.1.2))).2]
    simp [g, Link.pairWeight, unionLink, unionHeight, IsInGeneralPosition.union,
      Link.endHeight, sign_pos (sub_pos.2 h1), h2]
  have hYX : ∀ c d, (unionLink hG).pairWeight (unionHeight hG hX hY) (g (.inr c)) (g (.inl d)) =
      0 := fun c d => by
    have h1 : squash (Y.height c.1.1 (endParam c.1.2)) <
        squash (X.height d.1.1 (endParam d.1.2)) + 1 := by
      linarith [(squash_mem (X.height d.1.1 (endParam d.1.2))).1,
        (squash_mem (Y.height c.1.1 (endParam c.1.2))).2]
    have h2 : squash (hY c.1.1 (endParam c.1.2)) < squash (hX d.1.1 (endParam d.1.2)) + 1 := by
      linarith [(squash_mem (hX d.1.1 (endParam d.1.2))).1,
        (squash_mem (hY c.1.1 (endParam c.1.2))).2]
    simp [g, Link.pairWeight, unionLink, unionHeight, IsInGeneralPosition.union,
      Link.endHeight, sign_neg (sub_neg.2 h1), h2]
  simp only [hXX, hYY, hXY, hYX, Finset.sum_const_zero, add_zero, zero_add,
    Link.sum_pairWeight, B.inversions_eq_empty HX, B.inversions_eq_empty HY, Finset.card_empty,
    Nat.cast_zero, mul_zero]

/-- The value of a superposition is the product of the values. -/
theorem shiftValue_mul {R : Type*} [CommRing R] (v : Rˣ) {L : Link S}
    (h : Link.IsSuperposition X Y L) :
    B.shiftValue v X * B.shiftValue v Y = B.shiftValue v L := by
  obtain ⟨hu, ho⟩ := h
  have hG := hu.isInGeneralPosition
  have hU : L.IsHomotopic (unionLink hG) := .of_eq (hu.1.trans (image_unionLink hG).symm) <|
    funext fun x => funext₂ fun u w => propext ((ho x u w).trans (unionLink_isOver hG x u w).symm)
  obtain ⟨GX, hGX⟩ := exists_shiftField B X
  obtain ⟨GY, hGY⟩ := exists_shiftField B Y
  have HX := hGX.isShiftHeight
  have HY := hGY.isShiftHeight
  rw [B.shiftValue_eq_of_isHomotopic v hU,
    B.shiftValue_eq_smul_mk v (isLinkHeight_unionHeight hG HX.toIsLinkHeight HY.toIsLinkHeight),
    ReducedStatedSkeinAlgebra.mk_congr
      (B.shiftTangle_union_isIsotopic hG HX.toIsLinkHeight HY.toIsLinkHeight),
    ← Link.sum_pairWeight, B.sum_pairWeight_unionLink hG HX HY,
    B.shiftValue_eq_smul_mk_of_order v HX, B.shiftValue_eq_smul_mk_of_order v HY,
    smul_mul_smul_comm,
    ReducedStatedSkeinAlgebra.mk_mul_mk, ← Units.val_mul, ← zpow_add]

end ShiftBoxes

end Canon.MarkedSurface
