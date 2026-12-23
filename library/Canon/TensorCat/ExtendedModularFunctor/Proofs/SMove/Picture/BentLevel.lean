/-
Drawings of bent coupons with level bases, and interpolation between them.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.PresentedVal
import Canon.Lemmas.RibbonGraph.PlanarDrawing
import Canon.TensorCat.ExtendedModularFunctor.Proofs.SMove.Picture.BentCoupon

/-!
# Level drawings of a bent coupon

In a drawing with level bases of a bent coupon the two sides of the turn keep their order at
every height, and so do the free side and the rest.  First the heights and then the places
across of one such drawing, in which all of the free side is left of the turn and all else
right of it, slide to those of any other: the value stays.

## Main definitions

* `BordismPresentation.ModularFunctor.IsLevelBend`, `IsTurnSeparated`: the conditions.

## Main results

* `BordismPresentation.ModularFunctor.IsLevelBend.isGood`: such drawings are ribbon diagrams.
* `BordismPresentation.ModularFunctor.presentedVal_eq_of_isLevelBend`: they have one value.
-/

open CategoryTheory MonoidalCategory Set Filter RibbonGraphB
open scoped ContDiff Topology

universe v u

noncomputable section

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B : Boundary C}

/-- A drawing with level bases on the graph of a diagram `D`, with the free ends of `D`: `r₀`
turns once at `μ` and its two sides, its free side and `r₁`, and its free side and the square
keep their order at equal heights. -/
structure IsLevelBend (D : Diagram A B) (top : Bool) (c : Fin D.graph.coupons)
    (r₀ r₁ : Fin D.graph.ribbons) (μ : ℝ) (P : PlanarCurves D.graph) : Prop where
  contDiff : ∀ r, ContDiff ℝ ∞ (P.curve r)
  contDiff_across : ∀ c', ContDiff ℝ ∞ (P.across c')
  across_increases : ∀ q ∈ unitSquare, 0 < fderiv ℝ (P.across c) q (1, 0)
  high_pos : 0 < P.high c
  square_mem : ∀ q ∈ unitSquare, P.square c q ∈ openSquare
  ends : ∀ r, P.curve r (level top) = ((D.strand r (level top)).2.1, level top)
  vertical : ∀ r, ∀ᶠ s in 𝓝[Icc 0 1] (level top),
    (P.curve r s).1 = (D.strand r (level top)).2.1
  mem : ∀ r, ∀ s ∈ Icc (0 : ℝ) 1, s ≠ level top → P.curve r s ∈ openSquare
  attached₀ : P.curve r₀ (level (!top)) = P.square c (1 / 2, level (!top))
  attached₁ : P.curve r₁ (level (!top)) = P.square c (1 / 2, level top)
  turns : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ μ → 0 < outward top * (s - μ) * (deriv (P.curve r₀) s).2
  across_turn : outward top * (deriv (P.curve r₀) μ).1 < 0
  rises₁ : ∀ s ∈ Icc (0 : ℝ) 1, 0 < (deriv (P.curve r₁) s).2
  sides_order : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, 0 < outward top * (s - μ) →
    outward top * (s' - μ) < 0 → (P.curve r₀ s).2 = (P.curve r₀ s').2 →
    (P.curve r₀ s).1 < (P.curve r₀ s').1
  ribbons_order : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, 0 ≤ outward top * (s - μ) →
    (P.curve r₀ s).2 = (P.curve r₁ s').2 → (P.curve r₀ s).1 < (P.curve r₁ s').1
  square_order : ∀ s ∈ Icc (0 : ℝ) 1, ∀ q ∈ unitSquare, 0 ≤ outward top * (s - μ) →
    (P.curve r₀ s).2 = (P.square c q).2 → (P.curve r₀ s).1 < P.across c q

/-- All of the free side is left of the turn and all else to the right of it. -/
structure IsTurnSeparated {G : RibbonGraphB} (top : Bool) (c : Fin G.coupons)
    (r₀ r₁ : Fin G.ribbons) (μ : ℝ) (P : PlanarCurves G) : Prop where
  beside : ∀ s ∈ Icc (0 : ℝ) 1, s ≠ μ →
    0 < outward top * (s - μ) * ((P.curve r₀ μ).1 - (P.curve r₀ s).1)
  ribbon : ∀ s ∈ Icc (0 : ℝ) 1, (P.curve r₀ μ).1 < (P.curve r₁ s).1
  square : ∀ q ∈ unitSquare, (P.curve r₀ μ).1 < P.across c q

/-- A drawing between two: the places across mixed by `a`, the heights by `b`. -/
def mixCurves {G : RibbonGraphB} (P Q : PlanarCurves G) (a b : ℝ) : PlanarCurves G where
  curve r s := ((1 - a) * (P.curve r s).1 + a * (Q.curve r s).1,
    (1 - b) * (P.curve r s).2 + b * (Q.curve r s).2)
  across c q := (1 - a) * P.across c q + a * Q.across c q
  low c := (1 - b) * P.low c + b * Q.low c
  high c := (1 - b) * P.high c + b * Q.high c

/-- A positive combination of positive numbers. -/
theorem mix_pos {u p q : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (hp : 0 < p) (hq : 0 < q) :
    0 < (1 - u) * p + u * q := by
  rcases hu.1.eq_or_lt with h0 | h0
  · rw [← h0]; linarith
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hu.2) hp.le) (mul_pos h0 hq)

variable {D : Diagram A B} {top : Bool} {c : Fin D.graph.coupons}
  {r₀ r₁ : Fin D.graph.ribbons} {μ : ℝ} {P Q : PlanarCurves D.graph}

/-- The free side of a separated drawing does not pass the turn. -/
theorem IsTurnSeparated.le_turn (hS : IsTurnSeparated top c r₀ r₁ μ P) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hside : 0 ≤ outward top * (s - μ)) :
    (P.curve r₀ s).1 ≤ (P.curve r₀ μ).1 := by
  rcases eq_or_ne s μ with rfl | hne
  · exact le_rfl
  · have hb := hS.beside s hs hne
    linarith [(pos_iff_pos_of_mul_pos hb).1 (lt_of_le_of_ne hside (Ne.symm
      (mul_ne_zero (by cases top <;> simp [outward]) (sub_ne_zero.2 hne))))]

/-- The two sides of a separated drawing are apart across. -/
theorem IsTurnSeparated.lt_of_sides (hS : IsTurnSeparated top c r₀ r₁ μ P) {s s' : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1) (hl : 0 < outward top * (s - μ))
    (hr : outward top * (s' - μ) < 0) : (P.curve r₀ s).1 < (P.curve r₀ s').1 := by
  have h1 := (pos_iff_pos_of_mul_pos (hS.beside s hs fun e => by simp [e] at hl)).1 hl
  have h2 := (pos_iff_pos_of_mul_pos (a := -(outward top * (s' - μ)))
    (b := -((P.curve r₀ μ).1 - (P.curve r₀ s').1)) (by
      rw [neg_mul_neg]; exact hS.beside s' hs' fun e => by simp [e] at hr)).1 (neg_pos.2 hr)
  linarith

namespace IsBentCoupon

variable (h : IsBentCoupon D top c r₀ r₁ μ)

include h

/-- A base of a ribbon is free exactly when it is at `top`. -/
theorem isFree_iff (b : Fin D.graph.ribbons × Bool) : D.graph.IsFree b ↔ b.2 = top := by
  obtain ⟨r, e⟩ := b
  refine ⟨fun hb => ?_, fun he => ⟨h.annular r, fun c' t hm => ?_⟩⟩
  · by_contra he
    obtain rfl : e = !top := by revert he; cases e <;> cases top <;> simp
    rcases h.ribbon_eq r with rfl | rfl
    · exact hb.2 c (!top) (h.legs₀.symm ▸ List.mem_singleton_self _)
    · exact hb.2 c top (h.legs₁.symm ▸ List.mem_singleton_self _)
  · obtain rfl := h.coupon_eq c'
    simp only at he
    rcases (show t = top ∨ t = !top by cases t <;> cases top <;> simp) with rfl | rfl
    · rw [h.legs₁] at hm
      cases (List.mem_singleton.1 hm)
      simp at he
    · rw [h.legs₀] at hm
      cases (List.mem_singleton.1 hm)
      simp at he

/-- The free ends are on the face `top`. -/
theorem height_free (r : Fin D.graph.ribbons) : (D.strand r (level top)).2.2 = level top := by
  obtain ⟨t, a, -, -, -, hend⟩ := D.free_end (r, top) ((h.isFree_iff _).2 rfl)
  have hT : (D.strand r (level top)).2.2 = level t := congrArg (fun p => p.2.2) hend.1
  rw [hT]
  congr 1
  by_contra ht
  obtain ⟨h0, h1⟩ := h.turn_mem
  rcases h.ribbon_eq r with rfl | rfl
  · -- on its free side `r₀` goes from inside the cube towards `top`
    have hd := fun t => (hasDerivAt_coords
      ((D.strand_contDiff r).differentiable (by simp) t).hasDerivAt).2
    have hin := D.strand_mem_openCube r μ ⟨h0.le, h1.le⟩ fun e _ => (h.turn_ne e).symm
    have hts := h.turns
    have hne : t = !top := by revert ht; cases t <;> cases top <;> simp
    subst hne
    cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true] at hT hts
    · have := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 μ)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact pos_of_mul_pos_right (hts s ⟨hs.1.le, by linarith [hs.2]⟩ hs.2.ne)
            (by linarith [hs.2]))
        (left_mem_Icc.2 h0.le) (right_mem_Icc.2 h0.le) h0
      linarith [hin.2.2]
    · have := strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc μ 1)
        (fun t _ => (hd t).continuousAt.continuousWithinAt) (fun t _ => (hd t).hasDerivWithinAt)
        (fun s hs => by
          rw [interior_Icc] at hs
          exact pos_of_mul_pos_right (hts s ⟨by linarith [hs.1], hs.2.le⟩ hs.1.ne')
            (by linarith [hs.1]))
        (left_mem_Icc.2 h1.le) (right_mem_Icc.2 h1.le) h1
      linarith [hin.2.1]
  · have h2 := h.height₁ (level_mem_Icc top) (by cases top <;> simp [level])
    rw [h.attached₁, hT] at h2
    have hq := (D.plaque_mem_openCube c _ (middle_mem_unitSquare (level_mem_Icc top))).2
    have hne : t = !top := by revert ht; cases t <;> cases top <;> simp
    subst hne
    cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true] at h2 hq <;> linarith [hq.1, hq.2]

/-- A drawing with level bases of a bent coupon is a ribbon diagram. -/
theorem isGood (hP : IsLevelBend D top c r₀ r₁ μ P) : P.IsGood D.colouring A B := by
  obtain ⟨hμ0, hμ1⟩ := h.turn_mem
  have hd : ∀ r s, HasDerivAt (fun s => (P.curve r s).2) (deriv (P.curve r) s).2 s := fun r s =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt s
      ((hP.contDiff r).differentiable (by simp) s).hasDerivAt
  have hsides : ∀ {I : Set ℝ}, Convex ℝ I → I ⊆ Icc 0 1 → ∀ σ : ℝ, σ ≠ 0 →
      (∀ s ∈ interior I, 0 < σ * (deriv (P.curve r₀) s).2) →
      StrictMonoOn (fun s => σ * (P.curve r₀ s).2) I := fun hI _ σ _ hpos =>
    strictMonoOn_of_hasDerivWithinAt_pos hI
      (fun s _ => ((hd r₀ s).const_mul σ).continuousAt.continuousWithinAt)
      (fun s _ => ((hd r₀ s).const_mul σ).hasDerivWithinAt) hpos
  have hlow : StrictMonoOn (fun s => -outward top * (P.curve r₀ s).2) (Icc 0 μ) ∧
      StrictMonoOn (fun s => outward top * (P.curve r₀ s).2) (Icc μ 1) := by
    have ht := hP.turns
    constructor
    · refine hsides (convex_Icc _ _) (Icc_subset_Icc_right hμ1.le) _
        (by cases top <;> simp [outward]) fun s hs => ?_
      rw [interior_Icc] at hs
      have := ht s ⟨hs.1.le, by linarith [hs.2]⟩ hs.2.ne
      rw [mul_right_comm] at this
      linarith [neg_of_mul_pos_left this (by linarith [hs.2])]
    · refine hsides (convex_Icc _ _) (Icc_subset_Icc_left hμ0.le) _
        (by cases top <;> simp [outward]) fun s hs => ?_
      rw [interior_Icc] at hs
      have := ht s ⟨by linarith [hs.1], hs.2.le⟩ hs.1.ne'
      rw [mul_right_comm] at this
      exact pos_of_mul_pos_left this (by linarith [hs.1])
  have hr₁ : StrictMonoOn (fun s => (P.curve r₁ s).2) (Icc 0 1) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc 0 1)
      (fun s _ => (hd r₁ s).continuousAt.continuousWithinAt) (fun s _ => (hd r₁ s).hasDerivWithinAt)
      fun s hs => hP.rises₁ s (interior_subset hs)
  have hsq : MonotoneOn (fun b => (P.square c (1 / 2, b)).2) (Icc 0 1) := fun b _ b' _ hle =>
    add_le_add_right (mul_le_mul_of_nonneg_left hle hP.high_pos.le) _
  -- `r₀` on the coupon's side of the turn is beyond its base, `r₁` beyond its own
  have hbefore : ∀ s ∈ Icc (0 : ℝ) 1, outward top * (s - μ) ≤ 0 →
      outward top * ((P.curve r₀ s).2 - (P.square c (1 / 2, level (!top))).2) ≤ 0 ∧
      (outward top * ((P.curve r₀ s).2 - (P.square c (1 / 2, level (!top))).2) = 0 →
        s = level (!top)) := by
    intro s hs hside
    rw [← hP.attached₀]
    obtain ⟨hl, hr⟩ := hlow
    cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true, neg_neg] at hside hl hr ⊢
    · rcases hs.2.eq_or_lt with rfl | hlt
      · simp
      · have := hr ⟨by linarith, hs.2⟩ (right_mem_Icc.2 hμ1.le) hlt
        exact ⟨by linarith, fun e => by linarith⟩
    · rcases hs.1.eq_or_lt with rfl | hlt
      · simp
      · have := hl (left_mem_Icc.2 hμ0.le) ⟨hs.1, by linarith⟩ hlt
        exact ⟨by linarith, fun e => by linarith⟩
  have hafter : ∀ s ∈ Icc (0 : ℝ) 1,
      0 ≤ outward top * ((P.curve r₁ s).2 - (P.square c (1 / 2, level top)).2) ∧
      (outward top * ((P.curve r₁ s).2 - (P.square c (1 / 2, level top)).2) = 0 →
        s = level (!top)) := by
    intro s hs
    rw [← hP.attached₁]
    cases top <;> simp only [outward, level, Bool.not_true, Bool.not_false, if_true, if_false,
      Bool.false_eq_true]
    · rcases hs.2.eq_or_lt with rfl | hlt
      · simp
      · have := hr₁ hs (right_mem_Icc.2 zero_le_one) hlt
        exact ⟨by linarith, fun e => by linarith⟩
    · rcases hs.1.eq_or_lt with rfl | hlt
      · simp
      · have := hr₁ (left_mem_Icc.2 zero_le_one) hs hlt
        exact ⟨by linarith, fun e => by linarith⟩
  have hgap : ∀ q ∈ unitSquare,
      0 ≤ outward top * ((P.square c q).2 - (P.square c (1 / 2, level (!top))).2) ∧
      0 ≤ outward top * ((P.square c (1 / 2, level top)).2 - (P.square c q).2) := fun q hq =>
    outward_between hsq hq.2
  have hcross : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      P.curve r₀ s ≠ P.curve r₁ s' := by
    intro s hs s' hs' e
    by_cases hside : 0 ≤ outward top * (s - μ)
    · exact (hP.ribbons_order s hs s' hs' hside (congrArg Prod.snd e)).ne (congrArg Prod.fst e)
    · have h1 := (hbefore s hs (le_of_not_ge hside)).1
      have h2 := (hafter s' hs').1
      have h3 : 0 < outward top * ((P.square c (1 / 2, level top)).2 -
          (P.square c (1 / 2, level (!top))).2) := by
        cases top <;> simp [PlanarCurves.square, level, outward] <;> linarith [hP.high_pos]
      rw [e] at h1
      linarith
  refine {
    annular := h.annular
    contDiff := hP.contDiff
    regular := fun r s hs e => ?_
    injective := fun r r' s hs s' hs' e => ?_
    contDiff_across := hP.contDiff_across
    across_increases := fun c' q hq => ?_
    high_pos := fun c' => ?_
    square_mem := fun c' q hq => ?_
    square_injective := fun c' c'' q _ q' _ _ => (h.coupon_eq c').trans (h.coupon_eq c'').symm
    avoids := fun r c' s hs q hq e => ?_
    attached := fun c' t => ?_
    mem := fun r s hs hf => hP.mem r s hs (hf top ((h.isFree_iff _).2 rfl))
    free := fun b hb => ?_
    covered := fun t a ha => ?_ }
  · rcases h.ribbon_eq r with rfl | rfl
    · rcases eq_or_ne s μ with rfl | hne
      · simpa [e] using hP.across_turn
      · simpa [e] using hP.turns s hs hne
    · simpa [e] using hP.rises₁ s hs
  · rcases h.ribbon_eq r with rfl | rfl <;> rcases h.ribbon_eq r' with rfl | rfl
    · refine ⟨rfl, ?_⟩
      obtain ⟨hl, hr⟩ := hlow
      have hmix : ∀ t ∈ Icc (0 : ℝ) 1, ∀ t' ∈ Icc (0 : ℝ) 1, t < μ → μ < t' →
          P.curve r' t ≠ P.curve r' t' := by
        intro t ht t' ht' h1 h2 e
        cases top <;> simp only [outward, if_true, if_false, Bool.false_eq_true] at *
        · exact (hP.sides_order t ht t' ht' (by simp [outward]; linarith)
            (by simp [outward]; linarith) (congrArg Prod.snd e)).ne (congrArg Prod.fst e)
        · exact (hP.sides_order t' ht' t ht (by simp [outward]; linarith)
            (by simp [outward]; linarith) (congrArg Prod.snd e).symm).ne (congrArg Prod.fst e).symm
      rcases le_or_gt s μ with h1 | h1 <;> rcases le_or_gt s' μ with h2 | h2
      · exact hl.injOn ⟨hs.1, h1⟩ ⟨hs'.1, h2⟩
          (congrArg (fun p : ℝ × ℝ => -outward top * p.2) e)
      · rcases h1.eq_or_lt with rfl | h1'
        · exact hr.injOn ⟨le_rfl, hs.2⟩ ⟨h2.le, hs'.2⟩
            (congrArg (fun p : ℝ × ℝ => outward top * p.2) e)
        · exact absurd e (hmix s hs s' hs' h1' h2)
      · rcases h2.eq_or_lt with rfl | h2'
        · exact hr.injOn ⟨h1.le, hs.2⟩ ⟨le_rfl, hs'.2⟩
            (congrArg (fun p : ℝ × ℝ => outward top * p.2) e)
        · exact absurd e.symm (hmix s' hs' s hs h2' h1)
      · exact hr.injOn ⟨h1.le, hs.2⟩ ⟨h2.le, hs'.2⟩
            (congrArg (fun p : ℝ × ℝ => outward top * p.2) e)
    · exact absurd e (hcross s hs s' hs')
    · exact absurd e.symm (hcross s' hs' s hs)
    · exact ⟨rfl, hr₁.injOn hs hs' (congrArg Prod.snd e)⟩
  · rw [h.coupon_eq c']
    exact hP.across_increases q hq
  · rw [h.coupon_eq c']
    exact hP.high_pos
  · rw [h.coupon_eq c']
    exact hP.square_mem q hq
  · obtain rfl := h.coupon_eq c'
    have hT := congrArg Prod.snd e
    have hlev : ∀ t, outward top * ((P.square c' q).2 - (P.square c' (1 / 2, level t)).2) = 0 →
        q.2 = level t := fun t h0 => by
      have := (mul_eq_zero.1 h0).resolve_left (by cases top <;> simp [outward])
      simp only [PlanarCurves.square, add_sub_add_left_eq_sub, ← mul_sub] at this
      exact sub_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hP.high_pos.ne')
    rcases h.ribbon_eq r with rfl | rfl
    · by_cases hside : 0 ≤ outward top * (s - μ)
      · exact absurd (congrArg Prod.fst e) (hP.square_order s hs q hq hside hT).ne
      · obtain ⟨h1, h2⟩ := hbefore s hs (le_of_not_ge hside)
        have h3 := (hgap q hq).1
        rw [hT] at h1 h2
        exact ⟨!top, !top, h.legs₀.symm ▸ List.mem_singleton_self _, h2 (le_antisymm h1 h3),
          hlev _ (le_antisymm h1 h3)⟩
    · obtain ⟨h1, h2⟩ := hafter s hs
      have h3 := (hgap q hq).2
      rw [hT] at h1 h2
      exact ⟨!top, top, h.legs₁.symm ▸ List.mem_singleton_self _, h2 (by linarith),
        hlev _ (by linarith)⟩
  · obtain rfl := h.coupon_eq c'
    refine ⟨[1 / 2], List.sortedLT_iff_pairwise.2 (List.pairwise_singleton _ _),
      fun x hx => by rw [List.mem_singleton.1 hx]; norm_num, ?_⟩
    rcases (show t = top ∨ t = !top by cases t <;> cases top <;> simp) with rfl | rfl
    · rw [h.legs₁]
      refine List.Forall₂.cons ⟨hP.attached₁, ?_⟩ List.Forall₂.nil
      have := hP.rises₁ _ (level_mem_Icc (!t))
      cases t <;> simpa [outward, level] using this
    · rw [h.legs₀]
      refine List.Forall₂.cons ⟨hP.attached₀, ?_⟩ List.Forall₂.nil
      have := hP.turns _ (level_mem_Icc (!top)) (h.turn_ne _)
      cases top <;> simp [outward, level] at this ⊢ <;> nlinarith
  · obtain ⟨r, e⟩ := b
    obtain rfl : e = top := (h.isFree_iff _).1 hb
    obtain ⟨t, a, ha, hcol, hdir, h1, -, -⟩ := D.free_end _ hb
    obtain rfl : t = e := level_injective
      ((congrArg (fun p => p.2.2) h1).symm.trans (h.height_free r))
    have hy : (D.strand r (level t)).2.1 = a.1.2 := congrArg (fun p => p.2.1) h1
    refine ⟨t, a, ha, hcol, hdir, by rw [hP.ends, hy], ?_⟩
    filter_upwards [hP.vertical r] with s hs
    rw [hs, hy]
  · obtain ⟨⟨r, e⟩, hb, h1⟩ := D.boundary_covered t a ha
    obtain rfl : e = top := (h.isFree_iff _).1 hb
    refine ⟨(r, e), hb, ?_⟩
    obtain rfl : t = e := level_injective
      ((congrArg (fun p => p.2.2) h1).symm.trans (h.height_free r))
    rw [hP.ends, show (D.strand r (level t)).2.1 = a.1.2 from congrArg (fun p => p.2.1) h1]

/-- The drawings between a separated one and any other. -/
theorem mix_isLevelBend (hP : IsLevelBend D top c r₀ r₁ μ P)
    (hS : IsTurnSeparated top c r₀ r₁ μ P) (hQ : IsLevelBend D top c r₀ r₁ μ Q) {a b : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1) (hab : a = 0 ∨ b = 1) :
    IsLevelBend D top c r₀ r₁ μ (mixCurves P Q a b) := by
  obtain ⟨hμ0, hμ1⟩ := h.turn_mem
  have hcomb : ∀ {u x y : ℝ}, u ∈ Icc (0 : ℝ) 1 → x ∈ Ioo (0 : ℝ) 1 → y ∈ Ioo (0 : ℝ) 1 →
      (1 - u) * x + u * y ∈ Ioo (0 : ℝ) 1 := fun hu hx hy =>
    convex_Ioo (0 : ℝ) 1 hx hy (sub_nonneg.2 hu.2) hu.1 (by ring)
  have hdR : ∀ r s, deriv ((mixCurves P Q a b).curve r) s =
      ((1 - a) * (deriv (P.curve r) s).1 + a * (deriv (Q.curve r) s).1,
        (1 - b) * (deriv (P.curve r) s).2 + b * (deriv (Q.curve r) s).2) := fun r s => by
    have h1 := ((hP.contDiff r).differentiable (by simp) s).hasDerivAt
    have h2 := ((hQ.contDiff r).differentiable (by simp) s).hasDerivAt
    exact ((((hasFDerivAt_fst.comp_hasDerivAt s h1).const_mul (1 - a)).add
      ((hasFDerivAt_fst.comp_hasDerivAt s h2).const_mul a)).prodMk
        (((hasFDerivAt_snd.comp_hasDerivAt s h1).const_mul (1 - b)).add
          ((hasFDerivAt_snd.comp_hasDerivAt s h2).const_mul b))).deriv
  have hy : ∀ {x₀ x₁ X₀ X₁ : ℝ}, x₀ < x₁ → X₀ < X₁ →
      (1 - a) * x₀ + a * X₀ < (1 - a) * x₁ + a * X₁ := fun h1 h2 => by
    linarith [mix_pos ha (sub_pos.2 h1) (sub_pos.2 h2)]
  refine {
    contDiff := fun r => ((contDiff_const.mul (hP.contDiff r).fst).add
      (contDiff_const.mul (hQ.contDiff r).fst)).prodMk ((contDiff_const.mul (hP.contDiff r).snd).add
      (contDiff_const.mul (hQ.contDiff r).snd))
    contDiff_across := fun c' => (contDiff_const.mul (hP.contDiff_across c')).add
      (contDiff_const.mul (hQ.contDiff_across c'))
    across_increases := fun q hq => ?_
    high_pos := mix_pos hb hP.high_pos hQ.high_pos
    square_mem := fun q hq => ?_
    ends := fun r => ?_
    vertical := fun r => ?_
    mem := fun r s hs hne => ?_
    attached₀ := ?_
    attached₁ := ?_
    turns := fun s hs hne => ?_
    across_turn := ?_
    rises₁ := fun s hs => ?_
    sides_order := fun s hs s' hs' hsl hsr e => ?_
    ribbons_order := fun s hs s' hs' hsl e => ?_
    square_order := fun s hs q hq hsl e => ?_ }
  · have hdiff := fun (R : PlanarCurves D.graph) (hR : IsLevelBend D top c r₀ r₁ μ R) =>
      ((hR.contDiff_across c).differentiable (by simp) q).hasFDerivAt
    have hsum : HasFDerivAt ((mixCurves P Q a b).across c) _ q :=
      ((hdiff P hP).const_mul (1 - a)).add ((hdiff Q hQ).const_mul a)
    rw [hsum.fderiv]
    simpa using mix_pos ha (hP.across_increases q hq) (hQ.across_increases q hq)
  · obtain ⟨h1, h2⟩ := hP.square_mem q hq
    obtain ⟨h3, h4⟩ := hQ.square_mem q hq
    refine ⟨hcomb ha h1 h3, ?_⟩
    have := hcomb hb h2 h4
    simp only [PlanarCurves.square, mixCurves] at this ⊢
    convert this using 1
    ring
  · simp only [mixCurves, hP.ends, hQ.ends]
    exact Prod.ext (by ring) (by ring)
  · filter_upwards [hP.vertical r, hQ.vertical r] with s h1 h2
    simp only [mixCurves, h1, h2]
    ring
  · obtain ⟨h1, h2⟩ := hP.mem r s hs hne
    obtain ⟨h3, h4⟩ := hQ.mem r s hs hne
    exact ⟨hcomb ha h1 h3, hcomb hb h2 h4⟩
  · simp only [mixCurves, PlanarCurves.square, hP.attached₀, hQ.attached₀]
    exact Prod.ext rfl (by ring)
  · simp only [mixCurves, PlanarCurves.square, hP.attached₁, hQ.attached₁]
    exact Prod.ext rfl (by ring)
  · rw [hdR]
    linarith [mix_pos hb (hP.turns s hs hne) (hQ.turns s hs hne)]
  · rw [hdR]
    linarith [mix_pos ha (neg_pos.2 hP.across_turn) (neg_pos.2 hQ.across_turn)]
  · rw [hdR]
    exact mix_pos hb (hP.rises₁ s hs) (hQ.rises₁ s hs)
  all_goals simp only [mixCurves, PlanarCurves.square] at e ⊢
  all_goals rcases hab with rfl | rfl
  all_goals simp only [sub_zero, sub_self, one_mul, zero_mul, add_zero, zero_add] at e ⊢
  · exact hS.lt_of_sides hs hs' hsl hsr
  · exact hy (hS.lt_of_sides hs hs' hsl hsr) (hQ.sides_order s hs s' hs' hsl hsr e)
  · exact (hS.le_turn hs hsl).trans_lt (hS.ribbon s' hs')
  · exact hy ((hS.le_turn hs hsl).trans_lt (hS.ribbon s' hs'))
      (hQ.ribbons_order s hs s' hs' hsl e)
  · exact (hS.le_turn hs hsl).trans_lt (hS.square q hq)
  · exact hy ((hS.le_turn hs hsl).trans_lt (hS.square q hq)) (hQ.square_order s hs q hq hsl e)

variable [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- **Level drawings of a bent coupon have one value.** -/
theorem presentedVal_eq_of_isLevelBend (hθ : TensorCat.IsRibbon θ) (hA : A.IsCentred)
    (hB : B.IsCentred) (hP : IsLevelBend D top c r₀ r₁ μ P)
    (hS : IsTurnSeparated top c r₀ r₁ μ P) (hQ : IsLevelBend D top c r₀ r₁ μ Q)
    {E E' : Diagram A B} (hE : E.shape = P.shape D.colouring)
    (hE' : E'.shape = Q.shape D.colouring) :
    E.presentedVal hθ hA hB = E'.presentedVal hθ hA hB := by
  have hgood : ∀ a ∈ Icc (0 : ℝ) 1, ∀ b ∈ Icc (0 : ℝ) 1, (a = 0 ∨ b = 1) →
      (mixCurves P Q a b).IsGood D.colouring A B := fun a ha b hb hab =>
    h.isGood (h.mix_isLevelBend hP hS hQ ha hb hab)
  obtain ⟨F, hF⟩ := (hgood 0 (left_mem_Icc.2 zero_le_one) 1 (right_mem_Icc.2 zero_le_one)
    (Or.inl rfl)).exists_diagram hA hB
  have hc : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ => P.curve r z.2 := fun r =>
    (hP.contDiff r).comp contDiff_snd
  have hc' : ∀ r, ContDiff ℝ ∞ fun z : ℝ × ℝ => Q.curve r z.2 := fun r =>
    (hQ.contDiff r).comp contDiff_snd
  have ha : ∀ c', ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => P.across c' z.2 := fun c' =>
    (hP.contDiff_across c').comp contDiff_snd
  have ha' : ∀ c', ContDiff ℝ ∞ fun z : ℝ × ℝ × ℝ => Q.across c' z.2 := fun c' =>
    (hQ.contDiff_across c').comp contDiff_snd
  have hu : ContDiff ℝ ∞ fun u : ℝ => 1 - u := contDiff_const.sub contDiff_id
  refine (PlanarCurves.presentedVal_eq_of_family hθ (fun u => mixCurves P Q 0 u) (fun r => ?_)
    (fun c' => ?_) (fun c' => ?_) (fun c' => ?_)
    (fun u hu => hgood 0 (left_mem_Icc.2 zero_le_one) u hu (Or.inl rfl)) hA hB (hE.trans ?_)
    hF).trans (PlanarCurves.presentedVal_eq_of_family hθ (fun u => mixCurves P Q u 1) (fun r => ?_)
    (fun c' => ?_) (fun c' => ?_) (fun c' => ?_)
    (fun u hu => hgood u hu 1 (right_mem_Icc.2 zero_le_one) (Or.inr rfl)) hA hB hF
    (hE'.trans ?_))
  · exact ((contDiff_const.mul (hc r).fst).add (contDiff_const.mul (hc' r).fst)).prodMk
      (((hu.comp contDiff_fst).mul (hc r).snd).add (contDiff_fst.mul (hc' r).snd))
  · exact (contDiff_const.mul (ha c')).add (contDiff_const.mul (ha' c'))
  · exact (hu.mul contDiff_const).add (contDiff_id.mul contDiff_const)
  · exact (hu.mul contDiff_const).add (contDiff_id.mul contDiff_const)
  · simp [PlanarCurves.shape, PlanarCurves.square, mixCurves]
  · exact (((hu.comp contDiff_fst).mul (hc r).fst).add (contDiff_fst.mul (hc' r).fst)).prodMk
      ((contDiff_const.mul (hc r).snd).add (contDiff_const.mul (hc' r).snd))
  · exact ((hu.comp contDiff_fst).mul (ha c')).add (contDiff_fst.mul (ha' c'))
  · exact contDiff_const
  · exact contDiff_const
  · simp [PlanarCurves.shape, PlanarCurves.square, mixCurves]

end IsBentCoupon

end BordismPresentation.ModularFunctor

end
