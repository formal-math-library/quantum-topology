import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SpanArrangement

/-!
# Spans near their faces

Near each of its two faces a span consists of vertical lines through the places of the ends there,
and it has no squares.

## Main definitions

* `Canon.Skein.RibbonLevel.lineRibbons`: the decorated points of such lines.

## Main results

* `Canon.Skein.RibbonLevel.IsSpan.eventually_restrict_face`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonLevel

open RibbonExamples (Space framedPoint)

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- The decorated points of vertical lines through the places `P` at the heights in `J`, with the
colours and directions of the ends `s`, framed as in a drawing. -/
def lineRibbons (s : List (TangleEnd κ)) (P : Fin s.length → ℝ) (J : Set ℝ) :
    Set (RibbonPoint κ (𝓡 3) Space) :=
  {d | ∃ i, ∃ y ∈ J, ∃ r : ℝ, 0 < r ∧ d = (framedPoint !₂[P i, y, 0] (lineFraming (s.get i).2),
    framedPoint !₂[P i, y, 0] ((bif (s.get i).2 then r else -r) • EuclideanSpace.single 1 1),
    (s.get i).1)}

/-- Close enough to a face a span is the lines through the ends there. -/
theorem IsSpan.eventually_restrict_face {A : RibbonArrangement κ Coupon (𝓡 3) Space}
    {s₀ t₀ : List (TangleEnd κ)} {P₀ : Fin s₀.length → ℝ} {R₀ : Fin t₀.length → ℝ} {a b : ℝ}
    (hA : IsSpan A s₀ t₀ P₀ R₀ a b) {s : List (TangleEnd κ)} {P : Fin s.length → ℝ} {h : ℝ}
    (side : TangleEnd κ → Fin 2) (hh : h = a ∨ h = b)
    (hface : ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, (A.arc k u).proj 1 = h →
      ∃ i, u = ((side (s.get i) : ℕ) : ℝ) ∧
        IsLineEnd (A.arc k) (A.arcColour k) (s.get i) (P i) h (side (s.get i)))
    (hex : ∀ i, ∃ k, IsLineEnd (A.arc k) (A.arcColour k) (s.get i) (P i) h (side (s.get i)))
    (hside : ∀ (e : TangleEnd κ) (y c : ℝ), y ∈ Icc a b → 0 < c → |y - h| ≤ c →
      ((side e : ℕ) : ℝ) + (y - h) / (bif e.2 then c else -c) ∈ Icc (0 : ℝ) 1) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), A.picture.restrict {z | |z 1 - h| ≤ ε} =
      (lineRibbons s P {y | |y - h| ≤ ε ∧ y ∈ Icc a b}, ∅) := by
  have hcont : ∀ k, ContinuousOn (fun u => (A.arc k u).proj 1) (Icc 0 1) := fun k =>
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp_continuousOn
      ((FiberBundle.continuous_proj _ _).comp_continuousOn
        (hA.joinable.arc_regular k).smooth.continuousOn)
  have harcs : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ k, ∀ u ∈ Icc (0 : ℝ) 1, u ∈ Icc (0 : ℝ) 1 →
      |(A.arc k u).proj 1 - h| ≤ ε → ∃ i, ∃ c : ℝ, 0 < c ∧ A.arcColour k = (s.get i).1 ∧
        A.arc k =ᶠ[𝓝[Icc (0 : ℝ) 1] u] fun v => framedPoint
          !₂[P i, h + (bif (s.get i).2 then c else -c) * (v - (side (s.get i) : ℕ)), 0]
          (lineFraming (s.get i).2) := by
    refine eventually_all.2 fun k => isCompact_Icc.eventually_forall_of_forall_eventually
      fun u₀ hu₀ => ?_
    rw [nhds_prod_eq]
    by_cases he₀ : (A.arc k u₀).proj 1 = h
    · obtain ⟨i, rfl, hcol, c, hc, he⟩ := hface k u₀ hu₀ he₀
      have h1 := eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 he)
      exact (h1.prod_inr _).mono fun z hz hu _ => ⟨i, c, hc, hcol, hz hu⟩
    · have hD : 0 < |(A.arc k u₀).proj 1 - h| := abs_pos.2 (sub_ne_zero.2 he₀)
      have h1 := eventually_nhdsWithin_iff.1
        ((((hcont k u₀ hu₀).sub continuousWithinAt_const).abs).eventually
          (eventually_gt_nhds (half_lt_self hD)))
      refine ((eventually_lt_nhds (half_pos hD)).prod_mk h1).mono fun z hz hu hle => ?_
      exact absurd ((hz.2 hu).trans_le (hle.trans hz.1.le)) (lt_irrefl _)
  have hsquares : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ c, ∀ q ∈ Icc (0 : ℝ × ℝ) 1,
      ε < |A.square c q 1 - h| := by
    refine eventually_all.2 fun c => isCompact_Icc.eventually_forall_of_forall_eventually
      fun q hq => ?_
    have hne : A.square c q 1 ≠ h := by
      obtain ⟨-, ⟨h1, h2⟩, -⟩ := hA.square_mem c q hq
      rcases hh with rfl | rfl
      exacts [h1.ne', h2.ne]
    have hc : Continuous fun q => A.square c q 1 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous.comp
        (hA.joinable.smooth_square c).continuous
    exact (isOpen_lt continuous_fst (((hc.comp continuous_snd).sub continuous_const).abs)).mem_nhds
      (show (0 : ℝ) < |A.square c q 1 - h| from abs_pos.2 (sub_ne_zero.2 hne))
  have hlines : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i, ∀ y, |y - h| ≤ ε → y ∈ Icc a b → ∀ r : ℝ, 0 < r →
      ((framedPoint !₂[P i, y, 0] (lineFraming (s.get i).2),
        framedPoint !₂[P i, y, 0] ((bif (s.get i).2 then r else -r) • EuclideanSpace.single 1 1),
        (s.get i).1) : RibbonPoint κ (𝓡 3) Space) ∈ A.picture.ribbons := by
    refine eventually_all.2 fun i => ?_
    obtain ⟨k, hcol, c, hc, he⟩ := hex i
    set K : ℝ := bif (s.get i).2 then c else -c with hK
    have hK0 : K ≠ 0 := by
      rw [hK]
      cases (s.get i).2 <;> simp [hc.ne']
    set f : ℝ → ℝ := fun y => ((side (s.get i) : ℕ) : ℝ) + (y - h) / K with hf
    have h1 := eventually_nhdsWithin_iff.1 (eventually_eventually_nhdsWithin.2 he)
    have hlim : Tendsto f (𝓝 h) (𝓝 ((side (s.get i) : ℕ) : ℝ)) :=
      (show Continuous f by fun_prop).tendsto' _ _ (by simp [hf])
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 (hlim.eventually h1)
    refine (eventually_lt_nhds (lt_min hδ hc)).mono fun ε hε y hy hym r hr => ?_
    have hu : f y ∈ Icc (0 : ℝ) 1 :=
      hside _ y c hym hc (hy.trans (hε.trans_le (min_le_right _ _)).le)
    have hgood := hball (y := y) (lt_of_le_of_lt hy (hε.trans_le (min_le_left _ _))) hu
    refine .inr (mem_iUnion.2 ⟨k, f y, hu, r / c, div_pos hr hc, ?_⟩)
    refine Eq.trans ?_ (ribbonPoint_eq_of_eventuallyEq hu hgood (r / c)).symm
    have ey : h + K * (f y - ((side (s.get i) : ℕ) : ℝ)) = y := by
      simp only [hf]
      field_simp
      ring
    have er : r / c * K = bif (s.get i).2 then r else -r := by
      rw [hK]
      cases (s.get i).2 <;> simp [div_mul_cancel₀ _ hc.ne']
    rw [ey, er, hcol]
  filter_upwards [harcs, hsquares, hlines] with ε h1 h2 h3
  refine Prod.ext (Set.ext fun d => ⟨?_, ?_⟩) (eq_empty_iff_forall_notMem.2 ?_)
  · rintro ⟨hd | hd, hU⟩ <;> obtain ⟨k, hk⟩ := mem_iUnion.1 hd
    · exact hA.no_loop.elim k
    obtain ⟨u, hu, ρ, hρ, rfl⟩ := hk
    have hy : |(A.arc k u).proj 1 - h| ≤ ε := hU
    obtain ⟨i, c, hc, hcol, he⟩ := h1 k u hu hu hy
    have hval := congrArg (fun x : TangentBundle (𝓡 3) Space => x.proj 1) (he.self_of_nhdsWithin hu)
    refine ⟨i, (A.arc k u).proj 1, ⟨hy, (hA.arc_mem k u hu).2.1⟩, ρ * c, mul_pos hρ hc, ?_⟩
    refine (ribbonPoint_eq_of_eventuallyEq hu he ρ).trans ?_
    have ey : h + (bif (s.get i).2 then c else -c) * (u - ((side (s.get i) : ℕ) : ℝ)) =
        (A.arc k u).proj 1 := by simpa using hval.symm
    rw [ey, hcol]
    refine Prod.ext rfl (Prod.ext (congrArg (framedPoint _) (congrArg (· • _) ?_)) rfl)
    cases (s.get i).2 <;> simp
  · rintro ⟨i, y, ⟨hy, hym⟩, r, hr, rfl⟩
    refine ⟨h3 i y hy hym r hr, show |(!₂[P i, y, 0] : Space) 1 - h| ≤ ε from ?_⟩
    simpa using hy
  · rintro _ ⟨⟨j, rfl⟩, q, hq⟩
    exact (h2 j q q.2).not_ge hq

end Canon.Skein.RibbonLevel
