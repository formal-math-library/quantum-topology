import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead
import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.Surjectivity.BoxArcs
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.BoundaryStrip
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.UnslideExtension

/-!
# Semicircles about marked points become boundary curves

A motion with compact support carries a small semicircle about a marked point to an arc with ends
on landing intervals. With the slide undone up to the boundary, the half disc under it becomes a
disc between the arc and the boundary edge that starts at the marked point, its segments in the
landing intervals collapsed. So an arc whose slide is such a moved semicircle is a boundary curve
and a link on that edge.

## Main results

* `Canon.IdealTriangulation.isEdgeLink_isBoundaryCurve_of_boxArc`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff Real

namespace Canon

open MarkedSurface Skein Skein.Shift

variable {S : MarkedSurface}

/-- A diffeomorphism of the punctured surface fixed outside a compact set extends to a continuous
injective map of the surface by the identity at the marked points. -/
theorem MarkedSurface.exists_continuous_extend {Φ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured}
    {K : Set S.punctured} (hK : IsCompact K) (hout : ∀ z, z ∉ K → Φ z = z) :
    ∃ F : S.carrier → S.carrier, Continuous F ∧ Injective F ∧
      (∀ z : S.punctured, F z = Φ z) ∧ (∀ p ∈ S.marked, F p = p) ∧
      ∀ x, F x ∈ S.boundary ↔ x ∈ S.boundary := by
  classical
  let F : S.carrier → S.carrier := fun x =>
    if h : x ∈ S.marked then x else (Φ ⟨x, h⟩ : S.carrier)
  have hm : ∀ p ∈ S.marked, F p = p := fun p h => dif_pos h
  have hz : ∀ z : S.punctured, F z = Φ z := fun z => dif_neg z.2
  refine ⟨F, continuous_iff_continuousAt.2 fun x => ?_, fun x y e => ?_, hz, hm, fun x => ?_⟩
  · by_cases h : x ∈ S.marked
    · have hev : F =ᶠ[𝓝 x] id := by
        filter_upwards [(hK.image continuous_subtype_val).isClosed.isOpen_compl.mem_nhds
          (show x ∈ (Subtype.val '' K)ᶜ by rintro ⟨z, -, rfl⟩; exact z.2 h)] with y hy
        by_cases hy' : y ∈ S.marked
        · exact hm y hy'
        · exact (hz ⟨y, hy'⟩).trans (congrArg Subtype.val (hout _ fun hK' => hy ⟨_, hK', rfl⟩))
      exact continuousAt_id.congr hev.symm
    · have hc : ContinuousOn F (S.punctured : Set S.carrier) :=
        continuousOn_iff_continuous_domRestrict.2
          ((continuous_subtype_val.comp Φ.continuous).congr fun z => (hz z).symm)
      exact hc.continuousAt (S.punctured.isOpen.mem_nhds h)
  · by_cases hx : x ∈ S.marked <;> by_cases hy : y ∈ S.marked
    · rwa [hm x hx, hm y hy] at e
    · rw [hm x hx, hz ⟨y, hy⟩] at e
      exact absurd (e ▸ hx) (Φ ⟨y, hy⟩).2
    · rw [hm y hy, hz ⟨x, hx⟩] at e
      exact absurd (e.symm ▸ hy) (Φ ⟨x, hx⟩).2
    · rw [hz ⟨x, hx⟩, hz ⟨y, hy⟩] at e
      exact congrArg Subtype.val (Φ.injective (Subtype.ext e))
  · by_cases h : x ∈ S.marked
    · rw [hm x h]
    · rw [hz ⟨x, h⟩]
      exact (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val.symm.trans
        ((isBoundaryPoint_diffeomorph Φ _).trans (𝓡∂ 2).isBoundaryPoint_iff_isBoundaryPoint_val)

namespace MarkedSurface.ShiftBoxes

variable (B : ShiftBoxes S)

lemma landing_subset (p : S.marked) : B.landing p ⊆ B.tailPath p '' Icc shiftLow shiftHigh := by
  rintro _ ⟨r, rfl⟩
  exact ⟨shiftAngle r, Ioo_subset_Icc_self (shiftAngle_mem_Ioo r), rfl⟩

/-- On the boundary a landing place collapses to its marked point. -/
lemma collapse_of_mem_landing {p : S.marked} {x : S.carrier} (hx : x ∈ B.landing p) :
    B.collapse x = p := by
  refine (B.collapse_eq_marked_iff ?_ p).2 (B.landing_subset p hx)
  obtain ⟨hn, r, hr⟩ := B.mem_landing hx
  exact ((B.box p).coord_zero_iff _ hn).1 (by simp [hr])

/-- Along a path in the boundary from a marked point to a landing place the collapse has an
interval at the far end at that place's marked point and is unmarked before it. -/
theorem exists_collapse_interval (T : IdealTriangulation S) {γ : ℝ → S.carrier} {r : ℝ}
    (hr : 0 < r) (hc : ContinuousOn γ (Icc 0 r)) (hi : InjOn γ (Icc 0 r)) {q : S.marked}
    (h0 : γ 0 = q) (hb : ∀ y ∈ Ioc 0 r, γ y ∈ S.boundary ∧ γ y ∉ S.marked) {p : S.marked}
    (hl : γ r ∈ B.landing p) :
    ∃ b ∈ Ioc 0 r, (∀ y ∈ Icc b r, B.collapse (γ y) = p) ∧
      ∀ y ∈ Ico 0 b, B.collapse (γ y) ∉ S.marked := by
  have hbd : ∀ y ∈ Icc 0 r, γ y ∈ S.boundary := fun y hy => by
    rcases hy.1.eq_or_lt with rfl | h
    exacts [h0 ▸ B.mem_boundary q.2, (hb y ⟨h, hy.2⟩).1]
  have hq : B.collapse (γ 0) ∉ S.marked := by
    obtain ⟨y, hy, e⟩ := B.exists_collapse_marked q
    rw [h0, e]
    exact B.tailPath_notMem_marked_of_ne q ⟨hy.1, hy.2.le.trans zero_le_two⟩ hy.2.ne
  obtain ⟨e₀, he₀, he₀b⟩ := T.exists_inner_subset_of_isPreconnected (C := γ '' Ioc 0 r)
    ((nonempty_Ioc.2 hr).image γ) (isPreconnected_Ioc.image γ (hc.mono Ioc_subset_Icc_self))
    (by rintro _ ⟨y, hy, rfl⟩; exact (hb y hy).1) (by rintro _ ⟨y, hy, rfl⟩; exact (hb y hy).2)
  have hsub : MapsTo γ (Ioc 0 r) (T.edge e₀).inner := fun y hy => he₀ ⟨y, hy, rfl⟩
  have hIoc : Icc shiftLow shiftHigh ⊆ Ioc (0 : ℝ) 2 := fun y hy =>
    ⟨shiftLow_pos.trans_le hy.1, hy.2.trans (shiftHigh_le.trans (by norm_num))⟩
  -- the edge has the interval of one marked point
  have hedge : ∀ {p' : S.marked} {y}, y ∈ Ioc 0 r → γ y ∈ B.tailPath p' '' Icc shiftLow shiftHigh →
      MapsTo (B.tailPath p') (Icc shiftLow shiftHigh) (T.edge e₀).inner ∧ p' = p := by
    rintro p' y hy ⟨z, hz, hze⟩
    obtain ⟨s, -, hs, -⟩ := B.exists_side_tailPath p' T
    have e : T.side s.1 s.2 = e₀ := by_contra fun hne =>
      disjoint_left.1 (T.edge_disjoint hne) (hs (hIoc hz)) (hze ▸ hsub hy)
    refine ⟨fun w hw => e ▸ hs (hIoc hw), B.eq_of_landing_mem_inner T ⟨0, rfl⟩ hl ?_
      (hsub (right_mem_Ioc.2 hr))⟩
    exact e ▸ hs (hIoc (Ioo_subset_Icc_self (shiftAngle_mem_Ioo 0)))
  set A := Icc 0 r ∩ (B.collapse ∘ γ) ⁻¹' {(p : S.carrier)}
  have hA : IsClosed A := (B.continuous_collapse.comp_continuousOn hc).preimage_isClosed_of_isClosed
    isClosed_Icc isClosed_singleton
  have hrA : r ∈ A := ⟨right_mem_Icc.2 hr.le, B.collapse_of_mem_landing hl⟩
  have hbdd : BddBelow A := ⟨0, fun y hy => hy.1.1⟩
  set b := sInf A
  have hbA : b ∈ A := hA.csInf_mem ⟨r, hrA⟩ hbdd
  have hb0 : 0 < b := lt_of_le_of_ne hbA.1.1 fun e => hq (by
    have := hbA.2
    rw [← e] at this
    exact (show B.collapse (γ 0) = p from this) ▸ p.2)
  refine ⟨b, ⟨hb0, hbA.1.2⟩, fun y hy => ?_, fun y hy hm => ?_⟩
  · -- the part collapsed is connected
    obtain ⟨-, hpb⟩ := id hbA
    have hmb := (B.collapse_eq_marked_iff (hbd b hbA.1) p).1 hpb
    have hmr := (B.collapse_eq_marked_iff (hbd r hrA.1) p).1 hrA.2
    have hI := (hedge ⟨hb0, hbA.1.2⟩ hmb).1
    obtain ⟨φ, hφ, hφm, hφe⟩ := (T.edge e₀).exists_parameter
      (hc.mono (Icc_subset_Icc_left hb0.le)) fun w hw => hsub ⟨hb0.trans_le hw.1, hw.2⟩
    obtain ⟨ψ, hψ, hψm, hψe⟩ := (T.edge e₀).exists_parameter
      ((B.continuousOn_tailPath p).mono fun w hw => Ioc_subset_Icc_self (hIoc hw)) hI
    have hback : ∀ {w}, w ∈ Icc b r → γ w ∈ B.tailPath p '' Icc shiftLow shiftHigh →
        φ w ∈ ψ '' Icc shiftLow shiftHigh := by
      rintro w hw ⟨z, hz, hze⟩
      exact ⟨z, hz, (T.edge e₀).injOn (hψm hz) (hφm hw)
        ((hψe z hz).trans (hze.trans (hφe w hw).symm))⟩
    have hord := (isPreconnected_Icc.image ψ hψ).ordConnected
    have hmono := ContinuousOn.strictMonoOn_of_injOn_Icc' hbA.1.2 hφ fun s hs t ht h =>
      hi ⟨hb0.le.trans hs.1, hs.2⟩ ⟨hb0.le.trans ht.1, ht.2⟩
        (by rw [← hφe s hs, h, hφe t ht])
    have hmem : φ y ∈ ψ '' Icc shiftLow shiftHigh := by
      have h1 := hback (left_mem_Icc.2 hbA.1.2) hmb
      have h2 := hback (right_mem_Icc.2 hbA.1.2) hmr
      rcases hmono with h | h
      · exact hord.out h1 h2 ⟨h.monotoneOn (left_mem_Icc.2 hbA.1.2) hy hy.1,
          h.monotoneOn hy (right_mem_Icc.2 hbA.1.2) hy.2⟩
      · exact hord.out h2 h1 ⟨h.antitoneOn hy (right_mem_Icc.2 hbA.1.2) hy.2,
          h.antitoneOn (left_mem_Icc.2 hbA.1.2) hy hy.1⟩
    obtain ⟨z, hz, hze⟩ := hmem
    exact (B.collapse_eq_marked_iff (hbd y ⟨hb0.le.trans hy.1, hy.2⟩) p).2
      ⟨z, hz, by rw [← hψe z hz, hze, hφe y hy]⟩
  · rcases hy.1.eq_or_lt with rfl | h
    · exact hq hm
    · have hyI : y ∈ Ioc 0 r := ⟨h, hy.2.le.trans hbA.1.2⟩
      have he := (B.collapse_eq_marked_iff (hb y hyI).1 ⟨_, hm⟩).1 rfl
      have hp := (hedge hyI he).2
      exact hy.2.not_ge (csInf_le hbdd ⟨Ioc_subset_Icc_self hyI, congrArg Subtype.val hp⟩)

end MarkedSurface.ShiftBoxes

/-- A chord from inside the segment to the circle stays below the higher end of the chord that is
no longer. -/
lemma chord_lt {ρ c c' P' w w' : ℝ} (hcc : c' < c) (hw : 0 < w) (hww : w ≤ w')
    (hc : c ^ 2 + w ^ 2 = ρ ^ 2) (hc' : c' ^ 2 + w' ^ 2 = ρ ^ 2) (hP : P' ^ 2 < ρ ^ 2) :
    (1 - w / w') * P' + w / w' * c' < c := by
  have hw' : 0 < w' := hw.trans_le hww
  have hc0 : 0 < c := by
    by_contra h
    nlinarith
  rcases hww.eq_or_lt with rfl | hlt
  · rw [div_self hw.ne']
    linarith
  set l := w / w'
  have hl : l < 1 := (div_lt_one hw').2 hlt
  have hl0 : 0 < l := div_pos hw hw'
  have hlw : l * w' = w := div_mul_cancel₀ w hw'.ne'
  set m := (1 - l) * P' + l * c'
  have hconv : m ^ 2 ≤ (1 - l) * P' ^ 2 + l * c' ^ 2 := by
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 hl.le) hl0.le) (sq_nonneg (P' - c'))]
  nlinarith [mul_lt_mul_of_pos_left hP (sub_pos.2 hl),
    mul_nonneg (mul_nonneg (sub_nonneg.2 hl.le) hl0.le) (sq_nonneg w')]

/-- The square swept over a half disc with two segments of the straight side as vertical sides. -/
def collapseSquare (ρ b₀ b₁ : ℝ) (z : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[z.2 * (ρ * (2 * √(z.1 * (1 - z.1)))),
    (1 - z.2) * (b₀ + (b₁ - b₀) * z.1) + z.2 * (ρ * (1 - 2 * z.1))]

lemma continuous_collapseSquare (ρ b₀ b₁ : ℝ) : Continuous (collapseSquare ρ b₀ b₁) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i <;> simp <;> fun_prop)

lemma injOn_collapseSquare {ρ b₀ b₁ : ℝ} (hρ : 0 < ρ) (h₁ : -ρ ≤ b₁) (h : b₁ < b₀) (h₀ : b₀ ≤ ρ) :
    InjOn (collapseSquare ρ b₀ b₁) (Ioo 0 1 ×ˢ Icc 0 1) := by
  rintro ⟨u, θ⟩ ⟨hu, hθ⟩ ⟨u', θ'⟩ ⟨hu', hθ'⟩ e
  have e0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) e
  have e1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) e
  simp only [collapseSquare] at e0 e1
  simp at e0 e1
  have hs : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < ρ * (2 * √(x * (1 - x))) ∧
      (ρ * (1 - 2 * x)) ^ 2 + (ρ * (2 * √(x * (1 - x)))) ^ 2 = ρ ^ 2 := fun x hx => by
    have hpos : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.2 hx.2)
    refine ⟨mul_pos hρ (mul_pos two_pos (Real.sqrt_pos.2 hpos)), ?_⟩
    have := Real.sq_sqrt hpos.le
    linear_combination (4 * ρ ^ 2) * this
  have hP : ∀ x ∈ Ioo (0 : ℝ) 1, (b₀ + (b₁ - b₀) * x) ^ 2 < ρ ^ 2 := fun x hx => by
    refine sq_lt_sq' ?_ ?_ <;> nlinarith [hx.1, hx.2]
  have key : ∀ {u u' θ θ' : ℝ}, u ∈ Ioo (0 : ℝ) 1 → u' ∈ Ioo (0 : ℝ) 1 → θ ∈ Icc (0 : ℝ) 1 →
      θ' ∈ Icc (0 : ℝ) 1 →
      θ * (ρ * (2 * √(u * (1 - u)))) = θ' * (ρ * (2 * √(u' * (1 - u')))) → u < u' →
      (1 - θ') * (b₀ + (b₁ - b₀) * u') + θ' * (ρ * (1 - 2 * u')) <
        (1 - θ) * (b₀ + (b₁ - b₀) * u) + θ * (ρ * (1 - 2 * u)) := by
    intro u u' θ θ' hu hu' hθ hθ' e hlt
    obtain ⟨hw, hc⟩ := hs u hu
    obtain ⟨hw', hc'⟩ := hs u' hu'
    set P := b₀ + (b₁ - b₀) * u
    set P' := b₀ + (b₁ - b₀) * u'
    set c := ρ * (1 - 2 * u)
    set c' := ρ * (1 - 2 * u')
    set w := ρ * (2 * √(u * (1 - u)))
    set w' := ρ * (2 * √(u' * (1 - u')))
    have hPP : P' < P := by simp only [P, P']; nlinarith
    have hcc : c' < c := by simp only [c, c']; nlinarith
    rcases le_or_gt w w' with hww | hww
    · have hm := chord_lt hcc hw hww hc hc' (hP u' hu')
      have hθe : θ' = θ * (w / w') := by rw [mul_div_assoc', e, mul_div_cancel_right₀ _ hw'.ne']
      rw [hθe]
      rcases hθ.1.eq_or_lt with rfl | h0
      · simpa using hPP
      · nlinarith [mul_lt_mul_of_pos_left hm h0,
          mul_le_mul_of_nonneg_left hPP.le (sub_nonneg.2 hθ.2)]
    · have hm := chord_lt (c := -c') (c' := -c) (P' := -P) (neg_lt_neg hcc) hw' hww.le
        (ρ := ρ) (by rw [neg_sq]; exact hc') (by rw [neg_sq]; exact hc)
        (by rw [neg_sq]; exact hP u hu)
      have hθe : θ = θ' * (w' / w) := by rw [mul_div_assoc', ← e, mul_div_cancel_right₀ _ hw.ne']
      rw [hθe]
      rcases hθ'.1.eq_or_lt with rfl | h0
      · simpa using hPP
      · nlinarith [mul_lt_mul_of_pos_left hm h0,
          mul_le_mul_of_nonneg_left hPP.le (sub_nonneg.2 hθ'.2)]
  have e1' : (1 - θ) * (b₀ + (b₁ - b₀) * u) + θ * (ρ * (1 - 2 * u)) =
      (1 - θ') * (b₀ + (b₁ - b₀) * u') + θ' * (ρ * (1 - 2 * u')) := e1
  rcases lt_trichotomy u u' with hlt | rfl | hlt
  · exact absurd e1' (key hu hu' hθ hθ' e0 hlt).ne'
  · exact Prod.ext rfl (mul_right_cancel₀ (hs u hu).1.ne' e0)
  · exact absurd e1' (key hu' hu hθ' hθ e0.symm hlt).ne

lemma collapseSquare_zero (ρ b₀ b₁ u : ℝ) :
    collapseSquare ρ b₀ b₁ (u, 0) = !₂[0, (1 - u) * b₀ + u * b₁] := by
  ext j
  fin_cases j <;> simp [collapseSquare]
  ring

lemma collapseSquare_zero_left (ρ b₀ b₁ θ : ℝ) :
    collapseSquare ρ b₀ b₁ (0, θ) = !₂[0, (1 - θ) * b₀ + θ * ρ] := by
  ext j
  fin_cases j <;> simp [collapseSquare]

lemma collapseSquare_one_left (ρ b₀ b₁ θ : ℝ) :
    collapseSquare ρ b₀ b₁ (1, θ) = !₂[0, (1 - θ) * b₁ + θ * -ρ] := by
  ext j
  fin_cases j <;> simp [collapseSquare]
  ring

lemma collapseSquare_bounds {ρ b₀ b₁ : ℝ} (hρ : 0 < ρ) (h₀ : b₀ ∈ Icc (-ρ) ρ)
    (h₁ : b₁ ∈ Icc (-ρ) ρ) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    collapseSquare ρ b₀ b₁ z 0 ∈ Icc 0 ρ ∧ collapseSquare ρ b₀ b₁ z 1 ∈ Icc (-ρ) ρ := by
  obtain ⟨hu, hθ⟩ := hz
  have hs0 : 0 ≤ 2 * √(z.1 * (1 - z.1)) := mul_nonneg two_pos.le (Real.sqrt_nonneg _)
  have hs1 : 2 * √(z.1 * (1 - z.1)) ≤ 1 := by
    have h := Real.sqrt_le_sqrt
      (show z.1 * (1 - z.1) ≤ (1 / 2) ^ 2 by nlinarith [sq_nonneg (z.1 - 1 / 2)])
    rw [Real.sqrt_sq (by norm_num)] at h
    linarith
  have hb : (1 - z.1) * b₀ + z.1 * b₁ ∈ Icc (-ρ) ρ :=
    (convex_Icc (-ρ) ρ) h₀ h₁ (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 _)
  have hc : (1 - z.1) * ρ + z.1 * -ρ ∈ Icc (-ρ) ρ :=
    (convex_Icc (-ρ) ρ) ⟨by linarith, le_rfl⟩ ⟨le_rfl, by linarith⟩ (sub_nonneg.2 hu.2) hu.1
      (sub_add_cancel 1 _)
  have h := (convex_Icc (-ρ) ρ) hb hc (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 z.2)
  refine ⟨?_, ?_⟩
  · show z.2 * (ρ * (2 * √(z.1 * (1 - z.1)))) ∈ Icc 0 ρ
    exact ⟨mul_nonneg hθ.1 (mul_nonneg hρ.le hs0),
      (mul_le_of_le_one_left (mul_nonneg hρ.le hs0) hθ.2).trans (mul_le_of_le_one_right hρ.le hs1)⟩
  · show (1 - z.2) * (b₀ + (b₁ - b₀) * z.1) + z.2 * (ρ * (1 - 2 * z.1)) ∈ Icc (-ρ) ρ
    simp only [smul_eq_mul] at h
    convert h using 1
    ring

namespace MarkedSurface.ShiftBoxes

variable (B : ShiftBoxes S)

/-- The collapse of a map is injective where it is injective and meets the collapsed intervals
nowhere. -/
theorem injOn_collapse_comp {X : Type*} {g : X → S.carrier} {Z : Set X} (hg : InjOn g Z)
    (h : ∀ z ∈ Z, g z ∈ S.boundary → B.collapse (g z) ∉ S.marked) :
    InjOn (fun z => B.collapse (g z)) Z := fun z hz w hw e => by
  refine hg hz hw ?_
  by_cases h₁ : g z ∈ S.boundary <;> by_cases h₂ : g w ∈ S.boundary
  · exact B.eq_of_collapse_eq h₁ h₂ (h z hz h₁) e
  · have := B.collapse_mem_boundary h₁
    rw [show B.collapse (g z) = B.collapse (g w) from e, B.collapse_eq_unslide h₂] at this
    exact absurd this (B.unslide_notMem_boundary h₂)
  · have := B.collapse_mem_boundary h₂
    rw [← show B.collapse (g z) = B.collapse (g w) from e, B.collapse_eq_unslide h₁] at this
    exact absurd this (B.unslide_notMem_boundary h₁)
  · have e' : B.unslide (g z) = B.unslide (g w) := by
      rw [← B.collapse_eq_unslide h₁, ← B.collapse_eq_unslide h₂]
      exact e
    rw [← B.slide_unslide h₁, e', B.slide_unslide h₂]

/-- Above the straight side the half disc is off the boundary, on it on the boundary. -/
lemma point_collapseSquare {ρ b₀ b₁ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) (h₀ : b₀ ∈ Icc (-ρ) ρ)
    (h₁ : b₁ ∈ Icc (-ρ) ρ) (q : S.marked) {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) :
    collapseSquare ρ b₀ b₁ z ∈ (B.box q).coord '' (B.box q).nbhd ∧
      ((B.box q).point (collapseSquare ρ b₀ b₁ z) ∈ S.boundary ↔
        collapseSquare ρ b₀ b₁ z 0 = 0) := by
  obtain ⟨hx, hy⟩ := collapseSquare_bounds hρ.1 h₀ h₁ hz
  have hm : collapseSquare ρ b₀ b₁ z ∈ (B.box q).coord '' (B.box q).nbhd :=
    (B.box q).mem_image _ hx.1 fun j => by
      fin_cases j
      · exact (abs_of_nonneg hx.1).trans_le (hx.2.trans hρ.2)
      · exact (abs_le.2 ⟨by linarith [hy.1], hy.2⟩).trans hρ.2
  obtain ⟨hn, hc⟩ := (B.box q).point_mem hm
  exact ⟨hm, by rw [← (B.box q).coord_zero_iff _ hn, hc]⟩

end MarkedSurface.ShiftBoxes

namespace IdealTriangulation

variable (T : IdealTriangulation S)

/-- An arc which is the collapse of a semicircle moved by a map of the surface is a boundary curve,
if the moved straight side collapses to the two ends exactly outside an interval about the marked
point. -/
theorem isEdgeLink_isBoundaryCurve_of_halfDisc (hb : S.BoundaryMarked) {B : ShiftBoxes S}
    {G : CurveDiagram S} (hG : G.IsCrossingless) {i : Fin G.numCurves} (hi : G.isArc i = true)
    {ρ b₀ b₁ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) {q p₀ p₁ : S.marked} {F : S.carrier → S.carrier}
    (hFc : Continuous F) (hFi : Injective F) (hFb : ∀ x, F x ∈ S.boundary ↔ x ∈ S.boundary)
    (hFq : F q = q) (hb₀ : b₀ ∈ Ioc 0 ρ) (hb₁ : b₁ ∈ Ioc 0 ρ)
    (hcol₀ : ∀ y ∈ Icc b₀ ρ, B.collapse (F (B.tailPath q y)) = p₀)
    (hfree₀ : ∀ y ∈ Ico 0 b₀, B.collapse (F (B.tailPath q y)) ∉ S.marked)
    (hcol₁ : ∀ y ∈ Icc b₁ ρ, B.collapse (F (B.tailPath q (-y))) = p₁)
    (hfree₁ : ∀ y ∈ Ico 0 b₁, B.collapse (F (B.tailPath q (-y))) ∉ S.marked)
    (hcurve : ∀ t ∈ Icc (0 : ℝ) 1, G.curve i t = B.collapse (F (B.boxArc hρ q t)))
    {e : Fin T.numEdges} (heb : (T.edge e).IsBoundary)
    (he : MapsTo (B.tailPath q) (Ico (-2) 0) (T.edge e).inner) :
    T.IsEdgeLink e (hG.single i).flatLink ∧ (G.single i).IsBoundaryCurve := by
  set g : ℝ × ℝ → S.carrier :=
    fun z => F ((B.box q).point (collapseSquare ρ b₀ (-b₁) z)) with hg
  have hI₀ : b₀ ∈ Icc (-ρ) ρ := ⟨by linarith [hb₀.1, hρ.1], hb₀.2⟩
  have hI₁ : -b₁ ∈ Icc (-ρ) ρ := ⟨neg_le_neg hb₁.2, by linarith [hb₁.1, hρ.1]⟩
  have hsq := fun {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) =>
    B.point_collapseSquare hρ hI₀ hI₁ q hz
  have hside : ∀ {z : ℝ × ℝ} {y : ℝ}, collapseSquare ρ b₀ (-b₁) z = !₂[0, y] →
      g z = F (B.tailPath q y) := fun h => by
    rw [hg]
    exact congrArg (fun v => F ((B.box q).point v)) h
  have hvert : ∀ θ ∈ Icc (0 : ℝ) 1,
      B.collapse (g (0, θ)) = p₀ ∧ B.collapse (g (1, θ)) = p₁ := fun θ hθ => by
    refine ⟨?_, ?_⟩
    · rw [hside (collapseSquare_zero_left _ _ _ θ)]
      exact hcol₀ _ ((convex_Icc b₀ ρ) (left_mem_Icc.2 hb₀.2) (right_mem_Icc.2 hb₀.2)
        (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))
    · rw [hside (collapseSquare_one_left _ _ _ θ),
        show (1 - θ) * -b₁ + θ * -ρ = -((1 - θ) * b₁ + θ * ρ) by ring]
      exact hcol₁ _ ((convex_Icc b₁ ρ) (left_mem_Icc.2 hb₁.2) (right_mem_Icc.2 hb₁.2)
        (sub_nonneg.2 hθ.2) hθ.1 (sub_add_cancel 1 θ))
  have hsub : Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 ⊆ Icc 0 1 ×ˢ Icc 0 1 :=
    prod_mono Ioo_subset_Icc_self Subset.rfl
  -- on the boundary only the free part of the straight side
  have hfree : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, g z ∈ S.boundary →
      B.collapse (g z) ∉ S.marked := by
    rintro ⟨u, θ⟩ ⟨hu, hθ⟩ h
    have h0 := (hsq (z := (u, θ)) ⟨Ioo_subset_Icc_self hu, hθ⟩).2.1 ((hFb _).1 h)
    have hθ0 : θ = 0 := by
      by_contra hne
      have hpos : 0 < θ * (ρ * (2 * √(u * (1 - u)))) := mul_pos (lt_of_le_of_ne hθ.1 (Ne.symm hne))
        (mul_pos hρ.1 (mul_pos two_pos (Real.sqrt_pos.2 (mul_pos hu.1 (sub_pos.2 hu.2)))))
      exact hpos.ne' h0
    subst hθ0
    rw [hside (collapseSquare_zero _ _ _ u)]
    have h₀ := mul_pos hu.1 (add_pos hb₀.1 hb₁.1)
    have h₁ := mul_pos (sub_pos.2 hu.2) (add_pos hb₀.1 hb₁.1)
    rcases le_or_gt 0 ((1 - u) * b₀ + u * -b₁) with hy | hy
    · exact hfree₀ _ ⟨hy, by nlinarith [h₀]⟩
    · simpa using hfree₁ _ ⟨(neg_pos.2 hy).le, by nlinarith [h₁]⟩
  have hgi : InjOn g (Ioo 0 1 ×ˢ Icc 0 1) := fun z hz w hw h => by
    refine injOn_collapseSquare hρ.1 hI₁.1 (by linarith [hb₀.1, hb₁.1]) hb₀.2 hz hw ?_
    rw [← ((B.box q).point_mem (hsq (hsub hz)).1).2, hFi h,
      ((B.box q).point_mem (hsq (hsub hw)).1).2]
  have hgc : ContinuousOn (fun z => B.collapse (g z)) (Icc 0 1 ×ˢ Icc 0 1) :=
    (B.continuous_collapse.comp hFc).comp_continuousOn
      ((B.box q).contMDiffOn_point.continuousOn.comp
        (continuous_collapseSquare _ _ _).continuousOn fun z hz => (hsq hz).1)
  have hm : ∀ z ∈ Ioo (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, B.collapse (g z) ∉ S.marked := fun z hz => by
    by_cases h : g z ∈ S.boundary
    · exact hfree z hz h
    · rw [B.collapse_eq_unslide h]
      exact fun hm => B.unslide_notMem_boundary h (hb hm)
  have hbot : ∀ t ∈ Ioo (0 : ℝ) 1, B.collapse (g (t, 0)) ∈ (T.edge e).inner := by
    have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    obtain ⟨i₀, hi₀, -⟩ := T.exists_inner_subset_of_isPreconnected
      (C := (fun t : ℝ => B.collapse (g (t, 0))) '' Ioo 0 1) ((nonempty_Ioo.2 zero_lt_one).image _)
      (isPreconnected_Ioo.image _ (hgc.comp (f := fun t : ℝ => ((t, 0) : ℝ × ℝ)) (by fun_prop)
        fun t ht => ⟨Ioo_subset_Icc_self ht, h01⟩))
      (by
        rintro _ ⟨t, ht, rfl⟩
        refine B.collapse_mem_boundary ((hFb _).2
          ((hsq (z := (t, 0)) ⟨Ioo_subset_Icc_self ht, h01⟩).2.2 ?_))
        rw [collapseSquare_zero]
        simp)
      (by rintro _ ⟨t, ht, rfl⟩; exact hm (t, 0) ⟨ht, h01⟩)
    -- the marked point collapses to a place on the edge
    have hd : 0 < b₀ + b₁ := add_pos hb₀.1 hb₁.1
    have ht₀ : b₀ / (b₀ + b₁) ∈ Ioo (0 : ℝ) 1 :=
      ⟨div_pos hb₀.1 hd, (div_lt_one hd).2 (by linarith [hb₁.1])⟩
    obtain ⟨y, hy, hye⟩ := B.exists_collapse_marked q
    have hmid : B.collapse (g (b₀ / (b₀ + b₁), 0)) ∈ (T.edge e).inner := by
      rw [hside (collapseSquare_zero _ _ _ _),
        show (1 - b₀ / (b₀ + b₁)) * b₀ + b₀ / (b₀ + b₁) * -b₁ = 0 by field_simp; ring,
        B.tailPath_zero, hFq, hye]
      exact he hy
    obtain rfl : i₀ = e := by_contra fun hne =>
      disjoint_left.1 (T.edge_disjoint hne) (hi₀ ⟨_, ht₀, rfl⟩) hmid
    exact fun t ht => hi₀ ⟨t, ht, rfl⟩
  refine T.isEdgeLink_isBoundaryCurve_of_lens hb (L := (hG.single i).flatLink) rfl (hG.single i)
    (fun _ => ⟨hi, fun _ => rfl⟩) heb (τ := fun t => (1 - Real.cos (π * t)) / 2)
    (Ψ := fun z => B.collapse (g z)) (by fun_prop) ?_ (by simp) (by norm_num)
    (fun _ t ht => ?_) hgc ?_ (B.injOn_collapse_comp hgi hfree) hm hbot
  · intro s hs t ht hst
    have := Real.strictAntiOn_cos (ShiftBoxes.mul_pi_mem hs) (ShiftBoxes.mul_pi_mem ht)
      (mul_lt_mul_of_pos_left hst Real.pi_pos)
    dsimp only
    linarith
  · have hsin : 0 ≤ Real.sin (π * t) := Real.sin_nonneg_of_mem_Icc (ShiftBoxes.mul_pi_mem ht)
    have htop : collapseSquare ρ b₀ (-b₁) ((1 - Real.cos (π * t)) / 2, 1) =
        ShiftBoxes.circleCoord ρ t := by
      have h : (1 - Real.cos (π * t)) / 2 * (1 - (1 - Real.cos (π * t)) / 2) =
          (Real.sin (π * t) / 2) ^ 2 := by
        linear_combination (-(1 / 4 : ℝ)) * Real.sin_sq_add_cos_sq (π * t)
      ext j
      fin_cases j
      · simp only [collapseSquare, ShiftBoxes.circleCoord, h, Real.sqrt_sq (div_nonneg hsin
          two_pos.le)]
        simp [hρ.1.ne']
        ring
      · simp [collapseSquare, ShiftBoxes.circleCoord, hρ.1.ne']
        ring
    refine (show (hG.single i).flatLink.curve _ t = G.curve i t from rfl).trans ?_
    simp only [hg]
    rw [htop, hcurve t ht, B.boxArc_coe hρ q ht]
  · have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rintro u (rfl | rfl)
    · exact ⟨(hvert 0 h01).1 ▸ p₀.2, fun θ hθ => (hvert θ hθ).1.trans (hvert 0 h01).1.symm⟩
    · exact ⟨(hvert 0 h01).2 ▸ p₁.2, fun θ hθ => (hvert θ hθ).2.trans (hvert 0 h01).2.symm⟩

/-- An arc whose slide is a semicircle about a marked point, carried by a motion with compact
support to landing places, is a boundary curve on the edge that starts at the marked point. -/
theorem isEdgeLink_isBoundaryCurve_of_boxArc (hb : S.BoundaryMarked) {B : ShiftBoxes S}
    {G : CurveDiagram S} (hG : G.IsCrossingless) {i : Fin G.numCurves} (hi : G.isArc i = true)
    {ρ : ℝ} (hρ : ρ ∈ Ioc (0 : ℝ) 2) {q : S.marked}
    {Φ : S.punctured ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S.punctured} {K : Set S.punctured} (hK : IsCompact K)
    (hout : ∀ z, z ∉ K → Φ z = z)
    (hland : ∀ b, ∃ p, (Φ (B.boxArc hρ q (endParam b)) : S.carrier) ∈ B.landing p)
    (hslide : ∀ t ∈ Icc (0 : ℝ) 1, B.slideCurve G i t = Φ (B.boxArc hρ q t))
    {e : Fin T.numEdges} (heb : (T.edge e).IsBoundary)
    (he : MapsTo (B.tailPath q) (Ico (-2) 0) (T.edge e).inner) :
    T.IsEdgeLink e (hG.single i).flatLink ∧ (G.single i).IsBoundaryCurve := by
  obtain ⟨F, hFc, hFi, hFz, hFm, hFb⟩ := MarkedSurface.exists_continuous_extend hK hout
  have hI : ∀ {y}, y ∈ Icc (-ρ) ρ → y ∈ Icc (-2 : ℝ) 2 := fun hy =>
    ⟨by linarith [hy.1, hρ.2], hy.2.trans hρ.2⟩
  set γ : ℝ → S.carrier := fun y => F (B.tailPath q y)
  have hγc : ContinuousOn γ (Icc (-ρ) ρ) :=
    hFc.comp_continuousOn ((B.continuousOn_tailPath_Icc q).mono fun y hy => hI hy)
  have hγi : InjOn γ (Icc (-ρ) ρ) := fun y hy z hz h =>
    B.injOn_tailPath q (hI hy) (hI hz) (hFi h)
  have hγb : ∀ y ∈ Icc (-ρ) ρ, y ≠ 0 → γ y ∈ S.boundary ∧ γ y ∉ S.marked := fun y hy h0 =>
    ⟨(hFb _).2 (B.tailPath_mem_boundary_of_mem q (hI hy)), fun hm =>
      B.tailPath_notMem_marked_of_ne q (hI hy) h0 (hFi (hFm _ hm) ▸ hm)⟩
  have hγ0 : γ 0 = q := by simp only [γ]; rw [B.tailPath_zero, hFm _ q.2]
  have hγland : ∀ b, ∃ p, γ (bif b then -ρ else ρ) ∈ B.landing p := fun b => by
    obtain ⟨p, hp⟩ := hland b
    refine ⟨p, ?_⟩
    simp only [γ]
    rwa [← B.boxArc_endParam hρ q b, hFz]
  obtain ⟨p₀, hp₀⟩ := hγland false
  obtain ⟨p₁, hp₁⟩ := hγland true
  simp only [Bool.cond_false, Bool.cond_true] at hp₀ hp₁
  have hI₀ : Icc 0 ρ ⊆ Icc (-ρ) ρ := Icc_subset_Icc_left (neg_nonpos.2 hρ.1.le)
  have hI₁ : ∀ y ∈ Icc 0 ρ, -y ∈ Icc (-ρ) ρ := fun y hy =>
    ⟨neg_le_neg hy.2, le_trans (neg_nonpos.2 hy.1) hρ.1.le⟩
  obtain ⟨b₀, hb₀, hcol₀, hfree₀⟩ := B.exists_collapse_interval T hρ.1 (hγc.mono hI₀)
    (hγi.mono hI₀) hγ0 (fun y hy => hγb y (hI₀ (Ioc_subset_Icc_self hy)) hy.1.ne') hp₀
  obtain ⟨b₁, hb₁, hcol₁, hfree₁⟩ := B.exists_collapse_interval T (γ := fun y => γ (-y)) hρ.1
    (hγc.comp (continuous_neg.continuousOn) hI₁)
    (fun y hy z hz h => neg_injective (hγi (hI₁ y hy) (hI₁ z hz) h)) (by simpa using hγ0)
    (fun y hy => hγb _ (hI₁ y (Ioc_subset_Icc_self hy)) (neg_ne_zero.2 hy.1.ne')) hp₁
  refine T.isEdgeLink_isBoundaryCurve_of_halfDisc hb hG hi hρ hFc hFi hFb (hFm _ q.2) hb₀ hb₁
    hcol₀ hfree₀ hcol₁ hfree₁ (fun t ht => ?_) heb he
  rw [hFz, ← hslide t ht]
  rcases mem_innerDomain_or_eq_endParam (show t ∈ paramDomain (G.isArc i) by
    rw [hi]; exact ht) with hin | ⟨-, b, rfl⟩
  · rw [B.slideCurve_inner G hin, B.collapse_eq_unslide
      (B.slide_notMem_boundary (ShiftBoxes.notMem_boundary_inner G hin)),
      B.unslide_slide (ShiftBoxes.notMem_boundary_inner G hin)]
  · rw [B.slideCurve_end G hi, B.collapse_of_mem_landing (B.edgePlace_mem_landing _ _)]

end IdealTriangulation

end Canon

end
