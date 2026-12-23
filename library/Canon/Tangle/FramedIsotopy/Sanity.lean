/-
Tests of the isotopy relations of framed tangles: `FramedTangleB.FixedEndIsotopic`,
`FramedTangleB.IsotopicB` and `FramedTangleB.FreeEndIsotopic`. Explicit isotopies, with and without
a change of the framing; the isotopies given by boundary-fixing isotopies of the box; framed
tangles that are not isotopic; how a rescaling acts on the framing; the equivalence relations,
the implications between them, the renumbering of the components and the invariants, among
them the self-linking numbers of the closed components and the framing numbers of the arcs;
the strand with a kink in the blackboard framing, which is a full turn of the framing;
stacking and juxtaposition on classes; the framed links of `Canon.Knot.Framed` formed by the
closed components.
-/
import Canon.Tangle.FramedIsotopy
import Canon.Tangle.EndWord
import Canon.Lemmas.Tangle.FramedIsotopy
import Canon.Lemmas.Tangle.FramedLinking
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.LinkingExamples
import Canon.Lemmas.Tangle.Curl
import Canon.Lemmas.Tangle.FramedProductCongruence
import Canon.Lemmas.Tangle.FramedTensorIsotopy
import Canon.Tangle.FramedElementary
import Canon.Tangle.Category

namespace FramedTangleB

open Set
open scoped ContDiff

variable {a c : ℕ}

/-! ### Explicit isotopies -/

/-- The strand with an S-shaped hump is fixed-end isotopic to the vertical strand with the same
end points, both in the blackboard framing: the hump is pulled straight inside the plane `y = 0`,
and the framing vector stays `(0, -1, 0)` throughout. -/
theorem fixedEndIsotopic_humpedStrand (h : ℝ) (hh : 0 < h) :
    (∀ t, (humpedStrand h hh 1 (right_mem_Icc.2 zero_le_one)).arc 0 t =
      (1 / 2 + 1 / 4 * Real.sin (2 * Real.pi * t), 0,
        h * (1 - t) - h / 2 * Real.sin (2 * Real.pi * t))) ∧
    (∀ t, (humpedStrand h hh 0 (left_mem_Icc.2 zero_le_one)).arc 0 t = (1 / 2, 0, h * (1 - t))) ∧
    (humpedStrand h hh 1 (right_mem_Icc.2 zero_le_one)).IsBlackboard ∧
    (humpedStrand h hh 0 (left_mem_Icc.2 zero_le_one)).IsBlackboard ∧
    (humpedStrand h hh 1 (right_mem_Icc.2 zero_le_one)).FixedEndIsotopic
      (humpedStrand h hh 0 (left_mem_Icc.2 zero_le_one)) := by
  refine ⟨fun t => ?_, fun t => ?_, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩,
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, ?_⟩
  · rw [humpedStrand_arc]
    ring_nf
  · rw [humpedStrand_arc]
    simp
  · have hl : ∀ s : ℝ, 1 - Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
      ⟨by linarith [Real.smoothTransition.le_one s], by linarith [Real.smoothTransition.nonneg s]⟩
    refine ⟨fun s => humpedStrand h hh (1 - Real.smoothTransition s) (hl s),
      ⟨⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun _ => contDiff_const,
        fun j => j.elim0⟩, fun s i => ?_, ?_, ?_⟩
    · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
      simp only [humpedStrand_toTangle, TangleB.humpedStrand_arc]
      fun_prop
    · simp [TangleB.humpedStrand_arc]
    · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
        (fun j => j.elim0)
      simp
    · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
        (fun j => j.elim0)
      simp

/-- A fixed-end isotopy may change the framing. On the vertical strand directed upwards, the
field `(sin (2 π t), -1, 0)`, which swings to both sides of the blackboard direction, is not the
blackboard framing, but it gives a framed tangle that is fixed-end isotopic to the strand with
the blackboard framing. -/
theorem exists_fixedEndIsotopic_not_isBlackboard (h : ℝ) (hh : 0 < h) :
    ∃ T : FramedTangleB 1 0, T.width = 1 ∧ T.height = h ∧
      (∀ t, T.arc 0 t = (1 / 2, 0, h * t)) ∧
      (∀ t, T.arcFrame 0 t = (Real.sin (2 * Real.pi * t), -1, 0)) ∧ ¬ T.IsBlackboard ∧
      (twistedStrand h hh 0).IsBlackboard ∧ T.FixedEndIsotopic (twistedStrand h hh 0) := by
  let T : FramedTangleB 1 0 :=
    { TangleB.risingStrand h hh with
      arcFrame := fun _ t => (Real.sin (2 * Real.pi * t), -1, 0)
      circleFrame := fun j => j.elim0
      arcFrame_not_tangent := fun i t _ r => by
        rw [TangleB.deriv_risingStrand_arc]
        exact TangleB.ne_smul_vertical (Or.inr (by norm_num)) r h
      arcFrame_zero := fun _ => by simp
      arcFrame_one := fun _ => by simp
      arcFrame_contDiff := fun _ => by fun_prop
      circleFrame_not_tangent := fun j => j.elim0
      circleFrame_periodic := fun j => j.elim0
      circleFrame_contDiff := fun j => j.elim0 }
  have hB : (twistedStrand h hh 0).IsBlackboard := by
    refine ⟨fun i t _ => ?_, fun j => j.elim0⟩
    rw [twistedStrand_arcFrame]
    simp
  refine ⟨T, rfl, rfl, fun t => rfl, fun t => rfl, fun hT => ?_, hB, ?_⟩
  · have h1 := hT.1 0 (1 / 4) (by norm_num)
    have h2 : Real.sin (2 * Real.pi * (1 / 4)) = 0 := congrArg Prod.fst h1
    rw [show 2 * Real.pi * (1 / 4) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h2
    exact one_ne_zero h2
  · refine fixedEndIsotopic_of_segment rfl (fun i t _ s _ r => ?_) (fun j => j.elim0)
    rw [TangleB.deriv_risingStrand_arc]
    have e : (T.arcFrame i t +
        s • ((twistedStrand h hh 0).arcFrame i t - T.arcFrame i t)).2.1 = -1 := by
      rw [twistedStrand_arcFrame]
      show -1 + s * (-Real.cos (2 * Real.pi * ((0 : ℤ) : ℝ) * t) - -1) = -1
      simp
    refine TangleB.ne_smul_vertical (Or.inr ?_) r h
    rw [e]
    norm_num

/-- Framings of one tangle that are joined by a segment of nowhere tangent fields give fixed-end
isotopic framed tangles. -/
theorem fixedEndIsotopic_of_convex {T T' : FramedTangleB a c} (h : T.toTangleB = T'.toTangleB)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      T.arcFrame i t + s • (T'.arcFrame i t - T.arcFrame i t) ≠ r • deriv (T.arc i) t)
    (hcircle : ∀ j t, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
      T.circleFrame j t + s • (T'.circleFrame j t - T.circleFrame j t) ≠
        r • deriv (T.circle j) t) :
    T.FixedEndIsotopic T' :=
  fixedEndIsotopic_of_segment h harc hcircle

/-- Up to fixed-end isotopy the framing only matters as a field of normal directions: if the
framing vectors of two framings of one tangle differ, at every point, by a positive factor and a
multiple of the velocity, the two framed tangles are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_same_normal_direction {T T' : FramedTangleB a c}
    (h : T.toTangleB = T'.toTangleB)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, ∃ l r : ℝ, 0 < l ∧
      T'.arcFrame i t = l • T.arcFrame i t + r • deriv (T.arc i) t)
    (hcircle : ∀ j t, ∃ l r : ℝ, 0 < l ∧
      T'.circleFrame j t = l • T.circleFrame j t + r • deriv (T.circle j) t) :
    T.FixedEndIsotopic T' :=
  fixedEndIsotopic_of_eq_smul_add h harc hcircle

/-- A fixed-end isotopy of tangles through tangles whose velocity is nowhere parallel to the
`y`-axis is a fixed-end isotopy of their blackboard framings. -/
theorem fixedEndIsotopic_of_blackboard_family {T T' : FramedTangleB a c} (hT : T.IsBlackboard)
    (hT' : T'.IsBlackboard) (F : ℝ → TangleB a c) (hF : TangleB.IsSmoothFamily F)
    (hE : TangleB.HasFixedEnds F) (h0 : T.toTangleB.IsReparam (F 0))
    (h1 : (F 1).IsReparam T'.toTangleB)
    (harc : ∀ s i, ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((F s).arc i) t).1 ≠ 0 ∨ (deriv ((F s).arc i) t).2.2 ≠ 0)
    (hcircle : ∀ s j t, (deriv ((F s).circle j) t).1 ≠ 0 ∨ (deriv ((F s).circle j) t).2.2 ≠ 0) :
    T.FixedEndIsotopic T' := by
  obtain ⟨σ, τ, φ, ψ, h0⟩ := h0
  obtain ⟨σ', τ', φ', ψ', h1⟩ := h1
  have e0 : T.IsReparam (blackboard (F 0) (harc 0) (hcircle 0)) := by
    refine ⟨σ, τ, φ, ψ, h0, fun i t ht => ?_, fun j t => ?_⟩
    · rw [blackboard_arcFrame]
      exact (hT.1 i _ ((h0.arc_diffeo i).mem_Icc (h0.arc_zero i) (h0.arc_one i) ht)).symm
    · rw [blackboard_circleFrame]
      exact (hT.2 j _).symm
  have e1 : (blackboard (F 1) (harc 1) (hcircle 1)).IsReparam T' := by
    refine ⟨σ', τ', φ', ψ', h1, fun i t ht => ?_, fun j t => ?_⟩
    · rw [blackboard_arcFrame]
      exact hT'.1 _ t ht
    · rw [blackboard_circleFrame]
      exact hT'.2 _ t
  exact (e0.fixedEndIsotopic.trans (fixedEndIsotopic_blackboard hF hE harc hcircle)).trans
    e1.fixedEndIsotopic

/-- Two straight strands in the blackboard framing, in the same box, from `(x₀, 0, h)` to
`(x₁, 0, 0)` and from `(y₀, 0, h)` to `(y₁, 0, 0)`, are fixed-end isotopic only when they have
the same end points. -/
theorem fixedEndIsotopic_slantedStrand_iff (w h : ℝ) (hw : 0 < w) (hh : 0 < h)
    (x₀ x₁ y₀ y₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) w) (hy₁ : y₁ ∈ Ioo (0 : ℝ) w) :
    (∀ t, (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).arc 0 t =
      (x₀ + (x₁ - x₀) * t, 0, h * (1 - t))) ∧
    (∀ t, (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).arcFrame 0 t = (0, -1, 0)) ∧
    ((slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).FixedEndIsotopic
      (slantedStrand w h hw hh y₀ y₁ hy₀ hy₁) ↔ x₀ = y₀ ∧ x₁ = y₁) := by
  refine ⟨fun t => rfl, fun t => rfl, fun hiso => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := hiso.exists_perm_endPoint
    have e0 := hσ (0, false)
    have e1 := hσ (0, true)
    rw [Subsingleton.elim (σ 0) 0] at e0 e1
    simp only [TangleB.endPoint, slantedStrand_arc] at e0 e1
    have a0 := congrArg Prod.fst e0
    have a1 := congrArg Prod.fst e1
    simp at a0 a1
    exact ⟨a0.symm, a1.symm⟩
  · rintro ⟨rfl, rfl⟩
    exact FixedEndIsotopic.refl _

/-- A straight strand in the blackboard framing is isotopic to its image under the linear
rescaling `(x, y, z) ↦ (k x, y, m z)` of the box, again in the blackboard framing, and fixed-end
isotopic to it only when the rescaling is trivial. -/
theorem isotopic_slantedStrand_scale (w h k m : ℝ) (hw : 0 < w) (hh : 0 < h) (hk : 0 < k)
    (hm : 0 < m) (x₀ x₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w) :
    (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).IsotopicB
      (slantedStrand (k * w) (m * h) (mul_pos hk hw) (mul_pos hm hh) (k * x₀) (k * x₁)
        (mem_Ioo.2 ⟨mul_pos hk hx₀.1, mul_lt_mul_of_pos_left hx₀.2 hk⟩)
        (mem_Ioo.2 ⟨mul_pos hk hx₁.1, mul_lt_mul_of_pos_left hx₁.2 hk⟩)) ∧
    ((slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).FixedEndIsotopic
      (slantedStrand (k * w) (m * h) (mul_pos hk hw) (mul_pos hm hh) (k * x₀) (k * x₁)
        (mem_Ioo.2 ⟨mul_pos hk hx₀.1, mul_lt_mul_of_pos_left hx₀.2 hk⟩)
        (mem_Ioo.2 ⟨mul_pos hk hx₁.1, mul_lt_mul_of_pos_left hx₁.2 hk⟩)) → k = 1 ∧ m = 1) := by
  refine ⟨IsRescaling.isotopic ⟨fun x => k * x, fun z => m * z,
    TangleB.IsRescalingVia.of_forall (isIncrDiffeo_const_mul hk) (isIncrDiffeo_const_mul hm)
      (mul_zero k) rfl (mul_zero m) rfl (fun i t => ?_) (fun j => j.elim0), fun i t => ?_,
      fun j => j.elim0⟩, fun hiso => ?_⟩
  · simp only [slantedStrand_toTangle, TangleB.slantedStrand_arc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show k * x₀ + (k * x₁ - k * x₀) * t = k * (x₀ + (x₁ - x₀) * t)
      ring
    · show m * h * (1 - t) = m * (h * (1 - t))
      ring
  · simp
  · have e1 : w = k * w := hiso.toTangleB.width_eq
    have e2 : h = m * h := hiso.toTangleB.height_eq
    constructor
    · have : (k - 1) * w = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hw.ne'
    · have : (m - 1) * h = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · exact absurd h0 hh.ne'

/-- An isotopy moves the end points by one increasing map on both faces: if two straight strands
in the blackboard framing are isotopic, the end points of one lie over each other, or in a given
order, exactly when those of the other do. In particular a vertical strand is not isotopic to a
slanted one. -/
theorem isotopic_slantedStrand_imp (w h w' h' : ℝ) (hw : 0 < w) (hh : 0 < h) (hw' : 0 < w')
    (hh' : 0 < h') (x₀ x₁ y₀ y₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) w') (hy₁ : y₁ ∈ Ioo (0 : ℝ) w')
    (hiso : (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).IsotopicB
      (slantedStrand w' h' hw' hh' y₀ y₁ hy₀ hy₁)) :
    (x₀ = x₁ ↔ y₀ = y₁) ∧ (x₀ < x₁ ↔ y₀ < y₁) := by
  obtain ⟨T₁, ⟨f, g, hr, -, -⟩, hfe⟩ := hiso
  obtain ⟨σ, hσ⟩ := hfe.exists_perm_endPoint
  have e0 := hσ (0, false)
  have e1 := hσ (0, true)
  rw [Subsingleton.elim (σ 0) 0] at e0 e1
  simp only [TangleB.endPoint, hr.arc_eq, slantedStrand_arc] at e0 e1
  have a0 : y₀ = f x₀ := by simpa [TangleB.slantedStrand_arc] using congrArg Prod.fst e0
  have a1 : y₁ = f x₁ := by simpa [TangleB.slantedStrand_arc] using congrArg Prod.fst e1
  have hf := hr.diffeo_fst.strictMono
  rw [a0, a1]
  exact ⟨hf.injective.eq_iff.symm, hf.lt_iff_lt.symm⟩

/-- With free ends, any two straight strands in the blackboard framing are isotopic, whatever
their boxes: after a linear rescaling of the box, the end points slide along the top and bottom
lines. -/
theorem freeEndIsotopic_slantedStrand (w h w' h' : ℝ) (hw : 0 < w) (hh : 0 < h) (hw' : 0 < w')
    (hh' : 0 < h') (x₀ x₁ y₀ y₁ : ℝ) (hx₀ : x₀ ∈ Ioo (0 : ℝ) w) (hx₁ : x₁ ∈ Ioo (0 : ℝ) w)
    (hy₀ : y₀ ∈ Ioo (0 : ℝ) w') (hy₁ : y₁ ∈ Ioo (0 : ℝ) w') :
    (slantedStrand w h hw hh x₀ x₁ hx₀ hx₁).FreeEndIsotopic
      (slantedStrand w' h' hw' hh' y₀ y₁ hy₀ hy₁) := by
  have hk : 0 < w' / w := div_pos hw' hw
  have hm : 0 < h' / h := div_pos hh' hh
  have hkw : w' / w * w = w' := by field_simp
  have hmh : h' / h * h = h' := by field_simp
  have hz : ∀ {x : ℝ}, x ∈ Ioo (0 : ℝ) w → w' / w * x ∈ Ioo (0 : ℝ) w' := by
    intro x hx
    refine ⟨mul_pos hk hx.1, ?_⟩
    have := mul_lt_mul_of_pos_left hx.2 hk
    rwa [hkw] at this
  have hmem : ∀ {p q : ℝ}, p ∈ Ioo (0 : ℝ) w' → q ∈ Ioo (0 : ℝ) w' → ∀ s : ℝ,
      p + Real.smoothTransition s * (q - p) ∈ Ioo (0 : ℝ) w' := by
    intro p q hp hq s
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have e : p + Real.smoothTransition s * (q - p) =
        (1 - Real.smoothTransition s) * p + Real.smoothTransition s * q := by ring
    rw [e]
    constructor
    · rcases h0.eq_or_lt with h0' | h0'
      · rw [← h0']
        simpa using hp.1
      · nlinarith [hp.1, hq.1]
    · rcases h0.eq_or_lt with h0' | h0'
      · rw [← h0']
        simpa using hp.2
      · nlinarith [hp.2, hq.2]
  refine ⟨slantedStrand w' h' hw' hh' (w' / w * x₀) (w' / w * x₁) (hz hx₀) (hz hx₁),
    ⟨fun x => w' / w * x, fun z => h' / h * z,
      TangleB.IsRescalingVia.of_forall (isIncrDiffeo_const_mul hk) (isIncrDiffeo_const_mul hm)
        (mul_zero _) hkw (mul_zero _) hmh (fun i t => ?_) (fun j => j.elim0), fun i t => ?_,
      fun j => j.elim0⟩,
    fun s => slantedStrand w' h' hw' hh'
      (w' / w * x₀ + Real.smoothTransition s * (y₀ - w' / w * x₀))
      (w' / w * x₁ + Real.smoothTransition s * (y₁ - w' / w * x₁))
      (hmem (hz hx₀) hy₀ s) (hmem (hz hx₁) hy₁ s),
    ⟨⟨fun s => rfl, fun s => rfl, fun i => ?_, fun j => j.elim0⟩, fun _ => contDiff_const,
      fun j => j.elim0⟩, ?_, ?_⟩
  · simp only [slantedStrand_toTangle, TangleB.slantedStrand_arc]
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · show w' / w * x₀ + (w' / w * x₁ - w' / w * x₀) * t = w' / w * (x₀ + (x₁ - x₀) * t)
      ring
    · show h' * (1 - t) = h' / h * (h * (1 - t))
      field_simp
  · simp
  · have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
    simp only [slantedStrand_toTangle, TangleB.slantedStrand_arc]
    fun_prop
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
      (fun j => j.elim0)
    simp
  · refine isReparam_of_eqOn rfl rfl (fun i t _ => ?_) (fun j => j.elim0) (fun _ _ _ => rfl)
      (fun j => j.elim0)
    simp

/-! ### Isotopies of the box -/

/-- A boundary-fixing isotopy of the box carries a framed tangle through a fixed-end isotopy.
Let `H u`, `u ∈ ℝ`, be a jointly smooth family of diffeomorphisms of space that starts at the
identity, such that every `H u` fixes the boundary of the box `B` of `T` pointwise and maps the
box into itself and its complement into itself. If the components of `T'` are those of `T` composed
with `H 1` and the framing vectors of `T'` are the images of those of `T` under the differential
of `H 1`, then `T` and `T'` are fixed-end isotopic. -/
theorem fixedEndIsotopic_of_box_isotopy (T T' : FramedTangleB a c) (B : Set (ℝ × ℝ × ℝ))
    (hB : B = Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height))
    (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (h0 : ∀ x, H 0 x = x)
    (hdiffeo : ∀ u, ∃ K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
      Function.LeftInverse K (H u) ∧ Function.RightInverse K (H u))
    (hfix : ∀ u, ∀ x ∈ frontier B, H u x = x)
    (hbox : ∀ u, MapsTo (H u) B B) (hout : ∀ u, MapsTo (H u) Bᶜ Bᶜ)
    (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, T'.arc i t = H 1 (T.arc i t))
    (hcirc : ∀ j t, T'.circle j t = H 1 (T.circle j t))
    (hA : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1,
      T'.arcFrame i t = fderiv ℝ (H 1) (T.arc i t) (T.arcFrame i t))
    (hC : ∀ j t, T'.circleFrame j t = fderiv ℝ (H 1) (T.circle j t) (T.circleFrame j t)) :
    T.FixedEndIsotopic T' := by
  subst hB
  exact fixedEndIsotopic_of_isAmbientIsotopyRel T T' H
    ⟨hH, h0, fun u => ⟨hdiffeo u, hfix u, hbox u, hout u⟩⟩ hw hh harc hcirc hA hC

/-- Boundary-fixing isotopies of the box act on framed tangles: the image of a framed tangle
under the final map `H 1` of such an isotopy, with the framing vectors carried along by the
differential of `H 1`, is again a framed tangle in the same box, fixed-end isotopic to the given
one. In particular the differential keeps the framing nowhere tangent and fixes the framing
vector `(0, -1, 0)` at the end points. -/
theorem exists_fixedEndIsotopic_of_box_isotopy (T : FramedTangleB a c) (B : Set (ℝ × ℝ × ℝ))
    (hB : B = Icc (0 : ℝ) T.width ×ˢ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) T.height))
    (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (h0 : ∀ x, H 0 x = x)
    (hdiffeo : ∀ u, ∃ K : ℝ × ℝ × ℝ → ℝ × ℝ × ℝ, ContDiff ℝ ∞ K ∧
      Function.LeftInverse K (H u) ∧ Function.RightInverse K (H u))
    (hfix : ∀ u, ∀ x ∈ frontier B, H u x = x)
    (hbox : ∀ u, MapsTo (H u) B B) (hout : ∀ u, MapsTo (H u) Bᶜ Bᶜ) :
    ∃ T' : FramedTangleB a c, T.FixedEndIsotopic T' ∧
      T'.width = T.width ∧ T'.height = T.height ∧
      (∀ i t, T'.arc i t = H 1 (T.arc i t)) ∧ (∀ j t, T'.circle j t = H 1 (T.circle j t)) ∧
      (∀ i t, T'.arcFrame i t = fderiv ℝ (H 1) (T.arc i t) (T.arcFrame i t)) ∧
      ∀ j t, T'.circleFrame j t = fderiv ℝ (H 1) (T.circle j t) (T.circleFrame j t) := by
  subst hB
  have hamb : IsotopyExtension.IsAmbientIsotopyRel (TangleB.closedBox T.width T.height) H :=
    ⟨hH, h0, fun u => ⟨hdiffeo u, hfix u, hbox u, hout u⟩⟩
  exact ⟨T.stageImage H hamb 1,
    fixedEndIsotopic_of_isAmbientIsotopyRel T _ H hamb rfl rfl (fun _ _ _ => rfl)
      (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl),
    rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

/-- A deformation by a one-parameter family of maps of space within the class of framed
tangles is an isotopy with free ends. Let `H s` be a jointly smooth family of maps of space that
starts at the identity, and let the images of the framed tangle `T` under the maps `H s`, with
the framing vectors carried along by the differentials, be framed tangles `F s` in the box of
`T`; the end points may move along the top and bottom lines. Then `T` is isotopic with free
ends to `F 1`. -/
theorem freeEndIsotopic_of_deformation (T : FramedTangleB a c) (H : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ)
    (hH : ContDiff ℝ ∞ fun p : ℝ × (ℝ × ℝ × ℝ) => H p.1 p.2) (h0 : ∀ x, H 0 x = x)
    (F : ℝ → FramedTangleB a c) (hw : ∀ s, (F s).width = T.width)
    (hh : ∀ s, (F s).height = T.height)
    (harc : ∀ s i t, (F s).arc i t = H s (T.arc i t))
    (hcirc : ∀ s j t, (F s).circle j t = H s (T.circle j t))
    (hA : ∀ s i t, (F s).arcFrame i t = fderiv ℝ (H s) (T.arc i t) (T.arcFrame i t))
    (hC : ∀ s j t, (F s).circleFrame j t = fderiv ℝ (H s) (T.circle j t) (T.circleFrame j t)) :
    T.FreeEndIsotopic (F 1) := by
  have hid : ∀ x v, fderiv ℝ (H 0) x v = v := by
    intro x v
    have e : H 0 = id := funext h0
    rw [e]
    simp
  refine ⟨T, IsRescaling.refl T, F, ⟨⟨fun s => ?_, fun s => ?_, fun i => ?_, fun j => ?_⟩,
    fun i => ?_, fun j => ?_⟩, ?_, IsReparam.refl _⟩
  · rw [hw s, hw 0]
  · rw [hh s, hh 0]
  · have e : (fun p : ℝ × ℝ => (F p.1).arc i p.2) = fun p : ℝ × ℝ => H p.1 (T.arc i p.2) :=
      funext fun p => harc p.1 i p.2
    change ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).arc i p.2
    rw [e]
    exact hH.comp (contDiff_fst.prodMk ((T.arc_contDiff i).comp contDiff_snd))
  · have e : (fun p : ℝ × ℝ => (F p.1).circle j p.2) =
        fun p : ℝ × ℝ => H p.1 (T.circle j p.2) := funext fun p => hcirc p.1 j p.2
    change ContDiff ℝ ∞ fun p : ℝ × ℝ => (F p.1).circle j p.2
    rw [e]
    exact hH.comp (contDiff_fst.prodMk ((T.circle_contDiff j).comp contDiff_snd))
  · have e : (fun p : ℝ × ℝ => (F p.1).arcFrame i p.2) =
        fun p : ℝ × ℝ => fderiv ℝ (H p.1) (T.arc i p.2) (T.arcFrame i p.2) :=
      funext fun p => hA p.1 i p.2
    rw [e]
    exact contDiff_fderiv_stage hH contDiff_fst ((T.arc_contDiff i).comp contDiff_snd)
      ((T.arcFrame_contDiff i).comp contDiff_snd)
  · have e : (fun p : ℝ × ℝ => (F p.1).circleFrame j p.2) =
        fun p : ℝ × ℝ => fderiv ℝ (H p.1) (T.circle j p.2) (T.circleFrame j p.2) :=
      funext fun p => hC p.1 j p.2
    rw [e]
    exact contDiff_fderiv_stage hH contDiff_fst ((T.circle_contDiff j).comp contDiff_snd)
      ((T.circleFrame_contDiff j).comp contDiff_snd)
  · refine isReparam_of_eqOn (hw 0).symm (hh 0).symm (fun i t _ => ?_) (fun j t => ?_)
      (fun i t _ => ?_) (fun j t => ?_)
    · rw [harc, h0]
    · rw [hcirc, h0]
    · rw [hA, hid]
    · rw [hC, hid]

/-- The end points need only stay fixed between the parameters `0` and `1`: a smooth family of
framed tangles whose end points do not move for these parameters is a fixed-end isotopy from its
member at `0` to its member at `1`, whatever it does outside. -/
theorem fixedEndIsotopic_of_fixed_on_Icc {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F)
    (hfix : ∀ s ∈ Icc (0 : ℝ) 1, ∀ i,
      (F s).arc i 0 = (F 0).arc i 0 ∧ (F s).arc i 1 = (F 0).arc i 1) :
    (F 0).FixedEndIsotopic (F 1) := by
  have hσ : ∀ s : ℝ, Real.smoothTransition s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  refine ⟨fun s => F (Real.smoothTransition s), hF.comp Real.smoothTransition.contDiff,
    fun s i => ?_, ?_, ?_⟩
  · show (F (Real.smoothTransition s)).arc i 0 = (F (Real.smoothTransition 0)).arc i 0 ∧
      (F (Real.smoothTransition s)).arc i 1 = (F (Real.smoothTransition 0)).arc i 1
    rw [Real.smoothTransition.zero]
    exact hfix _ (hσ s) i
  · show (F 0).IsReparam (F (Real.smoothTransition 0))
    rw [Real.smoothTransition.zero]
    exact IsReparam.refl _
  · show (F (Real.smoothTransition 1)).IsReparam (F 1)
    rw [Real.smoothTransition.one]
    exact IsReparam.refl _

/-! ### Framed tangles that are not isotopic -/

/-- A strand directed upwards is not isotopic to a strand directed downwards, even with free
ends and whatever the number of turns of its framing. -/
theorem not_freeEndIsotopic_twistedStrand (h : ℝ) (hh : 0 < h) (k : ℤ) :
    (∀ t, (twistedStrand h hh k).arc 0 t = (1 / 2, 0, h * t)) ∧
    (∀ t, (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)).arc 0 t = (1 / 2, 0, h * (1 - t))) ∧
    ¬ (twistedStrand h hh k).FreeEndIsotopic
      (slantedStrand 1 h one_pos hh (1 / 2) (1 / 2) (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)
      (mem_Ioo.2 ⟨one_half_pos, one_half_lt_one⟩)) := by
  refine ⟨fun t => rfl, fun t => ?_, fun hiso => ?_⟩
  · rw [slantedStrand_arc]
    simp
  · obtain ⟨σ, hσ⟩ := hiso.toTangleB.exists_endsMatch
    have key := hσ.isTopEnd_iff (0, false)
    rw [Subsingleton.elim (σ 0) 0] at key
    simp only [TangleB.IsTopEnd, TangleB.endPoint, slantedStrand_toTangle, twistedStrand_toTangle,
      TangleB.slantedStrand_arc, TangleB.risingStrand_arc] at key
    simp only [Bool.false_eq_true, if_false, mul_zero, sub_zero, mul_one,
      TangleB.slantedStrand_height, TangleB.risingStrand_height, true_iff] at key
    exact hh.ne key

/-! ### The framing in a family, under a change of parametrisation and under a rescaling -/

/-- The framed tangles `F 0` and `F 1` of a smooth family of framed tangles are isotopic with
free ends, and in the family the framing vector at a given point of the parameter interval of an
arc, or of a closed component, depends continuously on the parameter of the family: a framing
cannot jump. -/
theorem freeEndIsotopic_of_isSmoothFamily {F : ℝ → FramedTangleB a c} (hF : IsSmoothFamily F) :
    (F 0).FreeEndIsotopic (F 1) ∧ (∀ i t, Continuous fun s => (F s).arcFrame i t) ∧
      ∀ j t, Continuous fun s => (F s).circleFrame j t :=
  ⟨⟨F 0, IsRescaling.refl _, F, hF, IsReparam.refl _, IsReparam.refl _⟩,
    hF.continuous_arcFrame, hF.continuous_circleFrame⟩

/-- Every framed tangle has a rescaling by any two increasing diffeomorphisms `f`, `g` of the
line fixing `0`: the points are moved by `(x, y, z) ↦ (f x, y, g z)` and the framing vectors by
the differential of this map, which multiplies the first coordinate by `f'` and the third
by `g'`. -/
theorem exists_isRescaling (T : FramedTangleB a c) {f g : ℝ → ℝ} (hf : TangleB.IsIncrDiffeo f)
    (hg : TangleB.IsIncrDiffeo g) (hf0 : f 0 = 0) (hg0 : g 0 = 0) :
    ∃ T' : FramedTangleB a c, T.IsRescaling T' ∧ T.IsotopicB T' ∧ T'.width = f T.width ∧
      T'.height = g T.height ∧
      (∀ i t, T'.arc i t = (f (T.arc i t).1, (T.arc i t).2.1, g (T.arc i t).2.2)) ∧
      (∀ i t, T'.arcFrame i t = (deriv f (T.arc i t).1 * (T.arcFrame i t).1,
        (T.arcFrame i t).2.1, deriv g (T.arc i t).2.2 * (T.arcFrame i t).2.2)) ∧
      (∀ j t, T'.circle j t = (f (T.circle j t).1, (T.circle j t).2.1, g (T.circle j t).2.2)) ∧
      ∀ j t, T'.circleFrame j t = (deriv f (T.circle j t).1 * (T.circleFrame j t).1,
        (T.circleFrame j t).2.1, deriv g (T.circle j t).2.2 * (T.circleFrame j t).2.2) :=
  ⟨T.rescale f g hf hg hf0 hg0, isRescaling_rescale T hf hg hf0 hg0,
    isotopic_rescale T hf hg hf0 hg0, rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ => rfl⟩

/-- Heights rescale affinely: every framed tangle is isotopic to a framed tangle in a box of
height one, its image under `(x, y, z) ↦ (x, y, z / h)`, where `h` is its height; the third
coordinate of the framing vectors is divided by `h` as well. -/
theorem exists_isotopic_height_one (T : FramedTangleB a c) :
    ∃ T' : FramedTangleB a c, T.IsotopicB T' ∧ T'.width = T.width ∧ T'.height = 1 ∧
      (∀ i t, T'.arc i t = ((T.arc i t).1, (T.arc i t).2.1, (T.arc i t).2.2 / T.height)) ∧
      (∀ i t, T'.arcFrame i t =
        ((T.arcFrame i t).1, (T.arcFrame i t).2.1, (T.arcFrame i t).2.2 / T.height)) ∧
      (∀ j t, T'.circle j t =
        ((T.circle j t).1, (T.circle j t).2.1, (T.circle j t).2.2 / T.height)) ∧
      ∀ j t, T'.circleFrame j t =
        ((T.circleFrame j t).1, (T.circleFrame j t).2.1, (T.circleFrame j t).2.2 / T.height) :=
  exists_isotopic_height_eq_one T

/-! ### The equivalence relations and the implications between them -/

/-- Fixed-end isotopy of framed tangles is an equivalence relation. -/
theorem equivalence_fixedEndIsotopic : Equivalence (FixedEndIsotopic (a := a) (c := c)) :=
  fixedEndIsotopic_equivalence

/-- Isotopy of framed tangles is an equivalence relation. -/
theorem equivalence_isotopic : Equivalence (IsotopicB (a := a) (c := c)) :=
  isotopic_equivalence

/-- Isotopy with free ends of framed tangles is an equivalence relation. -/
theorem equivalence_freeEndIsotopic : Equivalence (FreeEndIsotopic (a := a) (c := c)) :=
  freeEndIsotopic_equivalence

/-- Being the same framed tangle up to a change of parametrisation is an equivalence relation:
the framings correspond under the identical, the inverse and the composed change of
parameters. -/
theorem equivalence_isReparam : Equivalence (IsReparam (a := a) (c := c)) :=
  isReparam_equivalence

/-- Rescaling is an equivalence relation on framed tangles: the identical rescaling, the inverse
of a rescaling and the composition of two rescalings move the framing vectors by their
differentials. -/
theorem equivalence_isRescaling : Equivalence (IsRescaling (a := a) (c := c)) :=
  isRescaling_equivalence

/-- A change of parametrisation is a fixed-end isotopy: the relation is one of framed oriented
tangles. It keeps the blackboard framing. -/
theorem fixedEndIsotopic_of_isReparam {T T' : FramedTangleB a c} (h : T.IsReparam T') :
    T.FixedEndIsotopic T' ∧ (T.IsBlackboard ↔ T'.IsBlackboard) :=
  ⟨h.fixedEndIsotopic, h.isBlackboard, h.symm.isBlackboard⟩

/-- Renumbering the components does not change a framed tangle: if `T'` lists the arcs and the
closed curves of `T`, with their framings, in another order, then `T` and `T'` are the same
framed tangle up to a change of parametrisation, and so they are fixed-end isotopic. -/
theorem fixedEndIsotopic_relabel (T T' : FramedTangleB a c) (σ : Equiv.Perm (Fin a))
    (τ : Equiv.Perm (Fin c)) (hw : T.width = T'.width) (hh : T.height = T'.height)
    (harc : ∀ i t, T'.arc (σ i) t = T.arc i t ∧ T'.arcFrame (σ i) t = T.arcFrame i t)
    (hcirc : ∀ j t, T'.circle (τ j) t = T.circle j t ∧
      T'.circleFrame (τ j) t = T.circleFrame j t) :
    T.IsReparam T' ∧ T.FixedEndIsotopic T' := by
  have h : T.IsReparam T' :=
    ⟨σ, τ, fun _ t => t, fun _ t => t, TangleB.IsReparamVia.of_forall hw hh
      (fun i => ⟨TangleB.isIncrDiffeo_id, rfl, rfl, fun t _ => (harc i t).1⟩)
      (fun j => ⟨TangleB.isIncrDiffeo_id, fun _ => rfl, fun t => (hcirc j t).1⟩),
      fun i t _ => (harc i t).2, fun j t => (hcirc j t).2⟩
  exact ⟨h, h.fixedEndIsotopic⟩

/-- Two vertical strands run downwards, at `x = 1` and `x = 2`, in the blackboard framing,
listed in either order: the two framed tangles are fixed-end isotopic, although the first
strand of one and the first strand of the other have different end points. -/
theorem exists_fixedEndIsotopic_swap :
    ∃ T T' : FramedTangleB 2 0, T.width = 3 ∧ T'.width = 3 ∧ T.height = 1 ∧ T'.height = 1 ∧
      (∀ t, T.arc 0 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧ (∀ t, T.arc 1 t = ((2 : ℝ), (0 : ℝ), 1 - t)) ∧
      (∀ t, T'.arc 0 t = ((2 : ℝ), (0 : ℝ), 1 - t)) ∧
      (∀ t, T'.arc 1 t = ((1 : ℝ), (0 : ℝ), 1 - t)) ∧ T.IsBlackboard ∧ T'.IsBlackboard ∧
      T.FixedEndIsotopic T' := by
  have hp : Function.Injective ![(1 : ℝ), 2] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hp' : Function.Injective ![(2 : ℝ), 1] := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have hpw : ∀ i, ![(1 : ℝ), 2] i ∈ Ioo (0 : ℝ) 3 := by
    intro i
    fin_cases i <;> constructor <;> norm_num
  have hpw' : ∀ i, ![(2 : ℝ), 1] i ∈ Ioo (0 : ℝ) 3 := by
    intro i
    fin_cases i <;> constructor <;> norm_num
  have hd : ∀ (p : Fin 2 → ℝ) (hp : Function.Injective p) (hpw : ∀ i, p i ∈ Ioo (0 : ℝ) 3)
      (i : Fin 2), ∀ t ∈ Icc (0 : ℝ) 1,
      (deriv ((TangleB.signedStrands 3 1 (by norm_num) one_pos p ![true, true] hp hpw).arc i) t).1
        ≠ 0 ∨
      (deriv ((TangleB.signedStrands 3 1 (by norm_num) one_pos p ![true, true] hp hpw).arc i)
        t).2.2 ≠ 0 := by
    intro p hp hpw i t _
    right
    simp only [TangleB.signedStrands]
    rw [TangleB.Curve.deriv_strand]
    fin_cases i <;> simp
  refine ⟨blackboard (TangleB.signedStrands 3 1 (by norm_num) one_pos ![(1 : ℝ), 2] ![true, true]
      hp hpw) (hd _ hp hpw) (fun j => j.elim0),
    blackboard (TangleB.signedStrands 3 1 (by norm_num) one_pos ![(2 : ℝ), 1] ![true, true]
      hp' hpw') (hd _ hp' hpw') (fun j => j.elim0), rfl, rfl, rfl, rfl,
    fun t => by simp [blackboard, TangleB.signedStrands, TangleB.Curve.strand],
    fun t => by simp [blackboard, TangleB.signedStrands, TangleB.Curve.strand],
    fun t => by simp [blackboard, TangleB.signedStrands, TangleB.Curve.strand],
    fun t => by simp [blackboard, TangleB.signedStrands, TangleB.Curve.strand],
    ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, ⟨fun _ _ _ => rfl, fun j => j.elim0⟩, ?_⟩
  refine (fixedEndIsotopic_relabel _ _ (Equiv.swap 0 1) (Equiv.refl _) (by rfl) (by rfl)
    (fun i t => ?_) (fun j => j.elim0)).2
  fin_cases i <;> simp [blackboard, TangleB.signedStrands]

/-- Fixed-end isotopic framed tangles are isotopic, and isotopic framed tangles are isotopic
with free ends. -/
theorem isotopic_and_freeEndIsotopic_of_fixedEndIsotopic {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') : T.IsotopicB T' ∧ T.FreeEndIsotopic T' :=
  ⟨h.isotopic, h.isotopic.freeEndIsotopic⟩

/-- Isotopic framed tangles are isotopic with free ends. -/
theorem freeEndIsotopic_of_isotopic {T T' : FramedTangleB a c} (h : T.IsotopicB T') :
    T.FreeEndIsotopic T' :=
  h.freeEndIsotopic

/-- A rescaling of a framed tangle is isotopic to it, and it keeps the blackboard framing: the
differential of the rescaling fixes the vector `(0, -1, 0)`. -/
theorem isotopic_of_isRescaling {T T' : FramedTangleB a c} (h : T.IsRescaling T') :
    T.IsotopicB T' ∧ (T.IsBlackboard ↔ T'.IsBlackboard) :=
  ⟨h.isotopic, h.isBlackboard, h.symm.isBlackboard⟩

/-- Forgetting the framing turns each of the three isotopy relations of framed tangles into the
corresponding relation of tangles. -/
theorem toTangle_isotopic {T T' : FramedTangleB a c} :
    (T.FixedEndIsotopic T' → T.toTangleB.FixedEndIsotopic T'.toTangleB) ∧
    (T.IsotopicB T' → T.toTangleB.IsotopicB T'.toTangleB) ∧
    (T.FreeEndIsotopic T' → T.toTangleB.FreeEndIsotopic T'.toTangleB) :=
  ⟨FixedEndIsotopic.toTangleB, IsotopicB.toTangleB, FreeEndIsotopic.toTangleB⟩

/-! ### Invariants -/

/-- A fixed-end isotopy of framed tangles keeps the box and the end points of every arc, up to
the numbering of the arcs. -/
theorem box_and_ends_eq_of_fixedEndIsotopic {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') :
    T.width = T'.width ∧ T.height = T'.height ∧
      ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.arc (σ i) 0 = T.arc i 0 ∧ T'.arc (σ i) 1 = T.arc i 1 := by
  obtain ⟨σ, hσ⟩ := h.exists_perm_endPoint
  exact ⟨h.toTangleB.width_eq, h.toTangleB.height_eq, σ, fun i => ⟨hσ (i, false), hσ (i, true)⟩⟩

/-- The words of signs on the top and bottom lines are invariants of isotopy with free ends of
framed tangles, and so of isotopy and of fixed-end isotopy. -/
theorem topWord_botWord_eq_of_freeEndIsotopic {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') : T.topWord = T'.topWord ∧ T.botWord = T'.botWord :=
  ⟨h.topWord_eq, h.botWord_eq⟩

/-! ### The self-linking number -/

/-- The self-linking number of a closed component, the linking number of the component with the
curve obtained by shifting it a little along the framing, is an invariant of isotopy with free
ends of framed tangles, and so of isotopy and of fixed-end isotopy, up to the numbering of the
closed components. -/
theorem selfLinking_eq_of_freeEndIsotopic {T T' : FramedTangleB a c} (h : T.FreeEndIsotopic T') :
    ∃ τ : Equiv.Perm (Fin c), ∀ j, T'.selfLinking (τ j) = T.selfLinking j :=
  h.exists_perm_selfLinking_eq

/-- Every integer is a self-linking number: the round circle in the plane `y = 0` whose framing
makes `k` full turns about it has self-linking number `k`. Hence, by the invariance under
isotopy with free ends, two such framed circles with different numbers of turns are not
isotopic. -/
theorem selfLinking_twistedRing_of_freeEndIsotopic (k k' : ℤ) :
    (twistedRing k).selfLinking 0 = k ∧
      ((twistedRing k).FreeEndIsotopic (twistedRing k') →
        (twistedRing k').selfLinking 0 = (twistedRing k).selfLinking 0) := by
  refine ⟨selfLinking_twistedRing k, fun h => ?_⟩
  rw [selfLinking_twistedRing, selfLinking_twistedRing,
    (freeEndIsotopic_twistedRing_iff k k').1 h]

/-- The framing matters in a fixed-end isotopy: the round circle of radius `1/2` in the plane
`y = 0` with the framing making `k` full turns about it, which for `k = 0` is the blackboard
framing, is fixed-end isotopic to the same circle with `k'` turns only when `k = k'`. -/
theorem twistedRing_fixedEndIsotopic_iff (k k' : ℤ) :
    (∀ t, (twistedRing k).circle 0 t =
      (1 + 1 / 2 * Real.cos (2 * Real.pi * t), 0, 1 + 1 / 2 * Real.sin (2 * Real.pi * t))) ∧
    (∀ t, (twistedRing k).circleFrame 0 t =
      (Real.sin (2 * Real.pi * k * t) * Real.cos (2 * Real.pi * t),
        -Real.cos (2 * Real.pi * k * t),
        Real.sin (2 * Real.pi * k * t) * Real.sin (2 * Real.pi * t))) ∧
    ((twistedRing k).FixedEndIsotopic (twistedRing k') ↔ k = k') :=
  ⟨fun _ => rfl, fun _ => rfl, fun h =>
    (freeEndIsotopic_twistedRing_iff k k').1 h.isotopic.freeEndIsotopic,
    fun h => h ▸ FixedEndIsotopic.refl _⟩

/-- Round circles with framings making different numbers of turns are not isotopic, even after
a rescaling of the box. -/
theorem twistedRing_isotopic_iff (k k' : ℤ) :
    (twistedRing k).IsotopicB (twistedRing k') ↔ k = k' :=
  ⟨fun h => (freeEndIsotopic_twistedRing_iff k k').1 h.freeEndIsotopic,
    fun h => h ▸ IsotopicB.refl _⟩

/-- Round circles with framings making different numbers of turns are not isotopic with free
ends either. -/
theorem twistedRing_freeEndIsotopic_iff (k k' : ℤ) :
    (twistedRing k).FreeEndIsotopic (twistedRing k') ↔ k = k' :=
  freeEndIsotopic_twistedRing_iff k k'

/-! ### The framing number of an arc -/

/-- Framed tangles that are fixed-end isotopic have, up to the numbering of the arcs, the same
framing numbers: the number of full turns of the framing around an arc cannot change. -/
theorem exists_perm_framingNumber_eq_of_fixedEndIsotopic {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, -, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  exact exists_perm_framingNumber_eq_of_family hF hFν h₀ h₀' h₁ h₁'

/-- Framed tangles that are isotopic with free ends have, up to the numbering of the arcs, the
same framing numbers. -/
theorem exists_perm_framingNumber_eq_of_freeEndIsotopic {T T' : FramedTangleB a c}
    (h : T.FreeEndIsotopic T') :
    ∃ σ : Equiv.Perm (Fin a), ∀ i, T'.framingNumber (σ i) = T.framingNumber i := by
  obtain ⟨T₁, ⟨f, g, hfg, harc, -⟩, F, ⟨⟨-, -, hF, -⟩, hFν, -⟩, ⟨σ₀, τ₀, φ₀, ψ₀, h₀, h₀', -⟩,
    ⟨σ₁, τ₁, φ₁, ψ₁, h₁, h₁', -⟩⟩ := h
  exact exists_perm_framingNumber_eq hfg.1 hfg.2.1 hfg.2.2.2.2.2.2.1 harc hF hFν h₀ h₀' h₁ h₁'

/-- The number of turns of the framing of an arc is an isotopy invariant: two vertical strands
whose framings make `k` and `k'` full turns are isotopic as framed tangles with free ends only
when `k = k'`; the framing number of the strand with `k` turns is `k`. -/
theorem freeEndIsotopic_twistedStrand_iff (h : ℝ) (hh : 0 < h) (k k' : ℤ) :
    (twistedStrand h hh k).framingNumber 0 = k ∧
    ((twistedStrand h hh k).FreeEndIsotopic (twistedStrand h hh k') ↔ k = k') := by
  refine ⟨framingNumber_twistedStrand h hh k 0, fun hiso => ?_, ?_⟩
  · obtain ⟨σ, hσ⟩ := exists_perm_framingNumber_eq_of_freeEndIsotopic hiso
    have e := hσ 0
    rw [framingNumber_twistedStrand, framingNumber_twistedStrand] at e
    exact_mod_cast e.symm
  · rintro rfl
    exact equivalence_freeEndIsotopic.refl _

/-- The vertical strand over `(1/2, 0)`, in the box of width `1` and height `h`, directed upwards,
whose framing makes `k` full turns, by formulas. Two such strands with `k` and `k'` turns are the
same framed tangle up to a change of parametrisation, or isotopic, or fixed-end isotopic, only
when `k = k'`. -/
theorem isotopic_twistedStrand_iff (h : ℝ) (hh : 0 < h) (k k' : ℤ) :
    (twistedStrand h hh k).width = 1 ∧ (twistedStrand h hh k).height = h ∧
    (∀ t, (twistedStrand h hh k).arc 0 t = (1 / 2, 0, h * t)) ∧
    (∀ t, (twistedStrand h hh k).arcFrame 0 t =
      (Real.sin (2 * Real.pi * k * t), -Real.cos (2 * Real.pi * k * t), 0)) ∧
    ((twistedStrand h hh k).IsReparam (twistedStrand h hh k') ↔ k = k') ∧
    ((twistedStrand h hh k).IsotopicB (twistedStrand h hh k') ↔ k = k') ∧
    ((twistedStrand h hh k).FixedEndIsotopic (twistedStrand h hh k') ↔ k = k') := by
  refine ⟨rfl, rfl, fun t => rfl, fun t => rfl, ⟨fun hr => ?_, ?_⟩, ⟨fun hiso => ?_, ?_⟩,
    fun hiso => ?_, ?_⟩
  · obtain ⟨σ, τ, φ, ψ, hr, hA, -⟩ := hr
    -- the change of parameter is the identity on the parameter interval
    have hφ : ∀ t ∈ Icc (0 : ℝ) 1, φ 0 t = t := by
      intro t ht
      have e := hr.arc_eq 0 ht
      rw [Subsingleton.elim (σ 0) 0] at e
      simp only [twistedStrand_toTangle, TangleB.risingStrand_arc] at e
      have e3 : h * t = h * φ 0 t := by simpa using congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) e
      exact (mul_left_cancel₀ hh.ne' e3).symm
    -- a small parameter at which both framings have turned less than a quarter
    obtain ⟨n, hn⟩ : ∃ n : ℝ, 1 ≤ n ∧ |(k : ℝ)| < n ∧ |(k' : ℝ)| < n :=
      ⟨|(k : ℝ)| + |(k' : ℝ)| + 1, by linarith [abs_nonneg (k : ℝ), abs_nonneg (k' : ℝ)],
        by linarith [abs_nonneg (k' : ℝ)], by linarith [abs_nonneg (k : ℝ)]⟩
    have hn0 : 0 < n := by linarith
    have ht : 1 / (4 * n) ∈ Icc (0 : ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one (by positivity)]
        linarith
    have e := hA 0 _ ht
    rw [Subsingleton.elim (σ 0) 0, hφ _ ht, twistedStrand_arcFrame, twistedStrand_arcFrame] at e
    have es : Real.sin (2 * Real.pi * k' * (1 / (4 * n))) =
        Real.sin (2 * Real.pi * k * (1 / (4 * n))) := congrArg Prod.fst e
    have hmem : ∀ j : ℤ, |(j : ℝ)| < n →
        2 * Real.pi * j * (1 / (4 * n)) ∈ Icc (-(Real.pi / 2)) (Real.pi / 2) := by
      intro j hj
      have e : 2 * Real.pi * j * (1 / (4 * n)) = Real.pi / 2 * (j / n) := by
        field_simp
        ring
      have h1 : |(j : ℝ) / n| ≤ 1 := by
        rw [abs_div, abs_of_pos hn0, div_le_one hn0]
        exact hj.le
      rw [e]
      obtain ⟨h2, h3⟩ := abs_le.1 h1
      constructor <;> nlinarith [Real.pi_pos]
    have := Real.injOn_sin (hmem k' hn.2.2) (hmem k hn.2.1) es
    have hpos : 0 < 2 * Real.pi * (1 / (4 * n)) := by positivity
    have e2 : (k' : ℝ) = k := by
      have : 2 * Real.pi * (1 / (4 * n)) * (k' : ℝ) = 2 * Real.pi * (1 / (4 * n)) * k := by
        linarith
      exact mul_left_cancel₀ hpos.ne' this
    exact_mod_cast e2.symm
  · rintro rfl
    exact IsReparam.refl _
  · exact (freeEndIsotopic_twistedStrand_iff h hh k k').2.1 (freeEndIsotopic_of_isotopic hiso)
  · rintro rfl
    exact equivalence_isotopic.refl _
  · exact (freeEndIsotopic_twistedStrand_iff h hh k k').2.1
      (isotopic_and_freeEndIsotopic_of_fixedEndIsotopic hiso).2
  · rintro rfl
    exact equivalence_fixedEndIsotopic.refl _

/-! ### The first Reidemeister move -/

/-- The strand with a kink of the first Reidemeister move, by formulas: `FramedTangleB.curl pos`
lies in the box of width and height `1`, descends from `(1/2, 0, 1)` to `(1/2, 0, 0)`, its
diagram has one double point, at the parameters `1/4` and `3/4`, and it carries the blackboard
framing. It is fixed-end isotopic to the straight strand whose framing makes one full turn,
positive for the positive kink and negative for the negative one. -/
theorem curl_fixedEndIsotopic_twist (pos : Bool) :
    (curl pos).width = 1 ∧ (curl pos).height = 1 ∧
    (∀ t, (curl pos).arc 0 t =
      (1 / 2 + (if pos then 1 else -1) * (1 / 8) *
          ((1 - Real.cos (2 * Real.pi * t)) * Real.cos (2 * Real.pi * t)),
        -(1 / 8) * ((1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)),
        1 - t - 1 / 4 * ((1 - Real.cos (2 * Real.pi * t)) * Real.sin (2 * Real.pi * t)))) ∧
    (curl pos).IsBlackboard ∧
    (curl pos).FixedEndIsotopic (twist (if pos then 1 else -1)) := by
  refine ⟨rfl, rfl, fun t => ?_, curl_isBlackboard pos,
    curl_fixedEndIsotopic pos ?_ rfl (fun t _ => ?_) (fun _ _ => rfl)⟩
  · rw [curl_arc]
    rfl
  · show max (1 : ℝ) (([true] : List Bool).length : ℝ) = 1
    simp
  · show TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t = _
    simp [TangleB.Curve.strand]

/-- **The first Reidemeister move changes the blackboard framing.** `FramedTangleB.twist n` is
the straight strand over `(1/2, 0)` in the box of width and height `1`, directed downwards,
whose framing makes `n` full turns. The strand with a kink, in the blackboard framing, is
isotopic to it exactly when `n = 1` for the positive kink and `n = -1` for the negative one;
this holds for fixed-end isotopy, for isotopy and for isotopy with free ends. So a kink cannot
be removed by an isotopy of framed tangles. -/
theorem curl_isotopic_twist_iff (pos : Bool) (n : ℤ) :
    (twist n).width = 1 ∧ (twist n).height = 1 ∧
    (∀ t, (twist n).arc 0 t = (1 / 2, 0, 1 - t)) ∧
    (∀ t, (twist n).arcFrame 0 t =
      (-Real.sin (2 * Real.pi * n * Real.smoothTransition (3 * t - 1)),
        -Real.cos (2 * Real.pi * n * Real.smoothTransition (3 * t - 1)), 0)) ∧
    ((curl pos).FixedEndIsotopic (twist n) ↔ n = if pos then 1 else -1) ∧
    ((curl pos).IsotopicB (twist n) ↔ n = if pos then 1 else -1) ∧
    ((curl pos).FreeEndIsotopic (twist n) ↔ n = if pos then 1 else -1) := by
  have h1 : (curl pos).FixedEndIsotopic (twist (if pos then 1 else -1)) :=
    (curl_fixedEndIsotopic_twist pos).2.2.2.2
  have key : (curl pos).FreeEndIsotopic (twist n) → n = if pos then 1 else -1 := by
    intro h
    obtain ⟨σ, hσ⟩ := h.exists_perm_framingNumber_eq
    have e := hσ 0
    rw [Subsingleton.elim (σ 0) 0, framingNumber_curl,
      framingNumber_of_turningFrame (twist n) 0 one_pos n (fun _ _ => rfl) (fun _ _ => rfl)] at e
    cases pos
    · simp only [Bool.false_eq_true, if_false] at e ⊢
      exact_mod_cast e
    · simp only [if_true] at e ⊢
      exact_mod_cast e
  refine ⟨?_, rfl, fun t => ?_, fun _ => rfl, ⟨fun h => key h.isotopic.freeEndIsotopic, ?_⟩,
    ⟨fun h => key h.freeEndIsotopic, ?_⟩, key, ?_⟩
  · show max (1 : ℝ) (([true] : List Bool).length : ℝ) = 1
    simp
  · show TangleB.Curve.strand (1 / 2 + ((0 : Fin 1) : ℕ)) 1 true t = _
    simp [TangleB.Curve.strand]
  · rintro rfl
    exact h1
  · rintro rfl
    exact h1.isotopic
  · rintro rfl
    exact h1.isotopic.freeEndIsotopic

/-- The strands with a positive and with a negative kink, mirror images of each other, both in
the blackboard framing, have fixed-end isotopic underlying tangles, but they are not isotopic
as framed tangles, not even with free ends: their framing numbers are `1` and `-1`. -/
theorem curl_not_freeEndIsotopic_mirror :
    (curl true).toTangleB.FixedEndIsotopic (curl false).toTangleB ∧
    (curl true).framingNumber 0 = 1 ∧ (curl false).framingNumber 0 = -1 ∧
    ¬ (curl true).FreeEndIsotopic (curl false) := by
  have h1 := (curl_fixedEndIsotopic_twist true).2.2.2.2.toTangleB
  have h2 := (curl_fixedEndIsotopic_twist false).2.2.2.2.toTangleB
  have e1 : (curl true).framingNumber 0 = 1 := by
    rw [framingNumber_curl]
    simp
  have e2 : (curl false).framingNumber 0 = -1 := by
    rw [framingNumber_curl]
    simp
  refine ⟨h1.trans h2.symm, e1, e2, fun h => ?_⟩
  obtain ⟨σ, hσ⟩ := h.exists_perm_framingNumber_eq
  have e := hσ 0
  rw [Subsingleton.elim (σ 0) 0, e1, e2] at e
  norm_num at e

/-! ### Stacking and juxtaposition on classes -/

/-- **Stacking is well defined on classes.** Let `T` be `S₁` put on top of `S₂` and `T'` be
`S₁'` put on top of `S₂'`. If the factors are fixed-end isotopic, so are `T` and `T'`; if the
factors are isotopic with free ends, so are `T` and `T'`. Nothing is assumed about the way in
which the factors meet the faces of their boxes, and they may have closed components. -/
theorem isProduct_congr {a₁ c₁ a₂ c₂ : ℕ} {S₁ S₁' : FramedTangleB a₁ c₁}
    {S₂ S₂' : FramedTangleB a₂ c₂} {T T' : FramedTangleB a c} (h : S₁.IsProduct S₂ T)
    (h' : S₁'.IsProduct S₂' T') :
    (S₁.FixedEndIsotopic S₁' → S₂.FixedEndIsotopic S₂' → T.FixedEndIsotopic T') ∧
    (S₁.FreeEndIsotopic S₁' → S₂.FreeEndIsotopic S₂' → T.FreeEndIsotopic T') :=
  ⟨h.fixedEndIsotopic_congr h', h.freeEndIsotopic_congr h'⟩

/-- **Juxtaposition is well defined on classes.** Let `T` be `T₁` with `T₂` placed to its right
and `T'` be `T₁'` with `T₂'` placed to its right. If the factors are related by one of the three
isotopy relations, then `T` and `T'` are related by the same one. -/
theorem isTensor_congr {a₁ c₁ a₂ c₂ : ℕ} {T₁ T₁' : FramedTangleB a₁ c₁}
    {T₂ T₂' : FramedTangleB a₂ c₂} {T T' : FramedTangleB (a₁ + a₂) (c₁ + c₂)}
    (h : T₁.IsTensor T₂ T) (h' : T₁'.IsTensor T₂' T') :
    (T₁.FixedEndIsotopic T₁' → T₂.FixedEndIsotopic T₂' → T.FixedEndIsotopic T') ∧
    (T₁.IsotopicB T₁' → T₂.IsotopicB T₂' → T.IsotopicB T') ∧
    (T₁.FreeEndIsotopic T₁' → T₂.FreeEndIsotopic T₂' → T.FreeEndIsotopic T') :=
  ⟨h.fixedEndIsotopic h', h.isotopic h', h.freeEndIsotopic h'⟩

/-! ### Framed tangles without arcs and framed links -/

/-- **Isotopic framed tangles have equivalent framed links of closed components.** The closed
components of a framed tangle, run with period `2π` instead of period `1` and with their framing
vectors, form a framed link of `Canon.Knot.Framed`. Each of the three isotopy relations of framed
tangles restricts to an isotopy of these framed links, up to the numbering and the
parametrisation of the components, so the two framed links are equivalent as framed oriented
links with unnumbered components. For framed tangles without arcs the framed link is the whole
framed tangle. -/
theorem equivalent_framedLink_of_isotopic {T T' : FramedTangleB a c}
    (h : T.FixedEndIsotopic T' ∨ T.IsotopicB T' ∨ T.FreeEndIsotopic T')
    (L L' : Knot.FramedLink (ℝ × ℝ × ℝ) c)
    (hL : ∀ j t, L.toFun j t = T.circle j (t / (2 * Real.pi)) ∧
      L.framing j t = T.circleFrame j (t / (2 * Real.pi)))
    (hL' : ∀ j t, L'.toFun j t = T'.circle j (t / (2 * Real.pi)) ∧
      L'.framing j t = T'.circleFrame j (t / (2 * Real.pi))) : L.Equivalent L' := by
  have e : L = T.circleFramedLink :=
    Knot.FramedLink.ext' (fun j t => (hL j t).1) fun j t => (hL j t).2
  have e' : L' = T'.circleFramedLink :=
    Knot.FramedLink.ext' (fun j t => (hL' j t).1) fun j t => (hL' j t).2
  have hfree : T.FreeEndIsotopic T' := by
    rcases h with h | h | h
    · exact h.isotopic.freeEndIsotopic
    · exact h.freeEndIsotopic
    · exact h
  rw [e, e']
  exact hfree.equivalent_circleFramedLink

/-- **Isotopies of framed links inside the box are isotopies of framed tangles without arcs.**
Let `G` be a smooth family of framed links with `c` components, all of whose members lie in the
open box of width `w` and height `h`. The framed tangles without arcs in that box whose closed
curves and framing vectors are the components and the fields of `G 0` and of `G 1`, run with
period `1`, are fixed-end isotopic, hence isotopic, hence isotopic with free ends. -/
theorem isotopic_of_framedLink_family {w h : ℝ} (G : ℝ → Knot.FramedLink (ℝ × ℝ × ℝ) c)
    (hG : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).toFun j p.2)
    (hG' : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => (G p.1).framing j p.2)
    (hbox : ∀ u j t, (G u).toFun j t ∈ TangleB.openBox w h) (T T' : FramedTangleB 0 c)
    (hT : T.width = w ∧ T.height = h ∧
      ∀ j t, T.circle j t = (G 0).toFun j (2 * Real.pi * t) ∧
        T.circleFrame j t = (G 0).framing j (2 * Real.pi * t))
    (hT' : T'.width = w ∧ T'.height = h ∧
      ∀ j t, T'.circle j t = (G 1).toFun j (2 * Real.pi * t) ∧
        T'.circleFrame j t = (G 1).framing j (2 * Real.pi * t)) :
    T.FixedEndIsotopic T' ∧ T.IsotopicB T' ∧ T.FreeEndIsotopic T' := by
  have hw : 0 < w := hT.1 ▸ T.width_pos
  have hh : 0 < h := hT.2.1 ▸ T.height_pos
  have e : T = ofFramedLink w h hw hh (G 0) (hbox 0) :=
    ext_of (TangleB.ext_of hT.1 hT.2.1 (fun i => i.elim0) fun j t => (hT.2.2 j t).1)
      (fun i => i.elim0) fun j t => (hT.2.2 j t).2
  have e' : T' = ofFramedLink w h hw hh (G 1) (hbox 1) :=
    ext_of (TangleB.ext_of hT'.1 hT'.2.1 (fun i => i.elim0) fun j t => (hT'.2.2 j t).1)
      (fun i => i.elim0) fun j t => (hT'.2.2 j t).2
  have key : T.FixedEndIsotopic T' := by
    rw [e, e']
    exact fixedEndIsotopic_ofFramedLink_of_family hw hh G hG hG' hbox
  exact ⟨key, key.isotopic, key.isotopic.freeEndIsotopic⟩

end FramedTangleB
