import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.AxisMove
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.SegmentLevel
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Models of two adjacent vertices at one height

Two vertices at one height with the segment between them and their outer segments are given by two
arms, each with its node, the direction of its outer segment towards the other node, the framing
at the node and its rate along the outer segment; the other segments by their lines. Such a model
is good when nothing meets the middle segment and no framing becomes tangent. A good model whose
arms point towards each other is joined through good ones to a flat one.

## Main definitions

* `Canon.Skein.RibbonLevel.PairModel`: models of two adjacent vertices among other segments.
* `Canon.Skein.RibbonLevel.PairModel.IsGood`: the open condition on models.
* `Canon.Skein.RibbonLevel.flatModel`: models with all framings vertical.

## Main results

* `Canon.Skein.RibbonLevel.PairModel.IsGood.exists_joinedIn_flat`: the path to a flat model.
-/

noncomputable section

open Set
open scoped RealInnerProductSpace

namespace Canon.Skein.RibbonLevel

universe w

variable {ι : Type w}

/-- The vector of space over one of the plane with the given height. -/
def liftPoint (v : ℝ × ℝ) (y : ℝ) : Point := !₂[v.1, y, v.2]

@[simp] theorem planeCoords_liftPoint (v : ℝ × ℝ) (y : ℝ) :
    planeCoords (liftPoint v y) = v := by
  simp [planeCoords, liftPoint]

@[simp] theorem liftPoint_apply_one (v : ℝ × ℝ) (y : ℝ) : liftPoint v y 1 = y := by
  simp [liftPoint]

theorem liftPoint_neg (v : ℝ × ℝ) (y : ℝ) : liftPoint (-v) (-y) = -liftPoint v y := by
  ext i
  fin_cases i <;> simp [liftPoint]

@[fun_prop]
theorem Continuous.liftPoint {X : Type*} [TopologicalSpace X] {v : X → ℝ × ℝ} {y : X → ℝ}
    (hv : Continuous v) (hy : Continuous y) : Continuous fun x => liftPoint (v x) (y x) := by
  unfold RibbonLevel.liftPoint
  fun_prop

theorem inner_liftPoint (p : Point) (v : ℝ × ℝ) (y : ℝ) :
    ⟪p, liftPoint v y⟫ = p 0 * v.1 + p 1 * y + p 2 * v.2 := by
  simp [liftPoint, PiLp.inner_apply, Fin.sum_univ_three, mul_comm]

theorem inner_liftPoint_liftPoint (v w : ℝ × ℝ) (y z : ℝ) :
    ⟪liftPoint v y, liftPoint w z⟫ = v.1 * w.1 + y * z + v.2 * w.2 := by
  rw [inner_liftPoint]
  simp [liftPoint]

theorem liftPoint_zero_ne_zero {v : ℝ × ℝ} (hv : v ≠ 0) : liftPoint v 0 ≠ 0 := fun e =>
  hv (by rw [← planeCoords_liftPoint v 0, e]; simp [planeCoords])

/-- The square of the length of a nonzero vector of the plane is positive. -/
theorem inner_liftPoint_self_pos {v : ℝ × ℝ} (hv : v ≠ 0) : 0 < v.1 * v.1 + v.2 * v.2 := by
  have h := real_inner_self_pos.2 (liftPoint_zero_ne_zero hv)
  rw [inner_liftPoint_liftPoint, mul_zero, add_zero] at h
  exact h

/-- An arm: a node in the plane, a direction towards it, a framing there and its rate. -/
abbrev Arm : Type := (ℝ × ℝ) × Point × Point × Point

namespace Arm

/-- The node. -/
@[simp] abbrev centre (A : Arm) : ℝ × ℝ := A.1

/-- The direction. -/
@[simp] abbrev dir (A : Arm) : Point := A.2.1

/-- The framing at the node. -/
@[simp] abbrev frame (A : Arm) : Point := A.2.2.1

/-- The change of the framing for one unit of height. -/
@[simp] abbrev rate (A : Arm) : Point := A.2.2.2

/-- The direction is up or down as `s` says and does not become tangent to the framing while it
turns to the horizontal vector `D`. -/
def IsGood (A : Arm) (s : ℝ) (D : ℝ × ℝ) : Prop :=
  0 < s * A.dir 1 ∧
    ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(1 - α) • A.dir + α • liftPoint D 0, A.frame]

end Arm

/-- Two arms and the other segments, each by a point at a height and its change for one unit of
height. -/
abbrev PairModel (ι : Type w) : Type w :=
  Arm × Arm × (ι → ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)))

namespace PairModel

/-- The first arm. -/
@[simp] abbrev armA (M : PairModel ι) : Arm := M.1

/-- The second arm. -/
@[simp] abbrev armB (M : PairModel ι) : Arm := M.2.1

/-- The other segments. -/
@[simp] abbrev others (M : PairModel ι) (i : ι) : ((ℝ × ℝ) × (ℝ × ℝ)) × ((ℝ × ℝ) × (ℝ × ℝ)) :=
  M.2.2 i

/-- The horizontal vector of the middle segment. -/
@[simp] abbrev gap (M : PairModel ι) : ℝ × ℝ := M.armB.centre - M.armA.centre

/-- Nothing meets the middle segment and no framing becomes tangent. -/
structure IsGood (M : PairModel ι) (s t : ℝ) : Prop where
  gap_ne : M.gap ≠ 0
  isLevel_others : IsLevel fun i => (M.others i).1
  apart : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, (M.others i).1.1 ≠ M.armA.centre + x • M.gap
  isGood_armA : M.armA.IsGood s M.gap
  isGood_armB : M.armB.IsGood t (-M.gap)
  middle : ∀ x ∈ Icc (0 : ℝ) 1,
    LinearIndependent ℝ ![liftPoint M.gap 0, (1 - x) • M.armA.frame + x • M.armB.frame]

end PairModel

/-- A model with the middle vector `Δ` at `U`, vertical framings and the others at rest. -/
def flatModel (U Δ : ℝ × ℝ) (s t : ℝ) (o : Level ι) : PairModel ι :=
  ((U, liftPoint Δ s, liftPoint 0 1, 0), (U + Δ, liftPoint (-Δ) t, liftPoint 0 1, 0),
    fun i => (o i, 0))

section Independence

variable {d D f : Point}

/-- A framing not tangent while a direction turns to `D` stays so while it is moved along `D`
to be orthogonal to it. -/
theorem independent_sub_smul
    (h : ∀ α ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ ![(1 - α) • d + α • D, f]) (hd : 0 < ⟪d, D⟫)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1) :
    LinearIndependent ℝ ![(1 - α) • d + α • D, f - (r * (⟪f, D⟫ / ⟪D, D⟫)) • D] := by
  have hDD : 0 < ⟪D, D⟫ := real_inner_self_pos.2 fun e => by simp [e] at hd
  set c := ⟪f, D⟫ / ⟪D, D⟫ with hc
  have hcD : ⟪f, D⟫ = c * ⟪D, D⟫ := by rw [hc]; field_simp
  set K := (1 - α) * ⟪d, D⟫ + α * ⟪D, D⟫ with hK
  have hKpos : 0 < K := by
    rcases hα.1.eq_or_lt with rfl | h'
    · simpa [hK] using hd
    · have := mul_pos h' hDD
      have := mul_nonneg (sub_nonneg.2 hα.2) hd.le
      linarith
  refine LinearIndependent.pair_iff.2 fun x y e => ?_
  have e' := congrArg (fun v : Point => ⟪v, D⟫) e
  simp only [inner_add_left, inner_sub_left, real_inner_smul_left, inner_zero_left] at e'
  rcases eq_or_ne y 0 with rfl | hy
  · refine ⟨(mul_eq_zero.1 (?_ : x * K = 0)).resolve_right hKpos.ne', rfl⟩
    rw [hK]
    linarith
  exfalso
  set β := -x / y with hβ
  have hx : x = -(β * y) := by rw [hβ]; field_simp
  clear_value β
  subst x
  have hf : f = (β * (1 - α)) • d + (β * α + r * c) • D := by
    refine smul_right_injective Point hy (sub_eq_zero.1 ?_)
    rw [← e]
    module
  have hbK : β * K = (1 - r) * c * ⟪D, D⟫ := by
    refine mul_left_cancel₀ hy ?_
    rw [hK]
    linear_combination -e' + y * hcD
  have hsame : 0 ≤ β * (r * c) := by
    refine nonneg_of_mul_nonneg_left (b := K) ?_ hKpos
    rw [show β * (r * c) * K = r * (1 - r) * (c * c) * ⟪D, D⟫ by linear_combination r * c * hbK]
    exact mul_nonneg (mul_nonneg (mul_nonneg hr.1 (sub_nonneg.2 hr.2)) (mul_self_nonneg c)) hDD.le
  set μ := β + r * c with hμ
  rcases eq_or_ne μ 0 with h0 | h0
  · have hb : β = 0 := by nlinarith [mul_self_nonneg β]
    refine (h 1 (right_mem_Icc.2 zero_le_one)).ne_zero 1 ?_
    have : r * c = 0 := by linarith
    simp [hf, hb, this]
  have hpos : 0 < μ * μ := mul_self_pos.2 h0
  have hα' : (β * α + r * c) / μ ∈ Icc (0 : ℝ) 1 := by
    rw [show (β * α + r * c) / μ = (β * α + r * c) * μ / (μ * μ) by field_simp]
    refine ⟨div_nonneg ?_ hpos.le, (div_le_one hpos).2 ?_⟩ <;> rw [hμ] <;>
      nlinarith [mul_nonneg hα.1 (mul_self_nonneg β), mul_nonneg hα.1 hsame,
        mul_nonneg (sub_nonneg.2 hα.2) (mul_self_nonneg β),
        mul_nonneg (sub_nonneg.2 hα.2) hsame, mul_self_nonneg (r * c)]
  refine one_ne_zero (neg_eq_zero.1 (LinearIndependent.pair_iff.1 (h _ hα') μ (-1) ?_).2)
  rw [neg_one_smul, ← sub_eq_add_neg, sub_eq_zero, smul_add, smul_smul, smul_smul, mul_sub,
    mul_div_cancel₀ _ h0, mul_one, hf]
  congr 2
  rw [hμ]
  ring

/-- Adding a multiple of `D` to `f` keeps them independent. -/
theorem independent_add_smul (h : LinearIndependent ℝ ![D, f]) (c : ℝ) :
    LinearIndependent ℝ ![D, f + c • D] :=
  LinearIndependent.pair_iff.2 fun x y e => by
    obtain ⟨h₁, rfl⟩ := LinearIndependent.pair_iff.1 h (x + y * c) y (by rw [← e]; module)
    exact ⟨by linarith, rfl⟩

/-- A nonzero vector orthogonal to `D` is independent of a direction with a positive part
along it. -/
theorem independent_of_orthogonal (hd : 0 < ⟪d, D⟫) (hf : ⟪f, D⟫ = 0) (hf₀ : f ≠ 0) :
    LinearIndependent ℝ ![d, f] :=
  LinearIndependent.pair_iff.2 fun x y e => by
    have e' := congrArg (fun v : Point => ⟪v, D⟫) e
    simp only [inner_add_left, real_inner_smul_left, inner_zero_left, hf, mul_zero,
      add_zero] at e'
    obtain rfl := (mul_eq_zero.1 e').resolve_right hd.ne'
    simpa [hf₀] using e

/-- An orthogonal framing makes an arm good. -/
theorem Arm.isGood_of_orthogonal {A : Arm} {s : ℝ} {v : ℝ × ℝ} (hv : v ≠ 0)
    (hs : 0 < s * A.dir 1) (hd : 0 < ⟪A.dir, liftPoint v 0⟫)
    (hf : ⟪A.frame, liftPoint v 0⟫ = 0) (hf₀ : A.frame ≠ 0) : A.IsGood s v :=
  ⟨hs, fun α hα => independent_of_orthogonal (D := liftPoint v 0) (by
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left]
    have hDD := real_inner_self_pos.2 (liftPoint_zero_ne_zero hv)
    rcases hα.1.eq_or_lt with rfl | h'
    · simpa using hd
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hα.2) hd.le) (mul_pos h' hDD))
    hf hf₀⟩

end Independence

namespace PairModel

variable {s t : ℝ}

/-- A model with flat framings is good when its others avoid the middle segment. -/
theorem isGood_flatModel {U Δ : ℝ × ℝ} {o : Level ι} (hs : s ≠ 0) (ht : t ≠ 0) (hΔ : Δ ≠ 0)
    (ho : IsLevel o) (hx : ∀ i, ∀ x ∈ Icc (0 : ℝ) 1, (o i).1 ≠ U + x • Δ) :
    (flatModel U Δ s t o).IsGood s t := by
  have hpos := inner_liftPoint_self_pos hΔ
  have e1 : liftPoint (0 : ℝ × ℝ) 1 ≠ 0 := fun e => by
    simpa using congrArg (fun v : Point => v 1) e
  have hg : (flatModel U Δ s t o).gap = Δ := by simp [gap, flatModel]
  refine ⟨by rwa [hg], ho, fun i x hx' => ?_, ?_, ?_, fun x _ => ?_⟩ <;> rw [hg]
  · exact hx i x hx'
  · exact Arm.isGood_of_orthogonal hΔ (by simpa [flatModel] using mul_self_pos.2 hs)
      (by simpa [flatModel, inner_liftPoint_liftPoint] using hpos)
      (by simp [flatModel, inner_liftPoint_liftPoint]) e1
  · exact Arm.isGood_of_orthogonal (neg_ne_zero.2 hΔ)
      (by simpa [flatModel] using mul_self_pos.2 ht)
      (by simpa [flatModel, inner_liftPoint_liftPoint] using hpos)
      (by simp [flatModel, inner_liftPoint_liftPoint]) e1
  · refine independent_of_orthogonal (D := liftPoint Δ 0)
      (real_inner_self_pos.2 (liftPoint_zero_ne_zero hΔ)) ?_ ?_
    · simp [flatModel, inner_add_left, real_inner_smul_left, inner_liftPoint_liftPoint]
    · simp [flatModel, ← add_smul, e1]

/-- A path of good models joins its ends. -/
private theorem joinedIn_of_path {f : ℝ → PairModel ι} (hf : Continuous f)
    (h : ∀ r ∈ Icc (0 : ℝ) 1, (f r).IsGood s t) :
    JoinedIn {N : PairModel ι | N.IsGood s t} (f 0) (f 1) :=
  JoinedIn.ofLine hf.continuousOn rfl rfl <| by
    rintro _ ⟨r, hr, rfl⟩
    exact h r hr

variable {M : PairModel ι}

/-- The framings are made orthogonal to the middle and the rates are taken away. -/
private theorem IsGood.joinedIn_orthogonal (h : M.IsGood s t)
    (hA : 0 < ⟪M.armA.dir, liftPoint M.gap 0⟫) (hB : 0 < ⟪M.armB.dir, liftPoint (-M.gap) 0⟫) :
    ∃ fA fB : Point,
      JoinedIn {N : PairModel ι | N.IsGood s t} M
        ((M.armA.centre, M.armA.dir, fA, 0), (M.armB.centre, M.armB.dir, fB, 0),
          fun i => ((M.others i).1, 0)) ∧
      ⟪fA, liftPoint M.gap 0⟫ = 0 ∧ ⟪fB, liftPoint M.gap 0⟫ = 0 ∧
      ∀ x ∈ Icc (0 : ℝ) 1, (1 - x) • fA + x • fB ≠ 0 := by
  set D := liftPoint M.gap 0 with hD
  set D' := liftPoint (-M.gap) 0 with hD'
  have hDD : D' = -D := by rw [hD', hD, ← liftPoint_neg, neg_zero]
  have hpos : 0 < ⟪D, D⟫ := real_inner_self_pos.2 (liftPoint_zero_ne_zero h.gap_ne)
  set a := ⟪M.armA.frame, D⟫ / ⟪D, D⟫ with ha
  set b := ⟪M.armB.frame, D'⟫ / ⟪D', D'⟫ with hb
  let f : ℝ → PairModel ι := fun r =>
    ((M.armA.centre, M.armA.dir, M.armA.frame - (r * a) • D, (1 - r) • M.armA.rate),
      (M.armB.centre, M.armB.dir, M.armB.frame - (r * b) • D', (1 - r) • M.armB.rate),
      fun i => ((M.others i).1, (1 - r) • (M.others i).2))
  have mid : ∀ r, ∀ x ∈ Icc (0 : ℝ) 1, LinearIndependent ℝ
      ![D, (1 - x) • (M.armA.frame - (r * a) • D) + x • (M.armB.frame - (r * b) • D')] :=
    fun r x hx => by
      convert independent_add_smul (h.middle x hx) (x * (r * b) - (1 - x) * (r * a)) using 3
      rw [hDD]
      module
  have good : ∀ r ∈ Icc (0 : ℝ) 1, (f r).IsGood s t := fun r hr =>
    ⟨h.gap_ne, h.isLevel_others, h.apart,
      ⟨h.isGood_armA.1, fun α hα => independent_sub_smul h.isGood_armA.2 hA hr hα⟩,
      ⟨h.isGood_armB.1, fun α hα => independent_sub_smul h.isGood_armB.2 hB hr hα⟩, mid r⟩
  refine ⟨M.armA.frame - a • D, M.armB.frame - b • D', ?_, ?_, ?_, fun x hx e => ?_⟩
  · simpa [f] using joinedIn_of_path (f := f) (by fun_prop) good
  · rw [inner_sub_left, real_inner_smul_left, ha]
    field_simp
    ring
  · rw [hb, hDD]
    simp only [inner_sub_left, real_inner_smul_left, inner_neg_left, inner_neg_right, neg_neg]
    field_simp
    ring
  · exact (mid 1 x hx).ne_zero 1 (by simpa using e)

/-- With orthogonal framings the arms turn to the middle and the framings to the vertical. -/
private theorem joinedIn_vertical {U V : ℝ × ℝ} {dA dB fA fB : Point} {o : Level ι}
    (h : PairModel.IsGood ((U, dA, fA, 0), (V, dB, fB, 0), fun i => (o i, 0)) s t)
    (hA : 0 < ⟪dA, liftPoint (V - U) 0⟫) (hB : 0 < ⟪dB, liftPoint (-(V - U)) 0⟫)
    (fa : ⟪fA, liftPoint (V - U) 0⟫ = 0) (fb : ⟪fB, liftPoint (V - U) 0⟫ = 0)
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x) • fA + x • fB ≠ 0) :
    JoinedIn {N : PairModel ι | N.IsGood s t} ((U, dA, fA, 0), (V, dB, fB, 0), fun i => (o i, 0))
      (flatModel U (V - U) s t o) := by
  set Δ := V - U with hΔ
  have hΔ0 : Δ ≠ 0 := h.gap_ne
  have hs : s ≠ 0 := left_ne_zero_of_mul h.isGood_armA.1.ne'
  have ht : t ≠ 0 := left_ne_zero_of_mul h.isGood_armB.1.ne'
  have hneg : liftPoint (-Δ) 0 = -liftPoint Δ 0 := by rw [← liftPoint_neg, neg_zero]
  have hpos := inner_liftPoint_self_pos hΔ0
  have turned : ∀ {a b ga gb : Point}, 0 < s * a 1 → 0 < t * b 1 → 0 < ⟪a, liftPoint Δ 0⟫ →
      0 < ⟪b, liftPoint (-Δ) 0⟫ → ⟪ga, liftPoint Δ 0⟫ = 0 → ⟪gb, liftPoint Δ 0⟫ = 0 →
      (∀ x ∈ Icc (0 : ℝ) 1, (1 - x) • ga + x • gb ≠ 0) →
      PairModel.IsGood ((U, a, ga, 0), (V, b, gb, 0), fun i => (o i, 0)) s t := by
    intro a b ga gb sa sb ia ib oa ob hg
    refine ⟨hΔ0, h.isLevel_others, h.apart, Arm.isGood_of_orthogonal hΔ0 sa ia oa ?_,
      Arm.isGood_of_orthogonal (neg_ne_zero.2 hΔ0) sb ib ?_ ?_,
      fun x hx => independent_of_orthogonal (D := liftPoint Δ 0)
        (real_inner_self_pos.2 (liftPoint_zero_ne_zero hΔ0)) ?_ (hg x hx)⟩
    · simpa using hg 0 (left_mem_Icc.2 zero_le_one)
    · show ⟪gb, liftPoint (-Δ) 0⟫ = 0
      rw [hneg, inner_neg_right, ob, neg_zero]
    · simpa using hg 1 (right_mem_Icc.2 zero_le_one)
    · simp [inner_add_left, real_inner_smul_left, oa, ob]
  -- the directions
  have dir : ∀ {c : ℝ} {d : Point} {v : ℝ × ℝ}, 0 < c * d 1 → 0 < ⟪d, liftPoint v 0⟫ → v ≠ 0 →
      ∀ r ∈ Icc (0 : ℝ) 1, 0 < c * ((1 - r) • d + r • liftPoint v c) 1 ∧
        0 < ⟪(1 - r) • d + r • liftPoint v c, liftPoint v 0⟫ := by
    intro c d v hc hd hv r hr
    have hvv : 0 < ⟪liftPoint v c, liftPoint v 0⟫ := by
      simpa [inner_liftPoint_liftPoint] using inner_liftPoint_self_pos hv
    have hcc : 0 < c * c := mul_self_pos.2 (left_ne_zero_of_mul hc.ne')
    simp only [PiLp.add_apply, PiLp.smul_apply, liftPoint_apply_one, smul_eq_mul, inner_add_left,
      real_inner_smul_left]
    rcases hr.1.eq_or_lt with rfl | hr'
    · simpa using And.intro hc hd
    · have := mul_pos hr' hcc
      have := mul_pos hr' hvv
      have := mul_nonneg (sub_nonneg.2 hr.2) hc.le
      have := mul_nonneg (sub_nonneg.2 hr.2) hd.le
      constructor <;> nlinarith
  have j₁ : JoinedIn {N : PairModel ι | N.IsGood s t}
      ((U, dA, fA, 0), (V, dB, fB, 0), fun i => (o i, 0))
      ((U, liftPoint Δ s, fA, 0), (V, liftPoint (-Δ) t, fB, 0), fun i => (o i, 0)) := by
    simpa using joinedIn_of_path (f := fun r => ((U, (1 - r) • dA + r • liftPoint Δ s, fA, 0),
      (V, (1 - r) • dB + r • liftPoint (-Δ) t, fB, 0), fun i => (o i, 0))) (by fun_prop)
      fun r hr => turned (dir h.isGood_armA.1 hA hΔ0 r hr).1
        (dir h.isGood_armB.1 hB (neg_ne_zero.2 hΔ0) r hr).1
        (dir h.isGood_armA.1 hA hΔ0 r hr).2
        (dir h.isGood_armB.1 hB (neg_ne_zero.2 hΔ0) r hr).2 fa fb hf
  have ia : 0 < ⟪liftPoint Δ s, liftPoint Δ 0⟫ := by
    simpa [inner_liftPoint_liftPoint] using hpos
  have ib : 0 < ⟪liftPoint (-Δ) t, liftPoint (-Δ) 0⟫ := by
    simpa [inner_liftPoint_liftPoint] using hpos
  have same : ∀ {ga gb : Point}, ⟪ga, liftPoint Δ 0⟫ = 0 → ⟪gb, liftPoint Δ 0⟫ = 0 →
      (∀ x ∈ Icc (0 : ℝ) 1, (1 - x) • ga + x • gb ≠ 0) →
      PairModel.IsGood ((U, liftPoint Δ s, ga, 0), (V, liftPoint (-Δ) t, gb, 0),
        fun i => (o i, 0)) s t :=
    turned (by simpa using mul_self_pos.2 hs) (by simpa using mul_self_pos.2 ht) ia ib
  -- one framing
  have j₂ : JoinedIn {N : PairModel ι | N.IsGood s t}
      ((U, liftPoint Δ s, fA, 0), (V, liftPoint (-Δ) t, fB, 0), fun i => (o i, 0))
      ((U, liftPoint Δ s, fA, 0), (V, liftPoint (-Δ) t, fA, 0), fun i => (o i, 0)) := by
    simpa using joinedIn_of_path (f := fun r => ((U, liftPoint Δ s, fA, 0),
      (V, liftPoint (-Δ) t, (1 - r) • fB + r • fA, 0), fun i => (o i, 0))) (by fun_prop)
      fun r hr => same fa (by simp [inner_add_left, real_inner_smul_left, fa, fb]) fun x hx => by
        convert hf (x * (1 - r)) ⟨mul_nonneg hx.1 (sub_nonneg.2 hr.2), by
          nlinarith [hx.1, hx.2, hr.1, hr.2]⟩ using 1
        module
  -- in the plane orthogonal to the middle
  set J := liftPoint (-Δ.2, Δ.1) 0 with hJ
  set E := liftPoint (0 : ℝ × ℝ) 1 with hE
  set k := (fA 2 * Δ.1 - fA 0 * Δ.2) / (Δ.1 * Δ.1 + Δ.2 * Δ.2) with hk
  have hfA : fA = fA 1 • E + k • J := by
    have horth : fA 0 * Δ.1 + fA 2 * Δ.2 = 0 := by simpa [inner_liftPoint] using fa
    have hk' : k * (Δ.1 * Δ.1 + Δ.2 * Δ.2) = fA 2 * Δ.1 - fA 0 * Δ.2 := by
      rw [hk, div_mul_cancel₀ _ hpos.ne']
    ext i
    fin_cases i <;> simp [hE, hJ, liftPoint]
    · refine mul_left_cancel₀ hpos.ne' ?_
      linear_combination Δ.2 * hk' + Δ.1 * horth
    · refine mul_left_cancel₀ hpos.ne' ?_
      linear_combination -Δ.1 * hk' + Δ.2 * horth
  have hco : (fA 1, k) ≠ (0 : ℝ × ℝ) := fun e => by
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    have := hf 0 (left_mem_Icc.2 zero_le_one)
    simp only [sub_zero, one_smul, zero_smul, add_zero] at this
    exact this (by rw [hfA, e₁, e₂, zero_smul, zero_smul, add_zero])
  obtain ⟨P, hPc, hP0, hP1, hPne⟩ := exists_path_ne_zero hco (v := (1, 0)) (by simp)
  have j₃ : JoinedIn {N : PairModel ι | N.IsGood s t}
      ((U, liftPoint Δ s, fA, 0), (V, liftPoint (-Δ) t, fA, 0), fun i => (o i, 0))
      (flatModel U Δ s t o) := by
    have := joinedIn_of_path (s := s) (t := t)
      (f := fun r => ((U, liftPoint Δ s, (P r).1 • E + (P r).2 • J, 0),
        (V, liftPoint (-Δ) t, (P r).1 • E + (P r).2 • J, 0), fun i => (o i, 0))) (by fun_prop)
      fun r _ => by
        have hor : ⟪(P r).1 • E + (P r).2 • J, liftPoint Δ 0⟫ = 0 := by
          simp [inner_add_left, real_inner_smul_left, hE, hJ, inner_liftPoint_liftPoint]
          right
          ring
        refine same hor hor fun x _ e => hPne r ?_
        rw [← add_smul, sub_add_cancel, one_smul] at e
        have e1 : (P r).1 = 0 := by
          simpa [hE, hJ] using congrArg (fun v : Point => v 1) e
        rw [e1, zero_smul, zero_add, smul_eq_zero] at e
        refine Prod.ext e1 (e.resolve_right fun hJ0 => hpos.ne' ?_)
        have := congrArg planeCoords hJ0
        rw [hJ, planeCoords_liftPoint] at this
        obtain ⟨a, b⟩ := Prod.mk.inj this
        simp only [PiLp.zero_apply, neg_eq_zero] at a b
        simp [a, b]
    rw [hP0, hP1, ← hfA] at this
    simp only [one_smul, zero_smul, add_zero] at this
    rw [flatModel, show U + Δ = V by rw [hΔ]; abel]
    exact this
  exact j₁.trans (j₂.trans j₃)

/-- A good model whose arms point towards each other is joined through good ones to a flat one
on the axis, with a middle short against the gaps and given framings of the others. -/
theorem IsGood.exists_joinedIn_flat [Finite ι] (h : M.IsGood s t)
    (hA : 0 < ⟪M.armA.dir, liftPoint M.gap 0⟫) (hB : 0 < ⟪M.armB.dir, liftPoint (-M.gap) 0⟫)
    {f : ι → ℝ × ℝ} (hf : ∀ i, f i ≠ 0) :
    ∃ (x μ : ℝ) (o : Level ι), JoinedIn {N : PairModel ι | N.IsGood s t} M
        (flatModel (x, 0) (μ, 0) s t o) ∧
      0 < μ ∧ (Function.Injective fun i => (o i).1.1) ∧
      ∀ i, (o i).1.2 = 0 ∧ (o i).2 = f i ∧ 2 * μ < |(o i).1.1 - x| := by
  obtain ⟨fA, fB, j₁, fa, fb, hab⟩ := h.joinedIn_orthogonal hA hB
  set U := M.armA.centre with hU
  set V := M.armB.centre with hV
  set Δ := V - U with hΔdef
  set o₀ : Level ι := fun i => (M.others i).1 with ho₀
  have hΔ : Δ ≠ 0 := h.gap_ne
  have hs : s ≠ 0 := left_ne_zero_of_mul h.isGood_armA.1.ne'
  have ht : t ≠ 0 := left_ne_zero_of_mul h.isGood_armB.1.ne'
  have j₂ := joinedIn_vertical j₁.target_mem hA hB fa fb hab
  -- the others and the node move to the axis
  have hl : IsLevel (Sum.elim o₀ fun _ : Unit => (U, ((1, 0) : ℝ × ℝ))) := by
    refine ⟨?_, ?_⟩
    · rintro (i | i) (j | j) hij <;> simp only [Sum.elim_inl, Sum.elim_inr] at hij
      · exact congrArg Sum.inl (h.isLevel_others.1 hij)
      · exact absurd (by simpa using hij) (h.apart i 0 (left_mem_Icc.2 zero_le_one))
      · exact absurd (by simpa using hij.symm) (h.apart j 0 (left_mem_Icc.2 zero_le_one))
      · rfl
    · rintro (i | i)
      exacts [h.isLevel_others.2 i, by simp]
  obtain ⟨γ, hγc, hγ0, hγl, hγ1⟩ := hl.exists_path_axis
    (f := Sum.elim f fun _ => (1, 0)) <| by
      rintro (i | i)
      exacts [hf i, by simp]
  obtain ⟨P, hPc, hP0, hP1, hPne⟩ := exists_path_ne_zero hΔ (v := (1, 0)) (by simp)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hPc.continuousOn (s := Icc 0 1))
  have hne : ∀ r i, (γ r (.inl i)).1 ≠ (γ r (.inr ())).1 := fun r i e =>
    Sum.inl_ne_inr ((hγl r).1 e)
  have hmin : ∀ i, ∃ m : ℝ, 0 < m ∧ ∀ r ∈ Icc (0 : ℝ) 1,
      m ≤ ‖(γ r (.inl i)).1 - (γ r (.inr ())).1‖ := fun i =>
    isCompact_Icc.exists_forall_le' (by fun_prop)
      fun r _ => norm_pos_iff.2 (sub_ne_zero.2 (hne r i))
  choose m hm hms using hmin
  obtain ⟨l, hl0, hl1, hlm⟩ : ∃ l : ℝ, 0 < l ∧ l ≤ 1 ∧ ∀ i, 2 * l * (K + 1) < m i := by
    have ev : ∀ᶠ l in nhdsWithin (0 : ℝ) (Ioi 0), l ≤ 1 ∧ ∀ i, 2 * l * (K + 1) < m i :=
      Filter.Eventually.filter_mono nhdsWithin_le_nhds <| (eventually_le_nhds zero_lt_one).and <|
        Filter.eventually_all.2 fun i => ((continuous_const.mul continuous_id).mul
          continuous_const).tendsto' 0 0 (by simp) |>.eventually_lt_const (hm i)
    obtain ⟨l, hl, h1, h2⟩ := (Filter.Eventually.and
      (self_mem_nhdsWithin : ∀ᶠ l in nhdsWithin (0 : ℝ) (Ioi 0), l ∈ Ioi (0 : ℝ)) ev).exists
    exact ⟨l, hl, h1, h2⟩
  have hK1 : (1 : ℝ) ≤ K + 1 := by
    linarith [(norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))]
  have hγ0i : ∀ i, γ 0 (.inl i) = o₀ i := fun i => by rw [hγ0]; rfl
  have hγ0u : (γ 0 (.inr ())).1 = U := by rw [hγ0]; rfl
  have j₃ : JoinedIn {N : PairModel ι | N.IsGood s t} (flatModel U Δ s t o₀)
      (flatModel U (l • Δ) s t o₀) := by
    simpa using joinedIn_of_path (s := s) (t := t)
      (f := fun r => flatModel U ((1 - r + r * l) • Δ) s t o₀) (by unfold flatModel; fun_prop)
      fun r hr => by
        have hc : 0 < 1 - r + r * l ∧ 1 - r + r * l ≤ 1 := by
          constructor <;> nlinarith [hr.1, hr.2]
        refine isGood_flatModel hs ht (smul_ne_zero hc.1.ne' hΔ) h.isLevel_others fun i x hx => ?_
        rw [smul_smul]
        exact h.apart i _ ⟨mul_nonneg hx.1 hc.1.le, mul_le_one₀ hx.2 hc.1.le hc.2⟩
  have j₄ : JoinedIn {N : PairModel ι | N.IsGood s t} (flatModel U (l • Δ) s t o₀)
      (flatModel (γ 1 (.inr ())).1 (l • (1, 0)) s t fun i => γ 1 (.inl i)) := by
    have := joinedIn_of_path (s := s) (t := t) (f := fun r =>
      flatModel (γ r (.inr ())).1 (l • P r) s t fun i => γ r (.inl i))
      (by unfold flatModel; fun_prop) fun r hr => by
        refine isGood_flatModel hs ht (smul_ne_zero hl0.ne' (hPne r))
          ⟨fun i j e => Sum.inl_injective ((hγl r).1 e), fun i => (hγl r).2 _⟩ fun i x hx e => ?_
        have hb := hms i r hr
        rw [e, add_sub_cancel_left, norm_smul, norm_smul, Real.norm_of_nonneg hx.1,
          Real.norm_of_nonneg hl0.le] at hb
        have h' := hK r hr
        have : x * (l * ‖P r‖) ≤ l * ‖P r‖ :=
          mul_le_of_le_one_left (mul_nonneg hl0.le (norm_nonneg _)) hx.2
        nlinarith [hlm i, mul_le_mul_of_nonneg_left h' hl0.le]
    simpa only [hγ0u, hP0, hP1, hγ0i] using this
  have hz : ∀ i, (γ 1 i).1.2 = 0 := fun i => (hγ1 i).1
  have habs : ∀ i j, ‖(γ 1 i).1 - (γ 1 j).1‖ = |(γ 1 i).1.1 - (γ 1 j).1.1| := fun i j => by
    simp [Prod.norm_def, hz]
  refine ⟨(γ 1 (.inr ())).1.1, l, fun i => γ 1 (.inl i), ?_, hl0, fun i j e => ?_,
    fun i => ⟨hz _, (hγ1 _).2, ?_⟩⟩
  · have e : (γ 1 (.inr ())).1 = ((γ 1 (.inr ())).1.1, (0 : ℝ)) := Prod.ext rfl (hz _)
    have e' : l • ((1, 0) : ℝ × ℝ) = (l, 0) := by simp
    rw [← e]
    rw [e'] at j₄
    exact (j₁.trans j₂).trans (j₃.trans j₄)
  · exact Sum.inl_injective ((hγl 1).1 (Prod.ext e ((hz _).trans (hz _).symm)))
  · rw [← habs]
    have := hms i 1 (right_mem_Icc.2 zero_le_one)
    nlinarith [hlm i]

end PairModel

end Canon.Skein.RibbonLevel

end
