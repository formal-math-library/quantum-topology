import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Cluster
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Homotopy.Lifting

/-!
# The two legs of an extremum

The legs of a turning are given by their offsets from its point and by their framings. Seen in
the direction `d` from the first to the second, the product of the framings never is a positive
real, so along a path of turnings the angles of the framings add up to twice that of `d` and one
half turn, up to less than a half turn. Every turning is led to a horizontal one framed as in a
drawing without leaving the space it takes.

## Main definitions

* `Canon.Skein.RibbonLevel.IsOpposed`: the open condition on two legs that turnings satisfy.
* `Canon.Skein.RibbonLevel.IsFlatPair`: legs on the `x`-axis, framed as in a drawing.

## Main results

* `Canon.Skein.RibbonLevel.IsTurn.isOpposed`: turnings are opposed.
* `Canon.Skein.RibbonLevel.IsTurn.exists_path`: a path from a turning to a flat one.
* `Canon.Skein.RibbonLevel.exists_angles`: the angles along a path of opposed pairs.
-/

noncomputable section

open Set Real
open scoped ComplexConjugate

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u

variable {κ : Type u}

/-- A vector of the plane as a complex number. -/
def planeComplex (v : ℝ × ℝ) : ℂ := ⟨v.1, v.2⟩

/-- The vector of a given length and angle. -/
def polar (r φ : ℝ) : ℝ × ℝ := (r * cos φ, r * sin φ)

/-- The angle of the framing of an end in a drawing. -/
def drawnAngle (a : TangleEnd κ) : ℝ := bif a.2 then π else 0

/-- Two legs are opposed: seen in the direction from the first to the second, the product of
their framings is not a nonnegative real. -/
def IsOpposed (p q : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  -(planeComplex p.2 * planeComplex q.2 * conj (planeComplex (q.1 - p.1)) ^ 2) ∈ Complex.slitPlane

/-- The legs lie on the `x`-axis in their order and are framed as in a drawing. -/
def IsFlatPair (a : TangleEnd κ) (p q : (ℝ × ℝ) × (ℝ × ℝ)) : Prop :=
  p.1.2 = 0 ∧ q.1.2 = 0 ∧ p.1.1 < q.1.1 ∧ p.2 = drawnFrame a ∧ q.2 = drawnFrame a.flip

variable {v : ℝ × ℝ} {r ρ φ α : ℝ}

@[fun_prop]
theorem continuous_planeComplex : Continuous planeComplex :=
  Complex.equivRealProdCLM.symm.continuous

@[fun_prop]
theorem Continuous.polar {X : Type*} [TopologicalSpace X] {r φ : X → ℝ} (hr : Continuous r)
    (hφ : Continuous φ) : Continuous fun x => polar (r x) (φ x) := by
  unfold RibbonLevel.polar
  fun_prop

theorem planeComplex_polar (r φ : ℝ) :
    planeComplex (polar r φ) = r * Complex.exp (φ * Complex.I) := by
  apply Complex.ext <;> simp [planeComplex, polar, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

theorem planeComplex_injective : Function.Injective planeComplex := fun _ _ h =>
  Prod.ext (congrArg Complex.re h) (congrArg Complex.im h)

theorem planeComplex_eq_zero {v : ℝ × ℝ} : planeComplex v = 0 ↔ v = 0 :=
  planeComplex_injective.eq_iff' rfl

/-- A vector is given by its length and the angle of its complex number. -/
theorem polar_arg (v : ℝ × ℝ) : polar ‖planeComplex v‖ (planeComplex v).arg = v :=
  planeComplex_injective (by rw [planeComplex_polar, Complex.norm_mul_exp_arg_mul_I])

theorem polar_eq_of_eq_exp {θ : ℝ}
    (h : planeComplex v = ‖planeComplex v‖ * Complex.exp (θ * Complex.I)) :
    polar ‖planeComplex v‖ θ = v :=
  planeComplex_injective (by rw [planeComplex_polar, ← h])

theorem polar_zero (r : ℝ) : polar r 0 = (r, 0) := by simp [polar]

theorem polar_drawnAngle (a : TangleEnd κ) : polar 1 (drawnAngle a) = drawnFrame a := by
  cases h : a.2 <;> simp [polar, drawnAngle, drawnFrame, h]

theorem drawnAngle_add_flip (a : TangleEnd κ) : drawnAngle a + drawnAngle a.flip = π := by
  cases h : a.2 <;> simp [drawnAngle, TangleEnd.flip, h]

/-- The larger coordinate is at most the length. -/
theorem norm_polar_le (r φ : ℝ) : ‖polar r φ‖ ≤ |r| := by
  simp only [polar, Prod.norm_def, Real.norm_eq_abs, max_le_iff, abs_mul]
  exact ⟨mul_le_of_le_one_right (abs_nonneg r) (abs_cos_le_one φ),
    mul_le_of_le_one_right (abs_nonneg r) (abs_sin_le_one φ)⟩

/-- The length is at most twice the larger coordinate. -/
theorem norm_planeComplex_le (v : ℝ × ℝ) : ‖planeComplex v‖ ≤ 2 * ‖v‖ := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [planeComplex, Prod.norm_def, Real.norm_eq_abs]
  linarith [le_max_left |v.1| |v.2|, le_max_right |v.1| |v.2|]

/-- A quarter of the difference of two offsets is within their space. -/
theorem norm_planeComplex_sub_div_four_le (u w : ℝ × ℝ) :
    ‖planeComplex (w - u)‖ / 4 ≤ max ‖u‖ ‖w‖ := by
  linarith [norm_planeComplex_le (w - u), norm_sub_le w u, le_max_left ‖u‖ ‖w‖,
    le_max_right ‖u‖ ‖w‖]

section Turn

variable {p q : (ℝ × ℝ) × (ℝ × ℝ)}

theorem IsOpposed.ne (h : IsOpposed p q) : p.1 ≠ q.1 ∧ p.2 ≠ 0 ∧ q.2 ≠ 0 := by
  have h0 := Complex.slitPlane_ne_zero h
  simp only [ne_eq, neg_eq_zero, mul_eq_zero, pow_eq_zero_iff two_ne_zero, map_eq_zero,
    planeComplex_eq_zero, sub_eq_zero, not_or] at h0
  exact ⟨Ne.symm h0.2, h0.1⟩

/-- The legs of a turning are opposed. -/
theorem IsTurn.isOpposed (h : IsTurn p q) : IsOpposed p q := by
  obtain ⟨hne, hdet, hor⟩ := h
  obtain ⟨⟨a, b⟩, hd⟩ : ∃ d, d = q.1 - p.1 := ⟨_, rfl⟩
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : b ≠ 0 := fun hb => hne (sub_eq_zero.1 (hd.symm.trans (by rw [hb]; rfl))).symm
      positivity
    · positivity
  simp only [← hd, planeDet] at hdet hor
  rw [IsOpposed, ← hd, Complex.mem_slitPlane_iff]
  simp only [planeComplex, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, sq]
  set x := a * p.2.1 + b * p.2.2 with hx
  set y := a * q.2.1 + b * q.2.2 with hy
  set D := a * p.2.2 - b * p.2.1 with hD
  suffices x * y - D * D < 0 ∨ D * (x + y) ≠ 0 by
    rcases this with h | h
    · left
      rw [hx, hy, hD] at h
      rw [hD] at hdet
      linarith [congrArg (fun t => (a * p.2.2 - b * p.2.1) * t) hdet]
    · right
      contrapose! h
      rw [hx, hy, hD]
      linear_combination -h + (a * p.2.1 + b * p.2.2) * hdet
  rcases hor with hD0 | hdot
  · rcases eq_or_ne (x + y) 0 with hs | hs
    · left
      rw [eq_neg_of_add_eq_zero_right hs]
      nlinarith [mul_self_pos.2 hD0, mul_self_nonneg x]
    · exact .inr (mul_ne_zero hD0 hs)
  · rcases eq_or_ne D 0 with hz | hD0
    · left
      have hz' : a * q.2.2 - b * q.2.1 = 0 := hdet ▸ hz
      rw [hz, hx, hy]
      rw [hD] at hz
      nlinarith [mul_pos hpos (neg_pos.2 hdot), mul_eq_zero_of_left hz (a * q.2.2 - b * q.2.1)]
    · rcases eq_or_ne (x + y) 0 with hs | hs
      · left
        rw [eq_neg_of_add_eq_zero_right hs]
        nlinarith [mul_self_pos.2 hD0, mul_self_nonneg x]
      · exact .inr (mul_ne_zero hD0 hs)

/-- Legs symmetric about the point with framings mirrored in their line form a turning. -/
theorem isTurn_polar (hr : 0 < r) (hρ : 0 < ρ) (φ α : ℝ) :
    IsTurn (-polar r φ, polar ρ α) (polar r φ, polar ρ (2 * φ - α + π)) := by
  have hd : polar r φ - -polar r φ = (2 * r * cos φ, 2 * r * sin φ) := by
    simp [polar]; constructor <;> ring
  simp only [IsTurn, hd]
  refine ⟨fun h => ?_, ?_, ?_⟩
  · have h' := congrArg (fun v : ℝ × ℝ => v.1 * cos φ + v.2 * sin φ) h
    simp only [polar, Prod.neg_mk] at h'
    nlinarith [sin_sq_add_cos_sq φ]
  · rw [show 2 * φ - α + π = φ - (α - φ) + π by ring]
    conv_lhs => rw [show α = φ + (α - φ) by ring]
    simp only [planeDet, polar, cos_add, sin_add, cos_sub, sin_sub, cos_pi, sin_pi]
    ring
  · rw [or_iff_not_imp_left, not_not]
    intro h
    have hs : sin (α - φ) = 0 := by
      have h' : 2 * r * ρ * sin (α - φ) = 0 := by
        rw [← h]; simp only [planeDet, polar, sin_sub]; ring
      simpa [hr.ne', hρ.ne'] using h'
    have hc : cos α * cos (2 * φ - α + π) + sin α * sin (2 * φ - α + π) = -1 := by
      rw [← cos_sub, show α - (2 * φ - α + π) = 2 * (α - φ) - π by ring, cos_sub_pi, cos_two_mul',
        hs]
      nlinarith [sin_sq_add_cos_sq (α - φ)]
    simp only [polar]
    nlinarith [mul_pos hρ hρ]

/-- A turning moved towards the symmetric one in its line. -/
private def centred (p q : (ℝ × ℝ) × (ℝ × ℝ)) (l : ℝ) : Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) :=
  ![((1 - l) • p.1 - (l / 4) • (q.1 - p.1),
      p.2 - (l * (((q.1 - p.1).1 * (p.2.1 + q.2.1) + (q.1 - p.1).2 * (p.2.2 + q.2.2)) /
        (2 * ((q.1 - p.1).1 ^ 2 + (q.1 - p.1).2 ^ 2)))) • (q.1 - p.1)),
    ((1 - l) • q.1 + (l / 4) • (q.1 - p.1),
      q.2 - (l * (((q.1 - p.1).1 * (p.2.1 + q.2.1) + (q.1 - p.1).2 * (p.2.2 + q.2.2)) /
        (2 * ((q.1 - p.1).1 ^ 2 + (q.1 - p.1).2 ^ 2)))) • (q.1 - p.1))]

private theorem isTurn_centred (h : IsTurn p q) {l : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) :
    IsTurn (centred p q l 0) (centred p q l 1) := by
  obtain ⟨hne, hdet, hor⟩ := h
  obtain ⟨⟨a, b⟩, hd⟩ : ∃ d, d = q.1 - p.1 := ⟨_, rfl⟩
  have hpos : 0 < a ^ 2 + b ^ 2 := by
    rcases eq_or_ne a 0 with rfl | ha
    · have hb : b ≠ 0 := fun hb => hne (sub_eq_zero.1 (hd.symm.trans (by rw [hb]; rfl))).symm
      positivity
    · positivity
  have hk : (0 : ℝ) < 1 - l / 2 := by linarith [hl.2]
  have hdiff : (centred p q l 1).1 - (centred p q l 0).1 =
      ((1 - l / 2) * a, (1 - l / 2) * b) := by
    have h₁ := congrArg Prod.fst hd
    have h₂ := congrArg Prod.snd hd
    simp only [Prod.fst_sub, Prod.snd_sub] at h₁ h₂
    simp only [centred, ← hd, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.ext_iff, Prod.fst_sub, Prod.snd_sub, Prod.fst_add, Prod.snd_add,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
    constructor
    · linear_combination -(1 - l) * h₁
    · linear_combination -(1 - l) * h₂
  refine ⟨fun h => ?_, ?_⟩
  · rw [h, sub_self] at hdiff
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj hdiff
    simp [hk.ne'] at h₁ h₂
    simp [h₁, h₂] at hpos
  rw [hdiff]
  simp only [← hd, planeDet] at hdet hor
  simp only [centred, ← hd, planeDet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  set m := (a * (p.2.1 + q.2.1) + b * (p.2.2 + q.2.2)) / (2 * (a ^ 2 + b ^ 2)) with hm
  refine ⟨by linear_combination (1 - l / 2) * hdet, ?_⟩
  rcases eq_or_ne (a * p.2.2 - b * p.2.1) 0 with hz | hz
  · right
    have hdot : p.2.1 * q.2.1 + p.2.2 * q.2.2 < 0 := hor.resolve_left (not_not.2 hz)
    have hz' : a * q.2.2 - b * q.2.1 = 0 := hdet ▸ hz
    have hxy : (a * p.2.1 + b * p.2.2) * (a * q.2.1 + b * q.2.2) < 0 := by
      nlinarith [mul_pos hpos (neg_pos.2 hdot),
        mul_eq_zero_of_left hz (a * q.2.2 - b * q.2.1)]
    have hm' : 2 * (a ^ 2 + b ^ 2) * m =
        a * p.2.1 + b * p.2.2 + (a * q.2.1 + b * q.2.2) := by
      rw [hm]; field_simp; ring
    set x := a * p.2.1 + b * p.2.2 with hx
    set y := a * q.2.1 + b * q.2.2 with hy
    have hneg : (x - l * (x + y) / 2) * (y - l * (x + y) / 2) < 0 := by
      obtain ⟨h0, h1⟩ := hl
      rcases mul_neg_iff.1 hxy with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · apply mul_neg_of_pos_of_neg <;> nlinarith
      · apply mul_neg_of_neg_of_pos <;> nlinarith
    have hkey : (a ^ 2 + b ^ 2) * ((p.2.1 - l * m * a) * (q.2.1 - l * m * a) +
        (p.2.2 - l * m * b) * (q.2.2 - l * m * b)) =
          (x - l * (x + y) / 2) * (y - l * (x + y) / 2) := by
      rw [hx, hy] at hm' ⊢
      linear_combination (a * q.2.2 - b * q.2.1) * hz +
        ((l * l * (2 * (a ^ 2 + b ^ 2) * m +
          (a * p.2.1 + b * p.2.2 + (a * q.2.1 + b * q.2.2)))) / 4 -
          l * (a * p.2.1 + b * p.2.2 + (a * q.2.1 + b * q.2.2)) / 2) * hm'
    by_contra hc
    nlinarith [mul_nonneg hpos.le (not_lt.1 hc)]
  · left
    contrapose! hz
    apply mul_left_cancel₀ hk.ne'
    linear_combination hz

/-- Every turning is joined through turnings to a flat one in the space it takes. -/
theorem IsTurn.exists_path (h : IsTurn p q) (a : TangleEnd κ) :
    ∃ P : ℝ → Fin 2 → (ℝ × ℝ) × (ℝ × ℝ), Continuous P ∧ P 0 = ![p, q] ∧
      IsFlatPair a (P 1 0) (P 1 1) ∧ ∀ s ∈ Icc (0 : ℝ) 1, IsTurn (P s 0) (P s 1) ∧
        ∀ j, ‖(P s j).1‖ ≤ max ‖p.1‖ ‖q.1‖ := by
  set d := q.1 - p.1 with hd
  set c := centred p q 1 with hc
  have hne : d ≠ 0 := sub_ne_zero.2 (Ne.symm h.1)
  have hr : 0 < ‖planeComplex d‖ / 4 := by
    have := norm_pos_iff.2 fun h => hne (planeComplex_eq_zero.1 h)
    positivity
  have hc0 : (c 0).1 = -polar (‖planeComplex d‖ / 4) (planeComplex d).arg := by
    have h₁ := congrArg Prod.fst (polar_arg d)
    have h₂ := congrArg Prod.snd (polar_arg d)
    simp only [polar] at h₁ h₂
    simp only [c, centred, ← hd, polar, Prod.ext_iff, Matrix.cons_val_zero,
      Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_neg, Prod.snd_neg, smul_eq_mul]
    constructor <;> linarith
  have hc1 : (c 1).1 = polar (‖planeComplex d‖ / 4) (planeComplex d).arg := by
    have h₁ := congrArg Prod.fst (polar_arg d)
    have h₂ := congrArg Prod.snd (polar_arg d)
    simp only [polar] at h₁ h₂
    simp only [c, centred, ← hd, polar, Prod.ext_iff, Matrix.cons_val_zero, Matrix.cons_val_one,
      Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul]
    constructor <;> linarith
  have hturn := isTurn_centred h (right_mem_Icc.2 zero_le_one)
  have hρ : 0 < ‖planeComplex (c 0).2‖ :=
    norm_pos_iff.2 fun h => hturn.isOpposed.ne.2.1 (planeComplex_eq_zero.1 h)
  set θ := (planeComplex (c 0).2).arg
  set φ := (planeComplex d).arg
  set r := ‖planeComplex d‖ / 4
  set ρ := ‖planeComplex (c 0).2‖
  have hmirror : (c 1).2 = polar ρ (2 * φ - θ + π) := by
    have h' := hturn.2.1
    rw [← hc, hc1, hc0, show (c 0).2 = polar ρ θ from (polar_arg _).symm] at h'
    have hsum : (c 0).2.1 * d.1 + (c 0).2.2 * d.2 + ((c 1).2.1 * d.1 + (c 1).2.2 * d.2) = 0 := by
      have hpos : (0 : ℝ) < d.1 ^ 2 + d.2 ^ 2 := by
        by_contra! hle
        exact hne (Prod.ext
          ((pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg d.1, sq_nonneg d.2]))
          ((pow_eq_zero_iff two_ne_zero).1 (by linarith [sq_nonneg d.1, sq_nonneg d.2])))
      simp only [c, centred, ← hd, Matrix.cons_val_zero, Matrix.cons_val_one,
        Prod.fst_sub, Prod.snd_sub, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      field_simp
      ring
    have hd' : d = polar (4 * r) φ := by
      rw [show 4 * r = ‖planeComplex d‖ by ring]; exact (polar_arg d).symm
    rw [show (c 0).2 = polar ρ θ from (polar_arg _).symm, hd'] at hsum
    have hsame : polar r φ - -polar r φ = polar (2 * r) φ := by
      simp [polar, Prod.ext_iff]; constructor <;> ring
    rw [hsame] at h'
    simp only [planeDet, polar, cos_add, sin_add, cos_sub, sin_sub, cos_pi, sin_pi] at h' hsum ⊢
    have hcs := sin_sq_add_cos_sq φ
    refine Prod.ext ?_ ?_ <;> apply mul_left_cancel₀ hr.ne'
    · rw [cos_two_mul', sin_two_mul]
      linear_combination (sin φ / 2) * h' + (cos φ / 4) * hsum - r * (c 1).2.1 * hcs
    · rw [cos_two_mul', sin_two_mul]
      linear_combination (-cos φ / 2) * h' + (sin φ / 4) * hsum - r * (c 1).2.2 * hcs
  let turning : ℝ → Fin 2 → (ℝ × ℝ) × (ℝ × ℝ) := fun m =>
    let φ' := (1 - m) * φ
    let α' := (1 - m) * θ + m * drawnAngle a
    ![(-polar r φ', polar ((1 - m) * ρ + m) α'),
      (polar r φ', polar ((1 - m) * ρ + m) (2 * φ' - α' + π))]
  have hT : Continuous turning := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> dsimp [turning] <;> fun_prop
  have hC : Continuous (centred p q) := by
    refine continuous_pi fun j => ?_
    fin_cases j <;> dsimp [centred] <;> fun_prop
  have hglue : centred p q 1 = turning 0 := by
    funext j
    fin_cases j <;> simp only [turning, sub_zero, one_mul, zero_mul, add_zero]
    · exact Prod.ext hc0 (polar_arg _).symm
    · exact Prod.ext hc1 hmirror
  refine ⟨fun s => if s ≤ 1 / 2 then centred p q (2 * s) else turning (2 * s - 1),
    Continuous.if_le (hC.comp (by fun_prop)) (hT.comp (by fun_prop)) continuous_id
      continuous_const fun s hs => ?_, ?_, ?_, fun s hs => ?_⟩
  · rw [hs]; norm_num; exact hglue
  · simp [centred]
  · have e : -drawnAngle a + π = drawnAngle a.flip := by
      linarith [drawnAngle_add_flip a]
    norm_num [turning, IsFlatPair, polar_zero, polar_drawnAngle]
    exact ⟨hr, by rw [e, polar_drawnAngle]⟩
  · simp only
    split_ifs with hs'
    · have hl : 2 * s ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hs.1], by linarith⟩
      refine ⟨isTurn_centred h hl, fun j => ?_⟩
      have hb : ‖(1 / 4 : ℝ) • (q.1 - p.1)‖ ≤ max ‖p.1‖ ‖q.1‖ := by
        rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
        linarith [norm_sub_le q.1 p.1, le_max_left ‖p.1‖ ‖q.1‖, le_max_right ‖p.1‖ ‖q.1‖,
          norm_nonneg p.1]
      have key : ∀ u v : ℝ × ℝ, ‖u‖ ≤ max ‖p.1‖ ‖q.1‖ → ‖v‖ ≤ max ‖p.1‖ ‖q.1‖ →
          ‖(1 - 2 * s) • u + (2 * s) • v‖ ≤ max ‖p.1‖ ‖q.1‖ := fun u v hu hv => by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith),
          Real.norm_of_nonneg (by linarith [hs.1])]
        nlinarith [norm_nonneg u, norm_nonneg v, hs.1]
      fin_cases j
      · convert key p.1 (-((1 / 4 : ℝ) • (q.1 - p.1))) (le_max_left _ _) (by rwa [norm_neg])
          using 2
        simp [centred]; module
      · convert key q.1 ((1 / 4 : ℝ) • (q.1 - p.1)) (le_max_right _ _) hb using 2
        simp [centred]; module
    · have hm : 2 * s - 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hs.2]⟩
      refine ⟨isTurn_polar hr (by nlinarith [hm.1, hm.2]) _ _, fun j => ?_⟩
      have hle := norm_planeComplex_sub_div_four_le p.1 q.1
      fin_cases j <;> simp only [turning] <;>
        simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
          norm_neg] <;>
        exact (norm_polar_le _ _).trans ((abs_of_pos hr).le.trans hle)

end Turn

section Angles

/-- Along a path of nonzero numbers the angle can be followed continuously. -/
theorem exists_angle {g : ℝ → ℂ} (hg : ContinuousOn g (Icc 0 1))
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, g s ≠ 0) {θ₀ : ℝ}
    (h₀ : g 0 = ‖g 0‖ * Complex.exp (θ₀ * Complex.I)) :
    ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = θ₀ ∧
      ∀ s ∈ Icc (0 : ℝ) 1, g s = ‖g s‖ * Complex.exp (θ s * Complex.I) := by
  have hn : ∀ t : unitInterval, ((‖g t‖ : ℝ) : ℂ) ≠ 0 := fun t =>
    Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 (hne t t.2))
  let u : C(unitInterval, Circle) :=
    ⟨fun t => ⟨g t / ‖g t‖, mem_sphere_zero_iff_norm.2 <| by
        rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 (hne t t.2))]⟩,
      Continuous.subtype_mk (hg.domRestrict.div
        (Complex.continuous_ofReal.comp hg.domRestrict.norm) hn) _⟩
  have hu : u 0 = Circle.exp θ₀ := Circle.ext <| by
    rw [Circle.coe_exp]
    show g 0 / (‖g 0‖ : ℂ) = _
    have h0 := hn 0
    simp only [Set.Icc.coe_zero] at h0
    rw [div_eq_iff h0]
    conv_lhs => rw [h₀]
    exact mul_comm _ _
  refine ⟨IccExtend zero_le_one (Circle.isCoveringMap_exp.liftPath u θ₀ hu),
    ((Circle.isCoveringMap_exp.liftPath u θ₀ hu).continuous).Icc_extend', ?_, fun s hs => ?_⟩
  · rw [IccExtend_left]
    exact Circle.isCoveringMap_exp.liftPath_zero u θ₀ hu
  · rw [IccExtend_of_mem _ _ hs, ← Circle.coe_exp, show Circle.exp _ = u ⟨s, hs⟩ from
      congrFun (Circle.isCoveringMap_exp.liftPath_lifts u θ₀ hu) ⟨s, hs⟩]
    exact (mul_div_cancel₀ (g s) (hn ⟨s, hs⟩)).symm

/-- An angle that begins at zero and never is a half turn ends less than a half turn away. -/
theorem abs_lt_pi_of_exp_ne {S : ℝ → ℝ} (hS : Continuous S) (h₀ : S 0 = 0)
    (hne : ∀ s ∈ Icc (0 : ℝ) 1, Complex.exp (S s * Complex.I) ≠ -1) : |S 1| < π := by
  by_contra! h
  rcases le_abs.1 h with h | h
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc zero_le_one hS.continuousOn
      (show π ∈ Icc (S 0) (S 1) from ⟨by rw [h₀]; exact pi_nonneg, h⟩)
    exact hne s hs (by rw [e, Complex.exp_pi_mul_I])
  · obtain ⟨s, hs, e⟩ := intermediate_value_Icc' zero_le_one hS.continuousOn
      (show -π ∈ Icc (S 1) (S 0) from ⟨by linarith, by rw [h₀]; linarith [pi_pos]⟩)
    exact hne s hs (by rw [e, Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I,
      inv_neg, inv_one])

/-- Along a path of opposed pairs between flat ones the angle of the direction makes `k` turns
and those of the framings, from the angles of a drawing, `k + m` and `k - m` turns. -/
theorem exists_angles {P : ℝ → Fin 2 → (ℝ × ℝ) × (ℝ × ℝ)} {a : TangleEnd κ}
    (hP : ContinuousOn P (Icc 0 1)) (hopp : ∀ s ∈ Icc (0 : ℝ) 1, IsOpposed (P s 0) (P s 1))
    (h₀ : IsFlatPair a (P 0 0) (P 0 1)) (h₁ : IsFlatPair a (P 1 0) (P 1 1)) :
    ∃ (φ α β : ℝ → ℝ) (k m : ℤ), Continuous φ ∧ Continuous α ∧ Continuous β ∧
      φ 0 = 0 ∧ α 0 = drawnAngle a ∧ β 0 = drawnAngle a.flip ∧ φ 1 = 2 * π * k ∧
      α 1 = drawnAngle a + 2 * π * (k + m) ∧ β 1 = drawnAngle a.flip + 2 * π * (k - m) ∧
      ∀ s ∈ Icc (0 : ℝ) 1,
        polar ‖planeComplex ((P s 1).1 - (P s 0).1)‖ (φ s) = (P s 1).1 - (P s 0).1 ∧
        polar ‖planeComplex (P s 0).2‖ (α s) = (P s 0).2 ∧
        polar ‖planeComplex (P s 1).2‖ (β s) = (P s 1).2 := by
  have flat_dir : ∀ {p q : (ℝ × ℝ) × (ℝ × ℝ)}, IsFlatPair a p q →
      q.1 - p.1 = polar ‖planeComplex (q.1 - p.1)‖ 0 := by
    rintro p q ⟨hp, hq, hlt, -⟩
    have e : q.1 - p.1 = polar (q.1.1 - p.1.1) 0 := by simp [polar, Prod.ext_iff, hp, hq]
    rw [e, planeComplex_polar]
    simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (sub_pos.2 hlt).le]
  have flat_frame : ∀ (b : TangleEnd κ) {h : ℝ × ℝ}, h = drawnFrame b →
      h = polar ‖planeComplex h‖ (drawnAngle b) := by
    rintro b h rfl
    rw [← polar_drawnAngle b, planeComplex_polar]
    simp [Complex.norm_exp_ofReal_mul_I]
  have lift : ∀ {f : ℝ → ℝ × ℝ} {θ₀ : ℝ}, ContinuousOn f (Icc 0 1) →
      (∀ s ∈ Icc (0 : ℝ) 1, f s ≠ 0) → f 0 = polar ‖planeComplex (f 0)‖ θ₀ →
      ∃ θ : ℝ → ℝ, Continuous θ ∧ θ 0 = θ₀ ∧ ∀ s ∈ Icc (0 : ℝ) 1,
        planeComplex (f s) = ‖planeComplex (f s)‖ * Complex.exp (θ s * Complex.I) :=
    fun hf hne h => exists_angle (continuous_planeComplex.comp_continuousOn hf)
      (fun s hs e => hne s hs (planeComplex_eq_zero.1 e))
      ((congrArg planeComplex h).trans (planeComplex_polar _ _))
  have hd : ContinuousOn (fun s => (P s 1).1 - (P s 0).1) (Icc 0 1) := by fun_prop
  obtain ⟨φ, hφc, hφ0, hφ⟩ := lift hd
    (fun s hs e => (hopp s hs).ne.1 (sub_eq_zero.1 e).symm) (flat_dir h₀)
  obtain ⟨α, hαc, hα0, hα⟩ := lift (f := fun s => (P s 0).2) (by fun_prop)
    (fun s hs => (hopp s hs).ne.2.1) (flat_frame a h₀.2.2.2.1)
  obtain ⟨β, hβc, hβ0, hβ⟩ := lift (f := fun s => (P s 1).2) (by fun_prop)
    (fun s hs => (hopp s hs).ne.2.2) (flat_frame a.flip h₀.2.2.2.2)
  have hone := right_mem_Icc.2 (zero_le_one' ℝ)
  have whole : ∀ {v : ℝ × ℝ} {θ θ₀ : ℝ}, v ≠ 0 →
      planeComplex v = ‖planeComplex v‖ * Complex.exp (θ * Complex.I) →
      v = polar ‖planeComplex v‖ θ₀ → ∃ k : ℤ, θ = θ₀ + 2 * π * k := by
    intro v θ θ₀ hv h h'
    have e : (‖planeComplex v‖ : ℂ) * Complex.exp (θ * Complex.I) =
        ‖planeComplex v‖ * Complex.exp (θ₀ * Complex.I) := by
      rw [← h]; conv_lhs => rw [h', planeComplex_polar]
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 fun e => hv (planeComplex_eq_zero.1 e))) e)
    exact ⟨n, by simpa using congrArg Complex.im hn |>.trans (by simp; ring)⟩
  obtain ⟨k, hk⟩ := whole (fun e => (hopp 1 hone).ne.1 (sub_eq_zero.1 e).symm) (hφ 1 hone)
    (flat_dir h₁)
  obtain ⟨n, hn⟩ := whole (hopp 1 hone).ne.2.1 (hα 1 hone) (flat_frame a h₁.2.2.2.1)
  obtain ⟨n', hn'⟩ := whole (hopp 1 hone).ne.2.2 (hβ 1 hone) (flat_frame a.flip h₁.2.2.2.2)
  have hflip := drawnAngle_add_flip a
  have hS : |α 1 + β 1 - 2 * φ 1 - π| < π := by
    refine abs_lt_pi_of_exp_ne (S := fun s => α s + β s - 2 * φ s - π) (by fun_prop)
      (by rw [hα0, hβ0, hφ0]; linarith) fun s hs e => ?_
    have h := hopp s hs
    rw [IsOpposed, hα s hs, hβ s hs, hφ s hs] at h
    generalize hAe : ‖planeComplex (P s 0).2‖ = A, hBe : ‖planeComplex (P s 1).2‖ = B,
      hCe : ‖planeComplex ((P s 1).1 - (P s 0).1)‖ = C at h
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I] at h
    have e' : Complex.exp (α s * Complex.I) * Complex.exp (β s * Complex.I) *
        Complex.exp (φ s * -Complex.I) ^ 2 = 1 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add, ← Complex.exp_add,
        show (α s : ℂ) * Complex.I + β s * Complex.I + (2 : ℕ) * (φ s * -Complex.I) =
          ((α s + β s - 2 * φ s - π : ℝ) : ℂ) * Complex.I + π * Complex.I by push_cast; ring,
        Complex.exp_add, e, Complex.exp_pi_mul_I]
      norm_num
    rw [show (A : ℂ) * Complex.exp (α s * Complex.I) * (B * Complex.exp (β s * Complex.I)) *
        (C * Complex.exp (φ s * -Complex.I)) ^ 2 = ((A * B * C ^ 2 : ℝ) : ℂ) * (Complex.exp
          (α s * Complex.I) * Complex.exp (β s * Complex.I) *
          Complex.exp (φ s * -Complex.I) ^ 2) by push_cast; ring, e', mul_one] at h
    rw [← Complex.ofReal_neg] at h
    have h0 : (0 : ℝ) < -(A * B * C ^ 2) := Complex.ofReal_mem_slitPlane.1 h
    have hA := norm_pos_iff.2 fun e => (hopp s hs).ne.2.1 (planeComplex_eq_zero.1 e)
    have hB := norm_pos_iff.2 fun e => (hopp s hs).ne.2.2 (planeComplex_eq_zero.1 e)
    rw [hAe] at hA
    rw [hBe] at hB
    nlinarith [mul_nonneg (mul_nonneg hA.le hB.le) (sq_nonneg C)]
  rw [hk, hn, hn', zero_add] at hS
  rw [abs_lt] at hS
  have hsum : n + n' - 2 * k = 0 := by
    have h1 : ((n + n' - 2 * k : ℤ) : ℝ) < 1 := by push_cast; nlinarith [pi_pos, hflip]
    have h2 : (-1 : ℝ) < ((n + n' - 2 * k : ℤ) : ℝ) := by push_cast; nlinarith [pi_pos, hflip]
    have h1' : n + n' - 2 * k < 1 := by exact_mod_cast h1
    have h2' : (-1 : ℤ) < n + n' - 2 * k := by exact_mod_cast h2
    omega
  refine ⟨φ, α, β, k, n - k, hφc, hαc, hβc, hφ0, hα0, hβ0, by simpa using hk,
    by rw [hn]; push_cast; ring, ?_, fun s hs => ⟨polar_eq_of_eq_exp (hφ s hs),
      polar_eq_of_eq_exp (hα s hs), polar_eq_of_eq_exp (hβ s hs)⟩⟩
  rw [hn', show n' = k - (n - k) by omega]
  push_cast
  ring

end Angles

end Canon.Skein.RibbonLevel

end
