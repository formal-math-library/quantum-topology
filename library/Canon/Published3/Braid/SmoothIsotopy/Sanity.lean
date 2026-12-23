import Canon.Braid.Representative
import Canon.Lemmas.Links3.Braid.ExpDeformation
import Canon.Published3.Braid.SmoothIsotopy
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Tests for smooth braids and their isotopies

* Two points that turn about each other form a smooth braid, two points that meet do not.
* Isotopic braids have the same end points, but two half turns in opposite directions are not
  isotopic although they exchange the same points.
* A point can pass from one side of the origin to the other in the plane, but not in the plane
  without the origin.
* The geometric braids that represent an element of the braid group are those that are isotopic, in
  the box, to the standard picture of a word.
-/

namespace Published3.SmoothBraid

open Set
open scoped ContDiff

/-- Two opposite points of the unit circle that turn by the angle `θ`. -/
noncomputable def turning (θ : ℝ) (i : Fin 2) (t : ℝ) : ℂ :=
  (-1) ^ i.val * Complex.exp (θ * t * Complex.I)

/-- Two opposite points that turn about each other form a smooth braid in the plane. -/
theorem isSmoothBraid_turning (θ : ℝ) : IsSmoothBraid univ (fun i : Fin 2 => (-1) ^ i.val)
    (fun i => (-1) ^ i.val * Complex.exp (θ * Complex.I)) (turning θ) := by
  refine ⟨fun i => contDiff_const.mul ((contDiff_const.mul Complex.ofRealCLM.contDiff).mul
    contDiff_const).cexp, fun i => by simp [turning], fun i => by simp [turning],
      fun t _ i j h => ?_, fun _ _ _ => mem_univ _⟩
  have h1 : ((-1 : ℂ)) ^ i.val = (-1) ^ j.val := mul_right_cancel₀ (Complex.exp_ne_zero _) h
  fin_cases i <;> fin_cases j <;> first | rfl | (norm_num at h1)

/-- They form a braid between no other points. -/
theorem isSmoothBraid_turning_iff (θ : ℝ) (P Q : Fin 2 → ℂ) :
    IsSmoothBraid univ P Q (turning θ) ↔
      P = (fun i => (-1) ^ i.val) ∧ Q = fun i => (-1) ^ i.val * Complex.exp (θ * Complex.I) := by
  have h := isSmoothBraid_turning θ
  refine ⟨fun h' => ⟨?_, ?_⟩, ?_⟩
  · exact funext fun i => (h'.apply_zero i).symm.trans (h.apply_zero i)
  · exact funext fun i => (h'.apply_one i).symm.trans (h.apply_one i)
  · rintro ⟨rfl, rfl⟩
    exact h

/-- A point that turns round abruptly does not move smoothly. -/
theorem not_isSmoothBraid_abs (P Q : Fin 1 → ℂ) :
    ¬ IsSmoothBraid univ P Q fun _ t => ((|t - 1 / 2| : ℝ) : ℂ) := by
  intro h
  have h1 := Complex.reCLM.contDiff.comp (h.contDiff 0)
  have h2 : DifferentiableAt ℝ (fun t : ℝ => |t - 1 / 2|) (0 + 1 / 2) :=
    (h1.differentiable (by simp)) _
  have h3 := DifferentiableAt.comp (0 : ℝ) (f := fun t : ℝ => t + 1 / 2) h2
    (differentiableAt_id.add_const (1 / 2))
  simp only [Function.comp_def, add_sub_cancel_right] at h3
  exact not_differentiableAt_abs_zero h3

/-- Two points that exchange their places along one segment do not form a braid. -/
theorem not_isSmoothBraid_segment (P Q : Fin 2 → ℂ) :
    ¬ IsSmoothBraid univ P Q fun i t => (-1) ^ i.val * (1 - 2 * t) := by
  intro h
  have h1 := h.injective (1 / 2) ⟨by norm_num, by norm_num⟩ (a₁ := 0) (a₂ := 1) (by norm_num)
  exact absurd h1 (by decide)

/-- A smooth braid is isotopic to itself. -/
theorem isotopic_refl {ι : Type*} {U : Set ℂ} {P Q : ι → ℂ} {γ : ι → ℝ → ℂ}
    (h : IsSmoothBraid U P Q γ) : SmoothBraidIsotopic U γ γ :=
  ⟨fun _ => γ, fun i => (h.contDiff i).comp contDiff_snd,
    fun _ _ => ⟨h.contDiff, fun _ => rfl, fun _ => rfl, h.injective, h.mem⟩,
    fun _ _ _ => ⟨rfl, rfl⟩⟩

/-- Isotopic braids have the same end points. -/
theorem isotopic_ends {ι : Type*} {U : Set ℂ} {γ γ' : ι → ℝ → ℂ} (h : SmoothBraidIsotopic U γ γ')
    (i : ι) : γ' i 0 = γ i 0 ∧ γ' i 1 = γ i 1 := by
  obtain ⟨Γ, -, h1, h2⟩ := h
  have h3 := h1 1 ⟨zero_le_one, le_rfl⟩
  exact ⟨(h2 i 0 ⟨le_rfl, zero_le_one⟩).2.symm.trans (h3.apply_zero i),
    (h2 i 1 ⟨zero_le_one, le_rfl⟩).2.symm.trans (h3.apply_one i)⟩

/-- Isotopy is symmetric. -/
theorem isotopic_symm {ι : Type*} {U : Set ℂ} {γ γ' : ι → ℝ → ℂ}
    (h : SmoothBraidIsotopic U γ γ') : SmoothBraidIsotopic U γ' γ := by
  have he := isotopic_ends h
  obtain ⟨Γ, h0, h1, h2⟩ := h
  refine ⟨fun v => Γ (1 - v), fun i => (h0 i).comp
    (((contDiff_const (c := (1 : ℝ))).sub contDiff_fst).prodMk contDiff_snd), fun v hv => ?_,
      fun i t ht => ?_⟩
  · have h3 := h1 (1 - v) ⟨by linarith [hv.2], by linarith [hv.1]⟩
    exact ⟨h3.contDiff, fun i => (h3.apply_zero i).trans (he i).1.symm,
      fun i => (h3.apply_one i).trans (he i).2.symm, h3.injective, h3.mem⟩
  · simpa using (h2 i t ht).symm

/-- Two half turns in opposite directions exchange the same points but are not isotopic. -/
theorem halfTurn_not_isotopic :
    ¬ SmoothBraidIsotopic univ (turning Real.pi) (turning (-Real.pi)) := by
  rintro ⟨Γ, h0, h1, h2⟩
  have hs : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i, Γ v i 0 = turning Real.pi i 0 := fun v hv =>
    (h1 v hv).apply_zero
  have he : ∀ v ∈ Icc (0 : ℝ) 1, ∀ i, Γ v i 1 = turning Real.pi i 1 := fun v hv =>
    (h1 v hv).apply_one
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := log_end_eq (A := fun v t => Γ v 0 t - Γ v 1 t)
    (a := fun t => Complex.log 2 + Real.pi * t * Complex.I)
    (b := fun t => Complex.log 2 + (-Real.pi : ℝ) * t * Complex.I)
    ((h0 0).continuous.sub (h0 1).continuous)
    (fun v hv t ht e => absurd ((h1 v hv).injective t ht (sub_eq_zero.1 e)) (by decide))
    (fun v hv => by simp only [hs v hv, hs 0 h01]) (fun v hv => by simp only [he v hv, he 0 h01])
    (by fun_prop) (by fun_prop)
    (fun t ht => by
      rw [(h2 0 t ht).1, (h2 1 t ht).1, Complex.exp_add, Complex.exp_log two_ne_zero]
      simp only [turning, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      ring)
    (fun t ht => by
      rw [(h2 0 t ht).2, (h2 1 t ht).2, Complex.exp_add, Complex.exp_log two_ne_zero]
      simp only [turning, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
      ring)
    (by simp)
  have h3 := congrArg Complex.im (add_left_cancel h)
  simp at h3
  linarith [Real.pi_pos]

/-- In the plane a point that passes from `1` to `-1` above the origin can be deformed into one that
passes below it. -/
theorem semicircle_isotopic : SmoothBraidIsotopic univ
    (fun (_ : Fin 1) t => Complex.exp (Real.pi * t * Complex.I))
    fun _ t => Complex.exp (-Real.pi * t * Complex.I) := by
  have h : ∀ c : ℂ, ContDiff ℝ ∞ fun p : ℝ × ℝ => Complex.exp (c * p.2 * Complex.I) := fun c =>
    ((contDiff_const.mul (Complex.ofRealCLM.contDiff.comp contDiff_snd)).mul contDiff_const).cexp
  have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 : ℂ) := Complex.ofRealCLM.contDiff.comp contDiff_fst
  have h2 := ((contDiff_const (c := (1 : ℂ))).sub h1).mul (h Real.pi) |>.add (h1.mul (h (-Real.pi)))
  refine ⟨fun v _ t => (1 - v) * Complex.exp (Real.pi * t * Complex.I) +
    v * Complex.exp (-Real.pi * t * Complex.I), fun _ => h2, fun v _ => ⟨fun _ => h2.comp
      (contDiff_const.prodMk contDiff_id), fun _ => by simp, fun _ => by
        simp [Complex.exp_neg, Complex.exp_pi_mul_I]; ring,
        fun _ _ _ _ _ => Subsingleton.elim _ _, fun _ _ _ => mem_univ _⟩, fun _ _ _ => by simp⟩

/-- In the plane without the origin it cannot. -/
theorem semicircle_not_isotopic : ¬ SmoothBraidIsotopic {0}ᶜ
    (fun (_ : Fin 1) t => Complex.exp (Real.pi * t * Complex.I))
    fun _ t => Complex.exp (-Real.pi * t * Complex.I) := by
  rintro ⟨Γ, h0, h1, h2⟩
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h := log_end_eq (A := fun v t => Γ v 0 t) (a := fun t => Real.pi * t * Complex.I)
    (b := fun t => -Real.pi * t * Complex.I) (h0 0).continuous
    (fun v hv t ht => (h1 v hv).mem t ht 0)
    (fun v hv => ((h1 v hv).apply_zero 0).trans ((h1 0 h01).apply_zero 0).symm)
    (fun v hv => ((h1 v hv).apply_one 0).trans ((h1 0 h01).apply_one 0).symm)
    (by fun_prop) (by fun_prop) (fun t ht => (h2 0 t ht).1) (fun t ht => (h2 0 t ht).2) (by simp)
  have h3 := congrArg Complex.im h
  simp at h3
  linarith [Real.pi_pos]

/-- The strands of a braid as a subset of space, drawn downwards from the height `1`. -/
def swept {n : ℕ} (γ : Fin n → ℝ → ℂ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {p | ∃ (k : Fin n) (s : ℝ), 0 ≤ s ∧ s ≤ 1 ∧ p = !₂[(γ k s).re, (γ k s).im, 1 - s]}

/-- A subset of the standard box represents the element `b` of the braid group exactly if it
consists of the strands of a smooth braid that is isotopic, in the box, to the picture of a word for
`b`. -/
theorem isGeometricBraidOf_iff {n : ℕ} (b : Braid.BraidGroup n) (β : Set (EuclideanSpace ℝ (Fin 3))) :
    Braid.IsGeometricBraidOf b β ↔ ∃ (w : List (Fin (n - 1) × Bool)) (γ γ' : Fin n → ℝ → ℂ),
      Braid.BraidGroup.mk n (FreeGroup.mk w) = b ∧ (∀ k, γ k 0 = (k.val : ℂ)) ∧
      SmoothBraidIsotopic {z | -1 / 2 < z.re ∧ z.re < n - 1 / 2 ∧ |z.im| < 1} γ γ' ∧
      Braid.geometricBraid w = swept γ ∧ β = swept γ' := by
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  constructor
  · rintro ⟨w, Γ, hb, hs, he, hi, hm, h0, h1⟩
    exact ⟨w, Γ 0, Γ 1, hb, fun k => (he 0 h01 k).1, ⟨Γ, hs, fun v hv =>
      ⟨fun k => (hs k).comp (contDiff_const.prodMk contDiff_id),
        fun k => (he v hv k).1.trans (he 0 h01 k).1.symm, fun k => (he v hv k).2, hi v hv,
        hm v hv⟩, fun _ _ _ => ⟨rfl, rfl⟩⟩, h0, h1⟩
  · rintro ⟨w, γ, γ', hb, hk, ⟨Γ, hs, hΓ, he⟩, h0, h1⟩
    refine ⟨w, Γ, hb, hs, fun v hv k => ⟨((hΓ v hv).apply_zero k).trans (hk k),
      ((hΓ v hv).apply_one k).trans ((hΓ 0 h01).apply_one k).symm⟩, fun v hv => (hΓ v hv).injective,
      fun v hv => (hΓ v hv).mem, h0.trans ?_, h1.trans ?_⟩
    · ext p
      exact exists_congr fun k => exists_congr fun s => and_congr_right fun a => and_congr_right
        fun b => by rw [(he k s ⟨a, b⟩).1]
    · ext p
      exact exists_congr fun k => exists_congr fun s => and_congr_right fun a => and_congr_right
        fun b => by rw [(he k s ⟨a, b⟩).2]

end Published3.SmoothBraid
