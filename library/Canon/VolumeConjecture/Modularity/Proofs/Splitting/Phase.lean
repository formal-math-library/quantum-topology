/-
The phase of a q-Pochhammer summand at a cusp.
-/
import Canon.VolumeConjecture.Modularity.Proofs.Reciprocity
import Canon.VolumeConjecture.Modularity.Proofs.SummandRoots

/-!
# The phase of a summand at a cusp

Let `a e - b c = 1`, `M = c x + e` and `ω = exp (2 π i (1 / (c M) - a / c))`.  At an index
`k = σ + e K` the phase of a summand at `ω` is its phase at `exp (-2 π i x)` in the index `K`
times the exponential of `(M / c) (Q + linN)` at `λ = k / M - K`, of `lin / c` at `λ` and of a
constant that depends on `σ` modulo `c` alone.

## Main definitions

* `VolumeConjecture.ModularityAux.IsSplittable`: the properties of the data of the small knots.
* `VolumeConjecture.ModularityAux.quadForm`, `linForm`, `linNForm`: the parts of the phase.
* `VolumeConjecture.ModularityAux.phaseConst`: the constant.
* `VolumeConjecture.ModularityAux.boxCoord`: the coordinates `λ`.

## Main results

* `VolumeConjecture.ModularityAux.phase_cusp`: the splitting of the phase.
* `VolumeConjecture.ModularityAux.exists_phaseConst_add_mul`: the constant is periodic.
-/

noncomputable section

open Complex Finset VolumeConjecture.Expansion
open scoped Real

namespace VolumeConjecture.ModularityAux

variable {n : ℕ} (D : DilogData n)

/-- The phases are integral, the offsets are minus the coefficients of `N` and the two linear
parts of the phase are opposite. -/
structure IsSplittable : Prop where
  rootPhase : HasRootPhase D
  offset_eq : ∀ j, (D.term j).offset = -(D.term j).atN
  lin_eq : ∀ i, D.lin i = -D.linN i

/-- The quadratic part of the phase. -/
def quadForm {R : Type*} [Field R] (u : Fin n → R) : R := ∑ i, ∑ j, (D.quad i j : R) * u i * u j

/-- The linear part of the phase. -/
def linForm {R : Type*} [Field R] (u : Fin n → R) : R := ∑ i, (D.lin i : R) * u i

/-- The linear part of the phase that is multiplied by the order. -/
def linNForm {R : Type*} [Field R] (u : Fin n → R) : R := ∑ i, (D.linN i : R) * u i

/-- The constant of the splitting at the residues `σ`. -/
def phaseConst (a : ℤ) (c : ℕ) (σ : Fin n → ℤ) : ℂ :=
  (-(a : ℂ) * (quadForm D (fun i => (σ i : ℂ)) + linForm D fun i => (σ i : ℂ)) +
      linForm D fun i => (σ i : ℂ)) / c - linForm D fun i => (σ i : ℂ)

/-- The coordinates in the box `K` of the index `σ + e K`, in units of `M`. -/
def boxCoord (e : ℤ) (M : ℝ) (K σ : Fin n → ℤ) (i : Fin n) : ℝ :=
  ((σ i + e * K i : ℤ) : ℝ) / M - K i

/-- The form with twice the symmetric part of the quadratic part of the phase. -/
def crossForm {R : Type*} [Field R] (u v : Fin n → R) : R :=
  ∑ i, ∑ j, (D.quad i j : R) * (u i * v j + v i * u j)

theorem quadForm_add_mul {R : Type*} [Field R] (u v : Fin n → R) (t : R) :
    quadForm D (fun i => u i + t * v i) =
      quadForm D u + t * crossForm D u v + t ^ 2 * quadForm D v := by
  simp only [quadForm, crossForm, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem linForm_add_mul {R : Type*} [Field R] (u v : Fin n → R) (t : R) :
    linForm D (fun i => u i + t * v i) = linForm D u + t * linForm D v := by
  simp only [linForm, mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem quadForm_div {R : Type*} [Field R] (u : Fin n → R) (t : R) :
    quadForm D (fun i => u i / t) = quadForm D u / t ^ 2 := by
  simp only [quadForm, sum_div]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

theorem linForm_div {R : Type*} [Field R] (u : Fin n → R) (t : R) :
    linForm D (fun i => u i / t) = linForm D u / t := by
  simp only [linForm, sum_div]
  exact sum_congr rfl fun i _ => by ring

variable {D}

theorem IsSplittable.linNForm_eq (hD : IsSplittable D) {R : Type*} [Field R] [CharZero R]
    (u : Fin n → R) : linNForm D u = -linForm D u := by
  simp only [linNForm, linForm, ← sum_neg_distrib]
  exact sum_congr rfl fun i _ => by rw [hD.lin_eq i]; push_cast; ring

theorem IsSplittable.powerExponent_eq (hD : IsSplittable D) (k : Fin n → ℤ) :
    (powerExponent D k : ℂ) = quadForm D (fun i => (k i : ℂ)) + linForm D fun i => (k i : ℂ) := by
  have h := congrArg (fun r : ℚ => (r : ℂ)) (hD.rootPhase k).1
  push_cast at h
  exact h

theorem IsSplittable.signExponent_eq (hD : IsSplittable D) (k : Fin n → ℤ) :
    (signExponent D k : ℂ) = -(2 * linForm D fun i => (k i : ℂ)) := by
  have h := congrArg (fun r : ℚ => (r : ℂ)) (hD.rootPhase k).2
  push_cast at h
  rw [← mul_neg, ← hD.linNForm_eq]
  exact h

/-- The form of two integral points is an integer. -/
theorem IsSplittable.crossForm_eq (hD : IsSplittable D) (u v : Fin n → ℤ) :
    crossForm D (fun i => (u i : ℂ)) (fun i => (v i : ℂ)) =
      ((powerExponent D (u + v) - powerExponent D u - powerExponent D v : ℤ) : ℂ) := by
  have h : (fun i => (((u + v) i : ℤ) : ℂ)) = fun i => (u i : ℂ) + 1 * (v i : ℂ) := by
    funext i; simp
  push_cast
  rw [hD.powerExponent_eq, hD.powerExponent_eq u, hD.powerExponent_eq v, h, quadForm_add_mul,
    linForm_add_mul]
  ring

/-- One of two coprime integers is odd. -/
theorem even_one_sub_mul {u v : ℤ} (h : IsCoprime u v) : Even ((1 - u) * (1 - v)) := by
  by_contra hodd
  rw [Int.even_mul, not_or, Int.not_even_iff_odd, Int.not_even_iff_odd] at hodd
  obtain ⟨p, q, hpq⟩ := h
  obtain ⟨⟨r, hr⟩, ⟨s, hs⟩⟩ := hodd
  have h2 : (2 : ℤ) * (p * -r + q * -s) = 1 := by
    rw [show u = 2 * -r by omega, show v = 2 * -s by omega] at hpq
    linear_combination hpq
  omega

/-- The constant is periodic modulo integers. -/
theorem IsSplittable.exists_phaseConst_add_mul (hD : IsSplittable D) {a : ℤ} {c : ℕ} (hc : 0 < c)
    (hac : IsCoprime a (c : ℤ)) (σ u : Fin n → ℤ) :
    ∃ R : ℤ, phaseConst D a c (fun i => σ i + c * u i) = phaseConst D a c σ + R := by
  obtain ⟨h, hh⟩ := even_one_sub_mul hac
  refine ⟨-a * (powerExponent D (σ + u) - powerExponent D σ - powerExponent D u) -
    a * c * powerExponent D u - h * signExponent D u, ?_⟩
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hh' : ((1 : ℂ) - a) * (1 - c) = h + h := by exact_mod_cast hh
  have hB := hD.crossForm_eq σ u
  push_cast at hB
  have e : (fun i => (((σ i + c * u i : ℤ)) : ℂ)) = fun i => (σ i : ℂ) + (c : ℂ) * (u i : ℂ) := by
    funext i; push_cast; rfl
  push_cast
  rw [← hB, hD.powerExponent_eq, hD.signExponent_eq]
  simp only [phaseConst, e, quadForm_add_mul, linForm_add_mul]
  field_simp
  linear_combination (c : ℂ) * linForm D (fun i => (u i : ℂ)) * hh'

/-- **The splitting of the phase of a summand at a cusp.** -/
theorem IsSplittable.phase_cusp (hD : IsSplittable D) {a b e : ℤ} {c : ℕ} (hc : 0 < c)
    (hdet : a * e - b * c = 1) {x M : ℝ} (hMx : M = c * x + e) (hM : M ≠ 0)
    (K σ : Fin n → ℤ) :
    (-1 : ℂ) ^ signExponent D (fun i => σ i + e * K i) *
        cuspRoot a c M ^ powerExponent D (fun i => σ i + e * K i) =
      ((-1) ^ signExponent D K * exp (-(2 * π * I * x)) ^ powerExponent D K) *
        exp (2 * π * I * ((M / c) * (quadForm D (fun i => (boxCoord e M K σ i : ℂ)) +
            linNForm D fun i => (boxCoord e M K σ i : ℂ)) +
          linForm D (fun i => (boxCoord e M K σ i : ℂ)) / c + phaseConst D a c σ)) := by
  obtain ⟨h, hh⟩ := even_one_sub_mul
    (show IsCoprime e b from ⟨a, -(c : ℤ), by linear_combination hdet⟩)
  rw [← exp_pi_mul_I, cuspRoot, ← exp_int_mul, ← exp_int_mul, ← exp_int_mul, ← exp_int_mul,
    ← exp_add, ← exp_add, ← exp_add, exp_eq_exp_iff_exists_int]
  refine ⟨-h * signExponent D K -
    b * (powerExponent D (σ + K) - powerExponent D σ - powerExponent D K) -
    e * b * powerExponent D K, ?_⟩
  have hcC : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hc.ne'
  have hMC : (M : ℂ) ≠ 0 := ofReal_ne_zero.2 hM
  have hx : (x : ℂ) = (M - e) / c := by rw [hMx]; push_cast; field_simp; ring
  have hh' : ((1 : ℂ) - e) * (1 - b) = h + h := by exact_mod_cast hh
  have hdet' : (a : ℂ) * e - b * c = 1 := by exact_mod_cast hdet
  have hB := hD.crossForm_eq σ K
  push_cast at hB
  have e₁ : (fun i => (boxCoord e M K σ i : ℂ)) =
      fun i => ((σ i : ℂ) + ((e : ℂ) - M) * (K i : ℂ)) / M := by
    funext i; rw [boxCoord]; push_cast; field_simp; ring
  have e₂ : (fun i => (((σ i + e * K i : ℤ)) : ℂ)) = fun i => (σ i : ℂ) + (e : ℂ) * (K i : ℂ) := by
    funext i; push_cast; rfl
  push_cast
  rw [← hB, hD.signExponent_eq, hD.powerExponent_eq, hD.signExponent_eq K,
    hD.powerExponent_eq K, phaseConst, hD.linNForm_eq, e₁, quadForm_div, linForm_div,
    quadForm_add_mul, linForm_add_mul, e₂, quadForm_add_mul, linForm_add_mul, hx]
  generalize quadForm D (fun i => (σ i : ℂ)) = Qs
  generalize quadForm D (fun i => (K i : ℂ)) = QK
  generalize crossForm D (fun i => (σ i : ℂ)) (fun i => (K i : ℂ)) = B
  generalize linForm D (fun i => (σ i : ℂ)) = ls
  generalize linForm D (fun i => (K i : ℂ)) = lK
  field_simp
  ring_nf
  linear_combination (-(M : ℂ) * (lK + B + e * QK)) * hdet' + ((c : ℂ) * M * lK) * hh'

end VolumeConjecture.ModularityAux

end
