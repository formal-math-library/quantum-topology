import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

/-!
# The degree of the curves of the four-punctured sphere

Three simple closed curves of the four-punctured sphere which pairwise meet twice form a triangle
of the Farey tessellation, and in the skein algebra any two of them give the third by the
relation of `IsTriangle`, with `q = A ^ 2`; the other triangle on an edge is `flip`. The skein
module of the ball minus two arcs is the polynomial algebra in the curve `Y` around both arcs,
on which the curve `G` of slope `0` starts at `-(q + q⁻¹)`. Every triangle reached from the base
triangle then acts with degree: a curve of slope `a / b` raises the degree in `Y` by `|b|`, with a
unit for the top coefficient when `b ≠ 0`. A vertex carries the form `(a ^ 2, a b, b ^ 2)` of its
slope, on which a flip is linear.

## Main results

* `Canon.Skein.Reaches.map`
* `Canon.Skein.exists_raises_of_reaches`
* `Canon.Skein.span_pow_sup_eq_top`
-/

noncomputable section

open Polynomial

namespace Canon.Skein

variable {R : Type*} [CommRing R] {𝒜 : Type*} [Ring 𝒜] [Algebra R 𝒜]

/-- A curve, the constant of its class of slopes and the quadratic form of its slope. -/
@[ext]
structure SlopeVertex (𝒜 : Type*) where
  /-- The element of the curve. -/
  elem : 𝒜
  /-- The constant of the class of the slope modulo two. -/
  const : 𝒜
  /-- The form `(a ^ 2, a b, b ^ 2)` of the slope `a / b`. -/
  form : ℤ × ℤ × ℤ

/-- Three vertices in cyclic order. -/
abbrev SlopeTriangle (𝒜 : Type*) : Type _ := SlopeVertex 𝒜 × SlopeVertex 𝒜 × SlopeVertex 𝒜

namespace SlopeTriangle

/-- The same triangle, started at the next vertex. -/
def rotate (T : SlopeTriangle 𝒜) : SlopeTriangle 𝒜 := (T.2.1, T.2.2, T.1)

omit [Ring 𝒜] in
@[simp]
lemma rotate_rotate_rotate (T : SlopeTriangle 𝒜) : rotate (rotate (rotate T)) = T := rfl

variable (q : Rˣ)

/-- The other triangle on the edge of the first two vertices. -/
def flip (T : SlopeTriangle 𝒜) : SlopeTriangle 𝒜 :=
  (T.2.1, T.1, ⟨(q : R) • (T.1.elem * T.2.1.elem) - ((q : R) ^ 2) • T.2.2.elem
      - (q : R) • T.2.2.const, T.2.2.const,
    (2 : ℤ) • T.1.form + (2 : ℤ) • T.2.1.form - T.2.2.form⟩)

/-- The relation by which the first two vertices give the third. -/
def Rel (T : SlopeTriangle 𝒜) : Prop :=
  (q : R) • (T.1.elem * T.2.1.elem) - (↑q⁻¹ : R) • (T.2.1.elem * T.1.elem) =
    ((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • T.2.2.elem + ((q : R) - ↑q⁻¹) • T.2.2.const

/-- The three relations of a triangle, with central constants. -/
structure IsTriangle (T : SlopeTriangle 𝒜) : Prop where
  rel : Rel q T
  rel₁ : Rel q (rotate T)
  rel₂ : Rel q (rotate (rotate T))
  central : ∀ x, T.1.const * x = x * T.1.const ∧ T.2.1.const * x = x * T.2.1.const ∧
    T.2.2.const * x = x * T.2.2.const

variable {q} {T : SlopeTriangle 𝒜}

lemma IsTriangle.rotated (h : IsTriangle q T) : IsTriangle q (rotate T) :=
  ⟨h.rel₁, h.rel₂, by rw [rotate_rotate_rotate]; exact h.rel,
    fun x => ⟨(h.central x).2.1, (h.central x).2.2, (h.central x).1⟩⟩

/-- The new curve of a flip, written with the product in the other order. -/
lemma IsTriangle.flip_elem (h : IsTriangle q T) :
    (flip q T).2.2.elem = (↑q⁻¹ : R) • (T.2.1.elem * T.1.elem)
      - ((↑q⁻¹ : R) ^ 2) • T.2.2.elem - (↑q⁻¹ : R) • T.2.2.const := by
  have e : (q : R) • (T.1.elem * T.2.1.elem) = (↑q⁻¹ : R) • (T.2.1.elem * T.1.elem) +
      (((q : R) ^ 2 - (↑q⁻¹ : R) ^ 2) • T.2.2.elem + ((q : R) - ↑q⁻¹) • T.2.2.const) := by
    rw [← h.rel]; abel
  simp only [flip, e]
  module

/-- A flip of a triangle is a triangle. -/
lemma IsTriangle.flipped (h : IsTriangle q T) : IsTriangle q (flip q T) := by
  have h₁ := h.rel₁
  have h₂ := h.rel₂
  have e := h.flip_elem
  obtain ⟨u, v, w⟩ := T
  simp only [Rel, rotate, flip] at h₁ h₂ e ⊢
  have cu := fun x => (h.central x).1
  have cw := fun x => (h.central x).2.2
  have s₂ : (↑q⁻¹ : R) * (q : R) ^ 2 = q := by rw [pow_two, ← mul_assoc, Units.inv_mul, one_mul]
  have s₂' : (q : R) * (↑q⁻¹ : R) ^ 2 = ↑q⁻¹ := by
    rw [pow_two, ← mul_assoc, Units.mul_inv, one_mul]
  refine ⟨?_, ?_, ?_, fun x => ⟨(h.central x).2.1, cu x, cw x⟩⟩
  · show (q : R) • (v.elem * u.elem) - (↑q⁻¹ : R) • (u.elem * v.elem) = _
    have k₁ := congrArg (fun z => ((q : R) ^ 2) • z) e
    simp only [smul_sub, smul_smul] at k₁
    have a₁ : (q : R) ^ 2 * ↑q⁻¹ = q := by rw [mul_comm, s₂]
    have a₂ : (q : R) ^ 2 * (↑q⁻¹ : R) ^ 2 = 1 := by rw [← mul_pow, Units.mul_inv, one_pow]
    have a₃ : (↑q⁻¹ : R) ^ 2 * (q : R) = ↑q⁻¹ := by rw [mul_comm, s₂']
    have a₄ : (↑q⁻¹ : R) ^ 2 * (q : R) ^ 2 = 1 := by rw [mul_comm, a₂]
    rw [a₁, a₂, one_smul] at k₁
    simp only [sub_smul, smul_sub, smul_smul, sub_mul, a₃, a₄, one_smul] at k₁ ⊢
    linear_combination (norm := module) -k₁
  · show (q : R) • (u.elem * (flip q (u, v, w)).2.2.elem)
      - (↑q⁻¹ : R) • ((flip q (u, v, w)).2.2.elem * u.elem) = _
    conv_lhs => arg 1; rw [show (flip q (u, v, w)).2.2.elem = _ from e]
    simp only [flip, rotate, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      Units.mul_inv, Units.inv_mul, one_smul, s₂, s₂', cw, mul_assoc]
    linear_combination (norm := module) h₂
  · show (q : R) • ((flip q (u, v, w)).2.2.elem * v.elem)
      - (↑q⁻¹ : R) • (v.elem * (flip q (u, v, w)).2.2.elem) = _
    conv_lhs => arg 1; rw [show (flip q (u, v, w)).2.2.elem = _ from e]
    simp only [flip, rotate, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, smul_sub, smul_smul,
      Units.mul_inv, Units.inv_mul, one_smul, s₂, s₂', cw, mul_assoc]
    linear_combination (norm := module) h₁

/-- Two flips of the same edge cancel. -/
lemma IsTriangle.flip_flip (h : IsTriangle q T) : flip q (flip q T) = T := by
  have e := h.flip_elem
  obtain ⟨u, v, w⟩ := T
  have key : (flip q (flip q (u, v, w))).2.2 = w := by
    ext
    · show (q : R) • (v.elem * u.elem) - ((q : R) ^ 2) • (flip q (u, v, w)).2.2.elem
        - (q : R) • w.const = w.elem
      rw [e]
      simp only [smul_sub, smul_smul]
      rw [show (q : R) ^ 2 * ↑q⁻¹ = q by rw [pow_two, mul_assoc, Units.mul_inv, mul_one],
        show (q : R) ^ 2 * (↑q⁻¹ : R) ^ 2 = 1 by rw [← mul_pow, Units.mul_inv, one_pow]]
      module
    · rfl
    all_goals simp [flip]; ring
  exact Prod.ext rfl (Prod.ext rfl key)

end SlopeTriangle

open SlopeTriangle

variable (q : Rˣ)

/-- The triangles obtained from `T₀` by rotations and flips. -/
inductive Reaches (T₀ : SlopeTriangle 𝒜) : SlopeTriangle 𝒜 → Prop
  | refl : Reaches T₀ T₀
  | rotate {T} : Reaches T₀ T → Reaches T₀ (rotate T)
  | flip {T} : Reaches T₀ T → Reaches T₀ (flip q T)

variable {q} {T₀ T T' : SlopeTriangle 𝒜}

lemma Reaches.trans (h : Reaches q T₀ T) (h' : Reaches q T T') : Reaches q T₀ T' := by
  induction h' with
  | refl => exact h
  | rotate _ ih => exact ih.rotate
  | flip _ ih => exact ih.flip

/-- The image of a vertex under a map of the algebra and a linear map of the forms. -/
def SlopeVertex.map {ℬ : Type*} (φ : 𝒜 → ℬ) (L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ) (v : SlopeVertex 𝒜) :
    SlopeVertex ℬ :=
  ⟨φ v.elem, φ v.const, L v.form⟩

/-- The image of a triangle. -/
def SlopeTriangle.map {ℬ : Type*} (φ : 𝒜 → ℬ) (L : ℤ × ℤ × ℤ → ℤ × ℤ × ℤ)
    (T : SlopeTriangle 𝒜) : SlopeTriangle ℬ :=
  (T.1.map φ L, T.2.1.map φ L, T.2.2.map φ L)

/-- A map of algebras takes reached triangles to reached triangles. So if a twist takes the base
triangle to a reached one, so does every composite of twists. -/
theorem Reaches.map {ℬ : Type*} [Ring ℬ] [Algebra R ℬ] (φ : 𝒜 →ₐ[R] ℬ)
    (L : (ℤ × ℤ × ℤ) →+ ℤ × ℤ × ℤ) (h : Reaches q T₀ T) :
    Reaches q (T₀.map φ L) (T.map φ L) := by
  induction h with
  | refl => exact .refl
  | rotate _ ih => exact ih.rotate
  | @flip T _ ih =>
    have e : (SlopeTriangle.flip q T).map φ L = SlopeTriangle.flip q (T.map φ L) := by
      simp [two_smul, SlopeTriangle.flip, SlopeTriangle.map, SlopeVertex.map, map_sub, map_add,
          map_smul,
        map_mul]
    rw [e]
    exact ih.flip

variable {K : Type*} [CommRing K] [Algebra R K]

/-- A linear map of `K[X]` raises degrees by at most `b`. -/
def DegLE (f : Module.End K K[X]) (b : ℕ) : Prop := ∀ n, (f (X ^ n)).natDegree ≤ n + b

/-- The top coefficient of a linear map of `K[X]` that raises degrees by at most `b`. -/
def topCoeff (f : Module.End K K[X]) (b n : ℕ) : K := (f (X ^ n)).coeff (n + b)

namespace DegLE

variable {f g : Module.End K K[X]} {a b : ℕ}

lemma mono (h : DegLE f a) (hab : a ≤ b) : DegLE f b :=
  fun n => (h n).trans (by omega)

lemma topCoeff_eq_zero (h : DegLE f a) (hab : a < b) (n : ℕ) : topCoeff f b n = 0 :=
  coeff_eq_zero_of_natDegree_lt ((h n).trans_lt (by omega))

lemma apply_eq_sum (f : Module.End K K[X]) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    f p = ∑ i ∈ Finset.range (n + 1), p.coeff i • f (X ^ i) := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)]
  simp only [← smul_eq_C_mul, map_sum, map_smul]

lemma apply_le (h : DegLE f a) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (f p).natDegree ≤ n + a := by
  rw [apply_eq_sum f hp]
  refine natDegree_sum_le_of_forall_le _ _ fun i hi => ?_
  exact (natDegree_smul_le _ _).trans ((h i).trans (by simp at hi; omega))

lemma coeff_apply (h : DegLE f a) {p : K[X]} {n : ℕ} (hp : p.natDegree ≤ n) :
    (f p).coeff (n + a) = p.coeff n * topCoeff f a n := by
  rw [apply_eq_sum f hp, finsetSum_coeff, Finset.sum_range_succ, Finset.sum_eq_zero, zero_add,
    coeff_smul, smul_eq_mul]
  · rfl
  · intro i hi
    rw [coeff_smul, coeff_eq_zero_of_natDegree_lt ((h i).trans_lt ?_), smul_zero]
    simp at hi
    omega

lemma mul (hf : DegLE f a) (hg : DegLE g b) : DegLE (f * g) (a + b) := fun n =>
  (hf.apply_le (hg n)).trans (by omega)

lemma topCoeff_mul (hf : DegLE f a) (hg : DegLE g b) (n : ℕ) :
    topCoeff (f * g) (a + b) n = topCoeff g b n * topCoeff f a (n + b) := by
  have h := hf.coeff_apply (hg n)
  rwa [show n + b + a = n + (a + b) by omega] at h

lemma sub (hf : DegLE f a) (hg : DegLE g a) : DegLE (f - g) a := fun n =>
  (natDegree_sub_le _ _).trans (max_le (hf n) (hg n))

lemma smul (hf : DegLE f a) (r : R) : DegLE (r • f) a := fun n => by
  rw [LinearMap.smul_apply, algebra_compatible_smul K r]
  exact (natDegree_smul_le _ _).trans (hf n)

end DegLE

lemma smul_eq_C_algebraMap_mul (r : R) (p : K[X]) : r • p = C (algebraMap R K r) * p := by
  rw [← smul_eq_C_mul, algebraMap_smul]

lemma topCoeff_sub (f g : Module.End K K[X]) (b n : ℕ) :
    topCoeff (f - g) b n = topCoeff f b n - topCoeff g b n := coeff_sub _ _ _

lemma topCoeff_smul (r : R) (f : Module.End K K[X]) (b n : ℕ) :
    topCoeff (r • f) b n = algebraMap R K r * topCoeff f b n := by
  simp [topCoeff, Algebra.smul_def]

/-- The map raises degrees by `b` with unit top coefficients. -/
def Raises (f : Module.End K K[X]) (b : ℕ) : Prop :=
  DegLE f b ∧ ∀ n, IsUnit (topCoeff f b n)

variable (ρ : 𝒜 →ₐ[R] Module.End K K[X])

/-- The hypotheses on the base triangle `(G, Y, Z)`. -/
structure IsBase (q : Rˣ) (T₀ : SlopeTriangle 𝒜) : Prop where
  isTriangle : IsTriangle q T₀
  form₀ : T₀.1.form.2.2 = 0
  form₁ : T₀.2.1.form.2.2 = 1
  form₂ : T₀.2.2.form.2.2 = 1
  apply_Y : ∀ p, ρ T₀.2.1.elem p = X * p
  apply_G : ρ T₀.1.elem 1 = algebraMap R K (-((q : R) + ↑q⁻¹)) • 1
  apply_Z : (ρ T₀.2.2.elem 1).natDegree ≤ 1
  coeff_Z : (ρ T₀.2.2.elem 1).coeff 1 = algebraMap R K (-(q : R) ^ 2)
  const₀ : DegLE (ρ T₀.1.const) 0
  const₁ : DegLE (ρ T₀.2.1.const) 0
  const₂ : DegLE (ρ T₀.2.2.const) 0

/-- The ratio of the top coefficients of neighbouring curves of height one. -/
def ratio (q : Rˣ) (K : Type*) [CommRing K] [Algebra R K] (n : ℕ) : K :=
  algebraMap R K (-(q : R) ^ (2 * n + 2))

/-- The top coefficient of the curve of slope `0`. -/
def eigen (q : Rˣ) (K : Type*) [CommRing K] [Algebra R K] (n : ℕ) : K :=
  algebraMap R K (-((q : R) ^ (2 * n + 1) + (↑q⁻¹ : R) ^ (2 * n + 1)))

lemma isUnit_ratio (n : ℕ) : IsUnit (ratio q K n) :=
  ((q.isUnit.pow _).neg).map _

namespace IsBase

variable {ρ} (h : IsBase ρ q T₀)
include h

lemma zero_and_two (n : ℕ) :
    ((ρ T₀.1.elem (X ^ n)).natDegree ≤ n ∧
      (ρ T₀.1.elem (X ^ n)).coeff n = eigen q K n) ∧
    (ρ T₀.2.2.elem (X ^ n)).natDegree ≤ n + 1 ∧
      (ρ T₀.2.2.elem (X ^ n)).coeff (n + 1) = ratio q K n := by
  induction n with
  | zero =>
    refine ⟨⟨?_, ?_⟩, by simpa using h.apply_Z, by simpa [ratio] using h.coeff_Z⟩
    · rw [pow_zero, h.apply_G]; exact (natDegree_smul_le _ _).trans (by simp)
    · rw [pow_zero, h.apply_G]; simp [eigen]
  | succ n ih =>
    obtain ⟨⟨hG, hG'⟩, hZ, hZ'⟩ := ih
    obtain ⟨e₀, e₁, -, -⟩ := h.isTriangle
    have hc₀ : (ρ T₀.1.const (X ^ n)).natDegree ≤ n := by simpa using h.const₀ n
    have hc₂ : (ρ T₀.2.2.const (X ^ n)).natDegree ≤ n := by simpa using h.const₂ n
    replace e₀ := congrArg (fun x => ρ x (X ^ n)) e₀
    replace e₁ := congrArg (fun x => ρ x (X ^ n)) e₁
    simp only [rotate, map_sub, map_add, map_smul, map_mul, LinearMap.sub_apply,
      LinearMap.add_apply, LinearMap.smul_apply, Module.End.mul_apply, h.apply_Y, ← pow_succ']
      at e₀ e₁
    have inv : algebraMap R K q * algebraMap R K ↑q⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    simp only [smul_eq_C_algebraMap_mul] at e₀ e₁
    set a := algebraMap R K q with ha
    set a' := algebraMap R K ↑q⁻¹ with ha'
    simp only [map_sub, map_pow, ← ha, ← ha'] at e₀ e₁
    have inv' : (C a : K[X]) * C a' = 1 := by rw [← C_mul, inv, C_1]
    have eG : ρ T₀.1.elem (X ^ (n + 1)) = C a' * (C a' * (X * ρ T₀.1.elem (X ^ n)) +
        (C a ^ 2 - C a' ^ 2) * ρ T₀.2.2.elem (X ^ n) +
        (C a - C a') * ρ T₀.2.2.const (X ^ n)) := by
      linear_combination (C a') * e₀ - ρ T₀.1.elem (X ^ (n + 1)) * inv'
    have eZ : ρ T₀.2.2.elem (X ^ (n + 1)) = C a * (C a * (X * ρ T₀.2.2.elem (X ^ n)) -
        (C a ^ 2 - C a' ^ 2) * ρ T₀.1.elem (X ^ n) -
        (C a - C a') * ρ T₀.1.const (X ^ n)) := by
      linear_combination (-C a) * e₁ - ρ T₀.2.2.elem (X ^ (n + 1)) * inv'
    simp only [← C_pow, ← C_sub] at eG eZ
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · rw [eG]
      refine (natDegree_C_mul_le _ _).trans (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le ?_ ?_) ?_) <;>
        refine (natDegree_C_mul_le _ _).trans ?_
      · exact natDegree_mul_le.trans (by linarith [natDegree_X_le (R := K)])
      · exact hZ
      · omega
    · rw [eG]
      simp only [coeff_C_mul, coeff_add, coeff_X_mul, hG', hZ',
        coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hc₂)]
      simp only [eigen, ratio, map_neg, map_add, map_pow, ← ha, ← ha']
      rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 from rfl,
        show 2 * n + 2 = 2 * n + 1 + 1 from rfl]
      simp only [pow_succ]
      linear_combination (a' ^ 2 * a ^ (2 * n + 1) - a ^ (2 * n + 3)) * inv
    · rw [eZ]
      refine (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)) <;>
        refine (natDegree_C_mul_le _ _).trans ?_
      · exact natDegree_mul_le.trans (by linarith [natDegree_X_le (R := K)])
      · omega
      · omega
    · rw [eZ]
      simp only [coeff_C_mul, coeff_sub, coeff_X_mul, hZ',
        coeff_eq_zero_of_natDegree_lt (show (ρ T₀.1.elem (X ^ n)).natDegree < n + 1 + 1 by omega),
        coeff_eq_zero_of_natDegree_lt (show (ρ T₀.1.const (X ^ n)).natDegree < n + 1 + 1 by omega)]
      simp only [ratio, map_neg, map_pow, ← ha]
      ring

lemma degLE_zero : DegLE (ρ T₀.1.elem) 0 := fun n => by simpa using (h.zero_and_two n).1.1

lemma topCoeff_zero (n : ℕ) : topCoeff (ρ T₀.1.elem) 0 n = eigen q K n := by
  simpa [topCoeff] using (h.zero_and_two n).1.2

lemma degLE_one : DegLE (ρ T₀.2.1.elem) 1 := fun n => by
  rw [h.apply_Y, ← pow_succ']
  exact natDegree_X_pow_le _

lemma topCoeff_one (n : ℕ) : topCoeff (ρ T₀.2.1.elem) 1 n = 1 := by
  rw [topCoeff, h.apply_Y, ← pow_succ', coeff_X_pow, if_pos rfl]

lemma degLE_two : DegLE (ρ T₀.2.2.elem) 1 := fun n => (h.zero_and_two n).2.1

lemma topCoeff_two (n : ℕ) : topCoeff (ρ T₀.2.2.elem) 1 n = ratio q K n :=
  (h.zero_and_two n).2.2

end IsBase

/-- The triangles on the vertex `G`: those obtained from the base by the two flips which keep
that vertex. -/
inductive Strip (q : Rˣ) (T₀ : SlopeTriangle 𝒜) : SlopeTriangle 𝒜 → Prop
  | base : Strip q T₀ T₀
  | next {T : SlopeTriangle 𝒜} : Strip q T₀ T → Strip q T₀ (flip q (rotate (rotate T)))
  | prev {T : SlopeTriangle 𝒜} : Strip q T₀ T → Strip q T₀ (rotate (flip q T))

/-- The triangles off the vertex `G`, with their largest vertex last. -/
inductive Tree (q : Rˣ) (T₀ : SlopeTriangle 𝒜) : SlopeTriangle 𝒜 → Prop
  | seed {T : SlopeTriangle 𝒜} : Strip q T₀ T → Tree q T₀ (flip q (rotate T))
  | left {T : SlopeTriangle 𝒜} : Tree q T₀ T → Tree q T₀ (flip q (rotate T))
  | right {T : SlopeTriangle 𝒜} : Tree q T₀ T → Tree q T₀ (flip q (rotate (rotate T)))

lemma Strip.isTriangle (h₀ : IsTriangle q T₀) (h : Strip q T₀ T) : IsTriangle q T := by
  induction h with
  | base => exact h₀
  | next _ ih => exact ih.rotated.rotated.flipped
  | prev _ ih => exact ih.flipped.rotated

lemma Tree.isTriangle (h₀ : IsTriangle q T₀) (h : Tree q T₀ T) : IsTriangle q T := by
  induction h with
  | seed h => exact (h.isTriangle h₀).rotated.flipped
  | left _ ih => exact ih.rotated.flipped
  | right _ ih => exact ih.rotated.rotated.flipped

/-- A reached triangle is, up to a rotation, in the strip or in the tree. -/
lemma Reaches.exists_strip_or_tree (h₀ : IsTriangle q T₀) (h : Reaches q T₀ T) :
    ∃ S, (Strip q T₀ S ∨ Tree q T₀ S) ∧ (T = S ∨ T = SlopeTriangle.rotate S ∨
      T = SlopeTriangle.rotate (SlopeTriangle.rotate S)) := by
  induction h with
  | refl => exact ⟨T₀, .inl .base, .inl rfl⟩
  | rotate _ ih =>
    obtain ⟨S, hS, rfl | rfl | rfl⟩ := ih
    · exact ⟨_, hS, .inr (.inl rfl)⟩
    · exact ⟨_, hS, .inr (.inr rfl)⟩
    · exact ⟨_, hS, .inl rfl⟩
  | flip _ ih =>
    obtain ⟨S, hS | hS, rfl | rfl | rfl⟩ := ih
    · exact ⟨_, .inl hS.prev, .inr (.inr rfl)⟩
    · exact ⟨_, .inr (.seed hS), .inl rfl⟩
    · exact ⟨_, .inl hS.next, .inl rfl⟩
    · cases hS with
      | @seed P hP =>
        exact ⟨P, .inl hP, .inr (.inl (hP.isTriangle h₀).rotated.flip_flip)⟩
      | @left P hP =>
        exact ⟨P, .inr hP, .inr (.inl (hP.isTriangle h₀).rotated.flip_flip)⟩
      | @right P hP =>
        exact ⟨P, .inr hP, .inr (.inr (hP.isTriangle h₀).rotated.rotated.flip_flip)⟩
    · exact ⟨_, .inr (.left hS), .inl rfl⟩
    · exact ⟨_, .inr (.right hS), .inl rfl⟩

variable {ρ} (h : IsBase ρ q T₀)
include h

/-- The operators of a strip: both curves raise degrees by one, the second with the first one's
top coefficient times the ratio. -/
lemma IsBase.strip (hT : Strip q T₀ T) :
    T.1 = T₀.1 ∧ T.2.1.form.2.2 = 1 ∧ T.2.2.form.2.2 = 1 ∧
      DegLE (ρ T.2.1.const) 0 ∧ DegLE (ρ T.2.2.const) 0 ∧
      Raises (ρ T.2.1.elem) 1 ∧ DegLE (ρ T.2.2.elem) 1 ∧
      ∀ n, topCoeff (ρ T.2.2.elem) 1 n = ratio q K n * topCoeff (ρ T.2.1.elem) 1 n := by
  induction hT with
  | base =>
    exact ⟨rfl, h.form₁, h.form₂, h.const₁, h.const₂,
      ⟨h.degLE_one, fun n => h.topCoeff_one n ▸ isUnit_one⟩, h.degLE_two,
      fun n => by rw [h.topCoeff_one, h.topCoeff_two, mul_one]⟩
  | @next T _ ih =>
    obtain ⟨hG, fa, fb, ca, cb, ⟨da, ua⟩, db, tb⟩ := ih
    have dm : DegLE (ρ (T.2.2.elem * T.1.elem)) 1 := by
      simpa [hG] using db.mul h.degLE_zero
    refine ⟨by simpa [SlopeTriangle.flip, rotate] using hG, ?_, ?_, ?_, ?_, ⟨db, fun n => ?_⟩,
      ?_, fun n => ?_⟩
    · simpa [SlopeTriangle.flip, rotate] using fb
    · simp [SlopeTriangle.flip, rotate, hG, h.form₀, fa, fb]
    · exact cb
    · exact ca
    · simp only [SlopeTriangle.flip, rotate]
      exact tb n ▸ (isUnit_ratio n).mul (ua n)
    · simp only [SlopeTriangle.flip, rotate, map_sub, map_smul]
      exact ((dm.smul _).sub (da.smul _)).sub ((ca.mono zero_le_one).smul _)
    · simp only [SlopeTriangle.flip, rotate, map_sub, map_smul, topCoeff_sub, topCoeff_smul,
        map_mul, hG]
      have e := db.topCoeff_mul h.degLE_zero n
      rw [add_zero] at e
      rw [e, h.topCoeff_zero, ca.topCoeff_eq_zero zero_lt_one]
      simp only [add_zero, tb]
      have inv : algebraMap R K q * algebraMap R K ↑q⁻¹ = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      have inv' : algebraMap R K q ^ (2 * n + 1) * algebraMap R K ↑q⁻¹ ^ (2 * n + 1) = 1 := by
        rw [← mul_pow, inv, one_pow]
      simp only [eigen, ratio, map_neg, map_add, map_pow]
      rw [show 2 * n + 2 = 2 * n + 1 + 1 from rfl]
      simp only [pow_succ] at inv' ⊢
      linear_combination (algebraMap R K q ^ 2 * topCoeff (ρ T.2.1.elem) 1 n) * inv'
  | @prev T _ ih =>
    obtain ⟨hG, fa, fb, ca, cb, ⟨da, ua⟩, db, tb⟩ := ih
    have inv : algebraMap R K q * algebraMap R K ↑q⁻¹ = 1 := by
      rw [← map_mul, Units.mul_inv, map_one]
    have hd : DegLE (ρ (SlopeTriangle.flip q T).2.2.elem) 1 := by
      simp only [SlopeTriangle.flip, map_sub, map_smul, map_mul, hG]
      exact (((h.degLE_zero.mul da).smul _).sub (db.smul _)).sub ((cb.mono zero_le_one).smul _)
    have key : ∀ n, ratio q K n * topCoeff (ρ (SlopeTriangle.flip q T).2.2.elem) 1 n =
        topCoeff (ρ T.2.1.elem) 1 n := fun n => by
      simp only [SlopeTriangle.flip, map_sub, map_smul, topCoeff_sub, topCoeff_smul, map_mul, hG]
      have e := h.degLE_zero.topCoeff_mul da n
      rw [zero_add] at e
      rw [e, h.topCoeff_zero, cb.topCoeff_eq_zero zero_lt_one, tb]
      have inv' : algebraMap R K q ^ (2 * n + 3) * algebraMap R K ↑q⁻¹ ^ (2 * n + 3) = 1 := by
        rw [← mul_pow, inv, one_pow]
      simp only [eigen, ratio, map_neg, map_add, map_pow]
      rw [show 2 * (n + 1) + 1 = 2 * n + 3 from rfl,
        show 2 * n + 3 = 2 * n + 2 + 1 from rfl] at *
      simp only [pow_succ] at inv' ⊢
      linear_combination topCoeff (ρ T.2.1.elem) 1 n * inv'
    refine ⟨by simpa [SlopeTriangle.flip, rotate] using hG, ?_, ?_, cb, ca,
      ⟨hd, fun n => ?_⟩, da, fun n => (key n).symm⟩
    · simp [SlopeTriangle.flip, rotate, hG, h.form₀, fa, fb]
    · simpa [SlopeTriangle.flip, rotate] using fa
    · have := ua n
      rw [← key n] at this
      exact isUnit_of_mul_isUnit_right this

omit h in
/-- The new curve of a flip raises degrees by the sum of those of the two old ones, with the unit
product of their top coefficients, when that sum exceeds the degree of the third. -/
lemma raises_flip {u v w : SlopeVertex 𝒜} {a b c : ℕ} (hu : Raises (ρ u.elem) a)
    (hv : Raises (ρ v.elem) b) (hw : DegLE (ρ w.elem) c) (hc : DegLE (ρ w.const) 0)
    (hlt : c < a + b) :
    Raises (ρ (SlopeTriangle.flip q (u, v, w)).2.2.elem) (a + b) := by
  simp only [SlopeTriangle.flip, map_sub, map_smul, map_mul]
  refine ⟨(((hu.1.mul hv.1).smul _).sub ((hw.mono hlt.le).smul _)).sub
    ((hc.mono (Nat.zero_le _)).smul _), fun n => ?_⟩
  rw [topCoeff_sub, topCoeff_sub, topCoeff_smul, topCoeff_smul, topCoeff_smul,
    hu.1.topCoeff_mul hv.1, hw.topCoeff_eq_zero hlt, hc.topCoeff_eq_zero (by omega), mul_zero,
    mul_zero, sub_zero, sub_zero]
  exact (q.isUnit.map _).mul ((hv.2 _).mul (hu.2 _))

/-- In the tree the heights are positive and the last is the sum of the other two. -/
lemma IsBase.tree (hT : Tree q T₀ T) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ T.1.form.2.2 = (a : ℤ) ^ 2 ∧ T.2.1.form.2.2 = (b : ℤ) ^ 2 ∧
      T.2.2.form.2.2 = ((a + b : ℕ) : ℤ) ^ 2 ∧
      DegLE (ρ T.1.const) 0 ∧ DegLE (ρ T.2.1.const) 0 ∧ DegLE (ρ T.2.2.const) 0 ∧
      Raises (ρ T.1.elem) a ∧ Raises (ρ T.2.1.elem) b ∧ Raises (ρ T.2.2.elem) (a + b) := by
  induction hT with
  | @seed T hT =>
    obtain ⟨hG, fa, fb, ca, cb, ra, db, tb⟩ := h.strip hT
    have rb : Raises (ρ T.2.2.elem) 1 := ⟨db, fun n => tb n ▸ (isUnit_ratio n).mul (ra.2 n)⟩
    refine ⟨1, 1, one_pos, one_pos, ?_, ?_, ?_, cb, ca, ?_, rb, ra, ?_⟩
    · simpa [SlopeTriangle.flip, rotate] using fb
    · simpa [SlopeTriangle.flip, rotate] using fa
    · simp [SlopeTriangle.flip, rotate, hG, h.form₀, fa, fb]
    · simpa [SlopeTriangle.flip, rotate, hG] using h.const₀
    · exact raises_flip ra rb (hG ▸ h.degLE_zero) (hG ▸ h.const₀) (by omega)
  | @left T _ ih =>
    obtain ⟨a, b, ha, hb, fu, fv, fw, cu, cv, cw, ru, rv, rw'⟩ := ih
    refine ⟨a + b, b, by omega, hb, fw, fv, ?_, cw, cv, cu, rw', rv, ?_⟩
    · simp [SlopeTriangle.flip, rotate, fu, fv, fw]
      ring
    · have := raises_flip (q := q) (c := a) rv rw' ru.1 cu (by omega)
      rwa [show b + (a + b) = a + b + b by omega] at this
  | @right T _ ih =>
    obtain ⟨a, b, ha, hb, fu, fv, fw, cu, cv, cw, ru, rv, rw'⟩ := ih
    refine ⟨a, a + b, ha, by omega, fu, fw, ?_, cu, cw, cv, ru, rw', ?_⟩
    · simp [SlopeTriangle.flip, rotate, fu, fv, fw]
      ring
    · have := raises_flip (q := q) (c := b) rw' ru rv.1 cv (by omega)
      rwa [show a + b + a = a + (a + b) by omega] at this

/-- **The degree of a slope curve.** A curve of slope `a / b` with `b ≠ 0` raises the degree by
`|b|` with unit top coefficients. -/
theorem exists_raises_of_reaches (hT : Reaches q T₀ T) {b : ℕ} (hb : 0 < b)
    (hform : T.1.form.2.2 = (b : ℤ) ^ 2) :
    Raises (ρ T.1.elem) b ∧ DegLE (ρ T.1.const) 0 := by
  have sq : ∀ {a : ℕ}, (a : ℤ) ^ 2 = (b : ℤ) ^ 2 → a = b := fun e =>
    Nat.pow_left_injective two_ne_zero (by exact_mod_cast e)
  obtain ⟨S, hS | hS, hrot⟩ := hT.exists_strip_or_tree h.isTriangle
  · obtain ⟨hG, fa, fb, ca, cb, ra, db, tb⟩ := h.strip hS
    rcases hrot with rfl | rfl | rfl
    · rw [hG, h.form₀] at hform
      exact absurd hform.symm (pow_ne_zero 2 (by exact_mod_cast hb.ne'))
    · obtain rfl := sq (a := 1) (by simpa [rotate, fa] using hform)
      exact ⟨ra, ca⟩
    · obtain rfl := sq (a := 1) (by simpa [rotate, fb] using hform)
      exact ⟨⟨db, fun n => tb n ▸ (isUnit_ratio n).mul (ra.2 n)⟩, cb⟩
  · obtain ⟨a, c, -, -, fu, fv, fw, cu, cv, cw, ru, rv, rw'⟩ := h.tree hS
    rcases hrot with rfl | rfl | rfl
    · obtain rfl := sq (a := a) (fu ▸ hform)
      exact ⟨ru, cu⟩
    · obtain rfl := sq (a := c) (by simpa [rotate, fv] using hform)
      exact ⟨rv, cv⟩
    · obtain rfl := sq (a := a + c) (by simpa [rotate, fw] using hform)
      exact ⟨rw', cw⟩

omit h in
/-- An operator which raises degrees by `p` with unit top coefficients gives relations that
reduce every polynomial below degree `p`, once it agrees with an operator that keeps degrees. -/
theorem span_pow_sup_eq_top {f g : Module.End K K[X]} {p : ℕ} (hf : Raises f p)
    (hg : DegLE g 0) (hp : 0 < p) (N : Submodule K K[X])
    (hN : ∀ k, f (X ^ k) - g (X ^ k) ∈ N) :
    Submodule.span K ((fun j => X ^ j) '' Set.Iio p : Set K[X]) ⊔ N = ⊤ := by
  set M := Submodule.span K ((fun j => X ^ j) '' Set.Iio p : Set K[X]) ⊔ N
  suffices ∀ m (u : K[X]), u.natDegree ≤ m → u ∈ M from
    eq_top_iff.2 fun u _ => this _ u le_rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro u hu
    by_cases hm : m < p
    · rw [u.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hu)]
      refine Submodule.sum_mem _ fun i hi => ?_
      rw [← smul_eq_C_mul]
      refine Submodule.smul_mem _ _ (Submodule.mem_sup_left (Submodule.subset_span ⟨i, ?_, rfl⟩))
      simp at hi ⊢
      omega
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + p := ⟨m - p, by omega⟩
      obtain ⟨e, he⟩ := hf.2 k
      set r := u - ((↑e⁻¹ : K) * u.coeff (k + p)) • (f (X ^ k) - g (X ^ k)) with hr
      have hgk : (g (X ^ k)).natDegree < k + p := (hg k).trans_lt (by omega)
      have hr₁ : r.natDegree ≤ k + p := (natDegree_sub_le _ _).trans (max_le hu
        ((natDegree_smul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (hf.1 k) hgk.le))))
      have hr₂ : r.coeff (k + p) = 0 := by
        simp only [hr, coeff_sub, coeff_smul, smul_eq_mul, coeff_eq_zero_of_natDegree_lt hgk,
          sub_zero]
        rw [show (f (X ^ k)).coeff (k + p) = topCoeff f p k from rfl, ← he, mul_right_comm,
          Units.inv_mul, one_mul, sub_self]
      have hmem : r ∈ M := ih (k + p - 1) (by omega) r
        (natDegree_le_pred hr₁ hr₂)
      have := add_mem hmem (Submodule.smul_mem _ ((↑e⁻¹ : K) * u.coeff (k + p))
        (Submodule.mem_sup_right (hN k) : _ ∈ M))
      simpa [hr] using this

end Canon.Skein

end
