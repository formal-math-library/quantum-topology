import Canon.Other.Proofs.Lemmas.Skein.FramingParity.SpinorCover
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Framed tangent lines of space and their monodromy

A point of space, a vector `v` and an array `G` form a framed line if the compression of `G` by
the projector on the isotropic line normal to `v` is nonzero; this is an open, path connected
subset of a vector space which retracts to the normalised frames. Pulling the spinor covering back
gives a homomorphism from its fundamental group to the fourth roots of unity.
-/

noncomputable section

open Complex Set
open scoped MatrixGroups

namespace Canon.Skein.FrameParity

/-- Euclidean space. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The matrix of the cross product with a vector. -/
def crossMatrix (v : E3) : Fin 3 → Fin 3 → ℝ :=
  ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]]

/-- A multiple of the projector on the isotropic line normal to a vector. -/
def projector (v : E3) : Array3 := fun i k =>
  ⟨(if i = k then v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 else 0) - v i * v k, ‖v‖ * crossMatrix v i k⟩

lemma projector_eq (v : E3) (i k : Fin 3) : projector v i k =
    (((if i = k then v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 else 0) - v i * v k : ℝ) : ℂ) +
      I * ((‖v‖ * crossMatrix v i k : ℝ) : ℂ) := by
  apply Complex.ext <;> simp [projector]

lemma sq_norm_eq (v : E3) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp

lemma projector_minor (v : E3) (i k j l : Fin 3) :
    projector v i k * projector v j l = projector v i l * projector v j k := by
  have h := sq_norm_eq v
  let pairs : List (Fin 3 × Fin 3) := [(0, 1), (0, 2), (1, 2)]
  have key : ∀ p ∈ pairs, ∀ q ∈ pairs, projector v p.1 q.1 * projector v p.2 q.2 =
      projector v p.1 q.2 * projector v p.2 q.1 := by
    simp only [pairs, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, forall_const, and_true]
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩ <;>
      apply Complex.ext <;> simp [projector, crossMatrix] <;>
      first
      | ring1
      | linear_combination (v 0 * v 0) * h | linear_combination -(v 0 * v 0) * h
      | linear_combination (v 0 * v 1) * h | linear_combination -(v 0 * v 1) * h
      | linear_combination (v 0 * v 2) * h | linear_combination -(v 0 * v 2) * h
      | linear_combination (v 1 * v 1) * h | linear_combination -(v 1 * v 1) * h
      | linear_combination (v 1 * v 2) * h | linear_combination -(v 1 * v 2) * h
      | linear_combination (v 2 * v 2) * h | linear_combination -(v 2 * v 2) * h
  have hord : ∀ a b : Fin 3, a = b ∨ (a, b) ∈ pairs ∨ (b, a) ∈ pairs := by decide
  rcases hord i j with rfl | hij | hij <;> rcases hord k l with rfl | hkl | hkl
  all_goals first
    | rfl | ring1
    | exact key _ hij _ hkl
    | linear_combination key _ hij _ hkl
    | linear_combination -(key _ hij _ hkl)

lemma projector_transpose_mul (v : E3) (k l : Fin 3) :
    projector v 0 k * projector v 0 l + projector v 1 k * projector v 1 l +
      projector v 2 k * projector v 2 l = 0 := by
  have h := sq_norm_eq v
  fin_cases k <;> fin_cases l <;> apply Complex.ext <;> simp [projector, crossMatrix] <;>
    first
    | ring1
    | linear_combination (-(v 1 ^ 2 + v 2 ^ 2)) * h | linear_combination (-(v 0 ^ 2 + v 2 ^ 2)) * h
    | linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * h | linear_combination (v 0 * v 1) * h
    | linear_combination (v 0 * v 2) * h | linear_combination (v 1 * v 2) * h

lemma projector_mul_self (v : E3) (i j : Fin 3) :
    projector v i 0 * projector v 0 j + projector v i 1 * projector v 1 j +
      projector v i 2 * projector v 2 j = ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) * projector v i j := by
  have h := sq_norm_eq v
  push_cast
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [projector, crossMatrix, pow_two] <;>
    first
    | ring1
    | linear_combination (-(v 1 ^ 2 + v 2 ^ 2)) * h | linear_combination (-(v 0 ^ 2 + v 2 ^ 2)) * h
    | linear_combination (-(v 0 ^ 2 + v 1 ^ 2)) * h | linear_combination (v 0 * v 1) * h
    | linear_combination (v 0 * v 2) * h | linear_combination (v 1 * v 2) * h
    | linear_combination (2 * ‖v‖ * v 0) * h | linear_combination -(2 * ‖v‖ * v 0) * h
    | linear_combination (2 * ‖v‖ * v 1) * h | linear_combination -(2 * ‖v‖ * v 1) * h
    | linear_combination (2 * ‖v‖ * v 2) * h | linear_combination -(2 * ‖v‖ * v 2) * h

/-- The null vector normal to `v` that goes with a second vector. -/
def normalNull (v T : E3) : Fin 3 → ℂ := fun i => ∑ k, projector v i k * (T k : ℂ)

lemma normalNull_eq (v T : E3) (i : Fin 3) :
    normalNull v T i =
      (((‖v‖ ^ 2 * T i - (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) * v i) : ℝ) : ℂ) +
        I * ((‖v‖ * (crossMatrix v i 0 * T 0 + crossMatrix v i 1 * T 1 + crossMatrix v i 2 * T 2) :
          ℝ) : ℂ) := by
  rw [sq_norm_eq]
  fin_cases i <;> simp [normalNull, Fin.sum_univ_three, projector_eq] <;> ring

lemma normalNull_add_smul (v T : E3) (c e : ℝ) :
    normalNull v (c • T + e • v) = (c : ℂ) • normalNull v T := by
  funext i
  rw [Pi.smul_apply, normalNull_eq, normalNull_eq, smul_eq_mul, sq_norm_eq]
  fin_cases i <;> simp [crossMatrix] <;> ring

/-- The null vector vanishes only for dependent vectors. -/
lemma normalNull_ne_zero {v T : E3} (h : LinearIndependent ℝ ![v, T]) : normalNull v T ≠ 0 := by
  intro h0
  have hv : v ≠ 0 := by simpa using h.ne_zero 0
  have hdep : ‖v‖ ^ 2 • T - (v 0 * T 0 + v 1 * T 1 + v 2 * T 2) • v = 0 := by
    ext i
    simpa [normalNull_eq, pow_two] using congrArg Complex.re (congrFun h0 i)
  have := (LinearIndependent.pair_iff.1 h _ _
    (show (-(v 0 * T 0 + v 1 * T 1 + v 2 * T 2)) • v + ‖v‖ ^ 2 • T = 0 by
      rw [neg_smul, neg_add_eq_sub]; exact hdep)).2
  exact hv (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 this))

/-- The sum of the squared moduli of a vector. -/
def vecSq (z : Fin 3 → ℂ) : ℝ := normSq (z 0) + normSq (z 1) + normSq (z 2)

lemma vecSq_pos {z : Fin 3 → ℂ} (h : z ≠ 0) : 0 < vecSq z := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have := normSq_pos.2 hi
  rcases (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) i with rfl | rfl | rfl <;>
    rw [vecSq] <;> linarith [normSq_nonneg (z 0), normSq_nonneg (z 1), normSq_nonneg (z 2)]

lemma vecSq_smul (c : ℂ) (z : Fin 3 → ℂ) : vecSq (c • z) = normSq c * vecSq z := by
  simp [vecSq]; ring

lemma sqNorm_quad (z : Fin 3 → ℂ) : sqNorm (quad z) = vecSq z ^ 2 := by
  simp [sqNorm, quad, vecSq, Fin.sum_univ_three]; ring

/-- The normalised frame of a vector and a tangent vector. -/
def frameArray (v T : E3) : Array3 := (vecSq (normalNull v T))⁻¹ • quad (normalNull v T)

lemma frameArray_add_smul (v T : E3) {c : ℝ} (hc : c ≠ 0) (e : ℝ) :
    frameArray v (c • T + e • v) = frameArray v T := by
  funext i j
  simp only [frameArray, normalNull_add_smul, vecSq_smul, normSq_ofReal, quad, Pi.smul_apply,
    Complex.real_smul, smul_eq_mul]
  push_cast
  have : (c : ℂ) ≠ 0 := ofReal_ne_zero.2 hc
  field_simp

/-- The compression of an array by the projector of a vector. -/
def sandwich (v : E3) (G : Array3) : Array3 := fun i j =>
  ∑ k, ∑ l, projector v i k * projector v j l * G k l

lemma sandwich_symm (v : E3) (G : Array3) (i j : Fin 3) : sandwich v G i j = sandwich v G j i := by
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
  rw [projector_minor v i k j l, mul_comm (projector v i l)]

lemma sandwich_minor (v : E3) (G : Array3) (i j k l : Fin 3) :
    sandwich v G i j * sandwich v G k l = sandwich v G i l * sandwich v G k j := by
  simp only [sandwich, Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ =>
    Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  linear_combination (projector v i a * projector v k c * G a b * G c d) * projector_minor v j b l d

lemma sandwich_trace (v : E3) (G : Array3) :
    sandwich v G 0 0 + sandwich v G 1 1 + sandwich v G 2 2 = 0 := by
  simp only [sandwich, ← Finset.sum_add_distrib, ← add_mul, projector_transpose_mul, zero_mul,
    Finset.sum_const_zero]

lemma sandwich_smul (v : E3) (r : ℝ) (G : Array3) : sandwich v (r • G) = r • sandwich v G := by
  funext i j
  simp only [sandwich, Pi.smul_apply, Finset.smul_sum, Complex.real_smul]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

lemma sandwich_frameArray (v T : E3) :
    sandwich v (frameArray v T) = (4 * (‖v‖ ^ 2) ^ 2) • frameArray v T := by
  rw [frameArray, sandwich_smul, smul_comm]
  congr 1
  funext i j
  have hJ : ∀ m, ∑ k, projector v m k * normalNull v T k =
      ((2 * ‖v‖ ^ 2 : ℝ) : ℂ) * normalNull v T m := fun m => by
    simp only [normalNull, Fin.sum_univ_three]
    linear_combination (T 0 : ℂ) * projector_mul_self v m 0 +
      (T 1 : ℂ) * projector_mul_self v m 1 + (T 2 : ℂ) * projector_mul_self v m 2
  have e : sandwich v (quad (normalNull v T)) i j =
      (∑ k, projector v i k * normalNull v T k) * ∑ l, projector v j l * normalNull v T l := by
    rw [Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [quad]; ring
  rw [e, hJ, hJ, Pi.smul_apply, Pi.smul_apply, Complex.real_smul, quad]
  push_cast
  ring

@[fun_prop]
lemma continuous_projector : Continuous projector := by
  refine continuous_pi fun i => continuous_pi fun k => ?_
  fin_cases i <;> fin_cases k <;> simp [projector_eq, crossMatrix] <;> fun_prop

@[fun_prop]
lemma continuous_sandwich : Continuous fun p : E3 × Array3 => sandwich p.1 p.2 := by
  refine continuous_pi fun i => continuous_pi fun j => ?_
  unfold sandwich
  fun_prop

/-- The vector space of points, vectors and arrays. -/
abbrev Ambient : Type := E3 × (E3 × Array3)

/-- The framed lines. -/
def framedLines : TopologicalSpace.Opens Ambient :=
  ⟨{p | sandwich p.2.1 p.2.2 ≠ 0},
    isOpen_ne_fun (continuous_sandwich.comp continuous_snd) continuous_const⟩

lemma mem_framedLines {p : Ambient} : p ∈ framedLines ↔ sandwich p.2.1 p.2.2 ≠ 0 := Iff.rfl

lemma frameArray_ne_zero {v T : E3} (h : LinearIndependent ℝ ![v, T]) : frameArray v T ≠ 0 := by
  intro h0
  have hpos := vecSq_pos (normalNull_ne_zero h)
  have := congrArg sqNorm h0
  rw [frameArray, sqNorm_smul, sqNorm_quad] at this
  simp [sqNorm, hpos.ne'] at this

lemma frame_mem_framedLines (x : E3) {v T : E3} (h : LinearIndependent ℝ ![v, T]) :
    (x, v, frameArray v T) ∈ framedLines := by
  rw [mem_framedLines, sandwich_frameArray]
  have hv : v ≠ 0 := by simpa using h.ne_zero 0
  exact smul_ne_zero (by positivity) (frameArray_ne_zero h)

/-- The frame of a framed line, normalised. -/
def retract (p : framedLines) : FrameSpace :=
  ⟨(Real.sqrt (sqNorm (sandwich p.1.2.1 p.1.2.2)))⁻¹ • sandwich p.1.2.1 p.1.2.2, by
    set K := sandwich p.1.2.1 p.1.2.2 with hK
    set r := (Real.sqrt (sqNorm K))⁻¹
    have hpos : 0 < sqNorm K := (sqNorm_nonneg K).lt_of_ne' fun h => p.2 (sqNorm_eq_zero_iff.1 h)
    refine mem_frameSpace (fun i j => ?_) (fun i j k l => ?_) ?_ ?_
    · simp [hK, sandwich_symm _ _ i j]
    · simp only [Pi.smul_apply, Complex.real_smul]
      linear_combination (r : ℂ) ^ 2 * sandwich_minor p.1.2.1 p.1.2.2 i j k l
    · simp only [Pi.smul_apply, Complex.real_smul]
      linear_combination (r : ℂ) * sandwich_trace p.1.2.1 p.1.2.2
    · rw [sqNorm_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']⟩

@[fun_prop]
lemma continuous_retract : Continuous retract := by
  have h : Continuous fun p : framedLines => sandwich p.1.2.1 p.1.2.2 :=
    continuous_sandwich.comp (continuous_snd.comp continuous_subtype_val)
  refine Continuous.subtype_mk (((Real.continuous_sqrt.comp (continuous_sqNorm.comp h)).inv₀
    fun p => Real.sqrt_ne_zero'.2 ?_).smul h) _
  exact (sqNorm_nonneg _).lt_of_ne' fun h => p.2 (sqNorm_eq_zero_iff.1 h)

lemma retract_frame {x : E3} {v T : E3} (h : LinearIndependent ℝ ![v, T]) :
    (retract ⟨(x, v, frameArray v T), frame_mem_framedLines x h⟩ : Array3) = frameArray v T := by
  have hv : v ≠ 0 := by simpa using h.ne_zero 0
  have hn : sqNorm (frameArray v T) = 1 := by
    rw [frameArray, sqNorm_smul, sqNorm_quad, inv_pow,
      inv_mul_cancel₀ (pow_ne_zero 2 (vecSq_pos (normalNull_ne_zero h)).ne')]
  simp only [retract, sandwich_frameArray, sqNorm_smul, hn, mul_one]
  rw [Real.sqrt_sq (by positivity), smul_smul, inv_mul_cancel₀ (by positivity), one_smul]

/-! ### Connectedness -/

lemma joinedIn_of_affine {p q : Ambient}
    (h : ∀ s ∈ Icc (0 : ℝ) 1, p + s • (q - p) ∈ framedLines) :
    JoinedIn (framedLines : Set Ambient) p q :=
  JoinedIn.ofLine (f := fun s : ℝ => p + s • (q - p)) (by fun_prop) (by simp) (by simp)
    (by rintro _ ⟨s, hs, rfl⟩; exact h s hs)

lemma joinedIn_array {x v : E3} {G H : Array3} (hG : sandwich v G ≠ 0) (hH : sandwich v H ≠ 0) :
    JoinedIn (framedLines : Set Ambient) (x, v, G) (x, v, H) := by
  have hlin : ∀ (a b : ℂ) (G H : Array3), sandwich v (a • G + b • H) =
      a • sandwich v G + b • sandwich v H := fun a b G H => by
    funext i j
    simp only [sandwich, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have hseg : ∀ G H : Array3, (∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s : ℝ) : ℂ) • sandwich v G + (s : ℂ) • sandwich v H ≠ 0) →
      JoinedIn (framedLines : Set Ambient) (x, v, G) (x, v, H) := fun G H h =>
    joinedIn_of_affine fun s hs => by
      have e : (x, v, G) + s • ((x, v, H) - (x, v, G)) =
          (x, v, ((1 - s : ℝ) : ℂ) • G + (s : ℂ) • H) := by
        ext <;> simp; ring
      rw [e, mem_framedLines, hlin]
      exact h s hs
  by_cases hcol : ∀ s ∈ Icc (0 : ℝ) 1,
      ((1 - s : ℝ) : ℂ) • sandwich v G + (s : ℂ) • sandwich v H ≠ 0
  · exact hseg G H hcol
  push Not at hcol
  obtain ⟨s, hs, hs0⟩ := hcol
  have hIH : sandwich v (I • H) = I • sandwich v H := by simpa using hlin I 0 H H
  have hsc : ((1 - s : ℝ) : ℂ) ≠ 0 := fun h => by
    rw [ofReal_eq_zero, sub_eq_zero] at h
    simp [← h, hH] at hs0
  refine (hseg G (I • H) fun u hu h0 => ?_).trans (hseg (I • H) H fun u hu h0 => ?_)
  · rw [hIH] at h0
    have e : (((1 - u : ℝ) : ℂ) * (s : ℂ) - (u : ℂ) * I * ((1 - s : ℝ) : ℂ)) • sandwich v H =
        0 := by
      have h1 : (s : ℂ) • sandwich v H = -(((1 - s : ℝ) : ℂ) • sandwich v G) :=
        eq_neg_of_add_eq_zero_right hs0
      have h2 : (u : ℂ) • I • sandwich v H = -(((1 - u : ℝ) : ℂ) • sandwich v G) :=
        eq_neg_of_add_eq_zero_right h0
      calc _ = ((1 - u : ℝ) : ℂ) • (s : ℂ) • sandwich v H -
            ((1 - s : ℝ) : ℂ) • (u : ℂ) • I • sandwich v H := by
              simp only [smul_smul, sub_smul]; ring_nf
        _ = 0 := by rw [h1, h2, smul_neg, smul_neg, smul_smul, smul_smul, mul_comm]; abel
    have := (smul_eq_zero.1 e).resolve_right hH
    have hu0 := congrArg Complex.im this
    have hu1 := congrArg Complex.re this
    simp at hu0 hu1
    have h1s : (1 - s : ℝ) ≠ 0 := fun h => hsc (by rw [h, ofReal_zero])
    have hu' : u = 0 := by simpa [h1s] using hu0
    rcases hu1 with hu1 | hu1
    · linarith
    · rw [hu1] at hs0
      simp [hG] at hs0
  · rw [hIH, smul_smul, ← add_smul] at h0
    have := congrArg Complex.re ((smul_eq_zero.1 h0).resolve_right hH)
    have := congrArg Complex.im ((smul_eq_zero.1 h0).resolve_right hH)
    simp at *
    linarith

lemma exists_normal (v w : E3) : ∃ T : E3, T ≠ 0 ∧ inner ℝ v T = 0 ∧ inner ℝ w T = 0 := by
  have h : (Submodule.span ℝ {v, w})ᗮ ≠ ⊥ := fun h => by
    have := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ ({v, w} : Set E3))
    rw [h, finrank_bot, finrank_euclideanSpace_fin] at this
    have := finrank_span_finset_le_card (R := ℝ) ({v, w} : Finset E3)
    rw [Finset.coe_pair] at this
    have : Finset.card ({v, w} : Finset E3) ≤ 2 := Finset.card_le_two
    simp [Set.finrank] at *
    omega
  obtain ⟨T, hT, hT0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  exact ⟨T, hT0, hT v (Submodule.subset_span (by simp)), hT w (Submodule.subset_span (by simp))⟩

lemma linearIndependent_of_inner_eq_zero {v T : E3} (hv : v ≠ 0) (hT : T ≠ 0)
    (h : inner ℝ v T = 0) : LinearIndependent ℝ ![v, T] := by
  refine LinearIndependent.pair_iff.2 fun a b e => ?_
  have h1 := congrArg (inner ℝ v ·) e
  have h2 := congrArg (inner ℝ T ·) e
  simp [inner_add_right, inner_smul_right, h, real_inner_comm, hv, hT] at h1 h2
  exact ⟨h1, h2⟩

lemma sandwich_quad_ne_zero {u T : E3} (hu : u ≠ 0) (hT : T ≠ 0) (h : inner ℝ u T = 0) :
    sandwich u (quad fun i => (T i : ℂ)) ≠ 0 := by
  have e : sandwich u (quad fun i => (T i : ℂ)) = quad (normalNull u T) := by
    funext i j
    rw [quad, normalNull, normalNull, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [quad]; ring
  have hz := vecSq_pos (normalNull_ne_zero (linearIndependent_of_inner_eq_zero hu hT h))
  rw [e]
  intro h0
  have := congrArg sqNorm h0
  rw [sqNorm_quad] at this
  simp [sqNorm, hz.ne'] at this

lemma joinedIn_vector (x : E3) {v w : E3} (hseg : ∀ s ∈ Icc (0 : ℝ) 1, v + s • (w - v) ≠ 0)
    {G H : Array3} (hG : sandwich v G ≠ 0) (hH : sandwich w H ≠ 0) :
    JoinedIn (framedLines : Set Ambient) (x, v, G) (x, w, H) := by
  obtain ⟨T, hT, hvT, hwT⟩ := exists_normal v w
  have key : ∀ s ∈ Icc (0 : ℝ) 1, sandwich (v + s • (w - v)) (quad fun i => (T i : ℂ)) ≠ 0 :=
    fun s hs => sandwich_quad_ne_zero (hseg s hs) hT
      (by simp [inner_add_left, inner_smul_left, inner_sub_left, hvT, hwT])
  have hv : sandwich v (quad fun i => (T i : ℂ)) ≠ 0 := by simpa using key 0 (by simp)
  have hw : sandwich w (quad fun i => (T i : ℂ)) ≠ 0 := by simpa using key 1 (by simp)
  refine ((joinedIn_array hG hv).trans ?_).trans (joinedIn_array hw hH)
  exact joinedIn_of_affine fun s hs => by simpa [mem_framedLines] using key s hs

lemma ne_zero_of_sandwich {v : E3} {G : Array3} (h : sandwich v G ≠ 0) : v ≠ 0 := by
  rintro rfl
  exact h (funext fun i => funext fun j => by simp [sandwich, projector_eq, crossMatrix])

theorem isPathConnected_framedLines : IsPathConnected (framedLines : Set Ambient) := by
  obtain ⟨T₀, hT₀, -, -⟩ := exists_normal 0 0
  obtain ⟨T₁, hT₁, hT₀₁, -⟩ := exists_normal T₀ T₀
  have hbase := frame_mem_framedLines 0 (linearIndependent_of_inner_eq_zero hT₀ hT₁ hT₀₁)
  refine ⟨_, hbase, fun {q} hq => ?_⟩
  obtain ⟨x, v, G⟩ := q
  have hv : v ≠ 0 := ne_zero_of_sandwich hq
  have hx : JoinedIn (framedLines : Set Ambient) (0, v, G) (x, v, G) :=
    joinedIn_of_affine fun s _ => by simpa [mem_framedLines] using hq
  refine JoinedIn.trans ?_ hx
  obtain ⟨w, hw, hw0, hwv⟩ := exists_normal T₀ v
  have hne : ∀ a : E3, a ≠ 0 → inner ℝ a w = 0 → ∀ s ∈ Icc (0 : ℝ) 1, a + s • (w - a) ≠ 0 :=
    fun a ha haw s hs e => by
      have h1 := congrArg (inner ℝ w ·) e
      have h2 := congrArg (inner ℝ a ·) e
      have hwa : inner ℝ w a = (0 : ℝ) := (real_inner_comm a w).trans haw
      simp [inner_add_right, inner_smul_right, inner_sub_right, hwa, haw, hw] at h1 h2
      subst h1
      simp [ha] at h2
  obtain ⟨T, hT, hwT, -⟩ := exists_normal w w
  have hH : sandwich w (quad fun i => (T i : ℂ)) ≠ 0 := sandwich_quad_ne_zero hw hT hwT
  exact (joinedIn_vector 0 (hne T₀ hT₀ hw0) hbase hH).trans
    (joinedIn_vector 0 (hne v hv hwv) hq hH).symm

instance : PathConnectedSpace framedLines :=
  isPathConnected_iff_pathConnectedSpace.1 isPathConnected_framedLines

/-! ### Monodromy -/

/-- A base framed line. -/
def baseLine : framedLines :=
  ⟨(0, EuclideanSpace.single 2 1,
      frameArray (EuclideanSpace.single 2 1) (EuclideanSpace.single 0 1)),
    frame_mem_framedLines 0 (linearIndependent_of_inner_eq_zero (by simp) (by simp)
      (by simp [EuclideanSpace.inner_single_left]))⟩

/-- The retraction as a continuous map. -/
def retractMap : C(framedLines, FrameSpace) := ⟨retract, continuous_retract⟩

/-- A spinor over the base. -/
def baseSpinor : frameMap ⁻¹' {retractMap baseLine} :=
  ⟨(retract baseLine).2.choose, Subtype.ext (retract baseLine).2.choose_spec⟩

/-- The spinor at the end of the lift of the chosen path from the base. -/
def endSpinor (x : framedLines) : frameMap ⁻¹' {retractMap x} :=
  isQuotientCoveringMap_frameMap.isCoveringMap.monodromy
    ((Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath baseLine x)).map retractMap)
    baseSpinor

/-- The monodromy of the spinor covering. -/
def monodromyHom : FundamentalGroup framedLines baseLine →* rootsOfUnity 4 ℂ :=
  (MulOpposite.opMulEquiv (M := rootsOfUnity 4 ℂ)).symm.toMonoidHom.comp
    ((isQuotientCoveringMap_frameMap.fundamentalGroupToMulOpposite baseSpinor).comp
      (FundamentalGroup.map retractMap baseLine))

/-- Diagonal matrices of determinant one. -/
def diagMatrix : ℂˣ →* SL(2, ℂ) where
  toFun g := ⟨!![(g : ℂ), 0; 0, ((g⁻¹ : ℂˣ) : ℂ)], by simp [Matrix.det_fin_two]⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' a b := by
    refine Subtype.ext ?_
    show _ = !![(a : ℂ), 0; 0, ((a⁻¹ : ℂˣ) : ℂ)] * !![(b : ℂ), 0; 0, ((b⁻¹ : ℂˣ) : ℂ)]
    simp [mul_comm]

/-- The representation by diagonal matrices given by the monodromy. -/
def frameRep : FundamentalGroup framedLines baseLine →* SL(2, ℂ) :=
  diagMatrix.comp ((rootsOfUnity 4 ℂ).subtype.comp monodromyHom)

lemma coe_frameRep (γ : FundamentalGroup framedLines baseLine) :
    (frameRep γ : Matrix (Fin 2) (Fin 2) ℂ) =
      !![((monodromyHom γ : ℂˣ) : ℂ), 0; 0, (((monodromyHom γ : ℂˣ)⁻¹ : ℂˣ) : ℂ)] :=
  rfl

variable {X : Type*} [TopologicalSpace X] [SimplyConnectedSpace X]

/-- The monodromy gained along a map from a simply connected space. -/
def gain (f : C(X, framedLines)) (p q : X) : ℂ :=
  ((transport monodromyHom f p q : rootsOfUnity 4 ℂ) : ℂˣ)

lemma gain_mul (f : C(X, framedLines)) (p q r : X) : gain f p q * gain f q r = gain f p r := by
  rw [gain, gain, gain, ← Units.val_mul, ← Subgroup.coe_mul, transport_mul]

lemma slTrace_transport (f : C(X, framedLines)) (p q : X) :
    slTrace (transport frameRep f p q) = gain f p q + (gain f p q)⁻¹ := by
  simp [slTrace, transport, pathValue, gain, coe_frameRep, Matrix.trace_fin_two,
    Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]

/-- Along a map with a spinor lift the gain compares the lift with the chosen spinors. -/
theorem endSpinor_eq_of_lift (f : C(X, framedLines)) (S : C(X, Spinor))
    (hS : ∀ x, frameMap (S x) = retract (f x)) (p q : X) {a : rootsOfUnity 4 ℂ}
    (ha : (endSpinor (f p) : Spinor) = a • S p) :
    (endSpinor (f q) : Spinor) = (transport monodromyHom f p q * a) • S q := by
  have hq := isQuotientCoveringMap_frameMap
  set cov := hq.isCoveringMap
  have hmem : ∀ x, frameMap (a • S x) = retract (f x) := fun x => (hq.map_smul a).trans (hS x)
  let γ : Path p q := PathConnectedSpace.somePath p q
  let sp := PathConnectedSpace.somePath baseLine (f p)
  let sq := PathConnectedSpace.somePath baseLine (f q)
  let ρ := retractMap
  have hmid : cov.monodromy (.mk ((γ.map f.continuous).map ρ.continuous))
      (endSpinor (f p)) = ⟨a • S q, hmem q⟩ := by
    have e : endSpinor (f p) = ⟨a • S p, hmem p⟩ := Subtype.ext ha
    rw [e]
    refine cov.monodromy_eq_of_map_eq
      (.mk (γ.map (f := fun x => a • S x) (by have := hq.continuous_const_smul a; fun_prop))) ?_
    rw [← Path.Homotopic.Quotient.mk_map]
    refine Eq.trans ?_ (Path.Homotopic.Quotient.mk_cast ..)
    congr 1
    refine Path.ext (funext fun t => ?_)
    exact hmem _
  obtain ⟨b, hb⟩ : ∃ b : rootsOfUnity 4 ℂ, b • (endSpinor (f q) : Spinor) = a • S q :=
    MulAction.mem_orbit_iff.1 (hq.apply_eq_iff_mem_orbit.1
      ((hmem q).trans (endSpinor (f q)).2.symm))
  let τ := (transport monodromyHom f p q)⁻¹
  suffices hτ : τ = b by
    rw [show transport monodromyHom f p q = b⁻¹ by simp [← hτ, τ], mul_smul, ← hb, inv_smul_smul]
  have hloop : τ = monodromyHom (basedLoop (.mk (γ.map f.continuous))) := by
    simp [τ, transport, pathValue, γ, ← Path.Homotopic.Quotient.mk_map]
  refine hloop.trans ?_
  show hq.fiberEquivGroup baseSpinor (cov.monodromy
    (.mk ((((sp.trans (γ.map f.continuous)).trans sq.symm).map ρ.continuous))) baseSpinor) = b
  rw [Path.map_trans, Path.map_trans, Path.Homotopic.Quotient.mk_trans,
    Path.Homotopic.Quotient.mk_trans, cov.monodromy_trans_apply, cov.monodromy_trans_apply]
  rw [show cov.monodromy (.mk (sp.map ρ.continuous)) baseSpinor = endSpinor (f p) from rfl, hmid,
    hq.fiberEquivGroup_eq_iff]
  have hback : cov.monodromy (.mk (sq.symm.map ρ.continuous)) (endSpinor (f q)) = baseSpinor := by
    rw [show endSpinor (f q) = cov.monodromy (.mk (sq.map ρ.continuous)) baseSpinor from rfl,
      ← cov.monodromy_trans_apply, ← Path.Homotopic.Quotient.mk_trans, ← Path.map_trans,
      Path.Homotopic.Quotient.eq.2
        ((Path.Homotopic.trans_symm sq).map ρ)]
    exact congrFun cov.monodromy_refl _
  have e : (⟨a • S q, hmem q⟩ : frameMap ⁻¹' {retract (f q)}) =
      hq.toPermFiber _ b (endSpinor (f q)) := Subtype.ext (by simp [hb])
  refine (congrArg (fun z => (cov.monodromy (.mk (sq.symm.map ρ.continuous)) z).1) e).trans ?_
  rw [hq.monodromy_toPermFiber, hback]
  rfl

/-- At the two ends of a closed curve a spinor lift differs by the inverse of the gain. -/
theorem gain_eq_inv_of_lift (f : C(X, framedLines)) (S : C(X, Spinor))
    (hS : ∀ x, frameMap (S x) = retract (f x)) {p q : X} (hpq : f p = f q)
    {g : rootsOfUnity 4 ℂ} (hg : S q = g • S p) :
    gain f p q = (((g⁻¹ : rootsOfUnity 4 ℂ) : ℂˣ) : ℂ) := by
  have := isQuotientCoveringMap_frameMap.isCancelSMul
  obtain ⟨a, ha⟩ := MulAction.mem_orbit_iff.1
    (isQuotientCoveringMap_frameMap.apply_eq_iff_mem_orbit.1
    ((endSpinor (f p)).2.trans (hS p).symm))
  have h1 := endSpinor_eq_of_lift f S hS p q ha.symm
  rw [← hpq, ← ha, hg, smul_smul] at h1
  have h2 := IsCancelSMul.right_cancel _ _ _ h1
  rw [gain]
  congr 2
  rw [eq_inv_iff_mul_eq_one, ← mul_left_inj a, one_mul]
  rw [mul_right_comm]
  exact h2.symm

lemma exists_eq_real_smul {a b : Fin 3 → ℂ} {r : ℝ} (hr : 0 < r) (hb : b ≠ 0)
    (h : quad a = r • quad b) : ∃ μ : ℝ, μ ^ 2 = r ∧ a = (μ : ℂ) • b := by
  have hq : ∀ i j, a i * a j = (r : ℂ) * (b i * b j) := fun i j => by
    simpa [quad, Complex.real_smul] using congrFun (congrFun h i) j
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hb
  have hs : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    rw [← ofReal_pow, Real.sq_sqrt hr.le]
  have hkk : (a k - (Real.sqrt r : ℝ) * b k) * (a k + (Real.sqrt r : ℝ) * b k) = 0 := by
    linear_combination hq k k - b k ^ 2 * hs
  obtain ⟨μ, hμ, hak⟩ : ∃ μ : ℝ, μ ^ 2 = r ∧ a k = μ * b k := by
    rcases mul_eq_zero.1 hkk with h | h
    · exact ⟨_, Real.sq_sqrt hr.le, sub_eq_zero.1 h⟩
    · exact ⟨-Real.sqrt r, by rw [neg_sq, Real.sq_sqrt hr.le], by
        push_cast; linear_combination h⟩
  refine ⟨μ, hμ, funext fun i => mul_right_cancel₀ (show (μ : ℂ) * b k ≠ 0 from mul_ne_zero
    (ofReal_ne_zero.2 fun h0 => by simp [h0] at hμ; linarith) hk) ?_⟩
  have hμ' : (μ : ℂ) ^ 2 = r := mod_cast hμ
  rw [Pi.smul_apply, smul_eq_mul, ← hak]
  linear_combination hq i k - (μ : ℂ) * b i * hak - b i * b k * hμ'

/-- A lift of frames given by vectors along a preconnected space returns with a factor whose
square is the sign with which the vectors return. -/
theorem sq_eq_of_lift {Y : Type*} [TopologicalSpace Y] [PreconnectedSpace Y] (F : C(Y, Spinor))
    (v T : C(Y, E3)) (hind : ∀ y, LinearIndependent ℝ ![v y, T y])
    (hF : ∀ y, (F y).frame = frameArray (v y) (T y)) {y₀ y₁ : Y} {σ : ℝ} (hσ : σ ^ 2 = 1)
    (hv : v y₁ = v y₀) (hT : T y₁ = σ • T y₀) {g : rootsOfUnity 4 ℂ} (hg : F y₁ = g • F y₀) :
    (((g : ℂˣ) : ℂ)) ^ 2 = σ := by
  have hpos : ∀ y, 0 < vecSq (normalNull (v y) (T y)) := fun y =>
    vecSq_pos (normalNull_ne_zero (hind y))
  have hμ : ∀ y, ∃ μ : ℝ, μ ^ 2 = 2 * (vecSq (normalNull (v y) (T y)))⁻¹ ∧
      nullVector (F y).1 = (μ : ℂ) • normalNull (v y) (T y) := fun y => by
    refine exists_eq_real_smul (by positivity [hpos y]) (normalNull_ne_zero (hind y)) ?_
    have := congrArg ((2 : ℝ) • ·) (hF y)
    simp only [Spinor.frame, frameArray, smul_smul] at this
    rwa [mul_inv_cancel₀ two_ne_zero, one_smul] at this
  choose μ hμ2 hμz using hμ
  let Φ : Y → ℝ := fun y =>
    (∑ i, nullVector (F y).1 i * (starRingEnd ℂ) (normalNull (v y) (T y) i)).re
  have hΦ : ∀ y, Φ y = μ y * vecSq (normalNull (v y) (T y)) := fun y => by
    simp [Φ, hμz y, Fin.sum_univ_three, vecSq, normSq_apply]
    ring
  have hF1 : Continuous fun y => (F y).1 := continuous_subtype_val.comp F.continuous
  have hcn : ∀ i, Continuous fun y => nullVector (F y).1 i := fun i => by
    fin_cases i <;> simp [nullVector] <;> fun_prop
  have hΦc : Continuous Φ := by
    simp only [Φ, Fin.sum_univ_three, normalNull]
    fun_prop
  have hΦ0 : ∀ y, Φ y ≠ 0 := fun y => by
    rw [hΦ]
    refine mul_ne_zero (fun h => ?_) (hpos y).ne'
    have := hμ2 y
    rw [h] at this
    have := hpos y
    simp at *
    linarith
  have hsame : 0 < Φ y₀ * Φ y₁ := by
    rcases lt_or_gt_of_ne (mul_ne_zero (hΦ0 y₀) (hΦ0 y₁)) with h | h
    · exfalso
      obtain ⟨y, hy⟩ : (0 : ℝ) ∈ range Φ := by
        rcases mul_neg_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact intermediate_value_univ y₁ y₀ hΦc ⟨h2.le, h1.le⟩
        · exact intermediate_value_univ y₀ y₁ hΦc ⟨h1.le, h2.le⟩
      exact hΦ0 y hy
    · exact h
  have hzT : normalNull (v y₁) (T y₁) = (σ : ℂ) • normalNull (v y₀) (T y₀) := by
    rw [hv, hT]
    simpa using normalNull_add_smul (v y₀) (T y₀) σ 0
  have hsq : vecSq (normalNull (v y₁) (T y₁)) = vecSq (normalNull (v y₀) (T y₀)) := by
    rw [hzT, vecSq_smul, normSq_ofReal, ← pow_two, hσ, one_mul]
  have hμe : μ y₁ = μ y₀ := by
    have h2 : μ y₁ ^ 2 = μ y₀ ^ 2 := by rw [hμ2, hμ2, hsq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact h
    · exfalso
      rw [hΦ, hΦ, hsq, h] at hsame
      nlinarith [sq_nonneg (μ y₀ * vecSq (normalNull (v y₀) (T y₀)))]
  obtain ⟨k, hk⟩ := Function.ne_iff.1 (Spinor.nullVector_ne_zero (F y₀))
  have e := Spinor.nullVector_smul g (F y₀) k
  rw [← hg, hμz y₁, hμe, hzT, smul_smul, mul_comm, ← smul_smul, ← hμz y₀] at e
  exact mul_right_cancel₀ hk (by simpa using e.symm)

end Canon.Skein.FrameParity

end
