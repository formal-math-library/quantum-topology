import Canon.Other.Proofs.Lemmas.Subfactor.PathModel.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# The Markov functional of the path model

On the walks of length `n` the Markov functional is `X ↦ ∑ j, μ j / δ ^ n * tr (X j)`. It is
compatible with the inclusions, tracial, positive, faithful and has the Markov property.

## Main results

* `Canon.PathModel.state_up`, `Canon.PathModel.state_mul_comm`,
  `Canon.PathModel.state_star_mul_self_nonneg`, `Canon.PathModel.state_up_mul_proj`.
* `Canon.PathModel.isAdmissible_of_two_le`, `Canon.PathModel.isAdmissible_two_mul_cos`.
-/

open Matrix
open scoped ComplexOrder

namespace Canon.PathModel

variable {δ : ℝ}

theorem Walk.le_length : ∀ {n : ℕ} {j : Vertex δ}, Walk n j → j.1 ≤ n
  | 0, _, ⟨_, h⟩ => h.le
  | n + 1, j, ⟨i, w⟩ => by
      have := Walk.le_length w
      rcases i.2 with h | h <;> omega

/-- The vertices that a walk of length `n` can reach. -/
abbrev Reach (δ : ℝ) (n : ℕ) : Type := {j : Vertex δ // j.1 ≤ n}

instance (n : ℕ) : Finite (Reach δ n) :=
  Finite.of_injective (fun j : Reach δ n => (⟨j.1.1, by omega⟩ : Fin (n + 1))) fun _ _ h =>
    Subtype.ext (Subtype.ext (congrArg Fin.val h))

noncomputable instance (n : ℕ) : Fintype (Reach δ n) := Fintype.ofFinite _

/-- The Markov functional on the walks of length `n`. -/
noncomputable def state (n : ℕ) : Level δ n →ₗ[ℂ] ℂ where
  toFun X := ∑ j : Reach δ n, ((j.1.weight / δ ^ n : ℝ) : ℂ) * (X j.1).trace
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_left_comm]

theorem state_apply (n : ℕ) (X : Level δ n) :
    state n X = ∑ j : Reach δ n, ((j.1.weight / δ ^ n : ℝ) : ℂ) * (X j.1).trace := rfl

theorem trace_eq_zero_of_lt {n : ℕ} {j : Vertex δ} (h : n < j.1) (X : Level δ n) :
    (X j).trace = 0 :=
  have : IsEmpty (Walk n j) := ⟨fun w => absurd w.le_length (by omega)⟩
  Finset.sum_eq_zero fun w _ => isEmptyElim w

theorem state_mul_comm (n : ℕ) (X Y : Level δ n) : state n (X * Y) = state n (Y * X) := by
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Pi.mul_apply, Pi.mul_apply, Matrix.trace_mul_comm]

theorem trace_up {n : ℕ} (X : Level δ n) (j : Vertex δ) :
    (up X j).trace = ∑ i : Step j, (X i.1).trace :=
  Matrix.trace_blockDiagonal' fun i : Step j => X i.1

/-- Summing over the steps into the vertices reachable in `n + 1` steps, by their first vertex. -/
theorem sum_reach_step {β : Type*} [AddCommMonoid β] (n : ℕ)
    (f : Vertex δ → Vertex δ → β) (hf : ∀ j i : Vertex δ, n < i.1 → f j i = 0) :
    ∑ j : Reach δ (n + 1), ∑ i : Step j.1, f j.1 i.1 =
      ∑ i : Reach δ n, ∑ j : Step i.1, f j.1 i.1 := by
  classical
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij_ne_zero
    (fun p _ hp => ⟨⟨p.2.1, not_lt.1 fun h => hp (hf _ _ h)⟩, ⟨p.1.1, p.2.2.symm⟩⟩)
    (fun _ _ _ => Finset.mem_univ _) ?_ ?_ fun _ _ _ => rfl
  · rintro ⟨j, i⟩ _ _ ⟨j', i'⟩ _ _ h
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 h
    have hi : i.1 = i'.1 := congrArg Subtype.val h1
    have hj : j.1 = j'.1 := by
      have key : ∀ {a b : Reach δ n} {x : Step a.1} {y : Step b.1}, a = b → HEq x y → x.1 = y.1 :=
        fun h e => by subst h; rw [eq_of_heq e]
      exact key h1 h2
    obtain rfl := Subtype.ext hj
    obtain rfl := Subtype.ext hi
    rfl
  · rintro ⟨i, j⟩ _ hb
    exact ⟨⟨⟨j.1, by rcases j.2 with h | h <;> omega⟩, ⟨i.1, j.2.symm⟩⟩, Finset.mem_univ _, hb, rfl⟩

/-- The Markov functional is compatible with the inclusions. -/
theorem state_up (hδ : IsAdmissible δ) (n : ℕ) (X : Level δ n) :
    state (n + 1) (up X) = state n X := by
  refine (Finset.sum_congr rfl fun j _ =>
    (congrArg _ (trace_up X j.1)).trans (Finset.mul_sum _ _ _)).trans ?_
  rw [sum_reach_step n (fun j i => ((j.weight / δ ^ (n + 1) : ℝ) : ℂ) * (X i).trace)
    fun j i h => by rw [trace_eq_zero_of_lt h, mul_zero]]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, sum_step_weight hδ i.1]
  congr 2
  rw [pow_succ']
  field_simp [hδ.pos.ne']

theorem state_one (hδ : IsAdmissible δ) : ∀ n, state n (1 : Level δ n) = 1
  | 0 => by
      have h0 : ∀ i ≤ 0, 0 < weight δ i := fun i hi => by
        interval_cases i; simp [weight]
      have hu : (Finset.univ : Finset (Reach δ 0)) = {⟨⟨0, h0⟩, le_rfl⟩} := by
        ext ⟨⟨i, hi⟩, h⟩
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Subtype.ext (Nat.le_zero.1 h))
      rw [state_apply, hu, Finset.sum_singleton]
      have : Unique (Walk 0 (⟨0, h0⟩ : Vertex δ)) :=
        ⟨⟨⟨(), rfl⟩⟩, fun w => Subtype.ext rfl⟩
      simp [Matrix.trace, Vertex.weight, weight]
  | n + 1 => by
      have : up (1 : Level δ n) = 1 := funext fun j => up_one n j
      exact (congrArg (state (n + 1)) this).symm.trans ((state_up hδ n 1).trans (state_one hδ n))

theorem state_star_mul_self_nonneg (hδ : IsAdmissible δ) (n : ℕ) (X : Level δ n) :
    0 ≤ state n (star X * X) := by
  rw [state_apply]
  refine Finset.sum_nonneg fun j _ => mul_nonneg ?_ ?_
  · exact_mod_cast (div_nonneg j.1.weight_pos.le (pow_nonneg hδ.pos.le n))
  · exact (Matrix.posSemidef_conjTranspose_mul_self (X j.1)).trace_nonneg

/-- The Markov property: the Jones projection on the last two steps is independent of what
happened before its second step, with expectation `δ⁻²`. -/
theorem state_up_mul_proj (hδ : IsAdmissible δ) (k : ℕ) (X : Level δ (k + 1)) :
    state (k + 2) (up X * proj k) = (((δ ^ 2)⁻¹ : ℝ) : ℂ) * state (k + 1) X := by
  have key : ∀ j : Vertex δ, (up X j * proj k j).trace = ∑ w : Walk k j, ∑ i : Step j,
      ((i.1.weight / (δ * j.weight) : ℝ) : ℂ) * X i.1 ⟨⟨j, i.2.symm⟩, w⟩ ⟨⟨j, i.2.symm⟩, w⟩ := by
    intro j
    rw [proj, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [Matrix.diag_apply, conjTranspose_excursion_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_apply]
    simp_rw [mul_comm (up X j _ _)]
    rw [sum_excursion_mul (fun u => up X j (back i w) u) w, Finset.sum_eq_single i
      (fun i' _ h => by rw [back, back, up_apply_ne _ h.symm, mul_zero]) (by simp), back,
      up_apply_same, ← mul_assoc, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg i.1.weight_pos.le (mul_pos hδ.pos j.weight_pos).le)]
  have htr : ∀ i : Vertex δ, (X i).trace =
      ∑ j : Step i, ∑ w : Walk k j.1, X i ⟨j, w⟩ ⟨j, w⟩ := fun i =>
    Fintype.sum_sigma fun u : Σ j : Step i, Walk k j.1 => X i u u
  set g : Vertex δ → Vertex δ → ℂ := fun j i => ((j.weight / δ ^ (k + 2) : ℝ) : ℂ) *
    if h : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 then ∑ w : Walk k j,
      ((i.weight / (δ * j.weight) : ℝ) : ℂ) * X i ⟨⟨j, h.symm⟩, w⟩ ⟨⟨j, h.symm⟩, w⟩ else 0
    with hg
  have hL : state (k + 2) (up X * proj k) = ∑ j : Reach δ (k + 2), ∑ i : Step j.1, g j.1 i.1 := by
    rw [state_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Pi.mul_apply, key, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hg, dif_pos i.2]
  rw [hL, sum_reach_step (k + 1) g fun j i h => ?_, state_apply, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [htr, ← mul_assoc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [hg, dif_pos j.2.symm]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 2
    have := j.1.weight_pos.ne'
    have := hδ.pos.ne'
    field_simp
    ring
  · have : IsEmpty (Walk k j) ∨ ¬(i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) := by
      by_cases hh : i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
      · exact Or.inl ⟨fun w => by have := w.le_length; omega⟩
      · exact Or.inr hh
    rw [hg]
    rcases this with h' | h'
    · simp
    · simp [h']

theorem isAdmissible_of_two_le (h : 2 ≤ δ) : IsAdmissible δ := by
  have key : ∀ j, 0 < weight δ j ∧ weight δ j ≤ weight δ (j + 1) := by
    intro j
    induction j with
    | zero => simp [weight]; linarith
    | succ j ih =>
      refine ⟨ih.1.trans_le ih.2, ?_⟩
      have : weight δ (j + 2) = δ * weight δ (j + 1) - weight δ j := rfl
      nlinarith [ih.1.trans_le ih.2]
  exact ⟨by linarith, fun j _ => (key (j + 1)).1.le⟩

open Real in
theorem weight_mul_sin (θ : ℝ) : ∀ n, weight (2 * cos θ) n * sin θ = sin ((n + 1 : ℕ) * θ)
  | 0 => by simp [weight]
  | 1 => by simp [weight, sin_two_mul]; ring
  | n + 2 => by
      have h1 := weight_mul_sin θ (n + 1)
      have h0 := weight_mul_sin θ n
      have ha := sin_add ((n + 1 + 1 : ℕ) * θ) θ
      have hs := sin_sub ((n + 1 + 1 : ℕ) * θ) θ
      rw [show weight (2 * cos θ) (n + 2) =
        2 * cos θ * weight (2 * cos θ) (n + 1) - weight (2 * cos θ) n from rfl, sub_mul, h0,
        mul_assoc, h1]
      push_cast at ha hs ⊢
      ring_nf at ha hs ⊢
      linarith

open Real in
/-- The parameters `2 cos (π / m)`, `m ≥ 3`, are admissible. -/
theorem isAdmissible_two_mul_cos {m : ℕ} (hm : 3 ≤ m) : IsAdmissible (2 * cos (π / m)) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hθ : 0 < π / m := by positivity
  have hθ2 : π / m < π / 2 := div_lt_div_of_pos_left pi_pos two_pos (by exact_mod_cast hm)
  have hsin : 0 < sin (π / m) := sin_pos_of_pos_of_lt_pi hθ (by linarith [pi_pos])
  refine ⟨mul_pos two_pos (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hθ2⟩), fun j hj => ?_⟩
  have hjm : j + 2 ≤ m := by
    by_contra hcon
    have h := hj (m - 1) (by omega)
    have := weight_mul_sin (π / m) (m - 1)
    rw [show m - 1 + 1 = m by omega, show (m : ℝ) * (π / m) = π by field_simp, sin_pi] at this
    nlinarith
  refine nonneg_of_mul_nonneg_left ?_ hsin
  rw [weight_mul_sin]
  refine sin_nonneg_of_nonneg_of_le_pi (by positivity) ?_
  rw [← le_div_iff₀ hθ, show π / (π / m) = m by field_simp]
  exact_mod_cast hjm

end Canon.PathModel
