import Canon.Lemmas.Bordism.Higher.IntSimplex
import Canon.Lemmas.Tangle.Higher.AffineFamily

/-!
# Progress through a chain of stages

A straightening runs through five stages, each starting when the one before is over.  At every
parameter its progress is a number in the unit interval for each stage.  The values at the vertices
of the simplex give a progress within one stage, so a family which follows progresses naturally
gives a chain of homotopies.  Intervals move to others by a weight.

## Main definitions

* `TangleGeneral.Higher.Progress l`: smooth progresses over the extended simplex.
* `TangleGeneral.Higher.Progress.stage`, `upTo`: within one stage, and at the start of one.
* `TangleGeneral.Higher.blendIntervals`: intervals moved to others.

## Main results

* `TangleGeneral.Higher.Progress.stage_zero`, `stage_one`, `stage_spatial`: the chain.
-/

open HigherBord
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher

variable {l m : ℕ}

/-- **A progress**: for each of the five stages a number in the unit interval, smooth in the
parameter, zero unless the earlier stages are over. -/
structure Progress (l : ℕ) where
  /-- The progress of each stage. -/
  step : Fin 5 → ExtSimplex l → ℝ
  /-- It is smooth. -/
  smooth : ∀ i, ExtSimplex.IsSmooth (step i)
  /-- It lies in the unit interval. -/
  mem_Icc : ∀ i s, step i s ∈ Set.Icc (0 : ℝ) 1
  /-- A stage starts when the earlier ones are over. -/
  chain : ∀ i j s, i < j → step i s ≠ 1 → step j s = 0

namespace Progress

/-- The pullback of a progress. -/
def spatial (f : Fin (m + 1) → Fin (l + 1)) (ξ : Progress l) : Progress m where
  step i s := ξ.step i (ExtSimplex.map f s)
  smooth i := (ξ.smooth i).comp_map f
  mem_Icc i _ := ξ.mem_Icc i _
  chain i j _ := ξ.chain i j _

/-- A stage which has started follows finished ones. -/
theorem eq_one_of_ne_zero (ξ : Progress l) {i j : Fin 5} {s : ExtSimplex l} (hij : i < j)
    (h : ξ.step j s ≠ 0) : ξ.step i s = 1 :=
  by_contra fun hne ↦ h (ξ.chain i j s hij hne)

/-- Near a parameter at which a stage is not over the later ones have not started. -/
theorem isOpen_ne_one (ξ : Progress l) (i : Fin 5) : IsOpen {s | ξ.step i s ≠ 1} :=
  isOpen_ne_fun (ExtSimplex.IsSmooth.continuous (ξ.smooth i)) continuous_const

/-- The start of a stage: the earlier ones are over, the others have not started. -/
def upTo (l i : ℕ) : Progress l where
  step j _ := if (j : ℕ) < i then 1 else 0
  smooth _ := ExtSimplex.isSmooth_const _
  mem_Icc j _ := by split_ifs <;> norm_num
  chain j j' _ hjj' h := by
    have hlt : (j : ℕ) < j' := hjj'
    split_ifs at h with hj
    · exact absurd rfl h
    · exact if_neg fun h' ↦ hj (hlt.trans h')

/-- **The progress within a stage** with given values at the vertices. -/
def stage (i : ℕ) (c : Fin (l + 1) → ℝ) : Progress l where
  step j s := if (j : ℕ) < i then 1 else
    if (j : ℕ) = i then Real.smoothTransition (ExtSimplex.affine c s) else 0
  smooth j := by
    split_ifs
    exacts [ExtSimplex.isSmooth_const _,
      (ExtSimplex.isSmooth_affine c).comp_contDiff Real.smoothTransition.contDiff,
      ExtSimplex.isSmooth_const _]
  mem_Icc j s := by
    split_ifs
    exacts [by norm_num, ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
      by norm_num]
  chain j j' _ hjj' h := by
    have hlt : (j : ℕ) < j' := hjj'
    split_ifs at h with h₁ h₂
    · exact absurd rfl h
    · rw [if_neg (by omega), if_neg (by omega)]
    · rw [if_neg (by omega), if_neg (by omega)]

/-- Two progresses with the same steps are equal. -/
@[ext]
theorem ext {ξ ξ' : Progress l} (h : ∀ i s, ξ.step i s = ξ'.step i s) : ξ = ξ' := by
  obtain ⟨a, _, _, _⟩ := ξ
  obtain ⟨b, _, _, _⟩ := ξ'
  obtain rfl : a = b := funext fun i ↦ funext (h i)
  rfl

/-- **A stage begins at its start.** -/
theorem stage_zero (i : ℕ) : stage (l := l) i (fun _ ↦ 0) = upTo l i := by
  refine ext fun j s ↦ ?_
  simp [stage, upTo, ExtSimplex.affine_zero]

/-- **It ends at the start of the next one.** -/
theorem stage_one (i : ℕ) : stage (l := l) i (fun _ ↦ 1) = upTo l (i + 1) := by
  refine ext fun j s ↦ ?_
  simp only [stage, upTo, ExtSimplex.affine_one, Real.smoothTransition.one]
  split_ifs <;> first | rfl | omega

/-- **The progress within a stage commutes with maps of vertices.** -/
theorem stage_spatial (i : ℕ) (f : Fin (m + 1) → Fin (l + 1)) (c : Fin (l + 1) → ℝ) :
    (stage i c).spatial f = stage i (c ∘ f) := by
  refine ext fun j s ↦ ?_
  simp [stage, spatial, ExtSimplex.affine_map]

end Progress

/-- **Intervals moved to others** by a weight in the unit interval. -/
def blendIntervals {K : ℕ} (θ : ExtSimplex l → ℝ) (hθ : ExtSimplex.IsSmooth θ)
    (h01 : ∀ s, θ s ∈ Set.Icc (0 : ℝ) 1) (I J : IntSimplex K l) : IntSimplex K l where
  a j s := (1 - θ s) * I.a j s + θ s * J.a j s
  b j s := (1 - θ s) * I.b j s + θ s * J.b j s
  smooth_a j := (((ExtSimplex.isSmooth_const 1).sub hθ).mul (I.smooth_a j)).add
    (hθ.mul (J.smooth_a j))
  smooth_b j := (((ExtSimplex.isSmooth_const 1).sub hθ).mul (I.smooth_b j)).add
    (hθ.mul (J.smooth_b j))
  lt j s := by
    have hI := I.lt j s
    have hJ := J.lt j s
    rcases (h01 s).1.eq_or_lt with h | h
    · rw [← h]
      linarith
    · have e₁ := mul_le_mul_of_nonneg_left hI.le (sub_nonneg.2 (h01 s).2)
      have e₂ := mul_lt_mul_of_pos_left hJ h
      linarith
  a_mono i j h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.a_mono i j h s) (sub_nonneg.2 (h01 s).2))
    (mul_le_mul_of_nonneg_left (J.a_mono i j h s) (h01 s).1)
  b_mono i j h s := add_le_add
    (mul_le_mul_of_nonneg_left (I.b_mono i j h s) (sub_nonneg.2 (h01 s).2))
    (mul_le_mul_of_nonneg_left (J.b_mono i j h s) (h01 s).1)

end TangleGeneral.Higher
