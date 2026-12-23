import Canon.Topology.Knot.ColoredJones.SlTwoRMatrix.BraidGroupRep.Claims
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases


noncomputable section

namespace BraidWordCoordinates

open scoped TensorProduct

open QuantumSlTwo

variable {K : Type*} [Field K]

theorem matrixCoord_fin {m : ℕ} {c c' : Fin m → ℕ}
    (A : TensorRep K c →ₗ[K] TensorRep K c') (a : ∀ j, Fin (c j)) (b : ∀ j, Fin (c' j)) :
    matrixCoord K A (fun j => a j) (fun j => b j) =
      LinearMap.toMatrix (tensorBasis K c) (tensorBasis K c') A b a := by
  rw [matrixCoord, dif_pos ⟨fun j => (a j).isLt, fun j => (b j).isLt⟩]

theorem matrixCoord_of_not_src {m : ℕ} {c c' : Fin m → ℕ}
    (A : TensorRep K c →ₗ[K] TensorRep K c') {a : Fin m → ℕ} (ha : ¬ ∀ j, a j < c j)
    (b : Fin m → ℕ) : matrixCoord K A a b = 0 := by
  rw [matrixCoord, dif_neg fun h => ha h.1]

theorem matrixCoord_of_not_tgt {m : ℕ} {c c' : Fin m → ℕ}
    (A : TensorRep K c →ₗ[K] TensorRep K c') (a : Fin m → ℕ) {b : Fin m → ℕ}
    (hb : ¬ ∀ j, b j < c' j) : matrixCoord K A a b = 0 := by
  rw [matrixCoord, dif_neg fun h => hb h.2]

theorem matrixCoord_id {m : ℕ} {c : Fin m → ℕ} (a b : Fin m → ℕ) :
    matrixCoord K (LinearMap.id : TensorRep K c →ₗ[K] TensorRep K c) a b =
      if (∀ j, a j < c j) ∧ a = b then 1 else 0 := by
  by_cases h : (∀ j, a j < c j) ∧ ∀ j, b j < c j
  · rw [matrixCoord, dif_pos h, LinearMap.toMatrix_id, Matrix.one_apply]
    have hiff : ((fun j => (⟨b j, h.2 j⟩ : Fin (c j))) = fun j => ⟨a j, h.1 j⟩) ↔
        ((∀ j, a j < c j) ∧ a = b) := by
      constructor
      · intro e
        exact ⟨h.1, funext fun j => (congrArg Fin.val (congrFun e j)).symm⟩
      · rintro ⟨-, rfl⟩
        rfl
    exact if_congr hiff rfl rfl
  · rw [matrixCoord, dif_neg h, if_neg]
    rintro ⟨ha, rfl⟩
    exact h ⟨ha, ha⟩

theorem matrixCoord_comp {m : ℕ} {c c' c'' : Fin m → ℕ}
    (B : TensorRep K c' →ₗ[K] TensorRep K c'') (A : TensorRep K c →ₗ[K] TensorRep K c')
    (a b : Fin m → ℕ) :
    matrixCoord K (B ∘ₗ A) a b =
      ∑ x : (∀ j, Fin (c' j)), matrixCoord K B (fun j => x j) b *
        matrixCoord K A a (fun j => x j) := by
  by_cases h : (∀ j, a j < c j) ∧ ∀ j, b j < c'' j
  · rw [matrixCoord, dif_pos h, LinearMap.toMatrix_comp _ (tensorBasis K c'), Matrix.mul_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [matrixCoord_fin B x (fun j => ⟨b j, h.2 j⟩), matrixCoord_fin A (fun j => ⟨a j, h.1 j⟩) x]
  · rw [matrixCoord, dif_neg h]
    symm
    refine Finset.sum_eq_zero fun x _ => ?_
    by_cases ha : ∀ j, a j < c j
    · have hb : ¬ ∀ j, b j < c'' j := fun hb => h ⟨ha, hb⟩
      rw [matrixCoord_of_not_tgt B _ hb, zero_mul]
    · rw [matrixCoord_of_not_src A ha, mul_zero]

theorem ext_of_matrixCoord {m : ℕ} {c c' : Fin m → ℕ}
    {A B : TensorRep K c →ₗ[K] TensorRep K c'} (h : matrixCoord K A = matrixCoord K B) :
    A = B := by
  apply (LinearMap.toMatrix (tensorBasis K c) (tensorBasis K c')).injective
  ext b a
  rw [← matrixCoord_fin A a b, ← matrixCoord_fin B a b, h]

theorem heq_of_matrixCoord {m : ℕ} {c c' c'' : Fin m → ℕ} (hc : c' = c'')
    {A : TensorRep K c →ₗ[K] TensorRep K c'} {B : TensorRep K c →ₗ[K] TensorRep K c''}
    (h : matrixCoord K A = matrixCoord K B) : A ≍ B := by
  subst hc
  exact heq_of_eq (ext_of_matrixCoord h)

theorem matrixCoord_congr_heq {m : ℕ} {c c' c'' : Fin m → ℕ} (hc : c' = c'')
    {A : TensorRep K c →ₗ[K] TensorRep K c'} {B : TensorRep K c →ₗ[K] TensorRep K c''}
    (h : A ≍ B) : matrixCoord K A = matrixCoord K B := by
  subst hc
  rw [eq_of_heq h]

theorem matrixCoord_braidGenerator {m : ℕ} (c : Fin m → ℕ) (i : Fin (m - 1)) (ε : Bool)
    (a b : Fin m → ℕ) :
    matrixCoord (RatFunc ℚ) (braidGenerator c i ε) a b =
      if (∀ j, a j < c j) ∧ (∀ j, b j < (c ∘ strandSwap i) j) then
        (if ∀ j : Fin m, j ≠ ⟨i, by have := i.isLt; omega⟩ →
            j ≠ ⟨i + 1, by have := i.isLt; omega⟩ → b j = a j then
          braidingCoeff ε (c ⟨i, by have := i.isLt; omega⟩) (c ⟨i + 1, by have := i.isLt; omega⟩)
            (a ⟨i, by have := i.isLt; omega⟩) (a ⟨i + 1, by have := i.isLt; omega⟩)
            (b ⟨i, by have := i.isLt; omega⟩) (b ⟨i + 1, by have := i.isLt; omega⟩)
        else 0)
      else 0 := by
  by_cases h : (∀ j, a j < c j) ∧ ∀ j, b j < (c ∘ strandSwap i) j
  · rw [matrixCoord, dif_pos h, if_pos h, braidGenerator, LinearMap.toMatrix_toLin,
      Matrix.of_apply]
  · rw [matrixCoord, dif_neg h, if_neg h]

theorem braidWordColoring_append {m : ℕ} (c : Fin m → ℕ) (u v : List (Fin (m - 1) × Bool)) :
    braidWordColoring c (u ++ v) = braidWordColoring (braidWordColoring c v) u := by
  induction u with
  | nil => rfl
  | cons l u ih =>
    change braidWordColoring c (u ++ v) ∘ strandSwap l.1 =
      braidWordColoring (braidWordColoring c v) u ∘ strandSwap l.1
    rw [ih]

theorem braidGenerator_comp_heq {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (i : Fin (m - 1)) (ε : Bool)
    (hc : c₁ = c₂) {A₁ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁}
    {A₂ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂} (h : A₁ ≍ A₂) :
    braidGenerator c₁ i ε ∘ₗ A₁ ≍ braidGenerator c₂ i ε ∘ₗ A₂ := by
  subst hc
  rw [eq_of_heq h]

theorem braidWordRep_append_heq {m : ℕ} (c : Fin m → ℕ) (u v : List (Fin (m - 1) × Bool)) :
    braidWordRep c (u ++ v) ≍ braidWordRep (braidWordColoring c v) u ∘ₗ braidWordRep c v := by
  induction u with
  | nil => exact heq_of_eq (LinearMap.id_comp _).symm
  | cons l u ih =>
    change braidGenerator (braidWordColoring c (u ++ v)) l.1 l.2 ∘ₗ braidWordRep c (u ++ v) ≍
      (braidGenerator (braidWordColoring (braidWordColoring c v) u) l.1 l.2 ∘ₗ
        braidWordRep (braidWordColoring c v) u) ∘ₗ braidWordRep c v
    rw [LinearMap.comp_assoc]
    exact braidGenerator_comp_heq l.1 l.2 (braidWordColoring_append c u v) ih

theorem matrixCoord_braidWordRep_append {m : ℕ} (c : Fin m → ℕ)
    (u v : List (Fin (m - 1) × Bool)) :
    matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ v)) =
      matrixCoord (RatFunc ℚ) (braidWordRep (braidWordColoring c v) u ∘ₗ braidWordRep c v) :=
  matrixCoord_congr_heq (braidWordColoring_append c u v) (braidWordRep_append_heq c u v)

theorem matrixCoord_braidWordRep_append_sum {m : ℕ} (c : Fin m → ℕ)
    (u v : List (Fin (m - 1) × Bool)) (a b : Fin m → ℕ) :
    matrixCoord (RatFunc ℚ) (braidWordRep c (u ++ v)) a b =
      ∑ x : (∀ j, Fin (braidWordColoring c v j)),
        matrixCoord (RatFunc ℚ) (braidWordRep (braidWordColoring c v) u) (fun j => x j) b *
          matrixCoord (RatFunc ℚ) (braidWordRep c v) a (fun j => x j) := by
  rw [matrixCoord_braidWordRep_append, matrixCoord_comp]

end BraidWordCoordinates


noncomputable section

namespace BraidWordCoord

open scoped TensorProduct

open QuantumSlTwo SlTwoBraidRep BraidWordCoordinates

def lowestCoord {m : ℕ} (c : Fin m → ℕ) : Fin m → ℕ := fun j => c j - 1

def SendsLowest {m : ℕ} {c c' : Fin m → ℕ}
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c') : Prop :=
  ∀ b, matrixCoord (RatFunc ℚ) A (lowestCoord c) b ≠ 0 ↔ b = lowestCoord c'

theorem sendsLowest_id {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, 0 < c j) :
    SendsLowest (LinearMap.id : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] _) := by
  intro b
  have hr : ∀ j, lowestCoord c j < c j := fun j => by
    have := hc j
    simp only [lowestCoord]
    omega
  rw [matrixCoord_id]
  constructor
  · intro h
    by_contra hb
    exact h (if_neg fun h' => hb h'.2.symm)
  · rintro rfl
    rw [if_pos ⟨hr, rfl⟩]
    exact one_ne_zero

theorem SendsLowest.comp {m : ℕ} {c c' c'' : Fin m → ℕ} (hc' : ∀ j, 0 < c' j)
    {B : TensorRep (RatFunc ℚ) c' →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c''}
    {A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c'}
    (hB : SendsLowest B) (hA : SendsLowest A) : SendsLowest (B ∘ₗ A) := by
  intro b
  let x₀ : ∀ j, Fin (c' j) := fun j => ⟨c' j - 1, by have := hc' j; omega⟩
  have hx₀ : (fun j => (x₀ j : ℕ)) = lowestCoord c' := rfl
  rw [matrixCoord_comp, Finset.sum_eq_single x₀]
  · rw [hx₀, mul_ne_zero_iff, hB b]
    exact and_iff_left ((hA _).2 rfl)
  · intro x _ hx
    have hA0 : matrixCoord (RatFunc ℚ) A (lowestCoord c) (fun j => (x j : ℕ)) = 0 := by
      by_contra h
      refine hx (funext fun j => Fin.ext ?_)
      exact congrFun ((hA _).1 h) j
    rw [hA0, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ x₀) h

theorem braidingCoeff_lowest_ne_zero (ε : Bool) (n₁ n₂ : ℕ) :
    braidingCoeff ε n₁ n₂ (n₁ - 1) (n₂ - 1) (n₂ - 1) (n₁ - 1) ≠ 0 := by
  rw [braidingCoeff, if_pos (Nat.add_comm _ _)]
  cases ε
  · simp only [fMinus, qBinom, qFalling, sub_self, le_refl, if_true, Int.toNat_zero,
      Finset.range_zero, Finset.prod_empty, div_one, mul_one, mul_zero, add_zero]
    exact zpow_ne_zero _ RatFunc.X_ne_zero
  · simp only [fPlus, qBinom, qFalling, sub_self, le_refl, if_true, Int.toNat_zero,
      Finset.range_zero, Finset.prod_empty, div_one, mul_one, add_zero, zpow_zero, one_mul]
    exact zpow_ne_zero _ RatFunc.X_ne_zero

theorem sendsLowest_braidGenerator {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, 0 < c j)
    (i : Fin (m - 1)) (ε : Bool) : SendsLowest (braidGenerator c i ε) := by
  intro b
  have hil : (i : ℕ) < m := by have := i.isLt; omega
  have hir : (i : ℕ) + 1 < m := by have := i.isLt; omega
  have hsl : strandSwap i ⟨i, hil⟩ = ⟨i + 1, hir⟩ := Equiv.swap_apply_left _ _
  have hsr : strandSwap i ⟨i + 1, hir⟩ = ⟨i, hil⟩ := Equiv.swap_apply_right _ _
  have hso : ∀ j : Fin m, j ≠ ⟨i, hil⟩ → j ≠ ⟨i + 1, hir⟩ → strandSwap i j = j :=
    fun j h₁ h₂ => Equiv.swap_apply_of_ne_of_ne h₁ h₂
  have hcl := hc ⟨i, hil⟩
  have hcr := hc ⟨i + 1, hir⟩
  rw [matrixCoord_braidGenerator]
  constructor
  · intro h
    split_ifs at h with h₁ h₂
    · have hsum : lowestCoord c ⟨i, hil⟩ + lowestCoord c ⟨i + 1, hir⟩ =
          b ⟨i, hil⟩ + b ⟨i + 1, hir⟩ := by
        by_contra hne
        exact h (by rw [braidingCoeff, if_neg hne])
      simp only [lowestCoord] at hsum
      have hbl := h₁.2 ⟨i, hil⟩
      have hbr := h₁.2 ⟨i + 1, hir⟩
      simp only [Function.comp_apply, hsl, hsr] at hbl hbr
      funext j
      simp only [lowestCoord, Function.comp_apply]
      by_cases hjl : j = ⟨i, hil⟩
      · subst hjl
        rw [hsl]
        omega
      by_cases hjr : j = ⟨i + 1, hir⟩
      · subst hjr
        rw [hsr]
        omega
      rw [hso j hjl hjr, h₂ j hjl hjr]
      rfl
    · exact absurd rfl h
    · exact absurd rfl h
  · rintro rfl
    have hr : ∀ j, lowestCoord c j < c j := fun j => by
      have := hc j
      simp only [lowestCoord]
      omega
    have hr' : ∀ j, lowestCoord (c ∘ strandSwap i) j < (c ∘ strandSwap i) j := fun j => by
      have := hc (strandSwap i j)
      simp only [lowestCoord, Function.comp_apply]
      omega
    have ho : ∀ j : Fin m, j ≠ ⟨i, hil⟩ → j ≠ ⟨i + 1, hir⟩ →
        lowestCoord (c ∘ strandSwap i) j = lowestCoord c j := fun j h₁ h₂ => by
      simp only [lowestCoord, Function.comp_apply, hso j h₁ h₂]
    rw [if_pos ⟨hr, hr'⟩, if_pos ho]
    simp only [lowestCoord, Function.comp_apply, hsl, hsr]
    exact braidingCoeff_lowest_ne_zero ε _ _

theorem braidWordColoring_pos {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, 0 < c j)
    (w : List (Fin (m - 1) × Bool)) : ∀ j, 0 < braidWordColoring c w j := by
  induction w with
  | nil => exact hc
  | cons l w ih => exact fun j => ih (strandSwap l.1 j)

theorem sendsLowest_braidWordRep {m : ℕ} {c : Fin m → ℕ} (hc : ∀ j, 0 < c j)
    (w : List (Fin (m - 1) × Bool)) : SendsLowest (braidWordRep c w) := by
  induction w with
  | nil => exact sendsLowest_id hc
  | cons l w ih =>
    exact SendsLowest.comp (braidWordColoring_pos hc w)
      (sendsLowest_braidGenerator (braidWordColoring_pos hc w) l.1 l.2) ih

theorem coloringOfCoord : ColoringOfCoordStatement := by
  intro m w₁ w₂ c hc h
  have h₁ := (sendsLowest_braidWordRep hc w₁ (lowestCoord (braidWordColoring c w₁))).2 rfl
  rw [h] at h₁
  have he := (sendsLowest_braidWordRep hc w₂ _).1 h₁
  funext j
  have e := congrFun he j
  have p₁ := braidWordColoring_pos hc w₁ j
  have p₂ := braidWordColoring_pos hc w₂ j
  simp only [lowestCoord] at e
  omega

theorem matrixCoord_braidWordRep_comp_congr {m : ℕ} {c c₁ c₂ : Fin m → ℕ} (hc : c₁ = c₂)
    (u : List (Fin (m - 1) × Bool))
    {A₁ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₁}
    {A₂ : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c₂}
    (h : matrixCoord (RatFunc ℚ) A₁ = matrixCoord (RatFunc ℚ) A₂) :
    matrixCoord (RatFunc ℚ) (braidWordRep c₁ u ∘ₗ A₁) =
      matrixCoord (RatFunc ℚ) (braidWordRep c₂ u ∘ₗ A₂) := by
  subst hc
  rw [ext_of_matrixCoord h]

theorem matrixCoord_eq_zero_of_not_pos {m : ℕ} {c c' : Fin m → ℕ} (hc : ¬ ∀ j, 0 < c j)
    (A : TensorRep (RatFunc ℚ) c →ₗ[RatFunc ℚ] TensorRep (RatFunc ℚ) c') :
    matrixCoord (RatFunc ℚ) A = 0 := by
  funext a b
  refine matrixCoord_of_not_src A (fun ha => hc fun j => ?_) b
  have := ha j
  omega

theorem congr : CongrStatement := by
  intro m w₁ w₂ h c u v
  have hu : ∀ c' : Fin m → ℕ, matrixCoord (RatFunc ℚ) (braidWordRep c' (u ++ w₁)) =
      matrixCoord (RatFunc ℚ) (braidWordRep c' (u ++ w₂)) := by
    intro c'
    by_cases hc' : ∀ j, 0 < c' j
    · rw [matrixCoord_braidWordRep_append, matrixCoord_braidWordRep_append]
      exact matrixCoord_braidWordRep_comp_congr (coloringOfCoord m w₁ w₂ c' hc' (h c')) u (h c')
    · rw [matrixCoord_eq_zero_of_not_pos hc', matrixCoord_eq_zero_of_not_pos hc']
  funext a b
  rw [matrixCoord_braidWordRep_append_sum, matrixCoord_braidWordRep_append_sum, hu]

end BraidWordCoord
