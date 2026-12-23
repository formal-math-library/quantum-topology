import Canon.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem
import Canon.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem.Sanity
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

namespace QT.Witnesses.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem

/-- The maps `r₁ = (a b)` and `r₂ = (b c)` on the objects `a = 0`, `b = 1`, `c = 2`. -/
def superR : Fin 2 → Fin 3 → Fin 3 := ![![1, 0, 2], ![0, 2, 1]]

/-- The Cartan matrix of `A₂`. -/
def cartanA2 : Matrix (Fin 2) (Fin 2) ℤ := !![2, -1; -1, 2]

/-- The unit `x ≠ 0` of `ℚ`. -/
def unitQ (x : ℚ) (hx : x ≠ 0 := by norm_num) : ℚˣ := Units.mk0 x hx

/-- The braiding matrices at `a`, `b`, `c`. -/
def superBichar : Fin 3 → Matrix (Fin 2) (Fin 2) ℚˣ :=
  ![!![unitQ (-1), unitQ 2; unitQ 2, unitQ (1 / 4)],
    !![unitQ (-1), unitQ (-1 / 2); unitQ (-1 / 2), unitQ (-1)],
    !![unitQ (1 / 4), unitQ 2; unitQ 2, unitQ (-1)]]

/-- The roots `{±α₁, ±α₂, ±(α₁ + α₂)}` of `A₂`, by coordinates. -/
def rootsA2 : Set (Fin 2 → ℤ) :=
  {v | (v 0 = 1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = 1) ∨ (v 0 = 1 ∧ v 1 = 1) ∨
    (v 0 = -1 ∧ v 1 = 0) ∨ (v 0 = 0 ∧ v 1 = -1) ∨ (v 0 = -1 ∧ v 1 = -1)}

/-- The Cartan scheme of the Weyl groupoid of super type `A(1|1)`: three objects, `r₁ = (a b)`,
`r₂ = (b c)`, the Cartan matrix of `A₂` at every object (Cuntz–Heckenberger). -/
def superA11Scheme : CartanScheme (Fin 2) (Fin 3) where
  r := superR
  cartan _ := cartanA2
  nonempty := ⟨0⟩
  r_involutive i a := by revert i a; decide
  cartan_isGeneralizedCartan _ :=
    ⟨by decide, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [cartanA2],
      fun i j => by fin_cases i <;> fin_cases j <;> simp [cartanA2]⟩
  cartan_r _ _ _ := rfl

/-- The reflections of the scheme: `σ₁(v) = (v₂ - v₁, v₂)`, `σ₂(v) = (v₁, v₁ - v₂)`. -/
theorem superA11Scheme_reflection (i : Fin 2) (a : Fin 3) (v : Fin 2 → ℤ) :
    superA11Scheme.reflection i a v =
      ![if i = 0 then v 1 - v 0 else v 0, if i = 0 then v 1 else v 0 - v 1] := by
  ext j
  fin_cases i <;> fin_cases j <;>
    simp [CartanScheme.reflection_apply, superA11Scheme, cartanA2, Fin.sum_univ_two] <;> ring

/-- The positive roots of `A₂` in the cone `ℕαᵢ + ℕαⱼ`, `i ≠ j`, are `α₁`, `α₂`, `α₁ + α₂`. -/
theorem rootsA2_inter_cone (i j : Fin 2) (hij : i ≠ j) :
    (rootsA2 ∩ {α | ∃ m n : ℕ, α = (m : ℤ) • Pi.single i 1 + (n : ℤ) • Pi.single j 1}).ncard
      = 3 := by
  rw [Set.ncard_eq_three]
  refine ⟨![1, 0], ![0, 1], ![1, 1], by decide, by decide, by decide, ?_⟩
  ext v
  simp only [rootsA2, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> constructor
  all_goals first
    | rintro ⟨h, ⟨m, hm⟩, ⟨n, hn⟩⟩; omega
    | intro h; exact ⟨by omega, ⟨(v 0).toNat, by omega⟩, ⟨(v 1).toNat, by omega⟩⟩

/-- Every reflection of the scheme maps the roots of `A₂` onto themselves. -/
theorem image_reflection_rootsA2 (i : Fin 2) (a : Fin 3) :
    superA11Scheme.reflection i a '' rootsA2 = rootsA2 := by
  ext w
  simp only [Set.mem_image, rootsA2, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [superA11Scheme_reflection]
    fin_cases i <;> simp <;> omega
  · intro hw
    refine ⟨superA11Scheme.reflection i a w, ?_, ?_⟩
    · rw [superA11Scheme_reflection]
      fin_cases i <;> simp <;> omega
    · ext j
      rw [superA11Scheme_reflection, superA11Scheme_reflection]
      fin_cases i <;> fin_cases j <;> simp

/-- The arithmetic root system of super type `A(1|1)` (`𝔰𝔩(2|1)`) over `ℚ`: the braiding
`q₁₁ = -1`, `q₂₂ = 1/4`, `q₁₂ = q₂₁ = 2` and its two reflections, three objects, Cartan matrix `A₂`
and roots `{±α₁, ±α₂, ±(α₁ + α₂)}` at every object (Heckenberger's rank-two list). -/
def superA11 : ArithmeticRootSystem ℚ (Fin 2) (Fin 3) where
  toCartanScheme := superA11Scheme
  bichar := superBichar
  roots _ := rootsA2
  finite_roots _ := by
    refine (Set.toFinite ({![1, 0], ![0, 1], ![1, 1], ![-1, 0], ![0, -1], ![-1, -1]} :
      Set (Fin 2 → ℤ))).subset fun v h => ?_
    simp only [rootsA2, Set.mem_ofPred_eq] at h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, funext_iff, Fin.forall_fin_two]
    exact h
  zero_notMem _ := by simp [rootsA2]
  nonneg_or_nonpos _ α h := by
    simp only [rootsA2, Set.mem_ofPred_eq] at h
    simp only [Pi.le_def, Fin.forall_fin_two, Pi.zero_apply]
    omega
  neg_mem _ α h := by
    simp only [rootsA2, Set.mem_ofPred_eq, Pi.neg_apply] at h ⊢
    omega
  smul_single_mem_iff _ i n := by
    fin_cases i <;> simp [rootsA2]
  image_reflection a i := image_reflection_rootsA2 i a
  iterate_r_r a i j hij := by
    rw [rootsA2_inter_cone i j hij]
    revert a i j
    decide
  cartan_isCartanRoot a i j hij := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [Matrix.IsCartanRoot, superA11Scheme, cartanA2, superBichar, unitQ] <;> norm_num
  cartan_minimal a i j hij m hm := by
    have hm0 : m = 0 := by
      fin_cases i <;> fin_cases j <;> simp at hij <;>
        simpa [superA11Scheme, cartanA2] using hm
    subst hm0
    rw [Matrix.isCartanRoot_zero_iff]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp at hij <;>
      simp [superBichar, unitQ, Units.ext_iff] <;> norm_num
  bichar_r a i j l := by
    simp only [CartanScheme.reflection_single]
    fin_cases a <;> fin_cases i <;> fin_cases j <;> fin_cases l <;>
      simp [Matrix.bicharacter, Fin.prod_univ_two, superA11Scheme, superR, cartanA2,
        superBichar, unitQ, Pi.single_apply, Units.ext_iff] <;> norm_num

end QT.Witnesses.RingTheory.HopfAlgebra.Nichols.ArithmeticRootSystem
