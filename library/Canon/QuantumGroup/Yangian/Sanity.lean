import Canon.QuantumGroup.Yangian
import Canon.QuantumGroup.CartanSlTwo
import Canon.Lemmas.Checks.YangianHighestWeight
import Canon.Lemmas.FurtherNotions.YangianHighestWeight
import Canon.Lemmas.QuantumGroup.SmallModules
import Canon.Lemmas.RootSystem.CartanDet
import Canon.Lemmas.YangianWord.FiniteDimensional
import Canon.Lemmas.YangianWord.ShiftRatio
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Fintype.Perm
import Mathlib.LinearAlgebra.Pi
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Canon.Lemmas.RootSystem.TypeAFinite

/-!
# Tests of the Yangian

The relations in low degrees, the spin one evaluation module of the Yangian of `𝔰𝔩₂`, the vector
module of the Yangian of `𝔰𝔩₃` with its symmetric square, the four-dimensional module of the
Yangian of `𝔰𝔬₅`, values and uniqueness of Drinfeld polynomials, and the Cartan subalgebra spanned
by the `ξ_{i,0}` in finite type.
-/

noncomputable section

namespace YangianTests

open QuantumGroup QuantumGroup.Yangian

/-- The map of the free algebra determined by values on generators. -/
abbrev freeMap {I A : Type*} [Ring A] [Algebra ℂ A] (f : Gen I → A) :
    FreeAlgebra ℂ (Gen I) →ₐ[ℂ] A :=
  FreeAlgebra.lift ℂ f

/-- An algebra map out of the Yangian from values on generators that respect the relations. -/
def homOfRel {I A : Type*} [Ring A] [Algebra ℂ A] (C : CartanDatum I) (h : ℂ) (f : Gen I → A)
    (hf : ∀ ⦃a b⦄, Rel C h a b → freeMap f a = freeMap f b) : Yangian C h →ₐ[ℂ] A :=
  RingQuot.liftAlgHom ℂ ⟨freeMap f, hf⟩

/-- The values of `homOfRel` on the currents `x^±`. -/
theorem homOfRel_x {I A : Type*} [Ring A] [Algebra ℂ A] (C : CartanDatum I) (h : ℂ)
    (f : Gen I → A) (hf : ∀ ⦃a b⦄, Rel C h a b → freeMap f a = freeMap f b) (s : Bool) (i : I)
    (r : ℕ) : homOfRel C h f hf (x C h s i r) = f (.x s i r) := by
  simp [homOfRel, x]

/-- The values of `homOfRel` on the elements `ξ`. -/
theorem homOfRel_xi {I A : Type*} [Ring A] [Algebra ℂ A] (C : CartanDatum I) (h : ℂ)
    (f : Gen I → A) (hf : ∀ ⦃a b⦄, Rel C h a b → freeMap f a = freeMap f b) (i : I)
    (r : ℕ) : homOfRel C h f hf (xi C h i r) = f (.xi i r) := by
  simp [homOfRel, xi]

/-! ### The spin one evaluation module -/

/-- The values of the spin one evaluation module at `a` on the generators. -/
def spinOneVal (h a : ℂ) : Gen (Fin 1) → Matrix (Fin 3) (Fin 3) ℂ
  | .x true _ r => !![0, a ^ r, 0; 0, 0, (a - h) ^ r; 0, 0, 0]
  | .x false _ r => !![0, 0, 0; 2 * a ^ r, 0, 0; 0, 2 * (a - h) ^ r, 0]
  | .xi _ r => !![2 * a ^ r, 0, 0; 0, 2 * ((a - h) ^ r - a ^ r), 0; 0, 0, -2 * (a - h) ^ r]

/-- The spin one values respect the relations of the Yangian of `𝔰𝔩₂`. -/
theorem spinOneVal_rel (h a : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 1))⦄
    (hpq : Rel CartanDatum.slTwo h p q) :
    freeMap (spinOneVal h a) p = freeMap (spinOneVal h a) q := by
  have hp : ∀ i j : Fin 1, CartanDatum.slTwo.pairing i j = 2 := by decide
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [freeMap, free, Ring.lie_def, spinOneVal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | xPlus_xMinus i r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [freeMap, free, Ring.lie_def, spinOneVal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | xi_zero_x e i j s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, spinOneVal, Matrix.mul_apply, Fin.sum_univ_three, hp,
          sgn] <;> ring
  | xi_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, spinOneVal, Matrix.mul_apply, Fin.sum_univ_three, hp,
          sgn] <;> ring
  | x_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, spinOneVal, Matrix.mul_apply, Fin.sum_univ_three, hp,
          sgn] <;> ring

/-- The spin one evaluation module of the Yangian of `𝔰𝔩₂`. -/
def spinOne (h a : ℂ) : Yangian CartanDatum.slTwo h →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ :=
  homOfRel _ h (spinOneVal h a) (spinOneVal_rel h a)

/-- For every `ħ` and `a` the Yangian of `𝔰𝔩₂` acts on three-dimensional space by the spin one
evaluation formulas, with parameters `a` and `a - ħ`. -/
theorem exists_spinOne (h a : ℂ) :
    ∃ f : Yangian CartanDatum.slTwo h →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ, ∀ r : ℕ,
      f (x _ h true 0 r) = !![0, a ^ r, 0; 0, 0, (a - h) ^ r; 0, 0, 0] ∧
      f (x _ h false 0 r) = !![0, 0, 0; 2 * a ^ r, 0, 0; 0, 2 * (a - h) ^ r, 0] ∧
      f (xi _ h 0 r) =
        !![2 * a ^ r, 0, 0; 0, 2 * ((a - h) ^ r - a ^ r), 0; 0, 0, -2 * (a - h) ^ r] :=
  ⟨spinOne h a, fun r => ⟨by simp [spinOne, homOfRel_x, spinOneVal],
    by simp [spinOne, homOfRel_x, spinOneVal], by simp [spinOne, homOfRel_xi, spinOneVal]⟩⟩

/-! ### The vector module of the Yangian of `𝔰𝔩₃` -/

/-- The values of the vector evaluation module of the Yangian of `𝔰𝔩₃` on the generators. -/
def vectorVal (h a : ℂ) : Gen (Fin 2) → Matrix (Fin 3) (Fin 3) ℂ
  | .x true i r => if i = 0 then !![0, a ^ r, 0; 0, 0, 0; 0, 0, 0]
      else !![0, 0, 0; 0, 0, (a + h / 2) ^ r; 0, 0, 0]
  | .x false i r => if i = 0 then !![0, 0, 0; a ^ r, 0, 0; 0, 0, 0]
      else !![0, 0, 0; 0, 0, 0; 0, (a + h / 2) ^ r, 0]
  | .xi i r => if i = 0 then !![a ^ r, 0, 0; 0, -a ^ r, 0; 0, 0, 0]
      else !![0, 0, 0; 0, (a + h / 2) ^ r, 0; 0, 0, -(a + h / 2) ^ r]

set_option maxHeartbeats 4000000 in
-- many small matrix cases
/-- The vector values respect the relations of the Yangian of `𝔰𝔩₃`. -/
theorem vectorVal_rel (h a : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 2))⦄
    (hpq : Rel (CartanDatum.typeA 2) h p q) :
    freeMap (vectorVal h a) p = freeMap (vectorVal h a) q := by
  have hs : ∀ i j : Fin 2, i ≠ j → (CartanDatum.typeA 2).serreExp i j = 2 := by decide
  have hp : ∀ i j : Fin 2,
      (CartanDatum.typeA 2).pairing i j = if i = j then 2 else -1 := by decide
  cases hpq with
  | serre e i j hij rs s =>
    have hn := hs i j hij
    rw [map_sum, map_zero]
    refine Finset.sum_eq_zero fun π _ => ?_
    rw [List.ofFn_congr hn]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      cases e <;>
      · ext m n; fin_cases m <;> fin_cases n <;>
          simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three]
  | xPlus_xMinus_of_ne i j hij r s =>
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three]
  | xi_xi i j r s =>
    fin_cases i <;> fin_cases j <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | xPlus_xMinus i r s =>
    fin_cases i <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three] <;> ring
  | xi_zero_x e i j s =>
    fin_cases i <;> fin_cases j <;> cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three, hp,
          sgn] <;> ring
  | xi_x e i j r s =>
    fin_cases i <;> fin_cases j <;> cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three, hp,
          sgn] <;> ring
  | x_x e i j r s =>
    fin_cases i <;> fin_cases j <;> cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, vectorVal, Matrix.mul_apply, Fin.sum_univ_three, hp,
          sgn] <;> ring

/-- For every `ħ` and `a` the Yangian of `𝔰𝔩₃` acts on three-dimensional space, the two nodes
acting with parameters `a` and `a + ħ/2`. -/
theorem exists_vectorModule (h a : ℂ) :
    ∃ f : Yangian (CartanDatum.typeA 2) h →ₐ[ℂ] Matrix (Fin 3) (Fin 3) ℂ, ∀ r : ℕ,
      f (x _ h true 0 r) = !![0, a ^ r, 0; 0, 0, 0; 0, 0, 0] ∧
      f (x _ h true 1 r) = !![0, 0, 0; 0, 0, (a + h / 2) ^ r; 0, 0, 0] ∧
      f (xi _ h 1 r) =
        !![0, 0, 0; 0, (a + h / 2) ^ r, 0; 0, 0, -(a + h / 2) ^ r] :=
  ⟨homOfRel _ h (vectorVal h a) (vectorVal_rel h a),
    fun r => ⟨by simp [homOfRel_x, vectorVal], by simp [homOfRel_x, vectorVal],
      by simp [homOfRel_xi, vectorVal]⟩⟩

/-! ### The spin module of the Yangian of `𝔰𝔬₅` -/

/-- The values of the four-dimensional module of the Yangian of `𝔰𝔬₅` on the generators. -/
def spinVal (h a : ℂ) : Gen (Fin 2) → Matrix (Fin 4) (Fin 4) ℂ
  | .x true i r => if i = 0 then
        !![0, a ^ r, 0, 0; 0, 0, 0, 0; 0, 0, 0, (a + 2 * h) ^ r; 0, 0, 0, 0]
      else !![0, 0, 0, 0; 0, 0, (a + h) ^ r, 0; 0, 0, 0, 0; 0, 0, 0, 0]
  | .x false i r => if i = 0 then
        !![0, 0, 0, 0; a ^ r, 0, 0, 0; 0, 0, 0, 0; 0, 0, (a + 2 * h) ^ r, 0]
      else !![0, 0, 0, 0; 0, 0, 0, 0; 0, 2 * (a + h) ^ r, 0, 0; 0, 0, 0, 0]
  | .xi i r => if i = 0 then
        !![a ^ r, 0, 0, 0; 0, -a ^ r, 0, 0; 0, 0, (a + 2 * h) ^ r, 0; 0, 0, 0, -(a + 2 * h) ^ r]
      else !![0, 0, 0, 0; 0, 2 * (a + h) ^ r, 0, 0; 0, 0, -2 * (a + h) ^ r, 0; 0, 0, 0, 0]

set_option maxHeartbeats 4000000 in
-- many small matrix cases
/-- These values respect the relations. -/
theorem spinVal_rel (h a : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 2))⦄
    (hpq : Rel CartanDatum.typeB2 h p q) :
    freeMap (spinVal h a) p = freeMap (spinVal h a) q := by
  have hp : ∀ i j : Fin 2,
      CartanDatum.typeB2.pairing i j = if i = j then (if i = 0 then 2 else 4) else -2 := by decide
  cases hpq with
  | serre e i j hij rs s =>
    rw [map_sum, map_zero]
    refine Finset.sum_eq_zero fun π _ => ?_
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    · rw [List.ofFn_congr (show CartanDatum.typeB2.serreExp 0 1 = 3 by decide)]
      cases e <;> simp [freeMap, free, Ring.lie_def, spinVal]
    · rw [List.ofFn_congr (show CartanDatum.typeB2.serreExp 1 0 = 2 by decide)]
      cases e <;> simp [freeMap, free, Ring.lie_def, spinVal] <;>
        (ext m n; fin_cases m <;> fin_cases n <;> rfl)
  | xPlus_xMinus_of_ne i j hij r s =>
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      simp [freeMap, free, Ring.lie_def, spinVal]
      ext m n; fin_cases m <;> fin_cases n <;> rfl
  | xi_xi i j r s =>
    fin_cases i <;> fin_cases j <;>
      simp [freeMap, free, Ring.lie_def, spinVal, mul_comm, mul_left_comm] <;>
      (ext m n; fin_cases m <;> fin_cases n <;> rfl)
  | xPlus_xMinus i r s =>
    fin_cases i <;>
    · simp [freeMap, free, Ring.lie_def, spinVal]
      (repeat' apply And.intro) <;> first | ring1 | (ext m; fin_cases m <;> rfl) |
        (ext m n; fin_cases m <;> fin_cases n <;> rfl)
  | xi_zero_x e i j s =>
    fin_cases i <;> fin_cases j <;> cases e <;>
    · simp [freeMap, free, Ring.lie_def, spinVal, hp, sgn]
      (repeat' apply And.intro) <;> first | ring1 | (ext m; fin_cases m <;> rfl) |
        (ext m n; fin_cases m <;> fin_cases n <;> rfl)
  | xi_x e i j r s =>
    fin_cases i <;> fin_cases j <;> cases e <;>
    · simp [freeMap, free, Ring.lie_def, spinVal, hp, sgn]
      (repeat' apply And.intro) <;> first | ring1 | (ext m; fin_cases m <;> rfl) |
        (ext m n; fin_cases m <;> fin_cases n <;> rfl)
  | x_x e i j r s =>
    fin_cases i <;> fin_cases j <;> cases e <;>
    · simp [freeMap, free, Ring.lie_def, spinVal, hp, sgn]
      (repeat' apply And.intro) <;> first | ring1 | (ext m; fin_cases m <;> rfl) |
        (ext m n; fin_cases m <;> fin_cases n <;> rfl)

/-- For every `ħ` and `a` the Yangian of `𝔰𝔬₅` acts on four-dimensional space: the short node `0` by
two strings of length two, at `a` and `a + 2 ħ`, and the long node `1` by one between them, at
`a + ħ`.  The current of the node `1` survives two brackets with those of the node `0`: the Serre
relation with a Cartan integer `-2` has three of them. -/
theorem exists_spinModule (h a : ℂ) :
    ∃ f : Yangian CartanDatum.typeB2 h →ₐ[ℂ] Matrix (Fin 4) (Fin 4) ℂ, ∀ r : ℕ,
      f (x _ h true 0 r) = !![0, a ^ r, 0, 0; 0, 0, 0, 0; 0, 0, 0, (a + 2 * h) ^ r; 0, 0, 0, 0] ∧
      f (x _ h true 1 r) = !![0, 0, 0, 0; 0, 0, (a + h) ^ r, 0; 0, 0, 0, 0; 0, 0, 0, 0] ∧
      f (xi _ h 1 r) =
        !![0, 0, 0, 0; 0, 2 * (a + h) ^ r, 0, 0; 0, 0, -2 * (a + h) ^ r, 0; 0, 0, 0, 0] :=
  ⟨homOfRel _ h (spinVal h a) (spinVal_rel h a),
    fun r => ⟨by simp [homOfRel_x, spinVal], by simp [homOfRel_x, spinVal],
      by simp [homOfRel_xi, spinVal]⟩⟩

/-! ### Generation -/

/-- The elements `x^±_{i,r}` and `ξ_{i,r}` generate the Yangian. -/
theorem adjoin_x_xi {I : Type*} (C : CartanDatum I) (h : ℂ) :
    Algebra.adjoin ℂ (Set.range (fun p : Bool × I × ℕ => x C h p.1 p.2.1 p.2.2) ∪
      Set.range (fun p : I × ℕ => xi C h p.1 p.2)) = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨z, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ (Rel C h) y
  induction z using FreeAlgebra.induction with
  | grade0 c => simpa using Subalgebra.algebraMap_mem _ c
  | grade1 g =>
    cases g with
    | x s i r => exact Algebra.subset_adjoin (.inl ⟨(s, i, r), rfl⟩)
    | xi i r => exact Algebra.subset_adjoin (.inr ⟨(i, r), rfl⟩)
  | mul a b ha hb => rw [map_mul]; exact mul_mem (ha trivial) (hb trivial)
  | add a b ha hb => rw [map_add]; exact add_mem (ha trivial) (hb trivial)

/-- In the Yangian of `𝔰𝔩₃` at `ħ = 1` the currents of degree zero and one of a node differ. -/
theorem x_zero_ne_x_one :
    x (CartanDatum.typeA 2) 1 true 1 0 ≠ x (CartanDatum.typeA 2) 1 true 1 1 := by
  intro e
  have e' := congrFun (congrFun (congrArg (homOfRel _ 1 _ (vectorVal_rel 1 0)) e) 1) 2
  simp [homOfRel_x, vectorVal] at e'

/-! ### Relations in low degree -/

/-- Two elements `ξ` commute. -/
theorem xi_commute {I : Type*} (C : CartanDatum I) (h : ℂ) (i j : I) (r s : ℕ) :
    Commute (xi C h i r) (xi C h j s) := by
  have e := RingQuot.mkAlgHom_rel ℂ (s := Rel C h) (Rel.xi_xi i j r s)
  simpa [Ring.lie_def, map_sub, map_mul, sub_eq_zero, Commute, SemiconjBy, xi] using e

/-- In the Yangian of `𝔰𝔩₂`, `ξ₀` raises the weight of `x⁺` by two and lowers that of `x⁻`. -/
theorem xi_zero_weights (h : ℂ) (r : ℕ) :
    xi CartanDatum.slTwo h 0 0 * x _ h true 0 r - x _ h true 0 r * xi _ h 0 0 =
        (2 : ℂ) • x _ h true 0 r ∧
      xi CartanDatum.slTwo h 0 0 * x _ h false 0 r - x _ h false 0 r * xi _ h 0 0 =
        (-2 : ℂ) • x _ h false 0 r := by
  have hp : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  have e := fun b => RingQuot.mkAlgHom_rel ℂ (s := Rel CartanDatum.slTwo h)
    (Rel.xi_zero_x b (0 : Fin 1) 0 r)
  refine ⟨?_, ?_⟩
  · have e' := e true
    simp only [Ring.lie_def, map_sub, map_mul, map_smul, sgn, hp] at e'
    simpa [x, xi] using e'
  · have e' := e false
    simp only [Ring.lie_def, map_sub, map_mul, map_smul, sgn, hp] at e'
    simpa [x, xi] using e'

/-- In the Yangian of `𝔰𝔩₂` the first exchange relation of `ξ` with `x⁺` reads
`[ξ₁, x₀] - [ξ₀, x₁] = ħ (ξ₀ x₀ + x₀ ξ₀)`. -/
theorem xi_one_x_zero (h : ℂ) :
    (xi CartanDatum.slTwo h 0 1 * x _ h true 0 0 - x _ h true 0 0 * xi _ h 0 1) -
        (xi _ h 0 0 * x _ h true 0 1 - x _ h true 0 1 * xi _ h 0 0) =
      h • (xi _ h 0 0 * x _ h true 0 0 + x _ h true 0 0 * xi _ h 0 0) := by
  have hp : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  have e := RingQuot.mkAlgHom_rel ℂ (s := Rel CartanDatum.slTwo h)
    (Rel.xi_x true (0 : Fin 1) 0 0 0)
  simp only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, sgn, hp, zero_add] at e
  simpa [x, xi] using e

/-- In the Yangian of `𝔰𝔩₂`, `[x₁, x₀] = ħ x₀²` for `x = x⁺` and `= -ħ x₀²` for `x = x⁻`. -/
theorem x_one_x_zero (h : ℂ) :
    x CartanDatum.slTwo h true 0 1 * x _ h true 0 0 - x _ h true 0 0 * x _ h true 0 1 =
        h • (x _ h true 0 0 * x _ h true 0 0) ∧
      x CartanDatum.slTwo h false 0 1 * x _ h false 0 0 - x _ h false 0 0 * x _ h false 0 1 =
        -h • (x _ h false 0 0 * x _ h false 0 0) := by
  have hp : CartanDatum.slTwo.pairing 0 0 = 2 := by decide
  constructor
  · have e := RingQuot.mkAlgHom_rel ℂ (s := Rel CartanDatum.slTwo h)
      (Rel.x_x true (0 : Fin 1) 0 0 0)
    refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    simp only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, sgn, hp, zero_add] at e
    norm_num at e
    simp only [x]
    rw [← sub_eq_zero] at e ⊢
    rw [← e]
    module
  · have e := RingQuot.mkAlgHom_rel ℂ (s := Rel CartanDatum.slTwo h)
      (Rel.x_x false (0 : Fin 1) 0 0 0)
    refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    simp only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, sgn, hp, zero_add] at e
    norm_num at e
    simp only [x]
    rw [← sub_eq_zero] at e ⊢
    rw [← e]
    module

/-- `[x⁺_{i,1}, x⁻_{i,2}] = [x⁺_{i,3}, x⁻_{i,0}] = ξ_{i,3}`. -/
theorem xPlus_xMinus_degree {I : Type*} (C : CartanDatum I) (h : ℂ) (i : I) :
    x C h true i 1 * x C h false i 2 - x C h false i 2 * x C h true i 1 = xi C h i 3 ∧
      x C h true i 3 * x C h false i 0 - x C h false i 0 * x C h true i 3 = xi C h i 3 := by
  constructor
  · have e := RingQuot.mkAlgHom_rel ℂ (s := Rel C h) (Rel.xPlus_xMinus i 1 2)
    simpa [Ring.lie_def, map_sub, map_mul, x, xi] using e
  · have e := RingQuot.mkAlgHom_rel ℂ (s := Rel C h) (Rel.xPlus_xMinus i 3 0)
    simpa [Ring.lie_def, map_sub, map_mul, x, xi] using e

/-- In the Yangian of `𝔰𝔩₃` the currents `x⁺` of one node commute with `x⁻` of the other. -/
theorem xPlus_xMinus_other (h : ℂ) (r s : ℕ) :
    Commute (x (CartanDatum.typeA 2) h true 0 r) (x _ h false 1 s) := by
  have e := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.typeA 2) h)
    (Rel.xPlus_xMinus_of_ne (0 : Fin 2) 1 (by decide) r s)
  simpa [Ring.lie_def, map_sub, map_mul, sub_eq_zero, Commute, SemiconjBy, x] using e

/-- The exchange relation of two different nodes in the Yangian of `𝔰𝔩₃`:
`[x_{1,r+1}, x_{2,s}] - [x_{1,r}, x_{2,s+1}]` is `-ħ/2` times the anticommutator of `x_{1,r}` and
`x_{2,s}` for `x = x⁺`, and `ħ/2` times it for `x = x⁻`. -/
theorem x_x_slThree (h : ℂ) (e : Bool) (r s : ℕ) :
    ⁅x (CartanDatum.typeA 2) h e 0 (r + 1), x (CartanDatum.typeA 2) h e 1 s⁆ -
        ⁅x (CartanDatum.typeA 2) h e 0 r, x (CartanDatum.typeA 2) h e 1 (s + 1)⁆ =
      ((if e then -h else h) / 2) • (x _ h e 0 r * x _ h e 1 s + x _ h e 1 s * x _ h e 0 r) := by
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have t := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.typeA 2) h)
    (Rel.x_x e (0 : Fin 2) 1 r s)
  cases e <;> simpa [Ring.lie_def, sgn, hp, x] using t

/-- In the Yangian of `𝔰𝔩₃` the elements `ξ` of one node obey an exchange relation with the
currents of the other, with the same coefficients `∓ħ/2`. -/
theorem xi_x_slThree (h : ℂ) (e : Bool) (r s : ℕ) :
    ⁅xi (CartanDatum.typeA 2) h 0 (r + 1), x (CartanDatum.typeA 2) h e 1 s⁆ -
        ⁅xi (CartanDatum.typeA 2) h 0 r, x (CartanDatum.typeA 2) h e 1 (s + 1)⁆ =
      ((if e then -h else h) / 2) • (xi _ h 0 r * x _ h e 1 s + x _ h e 1 s * xi _ h 0 r) := by
  have hp : (CartanDatum.typeA 2).pairing 0 1 = -1 := by decide
  have t := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.typeA 2) h)
    (Rel.xi_x e (0 : Fin 2) 1 r s)
  cases e <;> simpa [Ring.lie_def, sgn, hp, x, xi] using t

/-- The degree zero Serre relation of the Yangian of `𝔰𝔩₃`:
`x₁² x₂ - 2 x₁ x₂ x₁ + x₂ x₁² = 0`. -/
theorem serre_slThree (h : ℂ) (e : Bool) :
    x (CartanDatum.typeA 2) h e 0 0 * (x _ h e 0 0 * x _ h e 1 0) -
        (2 : ℂ) • (x _ h e 0 0 * x _ h e 1 0 * x _ h e 0 0) +
      x _ h e 1 0 * x _ h e 0 0 * x _ h e 0 0 = 0 := by
  have r := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.typeA 2) h)
    (Rel.serre e (0 : Fin 2) 1 (by decide) (fun _ => 0) 0)
  have hn : (CartanDatum.typeA 2).serreExp 0 1 = 2 := by decide
  simp only [map_sum, map_zero] at r
  rw [Finset.sum_const, List.ofFn_congr hn] at r
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin ((CartanDatum.typeA 2).serreExp 0 1)))).card
      ≠ 0 := Finset.card_ne_zero.2 Finset.univ_nonempty
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 hcard)] at r
  simp [Ring.lie_def, List.ofFn_succ] at r
  rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
  simp only [x, mul_sub, sub_mul, mul_assoc] at r ⊢
  rw [← r]; abel

/-! ### Highest weight vectors -/

/-- The spin one representation, by endomorphisms. -/
def spinOneEnd (h a : ℂ) : Yangian CartanDatum.slTwo h →ₐ[ℂ] Module.End ℂ (Fin 3 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) ℂ ≃ₐ[ℂ] _).toAlgHom.comp (spinOne h a)

/-- An element acts on the spin one module by its matrix. -/
theorem spinOne_smul (h a : ℂ) (y : Yangian CartanDatum.slTwo h) (v : Fin 3 → ℂ) :
    y • RepModule.of (spinOneEnd h a) v =
      RepModule.of (spinOneEnd h a) ((spinOne h a y).mulVec v) := by
  rw [RepModule.smul_of]
  simp [spinOneEnd, Matrix.toLinAlgEquiv'_apply]

/-- In the spin one module at `a` the first basis vector is a highest weight vector, with
eigenvalues `2 a^r`, and the module has Drinfeld polynomial `(u - a)(u - a + ħ)`. -/
theorem spinOne_hasDrinfeldPolynomials (h a : ℂ) (hne : h ≠ 0) :
    IsHighestWeightVector CartanDatum.slTwo h (fun _ r => 2 * a ^ r)
        (RepModule.of (spinOneEnd h a) ![1, 0, 0]) ∧
      HasDrinfeldPolynomials CartanDatum.slTwo h (RepModule (spinOneEnd h a))
        (fun _ => (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (a - h))) := by
  have hwv : IsHighestWeightVector CartanDatum.slTwo h (fun _ r => 2 * a ^ r)
      (RepModule.of (spinOneEnd h a) ![1, 0, 0]) := by
    refine ⟨(RepModule.of _).map_eq_zero_iff.not.2 fun hh => by simpa using congrFun hh 0,
      fun i r => ?_, fun i r => ?_, ?_⟩
    · rw [spinOne_smul, ← map_zero (RepModule.of (spinOneEnd h a))]
      congr 1
      ext m
      fin_cases m <;> simp [spinOne, homOfRel_x, spinOneVal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · rw [spinOne_smul, ← map_smul]
      congr 1
      ext m
      fin_cases m <;> simp [spinOne, homOfRel_xi, spinOneVal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three]
    · refine eq_top_iff.2 fun w _ => ?_
      obtain ⟨w, rfl⟩ := (RepModule.of (spinOneEnd h a)).surjective w
      refine Submodule.mem_span_singleton.2
        ⟨algebraMap ℂ _ (w 0) + algebraMap ℂ _ (w 1 / 2) * x _ h false 0 0 +
          algebraMap ℂ _ (w 2 / 4) * (x _ h false 0 0 * x _ h false 0 0), ?_⟩
      rw [spinOne_smul]
      congr 1
      ext m
      fin_cases m <;> simp [spinOne, homOfRel_x, spinOneVal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal] <;> ring
  refine ⟨hwv, hne, _, _, hwv, fun i => ⟨(Polynomial.monic_X_sub_C a).mul
    (Polynomial.monic_X_sub_C (a - h)), ?_⟩⟩
  have hd : CartanDatum.slTwo.d i = 1 := rfl
  have r1 : ∀ c : ℂ, (Polynomial.X - Polynomial.C c).reverse =
      1 - Polynomial.C c * Polynomial.X := by
    intro c
    ext n
    rcases n with _ | _ | n <;>
      simp [Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C]
  have c1 : ∀ c : ℂ, (Polynomial.X - Polynomial.C c).comp
      (Polynomial.X + Polynomial.C ((1 : ℂ) * h)) = Polynomial.X - Polynomial.C (c - h) := by
    intro c
    simp [Polynomial.sub_comp]
    ring
  rw [hd, Nat.cast_one, Polynomial.mul_comp, c1, c1, Polynomial.reverse_mul_of_domain,
    Polynomial.reverse_mul_of_domain, r1, r1, r1]
  ext n
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
    Polynomial.coe_X, mul_sub, sub_mul, one_mul, mul_one, map_sub, ← mul_assoc,
    PowerSeries.coeff_mul_C, PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_one,
    PowerSeries.coeff_C, PowerSeries.coeff_mk]
  rcases n with _ | _ | _ | n <;>
    simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_C, PowerSeries.coeff_one,
      PowerSeries.coeff_X] <;> ring

/-- The middle weight vector of the spin one module is not a highest weight vector. -/
theorem spinOne_middle_not_highest (h a : ℂ) (c : Fin 1 → ℕ → ℂ) :
    ¬ IsHighestWeightVector CartanDatum.slTwo h c (RepModule.of (spinOneEnd h a) ![0, 1, 0]) := by
  rintro ⟨-, hx, -, -⟩
  have e := hx 0 0
  rw [spinOne_smul, LinearEquiv.map_eq_zero_iff] at e
  have := congrFun e 0
  simp [spinOne, homOfRel_x, spinOneVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at this

/-- The trivial values respect the relations. -/
theorem trivialVal_rel (h : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 1))⦄
    (hpq : Rel CartanDatum.slTwo h p q) :
    freeMap (fun _ : Gen (Fin 1) => (0 : ℂ)) p = freeMap (fun _ => (0 : ℂ)) q := by
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | _ => simp [freeMap, free, Ring.lie_def]

/-- Two copies of the trivial representation. -/
def trivialPairEnd (h : ℂ) : Yangian CartanDatum.slTwo h →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  (Algebra.ofId ℂ (Module.End ℂ (Fin 2 → ℂ))).comp (homOfRel _ h _ (trivialVal_rel h))

/-- In a sum of two trivial modules a nonzero vector is killed by all `x⁺`, but it does not
generate, so the sum has no highest weight vector. -/
theorem trivial_sum_not_highest (h : ℂ) (c : Fin 1 → ℕ → ℂ)
    (v : RepModule (trivialPairEnd h)) :
    ¬ IsHighestWeightVector CartanDatum.slTwo h c v := by
  rintro ⟨-, -, -, hspan⟩
  obtain ⟨v, rfl⟩ := (RepModule.of (trivialPairEnd h)).surjective v
  have hmem : ∀ w : Fin 2 → ℂ, ∃ z : ℂ, w = z • v := fun w => by
    obtain ⟨y, hy⟩ := Submodule.mem_span_singleton.1
      (hspan ▸ Submodule.mem_top : RepModule.of (trivialPairEnd h) w ∈ _)
    refine ⟨homOfRel _ h _ (trivialVal_rel h) y, (RepModule.of (trivialPairEnd h)).injective ?_⟩
    rw [← hy, RepModule.smul_of]
    rfl
  obtain ⟨z, hz⟩ := hmem ![1, 0]
  obtain ⟨z', hz'⟩ := hmem ![0, 1]
  have a0 := congrFun hz 0
  have a1 := congrFun hz 1
  have b1 := congrFun hz' 1
  simp at a0 a1 b1
  rcases a1 with rfl | hv1
  · simp at a0
  · rw [hv1] at b1; simp at b1

/-! ### A node with symmetrizer two -/

/-- The symmetrizer enters the exchange relations: for one node with symmetrizer `d`,
`[ξ₁, x⁺₀] - [ξ₀, x⁺₁] = d ħ (ξ₀ x⁺₀ + x⁺₀ ξ₀)` and `[x⁺₁, x⁺₀] = d ħ (x⁺₀)²`. -/
theorem exchange_rankOne (d : ℕ) (hd : 0 < d) (h : ℂ) :
    (xi (CartanDatum.rankOne d hd) h () 1 * x _ h true () 0 - x _ h true () 0 * xi _ h () 1) -
        (xi _ h () 0 * x _ h true () 1 - x _ h true () 1 * xi _ h () 0) =
      (d * h) • (xi _ h () 0 * x _ h true () 0 + x _ h true () 0 * xi _ h () 0) ∧
    x (CartanDatum.rankOne d hd) h true () 1 * x _ h true () 0 -
        x _ h true () 0 * x _ h true () 1 =
      (d * h) • (x _ h true () 0 * x _ h true () 0) := by
  have hp : h * ((CartanDatum.rankOne d hd).pairing () () : ℂ) / 2 = d * h := by
    simp [CartanDatum.pairing, CartanDatum.rankOne]
    ring
  constructor
  · have e := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.rankOne d hd) h)
      (Rel.xi_x true () () 0 0)
    simp only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, sgn, zero_add, if_true, one_mul,
      hp] at e
    exact e
  · have e := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.rankOne d hd) h)
      (Rel.x_x true () () 0 0)
    refine smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0) ?_
    simp only [Ring.lie_def, map_sub, map_mul, map_add, map_smul, sgn, zero_add, if_true, one_mul,
      hp] at e
    simp only [x]
    rw [← sub_eq_zero] at e ⊢
    rw [← e]
    module

/-- The values of the two-dimensional evaluation module of a node with symmetrizer `2`. -/
def longVal (a : ℂ) : Gen Unit → Matrix (Fin 2) (Fin 2) ℂ
  | .x true _ r => !![0, a ^ r; 0, 0]
  | .x false _ r => !![0, 0; 2 * a ^ r, 0]
  | .xi _ r => !![2 * a ^ r, 0; 0, -2 * a ^ r]

/-- These values respect the relations. -/
theorem longVal_rel (h a : ℂ) ⦃p q : FreeAlgebra ℂ (Gen Unit)⦄
    (hpq : Rel (CartanDatum.rankOne 2 two_pos) h p q) :
    freeMap (longVal a) p = freeMap (longVal a) q := by
  have hp : ∀ i j : Unit, (CartanDatum.rankOne 2 two_pos).pairing i j = 4 := by decide
  cases hpq with
  | serre e i j hij => exact absurd (Subsingleton.elim i j) hij
  | xPlus_xMinus_of_ne i j hij => exact absurd (Subsingleton.elim i j) hij
  | xi_xi i j r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [freeMap, free, Ring.lie_def, longVal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  | xPlus_xMinus i r s =>
    ext m n; fin_cases m <;> fin_cases n <;>
      simp [freeMap, free, Ring.lie_def, longVal, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  | xi_zero_x e i j s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, longVal, Matrix.mul_apply, Fin.sum_univ_two, hp,
          sgn] <;> ring
  | xi_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, longVal, Matrix.mul_apply, Fin.sum_univ_two, hp,
          sgn] <;> ring
  | x_x e i j r s =>
    cases e <;>
    · ext m n; fin_cases m <;> fin_cases n <;>
        simp [freeMap, free, Ring.lie_def, longVal, Matrix.mul_apply, Fin.sum_univ_two, hp,
          sgn] <;> ring

/-- The evaluation module of a node with symmetrizer `2`, by endomorphisms. -/
def longEnd (h a : ℂ) :
    Yangian (CartanDatum.rankOne 2 two_pos) h →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
    (homOfRel _ h (longVal a) (longVal_rel h a))

/-- With symmetrizer `2` the module with eigenvalues `2 a^r` has the polynomial `u - a`, of
degree `1`: the shift is `2 ħ`. -/
theorem long_hasDrinfeldPolynomials (h a : ℂ) (hne : h ≠ 0) :
    HasDrinfeldPolynomials (CartanDatum.rankOne 2 two_pos) h (RepModule (longEnd h a))
      (fun _ => Polynomial.X - Polynomial.C a) := by
  refine ⟨hne, fun _ r => 2 * a ^ r, RepModule.of (longEnd h a) ![1, 0],
    ⟨(RepModule.of _).map_eq_zero_iff.not.2 fun hh => by simpa using congrFun hh 0,
      fun i r => ?_, fun i r => ?_, ?_⟩, fun i => ⟨Polynomial.monic_X_sub_C a, ?_⟩⟩
  · rw [RepModule.smul_of, ← map_zero (RepModule.of (longEnd h a))]
    congr 1
    ext m
    fin_cases m <;> simp [longEnd, homOfRel_x, longVal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · rw [RepModule.smul_of, ← map_smul]
    congr 1
    ext m
    fin_cases m <;> simp [longEnd, homOfRel_xi, longVal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  · refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨w, rfl⟩ := (RepModule.of (longEnd h a)).surjective w
    refine Submodule.mem_span_singleton.2
      ⟨algebraMap ℂ _ (w 0) + algebraMap ℂ _ (w 1 / 2) * x _ h false () 0, ?_⟩
    rw [RepModule.smul_of]
    congr 1
    ext m
    fin_cases m <;> simp [longEnd, homOfRel_x, longVal, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal] <;> ring
  · have hd : ((CartanDatum.rankOne 2 two_pos).d i : ℂ) = 2 := by
      simp [CartanDatum.rankOne]
    have c1 : (Polynomial.X - Polynomial.C a).comp (Polynomial.X + Polynomial.C ((2 : ℂ) * h)) =
        Polynomial.X - Polynomial.C (a - 2 * h) := by
      simp [Polynomial.sub_comp]
      ring
    have r1 : ∀ z : ℂ, (Polynomial.X - Polynomial.C z).reverse =
        1 - Polynomial.C z * Polynomial.X := by
      intro z
      ext n
      rcases n with _ | _ | n <;>
        simp [Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
          Polynomial.coeff_X, Polynomial.coeff_C]
    rw [hd, c1, r1, r1]
    simp only [Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
      Polynomial.coe_X, mul_sub, mul_one, ← mul_assoc]
    ext n
    rcases n with _ | _ | n <;>
      simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_C] <;> ring

/-! ### Drinfeld polynomials -/

/-- The polynomial `1` belongs to the zero eigenvalues and, for `ħ ≠ 0`, to no others. -/
theorem isDrinfeldPolynomial_one_iff {h : ℂ} (hh : h ≠ 0) (d : ℂ) (c : ℕ → ℂ) :
    IsDrinfeldPolynomial h d c 1 ↔ ∀ r, c r = 0 := by
  have e : (1 : Polynomial ℂ).reverse = 1 := by
    rw [← Polynomial.C_1, Polynomial.reverse_C]
  simp only [IsDrinfeldPolynomial, Polynomial.monic_one, true_and, Polynomial.one_comp, e,
    Polynomial.coe_one, mul_one]
  constructor
  · intro H r
    have := congrArg (PowerSeries.coeff (r + 1)) H
    simpa [hh] using this
  · intro H
    ext n
    rcases n with _ | n <;> simp [H]

/-- The polynomial `u - a` with shift `dħ` belongs to the eigenvalues `c_r = d a^r` only. -/
theorem isDrinfeldPolynomial_linear_iff {h : ℂ} (hh : h ≠ 0) (d a : ℂ) (c : ℕ → ℂ) :
    IsDrinfeldPolynomial h d c (Polynomial.X - Polynomial.C a) ↔ ∀ r, c r = d * a ^ r := by
  have r1 : ∀ z : ℂ, (Polynomial.X - Polynomial.C z).reverse =
      1 - Polynomial.C z * Polynomial.X := by
    intro z
    ext n
    rcases n with _ | _ | n <;>
      simp [Polynomial.coeff_reverse, Polynomial.revAt, Polynomial.coeff_one,
        Polynomial.coeff_X, Polynomial.coeff_C]
  have c1 : (Polynomial.X - Polynomial.C a).comp (Polynomial.X + Polynomial.C (d * h)) =
      Polynomial.X - Polynomial.C (a - d * h) := by
    simp [Polynomial.sub_comp]
    ring
  simp only [IsDrinfeldPolynomial, Polynomial.monic_X_sub_C, true_and, c1, r1,
    Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_mul, Polynomial.coe_C,
    Polynomial.coe_X, mul_sub, mul_one, ← mul_assoc]
  constructor
  · intro H r
    induction r with
    | zero =>
      have := congrArg (PowerSeries.coeff 1) H
      simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C] at this
      refine mul_left_cancel₀ hh ?_
      linear_combination this
    | succ r ih =>
      have := congrArg (PowerSeries.coeff (r + 1 + 1)) H
      simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_C] at this
      refine mul_left_cancel₀ hh ?_
      linear_combination this + h * a * ih
  · intro H
    ext n
    rcases n with _ | _ | n <;>
      simp [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_C, PowerSeries.coeff_C, H] <;>
      ring

/-- A polynomial which is not monic is not a Drinfeld polynomial. -/
theorem not_isDrinfeldPolynomial_two (h d : ℂ) (c : ℕ → ℂ) :
    ¬ IsDrinfeldPolynomial h d c (Polynomial.C 2) := by
  rintro ⟨hm, -⟩
  simp [Polynomial.Monic] at hm

/-- The zero module has no highest weight vector. -/
theorem not_isHighestWeightVector_of_subsingleton {I : Type*} (C : CartanDatum I) (h : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V]
    [IsScalarTower ℂ (Yangian C h) V] [Subsingleton V]
    (c : I → ℕ → ℂ) (v : V) : ¬ IsHighestWeightVector C h c v :=
  fun hv => hv.1 (Subsingleton.elim _ _)

/-- A vector is a highest weight vector exactly when every `x⁺` kills it, the `ξ` have the given
eigenvalues on it, it generates the module, and the module is not zero: the condition `v ≠ 0`
excludes the zero module and nothing else. -/
theorem isHighestWeightVector_iff_nontrivial {I : Type*} (C : CartanDatum I) (h : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V]
    [IsScalarTower ℂ (Yangian C h) V] (c : I → ℕ → ℂ) (v : V) :
    IsHighestWeightVector C h c v ↔ Nontrivial V ∧ (∀ i r, x C h true i r • v = 0) ∧
      (∀ i r, xi C h i r • v = c i r • v) ∧ Submodule.span (Yangian C h) {v} = ⊤ :=
  isHighestWeightVector_iff

/-- For `ħ ≠ 0` a module which is not zero has the Drinfeld polynomials `P` exactly when some vector
is killed by every `x⁺`, has eigenvalues which belong to `P`, and generates the module. -/
theorem hasDrinfeldPolynomials_iff_of_nontrivial {I : Type*} (C : CartanDatum I) {h : ℂ}
    (hh : h ≠ 0) {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V]
    [IsScalarTower ℂ (Yangian C h) V] [Nontrivial V] (P : I → Polynomial ℂ) :
    HasDrinfeldPolynomials C h V P ↔ ∃ (c : I → ℕ → ℂ) (v : V),
      (∀ i r, x C h true i r • v = 0) ∧ (∀ i r, xi C h i r • v = c i r • v) ∧
        Submodule.span (Yangian C h) {v} = ⊤ ∧ ∀ i, IsDrinfeldPolynomial h (C.d i) (c i) (P i) :=
  hasDrinfeldPolynomials_iff hh

/-- In the Yangian of `𝔰𝔩₄` the currents of the two outer nodes commute. -/
theorem serre_slFour (h : ℂ) (e : Bool) (r s : ℕ) :
    Commute (x (CartanDatum.typeA 3) h e 0 r) (x _ h e 2 s) := by
  have hn : (CartanDatum.typeA 3).serreExp 0 2 = 1 := by decide
  have t := RingQuot.mkAlgHom_rel ℂ (s := Rel (CartanDatum.typeA 3) h)
    (Rel.serre e (0 : Fin 3) 2 (by decide) (fun _ => r) s)
  simp only [map_sum, map_zero] at t
  rw [Finset.sum_const, List.ofFn_congr hn] at t
  have hcard : (Finset.univ : Finset (Equiv.Perm (Fin ((CartanDatum.typeA 3).serreExp 0 2)))).card
      ≠ 0 := Finset.card_ne_zero.2 Finset.univ_nonempty
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_eq_zero, or_iff_right (Nat.cast_ne_zero.2 hcard)] at t
  simpa [Ring.lie_def, List.ofFn_succ, sub_eq_zero, Commute, SemiconjBy, x] using t

/-- The eigenvalues of a highest weight vector of the spin one module are `2 a ^ r` in every
degree. -/
theorem spinOne_highest_eigenvalue (h a : ℂ) (c : Fin 1 → ℕ → ℂ)
    (hc : IsHighestWeightVector CartanDatum.slTwo h c
      (RepModule.of (spinOneEnd h a) ![1, 0, 0])) (r : ℕ) : c 0 r = 2 * a ^ r := by
  have e := hc.2.2.1 0 r
  rw [spinOne_smul, ← map_smul] at e
  have := congrFun ((RepModule.of (spinOneEnd h a)).injective e) 0
  simpa [spinOne, homOfRel_xi, spinOneVal, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    using this.symm

/-- The zero values respect the relations of every Yangian. -/
theorem zeroVal_rel {I : Type*} (C : CartanDatum I) (h : ℂ) ⦃p q : FreeAlgebra ℂ (Gen I)⦄
    (hpq : Rel C h p q) : freeMap (fun _ : Gen I => (0 : ℂ)) p = freeMap (fun _ => (0 : ℂ)) q := by
  cases hpq with
  | serre e i j hij rs s =>
    rw [map_sum, map_zero]
    refine Finset.sum_eq_zero fun π _ => ?_
    generalize hl : List.ofFn _ = l
    cases l with
    | nil => simp [freeMap, free]
    | cons a t => simp [freeMap, Ring.lie_def, mul_comm]
  | _ => simp [freeMap, free, Ring.lie_def]

/-- The trivial module of a Yangian. -/
def trivialEnd {I : Type*} (C : CartanDatum I) (h : ℂ) : Yangian C h →ₐ[ℂ] Module.End ℂ ℂ :=
  (Algebra.ofId ℂ (Module.End ℂ ℂ)).comp (homOfRel C h _ (zeroVal_rel C h))

/-- The trivial module of the Yangian of `𝔰𝔩₃` has the polynomials `1`, and not `1` at the first
node and `u` at the second: every node counts. -/
theorem trivial_drinfeldPolynomials {h : ℂ} (hh : h ≠ 0) :
    HasDrinfeldPolynomials (CartanDatum.typeA 2) h (RepModule (trivialEnd (CartanDatum.typeA 2) h)) ![1, 1] ∧
      ¬ HasDrinfeldPolynomials (CartanDatum.typeA 2) h (RepModule (trivialEnd (CartanDatum.typeA 2) h))
        ![1, Polynomial.X] := by
  have hx : ∀ i r (v : ℂ), x (CartanDatum.typeA 2) h true i r •
      RepModule.of (trivialEnd (CartanDatum.typeA 2) h) v = 0 := by
    intro i r v
    rw [RepModule.smul_of, trivialEnd, AlgHom.comp_apply, homOfRel_x, map_zero, LinearMap.zero_apply]; exact map_zero _
  have hxi : ∀ i r (v : ℂ), xi (CartanDatum.typeA 2) h i r •
      RepModule.of (trivialEnd (CartanDatum.typeA 2) h) v = 0 := by
    intro i r v
    rw [RepModule.smul_of, trivialEnd, AlgHom.comp_apply, homOfRel_xi, map_zero, LinearMap.zero_apply]; exact map_zero _
  refine ⟨⟨hh, fun _ _ => 0, RepModule.of _ 1, ⟨by simp, fun i r => hx i r 1, fun i r => by
      simp [hxi], ?_⟩, fun i => ?_⟩, ?_⟩
  · refine eq_top_iff.2 fun w _ => ?_
    obtain ⟨w, rfl⟩ := (RepModule.of (trivialEnd (CartanDatum.typeA 2) h)).surjective w
    exact Submodule.mem_span_singleton.2 ⟨algebraMap ℂ _ w, by
      rw [RepModule.smul_of]; simp [trivialEnd]⟩
  · fin_cases i <;> exact (isDrinfeldPolynomial_one_iff hh _ _).2 fun _ => rfl
  · rintro ⟨-, c, v, ⟨hv, -, hc, -⟩, hP⟩
    have hc0 : c 1 0 = 0 := by
      obtain ⟨w, rfl⟩ := (RepModule.of (trivialEnd (CartanDatum.typeA 2) h)).surjective v
      have := hc 1 0
      rw [hxi, ← map_smul, eq_comm, LinearEquiv.map_eq_zero_iff, smul_eq_zero] at this
      exact this.resolve_right fun hw => hv (by simp [hw])
    have e : IsDrinfeldPolynomial h ((CartanDatum.typeA 2).d 1) (c 1)
        (Polynomial.X - Polynomial.C 0) := by simpa using hP 1
    have hd : ((CartanDatum.typeA 2).d 1 : ℂ) = 1 := by simp [CartanDatum.typeA, CartanDatum.ofSymm]
    rw [isDrinfeldPolynomial_linear_iff hh] at e
    have e0 := e 0
    rw [hc0, hd] at e0
    norm_num at e0

/-- The endomorphism of `ℂ⁶` with `k`-th coordinate `c k` times the coordinate `p k`. -/
def monomialOp (c : Fin 6 → ℂ) (p : Fin 6 → Fin 6) : Module.End ℂ (Fin 6 → ℂ) :=
  LinearMap.pi fun k => c k • LinearMap.proj (p k)

/-- The values of `monomialOp`. -/
theorem monomialOp_apply (c : Fin 6 → ℂ) (p : Fin 6 → Fin 6) (v : Fin 6 → ℂ) (k : Fin 6) :
    monomialOp c p v k = c k * v (p k) := rfl

/-- The values of the symmetric square of the vector module of the Yangian of `𝔰𝔩₃`, on the
monomials `v₁v₁, v₁v₂, v₂v₂, v₁v₃, v₂v₃, v₃v₃`. -/
def squareVal (h a : ℂ) : Gen (Fin 2) → Module.End ℂ (Fin 6 → ℂ)
  | .x true i r => if i = 0 then
      monomialOp ![a ^ r, 2 * (a - h) ^ r, 0, (a - h) ^ r, 0, 0] ![1, 2, 0, 4, 0, 0]
    else monomialOp ![0, (a + h / 2) ^ r, (a + h / 2) ^ r, 0, 2 * (a - h / 2) ^ r, 0]
      ![0, 3, 4, 0, 5, 0]
  | .x false i r => if i = 0 then
      monomialOp ![0, 2 * a ^ r, (a - h) ^ r, 0, (a - h) ^ r, 0] ![0, 0, 1, 0, 3, 0]
    else monomialOp ![0, 0, 0, (a + h / 2) ^ r, 2 * (a + h / 2) ^ r, (a - h / 2) ^ r]
      ![0, 0, 0, 1, 2, 4]
  | .xi i r => if i = 0 then
      monomialOp ![2 * a ^ r, 2 * ((a - h) ^ r - a ^ r), -2 * (a - h) ^ r, (a - h) ^ r,
        -(a - h) ^ r, 0] id
    else monomialOp ![0, (a + h / 2) ^ r, 2 * (a + h / 2) ^ r, -(a + h / 2) ^ r,
        2 * ((a - h / 2) ^ r - (a + h / 2) ^ r), -2 * (a - h / 2) ^ r] id

set_option maxHeartbeats 8000000 in
-- many small coordinate cases
/-- These values respect the relations. -/
theorem squareVal_rel (h a : ℂ) ⦃p q : FreeAlgebra ℂ (Gen (Fin 2))⦄
    (hpq : Rel (CartanDatum.typeA 2) h p q) :
    freeMap (squareVal h a) p = freeMap (squareVal h a) q := by
  have hs : ∀ i j : Fin 2, i ≠ j → (CartanDatum.typeA 2).serreExp i j = 2 := by decide
  have hp : ∀ i j : Fin 2,
      (CartanDatum.typeA 2).pairing i j = if i = j then 2 else -1 := by decide
  refine LinearMap.ext fun v => funext fun k => ?_
  cases hpq with
  | serre e i j hij rs s =>
    have hn := hs i j hij
    revert rs
    rw [hn]
    intro rs
    rw [map_sum, map_zero, show (Finset.univ : Finset (Equiv.Perm (Fin 2))) =
      {Equiv.refl _, Equiv.swap 0 1} by decide, Finset.sum_pair (by decide)]
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      cases e <;> fin_cases k <;>
        simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply] <;> ring
  | xPlus_xMinus_of_ne i j hij r s =>
    fin_cases i <;> fin_cases j <;> try exact absurd rfl hij
    all_goals
      fin_cases k <;>
        simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply] <;> ring
  | xi_xi i j r s =>
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply] <;> ring
  | xPlus_xMinus i r s =>
    fin_cases i <;> fin_cases k <;>
      simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply] <;> ring
  | xi_zero_x e i j s =>
    fin_cases i <;> fin_cases j <;> cases e <;> fin_cases k <;>
      simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply, hp, sgn] <;> ring
  | xi_x e i j r s =>
    fin_cases i <;> fin_cases j <;> cases e <;> fin_cases k <;>
      simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply, hp, sgn] <;> ring
  | x_x e i j r s =>
    fin_cases i <;> fin_cases j <;> cases e <;> fin_cases k <;>
      simp [freeMap, free, Ring.lie_def, squareVal, monomialOp_apply, hp, sgn] <;> ring

/-- In the Yangian of `𝔰𝔩₃` with `ħ ≠ 0` the Serre relation holds only after symmetrisation. -/
theorem serre_slThree_not_termwise {h : ℂ} (hh : h ≠ 0) :
    ⁅x (CartanDatum.typeA 2) h true 0 1,
      ⁅x (CartanDatum.typeA 2) h true 0 0, x (CartanDatum.typeA 2) h true 1 0⁆⁆ ≠ 0 := by
  intro e
  have := LinearMap.congr_fun
    (congrArg (homOfRel _ h (squareVal h 0) (squareVal_rel h 0)) e) ![0, 0, 0, 0, 1, 0]
  have := congrFun this 0
  simp [Ring.lie_def, homOfRel_x, squareVal, monomialOp_apply] at this
  exact hh this

/-- The eigenvalues of a highest weight vector are determined by the vector. -/
theorem highest_eigenvalue_unique {I : Type*} (C : CartanDatum I) (h : ℂ) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V]
    (c c' : I → ℕ → ℂ) (v : V)
    (hc : IsHighestWeightVector C h c v) (hc' : IsHighestWeightVector C h c' v) : c = c' := by
  funext i r
  have e := (hc.2.2.1 i r).symm.trans (hc'.2.2.1 i r)
  rw [← sub_eq_zero, ← sub_smul, smul_eq_zero] at e
  exact sub_eq_zero.1 (e.resolve_right hc.1)

/-! ### The Cartan subalgebra of a semisimple Lie algebra

In finite type the combinations of the `ξ_{i,0}` play the part of `𝔥`: they commute with every
`ξ_{j,r}`, have any prescribed eigenvalues on the simple roots, and act on a highest weight vector
through a linear form. -/

/-- A combination of the `ξ_{i,0}` commutes with the `ξ_{j,r}` and multiplies `x^±_{j,r}` by the
sign and the sum of its coefficients against the pairings with the root `j`. -/
theorem cartanElement_relations {I : Type*} [Fintype I] (C : CartanDatum I) (h : ℂ) (t : I → ℂ)
    (e : Bool) (j : I) (r : ℕ) :
    ⁅∑ i, t i • xi C h i 0, xi C h j r⁆ = 0 ∧
      ⁅∑ i, t i • xi C h i 0, x C h e j r⁆ =
        (sgn e * ∑ i, t i * C.pairing i j) • x C h e j r := by
  have h₁ : ∀ i, ⁅xi C h i 0, xi C h j r⁆ = 0 := fun i => by
    simpa [xi, Ring.lie_def] using RingQuot.mkAlgHom_rel ℂ (Rel.xi_xi (C := C) (ħ := h) i j 0 r)
  have h₂ : ∀ i, ⁅xi C h i 0, x C h e j r⁆ = (sgn e * C.pairing i j) • x C h e j r := fun i => by
    simpa [x, xi, Ring.lie_def] using
      RingQuot.mkAlgHom_rel ℂ (Rel.xi_zero_x (C := C) (ħ := h) e i j r)
  simp only [Ring.lie_def] at h₁ h₂ ⊢
  refine ⟨?_, ?_⟩
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm]
    exact (smul_sub _ _ _).symm.trans ((congrArg (t i • ·) (h₁ i)).trans (smul_zero _))
  · rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_smul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, mul_smul_comm, mul_left_comm, ← smul_smul]
    exact (smul_sub _ _ _).symm.trans (congrArg (t i • ·) (h₂ i))

/-- In finite type every linear form on the simple roots is taken by exactly one combination of
the `ξ_{i,0}`, so no further Cartan generators are missing. -/
theorem exists_cartanElement {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (h : ℂ) (w : I → ℂ) :
    ∃! t : I → ℂ, (∀ j, ∑ i, t i * C.pairing i j = w j) ∧
      ∀ e j r, ⁅∑ i, t i • xi C h i 0, x C h e j r⁆ = (sgn e * w j) • x C h e j r := by
  set M : Matrix I I ℂ := (Matrix.of C.pairing).map (Int.cast : ℤ → ℂ)
  have hM : IsUnit M.det := by
    rw [isUnit_iff_ne_zero, ← Int.cast_det]
    exact_mod_cast hC.det_pairing_ne_zero
  have key : ∀ t : I → ℂ, (∀ j, ∑ i, t i * C.pairing i j = w j) ↔ Matrix.vecMul t M = w :=
    fun t => funext_iff.symm
  refine ⟨Matrix.vecMul w M⁻¹, ⟨?_, fun e j r => ?_⟩, fun t ht => ?_⟩
  · rw [key, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one]
  · rw [(cartanElement_relations C h _ e j r).2]
    congr 2
    revert j
    rw [key, Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hM, Matrix.vecMul_one]
  · rw [← (key t).1 ht.1, Matrix.vecMul_vecMul, Matrix.mul_nonsing_inv _ hM, Matrix.vecMul_one]

/-- A combination of the `ξ_{i,0}` acts on a highest weight vector by the value of the weight,
the linear form with values `c_{i,0}`. -/
theorem cartanElement_smul_highest {I : Type*} [Fintype I] (C : CartanDatum I) (h : ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V]
    [IsScalarTower ℂ (Yangian C h) V] (c : I → ℕ → ℂ) (v : V)
    (hc : IsHighestWeightVector C h c v) (t : I → ℂ) :
    (∑ i, t i • xi C h i 0) • v = (∑ i, t i * c i 0) • v := by
  rw [Finset.sum_smul, Finset.sum_smul]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_assoc, hc.2.2.1, smul_smul]

/-- The module determines its Drinfeld polynomials, in finite type. -/
theorem hasDrinfeldPolynomials_unique {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)
    (hC : C.IsFiniteType) (h : ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V] (P Q : I → Polynomial ℂ)
    (hP : HasDrinfeldPolynomials C h V P) (hQ : HasDrinfeldPolynomials C h V Q) : P = Q :=
  Checks.YangianHighestWeight.hasDrinfeldPolynomials_unique hC hP hQ

/-- The first eigenvalue `c_{i,0}` at a node is `d_i` times the degree of its polynomial. -/
theorem hasDrinfeldPolynomials_degree {I : Type*} (C : CartanDatum I) (h : ℂ) {V : Type*}
    [AddCommGroup V] [Module ℂ V] [Module (Yangian C h) V] [IsScalarTower ℂ (Yangian C h) V]
    (P : I → Polynomial ℂ) (hP : HasDrinfeldPolynomials C h V P) :
    ∃ v : V, v ≠ 0 ∧ (∀ i r, x C h true i r • v = 0) ∧
      ∀ i, xi C h i 0 • v = ((C.d i : ℂ) * (P i).natDegree) • v := by
  obtain ⟨hh, c, v, hv, hP⟩ := hP
  refine ⟨v, hv.1, hv.2.1, fun i => ?_⟩
  have e := YangianWord.weight_zero_eq (fun j r => h * c j r) i (hP i).1 (by
    rw [← (hP i).2]
    congr 1
    ext n
    rcases n with _ | n <;> simp [YangianWord.series])
  rw [hv.2.2.1, mul_left_cancel₀ hh (e.trans (by ring : _ = h * ((C.d i : ℂ) * (P i).natDegree)))]

/-- The polynomial of a sequence of eigenvalues is unique when the shift is not zero. -/
theorem drinfeldPolynomial_unique (h d : ℂ) (hd : d * h ≠ 0) (c : ℕ → ℂ) (P Q : Polynomial ℂ)
    (hP : IsDrinfeldPolynomial h d c P) (hQ : IsDrinfeldPolynomial h d c Q) : P = Q :=
  YangianWord.monic_eq_of_series hd hP.1 hQ.1 hP.2 hQ.2

end YangianTests

namespace Supplements.YangianTests

open QuantumGroup QuantumGroup.Yangian _root_.YangianTests

/-- The vector module of the Yangian of `𝔰𝔩₃`, by endomorphisms. -/
def vectorEnd (h a : ℂ) :
    Yangian (CartanDatum.typeA 2) h →ₐ[ℂ] Module.End ℂ (Fin 3 → ℂ) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 3) (Fin 3) ℂ ≃ₐ[ℂ] _).toAlgHom.comp
    (homOfRel _ h (vectorVal h a) (vectorVal_rel h a))

/-- For `ħ ≠ 0` the vector module of the Yangian of `𝔰𝔩₃` at `a` has the Drinfeld polynomials
`u - a` at the first node and `1` at the second, and no others. -/
theorem vector_hasDrinfeldPolynomials_iff {h : ℂ} (hh : h ≠ 0) (a : ℂ)
    (P : Fin 2 → Polynomial ℂ) :
    HasDrinfeldPolynomials (CartanDatum.typeA 2) h (RepModule (vectorEnd h a)) P ↔
      P = ![Polynomial.X - Polynomial.C a, 1] := by
  have hV : HasDrinfeldPolynomials (CartanDatum.typeA 2) h (RepModule (vectorEnd h a))
      ![Polynomial.X - Polynomial.C a, 1] := by
    refine ⟨hh, ![fun r => a ^ r, fun _ => 0], RepModule.of (vectorEnd h a) ![1, 0, 0],
      ⟨(RepModule.of _).map_eq_zero_iff.not.2 fun e => by simpa using congrFun e 0,
        fun i r => ?_, fun i r => ?_, ?_⟩, fun i => ?_⟩
    · rw [RepModule.smul_of, ← map_zero (RepModule.of (vectorEnd h a))]
      congr 1
      ext m
      fin_cases i <;> fin_cases m <;> simp [vectorEnd, homOfRel_x, vectorVal, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    · rw [RepModule.smul_of, ← map_smul]
      congr 1
      ext m
      fin_cases i <;> fin_cases m <;> simp [vectorEnd, homOfRel_xi, vectorVal, Matrix.mulVec,
        dotProduct, Fin.sum_univ_three]
    · refine eq_top_iff.2 fun w _ => ?_
      obtain ⟨w, rfl⟩ := (RepModule.of (vectorEnd h a)).surjective w
      refine Submodule.mem_span_singleton.2
        ⟨algebraMap ℂ _ (w 0) + algebraMap ℂ _ (w 1) * x _ h false 0 0 +
          algebraMap ℂ _ (w 2) * (x _ h false 1 0 * x _ h false 0 0), ?_⟩
      rw [RepModule.smul_of]
      congr 1
      ext m
      fin_cases m <;> simp [vectorEnd, homOfRel_x, vectorVal, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, Matrix.mul_apply, Matrix.algebraMap_eq_diagonal]
    · have hd : ((CartanDatum.typeA 2).d i : ℂ) = 1 := by
        simp [CartanDatum.typeA, CartanDatum.ofSymm]
      rw [hd]
      fin_cases i
      · exact (isDrinfeldPolynomial_linear_iff hh 1 a _).2 fun r => by simp
      · exact (isDrinfeldPolynomial_one_iff hh 1 _).2 fun _ => rfl
  exact ⟨fun hP => hasDrinfeldPolynomials_unique _ (CartanDatum.isFiniteType_typeA 2) h P _ hP hV,
    fun e => e ▸ hV⟩

/-- For `ħ ≠ 0` the spin one module of the Yangian of `𝔰𝔩₂` at `a` has the Drinfeld polynomial
`(u - a)(u - a + ħ)` and no other. -/
theorem spinOne_hasDrinfeldPolynomials_iff {h : ℂ} (hh : h ≠ 0) (a : ℂ)
    (P : Fin 1 → Polynomial ℂ) :
    HasDrinfeldPolynomials CartanDatum.slTwo h (RepModule (spinOneEnd h a)) P ↔
      P = fun _ => (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C (a - h)) :=
  ⟨fun hP => hasDrinfeldPolynomials_unique CartanDatum.slTwo (CartanDatum.isFiniteType_typeA 1) h P
      _ hP (spinOne_hasDrinfeldPolynomials h a hh).2,
    fun e => e ▸ (spinOne_hasDrinfeldPolynomials h a hh).2⟩

end Supplements.YangianTests

end
