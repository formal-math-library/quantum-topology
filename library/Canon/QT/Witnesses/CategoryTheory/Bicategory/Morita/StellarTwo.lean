import Canon.CategoryTheory.Bicategory.Morita.StellarTwo
import Mathlib.Algebra.Ring.Rat
import Mathlib.Data.Matrix.Basic

open CategoryTheory Quiver GradedLinearQuiver AInfinityCategory

namespace QT.Witnesses.CategoryTheory.Bicategory.Morita.StellarTwo

variable (R : Type) [Ring R] [Algebra ℚ R]

/-- The grading of `R` concentrated in degree `0`. -/
def algDeg (n : ℤ) : Submodule ℚ R := if n = 0 then ⊤ else ⊥

/-- One object, morphisms `R` in degree `0`. -/
def algQuiver : GradedLinearQuiver.{0, 0} ℚ where
  Obj := Unit
  Hom _ _ := R
  addCommGroup _ _ := inferInstanceAs (AddCommGroup R)
  module _ _ := inferInstanceAs (Module ℚ R)
  homDeg _ _ := algDeg R
  isInternal _ _ := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    refine ⟨fun i => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp [algDeg]))⟩
    by_cases hi : i = 0
    · subst hi
      exact Disjoint.mono_right (iSup₂_le fun j hj => by simp [algDeg, hj]) disjoint_bot_right
    · simp [algDeg, hi]

variable {R}

/-- Value of an arrow of `algQuiver R`. -/
def aval {X Y : (algQuiver R).Obj} (e : X ⟶ Y) : R := e.2.1

@[simp] theorem aval_mk {X Y : (algQuiver R).Obj} (n : ℤ) (a : R)
    (h : a ∈ (algQuiver R).homDeg X Y n) : aval (⟨n, ⟨a, h⟩⟩ : X ⟶ Y) = a := rfl

/-- Values of a tuple of `algQuiver R`, first to last. -/
def avals {X : (algQuiver R).Obj} : ∀ {Y : (algQuiver R).Obj}, Path X Y → List R
  | _, .nil => []
  | _, .cons p e => avals p ++ [aval e]

/-- `[a, b] ↦ ab`, all other lists `↦ 0`. -/
def m2 : List R → R
  | [a, b] => a * b
  | _ => 0

theorem avals_comp {X Y : (algQuiver R).Obj} (p : Path X Y) :
    ∀ {Z : (algQuiver R).Obj} (q : Path Y Z), avals (p.comp q) = avals p ++ avals q
  | _, .nil => by simp [avals]
  | _, .cons q e => by simp [avals, avals_comp p q]

theorem length_avals {X : (algQuiver R).Obj} :
    ∀ {Y : (algQuiver R).Obj} (p : Path X Y), (avals p).length = p.length
  | _, .nil => rfl
  | _, .cons p e => by simp [avals, length_avals p]

omit [Algebra ℚ R] in
theorem m2_of_length (l : List R) (h : l.length ≠ 2) : m2 l = 0 := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩ <;> simp_all [m2]

omit [Algebra ℚ R] in
theorem m2_add (l₁ l₂ : List R) (x y : R) :
    m2 (l₁ ++ (x + y) :: l₂) = m2 (l₁ ++ x :: l₂) + m2 (l₁ ++ y :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨c, _ | ⟨d, l₂⟩⟩ <;>
    simp [m2, add_mul, mul_add]

theorem m2_smul (l₁ l₂ : List R) (c : ℚ) (x : R) :
    m2 (l₁ ++ (c • x) :: l₂) = c • m2 (l₁ ++ x :: l₂) := by
  rcases l₁ with _ | ⟨a, _ | ⟨b, l₁⟩⟩ <;> rcases l₂ with _ | ⟨d, _ | ⟨e, l₂⟩⟩ <;>
    simp [m2]

theorem aval_eq_zero {X Y : (algQuiver R).Obj} (e : X ⟶ Y) (h : e.1 ≠ 0) : aval e = 0 := by
  have h2 : aval e ∈ algDeg R e.1 := e.2.2
  rwa [algDeg, if_neg h, Submodule.mem_bot] at h2

theorem mem_splits {Q : GradedLinearQuiver.{0, 0} ℚ} {X : Q.Obj} :
    ∀ {Y : Q.Obj} (t : Path X Y), ∀ a ∈ splits t, a.2.1.length + a.2.2.length = t.length
  | _, .nil => by simp [splits]
  | _, .cons t e => by
    intro a ha
    simp only [splits, List.mem_append, List.mem_map, List.mem_singleton] at ha
    rcases ha with ⟨b, hb, rfl⟩ | rfl
    · simp [← mem_splits t b hb, Nat.add_assoc]
    · simp

theorem algμ_mem {X Y : (algQuiver R).Obj} (p : Path X Y) :
    (m2 (R := R) (avals p) : (algQuiver R).Hom X Y) ∈
      (algQuiver R).homDeg X Y (pathDeg p + 2 - p.length) := by
  show m2 (avals p) ∈ algDeg R _
  by_cases h : pathDeg p + 2 - p.length = 0
  · rw [algDeg, if_pos h]; exact Submodule.mem_top
  rw [algDeg, if_neg h, Submodule.mem_bot]
  rcases p with _ | ⟨_ | ⟨_ | ⟨p, z⟩, a⟩, b⟩
  · rfl
  · rfl
  · simp only [pathDeg, Path.length_cons, Path.length_nil] at h
    show aval a * aval b = 0
    by_cases ha : a.1 = 0
    · rw [aval_eq_zero b (by omega), mul_zero]
    · rw [aval_eq_zero a ha, zero_mul]
  · exact m2_of_length _ (by simp [avals, length_avals])

theorem algμ_relation {X Y : (algQuiver R).Obj} (t : Path X Y) :
    insertionSum (M := R) (fun q => ⟨_, m2 (R := R) (avals q), algμ_mem q⟩)
      (fun p => m2 (R := R) (avals p)) t
      = 0 := by
  by_cases h3 : t.length = 3
  · rcases t with _ | ⟨_ | ⟨_ | ⟨_ | ⟨p, w⟩, ⟨n, x⟩⟩, y⟩, z⟩ <;> simp at h3
    by_cases hn : n = 0
    · subst hn
      simp [insertionSum, splits, pathDeg, avals, m2, mul_assoc]
    · have hx : aval (⟨n, x⟩ : X ⟶ _) = 0 := aval_eq_zero _ hn
      simp [insertionSum, splits, pathDeg, avals, m2, hx]
  · refine List.sum_eq_zero fun _ hx => ?_
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    refine List.sum_eq_zero fun _ hy => ?_
    obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
    have la := mem_splits t a ha
    have lb := mem_splits a.2.2 b hb
    refine smul_eq_zero_of_right _ ?_
    simp only [avals_comp, avals, List.append_assoc, List.singleton_append]
    by_cases hq : b.2.1.length = 2
    · exact m2_of_length _ (by simp [length_avals]; omega)
    · have hx : m2 (avals b.2.1) = 0 := m2_of_length _ (by rwa [length_avals])
      simp only [aval_mk, hx]
      simpa using m2_smul (avals a.2.1) (avals b.2.2) 0 0

variable (R) in
/-- `R` as an A∞-category: `μ² = multiplication`, `μ^d = 0` for `d ≠ 2`. -/
def algA : AInfinityCategory (algQuiver R) where
  μ p := m2 (R := R) (avals p)
  μ_mem := algμ_mem
  μ_nil _ := rfl
  μ_add p f g s := by
    simp only [avals_comp, avals, List.append_assoc, List.singleton_append]
    exact m2_add (R := R) _ _ _ _
  μ_smul p c f s := by
    simp only [avals_comp, avals, List.append_assoc, List.singleton_append]
    exact m2_smul (R := R) _ _ _ _
  relation := algμ_relation

variable (R) in
/-- `1 ∈ R = hom⁰(∗, ∗)`. -/
def algOne (X : (algQuiver R).Obj) : (algQuiver R).homDeg X X 0 :=
  ⟨(1 : R), show (1 : R) ∈ algDeg R 0 by simp [algDeg]⟩

theorem algOne_isStrictUnit (X : (algQuiver R).Obj) : (algA R).IsStrictUnit X (algOne R X) := by
  refine ⟨fun W n a => ?_, fun W n a => ?_, fun p s hps => ?_⟩
  · show (n.negOnePow : ℤ) • (aval (⟨n, a⟩ : W ⟶ X) * 1) = a.1
    by_cases hn : n = 0
    · subst hn
      rw [Int.negOnePow_zero, Units.val_one, one_smul, mul_one]
      rfl
    · have ha : aval (⟨n, a⟩ : W ⟶ X) = 0 := aval_eq_zero _ hn
      rw [ha, zero_mul, smul_zero]
      exact ha.symm
  · show 1 * aval (⟨n, a⟩ : X ⟶ W) = a.1
    exact one_mul _
  · show m2 (avals ((p.cons _).comp s)) = 0
    exact m2_of_length _ (by simp [avals_comp, avals, length_avals]; omega)

variable (R) in
/-- An associative `ℚ`-algebra `R` in degree `0` as a unital A∞-category, with unit `1`. -/
def algUnital : UnitalAInfinityCategory (algQuiver R) where
  toAInfinityCategory := algA R
  unit := algOne R
  isStrictUnit := algOne_isStrictUnit

/-- The matrix algebra `M₂(ℚ)` (noncommutative), placed in degree `0`, as a unital A∞-category:
one object, `hom = M₂(ℚ)`, `μ²` the matrix product, `μ^d = 0` for `d ≠ 2`, unit the identity
matrix. Costello §7.1's unital A∞-category, here an associative algebra viewed as an A∞-algebra. -/
def matUnital : UnitalAInfinityCategory (algQuiver (Matrix (Fin 2) (Fin 2) ℚ)) :=
  algUnital (Matrix (Fin 2) (Fin 2) ℚ)

/-- `μ²` of `matUnital` is not commutative: `E₁₂ E₂₁ ≠ E₂₁ E₁₂`. -/
theorem matUnital_noncomm :
    ∃ a b : Matrix (Fin 2) (Fin 2) ℚ, a * b ≠ b * a :=
  ⟨Matrix.of ![![0, 1], ![0, 0]], Matrix.of ![![0, 0], ![1, 0]], by
    intro h
    have := congrFun (congrFun h 0) 0
    simp [Matrix.mul_apply, Fin.sum_univ_two] at this⟩

end QT.Witnesses.CategoryTheory.Bicategory.Morita.StellarTwo
