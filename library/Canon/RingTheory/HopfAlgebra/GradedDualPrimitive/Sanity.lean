/-
Tests for the primitive elements of the graded dual outside degree one.
-/
import Canon.RingTheory.HopfAlgebra.GradedDualPrimitive
import Canon.RingTheory.HopfAlgebra.FiniteType
import Canon.Lemmas.Hopf.SymPrimitiveForm
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `P'(A*)`

* Primitive forms: a form `a` is primitive exactly when `a(xy) = a(x) ε(y) + ε(x) a(y)`, that
  is, when it kills `1` and the products of two elements of the augmentation ideal; the counit,
  the unit of the dual, is not primitive.
* `P'(A*)` consists of primitive forms of the graded dual that vanish on the component of
  degree one; it contains every primitive form of a single degree other than one.
* Example: the symmetric algebra `S(V)` graded by word length.  Its dual has the primitive forms
  `SymmetricAlgebra.derivAt f`, all of degree one, and no others, so `P'` is zero.
* Example: `S(V)` with the generators placed in degree two.  Now the same forms have degree two
  and `P'` is the whole space of primitive forms, which is not zero.
-/

namespace Bialgebra.GradedDualPrimitiveSanity

open scoped TensorProduct

/-! ### Primitive forms -/

section General

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Bialgebra 𝕜 A]

/-- A form on `A` is primitive for the transpose of the multiplication exactly when
`a(xy) = a(x) ε(y) + ε(x) a(y)` for all `x`, `y`. -/
theorem mem_dualPrimitive_iff (a : Module.Dual 𝕜 A) :
    a ∈ dualPrimitive 𝕜 A ↔ ∀ x y : A, a (x * y) =
      a x * Coalgebra.counit (R := 𝕜) y + Coalgebra.counit (R := 𝕜) x * a y := by
  constructor
  · intro h x y
    have h1 : (LinearMap.mul' 𝕜 A).dualMap a = TensorProduct.dualDistrib 𝕜 A A
        (a ⊗ₜ[𝕜] Coalgebra.counit + Coalgebra.counit ⊗ₜ[𝕜] a) := h
    have h2 := congrArg (fun φ : Module.Dual 𝕜 (A ⊗[𝕜] A) => φ (x ⊗ₜ[𝕜] y)) h1
    simpa only [LinearMap.dualMap_apply, LinearMap.mul'_apply, map_add, LinearMap.add_apply,
      TensorProduct.dualDistrib_apply] using h2
  · intro h
    change (LinearMap.mul' 𝕜 A).dualMap a = TensorProduct.dualDistrib 𝕜 A A
      (a ⊗ₜ[𝕜] Coalgebra.counit + Coalgebra.counit ⊗ₜ[𝕜] a)
    refine TensorProduct.ext' fun x y => ?_
    simp only [LinearMap.dualMap_apply, LinearMap.mul'_apply, map_add, LinearMap.add_apply,
      TensorProduct.dualDistrib_apply, h x y]

/-- A primitive form vanishes at the unit of `A`. -/
theorem apply_one_of_mem_dualPrimitive {a : Module.Dual 𝕜 A} (ha : a ∈ dualPrimitive 𝕜 A) :
    a 1 = 0 := by
  have h := (mem_dualPrimitive_iff a).mp ha 1 1
  rw [mul_one, Bialgebra.counit_one, mul_one, one_mul] at h
  exact left_eq_add.mp h

/-- The primitive forms are the forms on the indecomposables: a form is primitive exactly when
it kills the unit and every product of two elements of the augmentation ideal `ker ε`. -/
theorem mem_dualPrimitive_iff_vanish (a : Module.Dual 𝕜 A) :
    a ∈ dualPrimitive 𝕜 A ↔ a 1 = 0 ∧ ∀ x y : A, Coalgebra.counit (R := 𝕜) x = 0 →
      Coalgebra.counit (R := 𝕜) y = 0 → a (x * y) = 0 := by
  constructor
  · intro ha
    refine ⟨apply_one_of_mem_dualPrimitive ha, fun x y hx hy => ?_⟩
    rw [(mem_dualPrimitive_iff a).mp ha x y, hx, hy, mul_zero, zero_mul, add_zero]
  · rintro ⟨h1, h2⟩
    refine (mem_dualPrimitive_iff a).mpr fun x y => ?_
    have key : ∀ z : A, Coalgebra.counit (R := 𝕜) (z - Coalgebra.counit (R := 𝕜) z • (1 : A)) = 0 :=
      fun z => by rw [map_sub, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one, sub_self]
    have h3 := h2 _ _ (key x) (key y)
    simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub,
      map_smul, smul_eq_mul, h1, mul_zero, sub_zero] at h3
    linear_combination h3

/-- The counit of `A`, the unit of the dual, is not primitive. -/
theorem counit_notMem_dualPrimitive :
    (Coalgebra.counit : Module.Dual 𝕜 A) ∉ dualPrimitive 𝕜 A := fun h => by
  have h1 := apply_one_of_mem_dualPrimitive h
  rw [Bialgebra.counit_one] at h1
  exact one_ne_zero h1

/-! ### The space `P'` -/

variable (𝒜 : ℕ → Submodule 𝕜 A)

/-- Every element of `P'(A*)` is a primitive form. -/
theorem dualPrimitiveNeOne_le_dualPrimitive : dualPrimitiveNeOne 𝒜 ≤ dualPrimitive 𝕜 A :=
  iSup₂_le fun _ _ => inf_le_left

/-- Degree one is removed: every element of `P'(A*)` vanishes on the component `A₁`. -/
theorem dualPrimitiveNeOne_le_dualAnnihilator :
    dualPrimitiveNeOne 𝒜 ≤ (𝒜 1).dualAnnihilator := by
  refine iSup₂_le fun k hk a ha => ?_
  have h := (Submodule.mem_inf.mp ha).2
  simp only [Submodule.mem_iInf] at h
  exact h 1 (Ne.symm hk)

/-- A primitive form of a single degree `k ≠ 1`, that is, one vanishing on the components `A_j`
with `j ≠ k`, lies in `P'(A*)`. -/
theorem mem_dualPrimitiveNeOne_of_degree {a : Module.Dual 𝕜 A} (ha : a ∈ dualPrimitive 𝕜 A)
    {k : ℕ} (hk : k ≠ 1) (hak : ∀ j, j ≠ k → ∀ x ∈ 𝒜 j, a x = 0) : a ∈ dualPrimitiveNeOne 𝒜 := by
  refine Submodule.mem_iSup_of_mem k (Submodule.mem_iSup_of_mem hk (Submodule.mem_inf.mpr ⟨ha, ?_⟩))
  simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
  exact hak

/-- Link with the graded dual of the library: `P'(A*)` is the sum over `k ≠ 1` of the primitive
forms in the degree-`k` part `DirectSum.dualComponent 𝒜 k` of the graded dual. -/
theorem dualPrimitiveNeOne_eq_iSup_dualComponent :
    dualPrimitiveNeOne 𝒜 =
      ⨆ (k : ℕ) (_ : k ≠ 1), dualPrimitive 𝕜 A ⊓ DirectSum.dualComponent 𝒜 k :=
  rfl

/-- `P'(A*)` lies in the graded dual `A* = ⨁ₖ Aₖ*` of the library. -/
theorem dualPrimitiveNeOne_le_gradedDual : dualPrimitiveNeOne 𝒜 ≤ DirectSum.gradedDual 𝒜 :=
  iSup₂_le fun k _ => inf_le_right.trans (le_iSup (DirectSum.dualComponent 𝒜) k)

end General

/-! ### Gradings -/

section Graded

variable {𝕜 A : Type*} [Field 𝕜] [Ring A] [Bialgebra 𝕜 A]
variable (𝒜 : ℕ → Submodule 𝕜 A) [DirectSum.Decomposition 𝒜]

/-- A linear form vanishing on every component of a grading `A = ⨁ₖ Aₖ` is zero. -/
theorem eq_zero_of_forall_mem {a : Module.Dual 𝕜 A} (h : ∀ j, ∀ x ∈ 𝒜 j, a x = 0) : a = 0 := by
  ext x
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => rw [map_zero, LinearMap.zero_apply]
  | homogeneous m => exact h _ m m.2
  | add x y hx hy =>
    rw [LinearMap.zero_apply] at hx hy ⊢
    rw [map_add, hx, hy, add_zero]

/-- For a grading `A = ⨁ₖ Aₖ`, the forms of degree `k` make up the linear dual of `Aₖ`:
restriction to `Aₖ` is a bijection from the forms on `A` that vanish on the other components
onto the forms on `Aₖ`. -/
theorem restrict_bijective (k : ℕ) :
    Function.Bijective (fun a : (⨅ (j : ℕ) (_ : j ≠ k), (𝒜 j).dualAnnihilator :
      Submodule 𝕜 (Module.Dual 𝕜 A)) => (a : Module.Dual 𝕜 A) ∘ₗ (𝒜 k).subtype) := by
  constructor
  · intro a b hab
    refine Subtype.ext (sub_eq_zero.mp (eq_zero_of_forall_mem 𝒜 fun j x hx => ?_))
    have ha := a.2
    have hb := b.2
    simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator] at ha hb
    by_cases hj : j = k
    · subst hj
      have h := congrArg (fun φ : Module.Dual 𝕜 (𝒜 j) => φ ⟨x, hx⟩) hab
      rw [LinearMap.sub_apply, sub_eq_zero]
      exact h
    · rw [LinearMap.sub_apply, ha j hj x hx, hb j hj x hx, sub_zero]
  · intro φ
    refine ⟨⟨φ ∘ₗ DirectSum.component 𝕜 ℕ (fun n => 𝒜 n) k ∘ₗ
      (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap, ?_⟩, ?_⟩
    · simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator]
      intro j hj x hx
      have h : DirectSum.decompose 𝒜 x k = 0 :=
        Subtype.ext (DirectSum.decompose_of_mem_ne 𝒜 hx hj)
      change φ (DirectSum.decompose 𝒜 x k) = 0
      rw [h, map_zero]
    · refine LinearMap.ext fun x => ?_
      change φ (DirectSum.decompose 𝒜 (x : A) k) = φ x
      exact congrArg φ (Subtype.ext (DirectSum.decompose_of_mem_same 𝒜 x.2))

/-- For a grading the sum defining `P'(A*)` is direct: the spaces `P(A*)ₖ` of primitive forms
of the single degrees `k` are independent. -/
theorem iSupIndep_dualPrimitive_inf :
    iSupIndep fun k : ℕ =>
      dualPrimitive 𝕜 A ⊓ ⨅ (j : ℕ) (_ : j ≠ k), (𝒜 j).dualAnnihilator := by
  refine iSupIndep_def.mpr fun k => Submodule.disjoint_def.mpr fun a ha ha' => ?_
  have hk : ∀ j, j ≠ k → ∀ x ∈ 𝒜 j, a x = 0 := by
    have h := (Submodule.mem_inf.mp ha).2
    simpa only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator] using h
  have hle : ⨆ (j : ℕ) (_ : j ≠ k), dualPrimitive 𝕜 A ⊓
      ⨅ (i : ℕ) (_ : i ≠ j), (𝒜 i).dualAnnihilator ≤ (𝒜 k).dualAnnihilator := by
    refine iSup₂_le fun j hj b hb => ?_
    have h := (Submodule.mem_inf.mp hb).2
    simp only [Submodule.mem_iInf] at h
    exact h k (Ne.symm hj)
  have hkk := (Submodule.mem_dualAnnihilator _).mp (hle ha')
  refine eq_zero_of_forall_mem 𝒜 fun j x hx => ?_
  by_cases hj : j = k
  · subst hj
    exact hkk x hx
  · exact hk j hj x hx

end Graded

/-! ### The symmetric algebra -/

section Symmetric

variable (𝕜 V : Type*) [Field 𝕜] [AddCommGroup V] [Module 𝕜 V]

/-- The grading of `S(V)` by word length: degree `n` is spanned by the products of `n`
generators. -/
def wordGrading (n : ℕ) : Submodule 𝕜 (SymmetricAlgebra 𝕜 V) :=
  LinearMap.range (SymmetricAlgebra.ι 𝕜 V) ^ n

/-- The grading of `S(V)` with the generators in degree two: degree `2 n` is spanned by the
products of `n` generators, and the odd degrees are zero. -/
def doubledGrading (n : ℕ) : Submodule 𝕜 (SymmetricAlgebra 𝕜 V) :=
  if Even n then LinearMap.range (SymmetricAlgebra.ι 𝕜 V) ^ (n / 2) else ⊥

variable {𝕜 V}

/-- Example: each linear form `f` on `V` gives a primitive form on `S(V)`, the derivative at the
origin in the direction `f`. -/
theorem derivAt_mem_dualPrimitive (f : Module.Dual 𝕜 V) :
    SymmetricAlgebra.derivAt f ∈ dualPrimitive 𝕜 (SymmetricAlgebra 𝕜 V) :=
  (mem_dualPrimitive_iff _).mpr (SymmetricAlgebra.derivAt_mul f)

/-- The primitive form `SymmetricAlgebra.derivAt f` is zero only for `f = 0`. -/
theorem derivAt_ne_zero {f : Module.Dual 𝕜 V} (hf : f ≠ 0) : SymmetricAlgebra.derivAt f ≠ 0 :=
  fun h => hf (LinearMap.ext fun v => by
    rw [← SymmetricAlgebra.derivAt_ι, h, LinearMap.zero_apply, LinearMap.zero_apply])

/-- For the grading by word length the primitive forms `SymmetricAlgebra.derivAt f` have degree
one: they vanish on the words of every other length. -/
theorem derivAt_apply_of_mem_wordGrading (f : Module.Dual 𝕜 V) {j : ℕ} (hj : j ≠ 1)
    {x : SymmetricAlgebra 𝕜 V} (hx : x ∈ wordGrading 𝕜 V j) : SymmetricAlgebra.derivAt f x = 0 :=
  SymmetricAlgebra.apply_eq_zero_of_leibniz (SymmetricAlgebra.derivAt_mul f) hj hx

/-- Value: for `S(V)` graded by word length, all primitive elements of the graded dual have
degree one, so `P'` is zero. -/
theorem dualPrimitiveNeOne_wordGrading : dualPrimitiveNeOne (wordGrading 𝕜 V) = ⊥ := by
  refine eq_bot_iff.mpr (iSup₂_le fun k hk a ha => ?_)
  obtain ⟨haP, hak⟩ := Submodule.mem_inf.mp ha
  simp only [Submodule.mem_iInf, Submodule.mem_dualAnnihilator] at hak
  refine (Submodule.mem_bot 𝕜).mpr (SymmetricAlgebra.eq_zero_of_forall_pow fun m x hx => ?_)
  by_cases hm : m = 1
  · subst hm
    exact hak 1 (Ne.symm hk) x hx
  · exact SymmetricAlgebra.apply_eq_zero_of_leibniz ((mem_dualPrimitive_iff a).mp haP) hm hx

/-- Example: with the generators of `S(V)` in degree two, the primitive forms
`SymmetricAlgebra.derivAt f` have degree two and belong to `P'`. -/
theorem derivAt_mem_dualPrimitiveNeOne_doubledGrading (f : Module.Dual 𝕜 V) :
    SymmetricAlgebra.derivAt f ∈ dualPrimitiveNeOne (doubledGrading 𝕜 V) := by
  refine mem_dualPrimitiveNeOne_of_degree _ (derivAt_mem_dualPrimitive f) (k := 2) (by norm_num)
    fun j hj x hx => ?_
  unfold doubledGrading at hx
  split_ifs at hx with hje
  · refine SymmetricAlgebra.apply_eq_zero_of_leibniz (SymmetricAlgebra.derivAt_mul f) ?_ hx
    obtain ⟨i, rfl⟩ := hje
    omega
  · rw [(Submodule.mem_bot 𝕜).mp hx, map_zero]

/-- With the generators of `S(ℚ)` in degree two, `P'` is not zero. -/
theorem dualPrimitiveNeOne_doubledGrading_ne_bot :
    dualPrimitiveNeOne (doubledGrading ℚ ℚ) ≠ ⊥ := by
  intro h
  have h1 := derivAt_mem_dualPrimitiveNeOne_doubledGrading (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  rw [h, Submodule.mem_bot] at h1
  have h2 := congrArg (fun a : Module.Dual ℚ (SymmetricAlgebra ℚ ℚ) =>
    a (SymmetricAlgebra.ι ℚ ℚ 1)) h1
  simp only [SymmetricAlgebra.derivAt_ι, LinearMap.id_apply, LinearMap.zero_apply] at h2
  exact one_ne_zero h2

end Symmetric

end Bialgebra.GradedDualPrimitiveSanity
