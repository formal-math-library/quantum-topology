import Canon.Lemmas.FusionMat.FibonacciRules
import Canon.Lemmas.Grothendieck.SimpleClassBasis
import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.ModularData.Integrality
import Canon.Lemmas.ModularData.SMatrix
import Canon.Lemmas.TensorCat.ClassFusion
import Canon.Lemmas.TensorCat.FusionRules
import Canon.Lemmas.TensorCat.FusionSubcategory
import Canon.Lemmas.TensorCat.FusionSystem
import Canon.Lemmas.TensorCat.Premodular
import Canon.Lemmas.TensorCat.VecG.Fusion
import Canon.TensorCat.FPdim
import Canon.TensorCat.Verlinde
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum.Basic

/-!
# Tests for fusion characters and fusion matrices

All categories are fusion categories over an algebraically closed field.

* In every such category: the zero function and a function with an idempotent value other
  than `1` at the unit class are not fusion characters, and a non-zero function with the
  product rule and values in a field is one; characters compose with homomorphisms of
  semirings; if objects `L i` realise fusion rules `N`, the characters of the category are the
  characters of the rules, and the fusion matrices have the entries `N`.
* Characters are the homomorphisms of rings out of a ring with a basis of the classes of
  simple objects and the fusion multiplicities as structure constants, and so out of the
  Grothendieck ring of the category; their values in a field are integral; the
  Frobenius–Perron dimension is the only real character without negative values; distinct
  characters of a braided fusion category are orthogonal.
* The categories `Vec_G^ω` of a finite group `G`: the characters are the multiplicative
  functions on `G`, whatever the cocycle; the powers of `2` in `ZMod 7` for the cyclic group of
  order three; the indicator function of the unit class is not a character for the group with
  two elements.  The fusion matrix of `g` is the permutation matrix of the left translation by
  `g`; it is not symmetric for a generator of the cyclic group of order three.
* The Fibonacci categories: the characters are the solutions of `x * x = 1 + x`; the golden
  ratio gives a real one, and there is none with integral values; the fusion matrix of `τ`
  and its eigenvector with the golden ratio as eigenvalue.
* In a braided fusion category with a twist, the dimensions of the simple objects form a
  fusion character, and so does each row of the S-matrix divided by the dimension of its
  object; the S-matrix intertwines the fusion matrices with diagonal matrices.  In a modular
  category these rows are pairwise distinct and are all the characters with values in the
  ground field: there are as many as classes of simple objects.
* The fusion matrix of the unit class is the identity matrix, the fusion matrices multiply as
  the classes do, the fusion matrix of the dual class is the transposed matrix, the fusion
  matrix of `y` is the matrix of the multiplication by `y` in the Grothendieck ring, the row
  of the unit class marks the dual class, and a character is a common eigenvector of the
  fusion matrices.  In a braided fusion category the fusion matrices commute, are normal and
  have the symmetries `N_{yz}^w = N_{zy}^w = N_{y^* z^*}^{w^*}`.
-/

namespace TensorCat

universe w v u t

open CategoryTheory MonoidalCategory Finset

/-! ### Fusion characters of an arbitrary fusion category -/

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C] [Fintype (SimpleClass C)] {R : Type*}
  [CommSemiring R]

/-- The zero function is not a fusion character. -/
theorem not_isFusionCharacter_zero [Nontrivial R] :
    ¬ IsFusionCharacter k (0 : SimpleClass C → R) :=
  fun h => zero_ne_one h.1

/-- A function that satisfies the product rule and is not zero need not be a fusion character
when the values do not lie in a domain: the function with the single idempotent value `(1, 0)`
of `ℤ × ℤ` is not a fusion character, of any fusion category. -/
theorem not_isFusionCharacter_idempotent (k : Type w) [Field k] [IsAlgClosed k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]
    [Fintype (SimpleClass C)] :
    ¬ IsFusionCharacter k (fun _ : SimpleClass C => ((1, 0) : ℤ × ℤ)) := by
  intro h
  have h1 : ((1, 0) : ℤ × ℤ).2 = (1 : ℤ × ℤ).2 := congrArg Prod.snd h.1
  exact zero_ne_one h1

variable {k}

/-- The composite of a fusion character with a homomorphism of semirings is a fusion
character. -/
theorem IsFusionCharacter.map {R' : Type*} [CommSemiring R'] {χ : SimpleClass C → R}
    (h : IsFusionCharacter k χ) (f : R →+* R') : IsFusionCharacter k fun a => f (χ a) := by
  refine ⟨?_, fun a b => ?_⟩
  · change f (χ (SimpleClass.unit k C)) = 1
    rw [h.1, map_one]
  · change f (χ a) * f (χ b) = ∑ c, (fusionCoeff k a.out b.out c.out : R') * f (χ c)
    rw [← map_mul, h.2 a b, map_sum]
    exact sum_congr rfl fun c _ => by rw [map_mul, map_natCast]

/-- If objects `L i` realise fusion rules `N` in a fusion category, the fusion characters of
the category are the characters of the rules: the functions `χ` on the classes with the value
`1` at the class of `L 0` and with `χ (L i) * χ (L j) = ∑ l, N i j l * χ (L l)`. -/
theorem RealisesFusionRules.isFusionCharacter_iff {ι : Type t} [Zero ι] [Fintype ι]
    {N : ι → ι → ι → ℕ} {L : ι → C} (h : RealisesFusionRules k N L) (χ : SimpleClass C → R) :
    IsFusionCharacter k χ ↔ χ (h.toSimpleClass 0) = 1 ∧ ∀ i j : ι,
      χ (h.toSimpleClass i) * χ (h.toSimpleClass j) =
        ∑ l, (N i j l : R) * χ (h.toSimpleClass l) := by
  rw [IsFusionCharacter, ← h.toSimpleClass_zero]
  refine and_congr Iff.rfl ⟨fun H i j => ?_, fun H a b => ?_⟩
  · rw [H, ← h.sum_toSimpleClass]
    exact sum_congr rfl fun l _ => by rw [h.fusionCoeff_out_toSimpleClass]
  · obtain ⟨i, rfl⟩ := h.toSimpleClass_bijective.2 a
    obtain ⟨j, rfl⟩ := h.toSimpleClass_bijective.2 b
    rw [H, ← h.sum_toSimpleClass]
    exact sum_congr rfl fun l _ => by rw [h.fusionCoeff_out_toSimpleClass]

/-- Fusion characters are the homomorphisms of rings out of the fusion ring, restricted to its
basis: if a ring `A` has a `ℤ`-basis `b` indexed by the classes of simple objects, with the
value `1` at the unit class and with `b a * b a' = ∑ c, N_{aa'}^c • b c`, then `χ` is a fusion
character exactly when some homomorphism of rings from `A` takes the value `χ a` at `b a` for
every class `a`. -/
theorem isFusionCharacter_iff_exists_ringHom {A : Type*} [Ring A] {R : Type*} [CommRing R]
    (b : Module.Basis (SimpleClass C) ℤ A) (hone : b (SimpleClass.unit k C) = 1)
    (hN : ∀ i j, b i * b j = ∑ l, (fusionCoeff k i.out j.out l.out : ℤ) • b l)
    (χ : SimpleClass C → R) :
    IsFusionCharacter k χ ↔ ∃ f : A →+* R, ∀ i, f (b i) = χ i := by
  constructor
  · rintro ⟨h1, h2⟩
    let g : A →ₗ[ℤ] R := b.constr ℤ χ
    have hg : ∀ i, g (b i) = χ i := fun i => b.constr_basis ℤ χ i
    have hmul : ∀ x y, g (x * y) = g x * g y := by
      have : (LinearMap.mul ℤ A).compr₂ g = (LinearMap.mul ℤ R).compl₁₂ g g := by
        refine LinearMap.ext_basis b b fun i j => ?_
        simp only [LinearMap.compr₂_apply, LinearMap.mul_apply', LinearMap.compl₁₂_apply, hg]
        rw [hN, map_sum, h2]
        exact sum_congr rfl fun l _ => by
          rw [map_zsmul, hg, zsmul_eq_mul]; norm_cast
      intro x y
      exact congrArg (fun F => F x y) this
    refine ⟨{ toFun := g, map_one' := by rw [← hone, hg, h1], map_mul' := hmul,
              map_zero' := map_zero g, map_add' := map_add g }, hg⟩
  · rintro ⟨f, hf⟩
    refine ⟨by rw [← hf, hone, map_one], fun i j => ?_⟩
    rw [← hf i, ← hf j, ← map_mul, hN, map_sum]
    exact sum_congr rfl fun l _ => by
      rw [map_zsmul, hf, zsmul_eq_mul]; norm_cast

/-- The values of a fusion character with values in a field are integral over `ℤ`. -/
theorem IsFusionCharacter.isIntegral {K : Type*} [Field K] {χ : SimpleClass C → K}
    (h : IsFusionCharacter k χ) (a : SimpleClass C) : IsIntegral ℤ (χ a) := by
  refine ModularData.isIntegral_of_mul_eq_sum h.2 (fun h0 => ?_) a
  have h1 := h.1
  rw [h0] at h1
  exact zero_ne_one h1

variable (k) {K : Type*} [Field K]

/-- A function with values in a field that satisfies the product rule of a fusion character
takes the value `1` at the unit class exactly when it is not the zero function. -/
theorem isFusionCharacter_iff_ne_zero (χ : SimpleClass C → K) :
    IsFusionCharacter k χ ↔ χ ≠ 0 ∧ ∀ a b : SimpleClass C,
      χ a * χ b = ∑ c : SimpleClass C, (fusionCoeff k a.out b.out c.out : K) * χ c := by
  classical
  have hunit := SimpleClass.fusionCoeff_unit_left k (C := C)
    (fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun h0 => ?_, h2⟩
    rw [h0] at h1
    exact zero_ne_one h1
  · rintro ⟨h0, h2⟩
    refine ⟨?_, h2⟩
    obtain ⟨a, ha⟩ := Function.ne_iff.mp h0
    have := h2 (SimpleClass.unit k C) a
    rw [sum_eq_single a (fun c _ hc => by simp [hunit, Ne.symm hc])
      (fun h => absurd (mem_univ _) h)] at this
    simp only [hunit, if_true, Nat.cast_one, one_mul] at this
    exact mul_right_cancel₀ ha (this.trans (one_mul _).symm)

/-- Fusion characters are the characters of the Grothendieck ring: `χ` is a fusion character
exactly when some homomorphism of rings from the Grothendieck ring of the category takes the
value `χ a` at the class of the simple objects of `a`, for every class `a` of simple
objects. -/
theorem isFusionCharacter_iff_exists_ringHom_grothendieckRing {R : Type*} [CommRing R]
    (χ : SimpleClass C → R) :
    IsFusionCharacter k χ ↔
      ∃ f : GrothendieckRing C →+* R, ∀ a : SimpleClass C, f (GrothendieckRing.mk a.out) = χ a := by
  obtain ⟨b, hb⟩ := GrothendieckRing.exists_basis_simpleClass k (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  have hone : b (SimpleClass.unit k C) = 1 := by
    rw [hb, GrothendieckRing.mk_eq_of_iso e, GrothendieckRing.mk_unit]
  have hN : ∀ i j, b i * b j = ∑ l, (fusionCoeff k i.out j.out l.out : ℤ) • b l := by
    intro i j
    simp only [hb]
    exact GrothendieckRing.mk_out_mul_mk_out k i j
  rw [isFusionCharacter_iff_exists_ringHom b hone hN χ]
  simp only [hb]

/-- The Frobenius–Perron dimensions of the simple objects form a real fusion character. -/
theorem isFusionCharacter_FPdim : IsFusionCharacter k fun a : SimpleClass C => FPdim a.out := by
  rw [isFusionCharacter_iff_exists_ringHom_grothendieckRing]
  obtain ⟨f, hf⟩ :=
    GrothendieckRing.exists_ringHom_eq_perronEigenvalue_mk_of_isFusion k (C := C)
  exact ⟨f, fun a => hf a.out⟩

variable {k}

/-- The Frobenius–Perron dimension is the only real fusion character that has no negative
value. -/
theorem IsFusionCharacter.eq_FPdim_of_nonneg {χ : SimpleClass C → ℝ}
    (h : IsFusionCharacter k χ) (h0 : ∀ a, 0 ≤ χ a) (a : SimpleClass C) :
    χ a = FPdim a.out := by
  obtain ⟨f, hf⟩ := (isFusionCharacter_iff_exists_ringHom_grothendieckRing k χ).1 h
  have hpos : ∀ X : C, Simple X → 0 ≤ f (GrothendieckRing.mk X) := by
    intro X hX
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
    rw [← GrothendieckRing.mk_eq_of_iso e, hf]
    exact h0 _
  rw [← hf]
  exact (GrothendieckRing.perronEigenvalue_mk_eq_of_ringHom_nonneg k f hpos a.out).symm

/-- Two distinct fusion characters of a braided fusion category, with values in a field, are
orthogonal: `∑ x, χ₁ x * χ₂ x* = 0`, the sum being over the classes `x` of simple objects,
with dual classes `x*`. -/
theorem IsFusionCharacter.sum_mul_dual_eq_zero [BraidedCategory C] {χ₁ χ₂ : SimpleClass C → K}
    (h₁ : IsFusionCharacter k χ₁) (h₂ : IsFusionCharacter k χ₂) (hne : χ₁ ≠ χ₂) :
    ∑ x : SimpleClass C, χ₁ x * χ₂ (SimpleClass.dual k x) = 0 :=
  ModularData.sum_mul_dual_eq_zero_of_ne (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out) h₁.2 h₂.2 hne

end General

/-! ### Fusion characters of the categories of graded vector spaces -/

section VecG

variable {k : Type w} [Field k] [IsAlgClosed k] {G : Type v} [Group G] [Fintype G]
  [DecidableEq G] (ω : groupCohomology.mulCocycles₃ G kˣ) [Fintype (SimpleClass (VecG k ω))]
  {R : Type*} [CommSemiring R]

/-- The fusion characters of the category `Vec_G^ω` of a finite group `G`, for any 3-cocycle
`ω`, are the multiplicative functions on `G` with the value `1` at the unit element. -/
theorem isFusionCharacter_vecG_iff (χ : SimpleClass (VecG k ω) → R) :
    IsFusionCharacter k χ ↔ χ (VecG.simpleClassEquiv k ω 1) = 1 ∧ ∀ g h : G,
      χ (VecG.simpleClassEquiv k ω g) * χ (VecG.simpleClassEquiv k ω h) =
        χ (VecG.simpleClassEquiv k ω (g * h)) := by
  rw [IsFusionCharacter, VecG.unit_eq_simpleClassEquiv_one]
  have key : ∀ g h : G, ∑ c : SimpleClass (VecG k ω),
      (fusionCoeff k (VecG.simpleClassEquiv k ω g).out (VecG.simpleClassEquiv k ω h).out
        c.out : R) * χ c = χ (VecG.simpleClassEquiv k ω (g * h)) := by
    intro g h
    rw [← VecG.sum_simpleClassEquiv]
    simp only [VecG.fusionCoeff_out_simpleClassEquiv, Nat.cast_ite, Nat.cast_one,
      Nat.cast_zero, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  refine and_congr Iff.rfl ⟨fun H g h => by rw [H, key], fun H a b => ?_⟩
  obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv k ω).surjective a
  obtain ⟨h, rfl⟩ := (VecG.simpleClassEquiv k ω).surjective b
  rw [H, key]

/-- A homomorphism from a finite group `G` to the multiplicative monoid of a commutative
semiring gives a fusion character of `Vec_G^ω`. -/
theorem isFusionCharacter_vecG_monoidHom (f : G →* R) :
    IsFusionCharacter k fun c : SimpleClass (VecG k ω) =>
      f ((VecG.simpleClassEquiv k ω).symm c) := by
  rw [isFusionCharacter_vecG_iff]
  simp

/-- The powers `1, 2, 4` of the element `2` of order three of `ZMod 7` form a fusion character
of the category `Vec_G^ω` of the cyclic group of order three, for any 3-cocycle. -/
theorem isFusionCharacter_vecG_zmod {k : Type w} [Field k] [IsAlgClosed k]
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) kˣ)
    [Fintype (SimpleClass (VecG k ω))] :
    IsFusionCharacter k fun c : SimpleClass (VecG k ω) =>
      (2 : ZMod 7) ^ (Multiplicative.toAdd ((VecG.simpleClassEquiv k ω).symm c)).val := by
  rw [isFusionCharacter_vecG_iff]
  simp only [Equiv.symm_apply_apply]
  decide

/-- A function with the value `1` at the unit class that is not multiplicative is not a fusion
character: for the group with two elements, the indicator function of the unit class. -/
theorem not_isFusionCharacter_vecG_indicator {k : Type w} [Field k] [IsAlgClosed k]
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 2)) kˣ)
    [Fintype (SimpleClass (VecG k ω))] :
    ¬ IsFusionCharacter k fun c : SimpleClass (VecG k ω) =>
      if (VecG.simpleClassEquiv k ω).symm c = 1 then (1 : ℤ) else 0 := by
  rw [isFusionCharacter_vecG_iff]
  simp only [Equiv.symm_apply_apply]
  decide

end VecG

/-! ### Fusion characters of the Fibonacci categories -/

section Fibonacci

open FSymbol.Fibonacci

attribute [local instance] Fib.isFusion

variable {k : Type w} [Field k] [IsAlgClosed k] (d : Datum k) [Fintype (SimpleClass (Fib d))]

/-- The fusion characters of a Fibonacci category, with the unit class `1` and the class `τ`
of the other simple object: the functions with `χ 1 = 1` and `χ τ * χ τ = 1 + χ τ`. -/
theorem isFusionCharacter_fib_iff {R : Type*} [CommSemiring R] (χ : SimpleClass (Fib d) → R) :
    IsFusionCharacter k χ ↔ χ ((Fib.hasFusionRules d).toSimpleClass 0) = 1 ∧
      χ ((Fib.hasFusionRules d).toSimpleClass 1) * χ ((Fib.hasFusionRules d).toSimpleClass 1) =
        1 + χ ((Fib.hasFusionRules d).toSimpleClass 1) := by
  rw [(Fib.hasFusionRules d).isFusionCharacter_iff]
  have e : ∀ l : Fin 2, FusionRules.fibonacci 1 1 l = 1 := by decide
  constructor
  · rintro ⟨h0, H⟩
    have h0' : χ ((Fib.hasFusionRules d).toSimpleClass 0) = 1 := h0
    refine ⟨h0', ?_⟩
    have h11 := H 1 1
    rw [Fin.sum_univ_two, e, e, Nat.cast_one, one_mul, one_mul, h0'] at h11
    exact h11
  · rintro ⟨h0, h1⟩
    refine ⟨h0, ?_⟩
    generalize hx : χ ((Fib.hasFusionRules d).toSimpleClass 1) = x at h1
    have hχ : ∀ l : Fin 2, χ ((Fib.hasFusionRules d).toSimpleClass l) = ![1, x] l := by
      intro l
      fin_cases l
      exacts [h0, hx]
    intro i j
    simp only [hχ]
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, FusionRules.fibonacci, h1]

/-- The function with the value `1` at the unit class and the golden ratio at the class `τ` is
a real fusion character of every Fibonacci category. -/
theorem isFusionCharacter_fib_goldenRatio :
    IsFusionCharacter k fun c : SimpleClass (Fib d) =>
      ![1, Real.goldenRatio] ((Fib.hasFusionRules d).simpleClassEquiv.symm c) := by
  have hs : ∀ i, (Fib.hasFusionRules d).simpleClassEquiv.symm
      ((Fib.hasFusionRules d).toSimpleClass i) = i :=
    fun i => (Fib.hasFusionRules d).simpleClassEquiv.symm_apply_apply i
  rw [isFusionCharacter_fib_iff]
  simp only [hs]
  refine ⟨by simp, ?_⟩
  simp only [Matrix.cons_val_one, Matrix.cons_val_zero]
  linear_combination Real.goldenRatio_sq

/-- A Fibonacci category has no fusion character with integral values: the equation
`x * x = 1 + x` has no integral solution. -/
theorem not_exists_isFusionCharacter_fib_int :
    ¬ ∃ χ : SimpleClass (Fib d) → ℤ, IsFusionCharacter k χ := by
  rintro ⟨χ, h⟩
  rw [isFusionCharacter_fib_iff] at h
  obtain ⟨-, h⟩ := h
  have h2 : χ ((Fib.hasFusionRules d).toSimpleClass 1) *
      (χ ((Fib.hasFusionRules d).toSimpleClass 1) - 1) = 1 := by linear_combination h
  have hunit : IsUnit (χ ((Fib.hasFusionRules d).toSimpleClass 1)) := IsUnit.of_mul_eq_one _ h2
  rcases Int.isUnit_iff.mp hunit with h1 | h1 <;> rw [h1] at h2 <;> norm_num at h2

end Fibonacci

/-! ### Fusion characters of a braided fusion category with a twist -/

section Premodular

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] [IsFusion k C]
  [Fintype (SimpleClass C)] (θ : 𝟭 C ≅ 𝟭 C)

/-- In a braided fusion category with a twist, the dimensions of the simple objects form a
fusion character. -/
theorem isFusionCharacter_ribbonScalarDim (hθ : IsTwist θ) :
    IsFusionCharacter k fun a : SimpleClass C => ribbonScalarDim k θ a.out :=
  ⟨ribbonScalarDim_unit_out k θ hθ,
    ModularData.dim_mul_dim_eq_sum (sMatrix_mul_sMatrix k θ hθ) (sMatrix_symm k θ)
      (sMatrix_unit_right k θ) (ribbonScalarDim_unit_out k θ hθ)⟩

/-- In a braided fusion category with a twist, the row of the S-matrix of a simple object,
divided by the dimension of that object, is a fusion character. -/
theorem isFusionCharacter_sMatrix_div (hθ : IsTwist θ) (x : SimpleClass C) :
    IsFusionCharacter k fun a : SimpleClass C =>
      sMatrix k θ x a / ribbonScalarDim k θ x.out := by
  have hd := ribbonScalarDim_ne_zero k θ x.out
  refine ⟨?_, fun a b => ?_⟩
  · change sMatrix k θ x (SimpleClass.unit k C) / ribbonScalarDim k θ x.out = 1
    rw [sMatrix_unit_right, div_self hd]
  change sMatrix k θ x a / ribbonScalarDim k θ x.out *
      (sMatrix k θ x b / ribbonScalarDim k θ x.out) =
    ∑ c, (fusionCoeff k a.out b.out c.out : k) * (sMatrix k θ x c / ribbonScalarDim k θ x.out)
  rw [div_mul_div_comm, sMatrix_mul_sMatrix k θ hθ, mul_div_mul_left _ _ hd, sum_div]
  exact sum_congr rfl fun c _ => by rw [mul_div_assoc]

/-- In a braided fusion category with a twist, the S-matrix intertwines the fusion matrix of
a class `y` with the diagonal matrix of the values `S x y / d x`: its rows are eigenvectors of
the fusion matrices. -/
theorem sMatrix_mul_fusionMatrix [DecidableEq (SimpleClass C)] (hθ : IsTwist θ)
    (y : SimpleClass C) :
    sMatrix k θ * fusionMatrix k k y =
      Matrix.diagonal (fun x => sMatrix k θ x y / ribbonScalarDim k θ x.out) * sMatrix k θ :=
  ModularData.S_mul_fusionMatrix (sMatrix_mul_sMatrix k θ hθ)
    (fun x => ribbonScalarDim_ne_zero k θ x.out) y

/-- In a modular category the fusion characters with values in the ground field are the rows
of the S-matrix divided by the dimensions of their objects, and no others. -/
theorem isFusionCharacter_iff_exists_sMatrix_div (hθ : IsModular k θ) (χ : SimpleClass C → k) :
    IsFusionCharacter k χ ↔
      ∃ x : SimpleClass C, ∀ a, χ a = sMatrix k θ x a / ribbonScalarDim k θ x.out := by
  classical
  obtain ⟨⟨-, hR⟩, _, hnd⟩ := hθ
  have hdet : IsUnit (sMatrix k θ).det :=
    isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hnd)
  constructor
  · intro h
    refine ModularData.exists_eq_S_div_of_mul_eq_sum hdet (SimpleClass.dual_involutive k)
      (SimpleClass.fusionCoeff_dual_frobenius k)
      (fun x y z => fusionCoeff_comm k x.out y.out z.out) (sMatrix_mul_sMatrix k θ hR.1)
      (fun x => ribbonScalarDim_ne_zero k θ x.out) h.2 fun h0 => ?_
    have h1 := h.1
    rw [h0] at h1
    exact zero_ne_one h1
  · rintro ⟨x, hx⟩
    rw [show χ = fun a => sMatrix k θ x a / ribbonScalarDim k θ x.out from funext hx]
    exact isFusionCharacter_sMatrix_div k θ hR.1 x

/-- In a modular category the rows of the S-matrix divided by the dimensions of their objects
are pairwise distinct. -/
theorem injective_sMatrix_div (hθ : IsModular k θ) :
    Function.Injective fun (x a : SimpleClass C) =>
      sMatrix k θ x a / ribbonScalarDim k θ x.out := by
  classical
  obtain ⟨-, _, hnd⟩ := hθ
  exact ModularData.injective_div_of_isUnit_det
    (isUnit_iff_ne_zero.mpr (Matrix.nondegenerate_iff_det_ne_zero.mp hnd))
    (fun x => ribbonScalarDim_ne_zero k θ x.out)

/-- A modular category has as many fusion characters with values in the ground field as
classes of simple objects. -/
theorem natCard_isFusionCharacter_of_isModular (hθ : IsModular k θ) :
    Nat.card {χ : SimpleClass C → k // IsFusionCharacter k χ} = Fintype.card (SimpleClass C) := by
  rw [← Nat.card_eq_fintype_card]
  refine (Nat.card_congr (Equiv.ofBijective (fun x : SimpleClass C =>
    (⟨fun a => sMatrix k θ x a / ribbonScalarDim k θ x.out,
      isFusionCharacter_sMatrix_div k θ hθ.1.2.1 x⟩ :
        {χ : SimpleClass C → k // IsFusionCharacter k χ})) ⟨?_, ?_⟩)).symm
  · intro x y h
    exact injective_sMatrix_div k θ hθ (congrArg Subtype.val h)
  · rintro ⟨χ, hχ⟩
    obtain ⟨x, hx⟩ := (isFusionCharacter_iff_exists_sMatrix_div k θ hθ χ).1 hχ
    exact ⟨x, Subtype.ext (funext fun a => (hx a).symm)⟩

end Premodular

/-! ### Fusion matrices -/

section Matrix

variable (k : Type w) [Field k] [IsAlgClosed k] (R : Type*) {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The entry of the fusion matrix of `y` in row `w` and column `z` is the multiplicity of `w`
in the product of `y` and `z`. -/
theorem fusionMatrix_apply [NatCast R] (y w z : SimpleClass C) :
    fusionMatrix k R y w z = (fusionCoeff k y.out z.out w.out : R) :=
  rfl

variable {k} in
/-- If objects `L i` realise fusion rules `N`, the fusion matrix of the class of `L y` has the
entry `N y z w` in the row of `L w` and the column of `L z`. -/
theorem RealisesFusionRules.fusionMatrix_apply [NatCast R] {ι : Type t} [Zero ι]
    {N : ι → ι → ι → ℕ} {L : ι → C} (h : RealisesFusionRules k N L) (y w z : ι) :
    fusionMatrix k R (h.toSimpleClass y) (h.toSimpleClass w) (h.toSimpleClass z) =
      (N y z w : R) := by
  rw [TensorCat.fusionMatrix_apply, h.fusionCoeff_out_toSimpleClass]

/-- The fusion matrix of the class of `g` in `Vec_G^ω` is the permutation matrix of the left
translation by `g`: its entry in the row of `w` and the column of `z` is `1` if `g z = w`, and
`0` otherwise. -/
theorem fusionMatrix_vecG_apply {k : Type w} [Field k] [IsAlgClosed k] {G : Type v} [Group G]
    [Finite G] [DecidableEq G] (ω : groupCohomology.mulCocycles₃ G kˣ) (g w z : G) :
    fusionMatrix k ℤ (VecG.simpleClassEquiv k ω g) (VecG.simpleClassEquiv k ω w)
      (VecG.simpleClassEquiv k ω z) = if g * z = w then 1 else 0 := by
  rw [fusionMatrix_apply, VecG.fusionCoeff_out_simpleClassEquiv]
  split_ifs <;> simp

/-- For the cyclic group of order three the fusion matrix of a generator is not symmetric. -/
theorem fusionMatrix_vecG_zmod_ne_transpose {k : Type w} [Field k] [IsAlgClosed k]
    (ω : groupCohomology.mulCocycles₃ (Multiplicative (ZMod 3)) kˣ) :
    fusionMatrix k ℤ (VecG.simpleClassEquiv k ω (Multiplicative.ofAdd 1)) ≠
      (fusionMatrix k ℤ (VecG.simpleClassEquiv k ω (Multiplicative.ofAdd 1))).transpose := by
  intro h
  have h1 := congrFun (congrFun h (VecG.simpleClassEquiv k ω (Multiplicative.ofAdd 1)))
    (VecG.simpleClassEquiv k ω 1)
  rw [Matrix.transpose_apply, fusionMatrix_vecG_apply, fusionMatrix_vecG_apply] at h1
  revert h1
  decide

section Fusion

/-- The fusion matrix of the unit class is the identity matrix. -/
theorem fusionMatrix_unit [DecidableEq (SimpleClass C)] [AddMonoidWithOne R] :
    fusionMatrix k R (SimpleClass.unit k C) = 1 := by
  ext w z
  rw [fusionMatrix_apply, SimpleClass.fusionCoeff_unit_left k
    (fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f) z w, Matrix.one_apply]
  by_cases h : w = z
  · simp [h]
  · simp [h, Ne.symm h]

/-- The fusion matrix of the dual class is the transposed matrix. -/
theorem fusionMatrix_dual [NatCast R] (y : SimpleClass C) :
    fusionMatrix k R (SimpleClass.dual k y) = (fusionMatrix k R y).transpose := by
  ext w z
  rw [Matrix.transpose_apply, fusionMatrix_apply, fusionMatrix_apply,
    SimpleClass.fusionCoeff_frobenius_of_split k
      (fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f) y w z]

/-- The fusion matrices multiply as the classes do in the fusion ring:
`N_a N_b = ∑ c, N_{ab}^c N_c`. -/
theorem fusionMatrix_mul [Fintype (SimpleClass C)] [Semiring R] (a b : SimpleClass C) :
    fusionMatrix k R a * fusionMatrix k R b =
      ∑ c, (fusionCoeff k a.out b.out c.out : R) • fusionMatrix k R c := by
  ext w z
  rw [Matrix.mul_apply, Matrix.sum_apply]
  simp only [fusionMatrix_apply, Matrix.smul_apply, smul_eq_mul]
  have h := congrArg (Nat.cast : ℕ → R) (SimpleClass.fusionCoeff_assoc_of_split k
    (fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f) a b z w)
  simp only [Nat.cast_sum, Nat.cast_mul] at h
  rw [h]
  exact sum_congr rfl fun e _ => Nat.cast_comm _ _

/-- In a braided fusion category the fusion matrices commute with one another. -/
theorem fusionMatrix_mul_comm [BraidedCategory C] [Fintype (SimpleClass C)] [Semiring R]
    (a b : SimpleClass C) :
    fusionMatrix k R a * fusionMatrix k R b = fusionMatrix k R b * fusionMatrix k R a := by
  rw [fusionMatrix_mul, fusionMatrix_mul]
  exact sum_congr rfl fun c _ => by rw [fusionCoeff_comm k a.out b.out c.out]

/-- In a braided fusion category the fusion matrices are normal: each commutes with its
transpose. -/
theorem fusionMatrix_mul_transpose_comm [BraidedCategory C] [Fintype (SimpleClass C)]
    [Semiring R] (y : SimpleClass C) :
    fusionMatrix k R y * (fusionMatrix k R y).transpose =
      (fusionMatrix k R y).transpose * fusionMatrix k R y := by
  rw [← fusionMatrix_dual]
  exact fusionMatrix_mul_comm k R _ _

/-- The column `z` of the fusion matrix of `y` holds the coordinates of the product of the
classes of `y` and `z` in the Grothendieck ring of the category, in the basis of the classes
of the simple objects: the fusion matrix of `y` is the matrix of the multiplication by `y` on
the left. -/
theorem mk_out_mul_mk_out_eq_sum_fusionMatrix [Fintype (SimpleClass C)] (y z : SimpleClass C) :
    (GrothendieckRing.mk y.out * GrothendieckRing.mk z.out : GrothendieckRing C) =
      ∑ w : SimpleClass C, fusionMatrix k ℤ y w z • GrothendieckRing.mk w.out :=
  GrothendieckRing.mk_out_mul_mk_out k y z

/-- The row of the unit class of the fusion matrix of `y` has the entry `1` in the column of
the dual class of `y`, and `0` elsewhere: `N_{yz}^1 = δ_{z, y^*}`. -/
theorem fusionMatrix_unit_row [DecidableEq (SimpleClass C)] [AddMonoidWithOne R]
    (y z : SimpleClass C) :
    fusionMatrix k R y (SimpleClass.unit k C) z = if z = SimpleClass.dual k y then 1 else 0 := by
  rw [fusionMatrix_apply, SimpleClass.fusionCoeff_unit_of_split k
    (fun X hX f => IsLocallyFinite.exists_eq_smul_id_of_simple k X hX f) y z]
  split_ifs <;> simp

/-- In a braided fusion category the entries of the fusion matrices are symmetric in the
class of the matrix and the class of the column: `N_{yz}^w = N_{zy}^w`. -/
theorem fusionMatrix_apply_comm [BraidedCategory C] [NatCast R] (y w z : SimpleClass C) :
    fusionMatrix k R y w z = fusionMatrix k R z w y := by
  rw [fusionMatrix_apply, fusionMatrix_apply, fusionCoeff_comm k y.out z.out w.out]

/-- In a braided fusion category the entries of the fusion matrices do not change when the
three classes are replaced by their dual classes: `N_{y^* z^*}^{w^*} = N_{yz}^w`. -/
theorem fusionMatrix_dual_apply_dual [BraidedCategory C] [NatCast R] (y w z : SimpleClass C) :
    fusionMatrix k R (SimpleClass.dual k y) (SimpleClass.dual k w) (SimpleClass.dual k z) =
      fusionMatrix k R y w z := by
  rw [fusionMatrix_apply, fusionMatrix_apply,
    SimpleClass.fusionCoeff_dual_frobenius k y z w,
    fusionCoeff_comm k w.out (SimpleClass.dual k z).out y.out,
    SimpleClass.fusionCoeff_dual_frobenius k (SimpleClass.dual k z) w y,
    fusionCoeff_comm k y.out (SimpleClass.dual k w).out (SimpleClass.dual k z).out,
    SimpleClass.fusionCoeff_dual_frobenius k (SimpleClass.dual k w) y (SimpleClass.dual k z),
    fusionCoeff_comm k (SimpleClass.dual k z).out (SimpleClass.dual k y).out
      (SimpleClass.dual k w).out]

end Fusion

variable {k R} in
/-- A fusion character is a common eigenvector of the fusion matrices, acting on row vectors,
with its own values as eigenvalues. -/
theorem IsFusionCharacter.vecMul_fusionMatrix [Fintype (SimpleClass C)] [CommSemiring R]
    {χ : SimpleClass C → R} (h : IsFusionCharacter k χ) (a : SimpleClass C) :
    Matrix.vecMul χ (fusionMatrix k R a) = χ a • χ := by
  ext z
  simp only [Matrix.vecMul, dotProduct, fusionMatrix_apply, Pi.smul_apply, smul_eq_mul]
  rw [h.2 a z]
  exact sum_congr rfl fun c _ => mul_comm _ _

section FibonacciMatrix

attribute [local instance] FSymbol.Fibonacci.Fib.isFusion

/-- The fusion matrix of the class `τ` of a Fibonacci category, in the basis of the unit class
and `τ`, is the matrix with rows `(0, 1)` and `(1, 1)`. -/
theorem fusionMatrix_fib_apply {k : Type w} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k)
    (i j : Fin 2) :
    fusionMatrix k ℤ ((FSymbol.Fibonacci.Fib.hasFusionRules d).toSimpleClass 1)
      ((FSymbol.Fibonacci.Fib.hasFusionRules d).toSimpleClass i)
      ((FSymbol.Fibonacci.Fib.hasFusionRules d).toSimpleClass j) = !![0, 1; 1, 1] i j := by
  rw [RealisesFusionRules.fusionMatrix_apply]
  fin_cases i <;> fin_cases j <;> rfl

/-- The golden ratio is an eigenvalue of the fusion matrix of the class `τ` of a Fibonacci
category: the row vector with the entries `1` and the golden ratio, the values of a fusion
character, is an eigenvector. -/
theorem vecMul_fusionMatrix_fib_goldenRatio {k : Type w} [Field k] [IsAlgClosed k]
    (d : FSymbol.Fibonacci.Datum k) [Fintype (SimpleClass (FSymbol.Fibonacci.Fib d))] :
    Matrix.vecMul
        (fun c => ![1, Real.goldenRatio]
          ((FSymbol.Fibonacci.Fib.hasFusionRules d).simpleClassEquiv.symm c))
        (fusionMatrix k ℝ ((FSymbol.Fibonacci.Fib.hasFusionRules d).toSimpleClass 1)) =
      Real.goldenRatio • fun c => ![1, Real.goldenRatio]
        ((FSymbol.Fibonacci.Fib.hasFusionRules d).simpleClassEquiv.symm c) := by
  have h := (isFusionCharacter_fib_goldenRatio d).vecMul_fusionMatrix
    ((FSymbol.Fibonacci.Fib.hasFusionRules d).toSimpleClass 1)
  have hs : (FSymbol.Fibonacci.Fib.hasFusionRules d).simpleClassEquiv.symm
      ((FSymbol.Fibonacci.Fib.hasFusionRules d).toSimpleClass 1) = 1 :=
    (FSymbol.Fibonacci.Fib.hasFusionRules d).simpleClassEquiv.symm_apply_apply 1
  rw [h, hs]
  rfl

end FibonacciMatrix

end Matrix

end TensorCat
