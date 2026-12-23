/-
Tests for the Verlinde theory.
-/
import Canon.Verlinde.Theory
import Canon.Verlinde.Basic.Sanity
import Canon.RootSystem.Basic.Sanity
import Canon.Lemmas.QuantumGroup.UhComp.PairMatrices
import Canon.Lemmas.Verlinde.Theory

/-!
# Tests for `Canon.Verlinde.Theory`

General facts, for every Cartan datum and every level: the property of being the Verlinde
theory is invariant under isomorphisms of theories, two theories with the property are
isomorphic, and the sphere has the Verlinde number `N_0`.

The worked example is `sl₂`, the Cartan datum `typeA 1`, at every level `k`.  The Verlinde ring
with complex coefficients is the algebra of all complex functions on the weights `0, …, k`, and
the state sum theory of this algebra is the Verlinde theory.  For every Verlinde theory `R` of
`sl₂` at level `k`: the value `R(S¹)` has dimension `k + 1`; it has a basis `V_0, …, V_k` with
`V_0` the unit, `V_1 V_{n + 1} = V_n + V_{n + 2}` and `V_{k + 1} = 0`, on which the trace is
`1` at `V_0` and `0` elsewhere; the closed surface glued from a disc, `g` handles and a reversed
disc has the Verlinde number `N_g`, which is `k + 1` for the torus and `2 ^ g` at level `1`.

Two examples of rank two, at level `1`, are `sl₃`, whose theory has three classes that multiply
as the group with three elements and the numbers `3 ^ g`, and `so₅`, with roots of two lengths,
whose theory has the Ising fusion rules and the numbers `2 ^ (g - 1) * (2 ^ g + 1)`.

What fails: the theories of two different levels are different, as are those of `sl₃` at level
`1` and `sl₂` at level `2`, and the theory of the same algebra with the trace doubled is not the
Verlinde theory.

The domain is that of the source, a simple Lie algebra: a theory has the property only for a
Cartan datum which is of finite type and indecomposable; for the affine datum of type `A₁`,
which is not the datum of a compact group, and for the datum of `sl₂ × sl₂`, no theory has it.
-/

namespace Verlinde

open QuantumGroup QuantumGroup.CartanDatum BordismB Finset
open scoped TensorProduct

/-! ### General facts -/

section general

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {R R' : TQFT 1 (ModuleCat.{0} ℂ)}

/-- The property of being the Verlinde theory is invariant under isomorphisms of theories. -/
theorem IsVerlindeTheory.of_iso (h : IsVerlindeTheory C k R) (i : R ≅ R') :
    IsVerlindeTheory C k R' := by
  obtain ⟨hf, hi, φ, h1, hm, hc⟩ := h
  obtain ⟨ψ, hψ1, hψm, hψc⟩ := TQFT.exists_linearEquiv_of_iso i
  refine ⟨hf, hi, φ.trans ψ, ?_, fun a b => ?_, fun a => ?_⟩
  · rw [LinearEquiv.trans_apply, h1, hψ1]
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, hm, hψm]
  · rw [LinearEquiv.trans_apply, hψc, hc]

/-- **The Verlinde theory is determined up to isomorphism.**  Two theories that are the Verlinde
theory of the same Lie algebra at the same level are isomorphic: an isomorphism of algebras
between their values on the circle which carries the trace to the trace is an isomorphism of
Frobenius algebras, and a two-dimensional theory is determined by its Frobenius algebra. -/
theorem IsVerlindeTheory.nonempty_iso (h : IsVerlindeTheory C k R)
    (h' : IsVerlindeTheory C k R') : Nonempty (R ≅ R') := by
  obtain ⟨-, -, φ, h1, hm, hc⟩ := h
  obtain ⟨-, -, φ', h1', hm', hc'⟩ := h'
  have hφ := TensorProduct.map_mul_of_map_one_tmul_mul R.circleMul φ.toLinearMap hm
  have hφ' := TensorProduct.map_mul_of_map_one_tmul_mul R'.circleMul φ'.toLinearMap hm'
  have hcc : R'.circleCounit ∘ₗ φ'.toLinearMap = R.circleCounit ∘ₗ φ.toLinearMap :=
    TensorProduct.linearMap_ext_one_tmul fun a => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
        hc, hc']
  refine TQFT.nonempty_iso_of_linearEquiv (φ.symm.trans φ') ?_ (fun x y => ?_) fun x => ?_
  · rw [← h1, LinearEquiv.trans_apply, φ.symm_apply_apply, h1']
  · have h2 := hφ (φ.symm x) (φ.symm y)
    have h3 := hφ' (φ.symm x) (φ.symm y)
    rw [LinearEquiv.coe_coe, φ.apply_symm_apply, φ.apply_symm_apply] at h2
    rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← h2,
      φ.symm_apply_apply]
    exact h3
  · have h4 := LinearMap.congr_fun hcc (φ.symm x)
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      φ.apply_symm_apply] at h4
    exact h4

/-- The Verlinde theory assigns to the sphere, glued from a disc and a reversed disc, the
Verlinde number `N_0`, the Frobenius trace of the unit of the Verlinde ring. -/
theorem IsVerlindeTheory.circleCounit_circleUnit (h : IsVerlindeTheory C k R) :
    R.circleCounit (R.circleUnit 1) = number C k 0 := by
  obtain ⟨-, -, φ, h1, -, hc⟩ := h
  rw [← h1, hc 1, number, pow_zero]
  rfl

/-- **The domain.**  If some theory is the Verlinde theory of `C` at some level, then `C` is of
finite type and indecomposable: it is the Cartan datum of a simple Lie algebra, the case of the
source. -/
theorem IsVerlindeTheory.isFiniteType_and_isIndecomposable (h : IsVerlindeTheory C k R) :
    C.IsFiniteType ∧ C.IsIndecomposable :=
  ⟨h.1, h.2.1⟩

/-- For a Cartan datum that is not of finite type, or not indecomposable, no theory is the
Verlinde theory, at any level. -/
theorem not_isVerlindeTheory_of_not (C : CartanDatum I) (k : ℕ)
    (h : ¬(C.IsFiniteType ∧ C.IsIndecomposable)) (R : TQFT 1 (ModuleCat.{0} ℂ)) :
    ¬ IsVerlindeTheory C k R :=
  fun hR => h hR.isFiniteType_and_isIndecomposable

/-- For a simple Lie algebra, a theory is the Verlinde theory exactly when its value on the
circle carries a basis-free copy of the complexified Verlinde ring: a linear isomorphism from
`ℂ ⊗ Ver_k` which preserves the unit, the product and the trace. -/
theorem isVerlindeTheory_iff_of_isFiniteType_of_isIndecomposable (hf : C.IsFiniteType)
    (hi : C.IsIndecomposable) :
    IsVerlindeTheory C k R ↔ ∃ φ : ℂ ⊗[ℤ] ring C k ≃ₗ[ℂ] R.obj circle,
      φ (1 ⊗ₜ 1) = R.circleUnit 1 ∧
      (∀ a b : ring C k, φ (1 ⊗ₜ (a * b)) = R.circleMul (φ (1 ⊗ₜ a) ⊗ₜ φ (1 ⊗ₜ b))) ∧
      ∀ a : ring C k, R.circleCounit (φ (1 ⊗ₜ a)) = Coalgebra.counit (R := ℂ) a.1 :=
  ⟨fun h => h.2.2, fun h => ⟨hf, hi, h⟩⟩

end general

/-! ### Theories of a Verlinde ring that spans the algebra of functions

When `z ⊗ a ↦ z • a` identifies the Verlinde ring with complex coefficients with the algebra of
all complex functions on the weights, as it does in the examples below, the state sum theory of
this algebra is the Verlinde theory, and every Verlinde theory assigns the Verlinde numbers to
the closed surfaces. -/

section spanning

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : ℕ}
  {R : TQFT 1 (ModuleCat.{0} ℂ)} {e : ℂ ⊗[ℤ] ring C k ≃ₗ[ℂ] complexification C k}

/-- The state sum theory of the complexified Verlinde ring, which sends a surface to the product
of the inputs of each component, times the handle element to the power of the genus,
comultiplied to the outputs, is the Verlinde theory, when the ring spans that algebra. -/
theorem isVerlindeTheory_stateSumTQFT_of_linearEquiv (hf : C.IsFiniteType)
    (hi : C.IsIndecomposable) (he : ∀ (z : ℂ) (a : ring C k), e (z ⊗ₜ a) = z • a.1) :
    IsVerlindeTheory C k (stateSumTQFT genusData ℂ (complexification C k)) := by
  obtain ⟨ψ, hψ⟩ := exists_isHom_stateSumTQFT genusData ℂ (complexification C k)
  refine ⟨hf, hi, e.trans ψ.symm, ?_, fun a b => ?_, fun a => ?_⟩
  · rw [LinearEquiv.trans_apply, he, one_smul]
    exact TQFT.symm_apply_one hψ
  · rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply, LinearEquiv.trans_apply, he, he, he,
      one_smul, one_smul, one_smul]
    exact TQFT.symm_apply_mul hψ _ _
  · rw [LinearEquiv.trans_apply, he, one_smul]
    exact TQFT.circleCounit_symm_apply hψ _

/-- The value on the circle of a Verlinde theory, with the product, the unit, the coproduct and
the counit that the theory induces, is isomorphic as a Frobenius algebra to the algebra of the
complex functions on the weights with the projector traces, when the ring spans that algebra. -/
theorem IsVerlindeTheory.exists_isHom_of_linearEquiv (h : IsVerlindeTheory C k R)
    (he : ∀ (z : ℂ) (a : ring C k), e (z ⊗ₜ a) = z • a.1) :
    ∃ ψ : R.obj circle ≃ₗ[ℂ] complexification C k,
      FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
        (LinearMap.mul' ℂ (complexification C k))
        (Algebra.linearMap ℂ (complexification C k)) Coalgebra.comul Coalgebra.counit
        ψ.toLinearMap := by
  obtain ⟨-, -, φ, h1, hm, hc⟩ := h
  obtain ⟨ψ, hψ, -⟩ := TQFT.exists_isHom_of_tensor_linearEquiv (ring C k) e he φ h1 hm hc
  exact ⟨ψ, hψ⟩

/-- The value on the circle of a Verlinde theory has one dimension for each weight of level at
most `k`, when the ring spans the algebra of functions on them. -/
theorem IsVerlindeTheory.finrank_of_linearEquiv (h : IsVerlindeTheory C k R)
    (he : ∀ (z : ℂ) (a : ring C k), e (z ⊗ₜ a) = z • a.1) :
    Module.finrank ℂ (R.obj circle) = (levelWeights C k).card := by
  obtain ⟨ψ, -⟩ := h.exists_isHom_of_linearEquiv he
  rw [ψ.finrank_eq, finrank_algebra]

/-- A Verlinde theory assigns the Verlinde number `N_g` to the closed surface of genus `g` glued
from a disc, `g` handles and a reversed disc, when the ring spans the algebra of functions on
the weights. -/
theorem IsVerlindeTheory.circleCounit_handle_pow_of_linearEquiv (h : IsVerlindeTheory C k R)
    (he : ∀ (z : ℂ) (a : ring C k), e (z ⊗ₜ a) = z • a.1) (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      number C k g := by
  obtain ⟨ψ, hψ⟩ := h.exists_isHom_of_linearEquiv he
  exact TQFT.circleCounit_handle_pow hψ g

end spanning

/-! ### The Verlinde theory of `sl₂` -/

/-- The Verlinde ring of `sl₂` with complex coefficients is the algebra of all complex functions
on the weights of level at most `k`: the map `z ⊗ a ↦ z • a` is a linear isomorphism. -/
theorem exists_linearEquiv_complexification_typeA1 (k : ℕ) :
    ∃ e : ℂ ⊗[ℤ] ring (typeA 1) k ≃ₗ[ℂ] complexification (typeA 1) k,
      ∀ (z : ℂ) (a : ring (typeA 1) k), e (z ⊗ₜ a) = z • a.1 :=
  Subring.exists_linearEquiv_tensor (ring (typeA 1) k) (fun n : Fin (k + 1) => classTypeA1 k n)
    (linearIndependent_classTypeA1 k) (by rw [Fintype.card_fin, finrank_algebra_typeA1])
    (fun n => classTypeA1_mem_ring k n (Nat.lt_succ_iff.1 n.2))
    fun a ha => (mem_ring_typeA1_iff k a).1 ha

/-- **The Verlinde theory of `sl₂` exists at every level**: the state sum theory of the
complexified Verlinde ring, which sends a surface to the product of the inputs of each
component, times the handle element to the power of the genus, comultiplied to the outputs. -/
theorem isVerlindeTheory_stateSumTQFT_typeA1 (k : ℕ) :
    IsVerlindeTheory (typeA 1) k (stateSumTQFT genusData ℂ (complexification (typeA 1) k)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeA1 k
  exact isVerlindeTheory_stateSumTQFT_of_linearEquiv
    typeA1_isFiniteType_and_isIndecomposable.1 typeA1_isFiniteType_and_isIndecomposable.2 he

/-- There is a Verlinde theory of `sl₂` at every level. -/
theorem exists_isVerlindeTheory_typeA1 (k : ℕ) :
    ∃ R : TQFT 1 (ModuleCat.{0} ℂ), IsVerlindeTheory (typeA 1) k R :=
  ⟨_, isVerlindeTheory_stateSumTQFT_typeA1 k⟩

section typeA1

variable {k : ℕ} {R : TQFT 1 (ModuleCat.{0} ℂ)}

/-- The value on the circle of a Verlinde theory of `sl₂`, with the product, the unit, the
coproduct and the counit that the theory induces, is isomorphic as a Frobenius algebra to the
algebra of the complex functions on the weights with the projector traces: the coproduct is
carried along as well. -/
theorem IsVerlindeTheory.exists_isHom_typeA1 (h : IsVerlindeTheory (typeA 1) k R) :
    ∃ ψ : R.obj circle ≃ₗ[ℂ] complexification (typeA 1) k,
      FrobeniusAlgebra.IsHom R.circleMul R.circleUnit R.circleComul R.circleCounit
        (LinearMap.mul' ℂ (complexification (typeA 1) k))
        (Algebra.linearMap ℂ (complexification (typeA 1) k)) Coalgebra.comul Coalgebra.counit
        ψ.toLinearMap := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeA1 k
  exact h.exists_isHom_of_linearEquiv he

/-- The value on the circle of a Verlinde theory of `sl₂` at level `k` has dimension `k + 1`. -/
theorem IsVerlindeTheory.finrank_typeA1 (h : IsVerlindeTheory (typeA 1) k R) :
    Module.finrank ℂ (R.obj circle) = k + 1 := by
  obtain ⟨ψ, -⟩ := h.exists_isHom_typeA1
  rw [ψ.finrank_eq, finrank_algebra_typeA1]

/-- **The Verlinde numbers are the values of the Verlinde theory on closed surfaces.**  A
Verlinde theory of `sl₂` at level `k` assigns the Verlinde number `N_g` to the closed surface of
genus `g` glued from a disc, `g` handles and a reversed disc, a handle being a reversed pair of
pants followed by a pair of pants. -/
theorem IsVerlindeTheory.circleCounit_handle_pow_typeA1 (h : IsVerlindeTheory (typeA 1) k R)
    (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      number (typeA 1) k g := by
  obtain ⟨ψ, hψ⟩ := h.exists_isHom_typeA1
  exact TQFT.circleCounit_handle_pow hψ g

/-- **Verlinde's formula.**  A Verlinde theory of `sl₂` at level `k` assigns the number
`(2 k + 4) ^ (g - 1) * ∑_{j = 1}^{k + 1} (2 sin (j π / (k + 2))) ^ (2 - 2 g)` to the closed
surface of genus `g`. -/
theorem IsVerlindeTheory.circleCounit_handle_pow_eq_verlinde_formula_typeA1
    (h : IsVerlindeTheory (typeA 1) k R) (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      (((2 * (k : ℝ) + 4) ^ ((g : ℤ) - 1) * ∑ j ∈ Ico 1 (k + 2),
        (2 * Real.sin ((j : ℝ) * Real.pi / ((k : ℝ) + 2))) ^ (2 - 2 * (g : ℤ)) : ℝ) : ℂ) := by
  rw [h.circleCounit_handle_pow_typeA1, number_typeA1_eq_verlinde_formula]

/-- A Verlinde theory of `sl₂` at level `k` assigns the number `k + 1` to the torus, the
dimension of its value on the circle. -/
theorem IsVerlindeTheory.circleCounit_handle_typeA1 (h : IsVerlindeTheory (typeA 1) k R) :
    R.circleCounit (R.circleMul (R.circleComul (R.circleUnit 1))) = (k : ℂ) + 1 := by
  have h1 := h.circleCounit_handle_pow_typeA1 1
  rw [pow_one, number_typeA1_genus_one] at h1
  exact h1

/-- A Verlinde theory of `sl₂` at level `1` assigns the number `2 ^ g` to the closed surface of
genus `g`. -/
theorem IsVerlindeTheory.circleCounit_handle_pow_typeA1_level_one
    (h : IsVerlindeTheory (typeA 1) 1 R) (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) = 2 ^ g := by
  rw [h.circleCounit_handle_pow_typeA1, number_typeA1_level_one]

/-- **The basis of representations.**  The value on the circle of a Verlinde theory of `sl₂` at
level `k` has a basis `V_0, …, V_k`, the classes of the representations of dimension
`1, …, k + 1`: `V_0` is the unit, the trace is `1` at `V_0` and `0` at the other classes, and
the product is given by the fusion rule `V_1 V_{n + 1} = V_n + V_{n + 2}`, with
`V_{k + 1} = 0`. -/
theorem IsVerlindeTheory.exists_classes_typeA1 (h : IsVerlindeTheory (typeA 1) k R) :
    ∃ V : ℕ → R.obj circle,
      LinearIndependent ℂ (fun n : Fin (k + 1) => V n) ∧
      V 0 = R.circleUnit 1 ∧
      (∀ n, n ≤ k → R.circleCounit (V n) = if n = 0 then 1 else 0) ∧
      (∀ n, R.circleMul (V 1 ⊗ₜ V (n + 1)) = V n + V (n + 2)) ∧ V (k + 1) = 0 := by
  obtain ⟨ψ, hψ⟩ := h.exists_isHom_typeA1
  refine ⟨fun n => ψ.symm (classTypeA1 k n), ?_, ?_, fun n hn => ?_, fun n => ?_, ?_⟩
  · exact (linearIndependent_classTypeA1 k).map' ψ.symm.toLinearMap ψ.symm.ker
  · change ψ.symm (classTypeA1 k 0) = R.circleUnit 1
    rw [classTypeA1_zero]
    exact TQFT.symm_apply_one hψ
  · rw [TQFT.circleCounit_symm_apply hψ, counit_classTypeA1 k n hn]
  · rw [← TQFT.symm_apply_mul hψ, classTypeA1_one_mul, map_add]
  · change ψ.symm (classTypeA1 k (k + 1)) = 0
    rw [classTypeA1_succ_level, map_zero]

/-- **The theories of different levels are different.**  A two-dimensional theory is the
Verlinde theory of `sl₂` for at most one level. -/
theorem IsVerlindeTheory.level_eq_typeA1 {l : ℕ} (h : IsVerlindeTheory (typeA 1) k R)
    (h' : IsVerlindeTheory (typeA 1) l R) : k = l := by
  have h1 := h.finrank_typeA1
  rw [h'.finrank_typeA1] at h1
  omega

end typeA1

/-- **The trace matters.**  The state sum theory of the complexified Verlinde ring of `sl₂` with
all the projector traces doubled, an algebra isomorphic to the complexified Verlinde ring but
with another trace, is not the Verlinde theory: it assigns the number `2` to the sphere. -/
theorem not_isVerlindeTheory_stateSumTQFT_two_mul_typeA1 (k : ℕ) :
    ¬ IsVerlindeTheory (typeA 1) k (stateSumTQFT genusData ℂ (CommFrobAlgCat.ofTraces
      fun σ : {σ // σ ∈ levelWeights (typeA 1) k} => 2 * (projectorTrace (typeA 1) k σ : ℂ))) := by
  intro h
  have hs := h.circleCounit_circleUnit
  rw [number_typeA1_genus_zero] at hs
  obtain ⟨ψ, hψ⟩ := exists_isHom_stateSumTQFT genusData ℂ (CommFrobAlgCat.ofTraces
    fun σ : {σ // σ ∈ levelWeights (typeA 1) k} => 2 * (projectorTrace (typeA 1) k σ : ℂ))
  have hne : ∀ σ : {σ // σ ∈ levelWeights (typeA 1) k},
      2 * (projectorTrace (typeA 1) k σ : ℂ) ≠ 0 := fun σ =>
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 (projectorTrace_pos (typeA 1) k σ.2).ne')
  rw [← TQFT.symm_apply_one hψ, TQFT.circleCounit_symm_apply hψ,
    CommFrobAlgCat.counit_ofTraces_of_ne_zero _ hne] at hs
  have hs' : ∑ σ : {σ // σ ∈ levelWeights (typeA 1) k},
      2 * (projectorTrace (typeA 1) k σ : ℂ) * 1 = 1 := hs
  simp only [mul_one] at hs'
  rw [← mul_sum, sum_ofReal_projectorTrace_typeA1] at hs'
  norm_num at hs'

/-! ### The Verlinde theory of `sl₃` at level one

The simplest theory outside type `A₁`: the Lie algebra has rank two, the index of the root
lattice in the weight lattice is `3`, and the representations `V` and `V*` are not self-dual. -/

section typeA2

variable {R : TQFT 1 (ModuleCat.{0} ℂ)}

/-- The Verlinde ring of `sl₃` at level `1` is the set of the combinations with integer
coefficients of the unit and of the classes `V` of the vector representation and `V*` of its
dual: it is the group ring of the group with three elements. -/
theorem mem_ring_typeA2_level_one_iff (f : complexification (typeA 2) 1) :
    f ∈ ring (typeA 2) 1 ↔ ∃ a b c : ℤ,
      f = a • (1 : complexification (typeA 2) 1) + b • simpleClass (typeA 2) 1 ![1, 0] +
        c • simpleClass (typeA 2) 1 ![0, 1] := by
  obtain ⟨hVW, hVV, hWW⟩ := simpleClass_typeA2_level_one_fusion
  have hzero : simpleClass (typeA 2) 1 ![0, 0] = 1 := by
    have e : (![0, 0] : Fin 2 → ℤ) = 0 := by
      funext j
      fin_cases j <;> rfl
    rw [e]
    exact simpleClass_zero (typeA 2) 1 typeA2_isFiniteType_and_isIndecomposable.1
  have hmem : ∀ x ∈ ({![0, 0], ![1, 0], ![0, 1]} : Finset (Fin 2 → ℤ)),
      simpleClass (typeA 2) 1 x ∈ ring (typeA 2) 1 := fun x hx =>
    simpleClass_mem_ring (typeA 2) 1 (by rw [levelWeights_typeA2_one]; exact hx)
  constructor
  · intro hf
    refine Subring.closure_induction (p := fun f _ => ∃ a b c : ℤ,
      f = a • (1 : complexification (typeA 2) 1) + b • simpleClass (typeA 2) 1 ![1, 0] +
        c • simpleClass (typeA 2) 1 ![0, 1]) ?_ ?_ ?_ ?_ ?_ ?_ hf
    · rintro _ ⟨x, hx, rfl⟩
      have hx' : x ∈ levelWeights (typeA 2) 1 := hx
      rw [levelWeights_typeA2_one] at hx'
      simp only [mem_insert, mem_singleton] at hx'
      rcases hx' with rfl | rfl | rfl
      · exact ⟨1, 0, 0, by rw [hzero]; simp⟩
      · exact ⟨0, 1, 0, by simp⟩
      · exact ⟨0, 0, 1, by simp⟩
    · exact ⟨0, 0, 0, by simp⟩
    · exact ⟨1, 0, 0, by simp⟩
    · rintro _ _ _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
      exact ⟨a + a', b + b', c + c', by simp only [add_smul]; abel⟩
    · rintro _ _ ⟨a, b, c, rfl⟩
      exact ⟨-a, -b, -c, by simp only [neg_smul]; abel⟩
    · rintro _ _ _ _ ⟨a, b, c, rfl⟩ ⟨a', b', c', rfl⟩
      refine ⟨a * a' + b * c' + c * b', a * b' + b * a' + c * c', a * c' + c * a' + b * b', ?_⟩
      simp only [zsmul_eq_mul]
      push_cast
      linear_combination ((b : complexification (typeA 2) 1) * b') * hVV +
        ((c : complexification (typeA 2) 1) * c') * hWW +
        ((b : complexification (typeA 2) 1) * c' + c * b') * hVW
  · rintro ⟨a, b, c, rfl⟩
    exact add_mem (add_mem (zsmul_mem (one_mem _) a)
      (zsmul_mem (hmem _ (by simp)) b)) (zsmul_mem (hmem _ (by simp)) c)

/-- For `sl₃` at level `1` the unit and the classes `V`, `V*` are linearly independent: the
trace pairs each of them to `1` with its dual and to `0` with the other two. -/
theorem linearIndependent_simpleClass_typeA2_level_one :
    LinearIndependent ℂ ![(1 : complexification (typeA 2) 1), simpleClass (typeA 2) 1 ![1, 0],
      simpleClass (typeA 2) 1 ![0, 1]] := by
  obtain ⟨hV, hW, h1⟩ := counit_simpleClass_typeA2_level_one
  obtain ⟨hVW, hVV, hWW⟩ := simpleClass_typeA2_level_one_fusion
  rw [Fintype.linearIndependent_iff]
  intro g hg
  rw [Fin.sum_univ_three] at hg
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons] at hg
  have key : ∀ x : complexification (typeA 2) 1,
      g 0 * Coalgebra.counit (R := ℂ) x +
        g 1 * Coalgebra.counit (R := ℂ) (simpleClass (typeA 2) 1 ![1, 0] * x) +
        g 2 * Coalgebra.counit (R := ℂ) (simpleClass (typeA 2) 1 ![0, 1] * x) = 0 := fun x => by
    have h := congrArg (fun f : complexification (typeA 2) 1 => Coalgebra.counit (R := ℂ) (f * x))
      hg
    simpa [add_mul] using h
  have g0 : g 0 = 0 := by simpa [hV, hW, h1] using key 1
  have g1 : g 1 = 0 := by
    have h := key (simpleClass (typeA 2) 1 ![0, 1])
    rw [hVW, hWW] at h
    simpa [hV, hW, h1] using h
  have g2 : g 2 = 0 := by
    have h := key (simpleClass (typeA 2) 1 ![1, 0])
    rw [mul_comm (simpleClass (typeA 2) 1 ![0, 1]), hVW, hVV] at h
    simpa [hV, hW, h1] using h
  intro i
  fin_cases i
  · exact g0
  · exact g1
  · exact g2

/-- The Verlinde ring of `sl₃` at level `1` with complex coefficients is the algebra of all
complex functions on the three weights. -/
theorem exists_linearEquiv_complexification_typeA2_level_one :
    ∃ e : ℂ ⊗[ℤ] ring (typeA 2) 1 ≃ₗ[ℂ] complexification (typeA 2) 1,
      ∀ (z : ℂ) (a : ring (typeA 2) 1), e (z ⊗ₜ a) = z • a.1 := by
  refine Subring.exists_linearEquiv_tensor (ring (typeA 2) 1) _
    linearIndependent_simpleClass_typeA2_level_one ?_ (fun i => ?_) fun a ha => ?_
  · rw [finrank_algebra, levelWeights_typeA2_one]
    rfl
  · fin_cases i
    · exact one_mem _
    · exact simpleClass_mem_ring _ _ (by rw [levelWeights_typeA2_one]; simp)
    · exact simpleClass_mem_ring _ _ (by rw [levelWeights_typeA2_one]; simp)
  · obtain ⟨x, y, z, rfl⟩ := (mem_ring_typeA2_level_one_iff a).1 ha
    exact ⟨![x, y, z], by rw [Fin.sum_univ_three]; rfl⟩

/-- **The Verlinde theory of `sl₃` at level `1` exists**: the state sum theory of its
complexified Verlinde ring. -/
theorem isVerlindeTheory_stateSumTQFT_typeA2_level_one :
    IsVerlindeTheory (typeA 2) 1 (stateSumTQFT genusData ℂ (complexification (typeA 2) 1)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeA2_level_one
  exact isVerlindeTheory_stateSumTQFT_of_linearEquiv
    typeA2_isFiniteType_and_isIndecomposable.1 typeA2_isFiniteType_and_isIndecomposable.2 he

/-- The Verlinde numbers of `sl₃` at level `1` are `N_g = 3 ^ g`: the three projector traces are
`1 / 3`. -/
theorem number_typeA2_level_one (g : ℕ) : number (typeA 2) 1 g = 3 ^ g := by
  have h : ∀ σ : {σ // σ ∈ levelWeights (typeA 2) 1},
      (projectorTrace (typeA 2) 1 σ : ℂ) * ((projectorTrace (typeA 2) 1 σ : ℂ)⁻¹) ^ g =
        1 / 3 * 3 ^ g := fun σ => by
    rw [projectorTrace_typeA2_one σ.2]
    norm_num
  rw [number_eq_sum, sum_congr rfl fun σ _ => h σ, sum_const, card_univ, Fintype.card_coe,
    levelWeights_typeA2_one, card_insert_of_notMem (by decide),
    card_insert_of_notMem (by decide), card_singleton]
  simp

/-- A Verlinde theory of `sl₃` at level `1` assigns the number `3 ^ g` to the closed surface of
genus `g`; in particular `1` to the sphere and `3` to the torus. -/
theorem IsVerlindeTheory.circleCounit_handle_pow_typeA2_level_one
    (h : IsVerlindeTheory (typeA 2) 1 R) (g : ℕ) :
    R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) = 3 ^ g := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeA2_level_one
  rw [h.circleCounit_handle_pow_of_linearEquiv he, number_typeA2_level_one]

/-- **The trace pairs a representation with its dual.**  The value on the circle of a Verlinde
theory of `sl₃` at level `1` has a basis `1, V, W` with `V W = 1`, `V V = W`, `W W = V`, on
which the trace is `0` at `V` and at `W`: so the trace of `V W` is `1` and that of `V V` is
`0`. -/
theorem IsVerlindeTheory.exists_classes_typeA2_level_one (h : IsVerlindeTheory (typeA 2) 1 R) :
    ∃ V W : R.obj circle, LinearIndependent ℂ ![R.circleUnit 1, V, W] ∧
      R.circleMul (V ⊗ₜ W) = R.circleUnit 1 ∧ R.circleMul (V ⊗ₜ V) = W ∧
      R.circleMul (W ⊗ₜ W) = V ∧ R.circleCounit V = 0 ∧ R.circleCounit W = 0 ∧
      R.circleCounit (R.circleMul (V ⊗ₜ W)) = 1 ∧ R.circleCounit (R.circleMul (V ⊗ₜ V)) = 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeA2_level_one
  obtain ⟨ψ, hψ⟩ := h.exists_isHom_of_linearEquiv he
  obtain ⟨hV, hW, h1⟩ := counit_simpleClass_typeA2_level_one
  obtain ⟨hVW, hVV, hWW⟩ := simpleClass_typeA2_level_one_fusion
  refine ⟨ψ.symm (simpleClass (typeA 2) 1 ![1, 0]), ψ.symm (simpleClass (typeA 2) 1 ![0, 1]),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmap : ![R.circleUnit 1, ψ.symm (simpleClass (typeA 2) 1 ![1, 0]),
        ψ.symm (simpleClass (typeA 2) 1 ![0, 1])] = ψ.symm.toLinearMap ∘
          ![(1 : complexification (typeA 2) 1), simpleClass (typeA 2) 1 ![1, 0],
            simpleClass (typeA 2) 1 ![0, 1]] := by
      funext i
      fin_cases i
      · exact (TQFT.symm_apply_one hψ).symm
      · rfl
      · rfl
    rw [hmap]
    exact linearIndependent_simpleClass_typeA2_level_one.map' _ ψ.symm.ker
  · rw [← TQFT.symm_apply_mul hψ, hVW, TQFT.symm_apply_one hψ]
  · rw [← TQFT.symm_apply_mul hψ, hVV]
  · rw [← TQFT.symm_apply_mul hψ, hWW]
  · rw [TQFT.circleCounit_symm_apply hψ, hV]
  · rw [TQFT.circleCounit_symm_apply hψ, hW]
  · rw [← TQFT.symm_apply_mul hψ, hVW, TQFT.circleCounit_symm_apply hψ, h1]
  · rw [← TQFT.symm_apply_mul hψ, hVV, TQFT.circleCounit_symm_apply hψ, hW]

/-- **The theories of different Lie algebras are different.**  The values on the circle of the
Verlinde theories of `sl₃` at level `1` and of `sl₂` at level `2` both have dimension `3`, but
no theory is both: the numbers of the surface of genus `2` are `9` and `10`. -/
theorem IsVerlindeTheory.not_typeA1_level_two_of_typeA2_level_one
    (h : IsVerlindeTheory (typeA 2) 1 R) : ¬ IsVerlindeTheory (typeA 1) 2 R := by
  intro h'
  have h2 := h'.circleCounit_handle_pow_typeA1 2
  rw [h.circleCounit_handle_pow_typeA2_level_one, number_typeA1_level_two_genus_two] at h2
  norm_num at h2

end typeA2

/-! ### The Verlinde theory of `so₅` at level one

A Lie algebra with roots of two lengths, for which the index of the coroot lattice in the weight
lattice is `4` and the determinant of the Cartan matrix is `2`. -/

section typeB2

variable {R : TQFT 1 (ModuleCat.{0} ℂ)}

/-- The Verlinde ring of `so₅` at level `1` with complex coefficients is the algebra of all
complex functions on the three weights. -/
theorem exists_linearEquiv_complexification_typeB2_level_one :
    ∃ e : ℂ ⊗[ℤ] ring typeB2 1 ≃ₗ[ℂ] complexification typeB2 1,
      ∀ (z : ℂ) (a : ring typeB2 1), e (z ⊗ₜ a) = z • a.1 := by
  refine Subring.exists_linearEquiv_tensor (ring typeB2 1) _
    linearIndependent_simpleClass_typeB2_level_one ?_ (fun i => ?_) fun a ha => ?_
  · rw [finrank_algebra_typeB2_one]
    rfl
  · fin_cases i
    · exact one_mem _
    · exact simpleClass_mem_ring _ _ (by rw [levelWeights_typeB2_one]; simp)
    · exact simpleClass_mem_ring _ _ (by rw [levelWeights_typeB2_one]; simp)
  · obtain ⟨x, y, z, rfl⟩ := (mem_ring_typeB2_level_one_iff a).1 ha
    exact ⟨![x, y, z], by rw [Fin.sum_univ_three]; rfl⟩

/-- **The Verlinde theory of `so₅` at level `1` exists**: the state sum theory of its
complexified Verlinde ring. -/
theorem isVerlindeTheory_stateSumTQFT_typeB2_level_one :
    IsVerlindeTheory typeB2 1 (stateSumTQFT genusData ℂ (complexification typeB2 1)) := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeB2_level_one
  exact isVerlindeTheory_stateSumTQFT_of_linearEquiv
    typeB2_isFiniteType_and_isIndecomposable.1 typeB2_isFiniteType_and_isIndecomposable.2 he

/-- A Verlinde theory of `so₅` at level `1` assigns the number `2 ^ (g - 1) * (2 ^ g + 1)` to
the closed surface of genus `g`: `1` to the sphere, `3` to the torus, `10` in genus `2`. -/
theorem IsVerlindeTheory.two_mul_circleCounit_handle_pow_typeB2_level_one
    (h : IsVerlindeTheory typeB2 1 R) (g : ℕ) :
    2 * R.circleCounit (((R.circleMul ∘ₗ R.circleComul) ^ g) (R.circleUnit 1)) =
      4 ^ g + 2 ^ g := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeB2_level_one
  rw [h.circleCounit_handle_pow_of_linearEquiv he, two_mul_number_typeB2_one]

/-- The value on the circle of a Verlinde theory of `so₅` at level `1` has a basis `1, S, V`,
the classes of the vacuum, of the spin and of the vector representation, with `S S = 1 + V`,
`V V = 1`, `V S = S`, on which the trace is `0` at `S` and at `V`. -/
theorem IsVerlindeTheory.exists_classes_typeB2_level_one (h : IsVerlindeTheory typeB2 1 R) :
    ∃ S V : R.obj circle, LinearIndependent ℂ ![R.circleUnit 1, S, V] ∧
      R.circleMul (S ⊗ₜ S) = R.circleUnit 1 + V ∧ R.circleMul (V ⊗ₜ V) = R.circleUnit 1 ∧
      R.circleMul (V ⊗ₜ S) = S ∧ R.circleCounit S = 0 ∧ R.circleCounit V = 0 := by
  obtain ⟨e, he⟩ := exists_linearEquiv_complexification_typeB2_level_one
  obtain ⟨ψ, hψ⟩ := h.exists_isHom_of_linearEquiv he
  obtain ⟨hS, hV, -⟩ := counit_simpleClass_typeB2_level_one
  obtain ⟨hVV, hVS⟩ := simpleClass_typeB2_level_one_fusion
  refine ⟨ψ.symm (simpleClass typeB2 1 ![1, 0]), ψ.symm (simpleClass typeB2 1 ![0, 1]),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hmap : ![R.circleUnit 1, ψ.symm (simpleClass typeB2 1 ![1, 0]),
        ψ.symm (simpleClass typeB2 1 ![0, 1])] = ψ.symm.toLinearMap ∘
          ![(1 : complexification typeB2 1), simpleClass typeB2 1 ![1, 0],
            simpleClass typeB2 1 ![0, 1]] := by
      funext i
      fin_cases i
      · exact (TQFT.symm_apply_one hψ).symm
      · rfl
      · rfl
    rw [hmap]
    exact linearIndependent_simpleClass_typeB2_level_one.map' _ ψ.symm.ker
  · rw [← TQFT.symm_apply_mul hψ, simpleClass_typeB2_level_one_spin_mul_spin, map_add,
      TQFT.symm_apply_one hψ]
  · rw [← TQFT.symm_apply_mul hψ, hVV, TQFT.symm_apply_one hψ]
  · rw [← TQFT.symm_apply_mul hψ, hVS]
  · rw [TQFT.circleCounit_symm_apply hψ, hS]
  · rw [TQFT.circleCounit_symm_apply hψ, hV]

end typeB2

/-! ### Outside the domain -/

/-- The datum of `sl₂ × sl₂` is of finite type and decomposable: the group `SU(2) × SU(2)` is
not simple, and no theory has the property for it, at any level. -/
theorem not_isVerlindeTheory_typeA1A1 (k : ℕ) (R : TQFT 1 (ModuleCat.{0} ℂ)) :
    ¬ IsVerlindeTheory typeA1A1 k R :=
  not_isVerlindeTheory_of_not _ k (fun h => absurd h.2 (by decide)) R

/-- The affine Cartan datum of type `A₁` is not of finite type, so it is not the datum of a
compact group: no theory has the property for it, at any level. -/
theorem not_isVerlindeTheory_affineA1 (k : ℕ) (R : TQFT 1 (ModuleCat.{0} ℂ)) :
    ¬ IsVerlindeTheory affineA1 k R :=
  not_isVerlindeTheory_of_not _ k (fun h => RootSanity.not_isFiniteType_affineA1 h.1) R

end Verlinde
