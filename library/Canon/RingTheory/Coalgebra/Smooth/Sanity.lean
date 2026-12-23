import Canon.RingTheory.Coalgebra.Smooth
import Canon.RingTheory.Bialgebra.Basic

noncomputable section

open Coalgebra TensorProduct CategoryTheory DirectSum PiTensorProduct

universe u v

section FlatCocomm

variable (R : Type u) [CommRing R]

/-- Characterisation: a coalgebra underlies an object of `cCAlg^♭_R` exactly when it is flat and
cocommutative.
Catalogue: ht-def-cocommutative-coalgebra. -/
theorem FlatCocommCoalgCat.exists_obj_eq_iff (C : CoalgCat.{v} R) :
    (∃ X : FlatCocommCoalgCat.{u, v} R, X.obj = C) ↔ Module.Flat R C ∧ IsCocomm R C :=
  ⟨fun ⟨X, hX⟩ => by subst hX; exact X.property, fun h => ⟨⟨C, h⟩, rfl⟩⟩

/-- Degenerate case: the trivial coalgebra `R` (`Δ r = 1 ⊗ r`, `ε = id`) is an object of
`cCAlg^♭_R`.
Catalogue: ht-def-cocommutative-coalgebra. -/
theorem FlatCocommCoalgCat.exists_obj_eq_self :
    ∃ X : FlatCocommCoalgCat.{u, u} R, X.obj = CoalgCat.of R R :=
  ⟨⟨CoalgCat.of R R, Module.Flat.self (R := R), inferInstanceAs (IsCocomm R R)⟩, rfl⟩

end FlatCocomm

section Primitives

/-- Agreement: in a bialgebra, the `1`-primitive elements are the primitive elements
`{x | Δ x = x ⊗ 1 + 1 ⊗ x}` of `Canon.RingTheory.Bialgebra.Basic`.
Catalogue: ht-def-primitive-element-of-a-coalgebra. -/
theorem Coalgebra.primitives_one_eq (R : Type u) (A : Type v) [CommSemiring R] [Semiring A]
    [Bialgebra R A] : Coalgebra.primitives R (1 : A) = Bialgebra.primitives R A := by
  ext x
  simp only [Coalgebra.primitives, Bialgebra.primitives, LinearMap.mem_eqLocus,
    LinearMap.add_apply, TensorProduct.mk_apply, LinearMap.flip_apply]
  rw [add_comm]

/-- Non-instance: in the trivial coalgebra `ℚ`, the grouplike `1` is not `1`-primitive
(`Δ 1 = 1 ⊗ 1 ≠ 2 (1 ⊗ 1)`).
Catalogue: ht-def-primitive-element-of-a-coalgebra. -/
theorem Coalgebra.one_notMem_primitives_one_rat : (1 : ℚ) ∉ Coalgebra.primitives ℚ (1 : ℚ) := by
  intro h
  have h' : (1 : ℚ) ⊗ₜ[ℚ] (1 : ℚ) = 1 ⊗ₜ 1 + 1 ⊗ₜ 1 := h
  have := congrArg (TensorProduct.lid ℚ ℚ) h'
  rw [map_add, TensorProduct.lid_tmul] at this
  norm_num at this

end Primitives

section SymmetricTensors

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- Diagonal tensors are symmetric: `m ⊗ ⋯ ⊗ m` lies in `Γ^n_R(M)`, since it is fixed by every
permutation of the tensor factors.
Catalogue: ht-not-divided-power-algebra-symmetric-power. -/
theorem TensorPower.tprod_const_mem_symmetricTensors (n : ℕ) (m : M) :
    tprod R (fun _ : Fin n => m) ∈ TensorPower.symmetricTensors R n M := by
  rw [TensorPower.symmetricTensors, Submodule.mem_iInf]
  intro σ
  rw [LinearMap.mem_eqLocus]
  simp

/-- Degenerate case: `Γ^0_R(M)` is all of `M^{⊗0} ≅ R`.
Catalogue: ht-not-divided-power-algebra-symmetric-power. -/
theorem TensorPower.mem_symmetricTensors_zero (x : ⨂[R]^0 M) :
    x ∈ TensorPower.symmetricTensors R 0 M := by
  rw [TensorPower.symmetricTensors, Submodule.mem_iInf]
  intro σ
  rw [show σ = Equiv.refl _ from Equiv.ext fun i => Fin.elim0 i, LinearMap.mem_eqLocus]
  simp [PiTensorProduct.reindex_refl]

/-- Non-instance: `e₁ ⊗ e₂ ∈ (ℤ²)^{⊗2}` is not a symmetric tensor.
Catalogue: ht-not-divided-power-algebra-symmetric-power. -/
theorem TensorPower.tprod_notMem_symmetricTensors :
    tprod ℤ ![((1 : ℤ), (0 : ℤ)), (0, 1)] ∉ TensorPower.symmetricTensors ℤ 2 (ℤ × ℤ) := by
  intro h
  rw [TensorPower.symmetricTensors, Submodule.mem_iInf] at h
  have h1 := h (Equiv.swap 0 1)
  rw [LinearMap.mem_eqLocus] at h1
  let φ : MultilinearMap ℤ (fun _ : Fin 2 => ℤ × ℤ) ℤ :=
    (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      ![LinearMap.fst ℤ ℤ ℤ, LinearMap.snd ℤ ℤ ℤ]
  have h2 := congrArg (PiTensorProduct.lift φ) h1
  simp [φ, MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Fin.prod_univ_two] at h2

/-- Characterisation: `Γ*_R(M)` is the direct sum, not the product, of the `Γ^n_R(M)`: every
element has only finitely many nonzero homogeneous components.
Catalogue: ht-not-divided-power-algebra-symmetric-power. -/
theorem DividedPowerCoalgebra.exists_apply_eq_zero (x : DividedPowerCoalgebra R M) :
    ∃ N : ℕ, ∀ n, N ≤ n → x n = 0 := by
  induction x using DirectSum.induction_on with
  | zero => exact ⟨0, fun n _ => by simp⟩
  | of i y => exact ⟨i + 1, fun n hn => DirectSum.of_eq_of_ne _ _ _ (by omega)⟩
  | add x y hx hy =>
    obtain ⟨N, hN⟩ := hx
    obtain ⟨N', hN'⟩ := hy
    exact ⟨max N N', fun n hn => by
      rw [DirectSum.add_apply, hN n (le_of_max_le_left hn), hN' n (le_of_max_le_right hn),
        add_zero]⟩

end SymmetricTensors

section DividedPowerCoalgebra

variable (R : Type u) (M : Type v) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- `toTensorPower` on a pure tensor. -/
theorem DividedPowerCoalgebra.toTensorPower_tmul (a b : ℕ) (x y : DividedPowerCoalgebra R M) :
    DividedPowerCoalgebra.toTensorPower R M a b (x ⊗ₜ y) =
      ((component R ℕ _ a x : ⨂[R]^a M)) ⊗ₜ ((component R ℕ _ b y : ⨂[R]^b M)) :=
  rfl

/-- Deconcatenation `M^{⊗(0+0)} → M^{⊗0} ⊗ M^{⊗0}` is `y ↦ 1 ⊗ y`. -/
theorem TensorPower.mulEquiv_symm_zero_zero (y : ⨂[R]^(0 + 0) M) :
    (TensorPower.mulEquiv (R := R) (M := M) (n := 0) (m := 0)).symm y =
      tprod R (Fin.elim0 : Fin 0 → M) ⊗ₜ (y : ⨂[R]^0 M) := by
  rw [LinearEquiv.symm_apply_eq]
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [TensorProduct.tmul_smul, map_smul, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
    exact congrArg (r • tprod R ·) (funext fun i => Fin.elim0 i)
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add, ← hx, ← hy]

variable {R M}

/-- Non-instance: over a nonzero ring, `(δ, ε) = (0, 0)` are not the structure maps of `Γ*_R(M)`
(the counit is the identity of `Γ^0 ≅ R`).
Catalogue: ht-con-divided-power-coalgebra. -/
theorem DividedPowerCoalgebra.not_isComulCounit_zero [Nontrivial R] :
    ¬ DividedPowerCoalgebra.IsComulCounit R M 0 0 := by
  intro h
  have := h.counit_lof_zero
    ⟨(isEmptyEquiv (Fin 0)).symm 1, TensorPower.mem_symmetricTensors_zero R M _⟩
  simp at this

/-- Characterisation (the unit is grouplike): `1 ∈ Γ^0` has counit `1`, and the `(0, 0)`
component of its comultiplication is `1 ⊗ 1`.
Catalogue: ht-con-divided-power-coalgebra. -/
theorem DividedPowerCoalgebra.IsComulCounit.one_grouplike {δ ε}
    (h : DividedPowerCoalgebra.IsComulCounit R M δ ε) :
    ε (lof R ℕ _ 0 ⟨tprod R (Fin.elim0 : Fin 0 → M),
      TensorPower.mem_symmetricTensors_zero R M _⟩) = 1 ∧
      DividedPowerCoalgebra.toTensorPower R M 0 0 (δ (lof R ℕ _ 0
        ⟨tprod R (Fin.elim0 : Fin 0 → M), TensorPower.mem_symmetricTensors_zero R M _⟩)) =
        tprod R (Fin.elim0 : Fin 0 → M) ⊗ₜ tprod R (Fin.elim0 : Fin 0 → M) := by
  refine ⟨(h.counit_lof_zero _).trans (by simp), ?_⟩
  refine (h.comul_lof 0 0 ⟨tprod R (Fin.elim0 : Fin 0 → M),
    TensorPower.mem_symmetricTensors_zero R M _⟩).trans ?_
  exact TensorPower.mulEquiv_symm_zero_zero R M _

/-- Characterisation (deconcatenation, not the shuffle coproduct): the `(1, 1)` component of the
comultiplication of `m ⊗ m ∈ Γ^2` is `m ⊗ m`, not `2 (m ⊗ m)`.
Catalogue: ht-con-divided-power-coalgebra. -/
theorem DividedPowerCoalgebra.IsComulCounit.toTensorPower_one_one {δ ε}
    (h : DividedPowerCoalgebra.IsComulCounit R M δ ε) (m : M) :
    DividedPowerCoalgebra.toTensorPower R M 1 1
      (δ (lof R ℕ _ 2
        ⟨tprod R (fun _ => m), TensorPower.tprod_const_mem_symmetricTensors R M 2 m⟩)) =
      tprod R (fun _ : Fin 1 => m) ⊗ₜ tprod R (fun _ : Fin 1 => m) := by
  have key : Fin.append (fun _ : Fin 1 => m) (fun _ : Fin 1 => m) = fun _ => m := by
    funext i
    induction i using Fin.addCases with
    | left i => exact Fin.append_left _ _ i
    | right i => exact Fin.append_right _ _ i
  refine (h.comul_lof 1 1
    ⟨tprod R (fun _ => m), TensorPower.tprod_const_mem_symmetricTensors R M (1 + 1) m⟩).trans ?_
  rw [LinearEquiv.symm_apply_eq]
  refine Eq.trans ?_
    (TensorPower.tprod_mul_tprod R (fun _ : Fin 1 => m) (fun _ : Fin 1 => m)).symm
  exact congrArg (tprod R) key.symm

/-- Characterisation: the counit vanishes on `Γ^1 = M` (e.g. on `m ∈ M`).
Catalogue: ht-con-divided-power-coalgebra. -/
theorem DividedPowerCoalgebra.IsComulCounit.counit_degree_one {δ ε}
    (h : DividedPowerCoalgebra.IsComulCounit R M δ ε) (m : M) :
    ε (lof R ℕ _ 1
      ⟨tprod R (fun _ => m), TensorPower.tprod_const_mem_symmetricTensors R M 1 m⟩) = 0 :=
  h.counit_lof_of_ne 1 one_ne_zero _

end DividedPowerCoalgebra

section Smooth

variable (R : Type u) [CommRing R]

/-- Tensor powers of the zero module `R⁰` in positive degree vanish. -/
theorem subsingleton_tensorPower_fin_zero {n : ℕ} (hn : n ≠ 0) :
    Subsingleton (⨂[R]^n (Fin 0 → R)) := by
  have hz : ∀ z : ⨂[R]^n (Fin 0 → R), z = 0 := by
    intro z
    induction z using PiTensorProduct.induction_on with
    | smul_tprod r f =>
      rw [(tprod R).map_coord_zero ⟨0, Nat.pos_of_ne_zero hn⟩ (Subsingleton.elim _ _), smul_zero]
    | add a b ha hb => rw [ha, hb, add_zero]
  exact ⟨fun x y => by rw [hz x, hz y]⟩

/-- The inclusion `R ≅ M^{⊗0} = Γ^0` for `M = R⁰`. -/
def unitToZero : R →ₗ[R] TensorPower.symmetricTensors R 0 (Fin 0 → R) :=
  LinearMap.codRestrict _ (isEmptyEquiv (Fin 0)).symm.toLinearMap
    (fun _ => TensorPower.mem_symmetricTensors_zero R _ _)

/-- `R ≅ Γ*_R(0)`, concentrated in degree `0`. -/
def unitEquiv : R ≃ₗ[R] DividedPowerCoalgebra R (Fin 0 → R) :=
  LinearEquiv.ofLinearMap (lof R ℕ _ 0 ∘ₗ unitToZero R)
    ((isEmptyEquiv (Fin 0)).toLinearMap ∘ₗ (TensorPower.symmetricTensors R 0 _).subtype ∘ₗ
      component R ℕ _ 0)
    (by
      apply LinearMap.ext
      intro x
      apply DirectSum.ext_component R
      intro i
      rcases eq_or_ne i 0 with rfl | hi
      · apply Subtype.ext
        simp [unitToZero, -PiTensorProduct.isEmptyEquiv_symm_apply]
      · have := subsingleton_tensorPower_fin_zero R hi
        exact Subtype.ext (Subsingleton.elim _ _))
    (LinearMap.ext fun r => by simp [unitToZero, -PiTensorProduct.isEmptyEquiv_symm_apply])

/-- `unitEquiv` is an isomorphism of coalgebras from the trivial coalgebra `R` onto
`Γ*_R(0)`. -/
theorem isCoalgEquiv_unitEquiv :
    DividedPowerCoalgebra.IsCoalgEquiv R (Fin 0 → R) (unitEquiv R) := by
  have key : ∀ x : DividedPowerCoalgebra R (Fin 0 → R),
      (TensorProduct.map ((unitEquiv R : R →ₗ[R] _)) ((unitEquiv R : R →ₗ[R] _)) ∘ₗ comul ∘ₗ
        ((unitEquiv R).symm : DividedPowerCoalgebra R (Fin 0 → R) →ₗ[R] R)) x =
        unitEquiv R 1 ⊗ₜ x := by
    intro x
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, CommSemiring.comul_apply,
      TensorProduct.map_tmul, LinearEquiv.apply_symm_apply]
  refine ⟨fun a b x => ?_, fun n a b hab x => ?_, fun x => ?_, fun n hn x => ?_⟩
  · rw [key, DividedPowerCoalgebra.toTensorPower_tmul]
    by_cases hab : a + b = 0
    · obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
      have hx : component R ℕ _ 0 (lof R ℕ _ (0 + 0) x : DividedPowerCoalgebra R (Fin 0 → R)) = x :=
        component.lof_self
          (M := fun n : ℕ => (TensorPower.symmetricTensors R n (Fin 0 → R) : Type u)) R 0 x
      have h1 : ((component R ℕ _ 0 (unitEquiv R 1) : ⨂[R]^0 (Fin 0 → R))) =
          tprod R (Fin.elim0 : Fin 0 → Fin 0 → R) := by
        rw [unitEquiv, LinearEquiv.coe_ofLinearMap, LinearMap.comp_apply, component.lof_self]
        show (isEmptyEquiv (Fin 0)).symm (1 : R) = _
        rw [isEmptyEquiv_symm_apply, one_smul]
        exact congrArg (tprod R) (funext fun i => Fin.elim0 i)
      rw [hx, h1]
      exact (TensorPower.mulEquiv_symm_zero_zero R _ _).symm
    · have := subsingleton_tensorPower_fin_zero R hab
      obtain rfl : x = 0 := Subtype.ext (Subsingleton.elim _ _)
      simp
  · rw [key, DividedPowerCoalgebra.toTensorPower_tmul]
    by_cases hn : n = 0
    · subst hn
      by_cases ha : a = 0
      · have := subsingleton_tensorPower_fin_zero R (show b ≠ 0 by omega)
        rw [Subsingleton.elim ((component R ℕ _ b
          (lof R ℕ _ 0 x : DividedPowerCoalgebra R (Fin 0 → R)) : ⨂[R]^b (Fin 0 → R))) 0,
          TensorProduct.tmul_zero]
      · have := subsingleton_tensorPower_fin_zero R ha
        rw [Subsingleton.elim ((component R ℕ _ a (unitEquiv R 1) : ⨂[R]^a (Fin 0 → R))) 0,
          TensorProduct.zero_tmul]
    · have := subsingleton_tensorPower_fin_zero R hn
      obtain rfl : x = 0 := Subtype.ext (Subsingleton.elim _ _)
      simp
  · show isEmptyEquiv (Fin 0) ((component R ℕ _ 0
      (lof R ℕ _ 0 x : DividedPowerCoalgebra R (Fin 0 → R)) : ⨂[R]^0 (Fin 0 → R))) = _
    rw [component.lof_self]
  · have := subsingleton_tensorPower_fin_zero R hn
    obtain rfl : x = 0 := Subtype.ext (Subsingleton.elim _ _)
    simp

/-- Degenerate case (dimension zero): the trivial coalgebra `R` is standard smooth, being
`Γ*_R(R⁰)`.
Catalogue: ht-def-standard-smooth-coalgebra. -/
theorem Coalgebra.isStandardSmooth_self : Coalgebra.IsStandardSmooth R R :=
  ⟨0, unitEquiv R, isCoalgEquiv_unitEquiv R⟩

/-- Characterisation: a standard smooth coalgebra is smooth (free modules of finite rank are
finitely generated projective).
Catalogue: ht-def-smooth-coalgebra. -/
theorem Coalgebra.IsStandardSmooth.isSmooth {C : Type v} [AddCommGroup C] [Module R C]
    [Coalgebra R C] (h : Coalgebra.IsStandardSmooth R C) : Coalgebra.IsSmooth R C := by
  obtain ⟨n, e, he⟩ := h
  exact ⟨Fin n → R, inferInstance, inferInstance, inferInstance, inferInstance, e, he⟩

/-- Degenerate case (dimension zero): the trivial coalgebra `R` is smooth of dimension `0`.
Catalogue: ht-def-smooth-coalgebra. -/
theorem Coalgebra.isSmoothOfDim_self_zero : Coalgebra.IsSmoothOfDim R R 0 :=
  ⟨Fin 0 → R, inferInstance, inferInstance, inferInstance, inferInstance,
    Module.rankAtStalk_eq_zero_of_subsingleton, unitEquiv R, isCoalgEquiv_unitEquiv R⟩

/-- Degenerate case (the zero ring): rank is measured at primes and the zero ring has none, so
over it the trivial coalgebra is smooth of dimension `1` (of every dimension).
Catalogue: ht-def-smooth-coalgebra. -/
theorem Coalgebra.isSmoothOfDim_punit_one :
    Coalgebra.IsSmoothOfDim PUnit.{u + 1} PUnit.{u + 1} 1 :=
  ⟨Fin 0 → PUnit, inferInstance, inferInstance, inferInstance, inferInstance,
    funext fun p => isEmptyElim p, unitEquiv PUnit, isCoalgEquiv_unitEquiv PUnit⟩

/-- Degenerate case: the trivial coalgebra `R` is an object of `cCAlg^sm_R`.
Catalogue: ht-def-smooth-coalgebra. -/
theorem SmoothCoalgCat.exists_obj_eq_self :
    ∃ X : SmoothCoalgCat.{u, u} R, X.obj.obj = CoalgCat.of R R :=
  ⟨⟨⟨CoalgCat.of R R, Module.Flat.self (R := R), inferInstanceAs (IsCocomm R R)⟩,
    (Coalgebra.isStandardSmooth_self R).isSmooth R⟩, rfl⟩

end Smooth

section RankOne

variable (R : Type u) [CommRing R]

/-- The identification `R^{⊗n} ≅ R`, `r₁ ⊗ ⋯ ⊗ rₙ ↦ r₁ ⋯ rₙ`. -/
def tensorPowerSelfToRing (n : ℕ) : ⨂[R]^n R →ₗ[R] R :=
  PiTensorProduct.lift (MultilinearMap.mkPiAlgebra R (Fin n) R)

/-- The generator `1 ⊗ ⋯ ⊗ 1` of `Γ^n_R(R) = R^{⊗n}`. -/
def dividedPowerGen (n : ℕ) : TensorPower.symmetricTensors R n R :=
  ⟨tprod R (fun _ => (1 : R)), TensorPower.tprod_const_mem_symmetricTensors R R n 1⟩

/-- Every element of `R^{⊗n}` is a multiple of `1 ⊗ ⋯ ⊗ 1`. -/
theorem tensorPowerSelf_eq_smul (n : ℕ) (x : ⨂[R]^n R) :
    x = tensorPowerSelfToRing R n x • tprod R (fun _ => (1 : R)) := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    have hf : tprod R f = (∏ i, f i) • tprod R (fun _ : Fin n => (1 : R)) := by
      rw [← MultilinearMap.map_smul_univ]
      exact congrArg (tprod R) (funext fun i => (mul_one (f i)).symm)
    rw [map_smul, tensorPowerSelfToRing, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebra_apply, smul_assoc, ← hf]
  | add x y hx hy => rw [map_add, add_smul, ← hx, ← hy]

/-- The comultiplication of `Γ*_R(R)`, `γₙ ↦ Σ_{a+b=n} γₐ ⊗ γ_b` on the divided powers
`γₙ = 1 ⊗ ⋯ ⊗ 1`. -/
def dividedPowerComul :
    DividedPowerCoalgebra R R →ₗ[R] DividedPowerCoalgebra R R ⊗[R] DividedPowerCoalgebra R R :=
  toModule R ℕ _ fun n => LinearMap.smulRight
    (tensorPowerSelfToRing R n ∘ₗ (TensorPower.symmetricTensors R n R).subtype)
    (∑ p ∈ Finset.antidiagonal n,
      lof R ℕ _ p.1 (dividedPowerGen R p.1) ⊗ₜ lof R ℕ _ p.2 (dividedPowerGen R p.2))

/-- The counit of `Γ*_R(R)`, the identification `Γ^0 ≅ R` on degree `0`. -/
def dividedPowerCounit : DividedPowerCoalgebra R R →ₗ[R] R :=
  tensorPowerSelfToRing R 0 ∘ₗ (TensorPower.symmetricTensors R 0 R).subtype ∘ₗ
    component R ℕ _ 0

/-- The degree-`l` component of a homogeneous element of degree `k ≠ l` vanishes. -/
theorem component_lof_of_ne {k l : ℕ} (h : k ≠ l) (x : TensorPower.symmetricTensors R k R) :
    component R ℕ _ l (lof R ℕ (fun n => TensorPower.symmetricTensors R n R) k x) = 0 := by
  rw [component.of, dif_neg h]

/-- The bidegree `(a, b)` component of `γᵢ ⊗ γⱼ`. -/
theorem toTensorPower_dividedPowerGen (a b i j : ℕ) :
    DividedPowerCoalgebra.toTensorPower R R a b
      (lof R ℕ _ i (dividedPowerGen R i) ⊗ₜ lof R ℕ _ j (dividedPowerGen R j)) =
      if (i, j) = (a, b) then
        tprod R (fun _ : Fin a => (1 : R)) ⊗ₜ tprod R (fun _ => (1 : R))
      else 0 := by
  rw [DividedPowerCoalgebra.toTensorPower_tmul]
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp h
    rw [component.lof_self, component.lof_self]
    rfl
  · rcases not_and_or.mp (fun h' => h (Prod.ext_iff.mpr h')) with h | h
    · rw [component_lof_of_ne R h, ZeroMemClass.coe_zero, TensorProduct.zero_tmul]
    · rw [component_lof_of_ne R h, ZeroMemClass.coe_zero, TensorProduct.tmul_zero]

/-- `R^{⊗0} ≅ R` agrees with `PiTensorProduct.isEmptyEquiv`. -/
theorem tensorPowerSelfToRing_zero (y : ⨂[R]^0 R) :
    tensorPowerSelfToRing R 0 y = PiTensorProduct.isEmptyEquiv (Fin 0) y := by
  induction y using PiTensorProduct.induction_on with
  | smul_tprod r f =>
    rw [map_smul, map_smul, tensorPowerSelfToRing, PiTensorProduct.lift.tprod,
      MultilinearMap.mkPiAlgebra_apply, isEmptyEquiv_apply_tprod]
    simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Deconcatenation sends `1 ⊗ ⋯ ⊗ 1` to `(1 ⊗ ⋯ ⊗ 1) ⊗ (1 ⊗ ⋯ ⊗ 1)`. -/
theorem mulEquiv_symm_tprod_one (a b : ℕ) :
    (TensorPower.mulEquiv (R := R) (M := R) (n := a) (m := b)).symm
      (tprod R (fun _ => (1 : R))) =
      tprod R (fun _ : Fin a => (1 : R)) ⊗ₜ tprod R (fun _ : Fin b => (1 : R)) := by
  rw [LinearEquiv.symm_apply_eq, ← TensorPower.gMul_def, TensorPower.tprod_mul_tprod]
  refine congrArg (tprod R) (funext fun i => ?_)
  induction i using Fin.addCases with
  | left i => exact (Fin.append_left (fun _ : Fin a => (1 : R)) (fun _ : Fin b => 1) i).symm
  | right i => exact (Fin.append_right (fun _ : Fin a => (1 : R)) (fun _ : Fin b => 1) i).symm

/-- The divided power coalgebra `Γ*_R(R)` of the free module of rank one (the divided power
algebra `R⟨x⟩` with `Δ γₙ(x) = Σ_{a+b=n} γₐ(x) ⊗ γ_b(x)`, `ε γₙ(x) = δ_{n0}`). -/
theorem DividedPowerCoalgebra.isComulCounit_self :
    DividedPowerCoalgebra.IsComulCounit R R (dividedPowerComul R) (dividedPowerCounit R) := by
  have hδ : ∀ (n a b : ℕ) (x : TensorPower.symmetricTensors R n R),
      DividedPowerCoalgebra.toTensorPower R R a b (dividedPowerComul R (lof R ℕ _ n x)) =
        tensorPowerSelfToRing R n x • ∑ p ∈ Finset.antidiagonal n,
          if p = (a, b) then
            tprod R (fun _ : Fin a => (1 : R)) ⊗ₜ tprod R (fun _ => (1 : R))
          else 0 := by
    intro n a b x
    rw [dividedPowerComul, toModule_lof, LinearMap.smulRight_apply, map_smul, map_sum]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => toTensorPower_dividedPowerGen R a b _ _)
  refine ⟨fun a b x => ?_, fun n a b hab x => ?_, fun x => ?_, fun n hn x => ?_⟩
  · rw [hδ, Finset.sum_ite_eq', if_pos (show (a, b) ∈ Finset.antidiagonal (a + b) from
      Finset.mem_antidiagonal.mpr rfl)]
    conv_rhs => rw [tensorPowerSelf_eq_smul R (a + b) x]
    rw [map_smul, mulEquiv_symm_tprod_one]
  · rw [hδ, Finset.sum_eq_zero, smul_zero]
    intro p hp
    rw [if_neg]
    rintro rfl
    exact hab (Finset.mem_antidiagonal.mp hp)
  · rw [dividedPowerCounit, LinearMap.comp_apply, LinearMap.comp_apply, component.lof_self,
      Submodule.subtype_apply, tensorPowerSelfToRing_zero]
  · rw [dividedPowerCounit, LinearMap.comp_apply, LinearMap.comp_apply, component_lof_of_ne R hn,
      map_zero, map_zero]

end RankOne

/-- The divided power coalgebra `Γ*_ℤ(ℤ)` of the free abelian group of rank one: the divided power
algebra `ℤ⟨x⟩ = ⨁ₙ ℤ γₙ(x)` with `Δ γₙ(x) = Σ_{a+b=n} γₐ(x) ⊗ γ_b(x)` and `ε γₙ(x) = δ_{n0}`.
Catalogue: ht-con-divided-power-coalgebra. -/
theorem DividedPowerCoalgebra.isComulCounit_int :
    IsComulCounit ℤ ℤ (dividedPowerComul ℤ) (dividedPowerCounit ℤ) :=
  DividedPowerCoalgebra.isComulCounit_self ℤ

/-- Inhabitant: `Γ*_ℤ(ℤ)` with its comultiplication and counit.
Catalogue: ht-con-divided-power-coalgebra. -/
example : DividedPowerCoalgebra.IsComulCounit ℤ ℤ (dividedPowerComul ℤ) (dividedPowerCounit ℤ) :=
  DividedPowerCoalgebra.isComulCounit_int
