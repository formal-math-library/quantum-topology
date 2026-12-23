import Canon.RingTheory.GradedAlgebra.Coalgebra
import Mathlib.RingTheory.Bialgebra.Basic
import Mathlib.RingTheory.Coalgebra.TensorProduct
import Mathlib.RingTheory.GradedAlgebra.AlgHom
import Mathlib.RingTheory.MvPolynomial.Homogeneous

open scoped TensorProduct DirectSum
open MvPolynomial

namespace GradedSanity

section Triv

variable (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]

/-- The grading of `M` concentrated in degree `0`. -/
def triv : ℕ → Submodule R M := fun n => if n = 0 then ⊤ else ⊥

variable {R M}

theorem mem_triv_zero (m : M) : m ∈ triv R M 0 := by simp [triv]

theorem eq_zero_of_mem_triv {n : ℕ} (hn : n ≠ 0) {m : M} (h : m ∈ triv R M n) : m = 0 := by
  simpa [triv, hn] using h

variable (R M) in
/-- The decomposition `M = M_0` of the grading concentrated in degree `0`. -/
noncomputable def trivDecompose : M →ₗ[R] ⨁ n, triv R M n :=
  DirectSum.lof R ℕ (fun n => triv R M n) 0 ∘ₗ
    LinearMap.codRestrict (triv R M 0) LinearMap.id fun m => mem_triv_zero m

noncomputable instance trivDecomposition : DirectSum.Decomposition (triv R M) where
  decompose' := trivDecompose R M
  left_inv m := by
    simp [trivDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
  right_inv x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of i y =>
      obtain ⟨y, hy⟩ := y
      rcases eq_or_ne i 0 with rfl | hi
      · simp [trivDecompose, DirectSum.lof_eq_of, DirectSum.coeAddMonoidHom_of]
        rfl
      · obtain rfl := eq_zero_of_mem_triv hi hy
        simp
        exact (map_zero (DirectSum.of (fun n => triv R M n) i)).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

variable {A : Type*} [Semiring A] [Algebra R A]

noncomputable instance trivGradedAlgebra : GradedAlgebra (triv R A) where
  one_mem := mem_triv_zero 1
  mul_mem := by
    intro i j a b ha hb
    rcases eq_or_ne i 0 with rfl | hi
    · rcases eq_or_ne j 0 with rfl | hj
      · rw [zero_add]; exact mem_triv_zero _
      · rw [eq_zero_of_mem_triv hj hb, mul_zero]; exact zero_mem _
    · rw [eq_zero_of_mem_triv hi ha, zero_mul]; exact zero_mem _
  decompose' := trivDecompose R A
  left_inv := (trivDecomposition (R := R) (M := A)).left_inv
  right_inv := (trivDecomposition (R := R) (M := A)).right_inv

end Triv

/-- `ℚ[X]`, graded by degree through `MvPolynomial.gradedAlgebra`. -/
abbrev P : Type := MvPolynomial Unit ℚ

/-- The degree grading of `ℚ[X]`: `X` has degree `1`. -/
abbrev degP : ℕ → Submodule ℚ P := homogeneousSubmodule Unit ℚ

attribute [local instance] MvPolynomial.gradedAlgebra

theorem X_mem : (X () : P) ∈ degP 1 := (mem_homogeneousSubmodule 1 _).2 (isHomogeneous_X ℚ ())

theorem one_mem_degP : (1 : P) ∈ degP 0 := SetLike.GradedOne.one_mem

theorem XX_mem : (X () * X () : P) ∈ degP 2 := SetLike.GradedMul.mul_mem X_mem X_mem

/-- `ψX = X ⊗ 1 + 1 ⊗ X`, extended multiplicatively. -/
noncomputable def primComul : P →ₐ[ℚ] P ⊗[ℚ] P := aeval fun _ => X () ⊗ₜ 1 + 1 ⊗ₜ X ()

/-- `ψX = X ⊗ 1 + 1 ⊗ X + X ⊗ X`, extended multiplicatively. -/
noncomputable def shiftedComul : P →ₐ[ℚ] P ⊗[ℚ] P :=
  aeval fun _ => X () ⊗ₜ 1 + 1 ⊗ₜ X () + X () ⊗ₜ X ()

/-- The counit `X ↦ 0` (the constant coefficient). -/
noncomputable def evalZero : P →ₐ[ℚ] ℚ := aeval fun _ => 0

/-- `ℚ[X]` with `X` primitive: a genuine coalgebra (graded, with `X` odd). -/
noncomputable abbrev primBialgebra : Bialgebra ℚ P :=
  Bialgebra.ofAlgHom primComul evalZero
    (by
      refine MvPolynomial.algHom_ext fun _ => ?_
      simp [primComul, Algebra.TensorProduct.one_def, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel)
    (by refine MvPolynomial.algHom_ext fun _ => ?_; simp [primComul, evalZero])
    (by refine MvPolynomial.algHom_ext fun _ => ?_; simp [primComul, evalZero])

/-- `ℚ[X]` with `1 + X` group-like: a coalgebra whose counit is graded but whose coproduct is
not. -/
noncomputable abbrev shiftedBialgebra : Bialgebra ℚ P :=
  Bialgebra.ofAlgHom shiftedComul evalZero
    (by
      refine MvPolynomial.algHom_ext fun _ => ?_
      simp [shiftedComul, Algebra.TensorProduct.one_def, TensorProduct.add_tmul,
        TensorProduct.tmul_add]
      abel)
    (by refine MvPolynomial.algHom_ext fun _ => ?_; simp [shiftedComul, evalZero])
    (by refine MvPolynomial.algHom_ext fun _ => ?_; simp [shiftedComul, evalZero])

/-- The degree `1` monomial exponent. -/
noncomputable abbrev s : Unit →₀ ℕ := Finsupp.single () 1

/-- `a ⊗ b ↦ coeff_X(a) · coeff_X(b)`. -/
noncomputable def coeffXX : P ⊗[ℚ] P →ₗ[ℚ] ℚ :=
  TensorProduct.lift ((LinearMap.mul ℚ ℚ).compl₁₂ (lcoeff (R := ℚ) s) (lcoeff (R := ℚ) s))

theorem coeffXX_tmul (a b : P) : coeffXX (a ⊗ₜ b) = coeff s a * coeff s b := by
  rw [coeffXX, TensorProduct.lift.tmul]
  rfl

theorem coeff_s_of_mem {n : ℕ} (hn : n ≠ 1) {a : P} (ha : a ∈ degP n) : coeff s a = 0 :=
  IsHomogeneous.coeff_eq_zero ha (by rw [Finsupp.degree_single]; exact Ne.symm hn)

theorem coeff_s_X : coeff s (X () : P) = 1 := coeff_X_same ()

theorem coeffXX_eq_zero_of_mem {t : P ⊗[ℚ] P} (ht : t ∈ TensorProduct.grade degP degP 1) :
    coeffXX t = 0 := by
  refine (iSup_le fun p => Submodule.map₂_le.2 fun a ha b hb => ?_ :
    TensorProduct.grade degP degP 1 ≤ LinearMap.ker coeffXX) ht
  obtain ⟨⟨i, j⟩, hij⟩ := p
  rw [LinearMap.mem_ker, TensorProduct.mk_apply, coeffXX_tmul]
  rcases (by dsimp only at hij; omega : i = 0 ∨ j = 0) with rfl | rfl
  · rw [coeff_s_of_mem zero_ne_one ha, zero_mul]
  · rw [coeff_s_of_mem zero_ne_one hb, mul_zero]

/-- The Koszul swap on homogeneous tensors: `γ(c ⊗ d) = (-1)^{|c||d|} d ⊗ c`. -/
theorem internalGradedComm_tmul {R ι C D : Type*} [CommRing R] [CommSemiring ι]
    [Module ι (Additive ℤˣ)] [DecidableEq ι] [AddCommGroup C] [Module R C] [AddCommGroup D]
    [Module R D] (𝒞 : ι → Submodule R C) (𝒟 : ι → Submodule R D) [DirectSum.Decomposition 𝒞]
    [DirectSum.Decomposition 𝒟] {i j : ι} {c : C} {d : D} (hc : c ∈ 𝒞 i) (hd : d ∈ 𝒟 j) :
    TensorProduct.internalGradedComm 𝒞 𝒟 (c ⊗ₜ d) = ((-1 : ℤˣ) ^ (j * i)) • (d ⊗ₜ c) := by
  simp only [TensorProduct.internalGradedComm, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    DirectSum.decomposeLinearEquiv_apply, DirectSum.decompose_of_mem _ hc,
    DirectSum.decompose_of_mem _ hd]
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R, TensorProduct.gradedComm_of_tmul_of]
  simp only [map_zsmul_unit, TensorProduct.congr_symm_tmul,
    DirectSum.decomposeLinearEquiv_symm_apply, DirectSum.lof_eq_of, DirectSum.decompose_symm_of]

/-- For gradings concentrated in degree `0` the Koszul swap is the unsigned swap. -/
theorem internalGradedComm_triv (R C D : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] :
    TensorProduct.internalGradedComm (triv R C) (triv R D) = TensorProduct.comm R C D := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun c d => ?_)
  simp only [LinearEquiv.coe_coe]
  rw [internalGradedComm_tmul _ _ (mem_triv_zero c) (mem_triv_zero d), TensorProduct.comm_tmul]
  simp

/-- `R` itself, with `φ` its product, `η = id` and the grading concentrated in degree `0`,
is a graded `R`-algebra. -/
theorem gradedAlgebra_self : Nonempty (GradedAlgebra (triv ℚ ℚ)) := ⟨inferInstance⟩

/-- Non-instance: `ℚ` with everything in degree `1` is not a graded algebra, since the unit must
lie in degree `0`. -/
theorem not_gradedAlgebra_degree_one :
    ¬ Nonempty (GradedAlgebra fun n : ℕ => if n = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) := by
  rintro ⟨h⟩
  have h1 : (1 : ℚ) ∈ (if (0 : ℕ) = 1 then (⊤ : Submodule ℚ ℚ) else ⊥) :=
    h.one_mem
  simp at h1

/-- The identity augmentation of `R`. -/
def idAug : GradedAlgebra.Augmentation (triv ℚ ℚ) where
  toAlgHom := AlgHom.id ℚ ℚ
  map_eq_zero_of_ne' := by intro n hn a ha; exact eq_zero_of_mem_triv hn ha

/-- For `A = R` with `ε = id`, `IA = 0`. -/
theorem idAug_ideal : idAug.ideal = ⊥ := by
  ext a
  simp [GradedAlgebra.Augmentation.ideal, idAug, RingHom.mem_ker]

/-- Non-instance: evaluation at `1` is an algebra map `ℚ[X] → ℚ` but is not an augmentation of
the graded algebra `ℚ[X]` (it is nonzero on `X`, in degree `1`). -/
theorem aeval_one_ne_augmentation (ε : GradedAlgebra.Augmentation degP) :
    ε.toAlgHom ≠ aeval fun _ => (1 : ℚ) := by
  intro h
  have h0 : ε.toAlgHom (X ()) = 0 := ε.map_eq_zero_of_ne' one_ne_zero (X ()) X_mem
  rw [h, aeval_X] at h0
  exact one_ne_zero h0

/-- The constant-coefficient augmentation of `ℚ[X]` graded in degree `0` only. -/
noncomputable def constAug : GradedAlgebra.Augmentation (triv ℚ P) where
  toAlgHom := aeval fun _ => (0 : ℚ)
  map_eq_zero_of_ne' := by
    intro n hn a ha
    rw [eq_zero_of_mem_triv hn ha]
    exact map_zero (aeval fun _ : Unit => (0 : ℚ))

/-- Characterisation (`IA = ker ε`, not the positive-degree part): for `ℚ[X]` concentrated in
degree `0` with `ε(X) = 0`, `X ∈ IA`. -/
theorem X_mem_constAug_ideal : (X () : P) ∈ constAug.ideal := by
  simp [GradedAlgebra.Augmentation.ideal, constAug, RingHom.mem_ker]

section AugmentationGradedAlgHom

variable {R A : Type*} [CommSemiring R] [Semiring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜]

/-- An augmentation of `𝒜` is a map of graded algebras `𝒜 →ₐᵍ[R] triv R R` to `R` concentrated in
degree `0` (Mathlib's `GradedAlgHom`), with the same underlying `AlgHom`. -/
def augmentationEquivGradedAlgHom :
    GradedAlgebra.Augmentation 𝒜 ≃ (𝒜 →ₐᵍ[R] triv R R) where
  toFun ε :=
    { toAlgHom := ε.toAlgHom
      map_mem := fun {n} {a} ha => by
        rcases eq_or_ne n 0 with rfl | hn
        · exact mem_triv_zero _
        · rw [show ε.toAlgHom.toRingHom a = 0 from ε.map_eq_zero_of_ne' hn a ha]
          exact zero_mem _ }
  invFun f :=
    { toAlgHom := f.toAlgHom
      map_eq_zero_of_ne' := fun hn a ha => eq_zero_of_mem_triv hn (f.map_mem ha) }
  left_inv _ := rfl
  right_inv _ := rfl

/-- Agreement with Mathlib: augmentations of `𝒜` correspond to Mathlib's graded algebra maps
`𝒜 →ₐᵍ[R] triv R R` (`R` concentrated in degree `0`), keeping the underlying `AlgHom`. -/
theorem augmentation_equiv_gradedAlgHom :
    ∃ e : GradedAlgebra.Augmentation 𝒜 ≃ (𝒜 →ₐᵍ[R] triv R R),
      ∀ ε, (e ε).toAlgHom = ε.toAlgHom :=
  ⟨augmentationEquivGradedAlgHom 𝒜, fun _ => rfl⟩

end AugmentationGradedAlgHom

/-- Characterisation: `X ⊗ 1` (degrees `1 + 0`) lies in degree `1` of `ℚ[X] ⊗ ℚ[X]`. -/
theorem X_tmul_one_mem_grade : (X () ⊗ₜ[ℚ] (1 : P)) ∈ TensorProduct.grade degP degP 1 :=
  Submodule.mem_iSup_of_mem (⟨(1, 0), rfl⟩ : {ij : ℕ × ℕ // ij.1 + ij.2 = 1})
    (Submodule.apply_mem_map₂ _ X_mem one_mem_degP)

/-- Degenerate case: for gradings concentrated in degree `0`, the tensor product is concentrated in
degree `0`: `(M ⊗ N)_0 = M ⊗ N` and `(M ⊗ N)_n = 0` for `n ≠ 0`. -/
theorem grade_triv (R M N : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    [AddCommMonoid N] [Module R N] :
    TensorProduct.grade (triv R M) (triv R N) = triv R (M ⊗[R] N) := by
  funext n
  rcases eq_or_ne n 0 with rfl | hn
  · refine (eq_top_iff.2 fun x _ => ?_).trans (by simp [triv])
    clear ‹x ∈ ⊤›
    induction x using TensorProduct.induction_on with
    | zero => exact zero_mem _
    | tmul m n' =>
      exact Submodule.mem_iSup_of_mem (⟨(0, 0), rfl⟩ : {ij : ℕ × ℕ // ij.1 + ij.2 = 0})
        (Submodule.apply_mem_map₂ _ (mem_triv_zero m) (mem_triv_zero n'))
    | add x y hx hy => exact add_mem hx hy
  · rw [show triv R (M ⊗[R] N) n = ⊥ by simp [triv, hn], TensorProduct.grade, iSup_eq_bot]
    rintro ⟨⟨i, j⟩, hij⟩
    rcases eq_or_ne i 0 with rfl | hi
    · have hj : j ≠ 0 := by rintro rfl; exact hn hij.symm
      simp [triv, hj, Submodule.map₂_bot_right]
    · simp [triv, hi, Submodule.map₂_bot_left]

/-- Agreement: the product of Mathlib's `degP ᵍ⊗[ℚ] degP` carries May–Ponto's Koszul sign,
`(1 ⊗ X)(X ⊗ 1) = (-1)^{1·1} X ⊗ X`. -/
theorem one_tmul_X_mul_X_tmul_one :
    ((1 : P) ᵍ⊗ₜ[ℚ] (X () : P) * (X () : P) ᵍ⊗ₜ[ℚ] (1 : P) : degP ᵍ⊗[ℚ] degP) =
      -((X () : P) ᵍ⊗ₜ[ℚ] (X () : P)) := by
  have := GradedTensorProduct.tmul_coe_mul_coe_tmul (𝒜 := degP) (ℬ := degP) (1 : P)
    (⟨X (), X_mem⟩ : degP 1) (⟨X (), X_mem⟩ : degP 1) (1 : P)
  simpa [Units.neg_smul] using this

/-- Non-instance: `ℚ[X]` with `X` in degree `1` is commutative but not graded-commutative, since
`X · X ≠ (-1)^{1·1} X · X`. -/
theorem not_isGradedComm_poly : ¬ GradedAlgebra.IsGradedComm degP := by
  intro h
  have e := h.mul'_comm (X () ⊗ₜ X ())
  have hc : GradedTensorProduct.comm degP degP (GradedTensorProduct.of ℚ degP degP (X () ⊗ₜ X ())) =
      -GradedTensorProduct.of ℚ degP degP (X () ⊗ₜ X ()) := by
    rw [show GradedTensorProduct.of ℚ degP degP (X () ⊗ₜ X ()) =
      (((⟨X (), X_mem⟩ : degP 1) : P) ᵍ⊗ₜ[ℚ] ((⟨X (), X_mem⟩ : degP 1) : P)) from rfl,
      GradedTensorProduct.comm_coe_tmul_coe]
    simp [Units.neg_smul]
  rw [hc, map_neg, LinearEquiv.symm_apply_apply, map_neg, LinearMap.mul'_apply] at e
  have := congrArg (coeff (Finsupp.single () 2)) e
  simp [← sq, coeff_X_pow] at this
  norm_num at this

/-- An algebra concentrated in degree `0` is graded-commutative iff it is commutative. -/
theorem isGradedComm_triv_iff (R A : Type*) [CommRing R] [Ring A] [Algebra R A] :
    GradedAlgebra.IsGradedComm (triv R A) ↔ ∀ a b : A, a * b = b * a := by
  have key : ∀ a b : A, GradedTensorProduct.comm (triv R A) (triv R A)
      (GradedTensorProduct.of R _ _ (a ⊗ₜ b)) = GradedTensorProduct.of R _ _ (b ⊗ₜ a) := by
    intro a b
    rw [show GradedTensorProduct.of R (triv R A) (triv R A) (a ⊗ₜ b) =
      (((⟨a, mem_triv_zero a⟩ : triv R A 0) : A) ᵍ⊗ₜ[R]
        ((⟨b, mem_triv_zero b⟩ : triv R A 0) : A)) from rfl,
      GradedTensorProduct.comm_coe_tmul_coe]
    simp
  constructor
  · intro h a b
    have := h.mul'_comm (a ⊗ₜ b)
    rw [key, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, LinearMap.mul'_apply] at this
    exact this.symm
  · intro h
    refine ⟨fun x => ?_⟩
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      rw [key, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, h]
    | add x y hx hy => simp only [map_add, hx, hy]

/-- Agreement: the degree-`n` part `TensorProduct.grade 𝒞 𝒞 n` of `C ⊗ C` used in this module is
`Submodule.tensorAntidiagonal 𝒞 n`, the one in the reused class `GradedCoalgebra`
(qt-def-graded-coalgebra). The two suprema differ only in indexing over a subtype or over pairs with
a proof. -/
theorem grade_eq_tensorAntidiagonal {R ι C : Type*} [CommSemiring R] [AddMonoid ι]
    [AddCommMonoid C] [Module R C] (𝒞 : ι → Submodule R C) (n : ι) :
    TensorProduct.grade 𝒞 𝒞 n = Submodule.tensorAntidiagonal 𝒞 n :=
  iSup_subtype (p := fun ij : ι × ι => ij.1 + ij.2 = n)
    (f := fun p => Submodule.map₂ (TensorProduct.mk R C C) (𝒞 p.1.1) (𝒞 p.1.2))

/-- `R` itself, with `ψ(r) = 1 ⊗ r` (the inverse of `R ⊗ R ≅ R`), `ε = id` and the grading
concentrated in degree `0`, is a graded coalgebra. -/
theorem gradedCoalgebra_self : Nonempty (GradedCoalgebra (triv ℚ ℚ)) :=
  ⟨{ trivDecomposition with
    comul_mem := by
      intro n c hc
      rw [← grade_eq_tensorAntidiagonal]
      rcases eq_or_ne n 0 with rfl | hn
      · rw [CommSemiring.comul_apply]
        exact Submodule.mem_iSup_of_mem (⟨(0, 0), rfl⟩ : {ij : ℕ × ℕ // ij.1 + ij.2 = 0})
          (Submodule.apply_mem_map₂ _ (mem_triv_zero 1) (mem_triv_zero c))
      · rw [eq_zero_of_mem_triv hn hc, map_zero]
        exact zero_mem _
    counit_eq_zero := by
      intro n hn c hc
      rw [eq_zero_of_mem_triv hn hc, map_zero] }⟩

section Shifted

attribute [local instance] shiftedBialgebra

/-- Non-instance: `ℚ[X]` with `1 + X` group-like is a coalgebra with graded counit, but
`ψX = X ⊗ 1 + 1 ⊗ X + X ⊗ X` has a component in degree `2`, so no `GradedCoalgebra` structure
exists on it (the class carries the decomposition as data, hence `Nonempty`). -/
theorem not_gradedCoalgebra_shifted : ¬ Nonempty (GradedCoalgebra degP) := by
  rintro ⟨h⟩
  have h1 := h.comul_mem 1 (X ()) X_mem
  rw [← grade_eq_tensorAntidiagonal] at h1
  have h0 := coeffXX_eq_zero_of_mem h1
  rw [show Coalgebra.comul (R := ℚ) (X () : P) = shiftedComul (X ()) from rfl] at h0
  simp only [shiftedComul, aeval_X, map_add, coeffXX_tmul, coeff_s_X,
    coeff_s_of_mem zero_ne_one one_mem_degP] at h0
  norm_num at h0

end Shifted

section Prim

attribute [local instance] primBialgebra

/-- Non-instance: `ℚ[X]` with `X` odd and primitive is cocommutative in Mathlib's unsigned sense
but not graded-cocommutative. `ψ(X²)` contains `2 X ⊗ X`, which `γ` sends to `-2 X ⊗ X`. -/
theorem not_isGradedCocomm_prim : ¬ GradedCoalgebra.IsGradedCocomm degP := by
  intro h
  have e := congrArg coeffXX (h.comul_comm (X () * X ()))
  have hψ : Coalgebra.comul (R := ℚ) (X () * X () : P) =
      (X () ⊗ₜ 1) * (X () ⊗ₜ 1) + ((X () ⊗ₜ 1) * (1 ⊗ₜ X ()) + (X () ⊗ₜ 1) * (1 ⊗ₜ X ())) +
        (1 ⊗ₜ X ()) * (1 ⊗ₜ X ()) := by
    change primComul (X () * X ()) = _
    simp only [primComul, map_mul, aeval_X]
    ring
  have g1 : TensorProduct.internalGradedComm degP degP ((X () * X () : P) ⊗ₜ (1 : P)) =
      1 ⊗ₜ (X () * X ()) := by
    rw [internalGradedComm_tmul degP degP XX_mem one_mem_degP]; simp
  have g2 : TensorProduct.internalGradedComm degP degP ((X () : P) ⊗ₜ (X () : P)) =
      -(X () ⊗ₜ X ()) := by
    rw [internalGradedComm_tmul degP degP X_mem X_mem]; simp [Units.neg_smul]
  have g3 : TensorProduct.internalGradedComm degP degP ((1 : P) ⊗ₜ (X () * X () : P)) =
      (X () * X ()) ⊗ₜ 1 := by
    rw [internalGradedComm_tmul degP degP one_mem_degP XX_mem]; simp
  rw [hψ] at e
  simp only [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, map_add, map_neg, g1, g2, g3,
    coeffXX_tmul, coeff_s_X, coeff_s_of_mem zero_ne_one one_mem_degP,
    coeff_s_of_mem (by norm_num) XX_mem] at e
  norm_num at e

end Prim

/-- Agreement: for a grading concentrated in degree `0`, graded cocommutativity is Mathlib's
`Coalgebra.IsCocomm`. -/
theorem isGradedCocomm_triv_iff (R C : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [Coalgebra R C] : GradedCoalgebra.IsGradedCocomm (triv R C) ↔ Coalgebra.IsCocomm R C := by
  constructor
  · intro h
    exact ⟨LinearMap.ext fun c => by simpa [internalGradedComm_triv] using h.comul_comm c⟩
  · intro h
    exact ⟨fun c => by
      rw [internalGradedComm_triv]; exact LinearMap.congr_fun h.comm_comp_comul c⟩

/-- The weight grading of `ℚ[X]` with `X` in degree `2` (even). -/
abbrev degE : ℕ → Submodule ℚ P := weightedHomogeneousSubmodule ℚ fun _ : Unit => 2

section Even

attribute [local instance] primBialgebra MvPolynomial.weightedDecomposition

theorem even_of_mem_degE {n : ℕ} {a : P} (ha : a ∈ degE n) (h : a ≠ 0) : Even n := by
  obtain ⟨d, hd⟩ := exists_coeff_ne_zero h
  rw [← ha hd, Finsupp.weight_apply]
  exact Finset.even_sum _ fun s _ => by simp only [smul_eq_mul]; exact even_two.mul_left _

/-- With every degree even, the Koszul swap is the unsigned swap. -/
theorem internalGradedComm_degE :
    TensorProduct.internalGradedComm degE degE = TensorProduct.comm ℚ P P := by
  refine LinearEquiv.toLinearMap_injective (TensorProduct.ext' fun a b => ?_)
  simp only [LinearEquiv.coe_coe, TensorProduct.comm_tmul]
  induction a using DirectSum.Decomposition.inductionOn degE with
  | zero => simp
  | add a a' ha ha' => rw [TensorProduct.add_tmul, map_add, ha, ha', TensorProduct.tmul_add]
  | homogeneous a =>
    induction b using DirectSum.Decomposition.inductionOn degE with
    | zero => simp
    | add b b' hb hb' => rw [TensorProduct.tmul_add, map_add, hb, hb', TensorProduct.add_tmul]
    | homogeneous b =>
      rename_i i j
      obtain ⟨a, ha⟩ := a
      obtain ⟨b, hb⟩ := b
      rw [internalGradedComm_tmul degE degE ha hb]
      rcases eq_or_ne a 0 with rfl | ha0
      · simp
      · rw [(even_of_mem_degE ha ha0).mul_left j |>.neg_one_pow, one_smul]

/-- Inhabitant: `ℚ[X]` with `X` primitive in even degree `2` (the rational homology of `ΩS³`,
`ψ(Xⁿ) = ∑ (n choose k) Xᵏ ⊗ Xⁿ⁻ᵏ`) is graded-cocommutative. -/
theorem isGradedCocomm_evenPrim : GradedCoalgebra.IsGradedCocomm degE where
  comul_comm c := by
    rw [internalGradedComm_degE]
    change TensorProduct.comm ℚ P P (primComul c) = primComul c
    have : (Algebra.TensorProduct.comm ℚ P P).toAlgHom.comp primComul = primComul :=
      MvPolynomial.algHom_ext fun _ => by simp [primComul, add_comm]
    exact DFunLike.congr_fun this c

end Even

section Prim

attribute [local instance] primBialgebra

/-- Test for the sign: with `X` odd and primitive, the coproduct of `X ⊗ X` in
`ℚ[X] ⊗ ℚ[X]` is `(X⊗X)⊗(1⊗1) + (X⊗1)⊗(1⊗X) + (1⊗(-X))⊗(X⊗1) + (1⊗1)⊗(X⊗X)`. The third term is
`-(1⊗X)⊗(X⊗1)`, with the sign `(-1)^{|X||X|}` from passing `X` past `X`. -/
theorem tensorCoalgebraStruct_comul_X_tmul_X :
    (GradedCoalgebra.tensorCoalgebraStruct degP degP).comul ((X () : P) ⊗ₜ[ℚ] (X () : P)) =
      ((X () : P) ⊗ₜ[ℚ] (X () : P)) ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] (1 : P)) +
        ((X () : P) ⊗ₜ[ℚ] (1 : P)) ⊗ₜ[ℚ] ((1 : P) ⊗ₜ[ℚ] (X () : P)) +
        ((1 : P) ⊗ₜ[ℚ] (-X () : P)) ⊗ₜ[ℚ] ((X () : P) ⊗ₜ[ℚ] (1 : P)) +
        ((1 : P) ⊗ₜ[ℚ] (1 : P)) ⊗ₜ[ℚ] ((X () : P) ⊗ₜ[ℚ] (X () : P)) := by
  have hψ : Coalgebra.comul (R := ℚ) (X () : P) = X () ⊗ₜ 1 + 1 ⊗ₜ X () := by
    change primComul (X ()) = _
    simp [primComul]
  have g11 : TensorProduct.internalGradedComm degP degP ((1 : P) ⊗ₜ (1 : P)) = 1 ⊗ₜ 1 := by
    rw [internalGradedComm_tmul degP degP one_mem_degP one_mem_degP]; simp
  have g1X : TensorProduct.internalGradedComm degP degP ((1 : P) ⊗ₜ (X () : P)) = X () ⊗ₜ 1 := by
    rw [internalGradedComm_tmul degP degP one_mem_degP X_mem]; simp
  have gX1 : TensorProduct.internalGradedComm degP degP ((X () : P) ⊗ₜ (1 : P)) = 1 ⊗ₜ X () := by
    rw [internalGradedComm_tmul degP degP X_mem one_mem_degP]; simp
  have gXX₀ : TensorProduct.internalGradedComm degP degP ((X () : P) ⊗ₜ (X () : P)) =
      -(X () ⊗ₜ X ()) := by
    rw [internalGradedComm_tmul degP degP X_mem X_mem]; simp [Units.neg_smul]
  have gXX : TensorProduct.internalGradedComm degP degP ((X () : P) ⊗ₜ (X () : P)) =
      (-X () : P) ⊗ₜ (X () : P) :=
    gXX₀.trans (TensorProduct.neg_tmul _ _).symm
  delta GradedCoalgebra.tensorCoalgebraStruct
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, hψ, TensorProduct.add_tmul,
    TensorProduct.tmul_add, map_add, LinearEquiv.coe_coe,
    LinearEquiv.trans_apply, TensorProduct.assoc_tmul, TensorProduct.congr_tmul,
    LinearEquiv.refl_apply, TensorProduct.assoc_symm_tmul, g11, g1X, gX1, gXX]
  abel

end Prim

/-- Agreement: for gradings concentrated in degree `0` the coproduct of `C ⊗ D` is Mathlib's
unsigned tensor-product coproduct. -/
theorem tensorCoalgebraStruct_triv (R C D : Type*) [CommRing R] [AddCommGroup C] [Module R C]
    [AddCommGroup D] [Module R D] [CoalgebraStruct R C] [CoalgebraStruct R D] :
    (GradedCoalgebra.tensorCoalgebraStruct (triv R C) (triv R D)).comul =
      Coalgebra.comul (R := R) (A := C ⊗[R] D) := by
  refine TensorProduct.ext' fun c d => ?_
  rw [TensorProduct.comul_tmul]
  delta GradedCoalgebra.tensorCoalgebraStruct
  simp only [internalGradedComm_triv, LinearMap.comp_apply, TensorProduct.map_tmul]
  generalize Coalgebra.comul (R := R) c = x
  generalize Coalgebra.comul (R := R) d = y
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul c₁ c₂ =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | tmul d₁ d₂ => simp
    | add y₁ y₂ h₁ h₂ => simp only [TensorProduct.tmul_add, map_add, h₁, h₂]
  | add x₁ x₂ h₁ h₂ => simp only [TensorProduct.add_tmul, map_add, h₁, h₂]

/-- Inhabitant: the augmentation of the polynomial algebra `ℚ[X]`, `X` in degree `1`. `ε` is
evaluation at `0`, the constant coefficient, which vanishes on every homogeneous polynomial of
positive degree. Its augmentation ideal is `(X)` (`augPoly_prepWitness_ideal`).
Catalogue: ht-def-augmentation-ideal-4. -/
noncomputable def augPoly_prepWitness : GradedAlgebra.Augmentation degP where
  toAlgHom := aeval fun _ => (0 : ℚ)
  map_eq_zero_of_ne' := by
    intro n hn a ha
    have hh : a.IsHomogeneous n := (mem_homogeneousSubmodule n a).1 ha
    change eval (fun _ : Unit => (0 : ℚ)) a = 0
    rw [eval_zero', constantCoeff_eq]
    exact hh.coeff_eq_zero (by simpa using Ne.symm hn)

/-- The augmentation ideal of `augPoly_prepWitness` contains `X`, and not `1`: the augmentation
is not the degenerate one of `R` itself.
Catalogue: ht-def-augmentation-ideal-4. -/
theorem augPoly_prepWitness_ideal :
    (X () : P) ∈ augPoly_prepWitness.ideal ∧ (1 : P) ∉ augPoly_prepWitness.ideal := by
  simp [GradedAlgebra.Augmentation.ideal, augPoly_prepWitness, RingHom.mem_ker]

section PrepEven

attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- Inhabitant: `H^*(ℂP^∞; ℚ) = ℚ[x]` with `|x| = 2` is graded-commutative. Every degree is even,
so the Koszul sign is `+1` and `φγ = φ` is ordinary commutativity.
Catalogue: ht-def-graded-commutative-algebra. -/
theorem evenPoly_prepWitness : GradedAlgebra.IsGradedComm degE := by
  have key : ∀ a b : P, GradedTensorProduct.comm degE degE
      (GradedTensorProduct.of ℚ degE degE (a ⊗ₜ b)) =
        GradedTensorProduct.of ℚ degE degE (b ⊗ₜ a) := by
    intro a b
    induction a using DirectSum.Decomposition.inductionOn degE with
    | zero => simp
    | add a a' ha ha' =>
      rw [TensorProduct.add_tmul, map_add, map_add, ha, ha', TensorProduct.tmul_add, map_add]
    | homogeneous a =>
      induction b using DirectSum.Decomposition.inductionOn degE with
      | zero => simp
      | add b b' hb hb' =>
        rw [TensorProduct.tmul_add, map_add, map_add, hb, hb', TensorProduct.add_tmul, map_add]
      | homogeneous b =>
        rename_i i j
        rcases eq_or_ne (a : P) 0 with ha0 | ha0
        · simp [ha0]
        rw [show GradedTensorProduct.of ℚ degE degE ((a : P) ⊗ₜ (b : P)) =
          ((a : P) ᵍ⊗ₜ[ℚ] (b : P)) from rfl, GradedTensorProduct.comm_coe_tmul_coe,
          ((even_of_mem_degE a.2 ha0).mul_left j).neg_one_pow, one_smul]
  refine ⟨fun x => ?_⟩
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul a b =>
    rw [key, LinearEquiv.symm_apply_apply, LinearMap.mul'_apply, LinearMap.mul'_apply, mul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]

end PrepEven

/-- Agreement: Mathlib's `GradedAlgebra 𝒜` on a graded `R`-module
`A = ⨁ 𝒜 i` is May–Ponto's graded algebra `(A, φ, η)`: `φ = LinearMap.mul'` is associative
(`φ(id⊗φ) = φ(φ⊗id)`), `η = Algebra.linearMap` is a two-sided unit up to `A⊗R ≅ A ≅ R⊗A`, and
`φ`, `η` are maps of graded modules (`η` lands in degree `0`, `φ` sends `(A ⊗ A)_n` to `A_n`).
Catalogue: ht-def-graded-algebra. -/
theorem gradedAlgebra_agreement {R ι A : Type*} [CommSemiring R] [DecidableEq ι] [AddMonoid ι]
    [Semiring A] [Algebra R A] (𝒜 : ι → Submodule R A) [DirectSum.Decomposition 𝒜] :
    Nonempty (GradedAlgebra 𝒜) ↔
      (LinearMap.mul' R A ∘ₗ (LinearMap.mul' R A).lTensor A =
          LinearMap.mul' R A ∘ₗ (LinearMap.mul' R A).rTensor A ∘ₗ
            (TensorProduct.assoc R A A A).symm.toLinearMap) ∧
      (LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A).lTensor A =
          (TensorProduct.rid R A).toLinearMap) ∧
      (LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A).rTensor A =
          (TensorProduct.lid R A).toLinearMap) ∧
      (∀ r : R, Algebra.linearMap R A r ∈ 𝒜 0) ∧
      ∀ n, ∀ t ∈ TensorProduct.grade 𝒜 𝒜 n, LinearMap.mul' R A t ∈ 𝒜 n := by
  have hassoc : LinearMap.mul' R A ∘ₗ (LinearMap.mul' R A).lTensor A =
      LinearMap.mul' R A ∘ₗ (LinearMap.mul' R A).rTensor A ∘ₗ
        (TensorProduct.assoc R A A A).symm.toLinearMap :=
    TensorProduct.ext_threefold' fun a b c => by simp [mul_assoc]
  have hr : LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A).lTensor A =
      (TensorProduct.rid R A).toLinearMap :=
    TensorProduct.ext' fun a r => by simp [Algebra.smul_def, Algebra.commutes]
  have hl : LinearMap.mul' R A ∘ₗ (Algebra.linearMap R A).rTensor A =
      (TensorProduct.lid R A).toLinearMap :=
    TensorProduct.ext' fun r a => by simp [Algebra.smul_def]
  constructor
  · rintro ⟨G⟩
    refine ⟨hassoc, hr, hl, fun r => ?_, fun n t ht => ?_⟩
    · rw [Algebra.linearMap_apply, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ r SetLike.GradedOne.one_mem
    · refine (iSup_le fun p => Submodule.map₂_le.2 fun a ha b hb => ?_ :
        TensorProduct.grade 𝒜 𝒜 n ≤ (𝒜 n).comap (LinearMap.mul' R A)) ht
      obtain ⟨⟨i, j⟩, hij⟩ := p
      dsimp only at hij
      subst hij
      rw [Submodule.mem_comap, TensorProduct.mk_apply, LinearMap.mul'_apply]
      exact SetLike.GradedMul.mul_mem ha hb
  · rintro ⟨-, -, -, hη, hφ⟩
    refine ⟨{ toDecomposition := ‹_›, one_mem := ?_, mul_mem := ?_ }⟩
    · simpa using hη 1
    · intro i j a b ha hb
      have h := hφ (i + j) (a ⊗ₜ b) (Submodule.mem_iSup_of_mem
        (⟨(i, j), rfl⟩ : {ij : ι × ι // ij.1 + ij.2 = i + j}) (Submodule.apply_mem_map₂ _ ha hb))
      rwa [LinearMap.mul'_apply] at h

/-- Agreement: the reused class `GradedCoalgebra 𝒞` on a Mathlib coalgebra
`C = ⨁ 𝒞 n` is May–Ponto's graded coalgebra `(C, ψ, ε)`: `ψ` is coassociative
(`(id⊗ψ)ψ = (ψ⊗id)ψ` up to associativity), `ε` is a two-sided counit up to `C⊗R ≅ C ≅ R⊗C`, and
`ψ`, `ε` are maps of graded modules (`ψ` sends `C_n` to `(C ⊗ C)_n`, `ε` vanishes off degree `0`).
Catalogue: ht-def-coalgebra-3. -/
theorem gradedCoalgebra_agreement {R ι C : Type*} [CommSemiring R] [DecidableEq ι] [AddMonoid ι]
    [AddCommMonoid C] [Module R C] [Coalgebra R C] (𝒞 : ι → Submodule R C)
    [DirectSum.Decomposition 𝒞] :
    Nonempty (GradedCoalgebra 𝒞) ↔
      (TensorProduct.assoc R C C C ∘ₗ (Coalgebra.comul (R := R) (A := C)).rTensor C ∘ₗ
          Coalgebra.comul = (Coalgebra.comul (R := R) (A := C)).lTensor C ∘ₗ Coalgebra.comul) ∧
      ((Coalgebra.counit (R := R) (A := C)).rTensor C ∘ₗ Coalgebra.comul =
          TensorProduct.mk R R C 1) ∧
      ((Coalgebra.counit (R := R) (A := C)).lTensor C ∘ₗ Coalgebra.comul =
          (TensorProduct.mk R C R).flip 1) ∧
      (∀ n, ∀ c ∈ 𝒞 n, Coalgebra.comul (R := R) c ∈ TensorProduct.grade 𝒞 𝒞 n) ∧
      ∀ n, n ≠ 0 → ∀ c ∈ 𝒞 n, Coalgebra.counit (R := R) c = 0 := by
  constructor
  · rintro ⟨G⟩
    refine ⟨Coalgebra.coassoc, Coalgebra.rTensor_counit_comp_comul,
      Coalgebra.lTensor_counit_comp_comul, fun n c hc => ?_, G.counit_eq_zero⟩
    rw [grade_eq_tensorAntidiagonal]
    exact G.comul_mem n c hc
  · rintro ⟨-, -, -, hψ, hε⟩
    exact ⟨{ toDecomposition := ‹_›
             comul_mem := fun n c hc => by
               rw [← grade_eq_tensorAntidiagonal]; exact hψ n c hc
             counit_eq_zero := hε }⟩

end GradedSanity

