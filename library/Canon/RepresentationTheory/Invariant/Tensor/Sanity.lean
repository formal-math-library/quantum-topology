import Canon.RepresentationTheory.Invariant.Tensor
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Flat.Basic

open TensorProduct

noncomputable section

namespace RepresentationTheory.Invariant.Tensor.Sanity

/-- The standard symplectic form `ω (x, y) = x₀ y₁ - x₁ y₀` on `ℚ²`. -/
def symplecticForm : LinearMap.BilinForm ℚ (Fin 2 → ℚ) := Matrix.toBilin' !![0, 1; -1, 0]

/-- The standard symplectic form is nondegenerate. -/
theorem symplecticForm_nondegenerate : symplecticForm.Nondegenerate :=
  LinearMap.BilinForm.nondegenerate_toBilin'_iff_det_ne_zero.2 (by simp [Matrix.det_fin_two])

/-- `Sym^0 = Mult^0` (the constants). -/
theorem symmetricForms_zero : MultilinearMap.symmetricForms ℚ (Fin 2 → ℚ) 0 = ⊤ := by
  rw [eq_top_iff]
  intro f _ σ v
  rw [Subsingleton.elim σ 1]
  rfl

/-- `Sym^1 = Mult^1 = V*` (every linear form is symmetric). -/
theorem symmetricForms_one : MultilinearMap.symmetricForms ℚ (Fin 2 → ℚ) 1 = ⊤ := by
  rw [eq_top_iff]
  intro f _ σ v
  rw [Subsingleton.elim σ 1]
  rfl

/-- Non-instance: the form `(x, y) ↦ x₀ y₁` on `ℚ²` is not symmetric. -/
theorem not_mem_symmetricForms :
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      fun i => (LinearMap.proj i : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)) ∉
      MultilinearMap.symmetricForms ℚ (Fin 2 → ℚ) 2 := by
  intro h
  have := h (Equiv.swap 0 1) ![Pi.single 0 1, Pi.single 1 1]
  simp [Fin.prod_univ_two] at this

/-- The form `(x, y) ↦ x₀ y₀` on `ℚ²` is symmetric. -/
theorem mem_symmetricForms :
    ((MultilinearMap.mkPiAlgebra ℚ (Fin 2) ℚ).compLinearMap
      fun _ => (LinearMap.proj 0 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ)) ∈
      MultilinearMap.symmetricForms ℚ (Fin 2 → ℚ) 2 := by
  intro σ v
  simp only [MultilinearMap.compLinearMap_apply, MultilinearMap.mkPiAlgebra_apply,
    Function.comp_apply, LinearMap.proj_apply]
  exact Equiv.prod_comp σ (fun i => v i 0)

/-- `Mult_{n,n} = Sym^n` (no `ω` factor). -/
theorem symmetrizedPairingForms_self {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (ω : LinearMap.BilinForm R M) (n : ℕ) :
    MultilinearMap.symmetrizedPairingForms ω n n = MultilinearMap.symmetricForms R M n := by
  have : IsEmpty (Fin ((n - n) / 2)) := by rw [Nat.sub_self, Nat.zero_div]; infer_instance
  apply le_antisymm
  · rw [MultilinearMap.symmetrizedPairingForms, Submodule.span_le]
    rintro _ ⟨P, hP, e, rfl⟩ σ v
    let τ : Equiv.Perm (Fin n) := (Equiv.sumEmpty _ _).symm.trans e
    have key : ∀ w : Fin n → M, ((TensorProduct.lid R R).toLinearMap.compMultilinearMap
        (P.domCoprod ((MultilinearMap.mkPiAlgebra R (Fin ((n - n) / 2)) R).compMultilinearMap
          fun _ => (TensorProduct.lift ω).compMultilinearMap
            ((MultilinearMap.ofSubsingleton R M M () LinearMap.id).domCoprod
              (MultilinearMap.ofSubsingleton R M M () LinearMap.id)) :
          MultilinearMap R (fun _ : Σ _ : Fin ((n - n) / 2), Unit ⊕ Unit => M) R))).domDomCongr
        e w = P (w ∘ τ) := by
      intro w
      simp [τ, Function.comp_def]
    rw [key, key]
    calc P ((v ∘ σ) ∘ τ) = P (v ∘ (τ.trans σ)) := rfl
      _ = P v := hP _ _
      _ = P (v ∘ τ) := (hP _ _).symm
  · intro P hP
    refine Submodule.subset_span ⟨P, hP, Equiv.sumEmpty _ _, ?_⟩
    ext v
    simp

/-- Degenerate case: `Mult_{1,0} = ⊥` (`n - k` odd: no pairing of the remaining arguments). -/
theorem symmetrizedPairingForms_one_zero {R M : Type*} [CommSemiring R] [AddCommMonoid M]
    [Module R M] (ω : LinearMap.BilinForm R M) :
    MultilinearMap.symmetrizedPairingForms ω 1 0 = ⊥ := by
  rw [MultilinearMap.symmetrizedPairingForms, Submodule.span_eq_bot]
  rintro _ ⟨P, -, e, rfl⟩
  rcases e.symm 0 with i | ⟨i, _⟩ <;> exact absurd i.2 (by omega)

/-- The bijection `Unit ⊕ Unit ≃ Fin 2`, `inl ↦ 0`, `inr ↦ 1`. -/
def pairEquiv : Unit ⊕ Unit ≃ Fin 2 where
  toFun := Sum.elim (fun _ => 0) (fun _ => 1)
  invFun i := if i = 0 then Sum.inl () else Sum.inr ()
  left_inv := by rintro (⟨⟩ | ⟨⟩) <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

/-- The symplectic form itself lies in `Mult_{2,0}`: some element takes the value
`ω (e₀, e₁) = 1` on the standard basis. -/
theorem exists_mem_symmetrizedPairingForms_two_zero :
    ∃ f ∈ MultilinearMap.symmetrizedPairingForms symplecticForm 2 0,
      f ![Pi.single 0 1, Pi.single 1 1] = 1 := by
  let _ : Unique (Fin ((2 - 0) / 2)) := (inferInstance : Unique (Fin 1))
  refine ⟨_, Submodule.subset_span ⟨MultilinearMap.constOfIsEmpty ℚ
    (fun _ : Fin 0 => Fin 2 → ℚ) 1, ?_, (Equiv.emptySum _ _).trans ((Equiv.sigmaEquivProd _ _).trans
      ((Equiv.uniqueProd _ _).trans pairEquiv)), rfl⟩, ?_⟩
  · intro σ v
    rfl
  · simp [pairEquiv, symplecticForm, Sigma.curry]

section Invariants

variable {G : Type*} [Group G]

/-- Characterisation: on pure tensors, `Inv(V) ⊗ Inv(W) → Inv(V ⊗ W)` is `v ⊗ w ↦ v ⊗ w`. -/
theorem invariantsTensor_tmul {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (v : ρ.invariants) (w : σ.invariants) :
    (ρ.invariantsTensor σ (v ⊗ₜ w) : V ⊗[k] W) = (v : V) ⊗ₜ (w : W) := by
  simp [Representation.invariantsTensor]

/-- Over a field the tensor product of invariants is an embedding `Inv(V) ⊗ Inv(W) ↪ Inv(V ⊗ W)`. -/
theorem invariantsTensor_injective {k V W : Type*} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W) :
    Function.Injective (ρ.invariantsTensor σ) := fun _ _ h =>
  TensorProduct.map_injective_of_flat_flat ρ.invariants.subtype σ.invariants.subtype
    ρ.invariants.injective_subtype σ.invariants.injective_subtype (congrArg Subtype.val h)

/-- With trivial actions every tensor in `ℚ² ⊗ (ℚ²)* ⊗ ℚ` is invariant. -/
theorem mem_invariants_trivial (x : (Fin 2 → ℚ) ⊗[ℚ] (Module.Dual ℚ (Fin 2 → ℚ) ⊗[ℚ] ℚ)) :
    x ∈ ((Representation.trivial ℚ G (Fin 2 → ℚ)).tprod
      ((Representation.trivial ℚ G (Fin 2 → ℚ)).dual.tprod
        (Representation.trivial ℚ G ℚ))).invariants := by
  refine (Representation.mem_invariants _ _).2 fun g => ?_
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul v z =>
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul f c => simp [Module.Dual.transpose_apply]
    | add z z' hz hz' => simp only [TensorProduct.tmul_add, map_add, hz, hz']
  | add x x' hx hx' => simp only [map_add, hx, hx']

/-- Contracting the coevaluation `Σᵢ eᵢ ⊗ eᵢ* ⊗ 1` gives `dim ℚ² = 2`. -/
theorem invariantsContract_coevaluation :
    ((Representation.trivial ℚ G (Fin 2 → ℚ)).invariantsContract (Representation.trivial ℚ G ℚ)
      ⟨_, mem_invariants_trivial (∑ i : Fin 2, (Pi.single i 1 : Fin 2 → ℚ) ⊗ₜ[ℚ]
        ((LinearMap.proj i : Module.Dual ℚ (Fin 2 → ℚ)) ⊗ₜ[ℚ] (1 : ℚ)))⟩ : ℚ) = 2 := by
  simp [Representation.invariantsContract, Fin.sum_univ_two]
  all_goals norm_num

/-- Characterisation: contracting `1 ⊗ id ⊗ w` against the trivial line returns `w`. -/
theorem invariantsContract_unit {W : Type*} [AddCommGroup W] [Module ℚ W]
    (σ : Representation ℚ G W) (w : σ.invariants) :
    (Representation.trivial ℚ G ℚ).invariantsContract σ
      ⟨(1 : ℚ) ⊗ₜ[ℚ] ((LinearMap.id : Module.Dual ℚ ℚ) ⊗ₜ[ℚ] (w : W)),
        (Representation.mem_invariants _ _).2 fun g => by
          simp [Module.Dual.transpose_apply, (Representation.mem_invariants σ _).1 w.2 g]⟩ = w := by
  ext
  simp [Representation.invariantsContract]

/-- Agreement: cyclic permutation of invariants is Mathlib's `TensorProduct.comm` on the
underlying tensors. -/
theorem invariantsComm_coe {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (x : (ρ.tprod σ).invariants) :
    (ρ.invariantsComm σ x : W ⊗[k] V) = TensorProduct.comm k V W x := by
  simp [Representation.invariantsComm]

/-- Characterisation: applying the cyclic permutation twice (for two factors) is the identity. -/
theorem invariantsComm_invariantsComm {k V W : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    [AddCommGroup W] [Module k W] (ρ : Representation k G V) (σ : Representation k G W)
    (x : (ρ.tprod σ).invariants) : σ.invariantsComm ρ (ρ.invariantsComm σ x) = x := by
  ext
  simp [Representation.invariantsComm]

end Invariants

section LieInvariants

variable {R L M N : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup M] [Module R M] [LieRingModule L M] [LieModule R L M]
  [AddCommGroup N] [Module R N] [LieRingModule L N] [LieModule R L N]

/-- Characterisation: `Inv(M ⊗ N)` for Lie modules is `maxTrivSubmodule R L (M ⊗[R] N)`, the
tensors `t` with `⁅x, t⁆ = 0` for every `x : L`. -/
theorem mem_maxTrivSubmodule_tensor (t : M ⊗[R] N) :
    t ∈ LieModule.maxTrivSubmodule R L (M ⊗[R] N) ↔ ∀ x : L, ⁅x, t⁆ = 0 :=
  LieModule.mem_maxTrivSubmodule R L _ t

/-- Characterisation: a pure tensor `m ⊗ n` lies in `Inv(M ⊗ N)` iff
`⁅x, m⁆ ⊗ n + m ⊗ ⁅x, n⁆ = 0` for every `x` (`L` acts on `M ⊗ N` by the Leibniz rule). -/
theorem tmul_mem_maxTrivSubmodule_tensor (m : M) (n : N) :
    m ⊗ₜ[R] n ∈ LieModule.maxTrivSubmodule R L (M ⊗[R] N) ↔
      ∀ x : L, ⁅x, m⁆ ⊗ₜ[R] n + m ⊗ₜ[R] ⁅x, n⁆ = 0 := by
  simp only [LieModule.mem_maxTrivSubmodule, TensorProduct.LieModule.lie_tmul_right]

/-- Characterisation: on pure tensors `Inv(M) ⊗ Inv(N) → Inv(M ⊗ N)` is `v ⊗ w ↦ v ⊗ w`. -/
theorem maxTrivTensor_tmul (v : LieModule.maxTrivSubmodule R L M)
    (w : LieModule.maxTrivSubmodule R L N) :
    (LieModule.maxTrivTensor (v ⊗ₜ w) : M ⊗[R] N) = (v : M) ⊗ₜ (w : N) := rfl

/-- Over a field the tensor product of Lie invariants is an embedding. -/
theorem maxTrivTensor_injective {k : Type*} [Field k] [LieAlgebra k L] [Module k M]
    [LieModule k L M] [Module k N] [LieModule k L N] :
    Function.Injective
      (LieModule.maxTrivTensor : LieModule.maxTrivSubmodule k L M ⊗[k]
        LieModule.maxTrivSubmodule k L N →ₗ[k] _) := fun _ _ h =>
  TensorProduct.map_injective_of_flat_flat (LieModule.maxTrivSubmodule k L M).toSubmodule.subtype
    (LieModule.maxTrivSubmodule k L N).toSubmodule.subtype
    (LieModule.maxTrivSubmodule k L M).toSubmodule.injective_subtype
    (LieModule.maxTrivSubmodule k L N).toSubmodule.injective_subtype (congrArg Subtype.val h)

/-- Characterisation: contraction of Lie invariants sends `(v ⊗ f) ⊗ w` to `f(v) w`. -/
theorem maxTrivContract_tmul (v : M) (f : Module.Dual R M) (w : N)
    (h : (v ⊗ₜ[R] f) ⊗ₜ[R] w ∈ LieModule.maxTrivSubmodule R L ((M ⊗[R] Module.Dual R M) ⊗[R] N)) :
    (LieModule.maxTrivContract ⟨_, h⟩ : N) = f v • w := by
  simp [LieModule.maxTrivContract]

/-- Agreement: cyclic permutation of Lie invariants is `TensorProduct.comm` on the underlying
tensors. -/
theorem maxTrivComm_coe (x : LieModule.maxTrivSubmodule R L (M ⊗[R] N)) :
    (LieModule.maxTrivComm x : N ⊗[R] M) = TensorProduct.comm R M N x := rfl

/-- Characterisation: applying the cyclic permutation of Lie invariants twice (for two factors)
is the identity. -/
theorem maxTrivComm_maxTrivComm (x : LieModule.maxTrivSubmodule R L (M ⊗[R] N)) :
    LieModule.maxTrivComm (LieModule.maxTrivComm x) = x := by
  ext
  simp [LieModule.maxTrivComm]

end LieInvariants

section LieCoevaluation

variable (L : Type*) [LieRing L] [LieAlgebra ℚ L]

/-- With trivial actions every tensor in `(ℚ² ⊗ (ℚ²)*) ⊗ ℚ` is Lie invariant. -/
theorem mem_maxTrivSubmodule_trivial
    (t : (TrivialLieModule ℚ L (Fin 2 → ℚ) ⊗[ℚ] Module.Dual ℚ (TrivialLieModule ℚ L (Fin 2 → ℚ)))
      ⊗[ℚ] TrivialLieModule ℚ L ℚ) :
    t ∈ LieModule.maxTrivSubmodule ℚ L _ := by
  refine (LieModule.mem_maxTrivSubmodule ℚ L _ _).2 fun x => ?_
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u c =>
    induction u using TensorProduct.induction_on with
    | zero => simp
    | tmul v f =>
      have hf : ⁅x, f⁆ = 0 := by ext; simp [trivial_lie_zero]
      simp [TensorProduct.LieModule.lie_tmul_right, trivial_lie_zero, hf]
    | add u u' hu hu' => simp only [TensorProduct.add_tmul, lie_add, hu, hu', add_zero]
  | add t t' ht ht' => simp only [lie_add, ht, ht', add_zero]

/-- Contracting the coevaluation `Σᵢ (eᵢ ⊗ eᵢ*) ⊗ 1` of the trivial Lie module `ℚ²`
gives `dim ℚ² = 2`. -/
theorem maxTrivContract_coevaluation :
    TrivialLieModule.equiv ℚ L ℚ (LieModule.maxTrivContract ⟨_, mem_maxTrivSubmodule_trivial L
      (∑ i : Fin 2, ((TrivialLieModule.equiv ℚ L _).symm (Pi.single i 1) ⊗ₜ[ℚ]
        ((LinearMap.proj i).comp (TrivialLieModule.equiv ℚ L (Fin 2 → ℚ)).toLinearMap)) ⊗ₜ[ℚ]
          (TrivialLieModule.equiv ℚ L ℚ).symm 1)⟩) = 2 := by
  simp [LieModule.maxTrivContract, Fin.sum_univ_two]
  norm_num

end LieCoevaluation

/-- A representation on which every group element acts as the identity is completely reducible. -/
theorem complementedLattice_of_forall_eq_one {G V : Type*} [Monoid G] [AddCommGroup V]
    [Module ℚ V] (ρ : Representation ℚ G V) (h : ∀ g, ρ g = 1) :
    ComplementedLattice (Subrepresentation ρ) := by
  let e : Subrepresentation ρ ≃o Submodule ℚ V :=
    { toFun := Subrepresentation.toSubmodule
      invFun := fun p => ⟨p, by intro g v hv; rw [h g]; exact hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.complementedLattice_iff.2 inferInstance

/-- A representation of `G` on `ℚ²` fixing the second coordinate and containing the unipotent
`(x, y) ↦ (x + y, y)` is not completely reducible. -/
theorem not_complementedLattice_of_unipotent {G : Type*} [Monoid G]
    (ρ : Representation ℚ G (Fin 2 → ℚ)) (g₀ : G) (h₁ : ∀ g v, ρ g v 1 = v 1)
    (h₂ : ∀ v, ρ g₀ v = ![v 0 + v 1, v 1]) : ¬ ComplementedLattice (Subrepresentation ρ) := by
  intro hc
  let W : Subrepresentation ρ :=
    ⟨LinearMap.ker (LinearMap.proj 1 : (Fin 2 → ℚ) →ₗ[ℚ] ℚ), by
      intro g v hv
      exact LinearMap.mem_ker.2 ((h₁ g v).trans (LinearMap.mem_ker.1 hv))⟩
  obtain ⟨C, hC⟩ := exists_isCompl W
  have htop : (Pi.single 1 1 : Fin 2 → ℚ) ∈ (W ⊔ C).toSubmodule := by
    rw [hC.sup_eq_top]
    exact Submodule.mem_top
  rw [Subrepresentation.toSubmodule_sup, Submodule.mem_sup] at htop
  obtain ⟨w, hw, c, hc', hwc⟩ := htop
  have hw1 : w 1 = 0 := LinearMap.mem_ker.1 hw
  have hc1 : c 1 = 1 := by simpa [hw1] using congrFun hwc 1
  have hd : ρ g₀ c - c ∈ (W ⊓ C).toSubmodule := by
    rw [Subrepresentation.toSubmodule_inf]
    refine Submodule.mem_inf.2 ⟨LinearMap.mem_ker.2 ?_,
      C.toSubmodule.sub_mem (C.apply_mem_toSubmodule g₀ hc') hc'⟩
    show (ρ g₀ c - c) 1 = 0
    rw [Pi.sub_apply, h₂]
    exact sub_eq_zero.2 rfl
  rw [hC.inf_eq_bot] at hd
  have h0 := congrFun ((Submodule.mem_bot ℚ).1 hd) 0
  simp [h₂, hc1] at h0

/-- The unipotent matrix `u = (1 1; 0 1)` in `GL₂(ℚ)`. -/
def unipotent : Matrix.GeneralLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 1; 0, 1], !![1, -1; 0, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

/-- `uᵐ = (1 m; 0 1)`. -/
theorem unipotent_zpow (m : ℤ) :
    ((unipotent ^ m : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
      !![1, (m : ℚ); 0, 1] := by
  refine Int.induction_on m ?_ ?_ ?_
  · simp [Matrix.one_fin_two]
  · intro i ih
    rw [zpow_add_one, Units.val_mul, ih]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring
  · intro i ih
    rw [zpow_sub_one, Units.val_mul, ih]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [unipotent, Matrix.mul_apply, Fin.sum_univ_two]
    all_goals ring

/-- Degenerate case: the trivial group is linearly reductive. -/
theorem isLinearlyReductive_bot :
    Matrix.GeneralLinearGroup.IsLinearlyReductive
      (⊥ : Subgroup (Matrix.GeneralLinearGroup (Fin 1) ℚ)) := by
  intro n ρ _
  refine complementedLattice_of_forall_eq_one _ fun g => ?_
  rw [show g = 1 from Subtype.ext (Subgroup.mem_bot.1 g.2), map_one]

/-- Non-instance: the unipotent group `{(1 m; 0 1)} ≤ GL₂(ℚ)` is not linearly reductive (its
defining representation is regular and not completely reducible). -/
theorem not_isLinearlyReductive_zpowers_unipotent :
    ¬ Matrix.GeneralLinearGroup.IsLinearlyReductive (Subgroup.zpowers unipotent) := by
  intro h
  refine not_complementedLattice_of_unipotent _ ⟨unipotent, Subgroup.mem_zpowers _⟩ ?_ ?_
    (h 2 (Subgroup.zpowers unipotent).subtype
      ⟨0, fun i j => MvPolynomial.X (i, j), fun g i j => by simp⟩)
  · intro g v
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 g.2
    have hg : ((g : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        !![1, (m : ℚ); 0, 1] := by rw [← hm, unipotent_zpow]
    simp [hg, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · intro v
    have hu : ((unipotent : Matrix.GeneralLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        !![1, 1; 0, 1] := rfl
    ext i
    fin_cases i <;>
      simp [hu, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- For the standard symplectic form on `ℚ²` the adjoint of `A` is its adjugate. -/
theorem adjoint_eq_adjugate (A : Matrix (Fin 2) (Fin 2) ℚ) :
    symplecticForm.leftAdjointOfNondegenerate symplecticForm_nondegenerate (Matrix.toLin' A) =
      Matrix.toLin' A.adjugate := by
  symm
  rw [← LinearMap.BilinForm.isAdjointPair_iff_eq_of_nondegenerate]
  intro x y
  simp [symplecticForm, Matrix.toBilin'_apply, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Matrix.adjugate_fin_two]
  all_goals ring

/-- For `a ∈ SL₂(ℚ)` the symplectic adjoint is the inverse, `a* = a⁻¹`. -/
theorem adjoint_eq_inv (a : Matrix.SpecialLinearGroup (Fin 2) ℚ) :
    symplecticForm.leftAdjointOfNondegenerate symplecticForm_nondegenerate
        (Matrix.toLin' (a : Matrix (Fin 2) (Fin 2) ℚ)) =
      Matrix.toLin' ((a⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) := by
  rw [adjoint_eq_adjugate, Matrix.SpecialLinearGroup.coe_inv]

/-- The one-letter word `aᵢ` gives the ordinary trace function `tr aᵢ`. -/
theorem wordTrace_of {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ω : LinearMap.BilinForm K V) (hω : ω.Nondegenerate) {ι : Type*} (i : ι)
    (a : ι → Module.End K V) :
    ω.wordTrace hω (FreeMonoid.of (i, false)) a = LinearMap.trace K V (a i) := by
  simp [LinearMap.BilinForm.wordTrace]

/-- Degenerate case: the empty word gives the constant function `dim V`. -/
theorem wordTrace_one {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] (ω : LinearMap.BilinForm K V) (hω : ω.Nondegenerate) {ι : Type*}
    (a : ι → Module.End K V) : ω.wordTrace hω 1 a = (Module.finrank K V : K) := by
  simp [LinearMap.BilinForm.wordTrace]

/-- For `a = (1 2; 3 4)` on `ℚ²`, `tr (a a*) = 2 det a = -4`, a function distinct from
`tr a = 5`. -/
theorem wordTrace_mul_adjoint :
    symplecticForm.wordTrace symplecticForm_nondegenerate
        (FreeMonoid.of ((), false) * FreeMonoid.of ((), true))
        (fun _ => Matrix.toLin' !![1, 2; 3, 4]) = -4 ∧
      symplecticForm.wordTrace symplecticForm_nondegenerate (FreeMonoid.of ((), false))
        (fun _ => Matrix.toLin' !![1, 2; 3, 4]) = 5 := by
  refine ⟨?_, ?_⟩ <;>
    simp [LinearMap.BilinForm.wordTrace, adjoint_eq_adjugate, Module.End.mul_eq_comp,
      ← Matrix.toLin'_mul, Matrix.trace_fin_two, Matrix.adjugate_fin_two] <;>
    norm_num

/-- Agreement: Mathlib's `LinearMap.trace` is the unnormalized trace of the source, the sum
`Σᵢ lᵢᵢ` of the diagonal entries of the matrix `(lᵢⱼ)` of `L` in a basis `{vⱼ}`.
Catalogue: qt-def-trace-of-a-linear-endomorphism. -/
theorem trace_agreement {F V ι : Type*} [Field F] [AddCommGroup V] [Module F V] [Fintype ι]
    [DecidableEq ι] (b : Module.Basis ι F V) (L : Module.End F V) :
    LinearMap.trace F V L = ∑ i, LinearMap.toMatrix b b L i i := by
  rw [LinearMap.trace_eq_matrix_trace F b]
  rfl

/-- Agreement: Mathlib's `leftAdjointOfNondegenerate` is the source's adjoint `a* = φ⁻¹ ∘ aᵀ ∘ φ`,
with `φ : V ≃ V*`, `φ x = ω x ·`, the isomorphism induced by the nondegenerate form and `aᵀ` the
transpose of `a`.
Catalogue: qt-def-adjoint-involution-on-end-v-induced-by-the-symplectic-form. -/
theorem leftAdjointOfNondegenerate_agreement {K V : Type*} [Field K] [AddCommGroup V]
    [Module K V] [FiniteDimensional K V] (ω : LinearMap.BilinForm K V) (hω : ω.Nondegenerate)
    (a : Module.End K V) :
    ω.leftAdjointOfNondegenerate hω a =
      (ω.toDual hω).symm.toLinearMap ∘ₗ Module.Dual.transpose a ∘ₗ
        (ω.toDual hω).toLinearMap := by
  ext x
  apply (ω.toDual hω).injective
  ext y
  simp [LinearMap.BilinForm.leftAdjointOfNondegenerate,
    LinearMap.BilinForm.symmCompOfNondegenerate, LinearMap.BilinForm.toDual_def,
    Module.Dual.transpose_apply]

/-- Agreement: the invariants `Inv((V ⊗ W)*)` of Mathlib's `Representation.invariants` of the dual
of `Representation.tprod` are exactly the source's invariant multilinear (here bilinear) functions
`f : V × W → k`, `f (g v, g w) = f (v, w)` for every `g`.
Catalogue: qt-def-space-of-invariant-tensors. -/
theorem invariants_agreement {k G V W : Type*} [CommRing k] [Group G] [AddCommGroup V]
    [Module k V] [AddCommGroup W] [Module k W] (ρ : Representation k G V)
    (σ : Representation k G W) (f : Module.Dual k (V ⊗[k] W)) :
    f ∈ (ρ.tprod σ).dual.invariants ↔ ∀ (g : G) (v : V) (w : W),
      f (ρ g v ⊗ₜ σ g w) = f (v ⊗ₜ w) := by
  rw [Representation.mem_invariants]
  constructor
  · intro h g v w
    have := LinearMap.congr_fun (h g⁻¹) (v ⊗ₜ w)
    simpa [Representation.dual_apply, Representation.tprod_apply,
      Module.Dual.transpose_apply] using this
  · intro h g
    refine TensorProduct.ext' fun v w => ?_
    simp [Representation.dual_apply, Representation.tprod_apply, Module.Dual.transpose_apply,
      h g⁻¹ v w]

/-- Agreement: extension of scalars along `F ≤ K` is `K ⊗[F] V` with the `K`-module structure
`TensorProduct.leftModule` (Mathlib puts `K` on the left; the source writes `V ⊗_F K`): a basis
`{vⱼ}` of `V` over `F` gives the basis `{1 ⊗ vⱼ}` over `K`, and the dimension is unchanged.
Catalogue: qt-con-extension-of-scalars. -/
theorem leftModule_agreement {F K V ι : Type*} [Field F] [Field K] [Algebra F K]
    [AddCommGroup V] [Module F V] (b : Module.Basis ι F V) :
    (∃ b' : @Module.Basis ι K (K ⊗[F] V) _ _ TensorProduct.leftModule,
      ∀ i, b' i = 1 ⊗ₜ b i) ∧
      @Module.finrank K (K ⊗[F] V) _ _ TensorProduct.leftModule = Module.finrank F V :=
  ⟨⟨Algebra.TensorProduct.basis K b, Algebra.TensorProduct.basis_apply b⟩,
    Module.finrank_baseChange⟩

end RepresentationTheory.Invariant.Tensor.Sanity
