/-
Tests for the central operators of the modules of the restricted quantum group.
-/
import Canon.Published.QuantumGroup.DrinfeldReshetikhin
import Canon.Lemmas.Hopf.FDRepPartialTrace
import Canon.Lemmas.Tilting.PivotalElement
import Canon.Lemmas.Tilting.Ribbon.Braiding
import Canon.Lemmas.YangBaxter.OpenStrand
import Canon.QuantumGroup.RestrictedBraiding.Sanity
import Canon.RepresentationTheory.QuantumGroup.YangBaxter.Sanity

/-!
# Tests for the Drinfeld–Reshetikhin operators

* On the natural module of quantum `sl₂` the operator of this module is the scalar
  `q ^ 2 + q ^ (-2)`.
* On finite-dimensional modules of type 1 the operator is the partial trace of the double braiding
  in the pivotal category of representations. So it commutes with the quantum group and with every
  homomorphism of modules, as a central element does.
* Along a word that is no reduced word of the longest element the operator is zero.
-/

namespace Published.QuantumGroup

namespace DrinfeldReshetikhinSanity

open TensorProduct CategoryTheory MonoidalCategory Tilting
open _root_.QuantumGroup _root_.QuantumGroup.RestrictedUq _root_.QuantumGroup.RestrictedBraiding

variable (B : Type*) [CommRing B] (s : Bˣ)

/-- The natural module of quantum `sl₂`. -/
noncomputable abbrev Natural :=
  WeylModule (CartanDatum.typeA 1) B (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1]

/-- The basis `v₀`, `v₁ = F v₀` of the natural module of quantum `sl₂`. -/
noncomputable def naturalBasis : Module.Basis (Fin 2) B (Natural B s) :=
  Module.Basis.ofEquivFun (WeylModule.naturalCoord (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1] CartanDatum.vecOne_default)

/-- The basis consists of `v₀` and `v₁`. -/
theorem naturalBasis_apply : naturalBasis B s 0 = v₀ B s ∧ naturalBasis B s 1 = v₁ B s := by
  constructor <;> apply (WeylModule.naturalCoord (CartanDatum.typeA 1) B
    (s ^ CartanDatum.index (CartanDatum.typeA 1)) ![1] CartanDatum.vecOne_default).injective
  · rw [WeylModule.naturalCoord_highestWeightVector]
    simp [naturalBasis]
  · rw [WeylModule.naturalCoord_lowVector]
    simp [naturalBasis]

/-- The natural module is free of finite rank. -/
theorem free_finite_natural : Module.Free B (Natural B s) ∧ Module.Finite B (Natural B s) :=
  ⟨.of_basis (naturalBasis B s), .of_basis (naturalBasis B s)⟩

/-- The double braiding of the natural module with itself, followed by `1 ⊗ K_{2ρ}`. -/
noncomputable abbrev double : Module.End B (Natural B s ⊗[B] Natural B s) :=
  (natural B s (K (RootDatum.rootLattice (CartanDatum.typeA 1)) B
      (s ^ (CartanDatum.typeA 1).index) (CartanDatum.typeA 1).twoRho)).lTensor (Natural B s) ∘ₗ
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] ∘ₗ
    RestrictedUq.braiding (CartanDatum.typeA 1) s (natural B s) (natural B s) [0]

/-- The double braiding on the vectors `v₀ ⊗ v₀` and `v₀ ⊗ v₁`. -/
theorem double_hw : double B s (v₀ B s ⊗ₜ[B] v₀ B s) = (s : B) ^ 4 • (v₀ B s ⊗ₜ[B] v₀ B s) ∧
    double B s (v₀ B s ⊗ₜ[B] v₁ B s) = ((s⁻¹ : Bˣ) : B) ^ 4 • (v₀ B s ⊗ₜ[B] v₁ B s) +
      ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2) • (v₁ B s ⊗ₜ[B] v₀ B s) := by
  have h := s.mul_inv
  constructor
  · simp only [LinearMap.comp_apply, braiding_natural_hw_hw, map_smul, LinearMap.lTensor_tmul,
      twoRho_natural_highestWeightVector, TensorProduct.tmul_smul]
    match_scalars
    ring
  · simp only [LinearMap.comp_apply, braiding_natural_hw_low, braiding_natural_low_hw, map_smul,
      map_add, LinearMap.lTensor_tmul, twoRho_natural_highestWeightVector,
      twoRho_natural_lowVector, TensorProduct.tmul_smul]
    match_scalars
    · ring
    · linear_combination ((s : B) ^ 2 - ((s⁻¹ : Bˣ) : B) ^ 2 * (1 + (s : B) * ((s⁻¹ : Bˣ) : B))) * h

/-- The double braiding on the vectors `v₁ ⊗ v₀` and `v₁ ⊗ v₁`. -/
theorem double_low : double B s (v₁ B s ⊗ₜ[B] v₀ B s) =
      ((s : B) ^ 4 + ((s⁻¹ : Bˣ) : B) ^ 4 - 1) • (v₁ B s ⊗ₜ[B] v₀ B s) +
        (((s⁻¹ : Bˣ) : B) ^ 3 * (s - ((s⁻¹ : Bˣ) : B) ^ 3)) • (v₀ B s ⊗ₜ[B] v₁ B s) ∧
    double B s (v₁ B s ⊗ₜ[B] v₁ B s) = v₁ B s ⊗ₜ[B] v₁ B s := by
  have h := s.mul_inv
  set T : B := ((s⁻¹ : Bˣ) : B)
  constructor
  · simp only [LinearMap.comp_apply, braiding_natural_hw_low, braiding_natural_low_hw, map_smul,
      map_add, LinearMap.lTensor_tmul, twoRho_natural_highestWeightVector,
      twoRho_natural_lowVector, TensorProduct.tmul_smul]
    match_scalars
    · linear_combination (-1 + T ^ 4 - (s : B) * T + (s : B) * T ^ 5 - 2 * (s : B) ^ 2 * T ^ 2) * h
    · ring
  · simp only [LinearMap.comp_apply, braiding_natural_low_low, map_smul, LinearMap.lTensor_tmul,
      twoRho_natural_lowVector, TensorProduct.tmul_smul]
    match_scalars
    linear_combination ((s : B) * ((s⁻¹ : Bˣ) : B) + 1) * h

/-- Value. On the natural module of quantum `sl₂` the operator of this module is
`q ^ 2 + q ^ (-2)`, for `q = s ^ 2`. -/
theorem drinfeldReshetikhin_natural [Module.Free B (Natural B s)] [Module.Finite B (Natural B s)] :
    drinfeldReshetikhin (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] =
      ((s : B) ^ 4 + ((s⁻¹ : Bˣ) : B) ^ 4) • (1 : Module.End B (Natural B s)) := by
  refine (naturalBasis B s).ext fun i => ?_
  obtain ⟨b0, b1⟩ := naturalBasis_apply B s
  have h00 := (double_hw B s).1
  have h01 := (double_hw B s).2
  have h10 := (double_low B s).1
  have h11 := (double_low B s).2
  simp only [← b0, ← b1] at h00 h01 h10 h11
  have hD : drinfeldReshetikhin (CartanDatum.typeA 1) s (natural B s) (natural B s) [0] =
    LinearMap.partialTrace B _ _ (double B s) := rfl
  rw [hD, EnhancedYangBaxterSanity.partialTrace_basis (naturalBasis B s) (naturalBasis B s)]
  fin_cases i
  · simp only [Fin.sum_univ_two, Fin.zero_eta, Fin.isValue]
    rw [h00, h01]
    simp
  · simp only [Fin.sum_univ_two, Fin.mk_one, Fin.isValue]
    rw [h10, h11]
    simp

section Central

universe u

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I) {k : Type u} [Field k]
  (s : kˣ) {V W : Type u} [AddCommGroup V] [Module k V] [Module.Finite k V] [AddCommGroup W]
  [Module k W] [Module.Finite k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k W}

/-- The partial trace of `f` in a basis of the factor that is closed. -/
theorem partialTrace_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Module.Basis ι k W)
    (f : Module.End k (V ⊗[k] W)) (v : V) :
    LinearMap.partialTrace k V W f v =
      ∑ i, TensorProduct.rid k V (LinearMap.lTensor V (b.coord i) (f (v ⊗ₜ[k] b i))) := by
  induction f using YangBaxter.end_tensor_induction with
  | hmap f g =>
    rw [OpenStrand.partialTrace_map, LinearMap.trace_eq_matrix_trace k b]
    simp [Matrix.trace, LinearMap.toMatrix_apply, Finset.sum_smul]
  | hadd X Y hX hY => simp [hX, hY, Finset.sum_add_distrib]

variable [Algebra ℚ k]

/-- The double braiding of two modules, as an endomorphism of the representation `V ⊗ W`. -/
noncomputable def doubleBraiding (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) :
    ((⟨V, ρ⟩ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) ⊗ ⟨W, σ⟩) ⟶
      ((⟨V, ρ⟩ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) ⊗ ⟨W, σ⟩) :=
  ⟨RestrictedUq.braiding C s σ ρ w ∘ₗ RestrictedUq.braiding C s ρ σ w,
    (isRepHom_braiding C s hσ hρ hw).comp (isRepHom_braiding C s hρ hσ hw)⟩

/-- The operator is the partial trace of the double braiding in the pivotal category of
finite-dimensional representations. -/
theorem drinfeldReshetikhin_eq_partialTrace (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) : drinfeldReshetikhin C s ρ σ w =
      (Hopf.FDRep.partialTrace (isPivotalElem_K_twoRho C (s ^ C.index) hw.isFiniteType)
        (doubleBraiding C s hρ hσ hw)).1 := by
  classical
  let b := Module.finBasis k W
  refine LinearMap.ext fun v => ?_
  rw [Hopf.FDRep.partialTrace_val_apply _ _ b, drinfeldReshetikhin, partialTrace_apply b]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  rw [LinearMap.comp_apply, ← LinearMap.comp_apply (LinearMap.lTensor V (b.coord i)),
    ← LinearMap.lTensor_comp]
  rfl

/-- The operator is a central element acting on the module: it is a homomorphism of modules. -/
theorem isRepHom_drinfeldReshetikhin (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) : Hopf.IsRepHom ρ ρ (drinfeldReshetikhin C s ρ σ w) := by
  rw [drinfeldReshetikhin_eq_partialTrace C s hρ hσ hw]
  exact Subtype.property _

/-- The operators on two modules are intertwined by every homomorphism between them. -/
theorem drinfeldReshetikhin_naturality {V' : Type u} [AddCommGroup V'] [Module k V']
    [Module.Finite k V']
    {ρ' : RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index) →ₐ[k] Module.End k V'}
    (hρ : IsTypeOne ρ) (hρ' : IsTypeOne ρ') (hσ : IsTypeOne σ) {w : List I}
    (hw : C.IsLongestWord w) {h : V →ₗ[k] V'} (hh : Hopf.IsRepHom ρ ρ' h) :
    h ∘ₗ drinfeldReshetikhin C s ρ σ w = drinfeldReshetikhin C s ρ' σ w ∘ₗ h := by
  let H : (⟨V, ρ⟩ : Hopf.FDRep k (RestrictedUq (RootDatum.rootLattice C) k (s ^ C.index))) ⟶
    ⟨V', ρ'⟩ := ⟨h, hh⟩
  rw [drinfeldReshetikhin_eq_partialTrace C s hρ hσ hw,
    drinfeldReshetikhin_eq_partialTrace C s hρ' hσ hw]
  refine congrArg Subtype.val (Hopf.FDRep.partialTrace_comp_eq
    (isPivotalElem_K_twoRho C (s ^ C.index) hw.isFiniteType) (doubleBraiding C s hρ hσ hw)
    (doubleBraiding C s hρ' hσ hw) H (Subtype.ext ?_))
  have h1 := braiding_naturality C s hρ hσ hρ' hσ w hh (Hopf.IsRepHom.id σ)
  have h2 := braiding_naturality C s hσ hρ hσ hρ' w (Hopf.IsRepHom.id σ) hh
  change TensorProduct.map h LinearMap.id ∘ₗ RestrictedUq.braiding C s σ ρ w ∘ₗ
    RestrictedUq.braiding C s ρ σ w = (RestrictedUq.braiding C s σ ρ' w ∘ₗ
      RestrictedUq.braiding C s ρ' σ w) ∘ₗ TensorProduct.map h LinearMap.id
  rw [LinearMap.comp_assoc, h1, ← LinearMap.comp_assoc, ← h2, LinearMap.comp_assoc]

omit [Algebra ℚ k] in
/-- Along a word that is no reduced word of the longest element the operator is zero. -/
theorem drinfeldReshetikhin_of_not_isLongestWord {w : List I} (hw : ¬ C.IsLongestWord w) :
    drinfeldReshetikhin C s ρ σ w = 0 := by
  rw [drinfeldReshetikhin, braiding_of_not_isLongestWord (h := hw)]
  simp

end Central

end DrinfeldReshetikhinSanity

end Published.QuantumGroup
