import Canon.Lemmas.QuantumGroup.RestrictedCharacter
import Canon.Lemmas.QuantumGroup.RestrictedCrossRelations
import Canon.Lemmas.QuantumGroup.RestrictedTensor
import Canon.Lemmas.Tilting.Ribbon.WeylLattice
import Canon.Lemmas.Tilting.TypeOneDecomposition
import Canon.Published3.QuantumGroup.CentralGrouplike

/-!
# Tests for the central group-like elements

* On a module of type 1 over a field `s(φ)` is the only operator that multiplies the vectors of
  weight `x` by `φ(x)`.  It commutes with the quantum group, and on a tensor product it is `s(φ) ⊗
  s(φ)`.
* On the Weyl module of highest weight `λ` it is the scalar `φ(λ)`.
* In rank one there is the parity, which acts on the vectors of weight `m` by `(-1)^m`.
-/

namespace Published3.CentralGrouplikeSanity

open QuantumGroup RestrictedUq
open scoped TensorProduct

variable {I : Type*} {C : CartanDatum I} {k : Type*} [Field k] {ζ : kˣ}
variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k V}
  {σ : RestrictedUq (RootDatum.rootLattice C) k ζ →ₐ[k] Module.End k W}

/-- The element `s(φ)` multiplies the vectors of weight `x` by `φ(x)`. -/
theorem apply_of_mem_weightSpace
    (φ : AddChar ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) k) (h : IsTypeOne ρ)
    {x : I → ℤ} {v : V} (hv : v ∈ weightSpace ρ x) : centralGrouplike φ ρ v = φ x • v := by
  classical
  have hi : DirectSum.IsInternal (weightSpace ρ) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (iSupIndep_weightSpace ρ) h
  have e : (LinearEquiv.ofBijective (DirectSum.coeLinearMap (weightSpace ρ)) hi).symm v =
      DirectSum.lof k (I → ℤ) (fun x => weightSpace ρ x) x ⟨v, hv⟩ := by
    rw [LinearEquiv.symm_apply_eq]
    exact (DirectSum.coeLinearMap_lof (weightSpace ρ) x ⟨v, hv⟩).symm
  rw [centralGrouplike, dif_pos hi, LinearMap.comp_apply]
  exact (congrArg _ e).trans (DirectSum.toModule_lof k x _)

/-- The element `s(φ)` is the only operator that multiplies the vectors of weight `x` by `φ(x)`. -/
theorem eq_of_forall (φ : AddChar ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) k)
    (h : IsTypeOne ρ) {T : Module.End k V}
    (hT : ∀ (x : I → ℤ), ∀ v ∈ weightSpace ρ x, T v = φ x • v) :
    T = centralGrouplike φ ρ :=
  h.ext fun x v hv => (hT x v hv).trans (apply_of_mem_weightSpace φ h hv).symm

/-- Weights that differ by a multiple of a simple root have the same class in `P/Q`. -/
theorem mk_add_cartan (x : I → ℤ) (j : I) (r : ℤ) :
    ((fun l => x l + C.cartan l j * r : I → ℤ) :
      (I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) =
      x := by
  refine (QuotientAddGroup.eq.2 ?_).symm
  have e : (-x + fun l => x l + C.cartan l j * r) = r • C.simpleRoot j := by
    funext l
    change -x l + (x l + C.cartan l j * r) = r * C.cartan l j
    ring
  rw [e]
  exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self j)) _

/-- The element `s(φ)` is central: it commutes with the action of the quantum group. -/
theorem central (φ : AddChar ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) k)
    (h : IsTypeOne ρ) : Hopf.IsRepHom ρ ρ (centralGrouplike φ ρ) := by
  refine Hopf.isRepHom_of_adjoin_eq_top (adjoin_generators _ k ζ) ?_
  rintro _ ((⟨⟨j, r⟩, rfl⟩ | ⟨⟨j, r⟩, rfl⟩) | ⟨μ, rfl⟩)
  · refine h.ext fun x v hv => ?_
    have hv' := E_apply_mem_weightSpace_add hv j r
    rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_of_mem_weightSpace φ h hv,
      apply_of_mem_weightSpace φ h hv', map_smul, mk_add_cartan]
  · refine h.ext fun x v hv => ?_
    have hv' := F_apply_mem_weightSpace_sub hv j r
    have e : (fun l => x l - C.cartan l j * (r : ℤ)) = fun l => x l + C.cartan l j * (-r : ℤ) := by
      funext l
      ring
    rw [e] at hv'
    rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_of_mem_weightSpace φ h hv,
      apply_of_mem_weightSpace φ h hv', map_smul, mk_add_cartan]
  · refine h.ext fun x v hv => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, apply_of_mem_weightSpace φ h hv,
      apply_of_mem_weightSpace φ h (K_apply_mem_weightSpace hv μ), map_smul]

/-- On the Weyl module of highest weight `x` the element `s(φ)` is the scalar `φ(x)`. -/
theorem weylModule (φ : AddChar ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) k)
    (x : I → ℤ) :
    centralGrouplike φ (Tilting.WeylModule.action C k ζ x) = φ x • LinearMap.id := by
  have h := Tilting.WeylModule.isTypeOne C k ζ x
  refine LinearMap.ext fun w => ?_
  obtain ⟨u, rfl⟩ := Submodule.mem_span_singleton.1
    ((Tilting.WeylModule.span_highestWeightVector C k ζ x).ge (Submodule.mem_top (x := w)))
  refine (LinearMap.congr_fun (central φ h u) _).trans ?_
  rw [LinearMap.comp_apply, apply_of_mem_weightSpace φ h
    (Tilting.WeylModule.highestWeightVector_mem_weightSpace C k ζ x), map_smul]
  rfl

/-- The element `s(φ)` is group-like: on a tensor product of modules it is `s(φ) ⊗ s(φ)`. -/
theorem tensorRep [Algebra ℚ k]
    (φ : AddChar ((I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) k)
    (hρ : IsTypeOne ρ) (hσ : IsTypeOne σ) : centralGrouplike φ (Hopf.tensorRep ρ σ) =
      TensorProduct.map (centralGrouplike φ ρ) (centralGrouplike φ σ) := by
  refine hρ.ext_tmul hσ fun x y v hv w hw => ?_
  rw [apply_of_mem_weightSpace φ (isTypeOne_tensorRep hρ hσ) (tmul_mem_weightSpace hv hw),
    TensorProduct.map_tmul, apply_of_mem_weightSpace φ hρ hv, apply_of_mem_weightSpace φ hσ hw,
    TensorProduct.smul_tmul_smul, QuotientAddGroup.mk_add, AddChar.map_add_eq_mul]

/-- In rank one there is the parity, which acts on the vectors of weight `m` by `(-1)^m`. -/
theorem exists_parity [Unique I] (h : IsTypeOne ρ) :
    ∃ φ, ∀ (m : ℤ), ∀ v ∈ weightSpace ρ fun _ => m, centralGrouplike φ ρ v = (-1 : k) ^ m • v := by
  let f : (I → ℤ) →+ Additive kˣ :=
    { toFun := fun z => Additive.ofMul ((-1) ^ z default)
      map_zero' := by rw [Pi.zero_apply, zpow_zero, ofMul_one]
      map_add' := fun a b => by rw [Pi.add_apply, zpow_add, ofMul_mul] }
  have hf : AddSubgroup.closure (Set.range C.simpleRoot) ≤ f.ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨i, rfl⟩
    obtain rfl := Subsingleton.elim i default
    change Additive.ofMul ((-1 : kˣ) ^ C.cartan default default) = 0
    rw [C.cartan_diag, ofMul_eq_zero]
    exact neg_one_sq
  refine ⟨AddChar.toAddMonoidHomEquiv.symm
    ((Units.coeHom k).toAdditive.comp (QuotientAddGroup.lift _ f hf)), fun m v hv => ?_⟩
  rw [apply_of_mem_weightSpace _ h hv]
  exact congrArg (· • v) (Units.val_zpow_eq_zpow_val (-1 : kˣ) m)

/-- In rank one every `s(φ)` is its own inverse. -/
theorem mul_self [Unique I] (h : IsTypeOne ρ) :
    ∀ φ, centralGrouplike φ ρ * centralGrouplike φ ρ = 1 := by
  refine fun φ => h.ext fun x v hv => ?_
  have e : ((x + x : I → ℤ) : (I → ℤ) ⧸ AddSubgroup.closure (Set.range C.simpleRoot)) = 0 := by
    refine (QuotientAddGroup.eq_zero_iff _).2 ?_
    have e : x + x = x default • C.simpleRoot default := by
      funext i
      obtain rfl := Subsingleton.elim i default
      change x default + x default = x default * C.cartan default default
      rw [C.cartan_diag, mul_two]
    rw [e]
    exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self _)) _
  rw [Module.End.mul_apply, apply_of_mem_weightSpace φ h hv, map_smul,
    apply_of_mem_weightSpace φ h hv,
    smul_smul, ← AddChar.map_add_eq_mul, ← QuotientAddGroup.mk_add, e, AddChar.map_zero_eq_one,
    one_smul]
  rfl

end Published3.CentralGrouplikeSanity
