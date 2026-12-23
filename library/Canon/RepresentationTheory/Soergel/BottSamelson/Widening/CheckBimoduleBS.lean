import Canon.RepresentationTheory.Soergel.BottSamelson


open Module TensorProduct

namespace CoxeterMatrix.Realization.CheckBimoduleBS

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h) {W : Type*}
  [Group W] (cs : CoxeterSystem M W)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

noncomputable def factor (s : B) (i : Fin 2) : 𝓡 →ₐ[k] 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡 :=
  ![Algebra.TensorProduct.includeLeft,
    (Algebra.TensorProduct.includeRight (R := P.invariantSubalgebra cs s) (A := 𝓡)).restrictScalars
      k] i

noncomputable def fwdTensor (s : B) :
    (PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) →ₐ[k] 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡 :=
  PiTensorProduct.liftAlgHom
    ((MultilinearMap.mkPiAlgebra k (Fin 2) (𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡)).compLinearMap
      fun i ↦ (factor P cs s i).toLinearMap)
    (by
      simp only [MultilinearMap.compLinearMap_apply, Pi.one_apply, AlgHom.coe_toLinearMap,
        map_one, MultilinearMap.mkPiAlgebra_apply, Finset.prod_const_one])
    (fun x y ↦ by
      simp only [MultilinearMap.compLinearMap_apply, Pi.mul_apply, AlgHom.coe_toLinearMap,
        map_mul, MultilinearMap.mkPiAlgebra_apply, Finset.prod_mul_distrib])

theorem fwdTensor_tprod (s : B) (v : Fin 2 → 𝓡) :
    fwdTensor P cs s (PiTensorProduct.tprod k v) = v 0 ⊗ₜ v 1 := by
  change PiTensorProduct.lift _ (PiTensorProduct.tprod k v) = _
  rw [PiTensorProduct.lift.tprod, MultilinearMap.compLinearMap_apply,
    MultilinearMap.mkPiAlgebra_apply, Fin.prod_univ_two]
  change (v 0 ⊗ₜ[P.invariantSubalgebra cs s] (1 : 𝓡)) * ((1 : 𝓡) ⊗ₜ v 1) = _
  rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]

theorem fwdTensor_single_zero (s : B) (f : 𝓡) :
    fwdTensor P cs s (PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ 𝓡) 0 f) =
      f ⊗ₜ[P.invariantSubalgebra cs s] (1 : 𝓡) := by
  change fwdTensor P cs s (PiTensorProduct.tprod k (Pi.mulSingle 0 f : Fin 2 → 𝓡)) = _
  rw [fwdTensor_tprod, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide : (1 : Fin 2) ≠ 0)]

theorem fwdTensor_single_one (s : B) (f : 𝓡) :
    fwdTensor P cs s (PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ 𝓡) 1 f) =
      (1 : 𝓡) ⊗ₜ[P.invariantSubalgebra cs s] f := by
  change fwdTensor P cs s (PiTensorProduct.tprod k (Pi.mulSingle 1 f : Fin 2 → 𝓡)) = _
  rw [fwdTensor_tprod, Pi.mulSingle_eq_same, Pi.mulSingle_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]

theorem bottSamelsonIdeal_le_ker (s : B) :
    P.bottSamelsonIdeal cs [s] ≤ RingHom.ker (fwdTensor P cs s) := by
  refine Ideal.span_le.2 ?_
  rintro _ ⟨i, f, hf, rfl⟩
  have h2 := i.2
  simp only [List.length_cons, List.length_nil, zero_add] at h2
  have hi : i = ⟨0, by simp⟩ := Fin.ext (Nat.lt_one_iff.1 h2)
  subst hi
  change fwdTensor P cs s (PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ 𝓡) 0 f -
    PiTensorProduct.singleAlgHom (A := fun _ : Fin 2 ↦ 𝓡) 1 f) = 0
  rw [map_sub, fwdTensor_single_zero, fwdTensor_single_one, sub_eq_zero]
  have e : f = (⟨f, hf⟩ : P.invariantSubalgebra cs s) • (1 : 𝓡) := by
    rw [Algebra.smul_def, mul_one]; rfl
  rw [e, TensorProduct.smul_tmul]

noncomputable def fwdAlg (s : B) :
    ((PiTensorProduct k fun _ : Fin ([s].length + 1) ↦ 𝓡) ⧸ P.bottSamelsonIdeal cs [s]) →ₐ[k]
      𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡 :=
  Ideal.Quotient.liftₐ (P.bottSamelsonIdeal cs [s]) (fwdTensor P cs s)
    fun _ ha ↦ bottSamelsonIdeal_le_ker P cs s ha

noncomputable def fwd (s : B) : P.BottSamelson cs [s] →+* 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡 :=
  (fwdAlg P cs s).toRingHom

noncomputable def slot (s : B) (i : Fin 2) : 𝓡 →+* P.BottSamelson cs [s] :=
  (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])).comp
    (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ 𝓡) i).toRingHom

theorem slot_one_eq_slot_zero (s : B) (f : 𝓡) (hf : f ∈ P.invariantSubalgebra cs s) :
    slot P cs s 1 f = slot P cs s 0 f := by
  refine (Ideal.Quotient.eq.2 ?_).symm
  exact Ideal.subset_span ⟨⟨0, by simp⟩, f, hf, rfl⟩

noncomputable def bwd (s : B) : 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡 →+* P.BottSamelson cs [s] :=
  letI : Algebra (P.invariantSubalgebra cs s) (P.BottSamelson cs [s]) :=
    ((slot P cs s 0).comp (P.invariantSubalgebra cs s).val.toRingHom).toAlgebra
  (Algebra.TensorProduct.productMap (R := P.invariantSubalgebra cs s)
    { slot P cs s 0 with commutes' := fun _ ↦ rfl }
    { slot P cs s 1 with
      commutes' := fun a ↦ slot_one_eq_slot_zero P cs s a.1 a.2 }).toRingHom

theorem bwd_tmul (s : B) (f g : 𝓡) : bwd P cs s (f ⊗ₜ g) = slot P cs s 0 f * slot P cs s 1 g :=
  rfl

theorem fwd_slot_zero (s : B) (f : 𝓡) :
    fwd P cs s (slot P cs s 0 f) = f ⊗ₜ[P.invariantSubalgebra cs s] (1 : 𝓡) :=
  fwdTensor_single_zero P cs s f

theorem fwd_slot_one (s : B) (f : 𝓡) :
    fwd P cs s (slot P cs s 1 f) = (1 : 𝓡) ⊗ₜ[P.invariantSubalgebra cs s] f :=
  fwdTensor_single_one P cs s f

noncomputable def mkBS (s : B) : (PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) →+* P.BottSamelson cs [s] :=
  Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])

theorem fwd_mkBS (s : B) (x : PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) :
    fwd P cs s (mkBS P cs s x) = fwdTensor P cs s x :=
  rfl

theorem mkBS_tprod (s : B) (v : Fin 2 → 𝓡) :
    mkBS P cs s (PiTensorProduct.tprod k v) = slot P cs s 0 (v 0) * slot P cs s 1 (v 1) := by
  have hv : Pi.mulSingle 0 (v 0) * Pi.mulSingle 1 (v 1) = v := by
    rw [← Fin.prod_univ_two (f := fun i ↦ Pi.mulSingle i (v i)), Finset.univ_prod_mulSingle]
  change _ = mkBS P cs s (PiTensorProduct.tprod k (Pi.mulSingle 0 (v 0))) *
    mkBS P cs s (PiTensorProduct.tprod k (Pi.mulSingle 1 (v 1)))
  rw [← map_mul, PiTensorProduct.tprod_mul_tprod, hv]

theorem bwd_fwd_mkBS (s : B) (x : PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) :
    bwd P cs s (fwd P cs s (mkBS P cs s x)) = mkBS P cs s x := by
  induction x using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    rw [Algebra.smul_def (A := PiTensorProduct k fun _ : Fin 2 ↦ 𝓡) r,
      PiTensorProduct.algebraMap_apply _ 0, PiTensorProduct.tprod_mul_tprod, fwd_mkBS,
      fwdTensor_tprod, bwd_tmul, mkBS_tprod]
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]

noncomputable def ringEquiv (s : B) :
    P.BottSamelson cs [s] ≃+* 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡 :=
  RingEquiv.ofRingHom (fwd P cs s) (bwd P cs s)
    (RingHom.ext fun t ↦ by
      induction t using TensorProduct.induction_on with
      | zero =>
        change fwd P cs s (bwd P cs s 0) = 0
        rw [map_zero, map_zero]
      | tmul f g =>
        change fwd P cs s (bwd P cs s (f ⊗ₜ g)) = f ⊗ₜ g
        rw [bwd_tmul, map_mul, fwd_slot_zero, fwd_slot_one, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, one_mul]
      | add x y hx hy =>
        change fwd P cs s (bwd P cs s x) = x at hx
        change fwd P cs s (bwd P cs s y) = y at hy
        change fwd P cs s (bwd P cs s (x + y)) = x + y
        rw [map_add, map_add, hx, hy])
    (Ideal.Quotient.ringHom_ext (RingHom.ext fun x ↦ bwd_fwd_mkBS P cs s x))

theorem ringEquiv_mk_tprod (s : B) (f g : 𝓡) :
    ringEquiv P cs s (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])
      (PiTensorProduct.tprod k ![f, g])) = f ⊗ₜ g :=
  fwdTensor_tprod P cs s ![f, g]

theorem exists_ringEquiv_tensor_invariant (s : B) :
    ∃ e : P.BottSamelson cs [s] ≃+* 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡, ∀ f g : 𝓡,
      e (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s]) (PiTensorProduct.tprod k ![f, g])) =
        f ⊗ₜ g :=
  ⟨ringEquiv P cs s, ringEquiv_mk_tprod P cs s⟩

theorem nonempty_algEquiv_tensor_invariant (s : B) :
    (letI : Algebra k (P.BottSamelson cs [s]) := Ideal.Quotient.algebra k
    Nonempty (P.BottSamelson cs [s] ≃ₐ[k] 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡)) :=
  letI : Algebra k (P.BottSamelson cs [s]) := Ideal.Quotient.algebra k
  ⟨AlgEquiv.ofRingEquiv (f := ringEquiv P cs s) fun r ↦ (fwdAlg P cs s).commutes r⟩

theorem exists_ringEquiv_tensor_invariant_grading (s : B) :
    ∃ e : P.BottSamelson cs [s] ≃+* 𝓡 ⊗[P.invariantSubalgebra cs s] 𝓡,
      (∀ f g : 𝓡, e (Ideal.Quotient.mk (P.bottSamelsonIdeal cs [s])
        (PiTensorProduct.tprod k ![f, g])) = f ⊗ₜ g) ∧
      ∀ a b : Dual k h, e.symm (SymmetricAlgebra.ι k (Dual k h) a ⊗ₜ
        SymmetricAlgebra.ι k (Dual k h) b) ∈ P.bottSamelsonGrading cs [s] 3 := by
  refine ⟨ringEquiv P cs s, ringEquiv_mk_tprod P cs s, fun a b ↦ ?_⟩
  refine AddSubgroup.subset_closure
    ⟨fun j ↦ SymmetricAlgebra.ι k (Dual k h) (![a, b] j), fun _ ↦ 1, fun j ↦ ?_, ?_, ?_⟩
  · rw [pow_one]
    exact LinearMap.mem_range_self _ _
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    norm_num
  · exact (bwd_tmul P cs s _ _).trans
      (mkBS_tprod P cs s fun j ↦ SymmetricAlgebra.ι k (Dual k h) (![a, b] j)).symm

end CoxeterMatrix.Realization.CheckBimoduleBS
