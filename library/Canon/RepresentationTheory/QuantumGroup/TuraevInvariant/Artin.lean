import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Basic
import Mathlib.LinearAlgebra.PiTensorProduct.Finite


namespace TuraevBraid

open TensorProduct TensorPower

local notation "tp" => PiTensorProduct.tprod

section Tuples

variable {W : Type*}

theorem upd2_update_comm {m : ℕ} (j : Fin (m - 1)) (p : Fin m) (hp1 : p ≠ lo j)
    (hp2 : p ≠ hi j) (f : Fin m → W) (x y z : W) :
    upd2 j (Function.update f p x) y z = Function.update (upd2 j f y z) p x := by
  simp only [Ne, Fin.ext_iff, lo, hi] at hp1 hp2
  funext k
  simp only [upd2, Function.update_apply, lo, hi, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

theorem upd2_update_assoc {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) (f : Fin m → W)
    (x y z : W) :
    upd2 j (Function.update f (lo i) x) y z = upd2 i (Function.update f (hi j) z) x y := by
  funext k
  simp only [upd2, Function.update_apply, lo, hi, Fin.ext_iff]
  split_ifs <;> first | rfl | omega

end Tuples

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

noncomputable def insertAround {m : ℕ} (j : Fin (m - 1)) (p : Fin m) (hp1 : p ≠ lo j)
    (hp2 : p ≠ hi j) (f : Fin m → W) : W →ₗ[F] W ⊗[F] W →ₗ[F] ⨂[F]^m W where
  toFun x := insertPair m j (Function.update f p x)
  map_add' x x' := TensorProduct.ext' fun y z => by
    simp only [LinearMap.add_apply, insertPair_tmul', upd2_update_comm j p hp1 hp2]
    exact (tp F).map_update_add _ _ _ _
  map_smul' r x := TensorProduct.ext' fun y z => by
    simp only [LinearMap.smul_apply, RingHom.id_apply, insertPair_tmul',
      upd2_update_comm j p hp1 hp2]
    exact (tp F).map_update_smul _ _ _ _

theorem lo_ne_lo_of_succ {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) : lo i ≠ lo j := by
  simp [lo, Fin.ext_iff, hij]

theorem lo_ne_hi_of_succ {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) : lo i ≠ hi j := by
  simp only [lo, hi, Ne, Fin.ext_iff, hij]; omega

noncomputable def insertTriple {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (f : Fin m → W) : W ⊗[F] (W ⊗[F] W) →ₗ[F] ⨂[F]^m W :=
  TensorProduct.lift (insertAround j (lo i) (lo_ne_lo_of_succ hij) (lo_ne_hi_of_succ hij) f)

theorem insertTriple_tmul {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) (f : Fin m → W)
    (x : W) (v : W ⊗[F] W) :
    insertTriple hij f (x ⊗ₜ v) = insertPair m j (Function.update f (lo i) x) v := by
  simp [insertTriple, insertAround]

theorem insertTriple_assoc_tmul {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (f : Fin m → W) (s : W ⊗[F] W) (z : W) :
    insertTriple hij f (TensorProduct.assoc F W W W (s ⊗ₜ z)) =
      insertPair m i (Function.update f (hi j) z) s := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [TensorProduct.add_tmul, map_add, hs, ht]
  | tmul x y =>
    rw [TensorProduct.assoc_tmul, insertTriple_tmul, insertPair_tmul', insertPair_tmul',
      upd2_update_assoc hij]

theorem braidGeneratorAction_insertTriple_right (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) (f : Fin m → W) (u : W ⊗[F] (W ⊗[F] W)) :
    QuantumGroup.braidGeneratorAction c m j (insertTriple hij f u) =
      insertTriple hij f (c.toLinearMap.lTensor W u) := by
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x v =>
    rw [insertTriple_tmul, braidGeneratorAction_insertPair, LinearMap.lTensor_tmul,
      insertTriple_tmul]
    rfl

theorem braidGeneratorAction_insertTriple_left (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) {m : ℕ}
    {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) (f : Fin m → W) (u : W ⊗[F] (W ⊗[F] W)) :
    QuantumGroup.braidGeneratorAction c m i (insertTriple hij f u) =
      insertTriple hij f ((TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) u) := by
  obtain ⟨s', rfl⟩ := (TensorProduct.assoc F W W W).surjective u
  rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
  induction s' using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul s z =>
    rw [insertTriple_assoc_tmul, braidGeneratorAction_insertPair, LinearMap.rTensor_tmul,
      insertTriple_assoc_tmul]
    rfl

theorem tprod_eq_insertTriple {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1)
    (f : Fin m → W) :
    tp F f = insertTriple hij f (f (lo i) ⊗ₜ (f (lo j) ⊗ₜ f (hi j))) := by
  rw [insertTriple_tmul, insertPair_tmul', Function.update_eq_self, upd2_self]

theorem braidGeneratorAction_braid_of_succ (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (hc : (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) * c.toLinearMap.lTensor W *
        (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) =
      c.toLinearMap.lTensor W * (TensorProduct.assoc F W W W).conj (c.toLinearMap.rTensor W) *
        c.toLinearMap.lTensor W)
    {m : ℕ} {i j : Fin (m - 1)} (hij : (j : ℕ) = i + 1) :
    QuantumGroup.braidGeneratorAction c m i * QuantumGroup.braidGeneratorAction c m j *
        QuantumGroup.braidGeneratorAction c m i =
      QuantumGroup.braidGeneratorAction c m j * QuantumGroup.braidGeneratorAction c m i *
        QuantumGroup.braidGeneratorAction c m j := by
  refine LinearEquiv.toLinearMap_injective (PiTensorProduct.ext (MultilinearMap.ext fun f => ?_))
  simp only [LinearMap.compMultilinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.mul_apply]
  rw [tprod_eq_insertTriple hij f]
  simp only [braidGeneratorAction_insertTriple_left, braidGeneratorAction_insertTriple_right]
  congr 1
  exact LinearMap.congr_fun hc _

end TuraevBraid


namespace TuraevBraid

open TensorProduct

section General

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

theorem braidWordHom_braidRelation (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W)
    (hc : TuraevBraid.IsYangBaxter c) (m : ℕ) (i i' : Fin (m - 1)) :
    QuantumGroup.braidWordHom c m ((CoxeterMatrix.A (m - 1)).braidRelation i i') =
      1 := by
  rw [CoxeterMatrix.braidRelation, map_mul, map_inv, mul_inv_eq_one, map_list_prod,
    map_list_prod, List.map_map, List.map_map]
  unfold CoxeterSystem.braidWord
  by_cases h0 : i = i'
  · subst h0
    rfl
  have h0' : (i : ℕ) ≠ i' := fun h => h0 (Fin.ext h)
  by_cases h1 : (i' : ℕ) + 1 = i ∨ (i : ℕ) + 1 = i'
  · have hM : (CoxeterMatrix.A (m - 1)) i i' = 3 := by
      simp [CoxeterMatrix.A, h0, h1]
    have hM' : (CoxeterMatrix.A (m - 1)) i' i = 3 := by
      simp [CoxeterMatrix.A, Ne.symm h0, h1.symm]
    rw [hM, hM']
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Function.comp_apply, QuantumGroup.braidWordHom, FreeGroup.lift_apply_of,
      mul_one]
    rw [← mul_assoc, ← mul_assoc]
    rcases h1 with h1 | h1
    · exact braidGeneratorAction_braid_of_succ c hc h1.symm
    · exact (braidGeneratorAction_braid_of_succ c hc h1.symm).symm
  · have hM : (CoxeterMatrix.A (m - 1)) i i' = 2 := by
      simp [CoxeterMatrix.A, h0, h1]
    have hM' : (CoxeterMatrix.A (m - 1)) i' i = 2 := by
      simp [CoxeterMatrix.A, Ne.symm h0, h1, or_comm]
    rw [hM, hM']
    simp only [CoxeterSystem.alternatingWord, List.concat_eq_append, List.nil_append,
      List.cons_append, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
      Function.comp_apply, QuantumGroup.braidWordHom, FreeGroup.lift_apply_of,
      mul_one]
    refine braidGeneratorAction_comm_of_farApart c ?_
    unfold FarApart
    omega

theorem yangBaxterArtin (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) : TuraevBraid.YangBaxterArtinStatement c := by
  intro hc m r hr
  obtain ⟨⟨i, i'⟩, rfl⟩ := hr
  exact braidWordHom_braidRelation c hc m i i'

end General

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem braidRelations (S : EnhancedYangBaxterOperator K V) : BraidRelationsStatement S :=
  fun n r hr => yangBaxterArtin S.R S.yangBaxter n r hr

end Operator

end TuraevBraid


namespace TuraevBraid

open TensorProduct

local notation "tp" => PiTensorProduct.tprod

section General

variable {F W : Type*} [Field F] [AddCommGroup W] [Module F W]

theorem map_insertPair (g : W →ₗ[F] W) {m : ℕ} (i : Fin (m - 1)) (f : Fin m → W)
    (t : W ⊗[F] W) :
    PiTensorProduct.map (fun _ : Fin m => g) (insertPair m i f t) =
      insertPair m i (fun k => g (f k)) (TensorProduct.map g g t) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | add s t hs ht => simp only [map_add, hs, ht]
  | tmul x y =>
    rw [insertPair_tmul', PiTensorProduct.map_tprod, TensorProduct.map_tmul, insertPair_tmul']
    congr 1
    funext k
    simp only [upd2, Function.update_apply]
    split_ifs <;> rfl

theorem braidGeneratorAction_comp_map (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (g : W →ₗ[F] W)
    (hg : Commute c.toLinearMap (TensorProduct.map g g)) (m : ℕ) (i : Fin (m - 1)) :
    (QuantumGroup.braidGeneratorAction c m i).toLinearMap ∘ₗ
        PiTensorProduct.map (fun _ : Fin m => g) =
      PiTensorProduct.map (fun _ : Fin m => g) ∘ₗ
        (QuantumGroup.braidGeneratorAction c m i).toLinearMap := by
  refine PiTensorProduct.ext (MultilinearMap.ext fun f => ?_)
  simp only [LinearMap.compMultilinearMap_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    PiTensorProduct.map_tprod, braidGeneratorAction_tprod, map_insertPair]
  congr 1
  rw [← TensorProduct.map_tmul g g]
  exact LinearMap.congr_fun hg _

theorem braidGroupRepresentation_commute (c : W ⊗[F] W ≃ₗ[F] W ⊗[F] W) (e : W ≃ₗ[F] W)
    (he : Commute c.toLinearMap (TensorProduct.map e.toLinearMap e.toLinearMap)) (m : ℕ)
    (hc : ∀ r ∈ (CoxeterMatrix.A (m - 1)).braidRelationsSet,
      QuantumGroup.braidWordHom c m r = 1) (α : BraidGroup m) (v : ⨂[F]^m W) :
    QuantumGroup.braidGroupRepresentation c m hc α
        (PiTensorProduct.map (fun _ : Fin m => e.toLinearMap) v) =
      PiTensorProduct.map (fun _ : Fin m => e.toLinearMap)
        (QuantumGroup.braidGroupRepresentation c m hc α v) := by
  set E : ⨂[F]^m W ≃ₗ[F] ⨂[F]^m W := PiTensorProduct.congr fun _ : Fin m => e with hE
  have key : ∀ β : BraidGroup m, β ∈ (Subgroup.centralizer {E}).comap
      (QuantumGroup.braidGroupRepresentation c m hc) := by
    refine PresentedGroup.generated_by _ _ fun j => ?_
    refine Subgroup.mem_comap.mpr (Subgroup.mem_centralizer_iff.mpr fun h hh => ?_)
    rw [Set.mem_singleton_iff] at hh
    subst hh
    erw [QuantumGroup.braidGroupRepresentation, PresentedGroup.toGroup.of]
    exact LinearEquiv.ext fun w =>
      (LinearMap.congr_fun (braidGeneratorAction_comp_map c e.toLinearMap he m j) w).symm
  have h := Subgroup.mem_centralizer_iff.mp (Subgroup.mem_comap.mp (key α)) E rfl
  exact (LinearEquiv.congr_fun h v).symm

end General

section Operator

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

theorem conjugation (S : EnhancedYangBaxterOperator K V) : TuraevBraid.ConjugationStatement S := by
  intro n h α β
  unfold TuraevBraid.braidTrace TuraevBraid.braidGroupRep
  set ρ := QuantumGroup.braidGroupRepresentation S.R n h
  set M := PiTensorProduct.map fun _ : Fin n => S.μ.toLinearMap
  have hcomm : ∀ γ v, ρ γ (M v) = M (ρ γ v) := fun γ v =>
    braidGroupRepresentation_commute S.R S.μ S.commute_map_μ n h γ v
  calc LinearMap.trace K (⨂[K]^n V) ((ρ (α * β * α⁻¹)).toLinearMap ∘ₗ M)
      = LinearMap.trace K (⨂[K]^n V)
          ((ρ α).toLinearMap * ((ρ β).toLinearMap * M * (ρ α⁻¹).toLinearMap)) := by
        congr 1
        refine LinearMap.ext fun v => ?_
        simp only [map_mul, map_inv, LinearMap.comp_apply, LinearEquiv.coe_coe,
          LinearEquiv.mul_apply, Module.End.mul_apply]
        rw [← map_inv, hcomm]
    _ = LinearMap.trace K (⨂[K]^n V)
          ((ρ β).toLinearMap * M * ((ρ α⁻¹).toLinearMap * (ρ α).toLinearMap)) := by
        rw [LinearMap.trace_mul_comm, mul_assoc]
    _ = LinearMap.trace K (⨂[K]^n V) ((ρ β).toLinearMap ∘ₗ M) := by
        congr 1
        refine LinearMap.ext fun v => ?_
        simp only [map_inv, LinearMap.comp_apply, LinearEquiv.coe_coe, Module.End.mul_apply]
        exact congrArg (fun w => ρ β (M w)) ((ρ α).symm_apply_apply v)

end Operator

end TuraevBraid
