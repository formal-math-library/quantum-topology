import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.LatticeStability
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootMaps
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Comultiplication

/-!
# The comultiplication keeps the core subalgebra

The rescaled lattice of the completed tensor square is closed under products, adically, and under
dividing commutators by `ℏ`, as the lattice of one leg is. So the elements of `U_ℏ` whose
comultiplication lies in it form a rescaled subring, which contains the sums of rescaled
monomials; hence the comultiplication of `U_√ℏ` takes the core subalgebra into its square.

## Main results

* `Canon.FormalQuantumGroup.IsStandardData.exists_X_smul_eq_commutator`: brackets in `U_ℏ`.
* `Canon.FormalQuantumGroup.IsStandardData.rootComul_mem_coreTensorPower`: the comultiplication.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {k : Type*} [Field k] [CharZero k] [Algebra ℚ k] {I : Type*} [Fintype I] [DecidableEq I]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {n : ℕ}

namespace IsStandardData

variable (h : IsStandardData D d w)

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- The iterated comultiplication into one leg is the inclusion of that leg. -/
theorem legsComul_singleton (i : Fin n) (x : FormalQuantumGroup D.a d) :
    h.legsComul {i} x = tensorLeg D.a d i x := by
  obtain ⟨u, rfl⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon) x
  change h.legsComul {i} (FormalQuantumGroup.mk D.a d u) =
    tensorLeg D.a d i (FormalQuantumGroup.mk D.a d u)
  rw [legsComul_mk, legsComulSymbol_singleton, tensorLeg_mk]
  have e : (legSeries (k := k) (A := Free I k) i).comp (constSeries k (Free I k)) =
      (constSeries k _).comp (inLeg i) := AlgHom.ext fun z ↦ legSeries_C_apply i z
  rw [e, HAdic.extend_constSeries_comp]
  rfl

omit [DecidableEq I] in
/-- Commutators of elements with divisible defects are `ℏ` times such elements. -/
theorem exists_X_smul_eq_commutator {x y : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice)
    (hy : y ∈ h.defectLattice) :
    ∃ z ∈ h.defectLattice, (X : PowerSeries k) • z = x * y - y * x := by
  obtain ⟨t, ht⟩ := h.exists_defect_commutator hx hy ({0} : Finset (Fin 1))
  have h0 : h.legsComul (∅ : Finset (Fin 1)) (x * y - y * x) = 0 := by
    rw [map_sub, map_mul, map_mul,
      (h.commute_legsComul (Finset.disjoint_empty_left _) x y).eq, sub_self]
  rw [defect_apply, show ({0} : Finset (Fin 1)) = insert 0 ∅ by rfl,
    subsetDefect_insert _ (Finset.notMem_empty _), subsetDefect_empty] at ht
  obtain ⟨v, rfl⟩ := tensorLeg_bijective.2 t
  have e : (X : PowerSeries k) ^ 2 • v = x * y - y * x := by
    refine tensorLeg_bijective.1 (?_ : tensorLeg D.a d (0 : Fin 1) _ = tensorLeg D.a d 0 _)
    simp only [h0, sub_zero, h.legsComul_singleton, insert_empty_eq, Finset.card_singleton] at ht
    rw [map_smul, ht]
  refine ⟨(X : PowerSeries k) • v, h.mem_defectLattice_of_X_smul_eq hx hy ?_, ?_⟩ <;>
    rw [smul_smul, ← pow_two, e]

/-- A pure pair of elements with divisible defects lies in the rescaled lattice of the square. -/
theorem pair_mem_rescaledLattice {x y : FormalQuantumGroup D.a d} (hx : x ∈ h.defectLattice)
    (hy : y ∈ h.defectLattice) :
    tensorLeg D.a d (0 : Fin 2) x * tensorLeg D.a d 1 y ∈ rescaledLattice D d w h 2 := by
  have := h.prod_tensorLeg_mem_rescaledLattice (g := ![x, y]) fun i ↦
    h.mem_defectLattice_iff_tensorLeg_mem.1 (by fin_cases i <;> assumption)
  simpa [List.ofFn_succ] using this

omit [CharZero k] [Fintype I] [DecidableEq I] in
include h in
/-- Products of pure pairs. -/
theorem pair_mul_pair (a b a' b' : FormalQuantumGroup D.a d) :
    tensorLeg D.a d (0 : Fin 2) a * tensorLeg D.a d 1 b *
        (tensorLeg D.a d (0 : Fin 2) a' * tensorLeg D.a d 1 b') =
      tensorLeg D.a d (0 : Fin 2) (a * a') * tensorLeg D.a d 1 (b * b') := by
  have hc : Commute (tensorLeg D.a d (1 : Fin 2) b) (tensorLeg D.a d 0 a') := by
    rw [← h.legsComul_singleton, ← h.legsComul_singleton]
    exact h.commute_legsComul (by decide) b a'
  rw [map_mul, map_mul, mul_assoc, ← mul_assoc (tensorLeg D.a d (1 : Fin 2) b), hc.eq]
  simp only [mul_assoc]

/-- A linear map into a submodule closed under sums that takes the pure pairs of elements with
divisible defects there takes the rescaled lattice of the square there. -/
theorem map_rescaledLattice_two_mem (L : TensorPower D.a d 2 →ₗ[PowerSeries k] TensorPower D.a d 2)
    (M : Submodule (PowerSeries k) (TensorPower D.a d 2))
    (hM : ∀ (f : (Fin 2 → PBWIndex w) → TensorPower D.a d 2) (x : TensorPower D.a d 2),
      (∀ J, f J ∈ M) → HasAdicSum (X : PowerSeries k) f x → x ∈ M)
    (hL : ∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice,
      L (tensorLeg D.a d (0 : Fin 2) a * tensorLeg D.a d 1 b) ∈ M)
    {x : TensorPower D.a d 2} (hx : x ∈ rescaledLattice D d w h 2) : L x ∈ M := by
  obtain ⟨c, hc⟩ := hx
  refine hM _ _ (fun J ↦ ?_) (hc.map L)
  rw [mul_smul, map_smul]
  refine Submodule.smul_mem _ _ ?_
  have hmem : ∀ i, (X : PowerSeries k) ^ (J i).degree •
      pbwMonomial D d w (J i).1 (J i).2.1 (J i).2.2 ∈ h.defectLattice := fun i ↦ by
    refine h.mem_defectLattice_iff_tensorLeg_mem.2 ?_
    rw [map_smul]
    simpa [pbwTensor] using X_pow_smul_pbwTensor_mem h fun _ : Fin 1 ↦ J i
  convert hL _ (hmem 0) _ (hmem 1) using 2
  simp [pbwTensor, List.ofFn_succ, Fin.sum_univ_two, map_smul, smul_smul, pow_add, mul_comm]

/-- The rescaled lattice of the square is closed under products. -/
theorem mul_mem_rescaledLattice_two {x y : TensorPower D.a d 2}
    (hx : x ∈ rescaledLattice D d w h 2) (hy : y ∈ rescaledLattice D d w h 2) :
    x * y ∈ rescaledLattice D d w h 2 := by
  refine h.map_rescaledLattice_two_mem (LinearMap.mulRight (PowerSeries k) y) _
    (fun f z hf hz ↦ h.mem_rescaledLattice_of_hasAdicSum hf hz) (fun a ha b hb ↦ ?_) hx
  refine h.map_rescaledLattice_two_mem (LinearMap.mulLeft (PowerSeries k)
    (tensorLeg D.a d (0 : Fin 2) a * tensorLeg D.a d 1 b)) _
    (fun f z hf hz ↦ h.mem_rescaledLattice_of_hasAdicSum hf hz) (fun a' ha' b' hb' ↦ ?_) hy
  rw [LinearMap.mulLeft_apply, h.pair_mul_pair]
  exact h.pair_mem_rescaledLattice (h.defectLattice_mul_mem ha ha')
    (h.defectLattice_mul_mem hb hb')

/-- The rescaled lattice of the square is closed adically. -/
theorem mem_rescaledLattice_of_forall_sub {x : TensorPower D.a d n}
    (hx : ∀ N : ℕ, ∃ y ∈ rescaledLattice D d w h n, ∃ z, x - y = (X : PowerSeries k) ^ N • z) :
    x ∈ rescaledLattice D d w h n := by
  classical
  obtain ⟨c, -, hc⟩ := exists_hasAdicSum_pbwTensor h.isTopologicalBasis x
  refine (mem_rescaledLattice_iff_coeff h.isTopologicalBasis h hc).2 fun P ↦ ?_
  obtain ⟨χ, hχ⟩ := exists_pbwTensorCoordinate (n := n) h.isTopologicalBasis P
  obtain ⟨y, ⟨e, he⟩, z, hz⟩ := hx (∑ i, (P i).degree)
  have hy : χ y = e P * X ^ ∑ i, (P i).degree := by simpa using he.apply_eq χ hχ
  rw [← show χ x = c P by simpa using hc.apply_eq χ hχ, show x = x - y + y by abel, hz, map_add,
    map_smul, smul_eq_mul, hy]
  exact dvd_add (dvd_mul_right _ _) (dvd_mul_left _ _)

/-- The multiples by `ℏ` of the rescaled lattice of the square are closed under sums. -/
theorem mem_X_smul_rescaledLattice_of_hasAdicSum {ι : Type*} {f : ι → TensorPower D.a d n}
    {x : TensorPower D.a d n}
    (hf : ∀ i, ∃ z ∈ rescaledLattice D d w h n, (X : PowerSeries k) • z = f i)
    (hx : HasAdicSum (X : PowerSeries k) f x) :
    ∃ z ∈ rescaledLattice D d w h n, (X : PowerSeries k) • z = x := by
  choose g hg hgf using hf
  obtain ⟨s, hs⟩ := hx 1
  obtain ⟨y, hy⟩ := hs s subset_rfl
  refine ⟨∑ i ∈ s, g i + y, h.mem_rescaledLattice_of_hasAdicSum hg fun N ↦ ?_, ?_⟩
  · obtain ⟨t, ht⟩ := hx (N + 1)
    refine ⟨t, fun t' ht' ↦ ?_⟩
    obtain ⟨v, hv⟩ := ht t' ht'
    refine ⟨v, h.tensorPower_X_pow_smul_cancel (m := 1) ?_⟩
    rw [pow_one, smul_smul, ← pow_succ', ← hv, smul_sub, smul_add, Finset.smul_sum,
      Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ hgf i,
      Finset.sum_congr rfl fun i _ ↦ hgf i, ← pow_one (X : PowerSeries k), ← hy]
    abel
  · rw [smul_add, Finset.smul_sum, Finset.sum_congr rfl fun i _ ↦ hgf i,
      ← pow_one (X : PowerSeries k), ← hy]
    abel

/-- Commutators in the rescaled lattice of the square are `ℏ` times its elements. -/
theorem exists_X_smul_eq_commutator_two {x y : TensorPower D.a d 2}
    (hx : x ∈ rescaledLattice D d w h 2) (hy : y ∈ rescaledLattice D d w h 2) :
    ∃ z ∈ rescaledLattice D d w h 2, (X : PowerSeries k) • z = x * y - y * x := by
  let M : Submodule (PowerSeries k) (TensorPower D.a d 2) :=
    (rescaledLattice D d w h 2).map (LinearMap.lsmul (PowerSeries k) _ (X : PowerSeries k))
  have hM : ∀ (f : (Fin 2 → PBWIndex w) → TensorPower D.a d 2) (v : TensorPower D.a d 2),
      (∀ J, f J ∈ M) → HasAdicSum (X : PowerSeries k) f v → v ∈ M := fun f v hf hv ↦
    Submodule.mem_map.2 (h.mem_X_smul_rescaledLattice_of_hasAdicSum
      (fun J ↦ Submodule.mem_map.1 (hf J)) hv)
  refine Submodule.mem_map.1 (show x * y - y * x ∈ M from ?_)
  refine h.map_rescaledLattice_two_mem
    (LinearMap.mulRight (PowerSeries k) y - LinearMap.mulLeft (PowerSeries k) y) M hM
    (fun a ha b hb ↦ ?_) hx
  refine h.map_rescaledLattice_two_mem
    (LinearMap.mulLeft (PowerSeries k) (tensorLeg D.a d (0 : Fin 2) a * tensorLeg D.a d 1 b) -
      LinearMap.mulRight (PowerSeries k) (tensorLeg D.a d (0 : Fin 2) a * tensorLeg D.a d 1 b))
    M hM (fun a' ha' b' hb' ↦ ?_) hy
  obtain ⟨u, hu, hua⟩ := h.exists_X_smul_eq_commutator ha ha'
  obtain ⟨v, hv, hvb⟩ := h.exists_X_smul_eq_commutator hb hb'
  refine Submodule.mem_map.2 ⟨tensorLeg D.a d (0 : Fin 2) u * tensorLeg D.a d 1 (b * b') +
    tensorLeg D.a d (0 : Fin 2) (a' * a) * tensorLeg D.a d 1 v,
    add_mem (h.pair_mem_rescaledLattice hu (h.defectLattice_mul_mem hb hb'))
      (h.pair_mem_rescaledLattice (h.defectLattice_mul_mem ha' ha) hv), ?_⟩
  rw [LinearMap.lsmul_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
    LinearMap.mulRight_apply, h.pair_mul_pair, h.pair_mul_pair, smul_add, ← smul_mul_assoc,
    ← mul_smul_comm, ← map_smul, ← map_smul, hua, hvb, map_sub, map_sub, sub_mul, mul_sub]
  abel

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- The comultiplication on the symbols is the iterated one into both legs. -/
theorem comul_eq_legsComulSymbol :
    (comul d : Free I k →ₐ[k] _) = legsComulSymbol d (Finset.univ : Finset (Fin 2)) := by
  refine FreeAlgebra.hom_ext (funext fun g ↦ ?_)
  rcases g with i | i | i <;>
    simp only [Function.comp_apply, comul, legsComulSymbol, FreeAlgebra.lift_ι_apply,
      Sum.elim_inl, Sum.elim_inr, legSeries_kSeries, legSeries_C_apply] <;>
    simp [Fin.sum_univ_two, Finset.sum_filter, expSeries_zero_eq_one, kSeries,
      -PiTensorProduct.singleAlgHom_apply]

/-- The comultiplication of the rescaled generators lies in the rescaled lattice of the square. -/
theorem legsComul_X_smul_symbol_mem (s : I ⊕ I ⊕ I) :
    h.legsComul (Finset.univ : Finset (Fin 2)) ((X : PowerSeries k) •
      FormalQuantumGroup.mk D.a d (C (FreeAlgebra.ι k s))) ∈ rescaledLattice D d w h 2 := by
  have hone := h.one_mem_defectLattice
  have hK : ∀ (i : I) (c : k),
      FormalQuantumGroup.mk D.a d (expSeries (k := k) (c • freeH i)) ∈ h.defectLattice := fun i c ↦
    by simpa using h.mk_expSeries_mem_defectLattice {i} (fun _ ↦ c) id
  have hleg : ∀ (l : Fin 2) (x : Free I k), tensorMk D.a d (C (inLeg l x)) =
      tensorLeg D.a d l (FormalQuantumGroup.mk D.a d (C x)) := fun l x ↦ by
    rw [tensorLeg_mk, legSeries_C_apply]
  have hclass : ∀ (l : Fin 2) (x : Free I k), tensorLeg D.a d l (FormalQuantumGroup.mk D.a d
      (C x)) = symClass d D.a l x := fun l x ↦ by
    rw [tensorLeg_mk, tensorMk_legSeries_C]
  have hexp : ∀ (l : Fin 2) (i : I) (x : Free I k), expClass d D.a l i x =
      tensorLeg D.a d l (FormalQuantumGroup.mk D.a d (kSeries d i x)) := fun l i x ↦ by
    rw [tensorLeg_mk, legSeries_kSeries]
  rw [map_smul, legsComul_mk, ← comul_eq_legsComulSymbol, HAdic.extend_apply_C]
  rcases s with i | i | i
  · rw [show FreeAlgebra.ι k (Sum.inl i) = freeH i from rfl, comul_freeH, map_add, map_add,
      hleg, hleg, smul_add,
      ← map_smul (tensorLeg D.a d (0 : Fin 2)), ← map_smul (tensorLeg D.a d (1 : Fin 2))]
    have h₀ := h.pair_mem_rescaledLattice (h.X_smul_H_mem_defectLattice i) hone
    have h₁ := h.pair_mem_rescaledLattice hone (h.X_smul_H_mem_defectLattice i)
    rw [map_one, mul_one] at h₀
    rw [map_one, one_mul] at h₁
    exact add_mem h₀ h₁
  · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inl i)) = freeE i from rfl,
      tensorMk_comul_E, ← hclass, ← hclass, hexp,
      smul_add, ← mul_smul_comm,
      ← map_smul (tensorLeg D.a d (0 : Fin 2)), ← map_smul (tensorLeg D.a d (1 : Fin 2))]
    have h₀ := h.pair_mem_rescaledLattice (h.X_smul_E_mem_defectLattice i) hone
    rw [map_one, mul_one] at h₀
    exact add_mem h₀ (h.pair_mem_rescaledLattice (hK i _) (h.X_smul_E_mem_defectLattice i))
  · rw [show FreeAlgebra.ι k (Sum.inr (Sum.inr i)) = freeF i from rfl,
      tensorMk_comul_F, ← hclass, ← hclass, hexp,
      smul_add, ← smul_mul_assoc,
      ← map_smul (tensorLeg D.a d (0 : Fin 2)), ← map_smul (tensorLeg D.a d (1 : Fin 2))]
    have h₁ := h.pair_mem_rescaledLattice hone (h.X_smul_F_mem_defectLattice i)
    rw [map_one, one_mul] at h₁
    refine add_mem (h.pair_mem_rescaledLattice (h.X_smul_F_mem_defectLattice i) ?_) h₁
    simpa [kSeries] using hK i (-half d i)

/-- The comultiplication takes the sums of rescaled monomials into the rescaled lattice of the
square. -/
theorem legsComul_mem_rescaledLattice_two {x : FormalQuantumGroup D.a d}
    (hx : x ∈ h.defectLattice) :
    h.legsComul (Finset.univ : Finset (Fin 2)) x ∈ rescaledLattice D d w h 2 := by
  set Δ := h.legsComul (Finset.univ : Finset (Fin 2))
  have hone : (1 : TensorPower D.a d 2) ∈ rescaledLattice D d w h 2 := by
    simpa using h.pair_mem_rescaledLattice h.one_mem_defectLattice h.one_mem_defectLattice
  let P : Subring (FormalQuantumGroup D.a d) :=
    ((rescaledLattice D d w h 2).toSubalgebra hone
      fun _ _ ↦ h.mul_mem_rescaledLattice_two).toSubring.comap Δ.toRingHom
  have hP : IsRescaledSubring (FormalQuantumGroup.mk D.a d).toRingHom P := by
    have hX : FormalQuantumGroup.mk D.a d (X : PowerSeries (Free I k)) =
        algebraMap (PowerSeries k) _ (X : PowerSeries k) :=
      congrArg (FormalQuantumGroup.mk D.a d) (by simp [scalarSeries])
    refine ⟨fun z ↦ ?_, fun s ↦ ?_, fun v hv ↦ ?_, fun u hu v hv z e ↦ ?_, fun s ↦ ?_⟩
    · rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX]
      exact Algebra.commutes _ z
    · change Δ (algebraMap (PowerSeries k) _ s) ∈ rescaledLattice D d w h 2
      rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ _ hone
    · refine h.mem_rescaledLattice_of_forall_sub fun N ↦ ?_
      obtain ⟨y, hy, z, e⟩ := hv N
      refine ⟨Δ y, hy, Δ z, ?_⟩
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, ← map_pow, ← Algebra.smul_def] at e
      change Δ v - Δ y = _
      rw [← map_sub, e, map_smul]
    · obtain ⟨t, ht, hte⟩ := h.exists_X_smul_eq_commutator_two hu hv
      rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, hX, ← Algebra.smul_def] at e
      change Δ z ∈ rescaledLattice D d w h 2
      rwa [← show t = Δ z from h.tensorPower_X_pow_smul_cancel (m := 1) (by
        rw [pow_one, ← map_smul, ← e, map_sub, map_mul, map_mul]
        exact hte)]
    · change Δ (FormalQuantumGroup.mk D.a d (X * C (FreeAlgebra.ι k s))) ∈
        rescaledLattice D d w h 2
      rw [map_mul (FormalQuantumGroup.mk D.a d), hX, ← Algebra.smul_def]
      exact h.legsComul_X_smul_symbol_mem s
  obtain ⟨c, hc⟩ := h.exists_hasAdicSum_of_mem_defectLattice hx
  exact hP.mem_of_hasAdicSum hc

/-- The comultiplication of `U_√ℏ` takes the core subalgebra into its completed tensor square. -/
theorem rootComul_mem_coreTensorPower {x : RootPower D.a d 1}
    (hx : x ∈ coreTensorPower D d w h 1) : h.rootComul x ∈ coreTensorPower D d w h 2 := by
  refine h.map_mem_coreTensorPower h.rootComul.toLinearMap (fun J ↦ ?_) hx
  obtain ⟨u, hu⟩ := RingCon.mk'_surjective (c := (definingIdeal D.a d).ringCon)
    (pbwMonomial D d w (J 0).1 (J 0).2.1 (J 0).2.2)
  replace hu : FormalQuantumGroup.mk D.a d u = pbwMonomial D d w (J 0).1 (J 0).2.1 (J 0).2.2 := hu
  rw [coreTensorBasis, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
    AlgHom.toLinearMap_apply, map_smul, ← hu, rootComul_rootLeg, comul_eq_legsComulSymbol,
    ← tensorToRoot_tensorMk, ← h.legsComul_mk]
  refine h.X_pow_smul_tensorToRoot_mem_coreTensorPower ?_
  rw [← map_smul, hu]
  refine h.legsComul_mem_rescaledLattice_two (h.mem_defectLattice_iff_tensorLeg_mem.2 ?_)
  rw [map_smul]
  simpa [pbwTensor] using X_pow_smul_pbwTensor_mem h J

end IsStandardData

end Canon.FormalQuantumGroup

end
