import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation
import Mathlib.Algebra.Module.Submodule.Lattice

/-!
# Verma modules

The Verma module of a weight `l` on the half of the quantum group: `F i` is multiplication by
`θ_i`, `K γ` is a twist and `E i` a combination of the two skew derivations. It maps to every
module along every vector of weight `l` killed by all `E i`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}

variable (D q) in
/-- The operator of `E i` on the Verma module. -/
def vermaE (l : I → ℤ) (i : I) : Module.End k (Pos D q) :=
  (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ •
    (((q ^ ((D.d i : ℤ) * l i) : kˣ) : k) •
        ((Pos.twist D q (-single i 1)).toLinearMap ∘ₗ Pos.leftDeriv D q i) -
      ((q ^ (-((D.d i : ℤ) * l i)) : kˣ) : k) • Pos.rightDeriv D q i)

variable (D q) in
/-- The operator of `K γ` on the Verma module. -/
def vermaK (l : I → ℤ) (γ : I →₀ ℤ) : Module.End k (Pos D q) :=
  ((q ^ D.weightPairing l γ : kˣ) : k) • (Pos.twist D q (-γ)).toLinearMap

lemma vermaE_apply (l : I → ℤ) (i : I) (y : Pos D q) :
    vermaE D q l i y = (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ •
      (((q ^ ((D.d i : ℤ) * l i) : kˣ) : k) •
          Pos.twist D q (-single i 1) (Pos.leftDeriv D q i y) -
        ((q ^ (-((D.d i : ℤ) * l i)) : kˣ) : k) • Pos.rightDeriv D q i y) := rfl

lemma vermaK_apply (l : I → ℤ) (γ : I →₀ ℤ) (y : Pos D q) :
    vermaK D q l γ y = ((q ^ D.weightPairing l γ : kˣ) : k) • Pos.twist D q (-γ) y := rfl

open scoped Classical in
lemma vermaE_theta_mul (l : I → ℤ) (i j : I) (y : Pos D q) :
    vermaE D q l i (theta D q j * y) = theta D q j * vermaE D q l i y +
      if i = j then (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ))⁻¹ •
        (vermaK D q l (single i 1) y - vermaK D q l (-single i 1) y) else 0 := by
  rcases eq_or_ne i j with rfl | h
  · simp only [vermaE_apply, vermaK_apply, Pos.leftDeriv_mul, Pos.rightDeriv_mul,
      Pos.leftDeriv_theta, Pos.rightDeriv_theta, if_true, one_mul, map_add, map_mul,
      Pos.twist_twist, neg_neg, neg_add_cancel, Pos.twist_zero, map_neg, D.weightPairing_single]
    simp only [mul_smul_comm, mul_sub]
    module
  · simp only [vermaE_apply, Pos.leftDeriv_mul, Pos.rightDeriv_mul, Pos.leftDeriv_theta,
      Pos.rightDeriv_theta, if_neg h, if_neg h.symm, zero_mul, zero_add, add_zero,
      map_mul, Pos.twist_twist, neg_add_cancel, Pos.twist_zero, mul_smul_comm, mul_sub]

lemma vermaK_theta_mul (l : I → ℤ) (γ : I →₀ ℤ) (j : I) (y : Pos D q) :
    vermaK D q l γ (theta D q j * y) =
      ((q ^ (-((D.d j : ℤ) * D.rootLattice.coroot j γ)) : kˣ) : k) •
        (theta D q j * vermaK D q l γ y) := by
  simp [vermaK_apply, rootLattice_exponent, smul_smul, mul_comm]

variable (D q) in
/-- The left multiplication by a generator. -/
abbrev vermaF (j : I) : Module.End k (Pos D q) := LinearMap.mulLeft k (theta D q j)

lemma quantumSerre_vermaE (l : I → ℤ) {i j : I} (h : i ≠ j) :
    D.quantumSerre q (vermaE D q l) i j = 0 := by
  classical
  set S := D.quantumSerre q (vermaE D q l) i j with hS
  have hone : S 1 = 0 := by
    have h1 : ∀ m, vermaE D q l m 1 = 0 := fun m => by simp [vermaE_apply]
    simp only [hS, CartanDatum.quantumSerre, LinearMap.sum_apply, LinearMap.smul_apply,
      Module.End.mul_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rcases s with _ | s
    · simp [h1]
    · rw [pow_succ (vermaE D q l i), Module.End.mul_apply, h1]
      simp
  have hcomm : ∀ m, vermaF D q m * S = S * vermaF D q m := fun m =>
    D.rootLattice.quantumSerre_commute q (e := vermaF D q) (f := vermaE D q l)
      (κ := fun γ => vermaK D q l (-γ))
      (c := fun m => (((q ^ D.d m : kˣ) : k) - ((q ^ D.d m : kˣ)⁻¹ : kˣ))⁻¹)
      (fun γ j => LinearMap.ext fun x => by
        simp [Module.End.mul_apply, vermaE_apply, vermaK_apply, rootLattice_exponent,
          Pos.twist_leftDeriv, Pos.twist_rightDeriv, Pos.twist_twist, smul_smul, add_comm,
          smul_sub]
        match_scalars <;> field_simp)
      (fun m => LinearMap.ext fun x => by
        simp [Module.End.mul_apply, vermaE_theta_mul, CartanDatum.rootLattice]
        module)
      (fun m m' hm => LinearMap.ext fun x => by
        simp [Module.End.mul_apply, vermaE_theta_mul, Ne.symm hm]) h m
  refine LinearMap.ext fun x => ?_
  suffices H : ∀ y, S y = 0 → S (x * y) = 0 by simpa using H 1 hone
  induction x using Pos.induction with
  | algebraMap r => intro y hy; simp [← Algebra.smul_def, hy]
  | theta m =>
    intro y hy
    have := LinearMap.congr_fun (hcomm m) y
    simpa [hy] using this.symm
  | mul a b ha hb => intro y hy; rw [mul_assoc]; exact ha _ (hb _ hy)
  | add a b ha hb => intro y hy; simp [add_mul, ha _ hy, hb _ hy]

variable (D q) in
/-- The representation of the quantum group on the Verma module of weight `l`. -/
def vermaRep (l : I → ℤ) : QuantumGroup D.rootLattice q →ₐ[k] Module.End k (Pos D q) :=
  lift (vermaE D q l) (vermaF D q) (vermaK D q l) fun a b h => by
    classical
    cases h with
    | serre_E i j hij => exact quantumSerre_vermaE l hij
    | serre_F i j hij =>
      exact (D.map_quantumSerre q (Algebra.lmul k (Pos D q)) (theta D q) i j).symm.trans
        (by rw [quantumSerre_theta q hij, map_zero])
    | K_zero => exact LinearMap.ext fun x => by simp [vermaK_apply]
    | K_add γ δ =>
      exact LinearMap.ext fun x => by
        simp [Module.End.mul_apply, vermaK_apply, Pos.twist_twist, smul_smul, zpow_add,
          add_comm (-γ), mul_comm]
    | K_mul_E γ i =>
      exact LinearMap.ext fun x => by
        simp [Module.End.mul_apply, vermaE_apply, vermaK_apply, rootLattice_exponent,
          Pos.twist_leftDeriv, Pos.twist_rightDeriv, Pos.twist_twist, smul_smul, add_comm,
          smul_sub]
        match_scalars <;> field_simp
    | K_mul_F γ i => exact LinearMap.ext fun x => vermaK_theta_mul l γ i x
    | E_mul_F_self i =>
      refine LinearMap.ext fun x => ?_
      simp [Module.End.mul_apply, vermaE_theta_mul, CartanDatum.rootLattice]
    | E_mul_F_ne i j hij =>
      exact LinearMap.ext fun x => by simp [Module.End.mul_apply, vermaE_theta_mul, hij]

variable (D q) in
/-- The Verma module of weight `l`, on the space of the half of the quantum group. -/
def Verma (_l : I → ℤ) : Type _ := Pos D q

namespace Verma

variable {l : I → ℤ}

instance : AddCommGroup (Verma D q l) := inferInstanceAs (AddCommGroup (Pos D q))

instance : Module k (Verma D q l) := inferInstanceAs (Module k (Pos D q))

variable (D q l) in
/-- The half, seen as the Verma module. -/
def mk : Pos D q ≃ₗ[k] Verma D q l := LinearEquiv.refl k (Pos D q)

instance : Module (QuantumGroup D.rootLattice q) (Verma D q l) :=
  Module.compHom (Pos D q) (vermaRep D q l).toRingHom

lemma smul_mk (u : QuantumGroup D.rootLattice q) (y : Pos D q) :
    u • mk D q l y = mk D q l (vermaRep D q l u y) := rfl

instance : IsScalarTower k (QuantumGroup D.rootLattice q) (Verma D q l) :=
  ⟨fun c u v => LinearMap.congr_fun (map_smul (vermaRep D q l) c u) v⟩

lemma F_smul (i : I) (y : Pos D q) :
    (F i : QuantumGroup D.rootLattice q) • mk D q l y = mk D q l (theta D q i * y) := by
  simp [smul_mk, vermaRep]

lemma E_smul (i : I) (y : Pos D q) :
    (E i : QuantumGroup D.rootLattice q) • mk D q l y = mk D q l (vermaE D q l i y) := by
  simp [smul_mk, vermaRep]

lemma K_smul (γ : I →₀ ℤ) (y : Pos D q) :
    (K γ : QuantumGroup D.rootLattice q) • mk D q l y = mk D q l (vermaK D q l γ y) := by
  simp [smul_mk, vermaRep]

lemma negHom_smul (x y : Pos D q) :
    negHom D q x • mk D q l y = mk D q l (x * y) := by
  induction x using Pos.induction generalizing y with
  | algebraMap r => simp [← Algebra.smul_def, algebraMap_smul]
  | theta i => rw [negHom_theta, F_smul]
  | mul a b ha hb => rw [map_mul, mul_smul, hb, ha, mul_assoc]
  | add a b ha hb => rw [map_add, add_smul, ha, hb, add_mul, map_add]

/-- The part of degree `ν` has weight `l - ν`. -/
lemma mk_mem_weightSpace {ν : I →₀ ℤ} {y : Pos D q} (hy : y ∈ Pos.degreePart D q ν) :
    mk D q l y ∈ weightSpace D q (Verma D q l) (l - D.weightLattice.rootHom ν) := by
  rw [mem_weightSpace_iff]
  intro i
  rw [K_smul, vermaK_apply, Pos.twist_of_mem hy, map_smul, map_smul, smul_smul, ← Units.val_mul,
    ← zpow_add]
  congr 3
  rw [D.weightPairing_single, map_neg, LinearMap.neg_apply, D.form_single_one_left,
    Pi.sub_apply, CartanDatum.weightLattice_rootHom_apply]
  ring

lemma mk_one_mem_weightSpace :
    mk D q l 1 ∈ weightSpace D q (Verma D q l) l := by
  simpa using mk_mem_weightSpace (l := l) (Pos.one_mem_degreePart (D := D) (q := q))

lemma mem_iSup_image (x : Verma D q l) :
    x ∈ ⨆ ν, (Pos.degreePart D q ν).map (mk D q l).toLinearMap := by
  rw [← Submodule.map_iSup, Pos.iSup_degreePart]
  exact ⟨(mk D q l).symm x, trivial, (mk D q l).apply_symm_apply x⟩

lemma E_smul_mk_one (i : I) :
    (E i : QuantumGroup D.rootLattice q) • mk D q l 1 = 0 := by
  simp [E_smul, vermaE_apply]

variable {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

/-- The homomorphism that sends `1` to a given vector of weight `l` killed by all `E i`. -/
def desc {v : V} (hv : v ∈ weightSpace D q V l)
    (hE : ∀ i, (E i : QuantumGroup D.rootLattice q) • v = 0) :
    Verma D q l →ₗ[QuantumGroup D.rootLattice q] V where
  toFun y := negHom D q ((mk D q l).symm y) • v
  map_add' x y := by simp [add_smul]
  map_smul' u x := by
    obtain ⟨y, rfl⟩ := (mk D q l).surjective x
    simp only [smul_mk, LinearEquiv.symm_apply_apply, RingHom.id_apply]
    have hu : u ∈ Algebra.adjoin k
        (Set.range (E (R := D.rootLattice) (q := q)) ∪ Set.range F ∪ Set.range K) := by
      rw [adjoin_generators]; trivial
    induction hu using Algebra.adjoin_induction generalizing y with
    | algebraMap r => simp [algebraMap_smul]
    | add a b _ _ ha hb => simp [add_smul, ha, hb]
    | mul a b _ _ ha hb => rw [map_mul, Module.End.mul_apply, ha, hb, mul_smul]
    | mem u hu =>
      rcases hu with (⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨γ, rfl⟩
      · rw [smul_smul, E_mul_negHom, add_smul, mul_smul, hE, smul_zero, zero_add, vermaRep,
          lift_E, vermaE_apply, smul_assoc, sub_smul, mul_smul, mul_smul, smul_smul
            (K (single i 1)), K_mul_negHom, mul_smul, K_smul_of_mem_weightSpace hv,
          K_smul_of_mem_weightSpace hv, smul_algebra_smul, smul_algebra_smul, map_smul, map_sub,
          map_smul, map_smul, smul_assoc, sub_smul, smul_assoc, smul_assoc, map_neg,
          D.weightPairing_single, one_mul]
      · simp [vermaRep, mul_smul]
      · rw [smul_smul, K_mul_negHom, mul_smul, K_smul_of_mem_weightSpace hv, smul_algebra_smul,
          vermaRep, lift_K, vermaK_apply, map_smul, smul_assoc]

lemma desc_mk {v : V} (hv : v ∈ weightSpace D q V l)
    (hE : ∀ i, (E i : QuantumGroup D.rootLattice q) • v = 0) (y : Pos D q) :
    desc hv hE (mk D q l y) = negHom D q y • v := rfl

end Verma

end Canon.QuantumGroup

end
