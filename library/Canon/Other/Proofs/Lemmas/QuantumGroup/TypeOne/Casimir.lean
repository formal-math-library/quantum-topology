import Canon.Other.Proofs.Lemmas.QuantumGroup.HalfAlgebra.Pairing
import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Commutation
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-!
# The quantum Casimir operator

On a module in which every vector is killed by the elements of `U⁺` of all but finitely many
degrees, the sum over the degrees `ν` of the canonical elements `∑ y_b ⊗ x_b`, scaled and followed
by `K (-ν)`, defines an operator that commutes with every `E i` and `F i` up to a power of `q`
and fixes the vectors killed by all `E i`.
-/

noncomputable section

open Finsupp

namespace Canon.QuantumGroup

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V]

variable (D q) in
/-- The scalar of degree `ν` in the Casimir operator. -/
def casimirCoeff (ν : I →₀ ℤ) : k :=
  ν.prod fun i n => (-(((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)) *
    ((q ^ (-(2 * (D.d i : ℤ))) : kˣ) : k)) ^ n

variable (D q) in
/-- The bilinear map `(y, x) ↦ y⁻ x⁺` into the quantum group. -/
def halvesMul : Pos D q →ₗ[k] Pos D q →ₗ[k] QuantumGroup D.rootLattice q :=
  (LinearMap.mul k (QuantumGroup D.rootLattice q)).compl₁₂ (negHom D q).toLinearMap
    (posHom D q).toLinearMap

/-- The bilinear map `(y, x) ↦ y⁻ x⁺ v`. -/
def halvesSMul (v : V) : Pos D q →ₗ[k] Pos D q →ₗ[k] V :=
  LinearMap.mk₂ k (fun y x => negHom D q y • posHom D q x • v)
    (fun y y' x => by simp [add_smul]) (fun c y x => by simp [smul_assoc])
    (fun y x x' => by simp [add_smul, smul_add]) (fun c y x => by simp [smul_assoc,
      smul_algebra_smul])

@[simp] lemma halvesSMul_apply (v : V) (y x : Pos D q) :
    halvesSMul v y x = negHom D q y • posHom D q x • v := rfl

/-- Every vector is killed by the elements of `U⁺` of all but finitely many degrees. -/
def IsPositivelyBounded (D : CartanDatum I) (q : kˣ) (V : Type*) [AddCommGroup V]
    [Module (QuantumGroup D.rootLattice q) V] : Prop :=
  ∀ v : V, {ν : I →₀ ℤ | ∃ x ∈ Pos.degreePart D q ν, posHom D q x • v ≠ 0}.Finite

lemma casimirCoeff_add_single (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (ν : I →₀ ℤ) (i : I) :
    casimirCoeff D q (ν + single i 1) = casimirCoeff D q ν *
      (-(((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)) *
        ((q ^ (-(2 * (D.d i : ℤ))) : kˣ) : k)) := by
  classical
  have hne : ∀ j : I, -(((q ^ D.d j : kˣ) : k) - ((q ^ D.d j : kˣ)⁻¹ : kˣ)) *
      ((q ^ (-(2 * (D.d j : ℤ))) : kˣ) : k) ≠ 0 :=
    fun j => mul_ne_zero (neg_ne_zero.2 (qi_sub_inv_ne_zero D hq j)) (Units.ne_zero _)
  rw [casimirCoeff, Finsupp.prod_add_index (fun j _ => zpow_zero _)
    (fun j _ m n => zpow_add₀ (hne j) m n), Finsupp.prod_single_index (zpow_zero _), zpow_one]
  rfl

omit [Module k V] [Module (QuantumGroup D.rootLattice q) V]
  [IsScalarTower k (QuantumGroup D.rootLattice q) V] in
/-- A family and its shift have the same sum. -/
private lemma finsum_shift (g : (I →₀ ℤ) → V) (γ : I →₀ ℤ) : ∑ᶠ ν, g (ν - γ) = ∑ᶠ ν, g ν :=
  finsum_comp_equiv (Equiv.subRight γ) (f := g)

variable (D q) in
/-- The term of degree `ν` of the Casimir element. -/
def casimirTerm (ν : I →₀ ℤ) : QuantumGroup D.rootLattice q :=
  casimirCoeff D q ν • (Pos.canonicalSum D q ν (halvesMul D q) * K (-ν))

lemma casimirTerm_smul {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ) (ν : I →₀ ℤ) :
    casimirTerm D q ν • v =
      (casimirCoeff D q ν * ((q ^ (-D.weightPairing μ ν) : kˣ) : k)) •
        Pos.canonicalSum D q ν (halvesSMul (D := D) (q := q) v) := by
  rw [casimirTerm, smul_assoc, mul_smul, K_smul_of_mem_weightSpace hv, smul_algebra_smul,
    smul_smul, map_neg, Pos.canonicalSum, Pos.canonicalSum, Finset.sum_smul]
  congr 1
  exact Finset.sum_congr rfl fun b _ => by simp [halvesMul, mul_smul]

lemma casimirTerm_smul_eq_zero {ν : I →₀ ℤ} {v : V}
    (h : ∀ x ∈ Pos.degreePart D q ν, posHom D q x • v = 0) : casimirTerm D q ν • v = 0 := by
  rw [casimirTerm, smul_assoc, Pos.canonicalSum, Finset.sum_mul, Finset.sum_smul,
    Finset.sum_eq_zero, smul_zero]
  intro b _
  have hK : ∃ c : k, posHom D q (Pos.dualVec D q ν b : Pos D q) * K (-ν) =
      c • (K (-ν) * posHom D q (Pos.dualVec D q ν b : Pos D q)) := by
    refine ⟨((q ^ D.form ν ν : kˣ) : k), ?_⟩
    rw [K_mul_posHom, Pos.twist_of_mem (Pos.dualVec D q ν b).2, map_smul, smul_mul_assoc,
      smul_smul, ← Units.val_mul, ← zpow_add, map_neg, LinearMap.neg_apply, add_neg_cancel,
      zpow_zero, Units.val_one, one_smul]
  obtain ⟨c, hc⟩ := hK
  simp only [halvesMul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, LinearMap.mul_apply']
  rw [mul_assoc, hc, mul_smul, smul_assoc, mul_smul, h _ (Pos.dualVec D q ν b).2, smul_zero,
    smul_zero, smul_zero]

lemma finite_support_casimirTerm (hb : IsPositivelyBounded D q V) (v : V) :
    (Function.support fun ν => casimirTerm D q ν • v).Finite := by
  refine (hb v).subset fun ν hν => ?_
  simp only [Set.mem_ofPred_eq]
  by_contra! h
  exact hν (casimirTerm_smul_eq_zero h)

/-- The Casimir operator. -/
def casimir (hb : IsPositivelyBounded D q V) : Module.End k V where
  toFun v := ∑ᶠ ν, casimirTerm D q ν • v
  map_add' v w := by
    simp only [smul_add]
    exact finsum_add_distrib (finite_support_casimirTerm hb v)
      (finite_support_casimirTerm hb w)
  map_smul' c v := by
    simp only [smul_algebra_smul, RingHom.id_apply]
    exact (smul_finsum' c (finite_support_casimirTerm hb v)).symm

lemma casimir_apply (hb : IsPositivelyBounded D q V) (v : V) :
    casimir hb v = ∑ᶠ ν, casimirTerm D q ν • v := rfl

/-- The Casimir operator commutes with homomorphisms. -/
lemma map_casimir {W : Type*} [AddCommGroup W] [Module k W]
    [Module (QuantumGroup D.rootLattice q) W] [IsScalarTower k (QuantumGroup D.rootLattice q) W]
    (hb : IsPositivelyBounded D q V) (hb' : IsPositivelyBounded D q W)
    (φ : V →ₗ[QuantumGroup D.rootLattice q] W) (v : V) :
    φ (casimir hb v) = casimir hb' (φ v) := by
  rw [casimir_apply, casimir_apply]
  refine (φ.toAddMonoidHom.map_finsum (finite_support_casimirTerm hb v)).trans ?_
  exact finsum_congr fun ν => map_smul φ _ v

lemma casimir_mem_weightSpace (hb : IsPositivelyBounded D q V) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D q V μ) : casimir hb v ∈ weightSpace D q V μ := by
  refine finsum_induction (fun w => w ∈ weightSpace D q V μ) (zero_mem _)
    (fun _ _ => add_mem) fun ν => ?_
  rw [casimirTerm_smul hv]
  refine Submodule.smul_mem _ _ (sum_mem fun b _ => ?_)
  have h := negHom_smul_mem_weightSpace
    (posHom_smul_mem_weightSpace hv (Pos.dualVec D q ν b).2) (Pos.partBasis D q ν b).2
  simpa using h

/-- The Casimir operator fixes every weight vector killed by all `E i`. -/
lemma casimir_eq_self (hb : IsPositivelyBounded D q V) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D q V μ)
    (hE : ∀ i, (E i : QuantumGroup D.rootLattice q) • v = 0) : casimir hb v = v := by
  rw [casimir_apply, finsum_eq_single _ (0 : I →₀ ℤ)]
  · rw [casimirTerm_smul hv, Pos.canonicalSum_zero_degree]
    simp [casimirCoeff]
  · intro ν hν
    refine casimirTerm_smul_eq_zero fun x hx => ?_
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨w, rfl, rfl⟩ := hx
      rcases List.eq_nil_or_concat w with rfl | ⟨w, i, rfl⟩
      · simp at hν
      · simp [mul_smul, hE]
    | zero => simp
    | add a b _ _ ha hb => simp [add_smul, ha, hb]
    | smul c a _ ha => simp [smul_assoc, ha]

lemma casimirTerm_smul_F (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D q V μ) (i : I) (η : I →₀ ℤ)
    (h : (Pos.IsNondegenerateAt D q η ∧ Pos.IsNondegenerateAt D q (η + single i 1)) ∨
      ((∀ x ∈ Pos.degreePart D q η, posHom D q x • v = 0) ∧
        ∀ x ∈ Pos.degreePart D q (η + single i 1), posHom D q x • v = 0 ∧
          posHom D q x • (F i : QuantumGroup D.rootLattice q) • v = 0)) :
    casimirTerm D q (η + single i 1) • (F i : QuantumGroup D.rootLattice q) • v =
      (casimirCoeff D q (η + single i 1) * ((q ^ (D.form (single i 1) (η + single i 1) -
            D.weightPairing μ (η + single i 1)) : kˣ) : k)) •
          Pos.canonicalSum D q (η + single i 1)
            (halvesSMul (D := D) (q := q) v ∘ₗ LinearMap.mulRight k (theta D q i)) -
        (casimirCoeff D q η * ((q ^ (D.form (single i 1) η -
            D.weightPairing μ η) : kˣ) : k)) •
          Pos.canonicalSum D q η
            (halvesSMul (D := D) (q := q) v ∘ₗ LinearMap.mulRight k (theta D q i)) +
        ((q ^ (-(2 * ((D.d i : ℤ) * μ i))) : kˣ) : k) •
          (F i : QuantumGroup D.rootLattice q) • casimirTerm D q η • v := by
  rcases h with ⟨hη, hη'⟩ | ⟨h0, h1⟩
  swap
  · simp [casimirTerm_smul_eq_zero fun x hx => (h1 x hx).2, casimirTerm_smul_eq_zero h0,
      Pos.canonicalSum, h0 _ (Pos.dualVec D q η _).2,
      (h1 _ (Pos.dualVec D q (η + single i 1) _).2).1]
  set t := (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)) with ht
  have ht0 : t ≠ 0 := qi_sub_inv_ne_zero D hq i
  set R := halvesSMul (D := D) (q := q) v ∘ₗ LinearMap.mulRight k (theta D q i)
  set C := Pos.canonicalSum D q η (halvesSMul (D := D) (q := q) v)
  have hsum : Pos.canonicalSum D q (η + single i 1)
      (halvesSMul (D := D) (q := q) ((F i : QuantumGroup D.rootLattice q) • v)) =
      Pos.canonicalSum D q (η + single i 1) R -
        (t⁻¹ * ((q ^ (-(D.weightPairing μ (single i 1) + D.form (single i 1) η)) : kˣ) : k)) •
            ((F i : QuantumGroup D.rootLattice q) • C) +
        (t⁻¹ * ((q ^ D.weightPairing μ (single i 1) : kˣ) : k)) •
            Pos.canonicalSum D q η R := by
    have hterm : ∀ (y : Pos D q), ∀ x ∈ Pos.degreePart D q (η + single i 1),
        halvesSMul (D := D) (q := q) ((F i : QuantumGroup D.rootLattice q) • v) y x =
        R y x - (t⁻¹ * ((q ^ (-(D.weightPairing μ (single i 1) + D.form (single i 1) η)) :
            kˣ) : k)) •
            (halvesSMul (D := D) (q := q) v).compl₂ (Pos.leftDeriv D q i) y x +
          (t⁻¹ * ((q ^ D.weightPairing μ (single i 1) : kˣ) : k)) •
            (halvesSMul (D := D) (q := q) v).compl₂ (Pos.rightDeriv D q i) y x := by
      intro y x hx
      have hd := Pos.leftDeriv_mem hx i
      rw [add_sub_cancel_right] at hd
      have e := congrArg (fun u : QuantumGroup D.rootLattice q => u • v) (F_mul_posHom i x)
      simp only [add_smul, mul_smul, smul_assoc, sub_smul] at e
      rw [K_smul_of_mem_weightSpace (posHom_smul_mem_weightSpace hv hd),
        K_smul_of_mem_weightSpace hv, smul_algebra_smul, eq_comm, ← eq_sub_iff_add_eq] at e
      simp only [R, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mulRight_apply,
        halvesSMul_apply, map_mul, negHom_theta, mul_smul, e]
      rw [map_neg (D.weightPairing _), D.weightPairing_single, D.weightPairing_single]
      simp only [Pi.add_apply, CartanDatum.weightLattice_rootHom_apply, one_mul, mul_add]
      rw [D.form_single_one_left]
      simp only [smul_sub, smul_algebra_smul, smul_smul, ← ht]
      abel
    simp only [Pos.canonicalSum]
    rw [Finset.sum_congr rfl fun b _ => hterm _ _ (Pos.dualVec D q _ b).2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    · congr 1
      congr 1
      refine (Pos.canonicalSum_map_right (η := η) (M := LinearMap.mulLeft k (theta D q i))
        (fun x hx => by simpa using Pos.leftDeriv_mem hx i)
        (fun x hx => by
          simpa [add_comm] using Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) hx)
        hη' hη (fun x y => (Pos.pairing_theta_mul i y x).symm) _).trans ?_
      simp [C, Pos.canonicalSum, Finset.smul_sum, mul_smul]
    · congr 1
      exact Pos.canonicalSum_map_right (η := η) (M := LinearMap.mulRight k (theta D q i))
        (fun x hx => by simpa using Pos.rightDeriv_mem hx i)
        (fun x hx => by
          simpa using Pos.mul_mem_degreePart hx (Pos.theta_mem_degreePart i))
        hη' hη (fun x y => (Pos.pairing_mul_theta i y x).symm) _
  rw [casimirTerm_smul (F_smul_mem_weightSpace hv i), casimirTerm_smul hv, hsum,
    casimirCoeff_add_single hq, ← ht, smul_algebra_smul]
  have hroot : D.weightPairing (μ - D.weightLattice.root i) (η + single i 1) =
      D.weightPairing μ (η + single i 1) - D.form (single i 1) (η + single i 1) := by
    rw [show D.weightLattice.root i = D.weightLattice.rootHom (single i 1) by simp,
      D.form_comm, ← CartanDatum.weightPairing_rootHom]
    simp [CartanDatum.weightPairing, Finsupp.linearCombination_apply, ← Finsupp.sum_sub, mul_sub]
  rw [hroot, map_add, map_add, D.form_single, D.weightPairing_single, CartanDatum.dot_self]
  simp only [smul_add, smul_smul, one_mul, Units.val_zpow_eq_zpow_val, sub_eq_add_neg,
    neg_add_rev, zpow_add₀ q.ne_zero, zpow_neg, mul_comm (2 : ℤ), mul_assoc]
  generalize (F i : QuantumGroup D.rootLattice q) • C = FC
  match_scalars <;> field_simp
  ring_nf
  simp only [← zpow_natCast, ← zpow_mul, mul_assoc]
  ring_nf

lemma E_smul_casimirTerm (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hN : ∀ η, Pos.IsNondegenerateAt D q η) {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ)
        (i : I)
    (η : I →₀ ℤ) :
    (E i : QuantumGroup D.rootLattice q) • casimirTerm D q (η + single i 1) • v =
      (casimirCoeff D q (η + single i 1) *
            ((q ^ (-D.weightPairing μ (η + single i 1)) : kˣ) : k)) •
          Pos.canonicalSum D q (η + single i 1)
            ((halvesSMul (D := D) (q := q) v).compl₂ (LinearMap.mulLeft k (theta D q i))) -
        (casimirCoeff D q η *
            ((q ^ (-D.weightPairing μ η) : kˣ) : k)) •
          Pos.canonicalSum D q η
            ((halvesSMul (D := D) (q := q) v).compl₂ (LinearMap.mulLeft k (theta D q i))) +
        ((q ^ (-(2 * ((D.d i : ℤ) * μ i + 2 * D.d i))) : kˣ) : k) •
          casimirTerm D q η • (E i : QuantumGroup D.rootLattice q) • v := by
  set t := (((q ^ D.d i : kˣ) : k) - ((q ^ D.d i : kˣ)⁻¹ : kˣ)) with ht
  have ht0 : t ≠ 0 := qi_sub_inv_ne_zero D hq i
  set L := (halvesSMul (D := D) (q := q) v).compl₂ (LinearMap.mulLeft k (theta D q i))
  set C := Pos.canonicalSum D q η
    (halvesSMul (D := D) (q := q) ((E i : QuantumGroup D.rootLattice q) • v))
  have hsum : (E i : QuantumGroup D.rootLattice q) • Pos.canonicalSum D q (η + single i 1)
      (halvesSMul (D := D) (q := q) v) =
      Pos.canonicalSum D q (η + single i 1) L +
        (t⁻¹ * ((q ^ (D.weightPairing μ (single i 1) + 2 * D.d i) : kˣ) : k)) •
            Pos.canonicalSum D q η L -
        (t⁻¹ * ((q ^ (-(D.weightPairing μ (single i 1) + D.form (single i 1) (η + single i 1))) :
            kˣ) : k)) • C := by
    have hterm : ∀ y ∈ Pos.degreePart D q (η + single i 1),
        ∀ x ∈ Pos.degreePart D q (η + single i 1),
        (E i : QuantumGroup D.rootLattice q) • halvesSMul (D := D) (q := q) v y x =
        L y x + (t⁻¹ * ((q ^ (D.weightPairing μ (single i 1) + 2 * D.d i) : kˣ) : k)) •
            (halvesSMul (D := D) (q := q) v ∘ₗ Pos.leftDeriv D q i) y x -
          (t⁻¹ * ((q ^ (-(D.weightPairing μ (single i 1) +
            D.form (single i 1) (η + single i 1))) : kˣ) : k)) •
            (halvesSMul (D := D) (q := q) v ∘ₗ Pos.rightDeriv D q i) y x := by
      intro y hy x hx
      have hd := Pos.leftDeriv_mem hy i
      rw [add_sub_cancel_right] at hd
      have hxv := posHom_smul_mem_weightSpace hv hx
      simp only [L, LinearMap.comp_apply, LinearMap.compl₂_apply, LinearMap.mulLeft_apply,
        halvesSMul_apply, map_mul, posHom_theta, mul_smul]
      rw [smul_smul (E i : QuantumGroup D.rootLattice q), E_mul_negHom, ← ht]
      simp only [add_smul, mul_smul, smul_assoc, sub_smul]
      rw [K_smul_of_mem_weightSpace (negHom_smul_mem_weightSpace hxv hd),
        K_smul_of_mem_weightSpace hxv, smul_algebra_smul, map_neg (D.weightPairing _),
        D.weightPairing_single, D.weightPairing_single, D.weightPairing_single,
        D.form_single_one_left]
      simp only [Pi.add_apply, Pi.sub_apply, CartanDatum.weightLattice_rootHom_apply, one_mul,
        map_add, D.rootLattice_coroot_single, D.a_self, mul_add, mul_sub, smul_sub, smul_smul]
      rw [show (2 : ℤ) * D.d i = D.d i * 2 from mul_comm _ _]
      abel_nf
    simp only [Pos.canonicalSum, Finset.smul_sum]
    rw [Finset.sum_congr rfl fun b _ => hterm _ (Pos.partBasis D q _ b).2 _
      (Pos.dualVec D q _ b).2]
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum]
    congr 1
    · congr 1
      congr 1
      exact Pos.canonicalSum_map_left (η := η) (M := LinearMap.mulLeft k (theta D q i))
        (fun x hx => by simpa using Pos.leftDeriv_mem hx i)
        (fun x hx => by
          simpa [add_comm] using Pos.mul_mem_degreePart (Pos.theta_mem_degreePart i) hx)
        (hN _) (hN _) (fun x y => (Pos.pairing_theta_mul_right x y i).symm) _
    · congr 1
      refine (Pos.canonicalSum_map_left (η := η)
        (M := LinearMap.mulRight k (theta D q i))
        (fun x hx => by simpa using Pos.rightDeriv_mem hx i)
        (fun x hx => by
          simpa using Pos.mul_mem_degreePart hx (Pos.theta_mem_degreePart i))
        (hN _) (hN _) (fun x y => (Pos.pairing_mul_theta_right x y i).symm) _).trans ?_
      simp [C, Pos.canonicalSum, mul_smul]
  rw [casimirTerm_smul hv, casimirTerm_smul (E_smul_mem_weightSpace hv i),
    smul_algebra_smul, hsum, casimirCoeff_add_single hq, ← ht]
  have hroot : D.weightPairing (μ + D.weightLattice.root i) η =
      D.weightPairing μ η + D.form (single i 1) η := by
    rw [show D.weightLattice.root i = D.weightLattice.rootHom (single i 1) by simp,
      D.form_comm, ← CartanDatum.weightPairing_rootHom]
    simp [CartanDatum.weightPairing, Finsupp.linearCombination_apply, ← Finsupp.sum_add, mul_add]
  rw [hroot, map_add, map_add, D.form_single, D.weightPairing_single, CartanDatum.dot_self]
  simp only [smul_add, smul_smul, one_mul, Units.val_zpow_eq_zpow_val, sub_eq_add_neg,
    neg_add_rev, zpow_add₀ q.ne_zero, zpow_neg, mul_comm (2 : ℤ), mul_assoc]
  match_scalars <;> field_simp
  ring_nf
  simp only [← zpow_natCast, ← zpow_mul, zpow_add₀ q.ne_zero, mul_assoc]
  ring_nf

omit [IsScalarTower k (QuantumGroup D.rootLattice q) V] in
lemma finite_support_halves (hb : IsPositivelyBounded D q V) (v : V) (c : (I →₀ ℤ) → k)
    (B : (I →₀ ℤ) → Pos D q →ₗ[k] Pos D q →ₗ[k] V)
    (hB : ∀ (ν : I →₀ ℤ) (y x : Pos D q), x ∈ Pos.degreePart D q ν →
      posHom D q x • v = 0 → B ν y x = 0) :
    (Function.support fun ν => c ν • Pos.canonicalSum D q ν (B ν)).Finite := by
  refine (hb v).subset fun ν hν => ?_
  simp only [Set.mem_ofPred_eq]
  by_contra! h
  exact hν (by
    show c ν • Pos.canonicalSum D q ν (B ν) = 0
    unfold Pos.canonicalSum
    rw [Finset.sum_eq_zero fun b _ =>
      hB ν _ _ (Pos.dualVec D q ν b).2 (h _ (Pos.dualVec D q ν b).2)]
    simp)

/-- The Casimir operator after `F i`, on a vector of weight `μ`. -/
theorem casimir_F (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hb : IsPositivelyBounded D q V)
    {μ : I → ℤ} {v : V} (hv : v ∈ weightSpace D q V μ) (i : I)
    (h' : ∀ η, (Pos.IsNondegenerateAt D q η ∧ Pos.IsNondegenerateAt D q (η + single i 1)) ∨
      ((∀ x ∈ Pos.degreePart D q η, posHom D q x • v = 0) ∧
        ∀ x ∈ Pos.degreePart D q (η + single i 1), posHom D q x • v = 0 ∧
          posHom D q x • (F i : QuantumGroup D.rootLattice q) • v = 0)) :
    casimir hb ((F i : QuantumGroup D.rootLattice q) • v) =
      ((q ^ (-(2 * ((D.d i : ℤ) * μ i))) : kˣ) : k) •
        (F i : QuantumGroup D.rootLattice q) • casimir hb v := by
  classical
  let f : (I →₀ ℤ) → V := fun ν =>
    (casimirCoeff D q ν * ((q ^ (D.form (single i 1) ν - D.weightPairing μ ν) : kˣ) : k)) •
      Pos.canonicalSum D q ν
        (halvesSMul (D := D) (q := q) v ∘ₗ LinearMap.mulRight k (theta D q i))
  let g : (I →₀ ℤ) → V := fun ν => ((q ^ (-(2 * ((D.d i : ℤ) * μ i))) : kˣ) : k) •
    (F i : QuantumGroup D.rootLattice q) • casimirTerm D q ν • v
  have hf : (Function.support f).Finite := finite_support_halves hb v _ _
    fun ν y x _ h => by simp [h]
  have hg : (Function.support g).Finite :=
    (finite_support_casimirTerm hb v).subset fun ν hν h => hν (by simp [g, h])
  have hsub : ∀ {h : (I →₀ ℤ) → V}, (Function.support h).Finite →
      (Function.support fun ν => h (ν - single i 1)).Finite := fun {h} hh => by
    refine (hh.image (· + single i (1 : ℤ))).subset fun ν hν => ⟨ν - single i 1, hν, ?_⟩
    simp
  rw [casimir_apply, finsum_congr fun ν => (show _ = f ν - f (ν - single i 1) + g (ν - single i
      1) by
      have h := casimirTerm_smul_F hq hv i (ν - single i 1) (h' _)
      rw [sub_add_cancel] at h
      exact h)]
  rw [finsum_add_distrib (((hf.union (hsub hf)).subset (Function.support_sub _ _))) (hsub hg),
    finsum_sub_distrib hf (hsub hf), finsum_shift f, sub_self, zero_add, finsum_shift g,
    ← smul_finsum' _ (finite_support_casimirTerm hb v |>.subset fun ν hν h => hν (by
      simp [h])), casimir_apply, ← smul_finsum' _ (finite_support_casimirTerm hb v)]

/-- `E i` after the Casimir operator, on a vector of weight `μ`. -/
theorem E_casimir (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1)
    (hN : ∀ η, Pos.IsNondegenerateAt D q η) (hb : IsPositivelyBounded D q V) {μ : I → ℤ} {v : V}
    (hv : v ∈ weightSpace D q V μ) (i : I) :
    (E i : QuantumGroup D.rootLattice q) • casimir hb v =
      ((q ^ (-(2 * ((D.d i : ℤ) * μ i + 2 * D.d i))) : kˣ) : k) •
        casimir hb ((E i : QuantumGroup D.rootLattice q) • v) := by
  classical
  let f : (I →₀ ℤ) → V := fun ν =>
    (casimirCoeff D q ν * ((q ^ (-D.weightPairing μ ν) : kˣ) : k)) •
      Pos.canonicalSum D q ν
        ((halvesSMul (D := D) (q := q) v).compl₂ (LinearMap.mulLeft k (theta D q i)))
  let g : (I →₀ ℤ) → V := fun ν => ((q ^ (-(2 * ((D.d i : ℤ) * μ i + 2 * D.d i))) : kˣ) : k) •
    casimirTerm D q ν • (E i : QuantumGroup D.rootLattice q) • v
  have hf : (Function.support f).Finite := finite_support_halves hb v _ _
    fun ν y x _ h => by simp [mul_smul, h]
  have hg : (Function.support g).Finite :=
    (finite_support_casimirTerm hb ((E i : QuantumGroup D.rootLattice q) • v)).subset
      fun ν hν h => hν (by simp only [g] at h ⊢; rw [show _ = (0 : V) from h, smul_zero])
  have hsub : ∀ {h : (I →₀ ℤ) → V}, (Function.support h).Finite →
      (Function.support fun ν => h (ν - single i 1)).Finite := fun {h} hh => by
    refine (hh.image (· + single i (1 : ℤ))).subset fun ν hν => ⟨ν - single i 1, hν, ?_⟩
    simp
  rw [casimir_apply, smul_finsum' _ (finite_support_casimirTerm hb v),
    finsum_congr fun ν => (show _ = f ν - f (ν - single i 1) + g (ν - single i 1) by
      have h := E_smul_casimirTerm hq hN hv i (ν - single i 1)
      rw [sub_add_cancel] at h
      exact h)]
  rw [finsum_add_distrib (((hf.union (hsub hf)).subset (Function.support_sub _ _))) (hsub hg),
    finsum_sub_distrib hf (hsub hf), finsum_shift f, sub_self, zero_add, finsum_shift g,
    ← smul_finsum' _ (finite_support_casimirTerm hb _), casimir_apply]

end Canon.QuantumGroup

end
