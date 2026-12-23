import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PositiveHalfPart
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.CartanBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Braid
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.Coproduct
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralLattice.MixedFormFactors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.CoreElements
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.QuasiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial

/-!
# The factors of the terms of the quasi-R-matrix

At the symmetrisers the coefficient of `F_r ^ m ⊗ E_r ^ m`, in the quasi-R-matrix and in its
inverse, is a signed power of `v` times `(q_r²; q_r²)_m / ([m]!) ^ 2`. So the terms are tensors of a
product of divided root vectors, in the mixed integral form, with one of scaled divided root
vectors, in
the positive half of the dual lattice.

See more: Habiro and Lê, unified invariants of homology spheres for simple Lie algebras,
Section 7.2.

## Main definitions

* `Canon.FormalQuantumGroup.dividedRootF`, `scaledRootE`: the two factors at one root.

## Main results

* `Canon.FormalQuantumGroup.termScalar_smul_pair`: the term at one root in these factors.
* `Canon.FormalQuantumGroup.prod_map_dividedRootF_mem`, `prod_map_scaledRootE_mem`: products.
-/

noncomputable section

open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon

/-- `(q - q⁻¹) ^ m [m]! = (-1) ^ m q ^ (-m (m + 1) / 2) (q²; q²)_m`. -/
theorem sub_inv_pow_mul_qFactorial {R : Type*} [CommRing R] (q : Rˣ) : ∀ m : ℕ,
    ((q : R) - ((q⁻¹ : Rˣ) : R)) ^ m * qFactorial q m =
      (-1) ^ m * ((q ^ (-((m + 1).choose 2 : ℤ)) : Rˣ) : R) * qPochhammer ((q : R) ^ 2) m
  | 0 => by simp [qFactorial, qPochhammer]
  | m + 1 => by
    have ih := sub_inv_pow_mul_qFactorial q m
    have e1 : ((q ^ (-((m + 2).choose 2 : ℤ)) : Rˣ) : R) =
        ((q ^ (-((m + 1).choose 2 : ℤ)) : Rˣ) : R) * ((q ^ (-(m + 1 : ℕ) : ℤ) : Rˣ) : R) := by
      rw [← Units.val_mul, ← zpow_add, Nat.choose_succ_succ' (m + 1), Nat.choose_one_right]
      congr 2
      push_cast
      ring
    have e2 : ((q ^ ((m + 1 : ℕ) : ℤ) : Rˣ) : R) =
        ((q ^ (-(m + 1 : ℕ) : ℤ) : Rˣ) : R) * ((q : R) ^ 2) ^ (m + 1) := by
      rw [← pow_mul, ← Units.val_pow_eq_pow_val, ← Units.val_mul, ← zpow_natCast (n := 2 * (m + 1)),
        ← zpow_add]
      congr 2
      push_cast
      ring
    rw [qFactorial_succ, pow_succ, mul_mul_mul_comm, ih, sub_inv_mul_qNat, e1, e2, qPochhammer,
      qPochhammer, Finset.prod_range_succ]
    ring

namespace FormalQuantumGroup

open NegativeHalf (halfScale)

variable {I : Type*} [Fintype I] [DecidableEq I] (D : CartanDatum I) (d : I → ℂˣ) (w : List I)

/-- The divided power `F_r ^ (m)` of a root vector. -/
def dividedRootF (r : Fin w.length) (m : ℕ) : FormalQuantumGroup D.a d :=
  invFactorial d (w.get r) m • rootVectorF D.a d w r ^ m

/-- The divided power `E_r ^ (m)` of a root vector times `(q_r²; q_r²)_m`. -/
def scaledRootE (r : Fin w.length) (m : ℕ) : FormalQuantumGroup D.a d :=
  (formalParameterHom (qPochhammer (T (2 * D.d (w.get r) : ℤ)) m) *
    invFactorial d (w.get r) m) • rootVectorE D.a d w r ^ m

variable {D d w}

omit [Fintype I] [DecidableEq I] in
/-- The symbol in `q_i ^ 2` is that in `v ^ (2 d_i)`. -/
theorem qPochhammer_q_sq (hd : ∀ i, (d i : ℂ) = D.d i) (i : I) (m : ℕ) :
    qPochhammer ((q d i : PowerSeries ℂ) ^ 2) m =
      formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) m) := by
  rw [map_qPochhammer, formalParameterHom_T, q, half, hd, ← Units.val_pow_eq_pow_val,
    ← zpow_natCast, ← QuantumGroup.formalExp_intCast_mul]
  congr 3
  push_cast
  ring

omit [Fintype I] [DecidableEq I] in
/-- The scalar of a term in the factors of the integral core: with `δ = q_i - q_i⁻¹` one has
`(q_i ^ z / [m]!) δ ^ m = (-1) ^ m q_i ^ (z - m (m + 1) / 2) (q_i²; q_i²)_m / ([m]!) ^ 2`. -/
theorem q_zpow_mul_invFactorial_mul_sub_pow (hd : ∀ i, (d i : ℂ) = D.d i) (i : I) (m : ℕ) (z : ℤ) :
    ((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * invFactorial d i m *
        ((q d i : PowerSeries ℂ) - (((q d i)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) ^ m =
      ((-1) ^ m * ((q d i ^ (z - ((m + 1).choose 2 : ℤ)) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) *
        invFactorial d i m *
        (formalParameterHom (qPochhammer (T (2 * D.d i : ℤ)) m) * invFactorial d i m) := by
  rw [← qPochhammer_q_sq hd, sub_eq_add_neg z, zpow_add, Units.val_mul]
  linear_combination (((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * invFactorial d i m *
      invFactorial d i m) * sub_inv_pow_mul_qFactorial (q d i) m -
    (((q d i ^ z : (PowerSeries ℂ)ˣ) : PowerSeries ℂ) * invFactorial d i m *
      ((q d i : PowerSeries ℂ) - (((q d i)⁻¹ : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) ^ m) *
      invFactorial_mul_qFactorial d i m

omit [Fintype I] in
/-- A scalar of the form of those of the terms splits a pair of powers of the root vectors into
the two factors. -/
theorem termScalar_smul_pair (r : Fin w.length) (m : ℕ) (s : PowerSeries ℂ) :
    HAdic.squareParameter (k := ℂ) (s * invFactorial d (w.get r) m *
        (formalParameterHom (qPochhammer (T (2 * D.d (w.get r) : ℤ)) m) *
          invFactorial d (w.get r) m)) •
        (rootLeg D.a d (0 : Fin 2) (rootVectorF D.a d w r ^ m) *
          rootLeg D.a d 1 (rootVectorE D.a d w r ^ m)) =
      rootLeg D.a d (0 : Fin 2) (s • dividedRootF D d w r m) *
        rootLeg D.a d 1 (scaledRootE D d w r m) := by
  rw [dividedRootF, scaledRootE, smul_smul, rootLeg_smul, rootLeg_smul, smul_mul_smul_comm,
    map_mul]

/-- The monomial of one root is the divided root vector times the `K` of its weight. -/
theorem pbwMonomial_single_F (r : Fin w.length) (m : ℕ) :
    pbwMonomial D d w (Pi.single r m) 0 0 = dividedRootF D d w r m *
      K D.a d (∑ s, (Pi.single r m : Fin w.length → ℕ) s • D.wordRoot w s) := by
  classical
  have h0 : ∀ i, invFactorial d i 0 = 1 := fun i ↦ by simp [invFactorial, qFactorial]
  have hfun : (fun s ↦ algebraMap (PowerSeries ℂ) (FormalQuantumGroup D.a d)
      (invFactorial d (w.get s) ((Pi.single r m : Fin w.length → ℕ) s)) *
        rootVectorF D.a d w s ^ (Pi.single r m : Fin w.length → ℕ) s) =
      Pi.mulSingle r (dividedRootF D d w r m) :=
    funext fun s ↦ by
      by_cases hs : s = r
      · subst hs; simp [dividedRootF, Algebra.smul_def]
      · simp [hs, h0]
  rw [pbwMonomial, hfun, prod_reverse_ofFn_mulSingle]
  simp [h0, cartanMonomial,
    Finset.noncommProd_eq_pow_card _ _ _ (1 : FormalQuantumGroup D.a d)]

/-- The divided root vectors preserve the mixed lattice from the left. -/
theorem dividedRootF_mul_mem_mixedLattice (h : IsStandardData D d w) (r : Fin w.length) (m : ℕ)
    {x : FormalQuantumGroup D.a d} (hx : x ∈ mixedLattice D d w) :
    dividedRootF D d w r m * x ∈ mixedLattice D d w := by
  have e := pbwMonomial_single_F (D := D) (d := d) r m
  have := h.pbwMonomial_mul_mem_mixedLattice (Pi.single r m) (h.K_mul_mem_mixedLattice
    (-∑ s, (Pi.single r m : Fin w.length → ℕ) s • D.wordRoot w s) hx)
  rwa [e, mul_assoc, ← mul_assoc (K D.a d _) (K D.a d _), K_mul_K, add_neg_cancel, K_zero_eq_one,
    one_mul] at this

/-- The divided powers of `F_r` have weight `-m γ_r`. -/
theorem isRootWeight_dividedRootF (h : IsStandardData D d w) (r : Fin w.length) (m : ℕ) :
    IsRootWeight D d (-(m • D.wordRoot w r)) (rootLeg D.a d (0 : Fin 1)
      (dividedRootF D d w r m)) := by
  rw [dividedRootF, rootLeg_smul, map_pow]
  refine IsRootWeight.smul ?_ _
  have hT : ∀ i, ∃ f : FormalQuantumGroup D.a d →ₐ[ℂ] FormalQuantumGroup D.a d, ∀ u,
      f (mk D.a d u) = mk D.a d (HAdic.extend (braidSymmetry D.a d i) u) := fun i ↦ by
    obtain ⟨T, hT⟩ := exists_braidSymmetry_hom_of_scaling (d := d) h.isFiniteType
      (one_ne_zero (α := ℂ)) (fun l ↦ by rw [one_mul, h.coe_scaling]) i
    exact ⟨T.restrictScalars ℂ, hT⟩
  induction m with
  | zero => simpa using IsRootWeight.one (D := D) (d := d)
  | succ m ih =>
    rw [pow_succ, succ_nsmul, neg_add]
    refine ih.mul fun j ↦ ?_
    rw [← map_mul, ← map_mul, ← map_sub,
      (H_mul_rootVector_of_descent hT w r j).2,
      map_smul]

/-- The scaled monomial of one root is the scaled divided root vector. -/
theorem smul_pbwMonomial_single_E (r : Fin w.length) (m : ℕ) :
    formalParameterHom (halfScale D (Pi.single r m)) • pbwMonomial D d w 0 0 (Pi.single r m) =
      scaledRootE D d w r m := by
  classical
  have hscale : halfScale D (Pi.single r m) = qPochhammer (T (2 * D.d (w.get r) : ℤ)) m := by
    rw [halfScale, Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs, qPochhammer]) (by simp)]
    simp
  have hmon : pbwMonomial D d w 0 0 (Pi.single r m) =
      invFactorial d (w.get r) m • rootVectorE D.a d w r ^ m := by
    have h0 : ∀ i, invFactorial d i 0 = 1 := fun i ↦ by simp [invFactorial, qFactorial]
    have hfun : (fun s ↦ algebraMap (PowerSeries ℂ) (FormalQuantumGroup D.a d)
        (invFactorial d (w.get s) ((Pi.single r m : Fin w.length → ℕ) s)) *
          rootVectorE D.a d w s ^ (Pi.single r m : Fin w.length → ℕ) s) =
        Pi.mulSingle r (invFactorial d (w.get r) m • rootVectorE D.a d w r ^ m) :=
      funext fun s ↦ by
        by_cases hs : s = r
        · subst hs; simp [Algebra.smul_def]
        · simp [hs, h0]
    rw [pbwMonomial, hfun, prod_reverse_ofFn_mulSingle]
    simp [h0, cartanMonomial, K_zero_eq_one, Finset.noncommProd_eq_pow_card _ _ _
      (1 : FormalQuantumGroup D.a d)]
  rw [hscale, hmon, scaledRootE, smul_smul]

omit [Fintype I] [DecidableEq I] in
/-- The total weight of the exponents at one root. -/
theorem sum_single_smul_wordRoot (r : Fin w.length) (m : ℕ) :
    ∑ s, (Pi.single r m : Fin w.length → ℕ) s • D.wordRoot w s = m • D.wordRoot w r := by
  rw [Finset.sum_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp

/-- The scaled divided powers of `E_r` lie in the part of weight `m γ_r`. -/
theorem scaledRootE_mem_positiveHalfPart (r : Fin w.length) (m : ℕ) :
    scaledRootE D d w r m ∈ positiveHalfPart D d w (m • D.wordRoot w r) := by
  classical
  have hgen := smul_pbwMonomial_mem_positiveHalfPart (D := D) (d := d) (Pi.single r m)
  rwa [smul_pbwMonomial_single_E, sum_single_smul_wordRoot] at hgen

/-- Products of signed divided root vectors lie in the mixed lattice and have the weight of their
exponents. -/
theorem prod_map_dividedRootF_mem (h : IsStandardData D d w) (s : Fin w.length → ℕ → ℕ)
    (z : Fin w.length → ℕ → ℤ) (n : Fin w.length → ℕ) :
    ∀ L : List (Fin w.length),
      let u := (L.map fun r ↦ ((-1 : PowerSeries ℂ) ^ s r (n r) *
        ((q d (w.get r) ^ z r (n r) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) •
          dividedRootF D d w r (n r)).prod
      u ∈ mixedLattice D d w ∧
        IsRootWeight D d (-(L.map fun r ↦ n r • D.wordRoot w r).sum)
          (rootLeg D.a d (0 : Fin 1) u) := by
  intro L
  induction L with
  | nil => exact ⟨by simpa using one_mem_mixedLattice, by
      simpa using IsRootWeight.one (D := D) (d := d)⟩
  | cons r L ih =>
    simp only [List.map_cons, List.prod_cons, List.sum_cons, neg_add, map_mul]
    refine ⟨?_, IsRootWeight.mul ?_ ih.2⟩
    · rw [smul_mul_assoc, show ((-1 : PowerSeries ℂ) ^ s r (n r) *
          ((q d (w.get r) ^ z r (n r) : (PowerSeries ℂ)ˣ) : PowerSeries ℂ)) =
          formalParameterHom ((-1) ^ s r (n r) * T ((D.d (w.get r) : ℤ) * z r (n r))) by
        rw [map_mul, map_pow, map_neg, map_one, formalParameterHom_T, q, half, h.coe_scaling,
          ← QuantumGroup.formalExp_intCast_mul]
        congr 3
        push_cast
        ring]
      exact Submodule.smul_mem _ (⟨_, _, rfl⟩ : ↥formalParameterHom.range)
        (dividedRootF_mul_mem_mixedLattice h r _ ih.1)
    rw [rootLeg_smul]
    exact (isRootWeight_dividedRootF h r _).smul _

/-- Products of scaled root vectors lie in the part of the weight of their exponents. -/
theorem prod_map_scaledRootE_mem (h : IsStandardData D d w) (n : Fin w.length → ℕ) :
    ∀ L : List (Fin w.length), (L.map fun r ↦ scaledRootE D d w r (n r)).prod ∈
      positiveHalfPart D d w (L.map fun r ↦ n r • D.wordRoot w r).sum
  | [] => by simpa using one_mem_positiveHalfPart
  | r :: L => by
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    exact mul_mem_positiveHalfPart h (scaledRootE_mem_positiveHalfPart r _)
      (prod_map_scaledRootE_mem h n L)

omit [Fintype I] [DecidableEq I] in
/-- Products of pairs in two legs are pairs of products. -/
theorem prod_map_rootLeg_mul {α : Type*} (x y : α → FormalQuantumGroup D.a d) : ∀ L : List α,
    (L.map fun r ↦ rootLeg D.a d (0 : Fin 2) (x r) * rootLeg D.a d 1 (y r)).prod =
      rootLeg D.a d (0 : Fin 2) (L.map x).prod * rootLeg D.a d 1 (L.map y).prod
  | [] => by simp
  | r :: L => by
    simp only [List.map_cons, List.prod_cons, prod_map_rootLeg_mul x y L, map_mul]
    exact (commute_rootLeg (zero_ne_one (α := Fin 2)) _ _).symm.mul_mul_mul_comm _ _

end FormalQuantumGroup

end Canon

end
