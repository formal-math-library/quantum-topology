import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.RibbonAnchors
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreFunctional
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralDual.ClaspExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistValues
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylDenominator
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.Scalar
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.TwistCharacter

/-!
# The twist forms at the powers of `K`

At `K (-2y)`, for a dominant `y` in the root lattice, the clasp pairing with an element `x` is the
diagonal entry of `x` at the highest weight vector of weight `y`. So, as the ribbon element is
central, the two twist forms take inverse values there.

## Main statements

* `Canon.FormalQuantumGroup.IsClaspValue.eq_rootEntry_of_isHighest`: the entry.
* `Canon.FormalQuantumGroup.IsStandardData.isTwistFormValue_K`: the values
  `q ^ (-ε ((y | y) / 2 + (ρ | y)))`.
-/

open PowerSeries Finsupp

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {c : k} {d : I → kˣ} {w : List I} {n : ℕ} {Λ : LatticeRep D c d n}
  {top : Fin n} {l : I → ℤ}

omit [CharZero k] in
/-- A monomial in the elements of the fundamental weights acts diagonally. -/
theorem LatticeRep.toHom_fundamentalMonomial (Λ : LatticeRep D c d n) (κ : I → ℕ) :
    Λ.toMatrixRep.toHom (fundamentalMonomial D d κ) = PowerSeries.C (Matrix.diagonal fun a ↦
      ∏ i, (∑ j, (gramMatrix D.a d)⁻¹ i j * (Λ.weight a j : k)) ^ κ i) := by
  let f : (Fin n → k) →* PowerSeries (Matrix (Fin n) (Fin n) k) :=
    (PowerSeries.C : Matrix (Fin n) (Fin n) k →+* _).toMonoidHom.comp
      (Matrix.diagonalRingHom (Fin n) k).toMonoidHom
  have hd : ∀ i, Λ.toMatrixRep.toHom (fundamentalH D d i) =
      f fun a ↦ ∑ j, (gramMatrix D.a d)⁻¹ i j * (Λ.weight a j : k) := fun i ↦ by
    simp only [fundamentalH, map_sum, map_smul, toHom_H, smul_constant, ← Matrix.diagonal_smul]
    rw [← map_sum]
    refine congrArg PowerSeries.C (Matrix.ext fun a b ↦ ?_)
    rw [Matrix.sum_apply]
    rcases eq_or_ne a b with rfl | hab
    · simp [Matrix.diagonalRingHom]
      exact (if_pos rfl).symm
    · simp [Matrix.diagonalRingHom, Matrix.diagonal_apply_ne _ hab]
      exact (if_neg hab).symm
  rw [fundamentalMonomial]
  refine (Finset.map_noncommProd _ _ _ Λ.toMatrixRep.toHom).trans ?_
  refine (Finset.noncommProd_congr rfl
    (g := f ∘ fun i a ↦ (∑ j, (gramMatrix D.a d)⁻¹ i j * (Λ.weight a j : k)) ^ κ i)
    (fun i _ ↦ ?_) _).trans ?_
  · rw [map_pow, hd, Function.comp_apply, ← map_pow]
    rfl
  · exact (Finset.map_noncommProd _
      (fun i a ↦ (∑ j, (gramMatrix D.a d)⁻¹ i j * (Λ.weight a j : k)) ^ κ i)
      (fun _ _ _ _ _ ↦ Commute.all _ _) f).symm.trans (by
        rw [Finset.noncommProd_eq_prod]
        exact congrArg (PowerSeries.C ∘ Matrix.diagonal) (Finset.prod_fn _ _))

/-- The diagonal entry at a highest weight vector of an element of the dual family. -/
theorem LatticeRep.IsHighest.rootEntry_claspDual (hΛ : Λ.IsHighest top l)
    (h : IsStandardData D d w) (J : PBWIndex w) :
    Λ.toMatrixRep.rootEntry top top (claspDual D d w h J) = if J.1 = 0 ∧ J.2.2 = 0 then
      HAdic.squareParameter (k := k) (claspUnit D d w J) * X ^ J.degree *
        PowerSeries.C (∏ i, (∑ j, (gramMatrix D.a d)⁻¹ i j * (l j : k)) ^ J.2.1 i) else 0 := by
  obtain ⟨m, κ, q⟩ := J
  have hz := hΛ.entry_pbwMonomial h (q, 0, 0)
  dsimp only at hz
  rw [claspDual, map_smul, MatrixRep.rootEntry_rootLeg, smul_eq_mul]
  dsimp only
  rw [map_mul Λ.toMatrixRep.toHom, map_mul Λ.toMatrixRep.toHom, Λ.toHom_fundamentalMonomial,
    matrixEntry_mul, Finset.sum_eq_single top]
  · rw [matrixEntry_mul, Finset.sum_eq_single top (fun b _ hb ↦ by
      rw [matrixEntry_C, Matrix.diagonal_apply_ne _ hb, map_zero, mul_zero]) (by simp),
      matrixEntry_C, Matrix.diagonal_apply_eq, hΛ.weight_top, hz]
    have hE := hΛ.entry_pbwMonomial h (0, 0, m)
    dsimp only at hE
    rw [hE]
    by_cases hm : m = 0 <;> by_cases hq : q = 0 <;> simp [hm, hq, HAdic.squareParameter_C]
  · intro a _ ha
    by_cases hm : m = 0
    · subst hm
      rw [pbwMonomial_zero, map_one, ← map_one (scalarSeries (k := k)
        (A := Matrix (Fin n) (Fin n) k)), LatticeRep.matrixEntry_scalarSeries, if_neg ha, mul_zero]
    · obtain ⟨h0, h1⟩ := sum_wordRoot_nonneg h.isLongestWord.1 h.isFiniteType m
      rw [hΛ.entry_eq_zero_of_pos h.isFiniteType h0 (fun e ↦ hm (h1 e)) (fun j ↦ ?_), mul_zero]
      simpa using h.H_mul_pbwMonomialE m j
  · simp

/-- **The clasp pairing at `K (-2y)`** is the diagonal entry at the highest weight vector of
weight `y`. -/
theorem IsClaspValue.eq_rootEntry_of_isHighest (h : IsStandardData D d w) {y : I →₀ ℤ}
    (hΛ : Λ.IsHighest top (D.weightLattice.rootHom y)) {x : RootPower D.a d 1} {z : PowerSeries k}
    (hv : IsClaspValue D d w x (rootLeg D.a d 0 (K D.a d (2 • (-y)))) z) :
    z = Λ.toMatrixRep.rootEntry top top x := by
  classical
  obtain ⟨_, e, c', he, -, hy, hz⟩ := hv
  set c₀ : PBWIndex w → PowerSeries k := fun J ↦ if J.1 = 0 ∧ J.2.2 = 0 then
    X ^ (∑ i, J.2.1 i) *
      PowerSeries.C (∏ i, algebraMap ℚ k ((J.2.1 i).factorial : ℚ)⁻¹ *
        (((-y) i : ℤ) : k) ^ J.2.1 i) else 0 with hc₀
  have hy₀ : HasAdicSum (X : PowerSeries k)
      (fun J ↦ c₀ J • coreTensorBasis D d w h fun _ : Fin 1 ↦ J)
      (rootLeg D.a d 0 (K D.a d (2 • (-y)))) := by
    refine HasAdicSum.of_comp (e := fun κ : I → ℕ ↦ ((0, κ, 0) : PBWIndex w))
      (fun κ κ' e ↦ congrArg (·.2.1) e) (fun J hJ ↦ by
        rw [hc₀]
        dsimp only
        rw [if_neg fun e ↦ hJ ⟨J.2.1, Prod.ext e.1.symm (Prod.ext rfl e.2.symm)⟩, zero_smul]) ?_
    have := hasAdicSum_rootLeg_mul_mul (hasAdicSum_K_two_smul (D := D) (d := d) (-y))
      (1 : FormalQuantumGroup D.a d) 1
    simp only [one_mul, mul_one] at this
    refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _)
      (funext fun κ ↦ ?_))).1 this
    simp only [Function.comp_apply, hc₀, and_self, if_true, coreTensorBasis, List.ofFn_succ,
      List.ofFn_zero, List.prod_singleton, Fin.sum_univ_one, PBWIndex.degree, pbwMonomial_cartan,
      Pi.zero_apply, Finset.sum_const_zero, zero_add, add_zero, smul_smul, map_mul]
    congr 1
    rw [HAdic.squareParameter_X_pow, HAdic.squareParameter_C, two_mul, pow_add]
    ring
  have key : ∀ J, c' J = c₀ J := fun J ↦ by
    let σ : (Fin 1 → PBWIndex w) ≃ PBWIndex w := Equiv.funUnique (Fin 1) (PBWIndex w)
    have hext : ∀ c : PBWIndex w → PowerSeries k,
        HasAdicSum (X : PowerSeries k) (fun J ↦ c J • coreTensorBasis D d w h fun _ ↦ J)
          (rootLeg D.a d 0 (K D.a d (2 • (-y)))) →
        HasAdicSum (X : PowerSeries k)
          (fun J : Fin 1 → PBWIndex w ↦ c (J 0) • coreTensorBasis D d w h J)
          (rootLeg D.a d 0 (K D.a d (2 • (-y)))) := fun c hc ↦ by
      convert hc.comp_equiv σ using 2 with J
      simp [Function.comp, σ, Equiv.funUnique, show (fun _ ↦ J 0) = J from
        funext fun i ↦ congrArg J (Subsingleton.elim _ _)]
    exact congrFun (coreTensorBasis_coeff_unique h.isTopologicalBasis (hext c' hy)
      (hext c₀ hy₀)) fun _ ↦ J
  refine hz.unique series_eq_zero ?_
  have hev := he.map (Λ.toMatrixRep.rootEntry top top)
  refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _)
    (funext fun J ↦ ?_))).1 hev
  rw [map_smul, smul_eq_mul, key, hΛ.rootEntry_claspDual h, hc₀]
  congr 1
  split_ifs with hJ
  · obtain ⟨m, κ, q⟩ := J
    obtain ⟨rfl, rfl⟩ : m = 0 ∧ q = 0 := hJ
    have hu : claspUnit D d w ((0, κ, 0) : PBWIndex w) = PowerSeries.C (∏ i,
        algebraMap ℚ k ((-1) ^ κ i / (κ i).factorial) * (((d i)⁻¹ ^ κ i : kˣ) : k)) := by
      have h0 : QuantumGroup.formalExp (0 : k) = 1 := by
        simpa using QuantumGroup.formalExp_intCast_mul (0 : ℤ) (1 : k)
      have hcl : claspFactor d w (0 : Fin w.length → ℕ) = 1 := by simp [claspFactor]
      simp [claspUnit, h0, hcl]
    have hl : ∀ i, ∑ j, (gramMatrix D.a d)⁻¹ i j * (D.weightLattice.rootHom y j : k) =
        (d i : k) * (y i : k) := fun i ↦ by
      have hG : ∀ m j, gramMatrix D.a d m j = gramMatrix D.a d j m := fun m j ↦ by
        simp only [gramMatrix, Matrix.of_apply]
        rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
        field_simp
        linear_combination -h.symmetric m j
      have hlj : ∀ j, (D.weightLattice.rootHom y j : k) =
          ∑ m, gramMatrix D.a d j m * ((d m : k) * (y m : k)) := fun j ↦ by
        rw [CartanDatum.weightLattice_rootHom_apply, show D.rootLattice.coroot j y =
          Finsupp.linearCombination ℤ (D.a j) y from rfl, Finsupp.linearCombination_apply,
          Finsupp.sum_fintype _ _ (by simp), Int.cast_sum]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [hG]
        simp [gramMatrix, Matrix.of_apply, mul_assoc, mul_comm]
        field_simp [(d m).ne_zero]
      simp only [hlj, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [← mul_assoc, ← Finset.sum_mul, ← Matrix.mul_apply]
      rw [Matrix.nonsing_inv_mul _ h.isUnit_det]
      simp [Matrix.one_apply, Finset.sum_ite_eq]
    simp only [hu, hl, HAdic.squareParameter_C, PBWIndex.degree, Pi.zero_apply,
      Finset.sum_const_zero, zero_add, add_zero]
    rw [mul_right_comm, ← map_mul, mul_comm (PowerSeries.C _), ← Finset.prod_mul_distrib]
    congr 2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finsupp.neg_apply, Int.cast_neg, neg_pow (y i : k), mul_pow, div_eq_mul_inv, map_mul,
      map_pow, map_neg, map_one, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow]
    field_simp
  · exact (if_neg hJ).symm

namespace IsStandardData

variable (h : IsStandardData D d w)
include h

/-- **The values of the twist forms at `K (-2y)`** for a dominant `y` in the root lattice. -/
theorem isTwistFormValue_K (ε : ℤˣ) {y : I →₀ ℤ}
    (hy : D.weightLattice.IsDominant (D.weightLattice.rootHom y)) :
    IsTwistFormValue D d w ε (rootLeg D.a d 0 (K D.a d (2 • (-y))))
      ((rootParameter k ^ (-(ε : ℤ) * D.twistExponentOfRoot y) : (PowerSeries k)ˣ) :
        PowerSeries k) := by
  obtain ⟨z, hz, hval⟩ := h.exists_isTwistFormValue_one 0 0 (-y)
  simp only [if_pos, pbwMonomial_zero, one_mul, mul_one, Pi.zero_apply, Finset.sum_const_zero,
    add_zero, pow_zero, one_smul] at hz hval
  have hcl : claspFactor d w (0 : Fin w.length → ℕ) = 1 := by simp [claspFactor]
  have hrho : rhoDegree D w 0 = 0 := by simp [rhoDegree]
  have hz1 : z = ((rootParameter k ^ (-D.twistExponentOfRoot y) : (PowerSeries k)ˣ) :
      PowerSeries k) := by
    rw [hcl, map_one, mul_one] at hval
    rw [hval, rootParameter_zpow, hrho, CartanDatum.twistExponentOfRoot]
    congr 4
    simp [CartanDatum.halfNorm]
    ring
  rcases Int.units_eq_one_or ε with rfl | rfl
  · rw [show -((1 : ℤˣ) : ℤ) * D.twistExponentOfRoot y = -D.twistExponentOfRoot y by simp, ← hz1]
    exact hz
  · have hcm : rootLeg D.a d (0 : Fin 1) (K D.a d (2 • (-y))) ∈ coreTensorPower D d w h 1 :=
      h.rootLeg_mem_coreTensorPower (h.K_mem_defectLattice _)
    obtain ⟨z', hz', -⟩ := h.existsUnique_isTwistFormValue (-1) hcm
    obtain ⟨n, Λ, top, hΛ⟩ := exists_isHighest h.isFiniteType (one_ne_zero (α := k))
      (fun j ↦ by rw [one_mul]; exact h.coe_scaling j) hy
    obtain ⟨r, x, hr, hx, hv⟩ := hz
    obtain ⟨r', x', hr', hx', hv'⟩ := hz'
    obtain rfl := hr.unique (isRibbonSum_ribbonUnit h)
    obtain rfl := hr'.unique hr
    rw [if_pos rfl] at hx
    rw [if_neg (by decide)] at hx'
    subst hx
    have e := congrArg (fun u ↦ matrixEntry top top (Λ.toMatrixRep.rootHom u)) hx'.2
    simp only [map_mul, rootHom_eq_scalarSeries hΛ h.ribbonUnit_commute, matrixEntry_mul,
      LatticeRep.matrixEntry_scalarSeries, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      if_true, map_one, ← MatrixRep.rootEntry_apply,
      ← hv.eq_rootEntry_of_isHighest h hΛ, ← hv'.eq_rootEntry_of_isHighest h hΛ, hz1] at e
    have e' : z' = ((rootParameter k ^ D.twistExponentOfRoot y : (PowerSeries k)ˣ) :
        PowerSeries k) := by
      rw [zpow_neg, ← map_one (scalarSeries (k := k) (A := Matrix (Fin n) (Fin n) k)),
        LatticeRep.matrixEntry_scalarSeries, if_pos rfl] at e
      exact (Units.mul_right_inj _).1 (e.trans (Units.inv_mul _).symm)
    rw [show -((-1 : ℤˣ) : ℤ) * D.twistExponentOfRoot y = D.twistExponentOfRoot y by simp, ← e']
    exact ⟨_, _, hr, by rw [if_neg (by decide)]; exact hx', hv'⟩

end IsStandardData

end Canon.FormalQuantumGroup

end
