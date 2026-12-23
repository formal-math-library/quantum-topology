import Canon.Soergel.MellitHomology
import Canon.Lemmas.Supplements.Mellit.DegreeZero
import Canon.Lemmas.Supplements.Mellit.Ext
import Canon.Lemmas.RefinedNotions.Soergel.LiteralExt
import Canon.Lemmas.Soergel.Basic
import Canon.Lemmas.Soergel.Hochschild
import Canon.Lemmas.Soergel.HomologyNoVariables
import Canon.Lemmas.Soergel.MellitComplex
import Canon.Lemmas.Soergel.MellitHomology
import Canon.Lemmas.Soergel.Normalisation
import Canon.Lemmas.Soergel.PolynomialDegree
import Canon.Lemmas.Soergel.SymmetricBalanced
import Canon.Lemmas.Soergel.TwoStrandHomology
import Canon.Lemmas.Soergel.TwoStrandPowers
import Canon.Lemmas.Soergel.TwoStrandTorus
import Canon.Lemmas.TorusLinkHomology.DyckTwo
import Canon.Lemmas.TorusLinkHomology.Expansion
import Canon.TorusLinkHomology.DyckPath.Sanity
import Mathlib.Algebra.Category.ModuleCat.Ext.DimensionShifting
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.Dimension.OrzechProperty
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Canon.Lemmas.AdditionalLemmas.Mellit.Exact
import Canon.Lemmas.AdditionalLemmas.Mellit.SourceComplex
import Canon.Lemmas.Supplements.Mellit.Khovanov

/-!
# Tests for Mellit's triply graded homology

Let `A = R ⊗ R` be the tensor product over `k[x_1 + … + x_n]`, a polynomial ring in `2 n - 1`
variables. The complex with terms `Λ^p V ⊗ A` is a free resolution of `R`: the space `V` has
dimension `n - 1`, the differential is given by `e_i ↦ x_i - x'_i`, the complex is exact in positive
degrees, and its homology of degree zero is `R`. The ring `R ⊗_{R^S} R` of the source is a quotient
of `A` in which the two copies of a polynomial agree if and only if it is symmetric. The complex of
the source, over this ring, is for two or more strands not exact in degree one.

The Hochschild cohomology: in degree zero it is the centre, it is an `Ext` group over `A`, and on a
bimodule without elements on which the symmetric polynomials act alike from both sides it vanishes.

The values of the source: on the regular bimodule, whose Poincaré series is
`(1 + a) ^ (n - 1) / (1 - q) ^ n` in the variables `q = Q²`, `a = A Q⁻²` (the source's
`(1 - a) ^ (n - 1) / (1 - t) ^ n`); `t R` and `t⁻¹ R` on `B_1`; `HHH(T_1) = 1 / (1 - t) = HHH(R_1)`
and `HHH(T_1⁻¹) = a q^{1/2} t^{-1/2} / (1 - t)` on two strands; and the formula of the source for
torus knots on at most two strands. The computation of `HH(R_n)` is that of the source. With the
`Ext` over `R ⊗_{R^S} R` these values fail: `Ext¹` vanishes on `R`, on any number of strands, and on
two strands it vanishes on `B_1`, `Ext²` does not vanish on `R`, and the braid `σ_1` would have
homology in Hochschild degree two.

Invariance under homotopy equivalence, the vanishing on a contractible complex, and independence of
the word of a braid; the agreement, on the category of the source, with the homology with respect to
all the variables but any one of them and with the homology over the ring of their differences,
which is Khovanov's; the value outside this category, which is that of the largest part of the
complex that lies in it; and the factor `1 + a` between it and the triply graded homology with
respect to all the variables.
-/

namespace Supplements.MellitHomologyTests

open Soergel Soergel.BimoduleComplex
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### The ring `A` -/

/-- The ring `A` is a polynomial ring in `2 n - 1` variables. -/
theorem nonempty_algEquiv_mellitRing (k : Type) [CommRing k] (n : ℕ) :
    Nonempty (MellitRing k n ≃ₐ[k] MvPolynomial (Fin n ⊕ Fin (n - 1)) k) :=
  ⟨SumTensor.polynomialEquiv k n⟩

/-- On two strands the two copies of the first variable in `A` differ. -/
theorem tmul_X_one_two_strands (k : Type) [CommRing k] [Nontrivial k] :
    (.tmul (.X 0) 1 : MellitRing k 2) ≠ .tmul 1 (.X 0) := fun h => by
  have h1 := SumTensor.polynomialEquiv_difference (k := k) (n := 2) 0
  rw [show SumTensor.difference k (0 : Fin (2 - 1)) = 0 from sub_eq_zero.2 h, map_zero] at h1
  exact MvPolynomial.X_ne_zero _ h1.symm

/-- The two copies of a polynomial in the sum of the variables agree in `A`. -/
theorem tmul_one_of_mem_adjoin {f : MvPolynomial (Fin n) k}
    (hf : f ∈ Algebra.adjoin k {∑ i, (.X i : MvPolynomial (Fin n) k)}) :
    (.tmul f 1 : MellitRing k n) = .tmul 1 f :=
  Mellit.tmul_one_eq hf

/-- The ring `R ⊗_{R^S} R` is a quotient of `A`. -/
theorem toBimoduleRing_surjective (k : Type) [CommRing k] (n : ℕ) :
    Function.Surjective (Mellit.toBimoduleRing k n) :=
  Mellit.toBimoduleRing_surjective k n

/-- The two copies of a polynomial in `R ⊗_{R^S} R` agree if and only if it is symmetric. -/
theorem toBimoduleRing_tmul_one_eq_iff (f : MvPolynomial (Fin n) k) :
    Mellit.toBimoduleRing k n (.tmul f 1) = Mellit.toBimoduleRing k n (.tmul 1 f) ↔
      f.IsSymmetric := by
  refine ⟨fun h σ => ?_, Mellit.toBimoduleRing_tmul_one⟩
  let μ : Mellit.BimoduleRing k n →+* MvPolynomial (Fin n) k :=
    Subalgebra.tensorLift (MvPolynomial.symmetricSubalgebra (Fin n) k) (RingHom.id _)
      (MvPolynomial.rename σ).toRingHom (fun _ _ => Commute.all _ _) fun _ hf => (hf σ).symm
  have h1 : f * MvPolynomial.rename σ 1 = 1 * MvPolynomial.rename σ f := congrArg μ h
  rw [map_one, mul_one, one_mul] at h1
  exact h1.symm

/-! ### The resolution -/

/-- The class of every `e_i`, the last one included, goes to `x_i - x'_i`. -/
theorem difference_mk_single (i : Fin n) :
    Mellit.difference k n (Submodule.Quotient.mk (Pi.single i 1)) =
      .tmul (.X i) 1 - .tmul 1 (.X i) :=
  Mellit.difference_vectorClass i

/-- The differential sends `v ∧ w` to `v · w - w · v`. -/
theorem koszulD_ιMulti_two (v w : mellitSpace k n) :
    Mellit.koszulD k n 1 (1 ⊗ₜ exteriorPower.ιMulti k 2 ![v, w]) =
      Mellit.difference k n v ⊗ₜ exteriorPower.ιMulti k 1 ![w] -
        Mellit.difference k n w ⊗ₜ exteriorPower.ιMulti k 1 ![v] := by
  have h0 : Fin.removeNth (0 : Fin 2) ![v, w] = ![w] := funext fun i => by fin_cases i; rfl
  have h1 : Fin.removeNth (1 : Fin 2) ![v, w] = ![v] := funext fun i => by fin_cases i; rfl
  rw [Mellit.koszulD_tmul_ιMulti, Fin.sum_univ_two, h0, h1, one_mul, one_mul]
  exact congrArg₂ (· + ·) (one_zsmul _) (neg_one_zsmul _)

/-- The terms of the complex are free modules over `A`. -/
theorem free_koszul (k : Type) [CommRing k] (n p : ℕ) :
    Module.Free (MellitRing k n) (Mellit.Koszul k n p) :=
  .of_equiv (AdditionalLemmas.Mellit.coordinates k n p).symm

/-- The complex is exact in positive degrees. -/
theorem exact_koszulD (k : Type) [CommRing k] (n p : ℕ) :
    Function.Exact (Mellit.koszulD k n (p + 1)) (Mellit.koszulD k n p) :=
  AdditionalLemmas.Mellit.exact_koszulD k n p

/-- The homology of degree zero is `R`: the image of the last differential is the kernel of the
multiplication `A → R`, which sends `f ⊗ g` to `f g`. -/
theorem exists_multiplication (k : Type) [CommRing k] (n : ℕ) :
    ∃ μ : MellitRing k n →ₐ[k] MvPolynomial (Fin n) k,
      (∀ f g : MvPolynomial (Fin n) k, μ (.tmul f g) = f * g) ∧
        ∀ s, (∃ t, Mellit.koszulD k n 0 t = s ⊗ₜ exteriorPower.ιMulti k 0 Fin.elim0) ↔ μ s = 0 :=
  ⟨Mellit.multiplication k n, Mellit.multiplication_tmul,
    fun s => (Mellit.multiplication_eq_zero_iff s).symm⟩

/-- The complex with terms `Λ^p V ⊗ R ⊗_{R^S} R` is not exact in degree one, for two or more
strands: it is no resolution of `R`. -/
theorem not_exact_baseChange_koszulD (k : Type) [CommRing k] [Nontrivial k] {n : ℕ} (hn : 2 ≤ n) :
    ¬Function.Exact ((Mellit.koszulD k n 1).baseChange (Mellit.BimoduleRing k n))
      ((Mellit.koszulD k n 0).baseChange (Mellit.BimoduleRing k n)) :=
  AdditionalLemmas.Mellit.not_exact_baseChange k n hn

/-! ### The Hochschild cohomology -/

/-- The Hochschild cohomology of degree zero is the centre. -/
theorem nonempty_linearEquiv_hochschildCohomology_zero (M : BimoduleComplex k n) (a b : ℤ) :
    Nonempty (Mellit.hochschildCohomology M a 0 b ≃ₗ[k] M.center a b) :=
  Mellit.nonempty_linearEquiv_center M a b

/-- On a complex without nonzero elements on which the symmetric polynomials act alike from both
sides Mellit's homology vanishes. -/
theorem mellitHHH_subsingleton_of_balanced (k : Type) [CommRing k] (n : ℕ) (M : BimoduleComplex k n)
    (hM : ∀ x, (∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f x = ract M f x) → x = 0)
    (a j b : ℤ) : Subsingleton (mellitHHH M a j b) := by
  have hs (x : Mellit.hochschildCohomology M a j b) : x = 0 := by
    obtain ⟨⟨φ, hφ⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    have h0 : φ = 0 := funext fun p => LinearMap.ext fun t =>
      hM _ (Mellit.apply_mem_balancedPart hφ.1 t)
    subst h0
    rfl
  refine HHH.subsingleton_of_piece_eq_bot ((Submodule.eq_bot_iff _).2 ?_)
  rintro _ ⟨x, rfl⟩
  exact (congrArg _ (hs x)).trans (map_zero _)

/-- On one strand Mellit's homology lies in Hochschild degree zero, since `V` is zero. -/
theorem mellitHHH_one_strand_subsingleton (k : Type) [CommRing k] (M : BimoduleComplex k 1)
    (a b : ℤ) {j : ℤ} (hj : j ≠ 0) : Subsingleton (mellitHHH M a j b) := by
  rcases lt_or_gt_of_ne hj with hj | hj
  · exact mellitHHH_subsingleton_of_neg M a hj b
  · exact mellitHHH_subsingleton_of_gt M a hj b

/-- Mellit's triply graded homology is the homology of the maps that the differential of the complex
induces on the Hochschild cohomology of its terms: the kernel of the map out of homological degree
`b` modulo the image of the map into it. -/
theorem nonempty_linearEquiv_mellitHHH_ker_hochschildMap (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[k]
      (↥(LinearMap.ker (Mellit.hochschildMap M a j b (b + 1) rfl)) ⧸
        (LinearMap.range (Mellit.hochschildMap M a j (b - 1) b (sub_add_cancel b 1))).submoduleOf
          (LinearMap.ker (Mellit.hochschildMap M a j b (b + 1) rfl)))) :=
  ⟨(mellitHHHHomologyEquiv M a j b).trans (subquotientEquiv (Mellit.cohomologyEquiv M a j b) _ _ _ _
    (map_ker_of_comm (Mellit.cohomologyEquiv M a j b) (Mellit.cohomologyEquiv M a j (b + 1)) _ _
      (Mellit.hochschildMap_cohomologyEquiv M a j b (b + 1) rfl))
    (map_range_of_comm (Mellit.cohomologyEquiv M a j (b - 1)) (Mellit.cohomologyEquiv M a j b) _ _
      (Mellit.hochschildMap_cohomologyEquiv M a j (b - 1) b (sub_add_cancel b 1))))⟩

/-- If the differential of the complex is zero, Mellit's triply graded homology is the Hochschild
cohomology of its terms. -/
theorem nonempty_linearEquiv_mellitHHH_hochschildCohomology (M : BimoduleComplex k n) (h : M.d = 0)
    (a j b : ℤ) : Nonempty (mellitHHH M a j b ≃ₗ[k] Mellit.hochschildCohomology M a j b) := by
  have h0 (b b' : ℤ) (hb : b + 1 = b') : Mellit.hochschildMap M a j b b' hb = 0 :=
    LinearMap.ext fun x => by
      obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      exact congrArg Submodule.Quotient.mk (Subtype.ext (funext fun p => LinearMap.ext fun t =>
        LinearMap.congr_fun h (φ.1 p t)))
  obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_ker_hochschildMap M a j b
  refine ⟨e.trans ((Submodule.quotEquivOfEqBot _ ?_).trans (LinearEquiv.ofTop _ ?_))⟩
  · rw [h0 (b - 1) b, LinearMap.range_zero]
    exact (Submodule.eq_bot_iff _).2 fun x hx => Subtype.ext hx
  · rw [h0, LinearMap.ker_zero]

/-- The Hochschild cohomology of the term of homological degree zero of the complex `R → R` is not
zero, although the triply graded homology of this contractible complex vanishes. -/
theorem hochschildCohomology_identityCone_nontrivial (k : Type) [CommRing k] [Nontrivial k]
    (n : ℕ) : Nontrivial (Mellit.hochschildCohomology (identityCone k n) 0 0 0) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_hochschildCohomology_zero (identityCone k n) 0 0
  have hm : ((0, 1) : MvPolynomial (Fin n) k × MvPolynomial (Fin n) k) ∈
      (identityCone k n).center 0 0 := by
    exact (mem_center _).2 ⟨(mem_identityCone_piece k n 0 0 (0, 1)).2
      ⟨zero_mem _, one_mem_polyPiece k n⟩, fun _ => rfl⟩
  refine ⟨e.symm ⟨_, hm⟩, 0, fun h => ?_⟩
  exact one_ne_zero (α := MvPolynomial (Fin n) k)
    (congrArg Prod.snd (congrArg Subtype.val (e.symm.map_eq_zero_iff.1 h)))

/-- The Hochschild cohomology is the group `Ext` of `R` by the term, over `A`. -/
theorem nonempty_linearEquiv_mellitExt (M : BimoduleComplex k n) (a j b : ℤ) :
    Nonempty (Mellit.hochschildCohomology M a j b ≃ₗ[k] M.mellitExt a j b) :=
  ⟨Mellit.extEquiv M a j b⟩

end Supplements.MellitHomologyTests

namespace Soergel

namespace MellitHomologyTests

open BimoduleComplex Supplements Supplements.MellitHomologyTests
open scoped TensorProduct

variable {k : Type} [CommRing k] {m n : ℕ}

/-! ### The space `V` -/

/-- The space `V` has dimension `n - 1`. -/
theorem finrank_mellitSpace (n : ℕ) : Module.finrank ℚ (mellitSpace ℚ n) = n - 1 := by
  rw [(mellitSpaceEquiv ℚ n).finrank_eq, Module.finrank_fin_fun]

/-- The sum of the `e_i` is zero in `V`. -/
theorem mellitSpace_mk_one :
    (Submodule.Quotient.mk (fun _ => 1) : mellitSpace k n) = 0 :=
  (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)

/-- On one strand `V` is zero. -/
theorem mellitSpace_one_subsingleton : Subsingleton (mellitSpace k 1) :=
  have : Subsingleton (Fin (1 - 1) → k) := inferInstanceAs (Subsingleton (Fin 0 → k))
  (mellitSpaceEquiv k 1).toEquiv.subsingleton

/-- The classes of the basis vectors `e_1, …, e_n` add up to zero in `V`. -/
theorem sum_mk_single_eq_zero (k : Type) [CommRing k] (n : ℕ) :
    ∑ i : Fin n, (Submodule.Quotient.mk (Pi.single i 1) : mellitSpace k n) = 0 := by
  have h : (∑ i : Fin n, (Pi.single i 1 : Fin n → k)) = fun _ => 1 := by
    funext l
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : ∑ i : Fin n, (Submodule.Quotient.mk (Pi.single i 1) : mellitSpace k n) =
      Submodule.Quotient.mk (∑ i : Fin n, (Pi.single i 1 : Fin n → k)) :=
    (map_sum (Submodule.mkQ (Submodule.span k {(fun _ => 1 : Fin n → k)})) _ _).symm
  rw [h1, h]
  exact (Submodule.Quotient.mk_eq_zero _).mpr (Submodule.mem_span_singleton_self _)

/-! ### The category of the source -/

/-- On two strands the symmetric polynomials are the invariants of the transposition. -/
theorem mem_invariants_two_iff_isSymmetric (f : MvPolynomial (Fin 2) ℚ) :
    f ∈ invariants ℚ 2 0 ↔ f.IsSymmetric := by
  rw [mem_invariants, swapVar]
  constructor
  · intro h e
    have he : e = 1 ∨ e = Equiv.swap (lo 2 0) (hi 2 0) := by
      have h01 : Equiv.swap (lo 2 0) (hi 2 0) = Equiv.swap (0 : Fin 2) 1 := rfl
      rw [h01]
      revert e; decide
    rcases he with rfl | rfl
    · exact MvPolynomial.rename_id_apply f
    · exact h
  · exact fun h => h _

/-- Where the two actions of every variable agree, every polynomial acts alike on both sides. -/
theorem lact_eq_ract_of_xl_eq_xr (M : BimoduleComplex k n) (h : ∀ i, M.xl i = M.xr i)
    (f : MvPolynomial (Fin n) k) : lact M f = ract M f :=
  LinearMap.ext fun m => by
    induction f using MvPolynomial.induction_on generalizing m with
    | C a => rw [lact_C, ract_C]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | mul_X p j hp => rw [lact_mul_X, ract_mul_X, hp, h j]

/-- The bimodule `R_σ` with the right action twisted by a permutation of the variables is a
module over `R ⊗_{R^S} R`: a symmetric polynomial does not see the permutation. -/
theorem lact_eq_ract_twistedRegular (k : Type) [CommRing k] (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : MvPolynomial (Fin n) k) (hf : f.IsSymmetric) :
    lact (twistedRegular k n σ) f = ract (twistedRegular k n σ) f := by
  have hl : lact (twistedRegular k n σ) = Algebra.lmul k (MvPolynomial (Fin n) k) :=
    MvPolynomial.algHom_ext fun i => (polyAct_X _ _ i).trans rfl
  have hr : ract (twistedRegular k n σ) =
      (Algebra.lmul k (MvPolynomial (Fin n) k)).comp (MvPolynomial.rename σ) :=
    MvPolynomial.algHom_ext fun i => (polyAct_X _ _ i).trans
      (congrArg (Algebra.lmul k (MvPolynomial (Fin n) k)) (MvPolynomial.rename_X σ i).symm)
  exact (AlgHom.congr_fun hl f).trans
    ((congrArg (Algebra.lmul k (MvPolynomial (Fin n) k)) (hf σ).symm).trans
      (AlgHom.congr_fun hr f).symm)

/-- The symmetric polynomials act alike on both sides of the Rouquier complexes, so their terms
are modules over `R ⊗_{R^S} R`. -/
theorem lact_eq_ract_rouquierHM_of_isSymmetric (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (f : MvPolynomial (Fin n) k) (hf : f.IsSymmetric) :
    lact (rouquierHM k n w) f = ract (rouquierHM k n w) f :=
  lact_eq_ract_rouquierHM k n w hf

/-- Outside the category of the source: the polynomials in two variables over the polynomial ring in
one variable, which acts by `x_1` on the left and by `x_2` on the right, have no Mellit homology in
any tridegree, as there is no element but zero on which the variable acts alike from both sides. -/
theorem mellitHHH_twistedRegular_one_variable_subsingleton (a j b : ℤ) :
    Subsingleton (mellitHHH
      ((twistedRegular ℚ 2 (Equiv.swap 0 1)).restrictVariables fun _ : Fin 1 => 0) a j b) := by
  refine mellitHHH_subsingleton_of_balanced _ _ _ (fun f hf => ?_) a j b
  have h := hf (MvPolynomial.X 0) fun e => by
    rw [MvPolynomial.rename_X, Subsingleton.elim (e 0) 0]
  simp only [lact, ract, polyAct_X] at h
  have key (f : MvPolynomial (Fin 2) ℚ) (hf : MvPolynomial.X 0 * f = MvPolynomial.X 1 * f) :
      f = 0 := by
    rw [← sub_eq_zero, ← sub_mul] at hf
    refine (mul_eq_zero.1 hf).resolve_left (sub_ne_zero.2 fun h0 => ?_)
    exact absurd (MvPolynomial.X_injective h0) (by decide)
  exact key f h

/-- Without variables `V` is zero and nothing is left out: Mellit's homology is the triply graded
homology. -/
theorem nonempty_linearEquiv_mellitHHH_zero_variables (M : BimoduleComplex k 0) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[k] HHH M a j b) := by
  have h : M.restrictVariables (Fin.castLE (Nat.sub_le 0 1)) = M := by
    cases M
    simp only [BimoduleComplex.restrictVariables]
    congr
  have e := mellitHHHEquiv M
    (fun f _ => lact_eq_ract_of_xl_eq_xr M (fun i => i.elim0) f) a j b
  rw [h] at e
  exact ⟨e⟩

/-! ### The regular bimodule -/

/-- Mellit's homology of the regular bimodule: in homological degree zero it consists of the
families of polynomials in `n` variables of degree `a + 2 j` indexed by the `j`-element sets of
the first `n - 1` variables. -/
noncomputable def mellitHHHRegularEquiv (k : Type) [CommRing k] (n : ℕ) (a j : ℤ) :
    mellitHHH (regular k n) a j 0 ≃ₗ[k]
      ({I : Finset (Fin (n - 1)) // (I.card : ℤ) = j} → polyPiece k n (a + 2 * j)) :=
  (mellitHHHEquiv (regular k n) (fun f _ => lact_eq_ract_regular k n f) a j 0).trans
    ((HHH.equivOfSymmetric ((regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1)))
      (fun _ => rfl) rfl a j 0).trans
      (LinearEquiv.piCongrRight fun _ => LinearEquiv.ofEq _ _ (regular_piece_zero k n _)))

/-- Mellit's homology of the regular bimodule vanishes outside homological degree zero. -/
theorem mellitHHH_regular_subsingleton (k : Type) [CommRing k] (n : ℕ) (a j : ℤ) {b : ℤ}
    (hb : b ≠ 0) : Subsingleton (mellitHHH (regular k n) a j b) := by
  have e := HHH.equivOfSymmetric ((regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1)))
    (fun _ => rfl) rfl a j b
  have hbot : ((regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1))).piece
      (a + 2 * j) b = ⊥ := regular_piece_of_ne k n _ hb
  have : Subsingleton ({I : Finset (Fin (n - 1)) // (I.card : ℤ) = j} →
      ((regular k n).restrictVariables (Fin.castLE (Nat.sub_le n 1))).piece (a + 2 * j) b) := by
    rw [hbot]
    infer_instance
  exact ((mellitHHHEquiv (regular k n) (fun f _ => lact_eq_ract_regular k n f) a j b).trans
    e).toEquiv.subsingleton

/-- Mellit's homology of the regular bimodule vanishes in negative Hochschild degrees. -/
theorem mellitHHH_regular_subsingleton_of_neg (k : Type) [CommRing k] (n : ℕ) (a : ℤ) {j : ℤ}
    (hj : j < 0) (b : ℤ) : Subsingleton (mellitHHH (regular k n) a j b) :=
  mellitHHH_subsingleton_of_neg _ a hj b

/-- Mellit's homology of the regular bimodule vanishes unless `a + 2 j` is even and
nonnegative. -/
theorem mellitHHH_regular_subsingleton_of_polyPiece (k : Type) [CommRing k] (n : ℕ) {a j : ℤ}
    (h : polyPiece k n (a + 2 * j) = ⊥) (b : ℤ) :
    Subsingleton (mellitHHH (regular k n) a j b) := by
  by_cases hb : b = 0
  · subst hb
    have e := mellitHHHRegularEquiv k n a j
    have : Subsingleton ({I : Finset (Fin (n - 1)) // (I.card : ℤ) = j} →
        polyPiece k n (a + 2 * j)) := by
      rw [h]
      infer_instance
    exact e.toEquiv.subsingleton
  · exact mellitHHH_regular_subsingleton k n a j hb

/-- The ranks of Mellit's homology of the polynomial ring `R_n` in `n` variables, in all
tridegrees: it is concentrated in homological degree zero, and its rank in Hochschild degree
`j` and internal degree `a`, with `a + 2 j` even and nonnegative, is `C(n - 1, j)` times the
number of monomials of degree `(a + 2 j) / 2` in `n` variables. This is the expansion of
`(1 + a) ^ (n - 1) / (1 - q) ^ n` in the variables `q = Q²`, `a = A Q⁻²`, the value
`(1 - a) ^ (n - 1) / (1 - t) ^ n` of the source. -/
theorem finrank_mellitHHH_regular (k : Type) [CommRing k] [Nontrivial k] (n : ℕ) (a j b : ℤ) :
    Module.finrank k (mellitHHH (regular k n) a j b) =
      if b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a then
        (n - 1).choose j.toNat * Nat.multichoose n ((a + 2 * j) / 2).toNat
      else 0 := by
  split_ifs with h
  · obtain ⟨rfl, hj, ha, hev⟩ := h
    obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj
    obtain ⟨c, hc⟩ := hev
    have hd : 0 ≤ c + (j' : ℤ) := by omega
    obtain ⟨d, hd'⟩ := Int.eq_ofNat_of_zero_le hd
    have ha' : a = 2 * (d : ℤ) - 2 * (j' : ℤ) := by omega
    subst ha'
    have h2 : (2 * (d : ℤ) - 2 * (j' : ℤ) + 2 * (j' : ℤ)) / 2 = (d : ℤ) := by
      rw [show 2 * (d : ℤ) - 2 * (j' : ℤ) + 2 * (j' : ℤ) = 2 * (d : ℤ) by ring]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    have := free_polyPiece k n
    have := finite_polyPiece k n
    rw [(mellitHHHRegularEquiv k n _ _).finrank_eq, Module.finrank_pi_fintype,
      Finset.sum_const, Finset.card_univ, card_finset_card_eq, smul_eq_mul, h2,
      show 2 * (d : ℤ) - 2 * (j' : ℤ) + 2 * (j' : ℤ) = 2 * (d : ℤ) by ring, finrank_polyPiece,
      Int.toNat_natCast, Int.toNat_natCast]
  · have hsub : Subsingleton (mellitHHH (regular k n) a j b) := by
      by_cases hb : b = 0
      · by_cases hj : 0 ≤ j
        · by_cases ha : 0 ≤ a + 2 * j
          · have hodd : Odd (a + 2 * j) := by
              have hne : ¬Even a := fun hev => h ⟨hb, hj, ha, hev⟩
              rw [Int.not_even_iff_odd] at hne
              exact hne.add_even (even_two_mul j)
            exact mellitHHH_regular_subsingleton_of_polyPiece k n
              (polyPiece_eq_bot_of_odd k n hodd) b
          · exact mellitHHH_regular_subsingleton_of_polyPiece k n
              (polyPiece_eq_bot_of_neg k n (not_le.mp ha)) b
        · exact mellitHHH_regular_subsingleton_of_neg k n a (not_le.mp hj) b
      · exact mellitHHH_regular_subsingleton k n a j hb
    exact Module.finrank_zero_of_subsingleton

/-- On one strand Mellit's homology of the trivial braid is the polynomial ring in one
variable, in Hochschild degree zero: its Poincaré series is `1 / (1 - q)`, the normalisation
`1 / (1 - t)` of the source. -/
theorem finrank_mellitHHH_regular_one (k : Type) [CommRing k] [Nontrivial k] (a j b : ℤ) :
    Module.finrank k (mellitHHH (regular k 1) a j b) =
      if b = 0 ∧ j = 0 ∧ 0 ≤ a ∧ Even a then 1 else 0 := by
  rw [finrank_mellitHHH_regular]
  by_cases hj : j = 0
  · subst hj
    simp only [le_refl, mul_zero, add_zero, true_and, Int.toNat_zero, Nat.choose_zero_right,
      Nat.multichoose_one, mul_one]
  · by_cases hj' : 0 ≤ j
    · obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj'
      have hj1 : 1 ≤ j' := by omega
      simp only [hj, false_and, and_false, if_false, Int.toNat_natCast, Nat.sub_self]
      rw [Nat.choose_eq_zero_of_lt hj1, zero_mul, ite_self]
    · simp only [hj, hj', false_and, and_false, if_false]

/-- Mellit's homology of the trivial braid on one strand in tridegree `(0, 0, 0)`: the
constants. -/
theorem finrank_mellitHHH_regular_one_zero :
    Module.finrank ℚ (mellitHHH (regular ℚ 1) 0 0 0) = 1 := by
  rw [finrank_mellitHHH_regular_one]
  norm_num

/-- Mellit's homology of the trivial braid on one strand vanishes in Hochschild degree
one. -/
theorem finrank_mellitHHH_regular_one_hochschild_one :
    Module.finrank ℚ (mellitHHH (regular ℚ 1) (-2) 1 0) = 0 := by
  rw [finrank_mellitHHH_regular_one]
  norm_num

/-- The triply graded homology of the trivial braid on one strand does not vanish in
Hochschild degree one: Mellit's homology is a different invariant. -/
theorem finrank_HHH_regular_one_hochschild_one :
    Module.finrank ℚ (HHH (regular ℚ 1) (-2) 1 0) = 1 := by
  rw [HHH.finrank_regular_eq]
  norm_num

/-- On two strands Mellit's homology of the trivial braid has rank one in Hochschild degree
one and internal degree `-2`: the term `a` of `(1 + a) / (1 - q)²`. -/
theorem finrank_mellitHHH_regular_two_hochschild_one :
    Module.finrank ℚ (mellitHHH (regular ℚ 2) (-2) 1 0) = 1 := by
  rw [finrank_mellitHHH_regular]
  norm_num

/-- On two strands Mellit's homology of the trivial braid has rank two in Hochschild degree
zero and internal degree `2`: the term `2 q` of `(1 + a) / (1 - q)²`. -/
theorem finrank_mellitHHH_regular_two_linear :
    Module.finrank ℚ (mellitHHH (regular ℚ 2) 2 0 0) = 2 := by
  rw [finrank_mellitHHH_regular]
  norm_num

/-- On two strands Mellit's homology of the trivial braid vanishes in Hochschild degree
two, where the triply graded homology has rank one. -/
theorem finrank_mellitHHH_regular_two_hochschild_two :
    Module.finrank ℚ (mellitHHH (regular ℚ 2) (-4) 2 0) = 0 ∧
      Module.finrank ℚ (HHH (regular ℚ 2) (-4) 2 0) = 1 := by
  have h4 : Even (4 : ℤ) := ⟨2, by norm_num⟩
  have h2 : Int.toNat 2 = 2 := rfl
  rw [finrank_mellitHHH_regular, HHH.finrank_regular_eq]
  norm_num [h4, h2, Nat.choose]

/-! ### The literal `Ext` over `R ⊗_{R^S} R` -/

noncomputable section LiteralExt

open CategoryTheory Abelian

/-- The ring `R ⊗_{R^S} R` of the source on two strands. -/
abbrev SymmetricSquare : Type :=
  MvPolynomial (Fin 2) ℚ ⊗[invariants ℚ 2 0] MvPolynomial (Fin 2) ℚ

/-- The multiplication `R ⊗_{R^S} R → R`. -/
def multiplicationHom : SymmetricSquare →+* MvPolynomial (Fin 2) ℚ :=
  (Algebra.TensorProduct.lmul' (invariants ℚ 2 0) (S := MvPolynomial (Fin 2) ℚ)).toRingHom

local instance : Module SymmetricSquare (MvPolynomial (Fin 2) ℚ) := multiplicationHom.toModule

/-- The multiplication `R ⊗_{R^S} R → R` as a map of modules. -/
def multiplicationMap : SymmetricSquare →ₗ[SymmetricSquare] MvPolynomial (Fin 2) ℚ :=
  LinearMap.toSpanSingleton SymmetricSquare (MvPolynomial (Fin 2) ℚ) 1

theorem multiplicationMap_apply (z : SymmetricSquare) :
    multiplicationMap z = multiplicationHom z :=
  mul_one _

theorem multiplicationMap_surjective : Function.Surjective multiplicationMap := fun f =>
  ⟨f ⊗ₜ 1, by rw [multiplicationMap_apply]; simp [multiplicationHom]⟩

/-- The multiplication by `x_1 ⊗ 1 - 1 ⊗ x_1` maps onto the kernel of the multiplication. -/
theorem exists_differenceMap : ∃ d : SymmetricSquare →ₗ[SymmetricSquare]
    LinearMap.ker multiplicationMap,
    Function.Surjective d ∧ ∀ z, (d z : SymmetricSquare) = Crossing.xi ℚ 2 0 (lo 2 0) * z := by
  let d : SymmetricSquare →ₗ[SymmetricSquare] LinearMap.ker multiplicationMap :=
    LinearMap.toSpanSingleton SymmetricSquare (LinearMap.ker multiplicationMap)
      ⟨Crossing.xi ℚ 2 0 (lo 2 0), by
        rw [LinearMap.mem_ker, multiplicationMap_apply]; simp [multiplicationHom, Crossing.xi]⟩
  have hd : ∀ z, (d z : SymmetricSquare) = Crossing.xi ℚ 2 0 (lo 2 0) * z :=
    fun z => mul_comm z _
  refine ⟨d, fun z => ?_, hd⟩
  have hz : mulMap ℚ 2 0 z.1 = 0 :=
    (multiplicationMap_apply z.1).symm.trans (LinearMap.mem_ker.mp z.2)
  have h := Crossing.eq_incl_mulMap_sub ℚ 2 0 z.1
  rw [hz, map_zero, zero_sub] at h
  exact ⟨-Crossing.incl ℚ 2 0 (Crossing.nu ℚ 2 0 z.1),
    (map_neg d _).trans (Subtype.ext ((congrArg Neg.neg (hd _)).trans h.symm))⟩

/-- The element `x_1 ⊗ 1 - 1 ⊗ x_2` turns left multiplication into right multiplication. -/
theorem unitElement_mul_tmul_one (r : MvPolynomial (Fin 2) ℚ) :
    unitElement ℚ 2 0 * (r ⊗ₜ[invariants ℚ 2 0] 1) =
      unitElement ℚ 2 0 * ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] r) := by
  induction r using MvPolynomial.induction_on with
  | C c =>
    have h : (MvPolynomial.C c : MvPolynomial (Fin 2) ℚ) ∈ invariants ℚ 2 0 :=
      (invariants ℚ 2 0).algebraMap_mem c
    rw [tmul_one_eq_one_tmul ℚ 2 0 _ h]
  | add p q hp hq => rw [TensorProduct.add_tmul, TensorProduct.tmul_add, mul_add, mul_add, hp, hq]
  | mul_X p j hp =>
    have hX := X_tmul_one_mul_unitElement ℚ 2 0 j
    rw [show (p * MvPolynomial.X j) ⊗ₜ[invariants ℚ 2 0] (1 : MvPolynomial (Fin 2) ℚ) =
        (p ⊗ₜ[invariants ℚ 2 0] 1) * (MvPolynomial.X j ⊗ₜ[invariants ℚ 2 0] 1) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one],
      show (1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] (p * MvPolynomial.X j) =
        ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] p) *
          ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ[invariants ℚ 2 0] MvPolynomial.X j) by
          rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul],
      ← mul_assoc, hp, mul_right_comm, mul_comm (unitElement ℚ 2 0), hX]
    ring

/-- The element `x_1 ⊗ 1 - 1 ⊗ x_2` kills the kernel of the multiplication. -/
theorem unitElement_mul_eq (z : SymmetricSquare) :
    unitElement ℚ 2 0 * z =
      unitElement ℚ 2 0 * ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ multiplicationHom z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul r s =>
    have h1 : r ⊗ₜ[invariants ℚ 2 0] s = (r ⊗ₜ 1) * ((1 : MvPolynomial (Fin 2) ℚ) ⊗ₜ s) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [h1, ← mul_assoc, unitElement_mul_tmul_one, mul_assoc,
      Algebra.TensorProduct.tmul_mul_tmul, one_mul]
    congr 2
    simp [multiplicationHom]
  | add x y hx hy => rw [mul_add, hx, hy, map_add, TensorProduct.tmul_add, mul_add]

/-- Let `P → M` be surjective with `P` projective. If every linear map from its kernel to `N`
extends to `P`, then `Ext¹(M, N)` is zero. -/
theorem ext_one_subsingleton {S M N P : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P] [Module.Projective S P]
    (g : P →ₗ[S] M) (hg : Function.Surjective g)
    (h : ∀ φ : LinearMap.ker g →ₗ[S] N, ∃ ψ : P →ₗ[S] N, ψ ∘ₗ (LinearMap.ker g).subtype = φ) :
    Subsingleton (Ext (ModuleCat.of S M) (ModuleCat.of S N) 1) := by
  have hS := LinearMap.shortExact_shortComplexKer hg
  have : Projective g.shortComplexKer.X₂ := inferInstanceAs (Projective (ModuleCat.of S P))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ _ hS 0 x
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  obtain ⟨ψ, hψ⟩ := h f.hom
  have hf : f = g.shortComplexKer.f ≫ ModuleCat.ofHom ψ := ModuleCat.hom_ext hψ.symm
  rw [hf, ← Ext.mk₀_comp_mk₀]
  exact hS.extClass_comp_assoc _ (h := add_comm 1 0)

/-- The `Ext¹` over `R ⊗_{R^S} R` of `R` by `R` vanishes on two strands, in every degree,
although `HH(R_2) = (1 - a) R_2` in the source. -/
theorem ext_one_symmetricSquare_subsingleton :
    Subsingleton (Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
      (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ)) 1) := by
  have hne : (MvPolynomial.X (lo 2 0) - MvPolynomial.X (hi 2 0) : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
    rw [sub_ne_zero]
    intro h
    have := MvPolynomial.X_injective h
    simp [lo, hi] at this
  have hK : ∀ φ : LinearMap.ker multiplicationMap →ₗ[SymmetricSquare] MvPolynomial (Fin 2) ℚ,
      φ = 0 := by
    intro φ
    ext1 z
    have hz : multiplicationHom z.1 = 0 :=
      (multiplicationMap_apply z.1).symm.trans (LinearMap.mem_ker.mp z.2)
    have h0 : (unitElement ℚ 2 0) • z = 0 := by
      apply Subtype.ext
      show unitElement ℚ 2 0 * z.1 = 0
      rw [unitElement_mul_eq, hz, TensorProduct.tmul_zero, mul_zero]
    have h1 := congrArg φ h0
    rw [map_smul, map_zero] at h1
    have h2 : multiplicationHom (unitElement ℚ 2 0) * φ z = 0 := h1
    have h3 : multiplicationHom (unitElement ℚ 2 0) =
        MvPolynomial.X (lo 2 0) - MvPolynomial.X (hi 2 0) := by
      simp [multiplicationHom, unitElement]
    rw [h3] at h2
    exact (mul_eq_zero.mp h2).resolve_left hne
  exact ext_one_subsingleton multiplicationMap multiplicationMap_surjective fun φ =>
    ⟨0, (hK φ).symm⟩

/-- The `Ext¹` over `R ⊗_{R^S} R` of `R` by this ring itself, the bimodule `B_1`, vanishes on two
strands, although the source has `HH¹(B_1) = t⁻¹ R` in its `HH¹(T_1)`. -/
theorem ext_one_symmetricSquare_self_subsingleton :
    Subsingleton (Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
      (ModuleCat.of SymmetricSquare SymmetricSquare) 1) := by
  obtain ⟨d, hdsurj, hd⟩ := exists_differenceMap
  refine ext_one_subsingleton multiplicationMap multiplicationMap_surjective fun φ => ?_
  -- `x_1 ⊗ 1 - 1 ⊗ x_2` kills `x_1 ⊗ 1 - 1 ⊗ x_1`, so its image is a multiple of the latter
  have hu : unitElement ℚ 2 0 * φ (d 1) = 0 := by
    have h : unitElement ℚ 2 0 • d 1 = 0 := Subtype.ext <| by
      change unitElement ℚ 2 0 * (d 1).1 = 0
      rw [hd, mul_one, mul_comm, Crossing.xi_mul_unitElement]
    exact (map_smul φ _ _).symm.trans ((congrArg φ h).trans (map_zero φ))
  have hmul : multiplicationHom (φ (d 1)) = 0 := by
    have h := congrArg multiplicationHom hu
    rw [map_mul, map_zero] at h
    refine (mul_eq_zero.mp h).resolve_left fun h0 => ?_
    exact (isRegular_X_sub_X (k := ℚ) (lo_ne_hi 2 0)).ne_zero
      ((Crossing.mulMap_unitElement ℚ 2 0).symm.trans h0)
  obtain ⟨w, hw⟩ := hdsurj ⟨φ (d 1), LinearMap.mem_ker.2 ((multiplicationMap_apply _).trans hmul)⟩
  refine ⟨LinearMap.toSpanSingleton SymmetricSquare SymmetricSquare w, LinearMap.ext fun z => ?_⟩
  obtain ⟨y, rfl⟩ := hdsurj z
  have hy : d y = y • d 1 := by rw [← map_smul, smul_eq_mul, mul_one]
  have hφ : φ (d 1) = Crossing.xi ℚ 2 0 (lo 2 0) * w :=
    (congrArg Subtype.val hw).symm.trans (hd w)
  change (d y).1 * w = φ (d y)
  rw [hd, hy, map_smul, hφ, smul_eq_mul]
  ring

/-- The value in the source from which the literal `Ext`, as we formalise it, differs: on two strands Mellit's homology of
`R` has rank one in Hochschild degree one and internal degree `-2`, while the `Ext¹` over
`R ⊗_{R^S} R` of `R` by `R` is zero in all degrees. -/
theorem mellitHHH_regular_two_ne_literal_ext :
    Module.finrank ℚ (mellitHHH (regular ℚ 2) (-2) 1 0) = 1 ∧
      Subsingleton (Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
        (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ)) 1) :=
  ⟨finrank_mellitHHH_regular_two_hochschild_one, ext_one_symmetricSquare_subsingleton⟩

/-- Let `P → M` be surjective with `P` projective, and let `Q` map onto its kernel. A linear map to
`N` from the kernel of the latter that does not extend to `Q` gives a nonzero element of
`Ext²(M, N)`. -/
theorem ext_two_nontrivial {S M N P Q : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    [Module.Projective S P] (g : P →ₗ[S] M) (hg : Function.Surjective g)
    (d : Q →ₗ[S] LinearMap.ker g) (hd : Function.Surjective d) (φ : LinearMap.ker d →ₗ[S] N)
    (hφ : ∀ ψ : Q →ₗ[S] N, ψ ∘ₗ (LinearMap.ker d).subtype ≠ φ) :
    Nontrivial (Ext (ModuleCat.of S M) (ModuleCat.of S N) 2) := by
  have hS := LinearMap.shortExact_shortComplexKer hg
  have hT := LinearMap.shortExact_shortComplexKer hd
  refine ⟨hS.extClass.comp (hT.extClass.comp (Ext.mk₀ (ModuleCat.ofHom φ)) (add_zero 1))
    (by norm_num), 0, fun h => ?_⟩
  obtain ⟨x, hx⟩ := Ext.contravariant_sequence_exact₁ hS _ _ _ h
  have hx0 : x = 0 := Ext.eq_zero_of_projective (P := ModuleCat.of S P) x
  rw [hx0, Ext.comp_zero] at hx
  obtain ⟨y, hy⟩ := Ext.contravariant_sequence_exact₁ hT _ _ _ hx.symm
  obtain ⟨ψ, rfl⟩ := (Ext.mk₀_bijective _ _).2 y
  rw [Ext.mk₀_comp_mk₀] at hy
  exact hφ ψ.hom (congrArg ModuleCat.Hom.hom ((Ext.mk₀_bijective _ _).1 hy))

/-- Let `P → M` and `Q → ker (P → M)` be surjective with `P` and `Q` projective. If every linear map
to `N` from the kernel of the latter extends to `Q`, then `Ext²(M, N)` is zero. -/
theorem ext_two_subsingleton {S M N P Q : Type} [CommRing S] [AddCommGroup M] [Module S M]
    [AddCommGroup N] [Module S N] [AddCommGroup P] [Module S P] [AddCommGroup Q] [Module S Q]
    [Module.Projective S P] [Module.Projective S Q] (g : P →ₗ[S] M) (hg : Function.Surjective g)
    (d : Q →ₗ[S] LinearMap.ker g) (hd : Function.Surjective d)
    (h : ∀ φ : LinearMap.ker d →ₗ[S] N, ∃ ψ : Q →ₗ[S] N, ψ ∘ₗ (LinearMap.ker d).subtype = φ) :
    Subsingleton (Ext (ModuleCat.of S M) (ModuleCat.of S N) 2) := by
  have hS := LinearMap.shortExact_shortComplexKer hg
  have hT := LinearMap.shortExact_shortComplexKer hd
  have : Projective g.shortComplexKer.X₂ := inferInstanceAs (Projective (ModuleCat.of S P))
  have : Projective d.shortComplexKer.X₂ := inferInstanceAs (Projective (ModuleCat.of S Q))
  refine subsingleton_of_forall_eq 0 fun x => ?_
  obtain ⟨y, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ _ hS 1 x
  obtain ⟨z, rfl⟩ := precomp_extClass_surjective_of_projective_X₂ _ hT 0 y
  obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  obtain ⟨ψ, hψ⟩ := h f.hom
  have hf : f = d.shortComplexKer.f ≫ ModuleCat.ofHom ψ := ModuleCat.hom_ext hψ.symm
  have h0 : hT.extClass.precomp (ModuleCat.of S N) (add_comm 1 0) (Ext.mk₀ f) = 0 := by
    rw [hf, ← Ext.mk₀_comp_mk₀]
    exact hT.extClass_comp_assoc _ (h := add_comm 1 0)
  exact (congrArg (hS.extClass.precomp (ModuleCat.of S N) (add_comm 1 1)) h0).trans (map_zero _)

/-- The `Ext²` over `R ⊗_{R^S} R` of `R` by `R` does not vanish on two strands. -/
theorem ext_two_symmetricSquare_nontrivial :
    Nontrivial (Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
      (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ)) 2) := by
  have hreg := isRegular_X_sub_X (k := ℚ) (lo_ne_hi 2 0)
  obtain ⟨d, hdsurj, hd⟩ := exists_differenceMap
  -- on the elements killed by `x_1 ⊗ 1 - 1 ⊗ x_1` the map `ν` is linear
  have hker : ∀ z : LinearMap.ker d, multiplicationHom z.1 =
      (MvPolynomial.X (lo 2 0) - MvPolynomial.X (hi 2 0)) * Crossing.nu ℚ 2 0 z.1 := fun z =>
    Crossing.mulMap_eq_of_xi_mul_eq_zero ℚ 2 0 ((hd z.1).symm.trans
      (congrArg Subtype.val (LinearMap.mem_ker.mp z.2)))
  let φ : LinearMap.ker d →ₗ[SymmetricSquare] MvPolynomial (Fin 2) ℚ :=
    { toFun := fun z => Crossing.nu ℚ 2 0 z.1
      map_add' := fun z w => map_add _ _ _
      map_smul' := fun a z => by
        apply hreg.left
        change _ * _ = _ * (multiplicationHom a * _)
        rw [← hker (a • z), mul_left_comm, ← hker z]
        exact map_mul multiplicationHom a z.1 }
  refine ext_two_nontrivial multiplicationMap multiplicationMap_surjective d hdsurj φ
    fun ψ hψ => ?_
  have hu : multiplicationHom (unitElement ℚ 2 0) =
      MvPolynomial.X (lo 2 0) - MvPolynomial.X (hi 2 0) := Crossing.mulMap_unitElement ℚ 2 0
  let u : LinearMap.ker d := ⟨unitElement ℚ 2 0, LinearMap.mem_ker.mpr
    (Subtype.ext ((hd _).trans (Crossing.xi_mul_unitElement ℚ 2 0 _)))⟩
  have h1 : φ u = 1 := hreg.left ((hker u).symm.trans (hu.trans (mul_one _).symm))
  have h2 : ψ (unitElement ℚ 2 0) = multiplicationHom (unitElement ℚ 2 0) * ψ 1 :=
    (congrArg ψ (mul_one _).symm).trans (ψ.map_smul (unitElement ℚ 2 0) 1)
  have h3 := congrArg MvPolynomial.constantCoeff
    ((h2.symm.trans (LinearMap.congr_fun hψ u)).trans h1)
  rw [hu] at h3
  simp at h3

/-- The `Ext²` over `R ⊗_{R^S} R` of `R` by this ring itself is zero on two strands. -/
theorem ext_two_symmetricSquare_self_subsingleton :
    Subsingleton (Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
      (ModuleCat.of SymmetricSquare SymmetricSquare) 2) := by
  obtain ⟨d, hdsurj, hd⟩ := exists_differenceMap
  refine ext_two_subsingleton multiplicationMap multiplicationMap_surjective d hdsurj fun φ => ?_
  -- what `x_1 ⊗ 1 - 1 ⊗ x_1` kills are the multiples of `x_1 ⊗ 1 - 1 ⊗ x_2`
  have hker : ∀ z : SymmetricSquare, Crossing.xi ℚ 2 0 (lo 2 0) * z = 0 →
      z = unitElement ℚ 2 0 * Crossing.incl ℚ 2 0 (Crossing.nu ℚ 2 0 z) := fun z hz => by
    refine sub_eq_zero.1 (Crossing.eq_zero_of_xi_mul_eq_zero ℚ 2 0 ?_ ?_)
    · rw [mul_sub, hz, ← mul_assoc, Crossing.xi_mul_unitElement, zero_mul, sub_zero]
    · rw [map_sub, Crossing.mulMap_eq_of_xi_mul_eq_zero ℚ 2 0 hz, mulMap_mul,
        Crossing.mulMap_unitElement, Crossing.incl_apply, mulMap_tmul, mul_one, sub_self]
  let u : LinearMap.ker d := ⟨unitElement ℚ 2 0, LinearMap.mem_ker.mpr
    (Subtype.ext ((hd _).trans (Crossing.xi_mul_unitElement ℚ 2 0 _)))⟩
  have hφu : Crossing.xi ℚ 2 0 (lo 2 0) * φ u = 0 := by
    have h : Crossing.xi ℚ 2 0 (lo 2 0) • u = 0 :=
      Subtype.ext (Crossing.xi_mul_unitElement ℚ 2 0 _)
    exact (map_smul φ _ u).symm.trans ((congrArg φ h).trans (map_zero φ))
  refine ⟨LinearMap.toSpanSingleton SymmetricSquare SymmetricSquare
    (Crossing.incl ℚ 2 0 (Crossing.nu ℚ 2 0 (φ u))), LinearMap.ext fun z => ?_⟩
  have hz : z = Crossing.incl ℚ 2 0 (Crossing.nu ℚ 2 0 z.1) • u := by
    refine Subtype.ext ((hker z.1 ?_).trans (mul_comm _ _))
    exact (hd z.1).symm.trans (congrArg Subtype.val (LinearMap.mem_ker.mp z.2))
  rw [hz, map_smul, map_smul]
  exact congrArg _ (hker _ hφu).symm

/-- **The literal `Ext`, as we formalise it, gives the unknot a different homology.** On two strands the multiplication
`B_1 → R`, the complex of the braid `σ_1`, does not map `Ext²(R, B_1)` onto `Ext²(R, R)`, over
`R ⊗_{R^S} R`: on this reading the homology of this complex in Hochschild degree two would not vanish, which differs from the
value `HHH(T_1) = 1 / (1 - t)` in the source, which lies in Hochschild degree zero. -/
theorem not_surjective_ext_two_crossing :
    ¬Function.Surjective fun x : Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
      (ModuleCat.of SymmetricSquare SymmetricSquare) 2 =>
        x.comp (Ext.mk₀ (ModuleCat.ofHom multiplicationMap)) (add_zero 2) := fun h => by
  have := ext_two_symmetricSquare_self_subsingleton
  have := ext_two_symmetricSquare_nontrivial
  exact not_subsingleton _ h.subsingleton

/-- The two-strand discrepancy in Hochschild degree two: Mellit's homology of `R` vanishes there,
in every internal and homological degree, while the `Ext²` over `R ⊗_{R^S} R` of `R` by `R` does
not. -/
theorem mellitHHH_regular_two_hochschild_two_ne_literal_ext :
    (∀ a b : ℤ, Subsingleton (mellitHHH (regular ℚ 2) a 2 b)) ∧
      Nontrivial (Ext (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ))
        (ModuleCat.of SymmetricSquare (MvPolynomial (Fin 2) ℚ)) 2) :=
  ⟨fun a b => mellitHHH_subsingleton_of_gt _ a (by norm_num) b, ext_two_symmetricSquare_nontrivial⟩

end LiteralExt

/-! ### A bimodule whose two actions differ -/

/-- The variables that are kept act on each side as they did: the polynomial ring in two
variables whose right action is twisted by the transposition has no Mellit homology in
Hochschild degree zero, in any bidegree, because no nonzero polynomial `f` satisfies
`x_0 f = f x_0`, the right-hand side being `x_1 f`. The regular bimodule, which has the same
underlying graded module, has the polynomial ring itself there. -/
theorem mellitHHH_zero_twistedRegular_subsingleton (a b : ℤ) :
    Subsingleton (mellitHHH (twistedRegular ℚ 2 (Equiv.swap 0 1)) a 0 b) := by
  have hd : ((twistedRegular ℚ 2 (Equiv.swap 0 1)).restrictVariables
      (Fin.castLE (Nat.sub_le 2 1))).d = 0 := rfl
  have e1 := HHH.equivOfD _ hd a 0 b
  have e2 := ((twistedRegular ℚ 2 (Equiv.swap 0 1)).restrictVariables
    (Fin.castLE (Nat.sub_le 2 1))).hochschildCohomologyZeroEquiv a b
  have key : ∀ f : MvPolynomial (Fin 2) ℚ,
      MvPolynomial.X 0 * f = MvPolynomial.X 1 * f → f = 0 := by
    intro f h0
    have h1 : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) * f = 0 := by
      rw [sub_mul, h0, sub_self]
    have h2 : (MvPolynomial.X 0 - MvPolynomial.X 1 : MvPolynomial (Fin 2) ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      intro h
      exact absurd (MvPolynomial.X_injective h) (by decide)
    exact (mul_eq_zero.mp h1).resolve_left h2
  have hc : ((twistedRegular ℚ 2 (Equiv.swap 0 1)).restrictVariables
      (Fin.castLE (Nat.sub_le 2 1))).center a b = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [mem_center] at hf
    rw [Submodule.mem_bot]
    exact key f (hf.2 0)
  rw [hc] at e2
  exact ((mellitHHHEquiv _ (lact_eq_ract_twistedRegular ℚ 2 (Equiv.swap 0 1)) a 0 b).trans
    (e1.trans e2)).toEquiv.subsingleton

/-! ### Homotopy invariance -/

/-- A homomorphism of bimodules stays one between the restricted complexes. -/
theorem isHom_restrictVariables (f : Fin m → Fin n) {M N : BimoduleComplex k n} {q : ℤ}
    {g : M.carrier →ₗ[k] N.carrier} (hg : M.IsHom N q g) :
    (M.restrictVariables f).IsHom (N.restrictVariables f) q g :=
  ⟨fun i => hg.1 (f i), fun i => hg.2.1 (f i), hg.2.2⟩

/-- Homotopy equivalent complexes have homotopy equivalent restrictions. -/
theorem homotopyEquivalent_restrictVariables (f : Fin m → Fin n) {M N : BimoduleComplex k n}
    (e : M.HomotopyEquivalent N) :
    (M.restrictVariables f).HomotopyEquivalent (N.restrictVariables f) := by
  obtain ⟨g, g', h, h', hg, hgd, hg', hgd', hh, hh', e1, e2⟩ := e
  exact ⟨g, g', h, h', isHom_restrictVariables f hg, hgd, isHom_restrictVariables f hg', hgd',
    isHom_restrictVariables f hh, isHom_restrictVariables f hh', e1, e2⟩

/-- Homotopy equivalent complexes in the category of the source have isomorphic Mellit homology
in every tridegree. -/
theorem nonempty_linearEquiv_mellitHHH {M N : BimoduleComplex k n}
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f)
    (hN : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact N f = ract N f)
    (e : M.HomotopyEquivalent N) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[k] mellitHHH N a j b) := by
  obtain ⟨e'⟩ := (homotopyEquivalent_restrictVariables (Fin.castLE (Nat.sub_le n 1))
    e).nonempty_linearEquiv_HHH a j b
  exact ⟨(mellitHHHEquiv M hM a j b).trans (e'.trans (mellitHHHEquiv N hN a j b).symm)⟩

/-- The shift `Q^c T^d` of a complex in the category of the source moves its Mellit homology by `c`
in the internal and by `d` in the homological degree. -/
theorem nonempty_linearEquiv_mellitHHH_shift {M : BimoduleComplex k n}
    (hM : ∀ f : MvPolynomial (Fin n) k, f.IsSymmetric → lact M f = ract M f) (c d a j b : ℤ) :
    Nonempty (mellitHHH (M.shift c d) a j b ≃ₗ[k] mellitHHH M (a - c) j (b - d)) := by
  obtain ⟨e⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    (M.restrictVariables (Fin.castLE (Nat.sub_le n 1))) c d a j b
  exact ⟨(mellitHHHEquiv (M.shift c d) hM a j b).trans
    (e.trans (mellitHHHEquiv M hM (a - c) j (b - d)).symm)⟩

/-- Mellit's homology of the Rouquier complex of a braid word depends only on the braid: two
words of the same braid give isomorphic Mellit homology in every tridegree. -/
theorem nonempty_linearEquiv_mellitHHH_rouquierHM (k : Type) [CommRing k] (n : ℕ)
    (w w' : List (Fin (n - 1) × Bool))
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w'))
    (a j b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k n w) a j b ≃ₗ[k] mellitHHH (rouquierHM k n w') a j b) :=
  nonempty_linearEquiv_mellitHHH (fun _ => lact_eq_ract_rouquierHM k n w)
    (fun _ => lact_eq_ract_rouquierHM k n w')
    (homotopyEquivalent_rouquierHM_of_mk_eq k n w w' h) a j b

/-- Mellit's homology of the Rouquier complex of the empty word on one strand is the
polynomial ring in one variable: its Poincaré series is `1 / (1 - q)`. -/
theorem finrank_mellitHHH_rouquierHM_nil (a j b : ℤ) :
    Module.finrank ℚ (mellitHHH (rouquierHM ℚ 1 []) a j b) =
      if b = 0 ∧ j = 0 ∧ 0 ≤ a ∧ Even a then 1 else 0 :=
  finrank_mellitHHH_regular_one ℚ a j b

/-- The complex `R → R` given by the identity of the polynomial ring is contractible, so
Mellit's triply graded homology of it vanishes in every tridegree, although the Hochschild
cohomology of its terms does not: the homology of the complex is taken. -/
theorem mellitHHH_identityCone_subsingleton (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Subsingleton (mellitHHH (identityCone k n) a j b) := by
  have := HHH.subsingleton_of_contraction
    (M := (identityCone k n).restrictVariables (Fin.castLE (Nat.sub_le n 1)))
    (identityConeHomotopy k n) (isHom_restrictVariables _ (isHom_identityConeHomotopy k n))
    (identityCone_d_comp_homotopy k n) a j b
  exact (mellitHHHEquiv (identityCone k n)
    (fun f _ => lact_eq_ract_of_xl_eq_xr (identityCone k n) (fun _ => rfl) f)
    a j b).toEquiv.subsingleton

/-! ### Comparison with the triply graded homology -/

/-- The triply graded homology of the polynomial ring in `n ≥ 1` variables is the sum of two
copies of Mellit's homology, the second one shifted by `a = A Q⁻²`: the factor `1 + a` by
which the two normalisations differ. -/
theorem finrank_HHH_regular_eq_add (k : Type) [CommRing k] [Nontrivial k] {n : ℕ} (hn : 1 ≤ n)
    (a j b : ℤ) :
    Module.finrank k (HHH (regular k n) a j b) =
      Module.finrank k (mellitHHH (regular k n) a j b) +
        Module.finrank k (mellitHHH (regular k n) (a + 2) (j - 1) b) := by
  obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  rw [HHH.finrank_regular_eq, finrank_mellitHHH_regular, finrank_mellitHHH_regular,
    show a + 2 + 2 * (j - 1) = a + 2 * j by ring, Nat.add_sub_cancel]
  have hev : Even (a + 2) ↔ Even a := by
    rw [Int.even_add]
    simp
  by_cases h : b = 0 ∧ 0 ≤ a + 2 * j ∧ Even a
  · obtain ⟨hb, ha, he⟩ := h
    by_cases hj : 0 ≤ j
    · obtain ⟨j', rfl⟩ := Int.eq_ofNat_of_zero_le hj
      cases j' with
      | zero =>
        simp [hb, he]
      | succ j' =>
        have h1 : (0 : ℤ) ≤ ((j' + 1 : ℕ) : ℤ) - 1 := by push_cast; omega
        have h2 : (((j' + 1 : ℕ) : ℤ) - 1).toNat = j' := by push_cast; omega
        rw [if_pos ⟨hb, hj, ha, he⟩, if_pos ⟨hb, hj, ha, he⟩, if_pos ⟨hb, h1, ha, hev.mpr he⟩,
          h2, Int.toNat_natCast, Nat.choose_succ_succ']
        ring
    · have h1 : ¬0 ≤ j - 1 := by omega
      rw [if_neg (fun h => hj h.2.1), if_neg (fun h => hj h.2.1), if_neg (fun h => h1 h.2.1)]
  · rw [if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.2.2⟩),
      if_neg (fun h' => h ⟨h'.1, h'.2.2.1, h'.2.2.2⟩),
      if_neg (fun h' => h ⟨h'.1, h'.2.2.1, hev.mp h'.2.2.2⟩)]

/-- The triply graded homology of the Rouquier complex of a braid word, on any number of strands
and in every tridegree, is the sum of two copies of its Mellit homology, the second with the
Hochschild degree raised by one and the internal degree lowered by two: the Poincaré series of
the triply graded homology is that of Mellit's homology times `1 + a`, `a = A Q⁻²`. -/
theorem nonempty_linearEquiv_HHH_prod_mellitHHH_rouquier (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n + 1 - 1) × Bool)) (a j b : ℤ) :
    Nonempty (HHH (rouquierHM k (n + 1) w) a j b ≃ₗ[k]
      mellitHHH (rouquierHM k (n + 1) w) a j b ×
        mellitHHH (rouquierHM k (n + 1) w) (a + 2) (j - 1) b) :=
  nonempty_linearEquiv_HHH_prod_mellitHHH_rouquierHM k n w a j b

/-- In Hochschild degree zero Mellit's homology of the Rouquier complex of a braid word is its
triply graded homology: the sum of the variables acts in the same way on both sides, so an
element that commutes with all the variables but the last commutes with all of them. -/
theorem nonempty_linearEquiv_mellitHHH_zero_HHH (k : Type) [CommRing k] (n : ℕ)
    (w : List (Fin (n - 1) × Bool)) (a b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k n w) a 0 b ≃ₗ[k] HHH (rouquierHM k n w) a 0 b) :=
  nonempty_linearEquiv_mellitHHH_zero_rouquierHM k n w a b

/-- On two strands Mellit's homology of the Rouquier complex of a braid word in Hochschild
degree one is its triply graded homology in Hochschild degree two, with the shift by
`a = A Q⁻²`: the factor `1 + a` again. -/
theorem nonempty_linearEquiv_mellitHHH_one_HHH (k : Type) [CommRing k]
    (w : List (Fin (2 - 1) × Bool)) (a b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k 2 w) a 1 b ≃ₗ[k] HHH (rouquierHM k 2 w) (a - 2) 2 b) :=
  nonempty_linearEquiv_mellitHHH_one_rouquierHM k w a b

/-! ### The category of the source -/

theorem mellitHHH_of_symmetric_balanced (M : BimoduleComplex k (n + 1))
    (hM : ∀ f : MvPolynomial (Fin (n + 1)) k, f.IsSymmetric → lact M f = ract M f)
    (p : Fin (n + 1)) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[k] HHH (M.restrictVariables p.succAbove) a j b) ∧
      Nonempty (HHH M a j b ≃ₗ[k] mellitHHH M a j b × mellitHHH M (a + 2) (j - 1) b) := by
  exact ⟨BimoduleComplex.nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove M hM p a j b,
    BimoduleComplex.nonempty_linearEquiv_HHH_prod_mellitHHH M hM a j b⟩

/-- The homogeneous parts of an element on which the symmetric polynomials act alike from both
sides are such elements too, as the homogeneous parts of a symmetric polynomial are symmetric. -/
theorem proj_mem_balancedPart (M : BimoduleComplex k n) (p : ℤ × ℤ) {m : M.carrier}
    (hm : m ∈ M.balancedPart) :
    Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal p m ∈ M.balancedPart := by
  intro f hf
  have shift (e : ℤ) (T : Module.End k M.carrier)
      (hT : ∀ a b v, v ∈ M.piece a b → T v ∈ M.piece (a + e) b) (v : M.carrier) :
      Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal (p.1 + e, p.2) (T v) =
        T (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal p v) := by
    refine Internal.induction_of_isInternal _ M.isInternal
      (motive := fun v => Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal
        (p.1 + e, p.2) (T v) = T (Internal.proj _ M.isInternal p v)) (by simp) (fun q v hv => ?_)
      (fun v w hv hw => by simp only [map_add, hv, hw]) v
    rcases eq_or_ne p q with rfl | hpq
    · rw [Internal.proj_of_mem _ M.isInternal hv,
        Internal.proj_of_mem _ M.isInternal (i := (p.1 + e, p.2)) (hT _ _ _ hv)]
    · rw [Internal.proj_of_mem_ne _ M.isInternal hpq hv, map_zero]
      refine Internal.proj_of_mem_ne _ M.isInternal (j := (q.1 + e, q.2)) (fun h => hpq ?_)
        (hT _ _ _ hv)
      exact Prod.ext (add_right_cancel (Prod.ext_iff.1 h).1) (Prod.ext_iff.1 h).2
  rw [← MvPolynomial.sum_homogeneousComponent f, map_sum, map_sum, LinearMap.sum_apply,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  have hs : (MvPolynomial.homogeneousComponent d f).IsSymmetric := fun e => by
    rw [MvPolynomial.rename_homogeneousComponent, hf e]
  have hp : MvPolynomial.homogeneousComponent d f ∈ polyPiece k n (2 * d) := by
    refine (mem_polyPiece_iff k n).2 fun e he => ?_
    rw [MvPolynomial.coeff_homogeneousComponent] at he
    rw [(ite_ne_right_iff.1 he).1]
  rw [← shift (2 * d) (lact M _) (fun a b v hv => polyAct_mem M.xl M.xl_comm (M.piece · b)
      (fun i a => M.xl_mem i a b) hp hv), hm _ hs,
    shift (2 * d) (ract M _) (fun a b v hv => polyAct_mem M.xr M.xr_comm (M.piece · b)
      (fun i a => M.xr_mem i a b) hp hv)]

/-- The part of a complex on which the symmetric polynomials act alike from both sides, with the
actions of the variables, the degrees and the differential of the complex. -/
noncomputable def balancedComplex (M : BimoduleComplex k n) : BimoduleComplex k n where
  carrier := M.balancedPart
  xl i := (M.xl i).restrict fun _ => M.map_mem_balancedPart (M.xl i) (M.xl_comm_apply i)
    (M.xl_xr_comm_apply i)
  xr i := (M.xr i).restrict fun _ => M.map_mem_balancedPart (M.xr i)
    (fun j m => (M.xl_xr_comm_apply j i m).symm) (M.xr_comm_apply i)
  xl_comm i j := LinearMap.ext fun m => Subtype.ext (M.xl_comm_apply i j m)
  xr_comm i j := LinearMap.ext fun m => Subtype.ext (M.xr_comm_apply i j m)
  xl_xr_comm i j := LinearMap.ext fun m => Subtype.ext (M.xl_xr_comm_apply i j m)
  piece a b := (M.piece a b).comap M.balancedPart.subtype
  isInternal := by
    let π (p : ℤ × ℤ) := (Internal.proj (fun p : ℤ × ℤ => M.piece p.1 p.2) M.isInternal p).restrict
      (p := M.balancedPart) (q := M.balancedPart) fun _ => proj_mem_balancedPart M p
    refine Internal.isInternal_of_proj _ (eq_top_iff.2 fun m _ => ?_) π
      (fun p m hm => Subtype.ext (Internal.proj_of_mem _ M.isInternal hm))
      fun p q hpq m hm => Subtype.ext (Internal.proj_of_mem_ne _ M.isInternal hpq hm)
    obtain ⟨s, hs⟩ := Internal.exists_finset_sum_proj _ M.isInternal (m : M.carrier)
    rw [show m = ∑ p ∈ s, π p m from Subtype.ext (by rw [Submodule.coe_sum]; exact hs)]
    exact sum_mem fun p _ => Submodule.mem_iSup_of_mem p (Internal.proj_mem _ M.isInternal p _)
  xl_mem i a b m := M.xl_mem i a b m
  xr_mem i a b m := M.xr_mem i a b m
  d := M.balancedD
  d_xl i := LinearMap.ext fun m => Subtype.ext (M.d_xl_apply i m)
  d_xr i := LinearMap.ext fun m => Subtype.ext (M.d_xr_apply i m)
  d_mem a b m := M.d_mem a b m
  d_comp_d := LinearMap.ext fun m => Subtype.ext (M.d_d_apply m)

/-- The value outside the category of the source. Every complex has a largest part on which the
symmetric polynomials act alike from both sides, a complex in that category, and the Mellit homology
of the complex is that of this part. -/
theorem nonempty_linearEquiv_mellitHHH_balancedComplex (M : BimoduleComplex k n) (a j b : ℤ) :
    (∀ f : MvPolynomial (Fin n) k, f.IsSymmetric →
      lact (balancedComplex M) f = ract (balancedComplex M) f) ∧
      Nonempty (mellitHHH (balancedComplex M) a j b ≃ₗ[k] mellitHHH M a j b) := by
  let N := balancedComplex M
  have hl (f : MvPolynomial (Fin n) k) (m : N.carrier) : (lact N f m).1 = lact M f m.1 :=
    comp_lact N M M.balancedPart.subtype (fun _ _ => rfl) f m
  have hr (f : MvPolynomial (Fin n) k) (m : N.carrier) : (ract N f m).1 = ract M f m.1 :=
    comp_ract N M M.balancedPart.subtype (fun _ _ => rfl) f m
  have hN : N.balancedPart = ⊤ := eq_top_iff.2 fun m _ f hf => Subtype.ext (by
    rw [hl, hr, m.2 f hf])
  refine ⟨fun f hf => LinearMap.ext fun m => (hN ▸ Submodule.mem_top : m ∈ N.balancedPart) f hf, ?_⟩
  let e : N.balancedPart ≃ₗ[k] M.balancedPart := LinearEquiv.ofTop _ hN
  let E : N.MellitCochains ≃ₗ[k] M.MellitCochains := LinearEquiv.piCongrRight fun p =>
    LinearEquiv.alternatingMapCongrRight e
  have he (v : mellitSpace k n) (m : N.balancedPart) :
      e (N.mellitTheta v m) = M.mellitTheta v (e m) := by
    induction v using Submodule.Quotient.induction_on with
    | _ c =>
      refine Subtype.ext ?_
      rw [coe_mellitTheta_mk]
      exact (congrArg Subtype.val (coe_mellitTheta_mk N c m)).trans
        (map_sum M.balancedPart.subtype _ _)
  have hD (φ : N.MellitCochains) : M.mellitD (E φ) = E (N.mellitD φ) := by
    funext p
    cases p with
    | zero => exact (congrFun (map_zero E) 0).symm
    | succ p =>
      ext v
      change ((∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • M.mellitTheta (v i) (e (φ p (i.removeNth v))) :
        M.balancedPart) : M.carrier) = e (∑ i : Fin (p + 1), (-1) ^ (i : ℕ) •
          N.mellitTheta (v i) (φ p (i.removeNth v)))
      simp only [map_sum, map_zsmul, he]
  have hC (j b : ℤ) : (N.mellitCochain a j b).map E.toLinearMap = M.mellitCochain a j b := by
    ext φ
    constructor
    · rintro ⟨φ, hφ, rfl⟩ p
      refine ⟨(hφ p).1, fun hp => ?_⟩
      change LinearEquiv.alternatingMapCongrRight e (φ p) = 0
      rw [(hφ p).2 hp, map_zero]
    · intro hφ
      refine ⟨E.symm φ, fun p => ⟨(hφ p).1, fun hp => ?_⟩, E.apply_symm_apply φ⟩
      change (LinearEquiv.alternatingMapCongrRight e).symm (φ p) = 0
      rw [(hφ p).2 hp, map_zero]
  let F (b : ℤ) : N.mellitHochschildCohomology a j b ≃ₗ[k] M.mellitHochschildCohomology a j b :=
    subquotientEquiv E _ _ _ _
      (by
        unfold mellitCocycle
        rw [Submodule.map_inf _ E.injective, hC, map_ker_of_comm E E _ _ hD])
      (by
        unfold mellitCoboundary
        rw [← hC, ← Submodule.map_comp, ← Submodule.map_comp]
        exact congrArg (Submodule.map · _) (LinearMap.ext fun φ => (hD φ).symm))
  have hF (b b' : ℤ) (h : b + 1 = b') (x : N.mellitHochschildCohomology a j b) :
      M.mellitHochschildMap a j b b' h (F b x) = F b' (N.mellitHochschildMap a j b b' h x) := by
    obtain ⟨φ, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl
  exact ⟨(mellitHHHHomologyEquiv N a j b).trans ((subquotientEquiv (F b) _ _ _ _
    (map_ker_of_comm (F b) (F (b + 1)) _ _ (hF b (b + 1) rfl))
    (map_range_of_comm (F (b - 1)) (F b) _ _ (hF (b - 1) b (sub_add_cancel b 1)))).trans
      (mellitHHHHomologyEquiv M a j b).symm)⟩

/-! ### One crossing on two strands -/

/-- Mellit's homology of the braid `σ_1` on two strands, whose closure is the unknot: it is
free of rank one in the tridegrees `Q ^ a` with `a` even and nonnegative, and zero elsewhere.
Its Poincaré series is `1 / (1 - q)`, the value `HHH(T_1) = 1 / (1 - t)` of the source. -/
theorem finrank_mellitHHH_rouquierHM_crossing (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (mellitHHH (rouquierHM k 2 [(0, true)]) a j b) =
      if b = 0 ∧ j = 0 ∧ 0 ≤ a ∧ Even a then 1 else 0 := by
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_zero_rouquierHM k 2 [(0, true)] a b
    rw [e.finrank_eq, Crossing.finrank_HHH_rouquierHM_crossing]
    simp
  · by_cases h1 : j = 1
    · subst h1
      obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_one_rouquierHM k [(0, true)] a b
      rw [e.finrank_eq, Crossing.finrank_HHH_rouquierHM_crossing]
      simp
    · have : Subsingleton (mellitHHH (rouquierHM k 2 [(0, true)]) a j b) := by
        rcases lt_or_gt_of_ne h0 with hj | hj
        · exact mellitHHH_subsingleton_of_neg _ a hj b
        · exact mellitHHH_subsingleton_of_gt _ a (by norm_num; omega) b
      rw [Module.finrank_zero_of_subsingleton, if_neg (fun h => h0 h.2.1)]

/-- The source's equality `HHH(T_1) = HHH(R_1)`: Mellit's homology of the braid `σ_1` on two
strands is that of the trivial braid on one strand, without any shift. -/
theorem finrank_mellitHHH_rouquierHM_crossing_eq (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (mellitHHH (rouquierHM k 2 [(0, true)]) a j b) =
      Module.finrank k (mellitHHH (regular k 1) a j b) := by
  rw [finrank_mellitHHH_rouquierHM_crossing, finrank_mellitHHH_regular_one]

/-- Mellit's homology of the braid `σ_1⁻¹` on two strands: it is free of rank one in the
tridegrees `Q ^ a A T` with `a` even and `a ≥ -4`, and zero elsewhere.  Its Poincaré series is
`Q⁻⁴ A T / (1 - Q²) = a q^{-1/2} t^{1/2} / (1 - q)`, the value
`HHH(T_1⁻¹) = a q^{1/2} t^{-1/2} / (1 - t)` of the source in its variables. -/
theorem finrank_mellitHHH_rouquierHM_inverse_crossing (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (mellitHHH (rouquierHM k 2 [(0, false)]) a j b) =
      if b = 1 ∧ j = 1 ∧ -4 ≤ a ∧ Even a then 1 else 0 := by
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_zero_rouquierHM k 2 [(0, false)] a b
    rw [e.finrank_eq, Crossing.finrank_HHH_rouquierHM_inverse_crossing]
    simp
  · by_cases h1 : j = 1
    · subst h1
      obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_one_rouquierHM k [(0, false)] a b
      rw [e.finrank_eq, Crossing.finrank_HHH_rouquierHM_inverse_crossing]
      have hev : Even (a - 2) ↔ Even a := by
        rw [Int.even_sub]
        simp
      refine if_congr ?_ rfl rfl
      constructor
      · rintro ⟨hb, -, ha, he⟩
        exact ⟨hb, rfl, by omega, hev.mp he⟩
      · rintro ⟨hb, -, ha, he⟩
        exact ⟨hb, Or.inr rfl, by omega, hev.mpr he⟩
    · have : Subsingleton (mellitHHH (rouquierHM k 2 [(0, false)]) a j b) := by
        rcases lt_or_gt_of_ne h0 with hj | hj
        · exact mellitHHH_subsingleton_of_neg _ a hj b
        · exact mellitHHH_subsingleton_of_gt _ a (by norm_num; omega) b
      rw [Module.finrank_zero_of_subsingleton, if_neg (fun h => h1 h.2.1)]

/-- The source's equality `P(T_1) = P(T_1⁻¹)`: Mellit's homology of the braid `σ_1⁻¹` on two
strands is that of the braid `σ_1` shifted by `Q⁻⁴ A T`, the monomial
`a q^{1/2} t^{-1/2}` of the source. -/
theorem finrank_mellitHHH_rouquierHM_inverse_crossing_eq (k : Type) [CommRing k] [Nontrivial k]
    (a j b : ℤ) :
    Module.finrank k (mellitHHH (rouquierHM k 2 [(0, false)]) a j b) =
      Module.finrank k (mellitHHH (rouquierHM k 2 [(0, true)]) (a + 4) (j - 1) (b - 1)) := by
  rw [finrank_mellitHHH_rouquierHM_inverse_crossing, finrank_mellitHHH_rouquierHM_crossing]
  have hev : Even (a + 4) ↔ Even a := by
    rw [Int.even_add]
    have h4 : Even (4 : ℤ) := ⟨2, by norm_num⟩
    simp [h4]
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hb, hj, ha, he⟩
    exact ⟨by omega, by omega, by omega, hev.mpr he⟩
  · rintro ⟨hb, hj, ha, he⟩
    exact ⟨by omega, by omega, by omega, hev.mp he⟩

/-- Mellit's homology of the braid `σ_1` on two strands in tridegree `(0, 0, 0)`. -/
theorem finrank_mellitHHH_rouquierHM_crossing_zero :
    Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 [(0, true)]) 0 0 0) = 1 := by
  rw [finrank_mellitHHH_rouquierHM_crossing]
  norm_num

/-- In Hochschild degree one Mellit's homology of the braid `σ_1` on two strands vanishes,
where its triply graded homology has rank one. -/
theorem finrank_mellitHHH_rouquierHM_crossing_hochschild_one :
    Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 [(0, true)]) (-2) 1 0) = 0 ∧
      Module.finrank ℚ (HHH (rouquierHM ℚ 2 [(0, true)]) (-2) 1 0) = 1 := by
  have h2 : Even (-2 : ℤ) := ⟨-1, by norm_num⟩
  rw [finrank_mellitHHH_rouquierHM_crossing, Crossing.finrank_HHH_rouquierHM_crossing]
  norm_num [h2]

/-- The lowest class of Mellit's homology of the braid `σ_1⁻¹` on two strands, in tridegree
`Q⁻⁴ A T`. -/
theorem finrank_mellitHHH_rouquierHM_inverse_crossing_lowest :
    Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 [(0, false)]) (-4) 1 1) = 1 := by
  have h4 : Even (-4 : ℤ) := ⟨-2, by norm_num⟩
  rw [finrank_mellitHHH_rouquierHM_inverse_crossing]
  norm_num [h4]

/-- Mellit's homology of the braid `σ_1⁻¹` on two strands vanishes in homological degree
zero. -/
theorem finrank_mellitHHH_rouquierHM_inverse_crossing_zero :
    Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 [(0, false)]) 0 0 0) = 0 := by
  rw [finrank_mellitHHH_rouquierHM_inverse_crossing]
  norm_num

/-! ### The bimodule `B_1` on two strands and the Koszul complex of the source -/

/-- On two strands the symmetric polynomials are the invariants of the transposition, so that
`R ⊗_{R^S} R` is the module of `B_1`. The operator `m ↦ x_1 m - m x_1` on it, the map with which
the Koszul complex of the source on `V` ends, kills the element `x_1 ⊗ 1 - 1 ⊗ x_2`. -/
theorem theta_unitElement (k : Type) [CommRing k] :
    (soergel k 2 0).theta 0 (unitElement k 2 0) = 0 := by
  have h := X_tmul_one_mul_unitElement k 2 0 0
  change (MvPolynomial.X 0 ⊗ₜ[invariants k 2 0] (1 : MvPolynomial (Fin 2) k)) *
      unitElement k 2 0 -
    ((1 : MvPolynomial (Fin 2) k) ⊗ₜ[invariants k 2 0] MvPolynomial.X 0) * unitElement k 2 0 = 0
  rw [h, sub_self]

/-- The element `x_1 ⊗ 1 - 1 ⊗ x_2` of `R ⊗_{R^S} R` on two strands is not zero: the
multiplication map sends it to `x_1 - x_2`. With `theta_unitElement`, the operator
`m ↦ x_1 m - m x_1` is not injective on `R ⊗_{R^S} R`, so that the Koszul complex of the source
on `V`, which on two strands is this operator followed by the multiplication onto `R`, is not
exact: it is not a resolution of `R` over `R ⊗_{R^S} R`. -/
theorem unitElement_ne_zero (k : Type) [CommRing k] [Nontrivial k] : unitElement k 2 0 ≠ 0 := by
  intro h
  have h1 : mulMap k 2 0 (unitElement k 2 0) = 0 := by rw [h, map_zero]
  rw [unitElement, map_sub, mulMap_tmul, mulMap_tmul, mul_one, one_mul, sub_eq_zero] at h1
  have := MvPolynomial.X_injective h1
  simp [lo, hi] at this

/-- Mellit's homology of the bimodule `B_1` on two strands has rank one in Hochschild degree
one and internal degree `-3`, where the class of `1 ⊗ 1` lies: the lowest part of the value
`HH¹(B_1) = t⁻¹ R` that the source uses in its `HH¹(T_1)`. The `Ext¹` over `R ⊗_{R^S} R`, which is
`B_1` up to a shift, vanishes there. -/
theorem finrank_mellitHHH_soergel_hochschild_one :
    Module.finrank ℚ (mellitHHH (soergel ℚ 2 0) (-3) 1 0) = 1 := by
  obtain ⟨e⟩ := BimoduleComplex.nonempty_linearEquiv_mellitHHH_one (soergel ℚ 2 0)
    (fun _ => lact_eq_ract_soergel ℚ 2 0) (-3) 0
  rw [e.finrank_eq, (HHH.equivOfD (soergel ℚ 2 0) rfl _ _ _).finrank_eq,
    Crossing.finrank_hochschildCohomology_soergel, HHH.finrank_regular_eq,
    Crossing.finrank_HHH_negativeHM]
  have h6 : Even (-6 : ℤ) := ⟨-3, by norm_num⟩
  norm_num [h6]

/-- The ranks of the Hochschild cohomology of `R_n`: in Hochschild degree `j` there are
`C(n - 1, j)` copies of `R_n`, with the internal degree lowered by `2 j`. This is the value
`HH(R_n) = (1 - a) ^ (n - 1) R_n` of the source. -/
theorem finrank_hochschildCohomology_regular (k : Type) [CommRing k] [Nontrivial k] (n : ℕ)
    (a j b : ℤ) : Module.finrank k (Mellit.hochschildCohomology (regular k n) a j b) =
      if b = 0 ∧ 0 ≤ j ∧ 0 ≤ a + 2 * j ∧ Even a then
        (n - 1).choose j.toNat * Nat.multichoose n ((a + 2 * j) / 2).toNat
      else 0 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_hochschildCohomology (regular k n) rfl a j b
  rw [← e.finrank_eq, finrank_mellitHHH_regular]

/-- The Hochschild cohomology of degree zero of the bimodule `B_1` on two strands, in every internal
degree `a`: it has the rank of the polynomials in two variables of degree `a - 1`, the number of
monomials in two variables with `(a - 1) / 2` factors. This is the value `t R` that the source uses
in its `HH⁰(T_1)`: a copy of the polynomial ring on the central element `x_1 ⊗ 1 - 1 ⊗ x_2`, of
internal degree `1`. -/
theorem finrank_hochschildCohomology_soergel_zero (a : ℤ) :
    Module.finrank ℚ (Mellit.hochschildCohomology (soergel ℚ 2 0) a 0 0) =
      if 1 ≤ a ∧ Odd a then ((a - 1) / 2).toNat + 1 else 0 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_hochschildCohomology (soergel ℚ 2 0) rfl a 0 0
  obtain ⟨e'⟩ := BimoduleComplex.nonempty_linearEquiv_mellitHHH_zero (soergel ℚ 2 0)
    (fun _ => lact_eq_ract_soergel ℚ 2 0) a 0
  rw [← e.finrank_eq, e'.finrank_eq, (HHH.equivOfD (soergel ℚ 2 0) rfl _ _ _).finrank_eq,
    Crossing.finrank_hochschildCohomology_soergel, HHH.finrank_regular_eq,
    Crossing.finrank_HHH_negativeHM]
  have hodd : Even (a - 1) ↔ Odd a :=
    ⟨fun h => by simpa using h.add_one, fun h => h.sub_odd odd_one⟩
  by_cases h : 1 ≤ a ∧ Odd a
  · rw [if_pos h, if_pos ⟨rfl, le_refl _, by omega, hodd.mpr h.2⟩,
      if_neg (by rintro ⟨-, h1, -⟩; omega)]
    simp
  · rw [if_neg h, if_neg (by rintro ⟨-, -, h1, h2⟩; exact h ⟨by omega, hodd.mp h2⟩),
      if_neg (by rintro ⟨-, h1, -⟩; omega)]

/-- The Hochschild cohomology of degree one of the bimodule `B_1` on two strands, in every internal
degree `a`: it has the rank of the polynomials in two variables of degree `a + 3`, the number of
monomials in two variables with `(a + 3) / 2` factors. This is the value `t⁻¹ R` that the source
uses in its `HH¹(T_1)`: a copy of the polynomial ring on the class of `1 ⊗ 1`, of internal degree
`-3`. -/
theorem finrank_hochschildCohomology_soergel_one (a : ℤ) :
    Module.finrank ℚ (Mellit.hochschildCohomology (soergel ℚ 2 0) a 1 0) =
      if -3 ≤ a ∧ Odd a then ((a + 3) / 2).toNat + 1 else 0 := by
  obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_hochschildCohomology (soergel ℚ 2 0) rfl a 1 0
  obtain ⟨e'⟩ := BimoduleComplex.nonempty_linearEquiv_mellitHHH_one (soergel ℚ 2 0)
    (fun _ => lact_eq_ract_soergel ℚ 2 0) a 0
  rw [← e.finrank_eq, e'.finrank_eq, (HHH.equivOfD (soergel ℚ 2 0) rfl _ _ _).finrank_eq,
    Crossing.finrank_hochschildCohomology_soergel, HHH.finrank_regular_eq,
    Crossing.finrank_HHH_negativeHM]
  have hodd : Even (a - 2 - 1) ↔ Odd a := by
    constructor
    · intro h
      have h3 : Odd (3 : ℤ) := by decide
      simpa [sub_sub] using h.add_odd h3
    · intro h
      have h3 : Odd (3 : ℤ) := by decide
      simpa [sub_sub] using h.sub_odd h3
  have h22 : Nat.choose 2 (Int.toNat 2) = 1 := by decide
  by_cases h : -3 ≤ a ∧ Odd a
  · obtain ⟨c, hc⟩ := h.2
    by_cases h1 : -1 ≤ a
    · rw [if_pos h, if_pos ⟨rfl, by norm_num, by omega, hodd.mpr h.2⟩,
        if_pos ⟨rfl, Or.inr rfl, by omega, hodd.mpr h.2⟩, h22, one_mul, Nat.multichoose_two]
      omega
    · rw [if_pos h, if_neg (by rintro ⟨-, -, h2, -⟩; omega),
        if_pos ⟨rfl, Or.inr rfl, by omega, hodd.mpr h.2⟩]
      omega
  · rw [if_neg h, if_neg (by rintro ⟨-, -, h1, h2⟩; exact h ⟨by omega, hodd.mp h2⟩),
      if_neg (by rintro ⟨-, -, h1, h2⟩; exact h ⟨by omega, hodd.mp h2⟩)]

/-! ### The variable that is left out -/

theorem nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove (k : Type) [CommRing k]
    (n : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (p : Fin (n + 1)) (a j b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k (n + 1) w) a j b ≃ₗ[k]
      HHH ((rouquierHM k (n + 1) w).restrictVariables p.succAbove) a j b) :=
  nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove_rouquierHM k n w p a j b

/-- For instance, on two strands the first variable may be left out instead of the second: on
the Rouquier complex of a braid word, the homology with respect to the second variable alone is
Mellit's homology, in every tridegree. -/
theorem nonempty_linearEquiv_mellitHHH_first_variable (k : Type) [CommRing k]
    (w : List (Fin (2 - 1) × Bool)) (a j b : ℤ) :
    Nonempty (mellitHHH (rouquierHM k 2 w) a j b ≃ₗ[k]
      HHH ((rouquierHM k 2 w).restrictVariables fun _ : Fin 1 => (1 : Fin 2)) a j b) := by
  have h : ((0 : Fin 2).succAbove : Fin 1 → Fin 2) = fun _ => 1 := by
    funext i
    fin_cases i
    rfl
  have h1 := nonempty_linearEquiv_mellitHHH_restrictVariables_succAbove k 1 w 0 a j b
  rw [h] at h1
  exact h1

/-! ### The ring of the differences -/

/-- **Khovanov's normalisation.** On a complex in the category of the source, Mellit's homology is
the triply graded homology over the ring that the differences `x_i - x_{i+1}` of the variables
generate. Khovanov, whose construction the source recalls, takes the homology over this ring, so he
has the same `n - 1` exterior generators. -/
theorem nonempty_linearEquiv_mellitHHH_differences (M : BimoduleComplex ℚ n)
    (hM : ∀ f : MvPolynomial (Fin n) ℚ, f.IsSymmetric → lact M f = ract M f) (a j b : ℤ) :
    Nonempty (mellitHHH M a j b ≃ₗ[ℚ] HHH M.differences a j b) :=
  M.nonempty_linearEquiv_mellitHHH_differences hM a j b

/-! ### Mellit's formula for the unknot -/

section Unknot

open RationalDyck

/-- Mellit's homology of the polynomial ring has finite rank in every tridegree. -/
theorem finite_mellitHHH_regular (k : Type) [CommRing k] (n : ℕ) (a j b : ℤ) :
    Module.Finite k (mellitHHH (regular k n) a j b) := by
  by_cases hb : b = 0
  · subst hb
    have := finite_polyPiece k n
    exact Module.Finite.equiv (mellitHHHRegularEquiv k n a j).symm
  · have := mellitHHH_regular_subsingleton k n a j hb
    infer_instance

/-- Mellit's homology of the braid `σ_1` on two strands has finite rank in every
tridegree. -/
theorem finite_mellitHHH_rouquierHM_crossing (k : Type) [CommRing k] (a j b : ℤ) :
    Module.Finite k (mellitHHH (rouquierHM k 2 [(0, true)]) a j b) := by
  by_cases h0 : j = 0
  · subst h0
    obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_zero_rouquierHM k 2 [(0, true)] a b
    have := Crossing.finite_HHH_rouquierHM_crossing k a 0 b
    exact Module.Finite.equiv e.symm
  · by_cases h1 : j = 1
    · subst h1
      obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_one_rouquierHM k [(0, true)] a b
      have := Crossing.finite_HHH_rouquierHM_crossing k (a - 2) 2 b
      exact Module.Finite.equiv e.symm
    · have : Subsingleton (mellitHHH (rouquierHM k 2 [(0, true)]) a j b) := by
        rcases lt_or_gt_of_ne h0 with hj | hj
        · exact mellitHHH_subsingleton_of_neg _ a hj b
        · exact mellitHHH_subsingleton_of_gt _ a (by norm_num; omega) b
      infer_instance

/-- **Mellit's formula for the unknot on two strands**: the case `m = 1`, `n = 2` of
Theorem 3.1 of the source.  For every word of the braid `σ_1` on two strands Mellit's
homology has finite rank in every tridegree, and the rank is the coefficient of the sum over the
only `(1, 2)`-Dyck path, which is `1 / (1 - q)`. -/
theorem finrank_mellitHHH_rotation_pow_one_two (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      ((List.finRange (2 - 1)).reverse.map Braid.BraidGroup.σ).prod ^ 1)
    (i j k : ℤ) :
    Module.Finite ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          ((1 - HogancampMellit.q)⁻¹ *
            ∑ π ∈ RationalDyck.dyckPaths 1 2,
              HogancampMellit.q ^ RationalDyck.area 1 2 π *
                HogancampMellit.t ^
                  ((RationalDyck.hPlus 1 2 π : ℤ) - (((1 - 1) * (2 - 1) / 2 : ℕ) : ℤ)) *
                ∏ v ∈ RationalDyck.vStar 1 2 π,
                  (1 + HogancampMellit.a *
                    HogancampMellit.t ^ (-(RationalDyck.kLine 1 2 π v : ℤ))))
          i j k := by
  have hw' : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      Braid.BraidGroup.mk 2 (FreeGroup.mk [(0, true)]) := by
    rw [hw, pow_one]
    have : (List.finRange (2 - 1)).reverse = [0] := by decide
    rw [this, List.map_singleton, List.prod_singleton]
    rfl
  obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_rouquierHM ℚ 2 w [(0, true)] hw' i j k
  have hfin := finite_mellitHHH_rouquierHM_crossing ℚ i j k
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  have hd : dyckPaths 1 2 = {[(0, 1), (0, 1), (1, 0)]} := by decide
  have ha : area 1 2 [(0, 1), (0, 1), (1, 0)] = 0 := by decide
  have hh : hPlus 1 2 [(0, 1), (0, 1), (1, 0)] = 0 := by decide
  have hv : vStar 1 2 [(0, 1), (0, 1), (1, 0)] = ∅ := by decide
  rw [e.finrank_eq, finrank_mellitHHH_rouquierHM_crossing, hd, Finset.sum_singleton, ha, hh, hv,
    Finset.prod_empty]
  have h0 : (((0 : ℕ) : ℤ) - (((1 - 1) * (2 - 1) / 2 : ℕ) : ℤ)) = 0 := by norm_num
  rw [h0, pow_zero, zpow_zero, mul_one, mul_one, mul_one,
    HogancampMellit.expansionCoeff_inv_one_sub_q]
  push_cast
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hk, hj, hi, he⟩
    exact ⟨⟨hi, he⟩, hj, hk⟩
  · rintro ⟨⟨hi, he⟩, hj, hk⟩
    exact ⟨hk, hj, hi, he⟩

/-- **Mellit's formula on one strand**: the case `n = 1` of Theorem 3.1 of the source, for every
`m ≥ 1`.  On one strand every braid word is empty; Mellit's homology has finite rank in every
tridegree, and the rank is the coefficient of the sum over the only `(m, 1)`-Dyck path, which is
`1 / (1 - q)`, the normalisation of the source. -/
theorem finrank_mellitHHH_rotation_pow_one_strand (m : ℕ) (hm : 1 ≤ m)
    (w : List (Fin (1 - 1) × Bool)) (i j k : ℤ) :
    Module.Finite ℚ (mellitHHH (rouquierHM ℚ 1 w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ 1 w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          ((1 - HogancampMellit.q)⁻¹ *
            ∑ π ∈ RationalDyck.dyckPaths m 1,
              HogancampMellit.q ^ RationalDyck.area m 1 π *
                HogancampMellit.t ^
                  ((RationalDyck.hPlus m 1 π : ℤ) - (((m - 1) * (1 - 1) / 2 : ℕ) : ℤ)) *
                ∏ v ∈ RationalDyck.vStar m 1 π,
                  (1 + HogancampMellit.a *
                    HogancampMellit.t ^ (-(RationalDyck.kLine m 1 π v : ℤ))))
          i j k := by
  have hw : w = [] := by
    cases w with
    | nil => rfl
    | cons x _ => exact x.1.elim0
  subst hw
  refine ⟨finite_mellitHHH_regular ℚ 1 i j k, ?_⟩
  obtain ⟨ha, hh, hv⟩ := statistics_height_one m
  rw [finrank_mellitHHH_rouquierHM_nil, dyckPaths_height_one hm, Finset.sum_singleton, ha, hh,
    hv, Finset.prod_empty]
  have h0 : (((0 : ℕ) : ℤ) - (((m - 1) * (1 - 1) / 2 : ℕ) : ℤ)) = 0 := by norm_num
  rw [h0, pow_zero, zpow_zero, mul_one, mul_one, mul_one,
    HogancampMellit.expansionCoeff_inv_one_sub_q]
  push_cast
  refine if_congr ?_ rfl rfl
  constructor
  · rintro ⟨hk, hj, hi, he⟩
    exact ⟨⟨hi, he⟩, hj, hk⟩
  · rintro ⟨⟨hi, he⟩, hj, hk⟩
    exact ⟨hk, hj, hi, he⟩

end Unknot

/-! ### Mellit's formula on two strands -/

section TwoStrands

open RationalDyck

/-- The sum of Mellit's formula over the `(2 r + 1, 2)`-Dyck paths: the path with the second
vertical step after `s ≤ r` horizontal ones contributes `q ^ (r - s) t ^ (s - r)`, times
`1 + a t⁻¹` unless `s = 0`. -/
theorem sum_dyckPaths_height_two (r : ℕ) :
    (∑ π ∈ RationalDyck.dyckPaths (2 * r + 1) 2,
        HogancampMellit.q ^ RationalDyck.area (2 * r + 1) 2 π *
          HogancampMellit.t ^
            ((RationalDyck.hPlus (2 * r + 1) 2 π : ℤ) -
              ((((2 * r + 1) - 1) * (2 - 1) / 2 : ℕ) : ℤ)) *
          ∏ v ∈ RationalDyck.vStar (2 * r + 1) 2 π,
            (1 + HogancampMellit.a *
              HogancampMellit.t ^ (-(RationalDyck.kLine (2 * r + 1) 2 π v : ℤ)))) =
      HogancampMellit.dyckTwoSum r := by
  rw [dyckPaths_height_two, Finset.sum_image fun s _ s' _ h => up_right_up_right_injective _ h,
    HogancampMellit.dyckTwoSum]
  refine Finset.sum_congr rfl fun s hs => ?_
  rw [Finset.mem_range] at hs
  have hs' : s ≤ r := by omega
  have h2 : (2 * r + 1 - 1) * (2 - 1) / 2 = r := by
    rw [Nat.add_sub_cancel, Nat.mul_one, Nat.mul_div_cancel_left _ (by omega)]
  rw [area_height_two hs', hPlus_height_two hs', vStar_height_two hs', h2]
  by_cases hs0 : s = 0
  · rw [if_pos hs0, if_pos hs0, Finset.prod_empty]
  · rw [if_neg hs0, if_neg hs0, Finset.prod_singleton, kLine_height_two hs' hs0, Nat.cast_one]

/-- **Mellit's formula on two strands**: the case `n = 2` of Theorem 3.1 of the source, for
every `m` coprime to two.  For every word of the braid `σ_1 ^ m`, whose closure is the torus
knot `T(m, 2)`, Mellit's homology has finite rank in every tridegree, and the rank is the
coefficient of the series of the source, which for `m = 2 r + 1` is
`(1 + (q + a) (t⁻¹ + q t⁻² + ⋯ + q ^ (r - 1) t⁻ʳ)) / (1 - q)`. -/
theorem finrank_mellitHHH_rotation_pow_two_strands (m : ℕ) (hmn : Nat.Coprime m 2)
    (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      ((List.finRange (2 - 1)).reverse.map Braid.BraidGroup.σ).prod ^ m)
    (i j k : ℤ) :
    Module.Finite ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff
          ((1 - HogancampMellit.q)⁻¹ *
            ∑ π ∈ RationalDyck.dyckPaths m 2,
              HogancampMellit.q ^ RationalDyck.area m 2 π *
                HogancampMellit.t ^
                  ((RationalDyck.hPlus m 2 π : ℤ) - (((m - 1) * (2 - 1) / 2 : ℕ) : ℤ)) *
                ∏ v ∈ RationalDyck.vStar m 2 π,
                  (1 + HogancampMellit.a *
                    HogancampMellit.t ^ (-(RationalDyck.kLine m 2 π v : ℤ))))
          i j k := by
  obtain ⟨r, rfl⟩ : ∃ r, m = 2 * r + 1 := Nat.coprime_two_right.1 hmn
  have hw' : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      Braid.BraidGroup.mk 2 (FreeGroup.mk (List.replicate (2 * r + 1) (0, true))) := by
    have h1 : (List.finRange (2 - 1)).reverse = [0] := by decide
    have h2 : List.finRange (2 - 1) = [0] := by decide
    rw [hw, TwoStrand.mk_replicate, Braid.torusBraid_natCast, h1, h2]
  obtain ⟨e⟩ := nonempty_linearEquiv_mellitHHH_rouquierHM ℚ 2 w _ hw' i j k
  have hfin := TwoStrand.finite_mellitHHH_rouquierHM_replicate ℚ (2 * r) i j k
  refine ⟨Module.Finite.equiv e.symm, ?_⟩
  rw [e.finrank_eq, TwoStrand.finrank_mellitHHH_rouquierHM_replicate_odd ℚ r,
    sum_dyckPaths_height_two, HogancampMellit.expansionCoeff_dyckTwoSum]
  push_cast
  rfl

/-- The homology of the torus knots on two strands: for every word of the braid
`σ_1 ^ (2 r + 1)` on two strands, whose closure is the torus knot `T(2 r + 1, 2)`, Mellit's
homology has finite rank in every tridegree, and its Poincaré series is
`(1 + (q + a) (t⁻¹ + q t⁻² + ⋯ + q ^ (r - 1) t⁻ʳ)) / (1 - q)`. -/
theorem finrank_mellitHHH_rotation_pow_two_strands_series (r : ℕ)
    (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      ((List.finRange (2 - 1)).reverse.map Braid.BraidGroup.σ).prod ^ (2 * r + 1))
    (i j k : ℤ) :
    Module.Finite ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff ((1 - HogancampMellit.q)⁻¹ *
          (∑ u ∈ Finset.range (r + 1), HogancampMellit.q ^ u * HogancampMellit.t ^ (-(u : ℤ)) +
            HogancampMellit.a * ∑ u ∈ Finset.range r,
              HogancampMellit.q ^ u * HogancampMellit.t ^ (-((u : ℤ) + 1)))) i j k := by
  have h := finrank_mellitHHH_rotation_pow_two_strands (2 * r + 1) (by simp) w hw i j k
  rw [sum_dyckPaths_height_two, HogancampMellit.dyckTwoSum_eq] at h
  exact h

/-- **Mellit's formula for the trefoil**: the case `m = 3`, `n = 2` of Theorem 3.1 of the
source.  For every word of the braid `σ_1 ^ 3` on two strands Mellit's homology has finite
rank in every tridegree, and the rank is the coefficient of the sum over the two `(3, 2)`-Dyck
paths, which is `(1 + q t⁻¹ + a t⁻¹) / (1 - q)`: in the variables of the source, the series
`(t + q - a) / (1 - t)` times `q⁻¹`. -/
theorem finrank_mellitHHH_rotation_pow_three_two (w : List (Fin (2 - 1) × Bool))
    (hw : Braid.BraidGroup.mk 2 (FreeGroup.mk w) =
      ((List.finRange (2 - 1)).reverse.map Braid.BraidGroup.σ).prod ^ 3)
    (i j k : ℤ) :
    Module.Finite ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) ∧
      (Module.finrank ℚ (mellitHHH (rouquierHM ℚ 2 w) i j k) : ℚ) =
        HogancampMellit.expansionCoeff ((1 - HogancampMellit.q)⁻¹ *
          (1 + HogancampMellit.q * HogancampMellit.t⁻¹ +
            HogancampMellit.a * HogancampMellit.t⁻¹)) i j k := by
  have h := finrank_mellitHHH_rotation_pow_two_strands_series 1 w hw i j k
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.cast_zero, neg_zero, zpow_zero,
    zero_add, pow_zero, pow_one, mul_one, one_mul, zpow_neg_one] at h
  rw [show (1 + HogancampMellit.q * HogancampMellit.t⁻¹ +
      HogancampMellit.a * HogancampMellit.t⁻¹) =
    1 + HogancampMellit.q * HogancampMellit.t ^ (-((1 : ℕ) : ℤ)) +
      HogancampMellit.a * HogancampMellit.t⁻¹ from by
        rw [Nat.cast_one, zpow_neg_one]]
  exact h

end TwoStrands

end MellitHomologyTests

end Soergel

namespace RefinedNotions.MellitHomologyTests

open CategoryTheory Abelian Supplements _root_.Soergel _root_.Soergel.BimoduleComplex
open scoped TensorProduct

variable {k : Type} [CommRing k] {n : ℕ}

/-! ### `HH(R_n)` on every number of strands -/

/-- On `R_n` the composition of a bimodule map with the differential of the complex on `V` is zero,
since `x_i - x'_i` acts as zero. -/
theorem cochainsD_regular {a j b : ℤ} {φ : Mellit.Cochains (regular k n)}
    (hφ : φ ∈ Mellit.cochain (regular k n) a j b) : Mellit.cochainsD (regular k n) φ = 0 := by
  obtain ⟨ψ, -, rfl⟩ := (Mellit.map_mellitCochain (regular k n) a j b).ge hφ
  have h (v : mellitSpace k n) (m : (regular k n).balancedPart) :
      (regular k n).mellitTheta v m = 0 := by
    induction v using Submodule.Quotient.induction_on with
    | _ c =>
      refine Subtype.ext ((coe_mellitTheta_mk _ c m).trans (Finset.sum_eq_zero fun i _ => ?_))
      exact (congrArg (c i • ·) (sub_self _)).trans (smul_zero _)
  have h0 : (regular k n).mellitD ψ = 0 := by
    funext p
    cases p with
    | zero => rfl
    | succ p =>
      refine AlternatingMap.ext fun v => ?_
      change ∑ i : Fin (p + 1), (-1) ^ (i : ℕ) • (regular k n).mellitTheta (v i) _ = 0
      exact Finset.sum_eq_zero fun i _ => by rw [h, smul_zero]
  rw [Mellit.cochainsD_ofAlternating, h0, map_zero]

/-- **The computation of `HH(R_n)` on page 2 of the source.** The maps from the complex with terms
`Λ^p V ⊗ R ⊗_{R^S} R` to `R_n` form a complex whose differentials are zero. So the Hochschild
cohomology of degree `j` is the space of linear maps from `Λ^j V` to `R_n`: a bimodule map is sent
to its values on `Λ^j V`, whose degree is `2 j`. As `V` has dimension `n - 1`, these are the
`C(n - 1, j)` copies of `R_n` of the source, `HH(R_n) = (1 - a) ^ (n - 1) R_n`. -/
theorem exists_linearEquiv_hochschildCohomology_regular (k : Type) [CommRing k] (n : ℕ) (a : ℤ)
    (j : ℕ) : ∃ e : Mellit.hochschildCohomology (regular k n) a j 0 ≃ₗ[k]
        (⋀[k]^j (mellitSpace k n) →ₗ[k] polyPiece k n (a + 2 * j)),
      ∀ φ ω, (e (Submodule.Quotient.mk φ) ω : MvPolynomial (Fin n) k) =
        φ.1 j (1 ⊗ₜ (1 ⊗ₜ ω)) := by
  let M := regular k n
  let f : ⋀[k]^j (mellitSpace k n) →ₗ[k] Mellit.BimoduleKoszul k n j :=
    (TensorProduct.mk (MellitRing k n) (Mellit.BimoduleRing k n) (Mellit.Koszul k n j)
      1).restrictScalars k ∘ₗ TensorProduct.mk k (MellitRing k n) _ 1
  let E : Mellit.cocycle M a j 0 →ₗ[k]
      (⋀[k]^j (mellitSpace k n) →ₗ[k] polyPiece k n (a + 2 * j)) :=
    { toFun φ := LinearMap.codRestrict _ (φ.1 j ∘ₗ f) fun ω =>
        (regular_piece_zero k n _).le ((φ.2.1 j).2.1 ω)
      map_add' φ ψ := rfl
      map_smul' c φ := rfl }
  have hE : Function.Bijective E := by
    constructor
    · refine (injective_iff_map_eq_zero E).2 ?_
      rintro ⟨φ, hφ⟩ h
      obtain ⟨ψ, hψ, rfl⟩ := (Mellit.map_mellitCochain M a j 0).ge hφ.1
      have h0 : ψ = 0 := funext fun p => by
        by_cases hp : (p : ℤ) = j
        · obtain rfl : p = j := Nat.cast_injective hp
          refine AlternatingMap.ext fun v => Subtype.ext ?_
          have h1 := congrArg Subtype.val (LinearMap.congr_fun h (exteriorPower.ιMulti k p v))
          exact (Mellit.ofAlternating_one_tmul_ιMulti M ψ v).symm.trans h1
        · exact (hψ p).2 hp
      subst h0
      exact Subtype.ext (map_zero _)
    · intro g
      let g' : ⋀[k]^j (mellitSpace k n) →ₗ[k] M.balancedPart :=
        LinearMap.codRestrict _ ((polyPiece k n (a + 2 * j)).subtype ∘ₗ g) fun ω q _ =>
          LinearMap.congr_fun (lact_eq_ract_regular k n q) _
      let ψ : M.MellitCochains := Pi.single j (g'.compAlternatingMap (exteriorPower.ιMulti k j))
      have hψ : ψ ∈ M.mellitCochain a j 0 := fun p => by
        by_cases hp : p = j
        · subst hp
          refine ⟨fun v => ?_, fun h => absurd rfl h⟩
          rw [show ψ p = _ from Pi.single_eq_same _ _]
          exact (regular_piece_zero k n _).ge (g _).2
        · have h0 : ψ p = 0 := Pi.single_eq_of_ne hp _
          rw [h0]
          exact ⟨fun _ => zero_mem _, fun _ => rfl⟩
      have hψ' := Mellit.ofAlternating_mem_cochain M hψ
      refine ⟨⟨Mellit.ofAlternating M ψ, hψ', cochainsD_regular hψ'⟩, ?_⟩
      refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => Subtype.ext ?_)
      refine (Mellit.ofAlternating_one_tmul_ιMulti M ψ v).trans ?_
      rw [show ψ j = _ from Pi.single_eq_same _ _]
      rfl
  have hB : (Mellit.coboundary M a j 0).submoduleOf (Mellit.cocycle M a j 0) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 ?_
    rintro ⟨_, _⟩ ⟨ψ, hψ, rfl⟩
    exact Subtype.ext (cochainsD_regular hψ)
  exact ⟨(Submodule.quotEquivOfEqBot _ hB).trans (LinearEquiv.ofBijective E hE), fun φ ω => rfl⟩

attribute [local instance] AdditionalLemmas.Mellit.bimoduleRingAlgebra in
/-- **The value of page 2 and the `Ext` of page 1.** The source has `n - 1` copies of `R_n` in
`HH¹(R_n)`, and so has the definition: its part of internal degree `-2`, where their generators lie,
has dimension `n - 1`. The group `Ext¹` of `R_n` by `R_n` over `R ⊗_{R^S} R` is zero, for every
`n`. -/
theorem hochschildCohomology_regular_ne_literal_ext (n : ℕ) :
    Module.finrank ℚ (Mellit.hochschildCohomology (regular ℚ n) (-2) 1 0) = n - 1 ∧
      Subsingleton (Ext (ModuleCat.of (Mellit.BimoduleRing ℚ n) (MvPolynomial (Fin n) ℚ))
        (ModuleCat.of (Mellit.BimoduleRing ℚ n) (MvPolynomial (Fin n) ℚ)) 1) := by
  refine ⟨?_, RefinedNotions.Soergel.subsingleton_ext_one ℚ n⟩
  rw [_root_.Soergel.MellitHomologyTests.finrank_hochschildCohomology_regular]
  norm_num

end RefinedNotions.MellitHomologyTests
