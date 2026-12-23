/-
Adapted from Mathlib, with changes (Apache License 2.0, see third_party/mathlib/LICENSE):
Mathlib/Algebra/Azumaya/Matrix.lean
  Copyright (c) 2025 Yunzhou Xie. Authors: Yunzhou Xie, Jujian Zhang
-/
import Canon.RingTheory.Azumaya.Basic
import Canon.Lemmas.RingTheory.Azumaya
import Canon.Lemmas.RingTheory.CentreFibreProduct
import Canon.Lemmas.RingTheory.FibreIdentities
import Canon.Lemmas.RingTheory.MatrixOrderAzumaya
import Canon.Lemmas.RingTheory.OverCenter
import Canon.Lemmas.RingTheory.RankOverCenter
import Canon.Lemmas.RingTheory.UpperTriangularTwo
import Canon.RingTheory.AzumayaLocus.Sanity
import Canon.RingTheory.PIDegree
import Canon.RingTheory.RankOverCenter
import Mathlib.Algebra.Azumaya.Matrix
import Mathlib.Algebra.Central.End
import Mathlib.Algebra.Module.LocalizedModule.Basic
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.List.Permutation
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.StdBasis
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.Congruence.Hom
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.TwoSidedIdeal.Kernel
import Mathlib.Tactic.FinCases

open scoped TensorProduct

section CentralLocalizationValues

/-- The localization at central elements is Mathlib's localized module of the ring, as a ring. -/
theorem Ring.CentralLocalization.exists_equiv_localizedModule (R : Type*) [Ring R]
    (S : Submonoid (Subring.center R)) :
    ∃ e : LocalizedModule S R ≃+* CentralLocalization R S,
      ∀ r s, e (LocalizedModule.mk r s) = Localization.mk 1 s ⊗ₜ r := by
  have h := LocalizedModule.equivTensorProduct_apply_mk (S := S) (M := R)
  refine ⟨{ LocalizedModule.equivTensorProduct S R with map_mul' := fun x y => ?_ }, fun r s => ?_⟩
  · induction x using LocalizedModule.induction_on with | _ r s
    induction y using LocalizedModule.induction_on with | _ r' s'
    simp [LocalizedModule.mk_mul_mk, h, Localization.mk_mul]
  · simp [h]

/-- Degenerate case: localizing at a multiplicative set containing `0` gives the zero ring. -/
theorem Ring.CentralLocalization.subsingleton_of_zero_mem {R : Type*} [Ring R]
    (M : Submonoid (Subring.center R)) (h : (0 : Subring.center R) ∈ M) :
    Subsingleton (Ring.CentralLocalization R M) := by
  have : Subsingleton (Localization M) := by
    let := IsLocalization.uniqueOfZeroMem (S := Localization M) h
    infer_instance
  have h0 : ∀ x : Ring.CentralLocalization R M, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul a b => rw [Subsingleton.elim a 0, TensorProduct.zero_tmul]
    | add x y hx hy => rw [hx, hy, add_zero]
  exact ⟨fun x y => (h0 x).trans (h0 y).symm⟩

/-- Characterisation, easiest instance: every `s ∈ S` becomes a unit `1 ⊗ s` of `S⁻¹R`. -/
theorem Ring.CentralLocalization.isUnit_one_tmul {R : Type*} [Ring R]
    (M : Submonoid (Subring.center R)) {s : Subring.center R} (hs : s ∈ M) :
    IsUnit ((1 : Localization M) ⊗ₜ[Subring.center R] (s : R) :
      Ring.CentralLocalization R M) := by
  set u := IsLocalization.mk' (Localization M) (1 : Subring.center R) (⟨s, hs⟩ : M)
  have h1 : ((s : Subring.center R) : R) = s • (1 : R) := (mul_one _).symm
  have h2 : s • u = 1 := by
    rw [Algebra.smul_def, mul_comm]
    exact (IsLocalization.mk'_spec (Localization M) (1 : Subring.center R) ⟨s, hs⟩).trans
      (map_one _)
  have hfin : u ⊗ₜ[Subring.center R] (s : R) = 1 := by
    rw [h1, ← TensorProduct.smul_tmul, h2]
    exact Algebra.TensorProduct.one_def.symm
  refine ⟨⟨(1 : Localization M) ⊗ₜ[Subring.center R] (s : R), u ⊗ₜ[Subring.center R] (1 : R),
    ?_, ?_⟩, rfl⟩
  · rw [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
    exact hfin
  · rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    exact hfin

/-- The source's `R_c` for a nilpotent central `c`: the powers of `c` contain `0`, so `R_c` is
the zero ring. -/
theorem Ring.CentralLocalization.subsingleton_of_pow_eq_zero {R : Type*} [Ring R]
    (c : Subring.center R) (n : ℕ) (hc : c ^ n = 0) :
    Subsingleton (Ring.CentralLocalization R (Submonoid.powers c)) :=
  Ring.CentralLocalization.subsingleton_of_zero_mem _ ⟨n, hc⟩

/-- For a commutative ring `R` the centre is all of `R`, and the localization of `R` at a
central multiplicative set is the ordinary localization of `Z(R)`: `S⁻¹Z(R) ⊗ R ≅ S⁻¹Z(R)`. -/
theorem Ring.CentralLocalization.nonempty_linearEquiv_localization_of_comm {R : Type*} [Ring R]
    (hc : ∀ a b : R, a * b = b * a) (M : Submonoid (Subring.center R)) :
    Nonempty (Ring.CentralLocalization R M ≃ₗ[Subring.center R] Localization M) := by
  let e : R ≃ₗ[Subring.center R] Subring.center R :=
    { toFun := fun r => ⟨r, Subring.mem_center_iff.mpr fun g => hc g r⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨(LinearEquiv.lTensor (Localization M) e).trans (TensorProduct.rid _ _)⟩

/-- For a commutative ring `R` that identification of `S⁻¹Z(R) ⊗ R` with the ordinary
localization `S⁻¹Z(R)` of the centre, which is all of `R`, is an isomorphism of rings. -/
theorem Ring.CentralLocalization.nonempty_ringEquiv_localization_of_comm {R : Type*} [Ring R]
    (hc : ∀ a b : R, a * b = b * a) (M : Submonoid (Subring.center R)) :
    Nonempty (Ring.CentralLocalization R M ≃+* Localization M) := by
  let e : R ≃ₐ[Subring.center R] Subring.center R :=
    { toFun := fun r => ⟨r, Subring.mem_center_iff.mpr fun g => hc g r⟩
      invFun := fun z => z
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
  exact ⟨((Algebra.TensorProduct.congr AlgEquiv.refl e).trans
    (Algebra.TensorProduct.rid (Subring.center R) (Subring.center R)
      (Localization M))).toRingEquiv⟩

end CentralLocalizationValues

section AzumayaValues

open UpperTriangularTwo

/-- Degenerate case: a commutative ring is an Azumaya algebra over its centre (itself). -/
theorem Ring.isAzumaya_of_comm {R : Type*} [Ring R] (hc : ∀ a b : R, a * b = b * a) :
    Ring.IsAzumaya R :=
  IsAzumaya.subringCenter_of_mul_comm hc

/-- Non-instance: the upper triangular `2 × 2` rational matrices are not Azumaya — `Ψ` misses the
`Z(R)`-linear map `x ↦ x₁₂ e₁₁`, since every `Ψ(t)` preserves the two-sided ideal `ℚ e₁₂`. -/
theorem Ring.not_isAzumaya_upperTriangular : ¬ Ring.IsAzumaya upperTriangular :=
  not_isAzumaya_center_upperTriangular

/-- A commutative ring is Azumaya of rank `1²`: every fibre `R/𝔪R` is a field, of PI degree one. -/
theorem Ring.isAzumayaOfRankSq_one_of_comm {R : Type*} [Ring R]
    (hc : ∀ a b : R, a * b = b * a) : Ring.IsAzumayaOfRankSq R 1 :=
  ⟨Ring.isAzumaya_of_comm hc, fun m hm => Ring.piDegree_quotient_span_center_of_mul_comm hc m hm⟩

/-- Non-instance: a nonzero commutative ring is Azumaya of rank `n²` only for `n = 1`. -/
theorem Ring.not_isAzumayaOfRankSq_of_comm {R : Type*} [Ring R] [Nontrivial R]
    (hc : ∀ a b : R, a * b = b * a) {n : ℕ} (hn : n ≠ 1) : ¬ Ring.IsAzumayaOfRankSq R n := by
  rintro ⟨-, h⟩
  have : Nontrivial (Subring.center R) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Subring.center R)
  exact hn ((h m hm).symm.trans (Ring.piDegree_quotient_span_center_of_mul_comm hc m hm))

/-- Degenerate case: the zero ring, whose centre has no maximal ideal, is Azumaya of rank `n²`
for every `n`. -/
theorem Ring.isAzumayaOfRankSq_punit (n : ℕ) : Ring.IsAzumayaOfRankSq PUnit.{1} n := by
  refine ⟨Ring.isAzumaya_of_comm fun _ _ => rfl, fun m hm => ?_⟩
  exact absurd ((Ideal.eq_top_iff_one m).2 (by
    rw [show (1 : Subring.center PUnit.{1}) = 0 from Subtype.ext rfl]; exact m.zero_mem))
    hm.ne_top

/-- A nonzero commutative ring is almost Azumaya, with `c = 1` and `n = 1`. -/
theorem Ring.isAlmostAzumaya_of_comm {R : Type*} [Ring R] [Nontrivial R]
    (hc : ∀ a b : R, a * b = b * a) : Ring.IsAlmostAzumaya R := by
  refine ⟨1, ?_, 1, one_pos, ?_⟩
  · rw [Submonoid.powers_one, Submonoid.mem_bot]
    exact fun h => zero_ne_one (congrArg Subtype.val h)
  · exact Ring.isAzumayaOfRankSq_one_of_comm (Algebra.TensorProduct.mul_comm_of_mul_comm hc)

/-- Non-instance: the zero ring is not almost Azumaya (every central `c` is nilpotent there). -/
theorem Ring.not_isAlmostAzumaya_punit : ¬ Ring.IsAlmostAzumaya PUnit.{1} := by
  rintro ⟨c, hc, -⟩
  exact hc ((Submonoid.mem_powers_iff _ _).2 ⟨1, Subtype.ext rfl⟩)

/-- Characterisation: when the centre `Z(R)` is reduced (for instance a domain), the guard
`0 ∉ {cᵏ}` is the source's `c ≠ 0`: `R` is almost Azumaya iff some nonzero central `c` has `R_c`
Azumaya of rank `n²` for some `n > 0`. -/
theorem Ring.isAlmostAzumaya_iff_of_isReduced (R : Type*) [Ring R]
    [IsReduced (Subring.center R)] :
    Ring.IsAlmostAzumaya R ↔ ∃ c : Subring.center R, c ≠ 0 ∧ ∃ n : ℕ, 0 < n ∧
      Ring.IsAzumayaOfRankSq (Ring.CentralLocalization R (Submonoid.powers c)) n :=
  exists_congr fun c =>
    and_congr_left' (not_congr ((Submonoid.mem_powers_iff 0 c).trans isNilpotent_iff_eq_zero))

end AzumayaValues

section GenericRankValues

/-- `M₂(ℚ)` has rank `2² = 4` over its centre, the scalar matrices. -/
theorem Algebra.genericRank_matrix_two :
    Algebra.genericRank (Matrix (Fin 2) (Fin 2) ℚ) = 4 := by
  let g : ℚ →+* Subring.center (Matrix (Fin 2) (Fin 2) ℚ) :=
    (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).codRestrict _
      fun q => Subring.mem_center_iff.2 fun z => (Algebra.commutes q z).symm
  have hg : Function.Bijective g := by
    refine ⟨fun a b h => (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).injective
      (congrArg Subtype.val h), fun z => ?_⟩
    have hz : (z : Matrix (Fin 2) (Fin 2) ℚ) ∈ Set.range (Matrix.scalar (Fin 2)) := by
      rw [← Matrix.center_eq_range, ← Subring.coe_center]
      exact z.2
    obtain ⟨q, hq⟩ := hz
    refine ⟨q, Subtype.ext ?_⟩
    change algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) q = _
    rw [← hq, Algebra.algebraMap_eq_smul_one, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  let f := RingEquiv.ofBijective g hg
  have : IsDomain (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) :=
    MulEquiv.isDomain ℚ f.symm.toMulEquiv
  let b := (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).mapCoeffs f fun c x => by
    rw [Subring.smul_def, smul_eq_mul, Algebra.smul_def]
    rfl
  have : Module.Free (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ) :=
    Module.Free.of_basis b
  rw [Algebra.genericRank, Module.rank_baseChange, ← b.mk_eq_rank'']
  simp

/-- A nonzero commutative ring is its own centre, over which it has rank `1`. -/
theorem Algebra.genericRank_of_comm {R : Type*} [Ring R] [Nontrivial R]
    (hc : ∀ a b : R, a * b = b * a) : Algebra.genericRank R = 1 := by
  have : Nontrivial (Subring.center R) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  let e : Subring.center R ≃ₗ[Subring.center R] R :=
    { toFun := Subtype.val
      invFun := fun r => ⟨r, Subring.mem_center_iff.2 fun g => hc g r⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Module.Free (Subring.center R) R := Module.Free.of_equiv e
  rw [Algebra.genericRank, Module.rank_baseChange, ← e.rank_eq, Module.rank_self,
    Cardinal.lift_one]

/-- The rank is taken over the centre, not over a ground field: `ℚ[X]` has rank `1`, although
it has infinite dimension over `ℚ`. -/
theorem Algebra.genericRank_polynomial : Algebra.genericRank (Polynomial ℚ) = 1 :=
  Algebra.genericRank_of_comm mul_comm

/-- The source's form: the rank over the centre is the dimension of `R ⊗[Z(R)] Q` over the ring
of fractions `Q` of the centre, which acts on the right-hand factor. -/
theorem Algebra.genericRank_eq_rank_tensor_fractionRing (R : Type*) [Ring R] :
    letI := Algebra.TensorProduct.rightAlgebra (R := Subring.center R) (A := R)
      (B := FractionRing (Subring.center R))
    Algebra.genericRank R = Module.rank (FractionRing (Subring.center R))
      (R ⊗[Subring.center R] FractionRing (Subring.center R)) :=
  Algebra.rank_fractionRing_tensor_comm (Subring.center R) R

end GenericRankValues

namespace AzumayaSanity.MatrixTwo

/-- The monomial `x_{l₀} ⋯ x_{lₖ}` of a word `l`. -/
noncomputable def word {X : Type*} (l : List X) : FreeAlgebra ℤ X :=
  (l.map (FreeAlgebra.ι ℤ)).prod

/-- The polynomial `∑ cₚ wₚ` of a list of coefficients and words. -/
noncomputable def wordPoly {X : Type*} (L : List (ℤ × List X)) : FreeAlgebra ℤ X :=
  (L.map fun p => p.1 • word p.2).sum

/-- The monomial expansion of a word is the word itself. -/
theorem equiv_word {X : Type*} (l : List X) :
    FreeAlgebra.equivMonoidAlgebraFreeMonoid (word l) =
      MonoidAlgebra.of ℤ (FreeMonoid X) (FreeMonoid.ofList l) := by
  induction l with
  | nil => simp [word, MonoidAlgebra.one_def]
  | cons a l ih =>
    rw [word, List.map_cons, List.prod_cons, map_mul, FreeAlgebra.equivMonoidAlgebraFreeMonoid_ι_int, ← word, ih,
      ← map_mul, FreeMonoid.ofList_cons]

/-- The coefficients of `∑ cₚ wₚ`. -/
theorem coeff_wordPoly {X : Type*} (L : List (ℤ × List X)) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordPoly L)).coeff =
      (L.map fun p => Finsupp.single (FreeMonoid.ofList p.2) p.1).sum := by
  induction L with
  | nil => simp [wordPoly]
  | cons p L ih =>
    rw [wordPoly, List.map_cons, List.sum_cons, map_add, MonoidAlgebra.coeff_add, ← wordPoly, ih,
      map_zsmul, equiv_word, MonoidAlgebra.of_apply, List.map_cons, List.sum_cons]
    congr 1
    rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.smul_single, smul_eq_mul,
      mul_one]

/-- Every monomial of `∑ cₚ wₚ` is one of the words `wₚ`. -/
theorem mem_support_wordPoly {X : Type*} (L : List (ℤ × List X)) (v : FreeMonoid X)
    (hv : v ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordPoly L)).coeff.support) :
    ∃ p ∈ L, v = FreeMonoid.ofList p.2 := by
  classical
  rw [coeff_wordPoly] at hv
  induction L with
  | nil => simp at hv
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons] at hv
    rcases Finset.mem_union.1 (Finsupp.support_add hv) with h | h
    · exact ⟨p, List.mem_cons_self, Finset.mem_singleton.1 (Finsupp.support_single_subset h)⟩
    · obtain ⟨q, hq, rfl⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, rfl⟩

/-- The coefficient of one word in `∑ cₚ wₚ`. -/
theorem coeff_wordPoly_apply {X : Type*} [DecidableEq X] (L : List (ℤ × List X)) (l : List X) :
    (FreeAlgebra.equivMonoidAlgebraFreeMonoid (wordPoly L)).coeff (FreeMonoid.ofList l) =
      (L.map fun p => if p.2 = l then p.1 else 0).sum := by
  rw [coeff_wordPoly]
  induction L with
  | nil => simp
  | cons p L ih =>
    rw [List.map_cons, List.sum_cons, Finsupp.add_apply, ih, List.map_cons, List.sum_cons]
    congr 1
    by_cases h : p.2 = l
    · rw [h, if_pos rfl, Finsupp.single_eq_same]
    · rw [if_neg h, Finsupp.single_apply_eq_zero]
      exact fun e => absurd (FreeMonoid.ofList.injective e).symm h

/-- Evaluating `∑ cₚ wₚ`. -/
theorem lift_wordPoly {X A : Type*} [Ring A] (r : X → A) (L : List (ℤ × List X)) :
    FreeAlgebra.lift ℤ r (wordPoly L) = (L.map fun p => p.1 • (p.2.map r).prod).sum := by
  induction L with
  | nil => simp [wordPoly]
  | cons p L ih =>
    rw [wordPoly, List.map_cons, List.sum_cons, map_add, ← wordPoly, ih, map_zsmul, word,
      map_list_prod, List.map_map, List.map_cons, List.sum_cons]
    simp [Function.comp_def]

/-- Evaluating a polynomial through its monomial expansion. -/
theorem lift_eq_sum {X A : Type*} [Ring A] (r : X → A) (f : FreeAlgebra ℤ X) :
    FreeAlgebra.lift ℤ r f =
      (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.sum
        fun v b => b • (v.toList.map r).prod := by
  have h : FreeAlgebra.lift ℤ r =
      (MonoidAlgebra.lift ℤ A (FreeMonoid X) (FreeMonoid.lift r)).comp
        (FreeAlgebra.equivMonoidAlgebraFreeMonoid (R := ℤ) (X := X)).toAlgHom := by
    ext i
    simp [FreeAlgebra.equivMonoidAlgebraFreeMonoid_ι_int]
  rw [h, AlgHom.comp_apply, MonoidAlgebra.lift_apply]
  simp [FreeMonoid.lift_apply]

/-- The standard polynomial `s₄ = ∑_σ sgn σ x_{σ 0} x_{σ 1} x_{σ 2} x_{σ 3}`, written out. -/
def s4Words : List (ℤ × List (Fin 4)) :=
  [(1, [0, 1, 2, 3]), (-1, [0, 1, 3, 2]), (-1, [0, 2, 1, 3]), (1, [0, 2, 3, 1]),
   (1, [0, 3, 1, 2]), (-1, [0, 3, 2, 1]), (-1, [1, 0, 2, 3]), (1, [1, 0, 3, 2]),
   (1, [1, 2, 0, 3]), (-1, [1, 2, 3, 0]), (-1, [1, 3, 0, 2]), (1, [1, 3, 2, 0]),
   (1, [2, 0, 1, 3]), (-1, [2, 0, 3, 1]), (-1, [2, 1, 0, 3]), (1, [2, 1, 3, 0]),
   (1, [2, 3, 0, 1]), (-1, [2, 3, 1, 0]), (-1, [3, 0, 1, 2]), (1, [3, 0, 2, 1]),
   (1, [3, 1, 0, 2]), (-1, [3, 1, 2, 0]), (-1, [3, 2, 0, 1]), (1, [3, 2, 1, 0])]

/-- `s₄` is multilinear. -/
theorem s4_multilinear : FreeAlgebra.IsMultilinear (wordPoly s4Words) := by
  intro i v hv
  obtain ⟨p, hp, rfl⟩ := mem_support_wordPoly s4Words v hv
  clear hv
  rw [FreeMonoid.toList_ofList]
  revert i
  revert p
  decide

/-- `s₄` is monic: the word `x₀x₁x₂x₃` has coefficient `1`, and every word has length `4`. -/
theorem s4_monic : FreeAlgebra.Monic (wordPoly s4Words) := by
  refine ⟨FreeMonoid.ofList [0, 1, 2, 3], ?_, fun v hv => ?_⟩
  · rw [coeff_wordPoly_apply]
    have h : (s4Words.map fun p => if p.2 = [0, 1, 2, 3] then p.1 else 0).sum = 1 := by decide
    rw [h]
    exact isUnit_one
  · obtain ⟨p, hp, rfl⟩ := mem_support_wordPoly s4Words v hv
    clear hv
    change p.2.length ≤ 4
    revert p
    decide

/-- `s₄` vanishes on `M₂(ℚ)` (Amitsur–Levitzki for `n = 2`), checked entry by entry. -/
theorem s4_identity :
    FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) (wordPoly s4Words) := by
  show FreeAlgebra.evalSet _ _ = {0}
  ext x
  simp only [FreeAlgebra.evalSet, Set.mem_range, Set.mem_singleton_iff]
  constructor
  · rintro ⟨r, rfl⟩
    rw [lift_wordPoly]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [s4Words, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
  · rintro rfl
    exact ⟨fun _ => 0, by rw [lift_wordPoly]; simp [s4Words]⟩

/-- The staircase `e₁₁, e₁₂, e₂₂` of matrix units. -/
def stair : ℕ → Matrix (Fin 2) (Fin 2) ℚ
  | 0 => !![1, 0; 0, 0]
  | 1 => !![0, 1; 0, 0]
  | 2 => !![0, 0; 0, 1]
  | _ + 3 => 0

/-- A word containing each letter once is a permutation of the letters. -/
theorem perm_of_count {d : ℕ} (u : List (Fin d)) (hu : ∀ i, u.count i = 1) :
    u ∈ (List.finRange d).permutations' := by
  refine List.mem_permutations'.2 (List.perm_iff_count.2 fun a => ?_)
  rw [hu a, List.count_eq_one_of_mem (List.nodup_finRange d) (List.mem_finRange a)]

/-- Staircase lemma for `d ≤ 3`: along the word `u`, the staircase multiplies to a nonzero
matrix, and along any other word in the same letters to zero. -/
theorem stair_key {d : ℕ} (hd : d < 4) (u v : List (Fin d)) (hu : ∀ i, u.count i = 1)
    (hv : ∀ i, v.count i = 1) :
    ((v.map fun i => stair (u.idxOf i)).prod = 0 ∨ v = u) ∧
      (u.map fun i => stair (u.idxOf i)).prod ≠ 0 := by
  have hu' := perm_of_count u hu
  have hv' := perm_of_count v hv
  clear hu hv
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · have hall : ∀ w ∈ (List.finRange 0).permutations', w = [] := by decide
    rw [hall u hu', hall v hv']
    refine ⟨Or.inr rfl, ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp at h00
  · have hall : ∀ w ∈ (List.finRange 1).permutations', w = [0] := by decide
    rw [hall u hu', hall v hv']
    refine ⟨Or.inr rfl, ?_⟩
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [stair] at h00
  · have hall : ∀ w ∈ (List.finRange 2).permutations', w ∈ [[0, 1], [1, 0]] := by decide
    have hu2 := hall u hu'
    have hv2 := hall v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2 hv2
    rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      first
      | exact Or.inr rfl
      | (left; ext i j; fin_cases i <;> fin_cases j <;>
          simp [stair, Matrix.mul_apply, Fin.sum_univ_two])
      | (intro h; have h01 := congrFun (congrFun h 0) 1;
          simp [stair, Matrix.mul_apply, Fin.sum_univ_two] at h01)
  · have hall : ∀ w ∈ (List.finRange 3).permutations',
        w ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] := by decide
    have hu2 := hall u hu'
    have hv2 := hall v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2 hv2
    rcases hu2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      first
      | exact Or.inr rfl
      | (left; ext i j; fin_cases i <;> fin_cases j <;>
          simp [stair, Matrix.mul_apply, Fin.sum_univ_two])
      | (intro h; have h01 := congrFun (congrFun h 0) 1;
          simp [stair, Matrix.mul_apply, Fin.sum_univ_two] at h01)

/-- `M₂(ℚ)` has no monic multilinear identity in fewer than four variables: evaluate along the
staircase placed on a word with unit coefficient. -/
theorem no_low_identity {d : ℕ} (hd : d < 4) (f : FreeAlgebra ℤ (Fin d))
    (hml : FreeAlgebra.IsMultilinear f) (hmo : FreeAlgebra.Monic f) :
    ¬ FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) f := by
  intro hid
  obtain ⟨w, hw, -⟩ := hmo
  have hws : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support :=
    Finsupp.mem_support_iff.2 hw.ne_zero
  have hmem : _ ∈ FreeAlgebra.evalSet (Matrix (Fin 2) (Fin 2) ℚ) f :=
    ⟨fun i => stair (w.toList.idxOf i), rfl⟩
  have hid' : FreeAlgebra.evalSet (Matrix (Fin 2) (Fin 2) ℚ) f = {0} := hid
  rw [hid'] at hmem
  have h0 : _ = (0 : Matrix (Fin 2) (Fin 2) ℚ) := hmem
  beta_reduce at h0
  rw [lift_eq_sum, Finsupp.sum_eq_single w (fun v hv hne => ?_) (fun _ => zero_smul _ _)] at h0
  · have key := (stair_key hd w.toList w.toList (fun i => hml i w hws)
      (fun i => hml i w hws)).2
    rcases Int.isUnit_iff.1 hw with h | h <;> rw [h] at h0 <;> simp at h0 <;> exact key h0
  · rcases (stair_key hd w.toList v.toList (fun i => hml i w hws)
      (fun i => hml i v (Finsupp.mem_support_iff.2 hv))).1 with h | h
    · rw [h, smul_zero]
    · exact absurd (FreeMonoid.toList.injective h) hne

/-- The identities of a ring are those of any ring isomorphic to it. -/
theorem isPolynomialIdentity_of_ringEquiv {R R' : Type*} [Ring R] [Ring R'] (e : R ≃+* R')
    {X : Type*} (f : FreeAlgebra ℤ X) (h : FreeAlgebra.IsPolynomialIdentity R f) :
    FreeAlgebra.IsPolynomialIdentity R' f := by
  have h' : FreeAlgebra.evalSet R f = {0} := h
  have key : ∀ r : X → R, e (FreeAlgebra.lift ℤ r f) = FreeAlgebra.lift ℤ (e ∘ r) f := by
    intro r
    have hc : (e.toRingHom.toIntAlgHom).comp (FreeAlgebra.lift ℤ r) = FreeAlgebra.lift ℤ (e ∘ r) :=
      FreeAlgebra.hom_ext (funext fun i => by simp)
    exact congrArg (fun φ => φ f) hc
  have hz : ∀ r : X → R, FreeAlgebra.lift ℤ r f = 0 := fun r => by
    have hmem : _ ∈ FreeAlgebra.evalSet R f := ⟨r, rfl⟩
    rw [h'] at hmem
    exact hmem
  show FreeAlgebra.evalSet R' f = {0}
  refine Set.eq_singleton_iff_unique_mem.2 ⟨⟨e ∘ fun _ => (0 : R), ?_⟩, ?_⟩
  · show FreeAlgebra.lift ℤ (e ∘ fun _ => (0 : R)) f = 0
    rw [← key, hz, map_zero]
  · rintro _ ⟨r', rfl⟩
    have h2 := key (e.symm ∘ r')
    have h3 : e ∘ (e.symm ∘ r') = r' := funext fun i => e.apply_symm_apply (r' i)
    rw [h3, hz, map_zero] at h2
    exact h2.symm

/-- The PI degree is invariant under ring isomorphism. -/
theorem piDegree_congr {R R' : Type*} [Ring R] [Ring R'] (e : R ≃+* R') :
    Ring.piDegree R = Ring.piDegree R' := by
  unfold Ring.piDegree
  congr 2
  ext d
  exact exists_congr fun f => and_congr_right fun _ => and_congr_right fun _ =>
    ⟨isPolynomialIdentity_of_ringEquiv e f, isPolynomialIdentity_of_ringEquiv e.symm f⟩

/-- A central `2 × 2` rational matrix is scalar. -/
theorem center_scalar (z : Matrix (Fin 2) (Fin 2) ℚ)
    (hz : z ∈ Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) :
    z = algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ) (z 0 0) := by
  rw [Subring.mem_center_iff] at hz
  have h1 := congrFun (congrFun (hz !![0, 1; 0, 0]) 0) 0
  have h2 := congrFun (congrFun (hz !![0, 1; 0, 0]) 0) 1
  have h3 := congrFun (congrFun (hz !![0, 0; 1, 0]) 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h1 h2 h3
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.algebraMap_eq_diagonal, Matrix.diagonal, h1, h2, h3]

/-- The centre of `M₂(ℚ)` is `ℚ`. -/
noncomputable def centerEquiv : ℚ ≃+* Subring.center (Matrix (Fin 2) (Fin 2) ℚ) :=
  RingEquiv.ofBijective
    ((algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).codRestrict _
      fun q => Subring.mem_center_iff.2 fun g => (Algebra.commutes q g).symm)
    ⟨fun _ _ h => (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).injective (congrArg Subtype.val h),
      fun z => ⟨z.1 0 0, Subtype.ext (center_scalar z.1 z.2).symm⟩⟩

/-- The centre acts through `ℚ`. -/
theorem centerEquiv_smul (q : ℚ) (x : Matrix (Fin 2) (Fin 2) ℚ) : centerEquiv q • x = q • x := by
  rw [Algebra.smul_def q x]
  rfl

/-- Mathlib's inverse of `Ψ` for a matrix algebra (`Mathlib.Algebra.Azumaya.Matrix`), at
`M₂(ℚ)` over `ℚ`: `f ↦ ∑ f(Eⱼₖ)ᵢₗ • Eᵢⱼ ⊗ Eₖₗ`. -/
noncomputable def psiInvQ :
    Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ) →ₗ[ℚ]
      Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ where
  toFun f := ∑ x : (Fin 2 × Fin 2) × Fin 2 × Fin 2,
    f (Matrix.single x.1.2 x.2.1 1) x.1.1 x.2.2 •
      (Matrix.single x.1.1 x.1.2 1) ⊗ₜ[ℚ] MulOpposite.op (Matrix.single x.2.1 x.2.2 1)
  map_add' f1 f2 := by simp [add_smul, Finset.sum_add_distrib]
  map_smul' r f := by simp [mul_smul, Finset.smul_sum]

/-- `psiInvQ` is a left inverse of `Ψ` over `ℚ`. -/
theorem psiInvQ_comp :
    psiInvQ.comp (AlgHom.mulLeftRight ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toLinearMap = .id :=
  ((Matrix.stdBasis _ _ _).tensorProduct
    ((Matrix.stdBasis _ _ _).map (MulOpposite.opLinearEquiv ..))).ext
  fun ⟨⟨i0, j0⟩, k0, l0⟩ ↦ by
    fin_cases i0 <;> fin_cases j0 <;> fin_cases k0 <;> fin_cases l0 <;>
    simp [psiInvQ, Matrix.stdBasis_eq_single, ite_and, Fintype.sum_prod_type,
      AlgHom.mulLeftRight_apply, Matrix.single, Matrix.mul_apply]

/-- `psiInvQ` is a right inverse of `Ψ` over `ℚ`. -/
theorem comp_psiInvQ :
    (AlgHom.mulLeftRight ℚ (Matrix (Fin 2) (Fin 2) ℚ)).toLinearMap.comp psiInvQ = .id := by
  ext f : 1
  apply (Matrix.stdBasis _ _ _).ext
  intro ⟨i, j⟩
  simp only [psiInvQ, LinearMap.coe_comp, LinearMap.coe_mk, AddHom.coe_mk, Function.comp_apply,
    map_sum, map_smul, Matrix.stdBasis_eq_single, LinearMap.coe_sum, Finset.sum_apply,
    LinearMap.smul_apply, LinearMap.id_coe, id_eq]
  ext k l
  simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.single, Fintype.sum_prod_type, ite_and]

/-- `Ψ` is bijective for `M₂(ℚ)` over `ℚ`. -/
theorem psiQ_bijective :
    Function.Bijective (AlgHom.mulLeftRight ℚ (Matrix (Fin 2) (Fin 2) ℚ)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨psiInvQ, DFunLike.congr_fun psiInvQ_comp, DFunLike.congr_fun comp_psiInvQ⟩

/-- The comparison `M ⊗_ℚ Mᵒᵖ → M ⊗_{Z(M)} Mᵒᵖ`, `a ⊗ b ↦ a ⊗ b`, for `M = M₂(ℚ)`. -/
noncomputable def toCenterTensor :
    Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ →+
      Matrix (Fin 2) (Fin 2) ℚ ⊗[Subring.center (Matrix (Fin 2) (Fin 2) ℚ)]
        (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk'
      (fun a : Matrix (Fin 2) (Fin 2) ℚ =>
        ((TensorProduct.mk (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ)
          (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ) a).toAddMonoidHom)
      fun a b => AddMonoidHom.ext fun c => by simp)
    fun q a b => by
      have hb : q • b = centerEquiv q • b :=
        MulOpposite.unop_injective (centerEquiv_smul q b.unop).symm
      simp only [AddMonoidHom.mk'_apply, LinearMap.toAddMonoidHom_coe, TensorProduct.mk_apply]
      rw [← centerEquiv_smul q a, hb, TensorProduct.smul_tmul]

/-- `toCenterTensor` on pure tensors. -/
theorem toCenterTensor_tmul (a : Matrix (Fin 2) (Fin 2) ℚ) (b : (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ) :
    toCenterTensor (a ⊗ₜ[ℚ] b) = a ⊗ₜ b := by
  simp [toCenterTensor, TensorProduct.liftAddHom_tmul]

/-- `toCenterTensor` is onto. -/
theorem toCenterTensor_surjective : Function.Surjective toCenterTensor := by
  intro y
  induction y using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul a b => exact ⟨a ⊗ₜ b, toCenterTensor_tmul a b⟩
  | add x y hx hy =>
    obtain ⟨s, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := hy
    exact ⟨s + t, map_add _ _ _⟩

/-- `Ψ` over the centre after `toCenterTensor` is `Ψ` over `ℚ`. -/
theorem psi_toCenterTensor (t : Matrix (Fin 2) (Fin 2) ℚ ⊗[ℚ] (Matrix (Fin 2) (Fin 2) ℚ)ᵐᵒᵖ)
    (x : Matrix (Fin 2) (Fin 2) ℚ) :
    AlgHom.mulLeftRight (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) _ (toCenterTensor t) x =
      AlgHom.mulLeftRight ℚ _ t x := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rw [toCenterTensor_tmul, AlgHom.mulLeftRight_apply, AlgHom.mulLeftRight_apply]
  | add s t hs ht =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hs, ht]

/-- `M₂(ℚ)` is Azumaya over its centre, in Mathlib's terms. -/
theorem isAzumaya_center :
    _root_.IsAzumaya (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ) := by
  let b := (Matrix.stdBasis ℚ (Fin 2) (Fin 2)).mapCoeffs centerEquiv centerEquiv_smul
  have : Module.Free (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ) :=
    Module.Free.of_basis b
  have : Module.Finite (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ) :=
    Module.Finite.of_basis b
  have : FaithfulSMul (Subring.center (Matrix (Fin 2) (Fin 2) ℚ)) (Matrix (Fin 2) (Fin 2) ℚ) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine { bij := ⟨fun x y hxy => ?_, fun g => ?_⟩ }
  · obtain ⟨s, rfl⟩ := toCenterTensor_surjective x
    obtain ⟨t, rfl⟩ := toCenterTensor_surjective y
    have h : AlgHom.mulLeftRight ℚ _ s = AlgHom.mulLeftRight ℚ _ t :=
      LinearMap.ext fun z => by rw [← psi_toCenterTensor, ← psi_toCenterTensor, hxy]
    rw [psiQ_bijective.1 h]
  · let g' : Module.End ℚ (Matrix (Fin 2) (Fin 2) ℚ) :=
      { toFun := g, map_add' := g.map_add,
        map_smul' := fun q x => by
          rw [← centerEquiv_smul, g.map_smul, centerEquiv_smul]
          rfl }
    obtain ⟨t, ht⟩ := psiQ_bijective.2 g'
    refine ⟨toCenterTensor t, LinearMap.ext fun x => ?_⟩
    rw [psi_toCenterTensor, ht]
    rfl

/-- The fibre `M₂(ℚ)/𝔪M₂(ℚ)` at a maximal ideal `𝔪` of the centre has the PI degree of `M₂(ℚ)`:
the centre is a field, so `𝔪 = 0` and the fibre is `M₂(ℚ)` itself. -/
theorem piDegree_fiber (m : Ideal (Subring.center (Matrix (Fin 2) (Fin 2) ℚ))) (hm : m.IsMaximal) :
    Ring.piDegree (TwoSidedIdeal.span
      (Subtype.val '' (m : Set (Subring.center (Matrix (Fin 2) (Fin 2) ℚ))))).ringCon.Quotient =
      Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ) := by
  have hbot : ∀ z ∈ m, z = 0 := by
    intro z hz
    by_contra hne
    obtain ⟨q, rfl⟩ := centerEquiv.surjective z
    have hq : q ≠ 0 := fun h => hne (by rw [h, map_zero])
    have hu : IsUnit (centerEquiv q) := (isUnit_iff_ne_zero.2 hq).map centerEquiv
    exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hz hu)
  set I := TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center (Matrix (Fin 2) (Fin 2) ℚ))))
  have hI : ∀ x ∈ I, x = 0 := by
    intro x hx
    have hle : I ≤ ⊥ := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      rw [hbot z hz]
      exact zero_mem _
    exact hle hx
  have hinj : Function.Injective I.ringCon.mk' := by
    intro a c h
    have h' : (a : I.ringCon.Quotient) = c := h
    rw [RingCon.eq, TwoSidedIdeal.rel_iff] at h'
    exact sub_eq_zero.1 (hI _ h')
  exact (piDegree_congr (RingEquiv.ofBijective I.ringCon.mk' ⟨hinj, I.ringCon.mk'_surjective⟩)).symm

end AzumayaSanity.MatrixTwo

open AzumayaSanity

/-- Value row for `Ring.piDegree`, the PI degree used by `Ring.IsAzumayaOfRankSq`: `M₂(ℚ)` has PI
degree `2`. The standard polynomial `s₄` is an identity, and none of degree `< 4` is (staircase). -/
theorem Ring.piDegree_matrix_two : Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ) = 2 := by
  rw [Ring.piDegree]
  set S := {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
      FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) ℚ) f}
    with hS
  have h4 : 4 ∈ S :=
    ⟨AzumayaSanity.MatrixTwo.wordPoly AzumayaSanity.MatrixTwo.s4Words,
      AzumayaSanity.MatrixTwo.s4_multilinear, AzumayaSanity.MatrixTwo.s4_monic,
      AzumayaSanity.MatrixTwo.s4_identity⟩
  have hlow : ∀ d ∈ S, 4 ≤ d := by
    rintro d ⟨f, hml, hmo, hid⟩
    by_contra hd
    exact AzumayaSanity.MatrixTwo.no_low_identity (not_le.1 hd) f hml hmo hid
  have hs : sInf S = 4 := le_antisymm (Nat.sInf_le h4) (le_csInf ⟨4, h4⟩ hlow)
  show sInf S / 2 = 2
  rw [hs]

/-- `M₂(ℚ)` is Azumaya of rank `2²`: `Ψ` is bijective over the centre `ℚ`, and the only fibre,
at `𝔪 = 0`, is `M₂(ℚ)`, of PI degree `2`. -/
theorem Ring.isAzumayaOfRankSq_matrix_two : Ring.IsAzumayaOfRankSq (Matrix (Fin 2) (Fin 2) ℚ) 2 :=
  ⟨AzumayaSanity.MatrixTwo.isAzumaya_center,
    fun m hm => (AzumayaSanity.MatrixTwo.piDegree_fiber m hm).trans Ring.piDegree_matrix_two⟩

/-- The two-sided ideal `𝔪R` spanned by a maximal ideal `𝔪` of the centre is the left ideal that
`𝔪` spans: its generators are central, so no right multiplication is needed. -/
theorem Ring.coe_span_center (R : Type*) [Ring R] (m : Ideal (Subring.center R)) :
    (TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R))) : Set R) =
      Ideal.span (Subtype.val '' (m : Set (Subring.center R))) := by
  have hr : ∀ b y : R, y ∈ Ideal.span (Subtype.val '' (m : Set (Subring.center R))) →
      y * b ∈ Ideal.span (Subtype.val '' (m : Set (Subring.center R))) := by
    intro b y hy
    induction hy using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨z, hzm, rfl⟩ := hz
      rw [← Subring.mem_center_iff.1 z.2 b]
      exact Ideal.mul_mem_left _ b (Ideal.subset_span ⟨z, hzm, rfl⟩)
    | zero => rw [zero_mul]; exact zero_mem _
    | add y z _ _ hy hz => rw [add_mul]; exact add_mem hy hz
    | smul a y _ hy => rw [smul_eq_mul, mul_assoc]; exact Ideal.mul_mem_left _ a hy
  ext x
  constructor
  · intro hx
    induction hx using TwoSidedIdeal.span_induction with
    | mem y hy => exact Ideal.subset_span hy
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | neg y _ hy => exact neg_mem hy
    | left_absorb a y _ hy => exact Ideal.mul_mem_left _ a hy
    | right_absorb b y _ hy => exact hr b y hy
  · intro hx
    have hle : Ideal.span (Subtype.val '' (m : Set (Subring.center R))) ≤
        (TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R)))).asIdeal :=
      Ideal.span_le.2 fun y hy => TwoSidedIdeal.mem_asIdeal.2 (TwoSidedIdeal.subset_span hy)
    exact TwoSidedIdeal.mem_asIdeal.1 (hle hx)

/-- Membership in `𝔪R`: an element lies in the two-sided ideal spanned by `𝔪` iff it lies in the
`Z(R)`-submodule `𝔪 • R`. -/
theorem Ring.mem_span_center_iff {R : Type*} [Ring R] (m : Ideal (Subring.center R)) (x : R) :
    x ∈ TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R))) ↔
      x ∈ m • (⊤ : Submodule (Subring.center R) R) := by
  rw [← SetLike.mem_coe, Ring.coe_span_center, SetLike.mem_coe]
  constructor
  · intro hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨z, hzm, rfl⟩ := hy
      have h := Submodule.smul_mem_smul hzm (Submodule.mem_top (x := (1 : R)))
      have e : z • (1 : R) = (z : R) := mul_one _
      rwa [e] at h
    | zero => exact zero_mem _
    | add y z _ _ hy hz => exact add_mem hy hz
    | smul a y _ hy =>
      rw [smul_eq_mul]
      refine Submodule.smul_induction_on
        (p := fun y => a * y ∈ m • (⊤ : Submodule (Subring.center R) R)) hy
        (fun z hz r _ => ?_) (fun y z hy hz => ?_)
      · have e : a * (z • r) = z • (a * r) := by
          change a * ((z : R) * r) = (z : R) * (a * r)
          rw [← mul_assoc, ← mul_assoc, Subring.mem_center_iff.1 z.2 a]
        rw [e]
        exact Submodule.smul_mem_smul hz Submodule.mem_top
      · rw [mul_add]
        exact add_mem hy hz
  · intro hx
    refine Submodule.smul_induction_on
      (p := fun y => y ∈ Ideal.span (Subtype.val '' (m : Set (Subring.center R)))) hx
      (fun z hz r _ => ?_) (fun y z hy hz => add_mem hy hz)
    change (z : R) * r ∈ _
    rw [← Subring.mem_center_iff.1 z.2 r]
    exact Ideal.mul_mem_left _ r (Ideal.subset_span ⟨z, hz, rfl⟩)

section OverCenterValues

open UpperTriangularTwo

/-- The localization at a central multiplicative set `S` is the zero ring exactly when `0 ∈ S`:
on the source's domain, `0 ∉ S`, it is never zero. -/
theorem Ring.CentralLocalization.subsingleton_iff_zero_mem {R : Type*} [Ring R]
    (S : Submonoid (Subring.center R)) :
    Subsingleton (Ring.CentralLocalization R S) ↔ (0 : Subring.center R) ∈ S :=
  TensorProduct.subsingleton_localization_subringCenter_iff S

/-- The source's two conditions: `R` is a finitely generated projective module over its centre,
and `Ψ : R ⊗[Z(R)] Rᵐᵒᵖ → End_{Z(R)}(R)` is bijective. -/
theorem Ring.isAzumaya_iff (R : Type*) [Ring R] :
    Ring.IsAzumaya R ↔
      (Module.Finite (Subring.center R) R ∧ Module.Projective (Subring.center R) R) ∧
        Function.Bijective (AlgHom.mulLeftRight (Subring.center R) R) := by
  constructor
  · intro h
    have h' : _root_.IsAzumaya (Subring.center R) R := h
    exact ⟨⟨h'.toFinite, h'.toProjective⟩, h'.bij⟩
  · rintro ⟨⟨hf, hp⟩, hb⟩
    have : FaithfulSMul (Subring.center R) R :=
      (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
    exact { bij := hb }

/-- `M₂(ℚ)` is an Azumaya algebra: over its centre, the scalar matrices, it is free of rank `4`
and `Ψ` is bijective. -/
theorem Ring.isAzumaya_matrix_two : Ring.IsAzumaya (Matrix (Fin 2) (Fin 2) ℚ) :=
  AzumayaSanity.MatrixTwo.isAzumaya_center

/-- For a nonzero ring the rank is determined: it is the PI degree of any fibre. -/
theorem Ring.IsAzumayaOfRankSq.eq_of_nontrivial {R : Type*} [Ring R] [Nontrivial R] {n n' : ℕ}
    (h : Ring.IsAzumayaOfRankSq R n) (h' : Ring.IsAzumayaOfRankSq R n') : n = n' := by
  have : Nontrivial (Subring.center R) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  obtain ⟨m, hm⟩ := Ideal.exists_maximal (Subring.center R)
  exact (h.2 m hm).symm.trans (h'.2 m hm)

/-- `M₂(ℚ)` is Azumaya of rank `n²` only for `n = 2`. -/
theorem Ring.isAzumayaOfRankSq_matrix_two_iff (n : ℕ) :
    Ring.IsAzumayaOfRankSq (Matrix (Fin 2) (Fin 2) ℚ) n ↔ n = 2 :=
  ⟨fun h => h.eq_of_nontrivial Ring.isAzumayaOfRankSq_matrix_two,
    fun h => h ▸ Ring.isAzumayaOfRankSq_matrix_two⟩

/-- Every fibre is asked to have PI degree `n`: `ℚ × M₂(ℚ)`, which has the fibres `ℚ` and `M₂(ℚ)`
of PI degrees `1` and `2`, is Azumaya of rank `n²` for no `n`. -/
theorem Ring.not_isAzumayaOfRankSq_prod_matrix_two (n : ℕ) :
    ¬ Ring.IsAzumayaOfRankSq (ℚ × Matrix (Fin 2) (Fin 2) ℚ) n := by
  rintro ⟨-, h⟩
  obtain ⟨m, hm, ⟨e⟩⟩ := Ring.exists_isMaximal_fibre_prod ℚ (Matrix (Fin 2) (Fin 2) ℚ)
    (((RingEquiv.subringCongr (Subring.center_eq_top ℚ)).trans
      Subring.topEquiv).toMulEquiv.isField (Field.toIsField ℚ))
  obtain ⟨m', hm', ⟨e'⟩⟩ := Ring.exists_isMaximal_fibre_prod_right (Matrix (Fin 2) (Fin 2) ℚ) ℚ
    (MatrixTwo.centerEquiv.symm.toMulEquiv.isField (Field.toIsField ℚ))
  have h₁ := (h m hm).symm.trans (MatrixTwo.piDegree_congr e)
  have h₂ := (h m' hm').symm.trans (MatrixTwo.piDegree_congr e')
  rw [Ring.piDegree_eq_one_of_mul_comm mul_comm] at h₁
  rw [Ring.piDegree_matrix_two] at h₂
  omega

/-- When the centre is a field, zero is its only maximal ideal and the only fibre is the ring
itself: the ring is Azumaya of rank `n²` exactly when it is Azumaya and its PI degree
(`Ring.piDegree`: half the least number of variables of a monic multilinear polynomial identity)
is `n`. -/
theorem Ring.isAzumayaOfRankSq_iff_of_isField_center {R : Type*} [Ring R]
    (hZ : IsField (Subring.center R)) (n : ℕ) :
    Ring.IsAzumayaOfRankSq R n ↔ Ring.IsAzumaya R ∧ Ring.piDegree R = n := by
  have hfib : ∀ m : Ideal (Subring.center R), m.IsMaximal →
      Ring.piDegree
        (TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R)))).ringCon.Quotient =
        Ring.piDegree R := by
    intro m hm
    have hbot : ∀ z ∈ m, z = 0 := by
      intro z hz
      by_contra hne
      obtain ⟨w, hw⟩ := hZ.mul_inv_cancel hne
      exact hm.ne_top (Ideal.eq_top_of_isUnit_mem m hz (IsUnit.of_mul_eq_one w hw))
    set I := TwoSidedIdeal.span (Subtype.val '' (m : Set (Subring.center R)))
    have hI : ∀ x ∈ I, x = 0 := by
      intro x hx
      have hle : I ≤ ⊥ := by
        rw [TwoSidedIdeal.span_le]
        rintro _ ⟨z, hz, rfl⟩
        rw [hbot z hz]
        exact zero_mem _
      exact hle hx
    have hinj : Function.Injective I.ringCon.mk' := by
      intro a c h
      have h' : (a : I.ringCon.Quotient) = c := h
      rw [RingCon.eq, TwoSidedIdeal.rel_iff] at h'
      exact sub_eq_zero.1 (hI _ h')
    exact (MatrixTwo.piDegree_congr
      (RingEquiv.ofBijective I.ringCon.mk' ⟨hinj, I.ringCon.mk'_surjective⟩)).symm
  have : Nontrivial (Subring.center R) := ⟨hZ.exists_pair_ne⟩
  have hmax : (⊥ : Ideal (Subring.center R)).IsMaximal := Ring.isField_iff_maximal_bot.1 hZ
  exact ⟨fun h => ⟨h.1, (hfib ⊥ hmax).symm.trans (h.2 ⊥ hmax)⟩,
    fun h => ⟨h.1, fun m hm => (hfib m hm).trans h.2⟩⟩

/-- The PI degree of `M₂(ℚ)` is `2`: the standard polynomial `s₄`, monic and multilinear in four
variables, vanishes on it, and no monic multilinear polynomial in fewer variables does. So
`M₂(ℚ)`, whose centre is the field of scalar matrices, is Azumaya of rank the square of its PI
degree. -/
theorem Ring.piDegree_matrix_two_and_isAzumayaOfRankSq :
    Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ) = 2 ∧
      Ring.IsAzumayaOfRankSq (Matrix (Fin 2) (Fin 2) ℚ)
        (Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ)) :=
  ⟨Ring.piDegree_matrix_two, Ring.piDegree_matrix_two.symm ▸ Ring.isAzumayaOfRankSq_matrix_two⟩

/-- Non-instance: the upper triangular `2 × 2` rational matrices, not being Azumaya, are not
Azumaya of any rank. -/
theorem Ring.not_isAzumayaOfRankSq_upperTriangular (n : ℕ) :
    ¬ Ring.IsAzumayaOfRankSq upperTriangular n :=
  fun h => Ring.not_isAzumaya_upperTriangular h.1

end OverCenterValues

section GenericRankOverCenter

universe w

/-- The rank over the centre is the notion `Ring.rankOverCenterB` of the theorems on skein
algebras: the two definitions unfold to the same cardinal. -/
theorem Algebra.genericRank_eq_rankOverCenterB (R : Type*) [Ring R] :
    Algebra.genericRank R = Ring.rankOverCenterB R :=
  rfl

/-- Tensoring with the ring of fractions does not change the rank: the rank over the centre is
the rank of the ring as a module over its centre, the supremum of the cardinalities of the
families of elements that are linearly independent over the centre. -/
theorem Algebra.genericRank_eq_rank_center (R : Type*) [Ring R] :
    Algebra.genericRank R = Module.rank (Subring.center R) R :=
  Ring.rankOverCenter_eq_rank_center R

/-- The `n × n` matrices over a nonzero commutative ring `D`, for `n ≥ 1`, have rank `n ^ 2`
over their centre, the scalar matrices. -/
theorem Algebra.genericRank_matrix (D : Type*) [CommRing D] [Nontrivial D] (n : ℕ) :
    Algebra.genericRank (Matrix (Fin (n + 1)) (Fin (n + 1)) D) =
      (((n + 1) ^ 2 : ℕ) : Cardinal) := by
  rw [Algebra.genericRank_eq_rankOverCenterB]
  simpa using Ring.rankOverCenter_matrix D (Fin (n + 1))

/-- The `3 × 3` matrices over the complex polynomials, a prime ring that is a finite module over
its centre `ℂ[X]`, which is not a field: the rank over the centre is `9`, the dimension of the
`3 × 3` matrices over the field of rational functions. -/
theorem Algebra.genericRank_matrix_three_polynomial :
    Algebra.genericRank (Matrix (Fin 3) (Fin 3) (Polynomial ℂ)) = 9 := by
  rw [Algebra.genericRank_eq_rankOverCenterB]
  simpa using Ring.rankOverCenter_matrix (Polynomial ℂ) (Fin 3)

/-- Hamilton's quaternions, a division ring with centre `ℝ`, have rank `4` over their
centre. -/
theorem Algebra.genericRank_quaternion : Algebra.genericRank (Quaternion ℝ) = 4 :=
  Ring.rankOverCenter_quaternion ℝ

/-- The field of complex numbers has rank `1` over its centre, and not its dimension `2` over
the real numbers. -/
theorem Algebra.genericRank_complex : Algebra.genericRank ℂ = 1 ∧ Module.finrank ℝ ℂ = 2 :=
  ⟨Ring.rankOverCenter_of_commRing ℂ, Complex.finrank_real_complex⟩

/-- The rank over the centre is at least `1`, for every ring. -/
theorem Algebra.one_le_genericRank (R : Type*) [Ring R] : 1 ≤ Algebra.genericRank R :=
  Ring.one_le_rankOverCenter R

/-- The rank over the centre may be infinite: the ring of all linear endomorphisms of a rational
vector space of countably infinite dimension, a prime ring whose centre is the field of scalars,
does not have finite rank over it. -/
theorem Algebra.aleph0_le_genericRank_end :
    Cardinal.aleph0 ≤ Algebra.genericRank (Module.End ℚ (ℕ →₀ ℚ)) := by
  rw [Algebra.genericRank_eq_rankOverCenterB,
    Ring.rankOverCenter_eq_rank_of_isCentral ℚ (Module.End ℚ (ℕ →₀ ℚ))
      (algebraMap ℚ (Module.End ℚ (ℕ →₀ ℚ))).injective]
  let g : (ℕ →₀ ℚ) →ₗ[ℚ] Module.End ℚ (ℕ →₀ ℚ) :=
    LinearMap.smulRightₗ (Finsupp.lapply 0 : (ℕ →₀ ℚ) →ₗ[ℚ] ℚ)
  have hg : Function.Injective g := by
    intro v w h
    have := congrArg (fun f : Module.End ℚ (ℕ →₀ ℚ) => f (Finsupp.single 0 1)) h
    simpa [g] using this
  have := LinearMap.rank_le_of_injective g hg
  simpa using this

/-- Isomorphic rings have the same rank over their centres. -/
theorem Algebra.genericRank_congr {R S : Type w} [Ring R] [Ring S] (e : R ≃+* S) :
    Algebra.genericRank R = Algebra.genericRank S :=
  Ring.rankOverCenter_congr e

/-- A nonzero ring generated as a module over its centre by the elements of a finite set `s` has
rank at most the number of elements of `s` over its centre. -/
theorem Algebra.genericRank_le_card_of_span_eq_top (R : Type*) [Ring R] [Nontrivial R]
    (s : Finset R) (hs : Submodule.span (Subring.center R) (s : Set R) = ⊤) :
    Algebra.genericRank R ≤ s.card := by
  rw [Algebra.genericRank_eq_rank_center, ← rank_top (Subring.center R) R, ← hs]
  exact rank_span_finset_le s

/-- The centre of a prime ring is an integral domain, so that its ring of fractions `Q` is a
field: `Q ⊗[Z(R)] R` has a basis over `Q`, and the rank of a prime ring over its centre is the
number of elements of such a basis. -/
theorem Algebra.isDomain_center_and_exists_basis_of_isPrimeRing {R : Type*} [Ring R]
    (h : IsPrimeRing R) :
    IsDomain (Subring.center R) ∧
      ∃ (ι : Type _) (_ : Module.Basis ι (FractionRing (Subring.center R))
        (FractionRing (Subring.center R) ⊗[Subring.center R] R)),
        Cardinal.mk ι = Algebra.genericRank R := by
  have := h.1
  have : Nontrivial (Subring.center R) :=
    ⟨⟨0, 1, fun h01 => zero_ne_one (congrArg Subtype.val h01)⟩⟩
  have : NoZeroDivisors (Subring.center R) :=
    ⟨fun {z w} hzw => by
      have key : ∀ r : R, (z : R) * r * (w : R) = 0 := fun r => by
        rw [mul_assoc, Subring.mem_center_iff.1 w.2 r, ← mul_assoc]
        have : (z : R) * (w : R) = 0 := congrArg Subtype.val hzw
        rw [this, zero_mul]
      exact (h.2 z w key).imp (fun hz => Subtype.ext hz) (fun hw => Subtype.ext hw)⟩
  have hdom : IsDomain (Subring.center R) := NoZeroDivisors.to_isDomain _
  let b := Module.Basis.ofVectorSpace (FractionRing (Subring.center R))
    (FractionRing (Subring.center R) ⊗[Subring.center R] R)
  exact ⟨hdom, _, b, b.mk_eq_rank''⟩

/-- The descriptions of the size of `M₂(ℚ)` agree: its PI degree by polynomial identities
(`Ring.piDegree`, for which it is Azumaya of rank `n²`) is the PI-degree `Ring.piDegreeB` of the
theorems on skein algebras, the square root of the rank over the centre, and that rank is the
square of the PI degree. -/
theorem Ring.piDegree_matrix_two_eq_piDegreeB :
    Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ) = Ring.piDegreeB (Matrix (Fin 2) (Fin 2) ℚ) ∧
      Algebra.genericRank (Matrix (Fin 2) (Fin 2) ℚ) =
        ((Ring.piDegree (Matrix (Fin 2) (Fin 2) ℚ) ^ 2 : ℕ) : Cardinal) := by
  have h4 : Ring.rankOverCenterB (Matrix (Fin 2) (Fin 2) ℚ) = 4 := Algebra.genericRank_matrix_two
  refine ⟨?_, ?_⟩
  · rw [Ring.piDegree_matrix_two, Ring.piDegreeB, h4, Cardinal.toNat_ofNat]
    exact (Nat.sqrt_eq 2).symm
  · rw [Ring.piDegree_matrix_two, Algebra.genericRank_matrix_two]
    norm_num

end GenericRankOverCenter

namespace AzumayaSanity

section Transport

variable {R R' : Type*} [Ring R] [Ring R'] (e : R ≃+* R')

/-- The additive map `a ⊗ b ↦ e a ⊗ e b` from `R ⊗[Z(R)] Rᵐᵒᵖ` to `R' ⊗[Z(R')] R'ᵐᵒᵖ` that a ring
isomorphism `e : R ≃+* R'` induces. -/
noncomputable def tensorMap :
    R ⊗[Subring.center R] Rᵐᵒᵖ →+ R' ⊗[Subring.center R'] R'ᵐᵒᵖ :=
  TensorProduct.liftAddHom
    (AddMonoidHom.mk' (fun a => AddMonoidHom.mk'
        (fun b => e a ⊗ₜ[Subring.center R'] MulOpposite.op (e b.unop))
        (fun b c => by
          rw [MulOpposite.unop_add, map_add, MulOpposite.op_add, TensorProduct.tmul_add]))
      (fun a c => by
        ext b
        simp [TensorProduct.add_tmul]))
    (fun z a b => by
      have h1 : e (z • a) = Subring.centerCongr e z • e a := map_mul e (z : R) a
      have h2 : MulOpposite.op (e (z • b).unop) =
          Subring.centerCongr e z • MulOpposite.op (e b.unop) :=
        congrArg MulOpposite.op (map_mul e (z : R) b.unop)
      show e (z • a) ⊗ₜ[Subring.center R'] MulOpposite.op (e b.unop) =
        e a ⊗ₜ[Subring.center R'] MulOpposite.op (e (z • b).unop)
      rw [h1, h2, TensorProduct.smul_tmul])

theorem tensorMap_tmul (a : R) (b : Rᵐᵒᵖ) :
    tensorMap e (a ⊗ₜ b) = e a ⊗ₜ MulOpposite.op (e b.unop) := rfl

theorem tensorMap_symm_tensorMap (t : R ⊗[Subring.center R] Rᵐᵒᵖ) :
    tensorMap e.symm (tensorMap e t) = t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorMap_tmul]
  | add s t hs ht => rw [map_add, map_add, hs, ht]

theorem mulLeftRight_tensorMap (t : R ⊗[Subring.center R] Rᵐᵒᵖ) (x : R') :
    AlgHom.mulLeftRight (Subring.center R') R' (tensorMap e t) x =
      e (AlgHom.mulLeftRight (Subring.center R) R t (e.symm x)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => simp [tensorMap_tmul, AlgHom.mulLeftRight_apply]
  | add s t hs ht => simp [hs, ht]

/-- Membership in the ideal that a maximal ideal of the centre spans is carried by a ring
isomorphism. -/
theorem mem_span_comap_iff (m' : Ideal (Subring.center R')) (x : R) :
    x ∈ TwoSidedIdeal.span
        (Subtype.val '' ((m'.comap (Subring.centerCongr e) : Ideal (Subring.center R)) :
          Set (Subring.center R))) ↔
      e x ∈ TwoSidedIdeal.span (Subtype.val '' (m' : Set (Subring.center R'))) := by
  constructor
  · intro hx
    have hle : TwoSidedIdeal.span
        (Subtype.val '' ((m'.comap (Subring.centerCongr e) : Ideal (Subring.center R)) :
          Set (Subring.center R))) ≤
        (TwoSidedIdeal.span (Subtype.val '' (m' : Set (Subring.center R')))).comap e := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      exact (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span
        ⟨Subring.centerCongr e z, hz, rfl⟩)
    exact (TwoSidedIdeal.mem_comap _).1 (hle hx)
  · intro hx
    have hle : TwoSidedIdeal.span (Subtype.val '' (m' : Set (Subring.center R'))) ≤
        (TwoSidedIdeal.span
          (Subtype.val '' ((m'.comap (Subring.centerCongr e) : Ideal (Subring.center R)) :
            Set (Subring.center R)))).comap e.symm := by
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨z, hz, rfl⟩
      refine (TwoSidedIdeal.mem_comap _).2 (TwoSidedIdeal.subset_span
        ⟨(Subring.centerCongr e).symm z, ?_, rfl⟩)
      show Subring.centerCongr e ((Subring.centerCongr e).symm z) ∈ m'
      rwa [RingEquiv.apply_symm_apply]
    have h := (TwoSidedIdeal.mem_comap _).1 (hle hx)
    rwa [RingEquiv.symm_apply_apply] at h

end Transport

end AzumayaSanity

section AlmostAzumayaValues

open UpperTriangularTwo

/-- Being an Azumaya algebra over the centre is a property of the ring alone: it passes to every
isomorphic ring. -/
theorem Ring.IsAzumaya.of_ringEquiv {R R' : Type*} [Ring R] [Ring R'] (e : R ≃+* R')
    (h : Ring.IsAzumaya R) : Ring.IsAzumaya R' := by
  rw [Ring.isAzumaya_iff] at h ⊢
  obtain ⟨⟨hf, hp⟩, hb⟩ := h
  have := RingHomInvPair.of_ringEquiv (Subring.centerCongr e)
  have := RingHomInvPair.of_ringEquiv_symm (Subring.centerCongr e)
  let σ : R ≃ₛₗ[(Subring.centerCongr e : Subring.center R →+* Subring.center R')] R' :=
    { e with map_smul' := fun z r => map_mul e (z : R) r }
  refine ⟨⟨Module.Finite.of_surjective σ.toLinearMap σ.surjective, Module.Projective.of_equiv σ⟩,
    ?_, fun f' => ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro t ht
    have h0 : AlgHom.mulLeftRight (Subring.center R) R (tensorMap e.symm t) = 0 :=
      LinearMap.ext fun x => by
        rw [mulLeftRight_tensorMap, ht, LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    have h1 : tensorMap e.symm t = 0 := hb.1 (h0.trans (map_zero _).symm)
    have h2 := tensorMap_symm_tensorMap e.symm t
    rw [h1, map_zero] at h2
    exact h2.symm
  · let f : Module.End (Subring.center R) R :=
      { toFun := fun x => e.symm (f' (e x))
        map_add' := fun x y => by rw [map_add, map_add, map_add]
        map_smul' := fun z x => by
          have h1 : e (z • x) = Subring.centerCongr e z • e x := map_mul e (z : R) x
          rw [h1, f'.map_smul]
          refine (map_mul e.symm _ _).trans ?_
          rw [RingHom.id_apply]
          congr 1
          exact e.symm_apply_apply z }
    obtain ⟨t, ht⟩ := hb.2 f
    refine ⟨tensorMap e t, LinearMap.ext fun x => ?_⟩
    rw [mulLeftRight_tensorMap, ht]
    show e (e.symm (f' (e (e.symm x)))) = f' x
    rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Being Azumaya of rank `n²` passes to every isomorphic ring: the maximal ideals of the centres
correspond, and so do the fibres at them. -/
theorem Ring.IsAzumayaOfRankSq.of_ringEquiv {R R' : Type*} [Ring R] [Ring R'] (e : R ≃+* R')
    {n : ℕ} (h : Ring.IsAzumayaOfRankSq R n) : Ring.IsAzumayaOfRankSq R' n := by
  refine ⟨h.1.of_ringEquiv e, fun m' hm' => ?_⟩
  have hmax : (m'.comap (Subring.centerCongr e) : Ideal (Subring.center R)).IsMaximal :=
    Ideal.comap_isMaximal_of_equiv (Subring.centerCongr e)
  rw [← h.2 _ hmax]
  symm
  refine MatrixTwo.piDegree_congr (RingCon.congr e (RingCon.ext fun x y => ?_))
  rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff, ← map_sub]
  exact mem_span_comap_iff e m' (x - y)

/-- Localizing at the powers of a central unit changes nothing: `R_c ≅ R`.  In particular
`R_1 ≅ R`. -/
theorem Ring.CentralLocalization.nonempty_ringEquiv_of_isUnit {R : Type*} [Ring R]
    (c : Subring.center R) (hc : IsUnit c) :
    Nonempty (R ≃+* Ring.CentralLocalization R (Submonoid.powers c)) := by
  have H : Submonoid.powers c ≤ IsUnit.submonoid (Subring.center R) :=
    (Submonoid.powers_le).2 hc
  let a : Subring.center R ≃ₐ[Subring.center R] Localization (Submonoid.powers c) :=
    IsLocalization.atUnits (Subring.center R) (Submonoid.powers c) H
  exact ⟨((Algebra.TensorProduct.lid (Subring.center R) R).symm.trans
    (Algebra.TensorProduct.congr a AlgEquiv.refl)).toRingEquiv⟩

/-- Localizing at the powers of a central unit does not change the number of elements: the
`2 × 2` matrices over the field with two elements, localized at the powers of `1`, are still
`16`, and not the two elements of their centre. -/
theorem Ring.CentralLocalization.card_eq_of_isUnit {R : Type*} [Ring R]
    (c : Subring.center R) (hc : IsUnit c) :
    Nat.card (Ring.CentralLocalization R (Submonoid.powers c)) = Nat.card R := by
  obtain ⟨e⟩ := Ring.CentralLocalization.nonempty_ringEquiv_of_isUnit c hc
  exact Nat.card_congr e.symm.toEquiv

/-- A nonzero ring that is Azumaya of rank `n²` with `n > 0` is almost Azumaya: take `c = 1`. -/
theorem Ring.IsAzumayaOfRankSq.isAlmostAzumaya {R : Type*} [Ring R] [Nontrivial R] {n : ℕ}
    (hn : 0 < n) (h : Ring.IsAzumayaOfRankSq R n) : Ring.IsAlmostAzumaya R := by
  obtain ⟨e⟩ := Ring.CentralLocalization.nonempty_ringEquiv_of_isUnit (1 : Subring.center R)
    isUnit_one
  refine ⟨1, ?_, n, hn, h.of_ringEquiv e⟩
  rw [Submonoid.powers_one, Submonoid.mem_bot]
  exact fun h => zero_ne_one (congrArg Subtype.val h)

/-- `M₂(ℚ)` is almost Azumaya, with `n = 2`. -/
theorem Ring.isAlmostAzumaya_matrix_two : Ring.IsAlmostAzumaya (Matrix (Fin 2) (Fin 2) ℚ) :=
  Ring.isAzumayaOfRankSq_matrix_two.isAlmostAzumaya two_pos

/-- Non-instance: the upper triangular `2 × 2` rational matrices are not almost Azumaya.  Their
centre is the field of scalar matrices, so a central `c ≠ 0` is a unit, `R_c` is the ring itself,
and that ring is not Azumaya. -/
theorem Ring.not_isAlmostAzumaya_upperTriangular : ¬ Ring.IsAlmostAzumaya upperTriangular := by
  rintro ⟨c, hc, n, -, h⟩
  obtain ⟨h01, h00⟩ := center_entries c.2
  have h10 : (c : upperTriangular).1 1 0 = 0 := (c : upperTriangular).2
  have hq : (c : upperTriangular).1 0 0 ≠ 0 := by
    intro hq
    refine hc ⟨1, ?_⟩
    show c ^ 1 = 0
    rw [pow_one]
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, hq, ← h00]
  let d : Subring.center upperTriangular :=
    ⟨⟨!![((c : upperTriangular).1 0 0)⁻¹, 0; 0, ((c : upperTriangular).1 0 0)⁻¹],
        mem_upperTriangular.2 rfl⟩,
      Subring.mem_center_iff.2 fun g => Subtype.ext (by
        have hg : g.1 1 0 = 0 := g.2
        ext i j
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_two, hg, mul_comm])⟩
  have hcd : c * d = 1 := by
    refine Subtype.ext (Subtype.ext ?_)
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [d, Matrix.mul_apply, Fin.sum_univ_two, h01, h10, hq, ← h00]
  obtain ⟨e⟩ := Ring.CentralLocalization.nonempty_ringEquiv_of_isUnit c
    (IsUnit.of_mul_eq_one d hcd)
  exact Ring.not_isAzumaya_upperTriangular (h.1.of_ringEquiv e.symm)

/-- An almost Azumaya ring that is not Azumaya: the product `ℚ × T` of `ℚ` with the upper
triangular `2 × 2` rational matrices `T`. At the central idempotent `c = (1, 0)`, which is not a
unit, the localization `R_c` is commutative, the factor `T` being killed, hence Azumaya of rank
`1²`; the ring itself is not Azumaya, because `T` is not. -/
theorem Ring.isAlmostAzumaya_prod_upperTriangular :
    Ring.IsAlmostAzumaya (ℚ × upperTriangular) ∧ ¬ Ring.IsAzumaya (ℚ × upperTriangular) :=
  ⟨⟨prodIdem, zero_notMem_powers_prodIdem, 1, one_pos,
    Ring.isAzumayaOfRankSq_one_of_comm
      (Algebra.TensorProduct.mul_comm_localization_powers prodIdem prodIdem_mul_commutator)⟩,
    not_isAzumaya_center_prod_upperTriangular⟩

/-- Non-instance: `ℚ × T` is almost Azumaya without being Azumaya of rank `n²` for any `n`: the
condition is asked of the localization `R_c`, not of the ring. -/
theorem Ring.not_isAzumayaOfRankSq_prod_upperTriangular (n : ℕ) :
    Ring.IsAlmostAzumaya (ℚ × upperTriangular) ∧
      ¬ Ring.IsAzumayaOfRankSq (ℚ × upperTriangular) n :=
  ⟨Ring.isAlmostAzumaya_prod_upperTriangular.1,
    fun h => Ring.isAlmostAzumaya_prod_upperTriangular.2 h.1⟩

/-- A localization of a ring that is not commutative at a central element that is not a unit:
at the idempotent `c = (1, 0)` of `ℚ × T`, with `T` the upper triangular `2 × 2` rational
matrices, the factor `T` is killed, and `R_c` is a nonzero commutative ring. -/
theorem Ring.CentralLocalization.mul_comm_prod_upperTriangular :
    (∀ x y : Ring.CentralLocalization (ℚ × upperTriangular) (Submonoid.powers prodIdem),
        x * y = y * x) ∧
      Nontrivial (Ring.CentralLocalization (ℚ × upperTriangular) (Submonoid.powers prodIdem)) ∧
      ¬ IsUnit prodIdem ∧ ¬ ∀ x y : ℚ × upperTriangular, x * y = y * x := by
  refine ⟨Algebra.TensorProduct.mul_comm_localization_powers prodIdem prodIdem_mul_commutator,
    not_subsingleton_iff_nontrivial.1 fun hs => zero_notMem_powers_prodIdem
      ((Ring.CentralLocalization.subsingleton_iff_zero_mem _).1 hs), fun hu => ?_, fun hc => ?_⟩
  · obtain ⟨w, hw⟩ := hu.exists_right_inv
    have h2 := congrArg (fun z : Subring.center (ℚ × upperTriangular) =>
      ((z : ℚ × upperTriangular).2 : Matrix (Fin 2) (Fin 2) ℚ) 0 0) hw
    simp [coe_prodIdem] at h2
  · have h2 := congrArg (fun z : ℚ × upperTriangular => (z.2 : Matrix (Fin 2) (Fin 2) ℚ) 0 1)
      (hc (0, e11) (0, e12))
    simp [e11, e12] at h2

end AlmostAzumayaValues

namespace AzumayaSanity.MatrixTwo

/-- `s₄` vanishes on `M₂(K)` for every commutative ring `K` (Amitsur–Levitzki for `n = 2`),
checked entry by entry. -/
theorem s4_identity_of_commRing (K : Type*) [CommRing K] :
    FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) K) (wordPoly s4Words) := by
  refine FreeAlgebra.isPolynomialIdentity_of_forall_lift_eq_zero fun r => ?_
  rw [lift_wordPoly]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [s4Words, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The staircase `e₁₁, e₁₂, e₂₂` of matrix units over a commutative ring `K`. -/
def stairOver (K : Type*) [CommRing K] : ℕ → Matrix (Fin 2) (Fin 2) K
  | 0 => Matrix.single 0 0 1
  | 1 => Matrix.single 0 1 1
  | 2 => Matrix.single 1 1 1
  | _ + 3 => 0

/-- A matrix unit over a nonzero ring is not zero. -/
theorem single_one_ne_zero (K : Type*) [CommRing K] [Nontrivial K] (i j : Fin 2) :
    Matrix.single i j (1 : K) ≠ 0 := fun h => by
  have h1 := congrFun (congrFun h i) j
  simp at h1

/-- Staircase lemma over a nonzero commutative ring, for `d ≤ 3`: along the word `u` the
staircase multiplies to a nonzero matrix, and along any other word in the same letters to zero. -/
theorem stairOver_key (K : Type*) [CommRing K] [Nontrivial K] {d : ℕ} (hd : d < 4)
    (u v : List (Fin d)) (hu : ∀ i, u.count i = 1) (hv : ∀ i, v.count i = 1) :
    ((v.map fun i => stairOver K (u.idxOf i)).prod = 0 ∨ v = u) ∧
      (u.map fun i => stairOver K (u.idxOf i)).prod ≠ 0 := by
  have hu' := perm_of_count u hu
  have hv' := perm_of_count v hv
  clear hu hv
  have h00 := single_one_ne_zero K 0 0
  have h01 := single_one_ne_zero K 0 1
  obtain rfl | rfl | rfl | rfl : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  · have hall : ∀ w ∈ (List.finRange 0).permutations', w = [] := by decide
    rw [hall u hu', hall v hv']
    exact ⟨Or.inr rfl, by simp⟩
  · have hall : ∀ w ∈ (List.finRange 1).permutations', w = [0] := by decide
    rw [hall u hu', hall v hv']
    exact ⟨Or.inr rfl, by simpa [stairOver] using h00⟩
  · have hall : ∀ w ∈ (List.finRange 2).permutations', w ∈ [[0, 1], [1, 0]] := by decide
    have hu2 := hall u hu'
    have hv2 := hall v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2 hv2
    rcases hu2 with rfl | rfl <;> rcases hv2 with rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      first
      | exact Or.inr rfl
      | (left
         simp [stairOver, Matrix.single_mul_single_of_ne])
      | simpa [stairOver, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
          using h01
  · have hall : ∀ w ∈ (List.finRange 3).permutations',
        w ∈ [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] := by decide
    have hu2 := hall u hu'
    have hv2 := hall v hv'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu2 hv2
    rcases hu2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hv2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
      refine ⟨?_, ?_⟩ <;>
      first
      | exact Or.inr rfl
      | (left
         simp [stairOver, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne])
      | simpa [stairOver, Matrix.single_mul_single_same, Matrix.single_mul_single_of_ne]
          using h01

/-- `M₂(K)`, for a nonzero commutative ring `K`, has no monic multilinear identity in fewer than
four variables: evaluate along the staircase placed on a word with unit coefficient. -/
theorem no_low_identity_of_commRing (K : Type*) [CommRing K] [Nontrivial K] {d : ℕ} (hd : d < 4)
    (f : FreeAlgebra ℤ (Fin d)) (hml : FreeAlgebra.IsMultilinear f) (hmo : FreeAlgebra.Monic f) :
    ¬ FreeAlgebra.IsPolynomialIdentity (Matrix (Fin 2) (Fin 2) K) f := by
  intro hid
  obtain ⟨w, hw, -⟩ := hmo
  have hws : w ∈ (FreeAlgebra.equivMonoidAlgebraFreeMonoid f).coeff.support :=
    Finsupp.mem_support_iff.2 hw.ne_zero
  have h0 := hid.lift_eq_zero fun i => stairOver K (w.toList.idxOf i)
  rw [lift_eq_sum, Finsupp.sum_eq_single w (fun v hv hne => ?_) (fun _ => zero_smul _ _)] at h0
  · have key := (stairOver_key K hd w.toList w.toList (fun i => hml i w hws)
      (fun i => hml i w hws)).2
    rcases Int.isUnit_iff.1 hw with h | h <;> rw [h] at h0 <;> simp at h0 <;> exact key h0
  · rcases (stairOver_key K hd w.toList v.toList (fun i => hml i w hws)
      (fun i => hml i v (Finsupp.mem_support_iff.2 hv))).1 with h | h
    · rw [h, smul_zero]
    · exact absurd (FreeMonoid.toList.injective h) hne

/-- A ring on which `s₄` vanishes and which maps onto `M₂(K)`, for a nonzero commutative ring
`K`, has PI degree `2`. -/
theorem piDegree_eq_two_of_surjective {A K : Type*} [Ring A] [CommRing K] [Nontrivial K]
    (hA : FreeAlgebra.IsPolynomialIdentity A (wordPoly s4Words))
    (q : A →+* Matrix (Fin 2) (Fin 2) K) (hq : Function.Surjective q) : Ring.piDegree A = 2 := by
  rw [Ring.piDegree]
  set S := {d : ℕ | ∃ f : FreeAlgebra ℤ (Fin d), FreeAlgebra.IsMultilinear f ∧
      FreeAlgebra.Monic f ∧ FreeAlgebra.IsPolynomialIdentity A f} with hS
  have h4 : 4 ∈ S := ⟨wordPoly s4Words, s4_multilinear, s4_monic, hA⟩
  have hlow : ∀ d ∈ S, 4 ≤ d := by
    rintro d ⟨f, hml, hmo, hid⟩
    by_contra hd
    refine no_low_identity_of_commRing K (not_le.1 hd) f hml hmo
      (FreeAlgebra.isPolynomialIdentity_of_forall_lift_eq_zero fun r => ?_)
    choose a ha using fun x => hq (r x)
    have hcomp : FreeAlgebra.lift ℤ r = (q.toIntAlgHom).comp (FreeAlgebra.lift ℤ a) := by
      refine FreeAlgebra.hom_ext (funext fun x => ?_)
      show FreeAlgebra.lift ℤ r (FreeAlgebra.ι ℤ x) = q (FreeAlgebra.lift ℤ a (FreeAlgebra.ι ℤ x))
      rw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, ha]
    refine (AlgHom.congr_fun hcomp f).trans ?_
    show q (FreeAlgebra.lift ℤ a f) = 0
    rw [hid.lift_eq_zero a, map_zero]
  have hs : sInf S = 4 := le_antisymm (Nat.sInf_le h4) (le_csInf ⟨4, h4⟩ hlow)
  show sInf S / 2 = 2
  rw [hs]

/-- The `2 × 2` matrices over a nonzero commutative ring do not all commute:
`e₁₁ e₁₂ ≠ e₁₂ e₁₁`. -/
theorem not_mul_comm (K : Type*) [CommRing K] [Nontrivial K] :
    ¬ ∀ x y : Matrix (Fin 2) (Fin 2) K, x * y = y * x := fun h => by
  have h1 := congrFun (congrFun (h (Matrix.single 0 0 1) (Matrix.single 0 1 1)) 0) 1
  simp at h1

end AzumayaSanity.MatrixTwo

section OrderValues

open AzumayaSanity Polynomial AzumayaLocusSanity

/-- Value row for `Ring.piDegree`: the `2 × 2` matrices over any nonzero commutative ring have PI
degree `2`. -/
theorem Ring.piDegree_matrix_two_of_commRing (K : Type*) [CommRing K] [Nontrivial K] :
    Ring.piDegree (Matrix (Fin 2) (Fin 2) K) = 2 :=
  MatrixTwo.piDegree_eq_two_of_surjective (MatrixTwo.s4_identity_of_commRing K) (RingHom.id _)
    Function.surjective_id

/-- The `2 × 2` matrices over a nonzero commutative ring `K` are Azumaya of rank `2²`: the centre
is `K`, the matrices are Azumaya over it, and the fibre at a maximal ideal `𝔪` of the centre maps
onto the `2 × 2` matrices over the field `K/𝔪`, so it has PI degree `2`.  Here the centre need not
be a field, and there is one fibre for each maximal ideal of `K`. -/
theorem Ring.isAzumayaOfRankSq_matrix_two_of_commRing (K : Type*) [CommRing K] [Nontrivial K] :
    Ring.IsAzumayaOfRankSq (Matrix (Fin 2) (Fin 2) K) 2 := by
  obtain ⟨e⟩ := Matrix.nonempty_algEquiv_center K (Fin 2)
  have := IsAzumaya.matrix (Subring.center (Matrix (Fin 2) (Fin 2) K)) (Fin 2)
  refine ⟨IsAzumaya.of_AlgEquiv _ _ _ e.symm, fun m hm => ?_⟩
  set I := TwoSidedIdeal.span
    (Subtype.val '' (m : Set (Subring.center (Matrix (Fin 2) (Fin 2) K))))
  have : Nontrivial (Subring.center (Matrix (Fin 2) (Fin 2) K) ⧸ m) :=
    Ideal.Quotient.nontrivial_iff.2 hm.ne_top
  let φ : Matrix (Fin 2) (Fin 2) K →+*
      Matrix (Fin 2) (Fin 2) (Subring.center (Matrix (Fin 2) (Fin 2) K) ⧸ m) :=
    (Ideal.Quotient.mk m).mapMatrix.comp (e : Matrix (Fin 2) (Fin 2) K →+* _)
  have hφ : Function.Surjective φ := by
    intro N
    choose a ha using fun i j => Ideal.Quotient.mk_surjective (N i j)
    refine ⟨e.symm (Matrix.of a), ?_⟩
    show (Ideal.Quotient.mk m).mapMatrix (e (e.symm (Matrix.of a))) = N
    rw [AlgEquiv.apply_symm_apply]
    ext i j
    exact ha i j
  have hI : I ≤ TwoSidedIdeal.ker φ := by
    rw [TwoSidedIdeal.span_le]
    rintro _ ⟨z, hz, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker]
    show (Ideal.Quotient.mk m).mapMatrix (e (algebraMap _ _ z)) = 0
    rw [AlgEquiv.commutes]
    ext i j
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply]
    split_ifs
    · exact Ideal.Quotient.eq_zero_iff_mem.2 hz
    · exact map_zero _
  exact MatrixTwo.piDegree_eq_two_of_surjective
    ((MatrixTwo.s4_identity_of_commRing K).quotient I) (I.ringCon.lift φ fun a b hab => by
      rw [TwoSidedIdeal.rel_iff] at hab
      have := (TwoSidedIdeal.mem_ker φ).1 (hI hab)
      rwa [map_sub, sub_eq_zero] at this) (fun N => by
      obtain ⟨M, rfl⟩ := hφ N
      exact ⟨I.ringCon.mk' M, rfl⟩)

/-- Orders in `M₂(S)`, for a commutative domain `S`.  Let `L` be a subalgebra of `M₂(S)` that
contains `d • m` for every matrix `m`, where `d ≠ 0` is not a unit, and let `c` be the scalar
matrix of `d`, a central element of `L`.  No power of `c` is zero and `c` is not a unit of the
centre.  The localization `L_c` is the ring of `2 × 2` matrices over the localization `Z(L)_c` of
the centre: it is Azumaya of rank `n²` exactly for `n = 2`, and it is not commutative. -/
theorem Ring.CentralLocalization.isAzumayaOfRankSq_of_smul_mem {S : Type*} [CommRing S]
    [IsDomain S] (L : Subalgebra S (Matrix (Fin 2) (Fin 2) S)) {d : S} (hd : d ≠ 0)
    (hu : ¬ IsUnit d) (h : ∀ m : Matrix (Fin 2) (Fin 2) S, d • m ∈ L) :
    ∃ c : Subring.center L, (c : L) = algebraMap S L d ∧
      (0 : Subring.center L) ∉ Submonoid.powers c ∧ ¬ IsUnit c ∧
      Nonempty (Ring.CentralLocalization L (Submonoid.powers c) ≃+*
        Matrix (Fin 2) (Fin 2) (Localization (Submonoid.powers c))) ∧
      (∀ n : ℕ, Ring.IsAzumayaOfRankSq (Ring.CentralLocalization L (Submonoid.powers c)) n ↔
        n = 2) ∧
      ¬ ∀ x y : Ring.CentralLocalization L (Submonoid.powers c), x * y = y * x := by
  let c : Subring.center L :=
    ⟨algebraMap S L d, Subring.mem_center_iff.2 fun g => (Algebra.commutes d g).symm⟩
  have hc : (c : L) = algebraMap S L d := rfl
  have h0 := Subalgebra.zero_notMem_powers_of_coe_eq_algebraMap L hd c hc
  obtain ⟨e⟩ := Subalgebra.nonempty_ringEquiv_centralLocalization_of_smul_mem L hd h c hc
  have hK : Nontrivial (Localization (Submonoid.powers c)) :=
    not_subsingleton_iff_nontrivial.1 fun hs => h0 (IsLocalization.subsingleton_iff.1 hs)
  have hnt : Nontrivial (Ring.CentralLocalization L (Submonoid.powers c)) :=
    e.toEquiv.nontrivial
  have hrank : Ring.IsAzumayaOfRankSq (Ring.CentralLocalization L (Submonoid.powers c)) 2 :=
    (Ring.isAzumayaOfRankSq_matrix_two_of_commRing _).of_ringEquiv e.symm
  refine ⟨c, hc, h0, fun hcu => hu ?_, ⟨e⟩,
    fun n => ⟨fun hn => hn.eq_of_nontrivial hrank, fun hn => ?_⟩,
    fun hcomm => MatrixTwo.not_mul_comm (Localization (Submonoid.powers c)) fun x y => ?_⟩
  · obtain ⟨w, hw⟩ := hcu.exists_right_inv
    have h1 : algebraMap S (Matrix (Fin 2) (Fin 2) S) d *
        ((w : L) : Matrix (Fin 2) (Fin 2) S) = 1 :=
      congrArg (fun z : Subring.center L => ((z : L) : Matrix (Fin 2) (Fin 2) S)) hw
    have h3 := congrFun (congrFun h1 0) 0
    rw [← Algebra.smul_def, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul] at h3
    exact IsUnit.of_mul_eq_one _ h3
  · rw [hn]
    exact hrank
  · calc x * y = e (e.symm x) * e (e.symm y) := by
          rw [e.apply_symm_apply, e.apply_symm_apply]
      _ = e (e.symm x * e.symm y) := (e.map_mul _ _).symm
      _ = e (e.symm y * e.symm x) := congrArg e (hcomm _ _)
      _ = e (e.symm y) * e (e.symm x) := e.map_mul _ _
      _ = y * x := by rw [e.apply_symm_apply, e.apply_symm_apply]

/-- An almost Azumaya ring that is not Azumaya, with `n = 2`: the order `R` of the matrices in
`M₂(B)` with lower left entry divisible by `s`, for a commutative domain `B` and an element
`s ≠ 0` that is not a unit.  At the scalar matrix `c` of `s` the localization `R_c` is the ring of
`2 × 2` matrices over the localization of the centre, Azumaya of rank `2²`.  The ring `R` itself
is not Azumaya: modulo `s` the upper left entry is a ring homomorphism from `R` to a nonzero
commutative ring, and `x ↦ x₂₂ e₁₁` is then not of the form `x ↦ ∑ aᵢ x bᵢ`. -/
theorem Ring.isAlmostAzumaya_triangularOrder (B : Type*) [CommRing B] [IsDomain B] {s : B}
    (hs : s ≠ 0) (hu : ¬ IsUnit s) :
    Ring.IsAlmostAzumaya (triangularOrder B s) ∧ ¬ Ring.IsAzumaya (triangularOrder B s) := by
  obtain ⟨c, -, h0, -, -, hrank, -⟩ := Ring.CentralLocalization.isAzumayaOfRankSq_of_smul_mem
    (triangularOrder B s) hs hu (smul_mem_triangularOrder B s)
  refine ⟨⟨c, h0, 2, two_pos, (hrank 2).2 rfl⟩, ?_⟩
  refine Subalgebra.not_isAzumaya_of_apply_one_zero_mem (I := Ideal.span {s}) _
    (fun m hm => ?_) (fun h => hu (Ideal.span_singleton_eq_top.1 h))
    (fun m hm => Ideal.mem_span_singleton.2 hm)
  show s ∣ m 1 0
  rw [hm]
  exact dvd_zero s

/-- The order `R` of the matrices in `M₂(ℚ[X])` with lower left entry divisible by `X` is almost
Azumaya and not Azumaya.  The Azumaya algebra of the definition appears only after localizing, at
a central element that is not a unit, and it is not commutative: for the scalar matrix `c` of `X`
no power of `c` is zero, `c` is not a unit of the centre, `R_c` is the ring of `2 × 2` matrices
over the localization of the centre at the powers of `c`, it is Azumaya of rank `n²` exactly for
`n = 2`, and it is not commutative. -/
theorem Ring.isAlmostAzumaya_triangularOrder_polynomial :
    (Ring.IsAlmostAzumaya (triangularOrder ℚ[X] X) ∧ ¬ Ring.IsAzumaya (triangularOrder ℚ[X] X)) ∧
      ∃ c : Subring.center (triangularOrder ℚ[X] X),
        (c : triangularOrder ℚ[X] X) = algebraMap ℚ[X] (triangularOrder ℚ[X] X) X ∧
        (0 : Subring.center (triangularOrder ℚ[X] X)) ∉ Submonoid.powers c ∧ ¬ IsUnit c ∧
        Nonempty (Ring.CentralLocalization (triangularOrder ℚ[X] X) (Submonoid.powers c) ≃+*
          Matrix (Fin 2) (Fin 2) (Localization (Submonoid.powers c))) ∧
        (∀ n : ℕ, Ring.IsAzumayaOfRankSq
          (Ring.CentralLocalization (triangularOrder ℚ[X] X) (Submonoid.powers c)) n ↔ n = 2) ∧
        ¬ ∀ x y : Ring.CentralLocalization (triangularOrder ℚ[X] X) (Submonoid.powers c),
          x * y = y * x :=
  ⟨Ring.isAlmostAzumaya_triangularOrder ℚ[X] X_ne_zero not_isUnit_X,
    Ring.CentralLocalization.isAzumayaOfRankSq_of_smul_mem (triangularOrder ℚ[X] X) X_ne_zero
      not_isUnit_X (smul_mem_triangularOrder ℚ[X] X)⟩

end OrderValues
