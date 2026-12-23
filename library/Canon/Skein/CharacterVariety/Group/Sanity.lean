import Canon.Lemmas.ComplementaryLemmas.PresentationIdeal.Characterization
import Canon.Skein.CharacterVariety.Group
import Canon.Skein.CharacterVariety.SLn.Sanity
import Mathlib.Algebra.DualNumber
import Mathlib.AlgebraicGeometry.Properties
import Mathlib.RingTheory.Adjoin.Polynomial.Basic

open MvPolynomial Matrix
open scoped MatrixGroups

noncomputable section

namespace Skein

universe u v

open Published3.CharacterVariety ComplementaryLemmas

section Invariant

variable (R : Type*) [CommRing R] (n : ℕ) (I : Type*)

/-- Lemma 5.9(1): every generic matrix `A_i` is `GL_n(R)`-invariant. -/
theorem genericMatrix_mem_invariantMatrices (i : I) :
    genericMatrix R n I i ∈ invariantMatrices R n I :=
  fun g => polyMatrixConjAction_genericMatrix g i

/-- Lemma 2.2(2): the scalar matrix `s · 1` of a polynomial `s` is `GL_n(R)`-invariant exactly when
`GL_n(R)` fixes `s`. -/
theorem scalar_mem_invariantMatrices_iff [NeZero n] (s : MvPolynomial (I × Fin n × Fin n) R) :
    scalar (Fin n) s ∈ invariantMatrices R n I ↔ ∀ g, polyConjAction R n I g s = s := by
  have key (g : GL (Fin n) R) : polyMatrixConjAction R n I g (scalar (Fin n) s) =
      scalar (Fin n) (polyConjAction R n I g s) := by
    simp only [polyMatrixConjAction, scalar_apply, diagonal_map (map_zero (polyConjAction R n I g))]
    rw [← scalar_apply, ← (scalar_commute _ (fun _ => Commute.all _ _) _).eq, mul_assoc,
      Units.mul_inv, mul_one]
  refine forall_congr' fun g => ?_
  rw [key, scalar_inj]

/-- The constant matrix `E₁₂` is not `GL₂(ℚ)`-invariant: `diag(2,1) E₁₂ diag(2,1)⁻¹ = 2 E₁₂`. -/
theorem const_notMem_invariantMatrices :
    (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ).map
      (algebraMap ℚ (MvPolynomial (Unit × Fin 2 × Fin 2) ℚ)) ∉ invariantMatrices ℚ 2 Unit := by
  intro h
  let g : GL (Fin 2) ℚ := ⟨!![2, 0; 0, 1], !![1 / 2, 0; 0, 1],
    by rw [mul_fin_two, one_fin_two]; norm_num, by rw [mul_fin_two, one_fin_two]; norm_num⟩
  have h1 := congrFun (congrFun ((polyMatrixConjAction_map_algebraMap g _).symm.trans (h g)) 0) 1
  have h2 := FaithfulSMul.algebraMap_injective ℚ (MvPolynomial (Unit × Fin 2 × Fin 2) ℚ) h1
  norm_num [g, mul_apply, Fin.sum_univ_two] at h2

end Invariant

/-- An invariant matrix lies in `J` exactly when it vanishes at every representation of the group in
`SL_n(B)`, for all commutative `R`-algebras `B`. -/
theorem mem_presentationIdeal_iff {R : Type u} [CommRing R] {n : ℕ} {I : Type v}
    (rels : Set (FreeGroup I)) {x : invariantMatrices R n I} :
    x ∈ presentationIdeal R n I rels ↔
      ∀ (B : Type (max u v)) [CommRing B] [Algebra R B] (ρ : PresentedGroup rels →* SL(n, B)),
        x.1.map (aeval fun y => (ρ (PresentedGroup.of y.1)).1 y.2.1 y.2.2) = 0 := by
  rw [PresentationIdeal.mem_presentationIdeal_iff]
  refine ⟨fun h B _ _ ρ => Matrix.ext fun j k =>
    evalAt_eq_zero _ (fun r hr => lift_rep_of ρ hr) (h j k), fun h j k => ?_⟩
  have h1 := congrFun (congrFun (h (MvPolynomial (I × Fin n × Fin n) R ⧸
    representationIdeal R n rels) (classRep rels)) j) k
  have h2 : (aeval fun y => (classRep rels (PresentedGroup.of y.1)).1 y.2.1 y.2.2) =
      Ideal.Quotient.mkₐ R (representationIdeal R n rels) := MvPolynomial.algHom_ext fun y => by
    rw [aeval_X, classRep_of_apply]
    rfl
  rw [h2] at h1
  exact Ideal.Quotient.eq_zero_iff_mem.1 h1

/-- Over a field of characteristic zero, `J` is the smallest two-sided ideal that contains
`det A_i - 1` for every generator and `w(A) - 1` for every relator and that contains, with each
matrix, the scalar matrix of its trace. -/
theorem isLeast_presentationIdeal {K : Type*} [Field K] [CharZero K] {n : ℕ} {I : Type*}
    (rels : Set (FreeGroup I)) : IsLeast {J : TwoSidedIdeal (invariantMatrices K n I) |
      (∀ (i : I) x, x.1 = ((generatorMatrix K n i).det - 1) • (1 : Matrix (Fin n) (Fin n) _) →
          x ∈ J) ∧
        (∀ w x, FreeGroup.mk w ∈ rels → x.1 = wordMatrix K n w - 1 → x ∈ J) ∧
        ∀ x ∈ J, ∀ y, y.1 = x.1.trace • (1 : Matrix (Fin n) (Fin n) _) → y ∈ J}
      (presentationIdeal K n I rels) :=
  PresentationIdeal.isLeast_presentationIdeal rels

/-- Over a field of characteristic zero, the quotient by `J` is the ring of invariant matrices over
the universal representation ring of the group, as the source states. -/
theorem exists_quotient_hom_presentationIdeal {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {I : Type*} (rels : Set (FreeGroup I)) :
    ∃ φ : (presentationIdeal K n I rels).ringCon.Quotient →+*
      Matrix (Fin n) (Fin n) (SLRepRing K n (PresentedGroup rels)),
      Function.Injective φ ∧ Set.range φ = {M | ∀ g, matrixConjAction K n _ g M = M} ∧
        ∀ w x, x.1 = wordMatrix K n w → φ (RingCon.mk' _ x) =
          (universalRep K n _ (PresentedGroup.mk rels (FreeGroup.mk w))).1 :=
  PresentationIdeal.exists_quotient_hom rels

/-- The quotient by `J` depends only on the group: two presentations of isomorphic groups have
isomorphic quotients. -/
theorem nonempty_quotient_equiv_presentationIdeal (R : Type*) [CommRing R] (n : ℕ) {I I' : Type*}
    {rels : Set (FreeGroup I)} {rels' : Set (FreeGroup I')}
    (e : PresentedGroup rels ≃* PresentedGroup rels') :
    Nonempty ((presentationIdeal R n I rels).ringCon.Quotient ≃+*
      (presentationIdeal R n I' rels').ringCon.Quotient) :=
  let ⟨φ, _⟩ := PresentationIdeal.exists_quotient_equiv R n e
  ⟨φ⟩

/-- For the free group on one generator, `J` does not contain `A - 1` in `M₂`: the group has
nontrivial representations in `SL₂(ℚ)`. -/
theorem genericMatrix_sub_one_notMem_presentationIdeal :
    ¬ ∃ x ∈ presentationIdeal ℚ 2 Unit ∅, x.1 = genericMatrix ℚ 2 Unit () - 1 := by
  rintro ⟨x, hx, h⟩
  let D : SL(2, ℚ) := ⟨!![2, 0; 0, 1 / 2], by rw [det_fin_two_of]; norm_num⟩
  have h1 := congrFun (congrFun ((mem_presentationIdeal_iff ∅).1 hx ℚ
    (PresentedGroup.toGroup (f := fun _ => D) fun r hr => hr.elim)) 0) 0
  simp only [h, PresentedGroup.toGroup.of] at h1
  norm_num [D, TraceAlgebra.genericMatrix] at h1

/-- For the presentation `⟨a ∣ a⟩` of the trivial group, `J` contains `tr A - 3` in `M₃`. -/
theorem trace_sub_three_mem_presentationIdeal :
    ∃ x ∈ presentationIdeal ℚ 3 Unit {FreeGroup.of ()},
      x.1 = scalar (Fin 3) ((genericMatrix ℚ 3 Unit ()).trace - 3) := by
  have h := (isLeast_presentationIdeal (K := ℚ) (n := 3) {FreeGroup.of ()}).1
  have hA : genericMatrix ℚ 3 Unit () - 1 ∈ invariantMatrices ℚ 3 Unit :=
    Subring.sub_mem _ (genericMatrix_mem_invariantMatrices ℚ 3 Unit ()) (Subring.one_mem _)
  have ht : (genericMatrix ℚ 3 Unit () - 1).trace = (genericMatrix ℚ 3 Unit ()).trace - 3 := by
    rw [trace_sub, trace_one]
    rfl
  have hs : scalar (Fin 3) (genericMatrix ℚ 3 Unit () - 1).trace ∈ invariantMatrices ℚ 3 Unit :=
    (scalar_mem_invariantMatrices_iff ℚ 3 Unit _).2 fun g =>
      PresentationIdeal.polyConjAction_trace (hA g)
  refine ⟨⟨_, hs⟩, h.2.2 ⟨_, hA⟩ (h.2.1 [((), true)] ⟨_, hA⟩ rfl ?_) _
    (smul_one_eq_diagonal _).symm, congrArg (scalar (Fin 3)) ht⟩
  simp only [wordMatrix, List.map_cons, List.map_nil, List.prod_singleton]
  rfl

end Skein

/-- `ℚ` is generated by the empty set as a `ℚ`-algebra: `rank_ℚ ℚ = 0`. -/
theorem Algebra.generatorRank_rat_self : Algebra.generatorRank ℚ ℚ = 0 := by
  have h : Algebra.adjoin ℚ (∅ : Set ℚ) = ⊤ := by
    rw [Algebra.adjoin_empty]; exact Algebra.eq_top_iff.2 fun x => Algebra.mem_bot.2 ⟨x, rfl⟩
  exact le_antisymm ((ciInf_le' _ (⟨∅, h⟩ : {s : Set ℚ // Algebra.adjoin ℚ s = ⊤})).trans_eq
    (Cardinal.mk_eq_zero _)) zero_le

/-- `ℚ[X]` needs exactly one generator as a `ℚ`-algebra: `rank_ℚ ℚ[X] = 1`. -/
theorem Algebra.generatorRank_polynomial_rat : Algebra.generatorRank ℚ (Polynomial ℚ) = 1 := by
  have : Nonempty {s : Set (Polynomial ℚ) // Algebra.adjoin ℚ s = ⊤} :=
    ⟨⟨_, Polynomial.adjoin_X⟩⟩
  apply le_antisymm
  · exact (ciInf_le' _ (⟨{Polynomial.X}, Polynomial.adjoin_X⟩ :
      {s : Set (Polynomial ℚ) // Algebra.adjoin ℚ s = ⊤})).trans_eq (Cardinal.mk_singleton _)
  · refine le_ciInf fun s => ?_
    rw [Cardinal.one_le_iff_ne_zero, Cardinal.mk_ne_zero_iff]
    by_contra hs
    rw [not_nonempty_iff, Set.isEmpty_coe_sort] at hs
    have hX : (Polynomial.X : Polynomial ℚ) ∈ Algebra.adjoin ℚ (s : Set (Polynomial ℚ)) := by
      rw [s.2]; exact Algebra.mem_top
    rw [hs, Algebra.adjoin_empty, Algebra.mem_bot] at hX
    obtain ⟨q, hq⟩ := hX
    exact Polynomial.X_ne_C q (by rw [← hq, Polynomial.algebraMap_eq])

/-- The tangent curves `y = 0` and `y = x²` in `𝔸²_ℚ` meet in a non-reduced scheme (`x² = 0`). -/
theorem AlgebraicGeometry.schemeTheoreticInter_tangent_not_isReduced :
    ¬ IsReduced (schemeTheoreticInter (Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)})
      (Ideal.span {X 1 - X 0 ^ 2})) := by
  rw [schemeTheoreticInter, affine_isReduced_iff]
  intro h
  change _root_.IsReduced (MvPolynomial (Fin 2) ℚ ⧸
    (Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1 - X 0 ^ 2})) at h
  have hsq : (X 0 : MvPolynomial (Fin 2) ℚ) ^ 2 ∈
      Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1 - X 0 ^ 2} := by
    have h1 : (X 1 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1 - X 0 ^ 2} :=
      Ideal.mem_sup_left (Ideal.subset_span rfl)
    have h2 : (X 1 - X 0 ^ 2 : MvPolynomial (Fin 2) ℚ) ∈
        Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1 - X 0 ^ 2} :=
      Ideal.mem_sup_right (Ideal.subset_span rfl)
    have h3 := Ideal.sub_mem _ h1 h2
    rwa [sub_sub_cancel] at h3
  have hmem : (X 0 : MvPolynomial (Fin 2) ℚ) ∈
      Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1 - X 0 ^ 2} :=
    Ideal.Quotient.eq_zero_iff_mem.1 (IsNilpotent.eq_zero
      ⟨2, by rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]; exact hsq⟩)
  let f : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] DualNumber ℚ := aeval ![DualNumber.eps, 0]
  have hle : Ideal.span {(X 1 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1 - X 0 ^ 2} ≤
      RingHom.ker f := by
    refine sup_le ?_ ?_ <;> rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
      RingHom.mem_ker]
    · simp [f]
    · simp [f, pow_two, DualNumber.eps_mul_eps]
  have h0 := RingHom.mem_ker.1 (hle hmem)
  have h1 := congrArg TrivSqZeroExt.snd h0
  simp [f] at h1

/-- The transverse curves `x = 0` and `y = 0` in `𝔸²_ℚ` meet in a reduced scheme (the origin). -/
theorem AlgebraicGeometry.schemeTheoreticInter_transverse_isReduced :
    IsReduced (schemeTheoreticInter (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)})
      (Ideal.span {X 1})) := by
  rw [schemeTheoreticInter, affine_isReduced_iff]
  have key (q : MvPolynomial (Fin 2) ℚ) : q - C (constantCoeff q) ∈
      Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1} := by
    induction q using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => rw [map_add, map_add, add_sub_add_comm]; exact add_mem hp hq
    | mul_X p i hp =>
      rw [map_mul, constantCoeff_X, mul_zero, map_zero, sub_zero]
      fin_cases i
      · exact Ideal.mem_sup_left (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
      · exact Ideal.mem_sup_right (Ideal.mul_mem_left _ _ (Ideal.subset_span rfl))
  have hI : Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1} =
      RingHom.ker (constantCoeff : MvPolynomial (Fin 2) ℚ →+* ℚ) := by
    refine le_antisymm (sup_le ?_ ?_) fun p hp => ?_
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]; simp
    · rw [Ideal.span_le, Set.singleton_subset_iff, SetLike.mem_coe, RingHom.mem_ker]; simp
    · simpa [RingHom.mem_ker.1 hp] using key p
  change _root_.IsReduced (MvPolynomial (Fin 2) ℚ ⧸
    (Ideal.span {(X 0 : MvPolynomial (Fin 2) ℚ)} ⊔ Ideal.span {X 1}))
  rw [hI]
  exact isReduced_of_injective _ (RingHom.kerLift_injective _)
