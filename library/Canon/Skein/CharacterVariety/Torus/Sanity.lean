import Canon.Skein.CharacterVariety.Torus
import Canon.Lemmas.CharacterVariety.SL2
import Canon.Lemmas.CharacterVariety.TracePolynomial
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.FieldTheory.Fixed
import Mathlib.GroupTheory.PresentedGroup

/-!
# Tests for the character variety of the torus and its double cover

* `diagonalSL2`: the matrix `diag(l, l⁻¹)`; the values are exactly the diagonal elements of
  `SL₂(ℂ)`; traces of products of powers.
* `TorusCoverRing` and `TorusCoverRing.eval`: the ring is the ring of Laurent polynomials in
  two variables; the evaluations at the pairs of nonzero complex numbers are exactly its
  complex points, and an element vanishing at all of them is zero.
* `torusRels`: the group presented is free abelian of rank two on the two generators.
* `torusCharPoly`, `torusCharacterVariety`, `TorusCharacterRing`: Fricke's identity for the
  polynomial; the variety is the set of characters of the torus group; the complex points of
  the ring are the points of the variety.
* `torusCover` and `torusDeck`: the formula `(l + l⁻¹, m + m⁻¹, l m + l⁻¹ m⁻¹)`; the cover is
  onto, its fibres are the orbits of the deck transformation, with two points except over the
  images of the four points `(±1, ±1)`; the variety is the quotient by the deck transformation.
-/

namespace Skein.TorusCharacterSanity

open scoped MatrixGroups

/-! ### Diagonal matrices -/

/-- The matrix of `diagonalSL2 l` is `diag(l, l⁻¹)`. -/
theorem coe_diagonalSL2 (l : ℂˣ) :
    (diagonalSL2 l : Matrix (Fin 2) (Fin 2) ℂ) = !![(l : ℂ), 0; 0, (l : ℂ)⁻¹] :=
  Matrix.SpecialLinearGroup.diag2_coe' l.ne_zero

/-- The value at `2`: the matrix with rows `(2, 0)` and `(0, 1/2)`. -/
theorem coe_diagonalSL2_two :
    (diagonalSL2 (Units.mk0 2 two_ne_zero) : Matrix (Fin 2) (Fin 2) ℂ) = !![2, 0; 0, 1 / 2] := by
  rw [coe_diagonalSL2, Units.val_mk0, one_div]

/-- The same matrix as the diagonal element `CharacterVariety.sl2Diag` with entries `l` and
`l⁻¹`, the form used in the lemmas on characters. -/
theorem diagonalSL2_eq_sl2Diag (l : ℂˣ) :
    diagonalSL2 l = CharacterVariety.sl2Diag (l : ℂ) ((l⁻¹ : ℂˣ) : ℂ) (by simp) := by
  apply Subtype.ext
  rw [coe_diagonalSL2, CharacterVariety.coe_sl2Diag, Units.val_inv_eq_inv_val]

/-- The trace of `diag(l, l⁻¹)` is `l + l⁻¹`. -/
theorem trace_diagonalSL2 (l : ℂˣ) :
    Matrix.trace (diagonalSL2 l : Matrix (Fin 2) (Fin 2) ℂ) = (l : ℂ) + (l : ℂ)⁻¹ := by
  rw [coe_diagonalSL2, Matrix.trace_fin_two_of]

/-- The value at `-1` is `-1`, the central element other than the identity. -/
theorem diagonalSL2_neg_one : diagonalSL2 (-1) = -1 := by
  apply Subtype.ext
  rw [coe_diagonalSL2, Matrix.SpecialLinearGroup.coe_neg, Matrix.SpecialLinearGroup.coe_one,
    Matrix.one_fin_two]
  simp

/-- Distinct numbers give distinct diagonal matrices. -/
theorem diagonalSL2_injective : Function.Injective diagonalSL2 := fun l l' h => by
  have h1 := congrArg (fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0) h
  simp only [coe_diagonalSL2, Matrix.of_apply, Matrix.cons_val_zero] at h1
  exact Units.ext h1

/-- The values of `diagonalSL2` are exactly the diagonal elements of `SL₂(ℂ)`, those with both
off-diagonal entries zero. -/
theorem range_diagonalSL2 :
    Set.range diagonalSL2 = {A : SL(2, ℂ) | A 0 1 = 0 ∧ A 1 0 = 0} := by
  ext A
  constructor
  · rintro ⟨l, rfl⟩
    have h := coe_diagonalSL2 l
    exact ⟨by rw [h]; rfl, by rw [h]; rfl⟩
  · rintro ⟨h01, h10⟩
    have hdet := A.det_coe
    rw [Matrix.det_fin_two, h01, h10, mul_zero, sub_zero] at hdet
    refine ⟨Units.mkOfMulEqOne _ _ hdet, Subtype.ext ?_⟩
    rw [coe_diagonalSL2]
    ext i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact h01.symm
    · exact h10.symm
    · exact (eq_inv_of_mul_eq_one_right hdet).symm

/-- An element of `SL₂(ℂ)` that is not diagonal, the unipotent matrix with rows `(1, 1)` and
`(0, 1)`, is not a value of `diagonalSL2`. -/
theorem sl2Upper_not_mem_range_diagonalSL2 :
    CharacterVariety.sl2Upper (1 : ℂ) ∉ Set.range diagonalSL2 := by
  rw [range_diagonalSL2]
  rintro ⟨h, -⟩
  exact one_ne_zero h

/-- **Traces of words.**  For the pair `(diag(l, l⁻¹), diag(m, m⁻¹))` the trace of the product
of the `p`-th power of the first and the `q`-th power of the second is
`l ^ p * m ^ q + l ^ (-p) * m ^ (-q)`. -/
theorem trace_diagonalSL2_zpow_mul_zpow (l m : ℂˣ) (p q : ℤ) :
    Matrix.trace (diagonalSL2 l ^ p * diagonalSL2 m ^ q : SL(2, ℂ)).1 =
      (l : ℂ) ^ p * (m : ℂ) ^ q + (l : ℂ) ^ (-p) * (m : ℂ) ^ (-q) := by
  rw [← map_zpow, ← map_zpow, ← map_mul, trace_diagonalSL2]
  push_cast
  rw [mul_inv, zpow_neg, zpow_neg]

/-! ### The ring of Laurent polynomials and its points -/

/-- Laurent monomials multiply by adding exponents. -/
theorem laurentMonomial_mul (a b c d : ℤ) :
    TorusCoverRing.monomial a b * TorusCoverRing.monomial c d =
      TorusCoverRing.monomial (a + c) (b + d) := by
  simp only [TorusCoverRing.monomial, AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one]

/-- The ring contains the complex numbers, as the constants, so that it is uncountable. Laurent
polynomials with rational or integer coefficients form a countable ring. -/
theorem uncountable_torusCoverRing : Uncountable TorusCoverRing :=
  Function.Injective.uncountable (f := fun r : ℝ => (algebraMap ℂ TorusCoverRing) r)
    ((FaithfulSMul.algebraMap_injective ℂ TorusCoverRing).comp Complex.ofReal_injective)

/-- The Laurent monomial with exponents `0`, `0` is `1`. -/
theorem laurentMonomial_zero : TorusCoverRing.monomial 0 0 = 1 :=
  rfl

/-- Every Laurent monomial is invertible, with inverse the monomial of opposite exponents; in
particular the coordinates `l` and `m` are invertible. -/
theorem laurentMonomial_mul_neg (a b : ℤ) :
    TorusCoverRing.monomial a b * TorusCoverRing.monomial (-a) (-b) = 1 := by
  rw [laurentMonomial_mul, add_neg_cancel, add_neg_cancel, laurentMonomial_zero]

/-- The coefficients of a Laurent monomial: `1` at its own exponents and `0` elsewhere, so
that distinct exponents give distinct monomials. -/
theorem coeff_laurentMonomial (a b c d : ℤ) :
    (TorusCoverRing.monomial a b).coeff (c, d) = if (a, b) = (c, d) then 1 else 0 := by
  rw [TorusCoverRing.monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

/-- Every element of the ring is the finite sum of its coefficients times the monomials
`l ^ a * m ^ b`. -/
theorem sum_smul_laurentMonomial (f : TorusCoverRing) :
    (f.coeff.sum fun e c => c • TorusCoverRing.monomial e.1 e.2) = f := by
  have h : ∀ (e : ℤ × ℤ) (c : ℂ), c • TorusCoverRing.monomial e.1 e.2 =
      AddMonoidAlgebra.single e c := fun e c => by
    rw [TorusCoverRing.monomial, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  simp only [h]
  exact AddMonoidAlgebra.sum_coeff_single f

/-- **The ring is the ring of Laurent polynomials in two variables**: Laurent polynomials in
`l` with coefficients the Laurent polynomials in `m`, the monomial `l ^ a * m ^ b` going to
the constant `T ^ b` times `T ^ a`. -/
theorem exists_ringEquiv_laurentPolynomial :
    ∃ e : TorusCoverRing ≃+* LaurentPolynomial (LaurentPolynomial ℂ), ∀ a b : ℤ,
      e (TorusCoverRing.monomial a b) =
        LaurentPolynomial.C (LaurentPolynomial.T b) * LaurentPolynomial.T a :=
  ⟨AddMonoidAlgebra.curryRingEquiv, fun a b => by
    rw [TorusCoverRing.monomial, AddMonoidAlgebra.curryRingEquiv_single,
      ← LaurentPolynomial.single_eq_C_mul_T]
    rfl⟩

/-- Evaluation at `(l, m)` takes the monomial with exponents `a`, `b` to `l ^ a * m ^ b`. -/
theorem eval_laurentMonomial (q : ℂˣ × ℂˣ) (a b : ℤ) :
    TorusCoverRing.eval q (TorusCoverRing.monomial a b) = (q.1 : ℂ) ^ a * (q.2 : ℂ) ^ b := by
  simp only [TorusCoverRing.eval, TorusCoverRing.monomial, AddMonoidAlgebra.lift_single,
    MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, one_smul, Units.val_mul,
    Units.val_zpow_eq_zpow_val]

/-- The two coordinate functions: evaluation at `(l, m)` takes the first generator to `l` and
the second to `m`. -/
theorem eval_coordinates (q : ℂˣ × ℂˣ) :
    TorusCoverRing.eval q (TorusCoverRing.monomial 1 0) = q.1 ∧
      TorusCoverRing.eval q (TorusCoverRing.monomial 0 1) = q.2 := by
  rw [eval_laurentMonomial, eval_laurentMonomial]
  simp

/-- A value: at the point `(2, 3)` the monomial `l ^ 2 * m⁻¹` takes the value `4 / 3`. -/
theorem eval_two_three :
    TorusCoverRing.eval (Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num))
      (TorusCoverRing.monomial 2 (-1)) = 4 / 3 := by
  rw [eval_laurentMonomial]
  norm_num

/-- **The points of the ring are the pairs of nonzero complex numbers.**  Every homomorphism
of complex algebras from the ring to `ℂ` is the evaluation at exactly one point `(l, m)`. -/
theorem eval_bijective : Function.Bijective TorusCoverRing.eval := by
  constructor
  · intro q q' h
    have h1 := (eval_coordinates q).1
    have h2 := (eval_coordinates q).2
    rw [h, (eval_coordinates q').1] at h1
    rw [h, (eval_coordinates q').2] at h2
    exact Prod.ext (Units.ext h1.symm) (Units.ext h2.symm)
  · intro φ
    have hu (a b : ℤ) : φ (TorusCoverRing.monomial a b) * φ (TorusCoverRing.monomial (-a) (-b)) =
        1 := by
      rw [← map_mul, laurentMonomial_mul_neg, map_one]
    refine ⟨(Units.mkOfMulEqOne _ _ (hu 1 0), Units.mkOfMulEqOne _ _ (hu 0 1)), ?_⟩
    refine AddMonoidAlgebra.algHom_ext (fun e => ?_) (Subsingleton.elim _ _)
    obtain ⟨a, b⟩ := e
    have h : TorusCoverRing.eval (Units.mkOfMulEqOne _ _ (hu 1 0),
        Units.mkOfMulEqOne _ _ (hu 0 1)) (AddMonoidAlgebra.single (a, b) 1) = _ :=
      eval_laurentMonomial _ a b
    rw [h]
    simp only [Units.val_mkOfMulEqOne]
    have hl (n : ℤ) : φ (TorusCoverRing.monomial 1 0) ^ n = φ (TorusCoverRing.monomial n 0) := by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero, laurentMonomial_zero, map_one]
      | succ n ih =>
        rw [zpow_add_one₀ (left_ne_zero_of_mul_eq_one (hu 1 0)), ih, ← map_mul,
          laurentMonomial_mul, add_zero]
      | pred n ih =>
        rw [zpow_sub_one₀ (left_ne_zero_of_mul_eq_one (hu 1 0)), ih,
          ← eq_inv_of_mul_eq_one_right (hu 1 0), ← map_mul, laurentMonomial_mul, neg_zero,
          add_zero, ← sub_eq_add_neg]
    have hm (n : ℤ) : φ (TorusCoverRing.monomial 0 1) ^ n = φ (TorusCoverRing.monomial 0 n) := by
      induction n using Int.induction_on with
      | zero => rw [zpow_zero, laurentMonomial_zero, map_one]
      | succ n ih =>
        rw [zpow_add_one₀ (left_ne_zero_of_mul_eq_one (hu 0 1)), ih, ← map_mul,
          laurentMonomial_mul, add_zero]
      | pred n ih =>
        rw [zpow_sub_one₀ (left_ne_zero_of_mul_eq_one (hu 0 1)), ih,
          ← eq_inv_of_mul_eq_one_right (hu 0 1), ← map_mul, laurentMonomial_mul, neg_zero,
          add_zero, ← sub_eq_add_neg]
    rw [hl, hm, ← map_mul, laurentMonomial_mul, add_zero, zero_add]
    rfl

/-- **The elements of the ring are functions on `ℂˣ × ℂˣ`.**  A Laurent polynomial that takes
the value zero at every pair of nonzero complex numbers is zero. -/
theorem eq_zero_of_forall_eval_eq_zero (f : TorusCoverRing)
    (h : ∀ q, TorusCoverRing.eval q f = 0) : f = 0 := by
  obtain ⟨χ, hχ⟩ : ∃ χ : ℤ × ℤ → (ℂˣ × ℂˣ →* ℂ), ∀ e q,
      χ e q = (q.1 : ℂ) ^ e.1 * (q.2 : ℂ) ^ e.2 :=
    ⟨fun e => (Units.coeHom ℂ).comp (((zpowGroupHom e.1).comp (MonoidHom.fst ℂˣ ℂˣ)) *
      ((zpowGroupHom e.2).comp (MonoidHom.snd ℂˣ ℂˣ))), fun e q => by simp⟩
  have h2 : Function.Injective fun n : ℤ => (2 : ℂ) ^ n := fun a b hab => by
    have h3 := congrArg norm hab
    simp only [norm_zpow, Complex.norm_ofNat] at h3
    exact zpow_right_injective₀ (by norm_num) (by norm_num) h3
  have hinj : Function.Injective χ := fun e e' he => by
    have h1 := DFunLike.congr_fun he (Units.mk0 (2 : ℂ) (by norm_num), 1)
    have h3 := DFunLike.congr_fun he (1, Units.mk0 (2 : ℂ) (by norm_num))
    simp only [hχ, Units.val_mk0, Units.val_one, one_zpow, mul_one, one_mul] at h1 h3
    exact Prod.ext (h2 h1) (h2 h3)
  have hli := (linearIndependent_monoidHom (ℂˣ × ℂˣ) ℂ).comp χ hinj
  have key : Finsupp.linearCombination ℂ (fun e : ℤ × ℤ => (χ e : ℂˣ × ℂˣ → ℂ)) f.coeff = 0 := by
    funext q
    have hq := h q
    rw [TorusCoverRing.eval, AddMonoidAlgebra.lift_apply] at hq
    rw [Finsupp.linearCombination_apply, Finsupp.sum_apply']
    simpa [hχ, Units.val_zpow_eq_zpow_val] using hq
  exact AddMonoidAlgebra.coeff_injective (linearIndependent_iff.1 hli f.coeff key)

/-! ### The presentation of the torus group -/

/-- The two generators commute in the group presented by `torusRels`. -/
theorem commute_of_torusRels :
    Commute (PresentedGroup.of (rels := torusRels) 0) (PresentedGroup.of 1) := by
  have h : PresentedGroup.mk torusRels
      (FreeGroup.of 0 * FreeGroup.of 1 * (FreeGroup.of 0)⁻¹ * (FreeGroup.of 1)⁻¹) = 1 :=
    (PresentedGroup.mk_eq_one_iff).2 (Subgroup.subset_normalClosure rfl)
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h
  exact h

/-- A commuting pair of elements of a group is the image of the two generators under a
homomorphism from the group presented by `torusRels`. -/
theorem exists_hom_torusRels {G : Type*} [Group G] {a b : G} (h : Commute a b) :
    ∃ f : PresentedGroup torusRels →* G, f (PresentedGroup.of 0) = a ∧
      f (PresentedGroup.of 1) = b := by
  refine ⟨PresentedGroup.toGroup (f := ![a, b]) ?_, PresentedGroup.toGroup.of _,
    PresentedGroup.toGroup.of _⟩
  intro r hr
  rw [torusRels, Set.mem_singleton_iff] at hr
  rw [hr]
  simp only [map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [h.eq, mul_inv_cancel_right, mul_inv_cancel]

/-- A pair of elements that do not commute is not the image of the two generators: no
homomorphism to the permutations of three letters sends them to the transpositions `(0 1)`
and `(1 2)`. -/
theorem not_exists_hom_torusRels_swap :
    ¬ ∃ f : PresentedGroup torusRels →* Equiv.Perm (Fin 3),
      f (PresentedGroup.of 0) = Equiv.swap 0 1 ∧ f (PresentedGroup.of 1) = Equiv.swap 1 2 := by
  rintro ⟨f, h0, h1⟩
  have h := commute_of_torusRels.map f
  rw [h0, h1] at h
  exact absurd h.eq (by decide)

/-- **The group presented by `torusRels` is free abelian of rank two**, on the two generators:
it is isomorphic to `ℤ × ℤ`, the generators going to `(1, 0)` and `(0, 1)`. -/
theorem exists_mulEquiv_torusRels :
    ∃ e : PresentedGroup torusRels ≃* Multiplicative (ℤ × ℤ),
      e (PresentedGroup.of 0) = Multiplicative.ofAdd (1, 0) ∧
        e (PresentedGroup.of 1) = Multiplicative.ofAdd (0, 1) := by
  obtain ⟨f, hf0, hf1⟩ := exists_hom_torusRels
    (Commute.all (Multiplicative.ofAdd ((1 : ℤ), (0 : ℤ))) (Multiplicative.ofAdd (0, 1)))
  obtain ⟨g, hg⟩ : ∃ g : Multiplicative (ℤ × ℤ) →* PresentedGroup torusRels, ∀ x,
      g x = PresentedGroup.of 0 ^ x.toAdd.1 * PresentedGroup.of 1 ^ x.toAdd.2 :=
    ⟨{  toFun := fun x => PresentedGroup.of 0 ^ x.toAdd.1 * PresentedGroup.of 1 ^ x.toAdd.2
        map_one' := by
          rw [toAdd_one, Prod.fst_zero, Prod.snd_zero, zpow_zero, zpow_zero, one_mul]
        map_mul' := fun x y => by
          have hc := (commute_of_torusRels.zpow_zpow y.toAdd.1 x.toAdd.2).eq
          rw [toAdd_mul, Prod.fst_add, Prod.snd_add, zpow_add, zpow_add,
            mul_assoc (_ ^ x.toAdd.1) (_ ^ x.toAdd.2), ← mul_assoc (_ ^ x.toAdd.2), ← hc,
            mul_assoc, mul_assoc] }, fun _ => rfl⟩
  have hgf : g.comp f = MonoidHom.id _ := by
    refine PresentedGroup.ext fun i => ?_
    fin_cases i
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      show g (f (PresentedGroup.of 0)) = PresentedGroup.of 0
      rw [hf0, hg, toAdd_ofAdd, zpow_one, zpow_zero, mul_one]
    · rw [MonoidHom.comp_apply, MonoidHom.id_apply]
      show g (f (PresentedGroup.of 1)) = PresentedGroup.of 1
      rw [hf1, hg, toAdd_ofAdd, zpow_one, zpow_zero, one_mul]
  have hfg : f.comp g = MonoidHom.id _ := by
    refine MonoidHom.ext fun x => ?_
    rw [MonoidHom.comp_apply, hg, map_mul, map_zpow, map_zpow, hf0, hf1, ← ofAdd_zsmul,
      ← ofAdd_zsmul, ← ofAdd_add, MonoidHom.id_apply]
    simp
  exact ⟨f.toMulEquiv g hgf hfg, hf0, hf1⟩

/-! ### The polynomial, the variety and the ring of characters -/

/-- The value of the polynomial at a point `(x, y, z)` is `x² + y² + z² - xyz - 4`. -/
theorem eval_torusCharPoly (v : Fin 3 → ℂ) :
    MvPolynomial.eval v torusCharPoly = v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 * v 2 - 4 := by
  simp only [torusCharPoly, map_sub, map_add, map_pow, map_mul, MvPolynomial.eval_X,
    MvPolynomial.eval_ofNat]

/-- The polynomial vanishes at `(2, 2, 2)`, the traces of the trivial representation. -/
theorem eval_torusCharPoly_two : MvPolynomial.eval ![2, 2, 2] torusCharPoly = 0 := by
  rw [eval_torusCharPoly]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The polynomial takes the value `-4` at the origin. -/
theorem eval_torusCharPoly_zero : MvPolynomial.eval 0 torusCharPoly = -4 := by
  rw [eval_torusCharPoly]
  norm_num

/-- The polynomial is not zero. -/
theorem torusCharPoly_ne_zero : torusCharPoly ≠ 0 := fun h => by
  have h1 := eval_torusCharPoly_zero
  rw [h, map_zero] at h1
  norm_num at h1

/-- **Fricke's identity.**  At the traces of `A`, `B` and `A * B`, for `A`, `B` in `SL₂(ℂ)`,
the polynomial takes the value `tr (A B A⁻¹ B⁻¹) - 2`. -/
theorem eval_torusTraceCoords (A B : SL(2, ℂ)) :
    MvPolynomial.eval (torusTraceCoords A B) torusCharPoly =
      Matrix.trace (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).1 - 2 := by
  rw [eval_torusCharPoly, CharacterVariety.trace_commutator_eq]
  simp only [torusTraceCoords, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- A point of `ℂ³` lies on the character variety exactly when its coordinates satisfy
`x² + y² + z² - xyz - 4 = 0`. -/
theorem mem_torusCharacterVariety_iff (v : Fin 3 → ℂ) :
    v ∈ torusCharacterVariety ↔ v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 - v 0 * v 1 * v 2 - 4 = 0 := by
  rw [torusCharacterVariety, Set.mem_ofPred_eq, eval_torusCharPoly]

/-- The point `(2, 2, 2)` lies on the character variety. -/
theorem two_mem_torusCharacterVariety : ![2, 2, 2] ∈ torusCharacterVariety :=
  eval_torusCharPoly_two

/-- The point `(2, 0, 0)`, the traces of `1`, of `diag(i, -i)` and of their product, lies on
the character variety. -/
theorem two_zero_zero_mem_torusCharacterVariety : ![2, 0, 0] ∈ torusCharacterVariety := by
  rw [mem_torusCharacterVariety_iff]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

/-- The origin does not lie on the character variety. -/
theorem zero_not_mem_torusCharacterVariety : (0 : Fin 3 → ℂ) ∉ torusCharacterVariety := by
  rw [mem_torusCharacterVariety_iff]
  norm_num

/-- The traces of two elements of `SL₂(ℂ)` and of their product form a point of the character
variety exactly when the commutator has trace `2`; this holds when the two commute. -/
theorem torusTraceCoords_mem_iff (A B : SL(2, ℂ)) :
    torusTraceCoords A B ∈ torusCharacterVariety ↔
      Matrix.trace (A * B * A⁻¹ * B⁻¹ : SL(2, ℂ)).1 = 2 := by
  rw [torusCharacterVariety, Set.mem_ofPred_eq, eval_torusTraceCoords, sub_eq_zero]

/-- The traces of two commuting elements of `SL₂(ℂ)` and of their product form a point of the
character variety. -/
theorem torusTraceCoords_mem_of_commute {A B : SL(2, ℂ)} (h : Commute A B) :
    torusTraceCoords A B ∈ torusCharacterVariety := by
  rw [mem_torusCharacterVariety_iff]
  exact CharacterVariety.trace_cubic_of_commute h

/-- The traces of two elements of `SL₂(ℂ)` that do not commute need not form a point of the
character variety: for the unipotent matrix with rows `(1, 1)`, `(0, 1)` and the quarter turn
with rows `(0, -1)`, `(1, 0)` the traces are `(2, 0, 1)`. -/
theorem torusTraceCoords_not_mem :
    torusTraceCoords (CharacterVariety.sl2Upper 1) CharacterVariety.sl2Swap ∉
      torusCharacterVariety := by
  rw [mem_torusCharacterVariety_iff]
  simp only [torusTraceCoords, Matrix.SpecialLinearGroup.coe_mul, CharacterVariety.coe_sl2Upper,
    CharacterVariety.coe_sl2Swap, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  norm_num

/-- The traces of the pair `(diag(l, l⁻¹), diag(m, m⁻¹))` and of its product. -/
theorem torusTraceCoords_diagonalSL2 (l m : ℂˣ) :
    torusTraceCoords (diagonalSL2 l) (diagonalSL2 m) =
      ![(l : ℂ) + (l : ℂ)⁻¹, (m : ℂ) + (m : ℂ)⁻¹, (l : ℂ) * m + (l : ℂ)⁻¹ * (m : ℂ)⁻¹] := by
  rw [torusTraceCoords, ← map_mul, trace_diagonalSL2, trace_diagonalSL2, trace_diagonalSL2,
    Units.val_mul, mul_inv]

/-- **The character variety is the set of characters of the torus group.**  Its points are
exactly the triples of traces of the images of the two generators and of their product, over
the homomorphisms to `SL₂(ℂ)` from the group presented by `torusRels`. -/
theorem range_torusTraceCoords :
    (Set.range fun ρ : PresentedGroup torusRels →* SL(2, ℂ) =>
      torusTraceCoords (ρ (PresentedGroup.of 0)) (ρ (PresentedGroup.of 1))) =
        torusCharacterVariety := by
  ext v
  constructor
  · rintro ⟨ρ, rfl⟩
    exact torusTraceCoords_mem_of_commute (commute_of_torusRels.map ρ)
  · intro hv
    obtain ⟨l, m, hl, hm, h0, h1, h2⟩ :=
      CharacterVariety.exists_add_inv_triple_eq ((mem_torusCharacterVariety_iff v).1 hv)
    obtain ⟨ρ, hρ0, hρ1⟩ := exists_hom_torusRels
      ((Commute.all (Units.mk0 l hl) (Units.mk0 m hm)).map diagonalSL2)
    refine ⟨ρ, ?_⟩
    show torusTraceCoords (ρ (PresentedGroup.of 0)) (ρ (PresentedGroup.of 1)) = v
    rw [hρ0, hρ1, torusTraceCoords_diagonalSL2]
    ext i
    fin_cases i
    · exact h0
    · exact h1
    · exact h2

/-- The class of the polynomial in the ring of characters is zero. -/
theorem mk_torusCharPoly : (Ideal.Quotient.mk _ torusCharPoly : TorusCharacterRing) = 0 := by
  simp only [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, dvd_refl]

/-- The relation of the ring of characters sets the polynomial to zero, not to `2`, the value
of the trace of a commutator of commuting matrices: modulo the polynomial minus `2`, the class
of the polynomial is not zero.  Indeed the polynomial takes the value `2` at `(5/2, i/2, 0)`. -/
theorem mk_span_torusCharPoly_sub_two_ne_zero :
    Ideal.Quotient.mk (Ideal.span {torusCharPoly - 2}) torusCharPoly ≠ 0 := by
  rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
  rintro ⟨c, hc⟩
  have h := congrArg (MvPolynomial.eval ![5 / 2, Complex.I / 2, 0]) hc
  rw [map_mul, map_sub, MvPolynomial.eval_ofNat, eval_torusCharPoly] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, div_pow,
    Complex.I_sq] at h
  norm_num at h

/-- The class of a polynomial in the ring of characters is zero exactly when the polynomial
is a multiple of `x² + y² + z² - xyz - 4`. -/
theorem mk_eq_zero_iff_torusCharPoly_dvd (f : MvPolynomial (Fin 3) ℂ) :
    (Ideal.Quotient.mk _ f : TorusCharacterRing) = 0 ↔ torusCharPoly ∣ f := by
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

/-- **The relation.**  The classes `x`, `y`, `z` of the three variables satisfy
`x² + y² + z² - xyz - 4 = 0` in the ring of characters. -/
theorem torusCharacterRing_relation :
    (Ideal.Quotient.mk _ (MvPolynomial.X 0) : TorusCharacterRing) ^ 2 +
      Ideal.Quotient.mk _ (MvPolynomial.X 1) ^ 2 + Ideal.Quotient.mk _ (MvPolynomial.X 2) ^ 2 -
      Ideal.Quotient.mk _ (MvPolynomial.X 0) * Ideal.Quotient.mk _ (MvPolynomial.X 1) *
        Ideal.Quotient.mk _ (MvPolynomial.X 2) - 4 = 0 := by
  have h : Ideal.Quotient.mk (Ideal.span {torusCharPoly})
      (MvPolynomial.X 0 ^ 2 + MvPolynomial.X 1 ^ 2 + MvPolynomial.X 2 ^ 2 -
        MvPolynomial.X 0 * MvPolynomial.X 1 * MvPolynomial.X 2 - 4) = 0 :=
    mk_torusCharPoly
  simpa only [map_sub, map_add, map_pow, map_mul, map_ofNat] using h

/-- The classes of the three variables generate the ring of characters. -/
theorem adjoin_range_mk_X :
    Algebra.adjoin ℂ (Set.range fun i : Fin 3 =>
      (Ideal.Quotient.mk _ (MvPolynomial.X i) : TorusCharacterRing)) = ⊤ := by
  have h := congrArg (Subalgebra.map (Ideal.Quotient.mkₐ ℂ (Ideal.span {torusCharPoly})))
    (MvPolynomial.adjoin_range_X (R := ℂ) (σ := Fin 3))
  rw [AlgHom.map_adjoin, Algebra.map_top, ← Set.range_comp,
    (AlgHom.range_eq_top _).2 (Ideal.Quotient.mkₐ_surjective ℂ _)] at h
  exact h

/-- **The points of the ring of characters are the points of the character variety.**  A
homomorphism of complex algebras from the ring to `ℂ` with prescribed values on the classes of
the three variables exists exactly when these values form a point of the variety. -/
theorem exists_algHom_torusCharacterRing_iff (v : Fin 3 → ℂ) :
    (∃ φ : TorusCharacterRing →ₐ[ℂ] ℂ, ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X i)) = v i) ↔
      v ∈ torusCharacterVariety := by
  constructor
  · rintro ⟨φ, hφ⟩
    have h : φ.comp (Ideal.Quotient.mkₐ ℂ _) = MvPolynomial.aeval v :=
      MvPolynomial.algHom_ext fun i => by
        rw [MvPolynomial.aeval_X]
        exact hφ i
    have h1 := DFunLike.congr_fun h torusCharPoly
    rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, mk_torusCharPoly, map_zero] at h1
    exact h1.symm
  · intro hv
    refine ⟨Ideal.Quotient.liftₐ _ (MvPolynomial.aeval v) fun f hf => ?_, fun i => ?_⟩
    · obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
      rw [map_mul, show MvPolynomial.aeval v torusCharPoly = 0 from hv, mul_zero]
    · exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (MvPolynomial.aeval_X v i)

/-- The relation of the ring of characters cannot be replaced by the polynomial minus `2`: the
complex points of that quotient are not the points of the character variety.  Indeed none of
them lies over the point `(2, 2, 2)` of the variety. -/
theorem not_forall_exists_algHom_span_sub_two_iff :
    ¬ ∀ v : Fin 3 → ℂ,
      (∃ φ : (MvPolynomial (Fin 3) ℂ ⧸ Ideal.span {torusCharPoly - 2}) →ₐ[ℂ] ℂ,
        ∀ i, φ (Ideal.Quotient.mk _ (MvPolynomial.X i)) = v i) ↔ v ∈ torusCharacterVariety := by
  intro h
  obtain ⟨φ, hφ⟩ := (h ![2, 2, 2]).2 two_mem_torusCharacterVariety
  have h1 : φ.comp (Ideal.Quotient.mkₐ ℂ (Ideal.span {torusCharPoly - 2})) =
      MvPolynomial.aeval ![2, 2, 2] :=
    MvPolynomial.algHom_ext fun i => by
      rw [MvPolynomial.aeval_X]
      exact hφ i
  have h2 := DFunLike.congr_fun h1 (torusCharPoly - 2)
  rw [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _), map_zero] at h2
  simp only [torusCharPoly, map_sub, map_add, map_pow, map_mul, MvPolynomial.aeval_X, map_ofNat,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h2
  norm_num at h2

/-! ### The cover and its deck transformation -/

/-- **The formula for the cover**: `p(l, m) = (l + l⁻¹, m + m⁻¹, l m + l⁻¹ m⁻¹)`. -/
theorem coe_torusCover (q : ℂˣ × ℂˣ) :
    (torusCover q : Fin 3 → ℂ) =
      ![(q.1 : ℂ) + (q.1 : ℂ)⁻¹, (q.2 : ℂ) + (q.2 : ℂ)⁻¹,
        (q.1 : ℂ) * q.2 + (q.1 : ℂ)⁻¹ * (q.2 : ℂ)⁻¹] :=
  torusTraceCoords_diagonalSL2 q.1 q.2

/-- The image of the point `(1, 1)` is `(2, 2, 2)`. -/
theorem coe_torusCover_one : (torusCover 1 : Fin 3 → ℂ) = ![2, 2, 2] := by
  rw [coe_torusCover]
  norm_num

/-- The image of the point `(2, 3)` is `(5/2, 10/3, 37/6)`. -/
theorem coe_torusCover_two_three :
    (torusCover (Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)) :
      Fin 3 → ℂ) = ![5 / 2, 10 / 3, 37 / 6] := by
  rw [coe_torusCover]
  norm_num

/-- The deck transformation at the point `(2, 3)`. -/
theorem torusDeck_two_three :
    torusDeck (Units.mk0 (2 : ℂ) (by norm_num), Units.mk0 (3 : ℂ) (by norm_num)) =
      (Units.mk0 (1 / 2 : ℂ) (by norm_num), Units.mk0 (1 / 3 : ℂ) (by norm_num)) := by
  refine Prod.ext (Units.ext ?_) (Units.ext ?_)
  · simp [torusDeck]
  · simp [torusDeck]

/-- The deck transformation is the inversion of the group `ℂˣ × ℂˣ`. -/
theorem torusDeck_eq_inv (q : ℂˣ × ℂˣ) : torusDeck q = q⁻¹ :=
  rfl

/-- The deck transformation is an involution. -/
theorem torusDeck_involutive : Function.Involutive torusDeck := fun q => by
  rw [torusDeck_eq_inv, torusDeck_eq_inv, inv_inv]

/-- The cover is unchanged by the deck transformation. -/
theorem torusCover_torusDeck (q : ℂˣ × ℂˣ) : torusCover (torusDeck q) = torusCover q := by
  apply Subtype.ext
  rw [coe_torusCover, coe_torusCover]
  show ![((q.1⁻¹ : ℂˣ) : ℂ) + ((q.1⁻¹ : ℂˣ) : ℂ)⁻¹, ((q.2⁻¹ : ℂˣ) : ℂ) + ((q.2⁻¹ : ℂˣ) : ℂ)⁻¹,
    ((q.1⁻¹ : ℂˣ) : ℂ) * ((q.2⁻¹ : ℂˣ) : ℂ) +
      ((q.1⁻¹ : ℂˣ) : ℂ)⁻¹ * ((q.2⁻¹ : ℂˣ) : ℂ)⁻¹] = _
  simp only [Units.val_inv_eq_inv_val, inv_inv]
  rw [add_comm ((q.1 : ℂ)⁻¹), add_comm ((q.2 : ℂ)⁻¹), add_comm ((q.1 : ℂ)⁻¹ * (q.2 : ℂ)⁻¹)]

/-- **The fibres of the cover are the orbits of the deck transformation.** -/
theorem torusCover_eq_iff (q q' : ℂˣ × ℂˣ) :
    torusCover q' = torusCover q ↔ q' = q ∨ q' = torusDeck q := by
  constructor
  · intro h
    have h1 := congrArg Subtype.val h
    rw [coe_torusCover, coe_torusCover] at h1
    have h2 := (CharacterVariety.add_inv_triple_eq_iff q.1.ne_zero q.2.ne_zero q'.1.ne_zero
      q'.2.ne_zero).1 ⟨(congrFun h1 0).symm, (congrFun h1 1).symm, (congrFun h1 2).symm⟩
    rcases h2 with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · exact Or.inl (Prod.ext (Units.ext e1) (Units.ext e2))
    · refine Or.inr (Prod.ext (Units.ext ?_) (Units.ext ?_))
      · exact e1.trans (Units.val_inv_eq_inv_val q.1).symm
      · exact e2.trans (Units.val_inv_eq_inv_val q.2).symm
  · rintro (rfl | rfl)
    · rfl
    · exact torusCover_torusDeck q

/-- **The cover is onto the character variety.** -/
theorem torusCover_surjective : Function.Surjective torusCover := fun v => by
  obtain ⟨l, m, hl, hm, h0, h1, h2⟩ :=
    CharacterVariety.exists_add_inv_triple_eq ((mem_torusCharacterVariety_iff v).1 v.2)
  refine ⟨(Units.mk0 l hl, Units.mk0 m hm), Subtype.ext ?_⟩
  rw [coe_torusCover]
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

/-- **The branch points.**  The points fixed by the deck transformation are the four points
`(±1, ±1)`. -/
theorem torusDeck_eq_self_iff (q : ℂˣ × ℂˣ) :
    torusDeck q = q ↔ (q.1 = 1 ∨ q.1 = -1) ∧ (q.2 = 1 ∨ q.2 = -1) := by
  have h (u : ℂˣ) : u⁻¹ = u ↔ u = 1 ∨ u = -1 := by
    have h1 : u⁻¹ = u ↔ (u : ℂ) * u = 1 := by
      rw [inv_eq_iff_eq_inv, ← mul_eq_one_iff_eq_inv, Units.ext_iff, Units.val_mul, Units.val_one]
    rw [h1, mul_self_eq_one_iff, Units.ext_iff, Units.ext_iff, Units.val_one, Units.val_neg,
      Units.val_one]
  rw [torusDeck, Prod.ext_iff, h, h]

/-- The deck transformation is not the identity: it moves the point `(2, 3)`. -/
theorem torusDeck_ne_id : torusDeck ≠ id := fun h => by
  have h1 := ((torusDeck_eq_self_iff (Units.mk0 (2 : ℂ) (by norm_num),
    Units.mk0 (3 : ℂ) (by norm_num))).1 (congrFun h _)).1
  rcases h1 with h2 | h2
  · have h3 := congrArg Units.val h2
    norm_num at h3
  · have h3 := congrArg Units.val h2
    norm_num at h3

/-- **The cover is two to one away from the branch points.**  The fibre through a point has
one element at the four points `(±1, ±1)` and two elements otherwise. -/
theorem ncard_preimage_torusCover (q : ℂˣ × ℂˣ) :
    (torusCover ⁻¹' {torusCover q}).ncard = if torusDeck q = q then 1 else 2 := by
  have h : torusCover ⁻¹' {torusCover q} = {q, torusDeck q} := by
    ext q'
    exact torusCover_eq_iff q q'
  rw [h]
  split_ifs with hq
  · rw [hq, Set.pair_eq_singleton, Set.ncard_singleton]
  · exact Set.ncard_pair (Ne.symm hq)

/-- A self-map of `ℂˣ × ℂˣ` over the character variety takes every point to itself or to its
image under the deck transformation. -/
theorem eq_or_eq_torusDeck_of_torusCover_comp {θ : ℂˣ × ℂˣ → ℂˣ × ℂˣ}
    (h : ∀ q, torusCover (θ q) = torusCover q) (q : ℂˣ × ℂˣ) : θ q = q ∨ θ q = torusDeck q :=
  (torusCover_eq_iff q (θ q)).1 (h q)

/-- **The character variety is the quotient of `ℂˣ × ℂˣ` by the deck transformation**: the
cover induces a bijection from the quotient onto the variety. -/
theorem exists_equiv_quot_torusDeck :
    ∃ e : Quot (fun q q' : ℂˣ × ℂˣ => q' = torusDeck q) ≃ torusCharacterVariety,
      ∀ q, e (Quot.mk _ q) = torusCover q := by
  have hlift : ∀ q q' : ℂˣ × ℂˣ, q' = torusDeck q → torusCover q = torusCover q' := by
    rintro q _ rfl
    exact (torusCover_torusDeck q).symm
  refine ⟨Equiv.ofBijective (Quot.lift torusCover hlift) ⟨?_, ?_⟩, fun q => rfl⟩
  · rintro ⟨q⟩ ⟨q'⟩ h
    rcases (torusCover_eq_iff q q').1 (Eq.symm h) with rfl | h1
    · rfl
    · exact Quot.sound h1
  · intro v
    obtain ⟨q, rfl⟩ := torusCover_surjective v
    exact ⟨Quot.mk _ q, rfl⟩

/-! ### The maps of rings dual to the cover and to the deck transformation -/

/-- The dual of the deck transformation takes the monomial `l ^ a * m ^ b` to
`l ^ (-a) * m ^ (-b)`. -/
theorem torusDeckDual_laurentMonomial (a b : ℤ) :
    torusDeckDual (TorusCoverRing.monomial a b) = TorusCoverRing.monomial (-a) (-b) := by
  simp [torusDeckDual, TorusCoverRing.monomial]

/-- The dual of the deck transformation is the pullback of functions: the value of its image
at a point is the value of the function at the image of the point. -/
theorem eval_torusDeckDual (q : ℂˣ × ℂˣ) (f : TorusCoverRing) :
    TorusCoverRing.eval q (torusDeckDual f) = TorusCoverRing.eval (torusDeck q) f := by
  have h : (TorusCoverRing.eval q).comp torusDeckDual = TorusCoverRing.eval (torusDeck q) := by
    refine AddMonoidAlgebra.algHom_ext (fun e => ?_) (Subsingleton.elim _ _)
    obtain ⟨a, b⟩ := e
    have h1 := eval_laurentMonomial (torusDeck q) a b
    have h2 := eval_laurentMonomial q (-a) (-b)
    rw [AlgHom.comp_apply]
    rw [TorusCoverRing.monomial] at h1 h2
    have h3 := torusDeckDual_laurentMonomial a b
    rw [TorusCoverRing.monomial, TorusCoverRing.monomial] at h3
    rw [h3, h1, h2]
    show _ = ((q.1⁻¹ : ℂˣ) : ℂ) ^ a * ((q.2⁻¹ : ℂˣ) : ℂ) ^ b
    rw [Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val, inv_zpow', inv_zpow']
  exact DFunLike.congr_fun h f

/-- The dual of the cover takes the classes of the three variables to `l + l⁻¹`, `m + m⁻¹`
and `l m + l⁻¹ m⁻¹`. -/
theorem torusCoverDual_mk_X :
    torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
        TorusCoverRing.monomial 1 0 + TorusCoverRing.monomial (-1) 0 ∧
      torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
        TorusCoverRing.monomial 0 1 + TorusCoverRing.monomial 0 (-1) ∧
      torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 2)) =
        TorusCoverRing.monomial 1 1 + TorusCoverRing.monomial (-1) (-1) := by
  refine ⟨?_, ?_, ?_⟩ <;>
    exact (Ideal.Quotient.liftₐ_apply _ _ _ _).trans (MvPolynomial.aeval_X _ _)

/-- The dual of the cover is the pullback of functions: the value of the image of the class
of a polynomial at a point is the value of the polynomial at the image of the point. -/
theorem eval_torusCoverDual (q : ℂˣ × ℂˣ) (g : MvPolynomial (Fin 3) ℂ) :
    TorusCoverRing.eval q (torusCoverDual (Ideal.Quotient.mk _ g)) =
      MvPolynomial.eval (torusCover q : Fin 3 → ℂ) g := by
  have h : ((TorusCoverRing.eval q).comp torusCoverDual).comp
      (Ideal.Quotient.mkₐ ℂ (Ideal.span {torusCharPoly})) =
        MvPolynomial.aeval (torusCover q : Fin 3 → ℂ) := by
    refine MvPolynomial.algHom_ext fun i => ?_
    rw [AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, MvPolynomial.aeval_X,
      coe_torusCover]
    fin_cases i
    · show TorusCoverRing.eval q (torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 0))) = _
      rw [torusCoverDual_mk_X.1, map_add, eval_laurentMonomial, eval_laurentMonomial]
      simp
    · show TorusCoverRing.eval q (torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 1))) = _
      rw [torusCoverDual_mk_X.2.1, map_add, eval_laurentMonomial, eval_laurentMonomial]
      simp
    · show TorusCoverRing.eval q (torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 2))) = _
      rw [torusCoverDual_mk_X.2.2, map_add, eval_laurentMonomial, eval_laurentMonomial]
      simp
  exact DFunLike.congr_fun h g

/-- **Every complex point of the ring of characters comes from the torus.**  A homomorphism of
complex algebras from the ring of characters to `ℂ` is the dual of the cover followed by the
evaluation at a pair of nonzero complex numbers. -/
theorem exists_eval_comp_torusCoverDual (φ : TorusCharacterRing →ₐ[ℂ] ℂ) :
    ∃ q : ℂˣ × ℂˣ, φ = (TorusCoverRing.eval q).comp torusCoverDual := by
  have hv := (exists_algHom_torusCharacterRing_iff
    fun i => φ (Ideal.Quotient.mk _ (MvPolynomial.X i))).1 ⟨φ, fun _ => rfl⟩
  obtain ⟨q, hq⟩ := torusCover_surjective ⟨_, hv⟩
  refine ⟨q, Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)⟩
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk,
    eval_torusCoverDual, hq, MvPolynomial.eval_X]

/-- The image of the dual of the cover consists of Laurent polynomials fixed by the dual of
the deck transformation. -/
theorem torusDeckDual_comp_torusCoverDual : torusDeckDual.comp torusCoverDual = torusCoverDual := by
  refine Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i => ?_)
  rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
  fin_cases i
  · show torusDeckDual (torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 0))) =
      torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 0))
    rw [torusCoverDual_mk_X.1, map_add, torusDeckDual_laurentMonomial,
      torusDeckDual_laurentMonomial, neg_neg, neg_zero, add_comm]
  · show torusDeckDual (torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 1))) =
      torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 1))
    rw [torusCoverDual_mk_X.2.1, map_add, torusDeckDual_laurentMonomial,
      torusDeckDual_laurentMonomial, neg_neg, neg_zero, add_comm]
  · show torusDeckDual (torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 2))) =
      torusCoverDual (Ideal.Quotient.mk _ (MvPolynomial.X 2))
    rw [torusCoverDual_mk_X.2.2, map_add, torusDeckDual_laurentMonomial,
      torusDeckDual_laurentMonomial, neg_neg, add_comm]

end Skein.TorusCharacterSanity
