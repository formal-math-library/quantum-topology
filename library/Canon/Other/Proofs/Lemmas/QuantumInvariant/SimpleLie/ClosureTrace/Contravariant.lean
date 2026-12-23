import Canon.Other.Proofs.Lemmas.QuantumGroup.BraidSymmetry.Symmetries
import Canon.Other.Proofs.Lemmas.QuantumGroup.ContravariantRelations
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.Uniqueness
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# The braiding against its transpose

The anti-automorphism of the quantum group with `E_i ↦ q_i⁻¹ F_i K_i`, `F_i ↦ q_i K_i⁻¹ E_i` and
`K γ` fixed turns the transpose of the representation of a dominant weight into a representation
with the same highest weight vector, so an invertible matrix intertwines the two. Its square
conjugates the braiding into its transpose.

## Main definitions

* `Canon.QuantumGroup.transposedRep`: the transpose after the anti-automorphism.

## Main results

* `Canon.FormalQuantumGroup.exists_kronecker_mul_braidingMatrix`
-/

noncomputable section

open Matrix MulOpposite

namespace Canon.QuantumGroup

variable {I : Type*} {D : CartanDatum I} {K : Type*} [Field K] {q : Kˣ} {ι : Type*} [Fintype ι]
  [DecidableEq ι]

/-- The transpose of a representation after the anti-automorphism fixing every `K γ`. -/
def transposedRep (π : QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K) :
    QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K :=
  (Matrix.transposeAlgEquiv ι K K).symm.toAlgHom.comp ((AlgHom.op π).comp
    ((revHom D.rootLattice q).comp ((AlgEquiv.opOp K _).symm.toAlgHom.comp
      ((AlgHom.op (lift _ _ _ (contravariant_rel (R := D.rootLattice) (q := q)))).comp
        (revHom D.rootLattice q)))))

variable (π : QuantumGroup D.rootLattice q →ₐ[K] Matrix ι ι K)

lemma transposedRep_apply (x : QuantumGroup D.rootLattice q) :
    transposedRep π x = (π (revMap D.rootLattice q
      (unop (lift _ _ _ (contravariant_rel (R := D.rootLattice) (q := q))
        (revMap D.rootLattice q x)))))ᵀ := rfl

lemma transposedRep_E (i : I) : transposedRep π (E i) =
    (((q ^ D.d i)⁻¹ : Kˣ) : K) • (π (F i) * π (QuantumGroup.K (Finsupp.single i 1)))ᵀ := by
  rw [transposedRep_apply, revMap_E, lift_E, unop_op, map_smul, revMap_mul, revMap_F, revMap_K,
    neg_neg, map_smul, map_mul, Matrix.transpose_smul]
  rfl

lemma transposedRep_F (i : I) : transposedRep π (F i) =
    ((q ^ D.d i : Kˣ) : K) • (π (QuantumGroup.K (-Finsupp.single i 1)) * π (E i))ᵀ := by
  have h : (((q ^ D.d i)⁻¹ : Kˣ) : K) •
        ((E i : QuantumGroup D.rootLattice q) * QuantumGroup.K (-(D.rootLattice.root i))) =
      ((q ^ D.d i : Kˣ) : K) • (QuantumGroup.K (-(D.rootLattice.root i)) * E i) := by
    rw [K_neg_root_mul_E, smul_smul, D.a_self, ← Units.val_mul, zpow_neg, zpow_two,
      _root_.mul_inv_rev, mul_inv_cancel_left]
  rw [transposedRep_apply, revMap_F, lift_F, unop_op, map_smul, revMap_mul, revMap_E, Ki_eq,
    revMap_K, h, map_smul, map_mul, Matrix.transpose_smul]
  rfl

lemma transposedRep_K (γ : I →₀ ℤ) :
    transposedRep π (QuantumGroup.K γ) = (π (QuantumGroup.K γ))ᵀ := by
  rw [transposedRep_apply, revMap_K, lift_K, unop_op, revMap_K, neg_neg]

end Canon.QuantumGroup

namespace Canon.FormalQuantumGroup

open QuantumGroup RootDatum.TriangularModel

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I}

/-- Powers of `q` at the pairings with the simple roots separate weights. -/
lemma eq_of_zpow_weightPairing {μ ν : I → ℤ}
    (h : ∀ i, ((laurentParam (1 : k) ^ D.weightPairing μ (Finsupp.single i 1) :
      (LaurentSeries k)ˣ) : LaurentSeries k) =
        (laurentParam (1 : k) ^ D.weightPairing ν (Finsupp.single i 1) : (LaurentSeries k)ˣ)) :
    μ = ν := funext fun i => by
  have hinj := (injective_zpow_iff_not_isOfFinOrder (x := laurentParam (1 : k))).2 fun hf => by
    obtain ⟨m, hm, em⟩ := isOfFinOrder_iff_pow_eq_one.1 hf
    exact laurentParam_pow_ne_one (one_ne_zero (α := k)) m hm em
  have e := hinj (Units.ext (h i))
  rw [D.weightPairing_single, D.weightPairing_single, one_mul, one_mul] at e
  exact mul_left_cancel₀ (by exact_mod_cast (D.d_pos i).ne') e

variable {d : I → kˣ} {n : ℕ} {Λ' : LatticeRep D (1 : k) d n} {l : I → ℤ} {top : Fin n}

/-- An invertible matrix fixing the highest weight vector intertwines the representation of a
dominant weight with its transpose. -/
theorem IsSimpleLattice.exists_intertwiner (h : IsSimpleLattice Λ' l top) (hD : D.IsFiniteType)
    (hl : D.weightLattice.IsDominant l) :
    ∃ G : Matrix (Fin n) (Fin n) (LaurentSeries k), IsUnit G ∧
      (∀ x, G * Λ'.rep x = transposedRep Λ'.rep x * G) ∧
      G *ᵥ Pi.single top 1 = Pi.single top 1 := by
  classical
  obtain ⟨ht, hw⟩ := h.weight_spec hD hl
  have hF := h.vecMul_rep_F hD hl
  obtain ⟨e, he, htop⟩ := h
  set q := laurentParam (1 : k)
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  let := Module.compHom (Fin n → LaurentSeries k)
    ((Matrix.toLinAlgEquiv' (R := LaurentSeries k) (n := Fin n)).toAlgHom.comp
      (transposedRep Λ'.rep)).toRingHom
  have hsmul : ∀ (x : QuantumGroup D.rootLattice q) (v : Fin n → LaurentSeries k),
      x • v = transposedRep Λ'.rep x *ᵥ v := fun x v => rfl
  have : IsScalarTower (LaurentSeries k) (QuantumGroup D.rootLattice q)
      (Fin n → LaurentSeries k) := ⟨fun r x v => by
    rw [hsmul, hsmul, map_smul, Matrix.smul_mulVec]⟩
  have hK : ∀ γ, transposedRep Λ'.rep (QuantumGroup.K γ) = Λ'.rep (QuantumGroup.K γ) := fun γ => by
    rw [transposedRep_K, Λ'.rep_K, Matrix.diagonal_transpose]
  have hv : Pi.single top 1 ∈ weightSpace D q (Fin n → LaurentSeries k) l :=
    mem_weightSpace_iff.2 fun i => funext fun b => by
      rw [hsmul, hK, Λ'.rep_K, Matrix.mulVec_diagonal]
      rcases eq_or_ne b top with rfl | hb
      · simp [ht, D.weightPairing_single, q]
      · simp [hb]
  have hE : ∀ i, (QuantumGroup.E i : QuantumGroup D.rootLattice q) •
      (Pi.single top 1 : Fin n → LaurentSeries k) = 0 := fun i => by
    rw [hsmul, transposedRep_E, Matrix.smul_mulVec, Matrix.mulVec_transpose,
      ← Matrix.vecMul_vecMul, hF, Matrix.zero_vecMul, smul_zero]
  have hker : singularSubmodule D q l ≤ LinearMap.ker (Verma.desc hv hE) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, singularVector, Verma.desc_mk, negHom_theta_pow]
    set m := (l i).toNat
    have hit : ∀ r : ℕ, (QuantumGroup.F i : QuantumGroup D.rootLattice q) ^ r •
        (Pi.single top 1 : Fin n → LaurentSeries k) ∈
          weightSpace D q (Fin n → LaurentSeries k) (l - (r : ℤ) • D.weightLattice.root i) := by
      intro r
      induction r with
      | zero => simpa using hv
      | succ r ih =>
        rw [pow_succ', mul_smul, Nat.cast_succ, add_smul, one_smul, ← sub_sub]
        exact F_smul_mem_weightSpace ih i
    set x := (QuantumGroup.F i : QuantumGroup D.rootLattice q) ^ (m + 1) •
      (Pi.single top 1 : Fin n → LaurentSeries k)
    funext b
    by_contra hb
    have hb' : Λ'.weight b = l - ((m + 1 : ℕ) : ℤ) • D.weightLattice.root i :=
      eq_of_zpow_weightPairing (k := k) (D := D) fun j => by
        have := congrFun (K_smul_of_mem_weightSpace (hit (m + 1)) (Finsupp.single j 1)) b
        rw [hsmul, hK, Λ'.rep_K, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
        exact mul_right_cancel₀ hb this
    have hne : weightSpace D q (DominantModule D q l) (Λ'.weight b) ≠ ⊥ :=
      (Submodule.ne_bot_iff _).2 ⟨_, Λ'.basis_mem_weightSpace e he b, Module.Basis.ne_zero _ b⟩
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).1
      (weightSpace_reflection_ne_bot hq (isIntegrable_dominantModule hq hD) hne i)
    obtain ⟨c, hc⟩ := Function.ne_iff.1 ((map_ne_zero_iff e e.injective).2 hy0)
    have hc' : Λ'.weight c = Λ'.weight b - Λ'.weight b i • D.weightLattice.root i :=
      eq_of_zpow_weightPairing (k := k) (D := D) fun j => by
        have := congrFun (congrArg e (K_smul_of_mem_weightSpace hy (Finsupp.single j 1))) c
        rw [he, map_smul, Λ'.rep_K, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul] at this
        exact mul_right_cancel₀ hc this
    obtain ⟨η, hη, eη⟩ := hw c
    have hroot : D.weightLattice.root i i = 2 := D.a_self i
    have hbi : Λ'.weight b i = -(m : ℤ) - 2 := by
      rw [hb', Pi.sub_apply, Pi.smul_apply, hroot, smul_eq_mul]
      have hli : 0 ≤ l i := hl i
      have := Int.toNat_of_nonneg hli
      push_cast
      omega
    have h0 : η + Finsupp.single i 1 = 0 := hD.rootHom_injective (by
      rw [map_add, map_zero, rootHom_single_one]
      rw [hc', hbi, hb'] at eη
      linear_combination (norm := (push_cast; module)) eη)
    have h1 := congrArg (fun z : I →₀ ℤ => z i) h0
    have h2 := hη i
    simp at h1 h2
    omega
  set φ := (singularSubmodule D q l).liftQ _ hker
  have hφtop : φ (e.symm (Pi.single top 1)) = Pi.single top 1 := by
    rw [show e.symm (Pi.single top 1) = _ from e.symm_apply_eq.2 htop.symm]
    simp [φ]
    exact (Verma.desc_mk hv hE 1).trans (by rw [map_one, one_smul])
  have := isSimpleModule_dominantModule hl hq hD
  have hinj : Function.Injective φ := (LinearMap.injective_or_eq_zero φ).resolve_right fun h0 =>
    one_ne_zero (α := LaurentSeries k) (by
      simpa [h0] using (congrFun hφtop top).symm)
  set f : (Fin n → LaurentSeries k) →ₗ[LaurentSeries k] Fin n → LaurentSeries k :=
    (φ.restrictScalars (LaurentSeries k)).comp e.symm.toLinearMap
  have hf : ∀ v, LinearMap.toMatrix' f *ᵥ v = φ (e.symm v) := fun v =>
    LinearMap.congr_fun (Matrix.toLin'_toMatrix' f) v
  refine ⟨LinearMap.toMatrix' f, Matrix.mulVec_injective_iff_isUnit.1 fun v v' e' => ?_,
    fun x => Matrix.mulVec_injective (funext fun v => ?_), (hf _).trans hφtop⟩
  · simp only [hf] at e'
    exact e.symm.injective (hinj e')
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hf, hf, ← hsmul, ← map_smul]
    congr 1
    exact e.injective (by rw [e.apply_symm_apply, he, e.apply_symm_apply])

variable [Fintype I] [DecidableEq I] {w : List I} {J : Type*} [Fintype J] [DecidableEq J]
  {size : J → ℕ} (Λ : ∀ j, LatticeRep D (1 : k) d (size j)) (h : IsStandardData D d w)

/-- The R-matrix respects the sum of the weights of the two places. -/
lemma rValue_apply_eq_zero {z x : Fin 2 → Σ j, Fin (size j)}
    (hne : sumWeight Λ (z 0) + sumWeight Λ (z 1) ≠ sumWeight Λ (x 0) + sumWeight Λ (x 1)) :
    rValue Λ h z x = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  have hH : laurentMatrix k _ (HAdic.extend (sumAction Λ) (PowerSeries.C (freeH i))) =
      Matrix.diagonal fun a => (sumWeight Λ a i : LaurentSeries k) := by
    rw [HAdic.extend_apply_C, (evaluates_sum Λ h.coe_scaling).action_H]
    refine Matrix.ext fun a b => ?_
    rcases eq_or_ne a b with rfl | hab
    · rw [laurentMatrix_apply, Matrix.diagonal_apply_eq,
        show matrixEntry a a (PowerSeries.C (Matrix.diagonal fun x => (sumWeight Λ x i : k))) =
          (sumWeight Λ a i : PowerSeries k) from PowerSeries.ext fun m => by
            rw [show (sumWeight Λ a i : PowerSeries k) = PowerSeries.C (sumWeight Λ a i : k) from
              (map_intCast (PowerSeries.C (R := k)) _).symm]
            rcases m with _ | m <;> simp [coeff_matrixEntry, PowerSeries.coeff_C, -map_intCast],
        map_intCast]
    · rw [laurentMatrix_apply, Matrix.diagonal_apply_ne _ hab,
        show matrixEntry a b (PowerSeries.C (Matrix.diagonal fun x => (sumWeight Λ x i : k))) = 0
          from PowerSeries.ext fun m => by
            rcases m with _ | m <;>
              simp [coeff_matrixEntry, PowerSeries.coeff_C, Matrix.diagonal_apply_ne _ hab],
        map_zero]
  have e := squareValue_flip_comul_mul Λ h (freeH i)
  simp only [comul, freeH, FreeAlgebra.lift_ι_apply, Sum.elim_inl, map_add, HAdic.flip,
    HAdic.mapAlgHom_placeLegs_legSeries, squareValue_legSeries] at e
  rw [← freeH, hH] at e
  have hd : ∀ p, onLeg p (Matrix.diagonal fun a => (sumWeight Λ a i : LaurentSeries k)) =
      Matrix.diagonal fun y : Fin 2 → Σ j, Fin (size j) =>
        (sumWeight Λ (y p) i : LaurentSeries k) := fun p => Matrix.ext fun a b => by
    rw [onLeg, legMatrix_apply]
    by_cases hab : a = b
    · subst hab; simp
    · rw [Matrix.diagonal_apply_ne _ hab]
      split_ifs with h1
      · refine Matrix.diagonal_apply_ne _ fun h2 => hab (funext fun q => ?_)
        rcases eq_or_ne q p with rfl | hq
        exacts [h2, h1 q hq]
      · rfl
  have e' := congrFun (congrFun e z) x
  simp only [hd, Matrix.diagonal_add, Matrix.diagonal_mul, Matrix.mul_diagonal] at e'
  by_contra h0
  refine hi ?_
  have e2 : ((sumWeight Λ (z 1) i + sumWeight Λ (z 0) i : ℤ) : LaurentSeries k) =
      ((sumWeight Λ (x 0) i + sumWeight Λ (x 1) i : ℤ) : LaurentSeries k) := by
    push_cast
    exact mul_right_cancel₀ h0 (e'.trans (mul_comm _ _))
  have : CharZero k := algebraRat.charZero k
  have : CharZero (LaurentSeries k) :=
    charZero_of_injective_ringHom (algebraMap k (LaurentSeries k)).injective
  have := Int.cast_injective e2
  simp only [Pi.add_apply]
  omega

/-- The exchange of the two places of the square of the sum. -/
abbrev flipPlaces : Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k)
    ≃ₐ[LaurentSeries k]
      Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k) :=
  Matrix.reindexAlgEquiv (LaurentSeries k) (LaurentSeries k)
    (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _))

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- An entry after the exchange of the places. -/
lemma flipPlaces_apply
    (Z : Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k))
    (z x : Fin 2 → Σ j, Fin (size j)) :
    flipPlaces Z z x = Z ![z 1, z 0] ![x 1, x 0] := by
  refine congrArg₂ Z ?_ ?_ <;> exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- The exchange of the places moves a matrix to the other place. -/
lemma flipPlaces_onLeg (p : Fin 2)
    (A : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k)) :
    flipPlaces (onLeg p A) = onLeg (Equiv.swap 0 1 p) A := Matrix.ext fun z x => by
  simp only [flipPlaces, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply,
    Matrix.submatrix_apply, onLeg, legMatrix_apply, Equiv.arrowCongr_symm, Equiv.refl_symm,
    Equiv.arrowCongr_apply, Equiv.symm_symm, Equiv.coe_refl, Function.comp_apply, id]
  fin_cases p <;> simp [Fin.forall_fin_two, Equiv.swap_apply_left, Equiv.swap_apply_right]

variable {g : J → I → ℤ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (g j) (tops j))
  (hg : ∀ j, D.weightLattice.IsDominant (g j))

include hΛ hg h in
omit [Fintype I] [DecidableEq I] in
/-- An invertible matrix on the sum that fixes colours, weights and highest weight vectors and
turns `F i` into the transpose of a multiple of `K_i⁻¹ E i`. -/
lemma exists_sum_intertwiner :
    ∃ G : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k), IsUnit G ∧
      (∀ t x, G t x ≠ 0 → t.1 = x.1 ∧ sumWeight Λ t = sumWeight Λ x) ∧
      (∀ t j, G t ⟨j, tops j⟩ = if t = ⟨j, tops j⟩ then 1 else 0) ∧
      ∀ i, (sumRep Λ (QuantumGroup.E i))ᵀ * G =
        (((laurentParam (1 : k) ^ D.d i)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) •
          (G * (sumRep Λ (QuantumGroup.F i) *
            sumRep Λ (QuantumGroup.K (Finsupp.single i 1)))) := by
  choose G hu hG htop using fun j => (hΛ j).exists_intertwiner h.isFiniteType (hg j)
  have hGb : ∀ x, blockHom (LaurentSeries k) size G * sumRep Λ x =
      blockHom _ size (fun j => transposedRep (Λ j).rep x) * blockHom _ size G := fun x => by
    rw [← map_mul, show sumRep Λ x = blockHom _ size fun j => (Λ j).rep x from rfl, ← map_mul]
    exact congrArg _ (funext fun j => hG j x)
  have hK : ∀ γ, (blockHom (LaurentSeries k) size fun j =>
      transposedRep (Λ j).rep (QuantumGroup.K γ)) = sumRep Λ (QuantumGroup.K γ) := fun γ =>
    congrArg _ (funext fun j => by
      rw [transposedRep_K, (Λ j).rep_K, Matrix.diagonal_transpose]; exact ((Λ j).rep_K γ).symm)
  refine ⟨blockHom _ size G, IsUnit.map _
    (⟨⟨G, fun j => ↑(hu j).unit⁻¹, funext fun j => (hu j).mul_val_inv,
      funext fun j => (hu j).val_inv_mul⟩, rfl⟩ : IsUnit G), fun t x ht => ?_, fun t j => ?_,
    fun i => ?_⟩
  · refine ⟨by_contra fun hne => ht (Matrix.blockDiagonal'_apply_ne _ _ _ hne),
      eq_of_zpow_weightPairing (k := k) (D := D) fun i => ?_⟩
    have e := congrFun (congrFun (hGb (QuantumGroup.K (Finsupp.single i 1))) t) x
    rw [hK, sumRep_K, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm] at e
    exact (mul_right_cancel₀ ht e).symm
  · obtain ⟨l, a⟩ := t
    rcases eq_or_ne l j with rfl | hl
    · rw [blockHom_apply, Matrix.blockDiagonal'_apply_eq]
      have := congrFun (htop l) a
      rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.single_apply] at this
      simp [this]
    · rw [blockHom_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hl, if_neg]
      simp [hl]
  · have hF : (blockHom (LaurentSeries k) size fun j =>
        transposedRep (Λ j).rep (QuantumGroup.F i)) =
          ((laurentParam (1 : k) ^ D.d i : (LaurentSeries k)ˣ) : LaurentSeries k) •
            (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1)) *
              sumRep Λ (QuantumGroup.E i))ᵀ := by
      simp only [transposedRep_F, blockHom_apply, sumRep_apply]
      rw [← Matrix.blockDiagonal'_mul, Matrix.blockDiagonal'_transpose,
        ← Matrix.blockDiagonal'_smul]
      rfl
    have e := hGb (QuantumGroup.F i)
    rw [hF, Matrix.smul_mul, Matrix.transpose_mul] at e
    have hKt : ∀ γ, (sumRep Λ (QuantumGroup.K γ))ᵀ = sumRep Λ (QuantumGroup.K γ) := fun γ => by
      rw [sumRep_K, Matrix.diagonal_transpose]
    rw [hKt, mul_assoc, show sumRep Λ (QuantumGroup.K (-Finsupp.single i 1)) *
        blockHom _ size G = blockHom _ size G * sumRep Λ (QuantumGroup.K (-Finsupp.single i 1))
      from by rw [hGb, hK]] at e
    rw [← mul_assoc (blockHom _ size G), e, Matrix.smul_mul, smul_smul, ← Units.val_mul,
      inv_mul_cancel, Units.val_one, one_smul, mul_assoc, mul_assoc, ← map_mul,
      QuantumGroup.K_mul_K, neg_add_cancel, QuantumGroup.K_zero, map_one, mul_one]

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- The transpose of a matrix on one place. -/
lemma transpose_onLeg (p : Fin 2)
    (A : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k)) :
    (onLeg p A)ᵀ = onLeg p Aᵀ := Matrix.ext fun a b => by
  rw [Matrix.transpose_apply, onLeg, legMatrix_apply, legMatrix_apply]
  split_ifs with h1 h2 h2
  exacts [rfl, absurd (fun j hj => (h1 j hj).symm) h2, absurd (fun j hj => (h2 j hj).symm) h1,
    rfl]

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- Matrices on the two places commute. -/
lemma onLeg_mul_comm {p o : Fin 2} (hpo : p ≠ o)
    (A B : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k)) :
    onLeg p A * onLeg o B = onLeg o B * onLeg p A :=
  (commute_legMatrix (k := LaurentSeries k) (m := fun _ : Fin 2 => Σ j, Fin (size j)) hpo A B).eq

omit [Algebra ℚ k] [Fintype I] [DecidableEq I] in
/-- The square of a matrix conjugates a comultiplication into the transposed one. -/
lemma transposed_comul_mul {p o : Fin 2} (hpo : p ≠ o) {r : LaurentSeries k}
    {E F K G : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k)}
    (hE : Eᵀ * G = r • (G * (F * K))) (hK : K * G = G * K) :
    (onLeg p Eᵀ + onLeg o Eᵀ * onLeg p K) * (onLeg p G * onLeg o G) =
      r • ((onLeg p G * onLeg o G) *
        (onLeg p (F * K) + onLeg o (F * K) * onLeg p K)) := by
  rw [add_mul, mul_add, smul_add]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [← mul_assoc, ← map_mul, hE, map_smul, smul_mul_assoc, map_mul, mul_assoc,
      ← onLeg_mul_comm hpo.symm G (F * K), ← mul_assoc]
  · calc onLeg o Eᵀ * onLeg p K * (onLeg p G * onLeg o G)
        = onLeg o Eᵀ * (onLeg p (K * G) * onLeg o G) := by
          simp only [map_mul, mul_assoc]
      _ = onLeg o (Eᵀ * G) * onLeg p (K * G) := by
          rw [onLeg_mul_comm hpo, ← mul_assoc, ← map_mul]
      _ = _ := by
          rw [hK, hE, map_smul, smul_mul_assoc]
          congr 1
          simp only [map_mul, mul_assoc]
          rw [← mul_assoc (onLeg p G) (onLeg o G), onLeg_mul_comm hpo, mul_assoc]
          refine congrArg (onLeg o G * ·) ?_
          rw [← mul_assoc (onLeg o K), onLeg_mul_comm hpo.symm, mul_assoc, ← mul_assoc (onLeg o F),
            onLeg_mul_comm hpo.symm, mul_assoc]

variable {G : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k)} (hu : IsUnit G)
  (hwt : ∀ t x, G t x ≠ 0 → t.1 = x.1 ∧ sumWeight Λ t = sumWeight Λ x)
  {Z : Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k)}
  (hZ : onLeg 0 G * onLeg 1 G * Z = (rValue Λ h)ᵀ * (onLeg 0 G * onLeg 1 G))

include hu hwt hZ in
/-- The transposed R-matrix, conjugated and with the places exchanged, exchanges at every `F i`. -/
lemma isFExchange_flipPlaces
    (hE : ∀ i, (sumRep Λ (QuantumGroup.E i))ᵀ * G =
      (((laurentParam (1 : k) ^ D.d i)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) •
        (G * (sumRep Λ (QuantumGroup.F i) *
          sumRep Λ (QuantumGroup.K (Finsupp.single i 1))))) :
    IsFExchange Λ (flipPlaces Z) := fun i => by
  have hN : IsUnit (onLeg (k := k) 0 G * onLeg 1 G) :=
    (hu.map (onLeg (k := k) 0)).mul (hu.map (onLeg (k := k) 1))
  set M := rValue Λ h with hM'
  set E := sumRep Λ (QuantumGroup.E i) with hE'
  set F := sumRep Λ (QuantumGroup.F i) with hF'
  set Kp := sumRep Λ (QuantumGroup.K (Finsupp.single i 1)) with hKp
  set Km := sumRep Λ (QuantumGroup.K (-Finsupp.single i 1)) with hKm
  set r := (((laurentParam (1 : k) ^ D.d i)⁻¹ : (LaurentSeries k)ˣ) : LaurentSeries k) with hr
  have hKt : Kpᵀ = Kp := by rw [hKp, sumRep_K, Matrix.diagonal_transpose]
  have hKG : Kp * G = G * Kp := Matrix.ext fun t x => by
    rw [hKp, sumRep_K, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm]
    rcases eq_or_ne (G t x) 0 with h0 | h0
    · simp [h0]
    · rw [(hwt t x h0).2]
  have hKK : Kp * Km = 1 := by
    rw [hKp, hKm, ← map_mul, QuantumGroup.K_mul_K, add_neg_cancel, QuantumGroup.K_zero, map_one]
  -- the exchange at `E i`, transposed and conjugated
  have e1 : (onLeg 0 (F * Kp) + onLeg 1 (F * Kp) * onLeg 0 Kp) * Z =
      Z * (onLeg 1 (F * Kp) + onLeg 0 (F * Kp) * onLeg 1 Kp) := by
    have eE := congrArg Matrix.transpose (rValue_mul_comul_E Λ h i)
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_add, Matrix.transpose_add,
      Matrix.transpose_mul, Matrix.transpose_mul, transpose_onLeg, transpose_onLeg,
      transpose_onLeg, transpose_onLeg, ← hE', ← hKp, hKt] at eE
    have k0 := transposed_comul_mul (show (0 : Fin 2) ≠ 1 by decide) (hE i) hKG
    have k1 := transposed_comul_mul (show (1 : Fin 2) ≠ 0 by decide) (hE i) hKG
    rw [onLeg_mul_comm (show (1 : Fin 2) ≠ 0 by decide) G G] at k1
    have hr0 : r ≠ 0 := Units.ne_zero _
    refine hN.mul_left_cancel (smul_right_injective _ hr0 ?_)
    dsimp only
    rw [← mul_assoc, ← smul_mul_assoc, ← k0, mul_assoc, hZ, ← mul_assoc, eE, mul_assoc, k1,
      mul_smul_comm, ← mul_assoc, ← hZ, mul_assoc]
  set P := onLeg 0 Km * onLeg 1 Km with hPdef
  have hP : P = Matrix.diagonal fun z : Fin 2 → Σ j, Fin (size j) =>
      ((laurentParam (1 : k) ^ (D.weightPairing (sumWeight Λ (z 0) + sumWeight Λ (z 1))
        (-Finsupp.single i 1)) : (LaurentSeries k)ˣ) : LaurentSeries k) :=
    Matrix.ext fun z x => by
      rw [hPdef, onLeg_mul_onLeg_apply, hKm, sumRep_K, Matrix.diagonal_apply,
        Matrix.diagonal_apply, Matrix.diagonal_apply]
      by_cases hzx : z = x
      · subst hzx
        simp [D.weightPairing_add_left, _root_.zpow_add]
      · rw [if_neg hzx]
        rcases not_and_or.1 fun hh : z 0 = x 0 ∧ z 1 = x 1 =>
            hzx (funext (Fin.forall_fin_two.2 hh)) with h' | h' <;> simp [h']
  have hMP : Mᵀ * P = P * Mᵀ := Matrix.ext fun z x => by
    rw [hP, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, Matrix.transpose_apply]
    rcases eq_or_ne (M x z) 0 with h0 | h0
    · simp [h0]
    · rw [show sumWeight Λ (x 0) + sumWeight Λ (x 1) = sumWeight Λ (z 0) + sumWeight Λ (z 1) from
        by_contra fun hne => h0 (rValue_apply_eq_zero Λ h hne)]
  have hNP : onLeg 0 G * onLeg 1 G * P = P * (onLeg 0 G * onLeg 1 G) := Matrix.ext fun z x => by
    rw [hP, Matrix.mul_diagonal, Matrix.diagonal_mul, mul_comm, onLeg_mul_onLeg_apply]
    rcases eq_or_ne (G (z 0) (x 0) * G (z 1) (x 1)) 0 with h0 | h0
    · simp [h0]
    · rw [(hwt _ _ (left_ne_zero_of_mul h0)).2, (hwt _ _ (right_ne_zero_of_mul h0)).2]
  have hdiag : Z * P = P * Z := hN.mul_left_cancel (by
    rw [← mul_assoc, hZ, mul_assoc, hNP, ← mul_assoc, hMP, mul_assoc, ← hZ, ← mul_assoc, ← hNP,
      mul_assoc])
  have h0 : onLeg 0 Kp * onLeg 0 Km = 1 := by rw [← map_mul, hKK, map_one]
  have h1 : onLeg 1 Kp * onLeg 1 Km = 1 := by rw [← map_mul, hKK, map_one]
  have ha : ∀ {p o : Fin 2}, p ≠ o → onLeg p Kp * onLeg p Km = 1 → onLeg o Kp * onLeg o Km = 1 →
      (onLeg p (F * Kp) + onLeg o (F * Kp) * onLeg p Kp) * (onLeg p Km * onLeg o Km) =
        onLeg p F * onLeg o Km + onLeg o F := fun {p o} _ hp ho => by
    rw [add_mul, map_mul, map_mul, mul_assoc (onLeg p F), ← mul_assoc (onLeg p Kp), hp, one_mul,
      mul_assoc, mul_assoc, ← mul_assoc (onLeg p Kp), hp, one_mul, ho, mul_one]
  have hPc : P = onLeg 1 Km * onLeg 0 Km := onLeg_mul_comm (show (0 : Fin 2) ≠ 1 by decide) _ _
  have e2 : (onLeg 0 F * onLeg 1 Km + onLeg 1 F) * Z =
      Z * (onLeg 1 F * onLeg 0 Km + onLeg 0 F) := by
    rw [← ha (show (0 : Fin 2) ≠ 1 by decide) h0 h1, ← ha (show (1 : Fin 2) ≠ 0 by decide) h1 h0,
      ← hPdef, ← hPc, mul_assoc, ← hdiag, ← mul_assoc, e1, mul_assoc]
  have := congrArg flipPlaces e2
  simp only [map_mul, map_add, flipPlaces_onLeg, Equiv.swap_apply_left,
    Equiv.swap_apply_right] at this
  exact this.symm

include hu hwt hZ hΛ hg in
/-- Its columns at the pairs with second vector of highest weight are those of the R-matrix. -/
lemma flipPlaces_apply_top
    (htop : ∀ t j, G t ⟨j, tops j⟩ = if t = ⟨j, tops j⟩ then 1 else 0)
    (z x : Fin 2 → Σ j, Fin (size j)) (hx : ∃ j, x 1 = ⟨j, tops j⟩) :
    flipPlaces Z z x = rValue Λ h z x := by
  obtain ⟨j, hj⟩ := hx
  set N := onLeg 0 G * onLeg 1 G with hN
  set x' : Fin 2 → Σ j, Fin (size j) := ![x 1, x 0]
  set z' : Fin 2 → Σ j, Fin (size j) := ![z 1, z 0]
  have hflipZ : flipPlaces Z z x = Z z' x' := flipPlaces_apply Z z x
  set P : LaurentSeries k := ((laurentParam ((D.weightDenominator : k)⁻¹) ^
    (D.symmetriserGcd * D.weightExponent (sumWeight Λ (x' 0)) (sumWeight Λ (x' 1))) :
      (LaurentSeries k)ˣ) : LaurentSeries k) with hP
  have hfirst : ∀ y, N y x' ≠ 0 → y 0 = ⟨j, tops j⟩ := fun y h0 => by
    rw [hN, onLeg_mul_onLeg_apply] at h0
    have hne := left_ne_zero_of_mul h0
    rw [show x' 0 = _ from hj, htop] at hne
    exact by_contra fun hn => hne (if_neg hn)
  have hMN : ((rValue Λ h)ᵀ * N) *ᵥ Pi.single x' 1 = P • N *ᵥ Pi.single x' 1 := funext fun t => by
    rw [Matrix.mulVec_single_one, Matrix.mulVec_single_one, Pi.smul_apply, Matrix.col_apply,
      Matrix.col_apply, Matrix.mul_apply, smul_eq_mul, Finset.sum_eq_single t]
    · rw [Matrix.transpose_apply]
      rcases eq_or_ne (N t x') 0 with h0 | h0
      · simp [h0]
      have ht := hfirst t h0
      rw [hN, onLeg_mul_onLeg_apply] at h0
      rw [rValue_apply_top Λ h hΛ hg (Or.inr ⟨j, ht⟩), if_pos rfl, hP,
        (hwt _ _ (left_ne_zero_of_mul h0)).2, (hwt _ _ (right_ne_zero_of_mul h0)).2]
    · intro y _ hy
      rw [Matrix.transpose_apply]
      rcases eq_or_ne (N y x') 0 with h0 | h0
      · simp [h0]
      rw [rValue_apply_top Λ h hΛ hg (Or.inr ⟨j, hfirst y h0⟩), if_neg hy, zero_mul]
    · simp
  have hcol : Z *ᵥ Pi.single x' 1 = P • Pi.single x' 1 :=
    Matrix.mulVec_injective_of_isUnit (A := N)
      ((hu.map (onLeg (k := k) 0)).mul (hu.map (onLeg (k := k) 1)))
      (show N *ᵥ _ = N *ᵥ _ by rw [Matrix.mulVec_mulVec, hZ, hMN, Matrix.mulVec_smul])
  have e := congrFun hcol z'
  rw [Matrix.mulVec_single_one, Matrix.col_apply, Pi.smul_apply, smul_eq_mul,
    Pi.single_apply] at e
  rw [hflipZ, e, rValue_apply_top Λ h hΛ hg (Or.inl ⟨j, hj⟩)]
  by_cases hzx : z = x
  · subst hzx
    rw [if_pos rfl, if_pos rfl, mul_one, hP, D.weightExponent_comm]
    rfl
  · rw [if_neg hzx, if_neg, mul_zero]
    intro hh
    refine hzx (funext (Fin.forall_fin_two.2 ?_))
    exact ⟨congrFun hh 1, congrFun hh 0⟩

omit hu hwt hZ in
include hΛ hg in
/-- The braiding is conjugate to its transpose by the square of an invertible matrix of the
colours. -/
theorem exists_kronecker_mul_braidingMatrix :
    ∃ G : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k), IsUnit G ∧
      (∀ t x, G t x ≠ 0 → t.1 = x.1 ∧ sumWeight Λ t = sumWeight Λ x) ∧
      Matrix.kronecker G G * (braidingMatrix Λ h).map (algebraMap _ (LaurentSeries k)) =
        ((braidingMatrix Λ h).map (algebraMap _ (LaurentSeries k)))ᵀ * Matrix.kronecker G G := by
  obtain ⟨G, hu, hwt, htop, hE⟩ := exists_sum_intertwiner Λ h hΛ hg
  set M := rValue Λ h
  set N := onLeg 0 G * onLeg 1 G with hN
  obtain ⟨U, hU⟩ := (hu.map (onLeg (k := k) 0)).mul (hu.map (onLeg (k := k) 1))
  set Z := (↑U⁻¹ : Matrix _ _ _) * Mᵀ * N
  have hNZ : N * Z = Mᵀ * N := by
    have hN1 : N * (↑U⁻¹ : Matrix _ _ _) = 1 :=
      (congrArg (fun A : Matrix _ _ _ => A * (↑U⁻¹ : Matrix _ _ _)) hU.symm).trans U.mul_inv
    simp only [Z, ← mul_assoc, hN1, one_mul]
  have hMY : flipPlaces Z = M :=
    (isFExchange_flipPlaces Λ h hu hwt hNZ hE).eq_of_eqOn_tops Λ hΛ (isFExchange_rValue Λ h)
      (flipPlaces_apply_top Λ h hΛ hg hu hwt hNZ htop)
  have hflip : flipPlaces N = N := by
    simp only [N, map_mul, flipPlaces_onLeg, Equiv.swap_apply_left, Equiv.swap_apply_right]
    exact onLeg_mul_comm (show (1 : Fin 2) ≠ 0 by decide) G G
  refine ⟨G, hu, hwt, ?_⟩
  have hkey : Mᵀ * N = flipPlaces (N * M) := by
    have hM : flipPlaces M = Z := by
      rw [← hMY]
      refine Matrix.ext fun a b => ?_
      rw [flipPlaces_apply, flipPlaces_apply]
      congr 1 <;> exact funext (Fin.forall_fin_two.2 ⟨rfl, rfl⟩)
    rw [map_mul, hflip, hM, hNZ]
  let φ : (Σ j, Fin (size j)) × (Σ j, Fin (size j)) ≃ (Fin 2 → Σ j, Fin (size j)) :=
    (piFinTwoEquiv fun _ => Σ j, Fin (size j)).symm
  let ψ : (Σ j, Fin (size j)) × (Σ j, Fin (size j)) ≃ (Fin 2 → Σ j, Fin (size j)) :=
    φ.trans (Equiv.arrowCongr (Equiv.swap (0 : Fin 2) 1) (Equiv.refl _))
  have hC : (braidingMatrix Λ h).map (algebraMap _ (LaurentSeries k)) = M.submatrix ψ φ :=
    Matrix.ext fun a b => by
      rw [Matrix.map_apply, algebraMap_braidingMatrix, Matrix.submatrix_apply]
      congr 1
      funext p
      fin_cases p <;> simp [φ, ψ, piFinTwoEquiv]
  have hGψ : Matrix.kronecker G G = N.submatrix ψ ψ := Matrix.ext fun a b => by
    rw [Matrix.submatrix_apply, hN, onLeg_mul_onLeg_apply]
    simp [φ, ψ, piFinTwoEquiv, mul_comm]
  rw [hC, Matrix.transpose_submatrix, hGψ, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    hkey]
  ext a b
  rw [Matrix.submatrix_apply, Matrix.submatrix_apply, flipPlaces_apply]
  congr 1

end Canon.FormalQuantumGroup

end
