import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeightForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeSum

/-!
# The R-matrix series on sums of lattice representations

Over Laurent series the value of `R = D Θ⁻¹` on the square of a sum of lattice representations
exchanges the comultiplication with its opposite. If the representations are those of dominant
weights, its column at a pair whose second vector has highest weight, and its row at a pair whose
first vector has, are those of the Cartan factor `D`.

## Main definitions

* `Canon.FormalQuantumGroup.rValue`: the matrix of the R-matrix series.

## Main results

* `Canon.FormalQuantumGroup.rValue_mul_comul_F`, `rValue_mul_comul_E`
* `Canon.FormalQuantumGroup.rValue_apply_top`
-/

noncomputable section

open Matrix PowerSeries

namespace Canon.FormalQuantumGroup

variable {I : Type*} {k : Type*} [Field k] [Algebra ℚ k] {D : CartanDatum I} {d : I → kˣ}
  {J : Type*} [Fintype J] [DecidableEq J] {size : J → ℕ}
  (Λ : ∀ j, LatticeRep D (1 : k) d (size j))

/-- The value of a series over the square of the symbols on the square of the sum. -/
abbrev squareValue : PowerSeries (PiTensorProduct k fun _ : Fin 2 => Free I k) →+*
    Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k) :=
  (laurentMatrix k (Fin 2 → Σ j, Fin (size j))).comp
    (HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ())).toRingHom

/-- A matrix on one factor of the square of the sum. -/
abbrev onLeg (p : Fin 2) :
    Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k) →ₐ[LaurentSeries k]
      Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k) :=
  legMatrix (LaurentSeries k) (fun _ : Fin 2 => Σ j, Fin (size j)) p

omit [Algebra ℚ k] in
/-- An entry of a product of matrices on the two factors. -/
lemma onLeg_mul_onLeg_apply (A B : Matrix (Σ j, Fin (size j)) (Σ j, Fin (size j)) (LaurentSeries k))
    (z x : Fin 2 → Σ j, Fin (size j)) :
    (onLeg (k := k) (size := size) 0 A * onLeg 1 B) z x = A (z 0) (x 0) * B (z 1) (x 1) := by
  have h : ∀ j : Fin 2, j ≠ 1 → (![x 0, z 1] : Fin 2 → Σ j, Fin (size j)) j = x j := by
    intro j hj
    obtain rfl : j = 0 := by omega
    rfl
  rw [Matrix.mul_apply, Finset.sum_eq_single ![x 0, z 1]]
  · rw [onLeg, legMatrix_apply, legMatrix_apply, if_pos (fun j hj => ?_), if_pos h]
    · simp
    · obtain rfl : j = 1 := by omega
      simp
  · intro y _ hy
    rw [onLeg, legMatrix_apply, legMatrix_apply]
    split_ifs with h1 h2
    · exact absurd (funext fun j => by
        fin_cases j
        · simpa using h2 0 (by decide)
        · simpa using (h1 1 (by decide)).symm) hy
    all_goals simp
  · simp

/-- The value of a series placed in one leg. -/
lemma squareValue_legSeries (p : Fin 2) (u : PowerSeries (Free I k)) :
    squareValue Λ (legSeries p u) =
      onLeg p (laurentMatrix k _ (HAdic.extend (sumAction Λ) u)) := by
  rw [squareValue, RingHom.comp_apply]
  change laurentMatrix k _ (HAdic.extend _ (legSeries p u)) = _
  rw [HAdic.extend_kroneckerRep_legSeries]
  exact laurentMatrix_legMatrix p _

/-- A multiple by a scalar series. -/
lemma squareValue_scalarSeries_mul (s : PowerSeries k)
    (u : PowerSeries (PiTensorProduct k fun _ : Fin 2 => Free I k)) :
    squareValue Λ (scalarSeries s * u) =
      HahnSeries.ofPowerSeries ℤ k s • squareValue Λ u := by
  rw [squareValue, RingHom.comp_apply]
  change laurentMatrix k _ (HAdic.extend _ (scalarSeries s * u)) = _
  rw [map_mul, HAdic.extend_scalarSeries, laurentMatrix_scalarSeries_mul]
  rfl

/-- The value kills the relations. -/
lemma squareValue_eq_zero {x : PowerSeries (PiTensorProduct k fun _ : Fin 2 => Free I k)}
    (hx : x ∈ relationIdeal d D.a 2) : squareValue Λ x = 0 := by
  have h : HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ()) x = 0 := by
    refine HAdic.map_eq_zero_of_mem_closedSpan
      (HAdic.extend (kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ())).toRingHom
      ?_ (fun N m hm ↦ ?_) hx
    · rintro _ ⟨i, r, hr, rfl⟩
      show HAdic.extend _ (legSeries i r) = 0
      rw [HAdic.extend_kroneckerRep_legSeries, extend_sumAction_rel Λ hr, map_zero]
    · show coeff m (HAdic.extend _ (X ^ N)) = 0
      rw [map_pow, HAdic.extend_X, coeff_X_pow, if_neg (by omega)]
  rw [squareValue, RingHom.comp_apply]
  change laurentMatrix k _ (HAdic.extend _ x) = 0
  rw [h, map_zero]

variable [Fintype I] [DecidableEq I] {w : List I} (h : IsStandardData D d w)

/-- The matrix of the R-matrix series on the square of the sum. -/
def rValue : Matrix (Fin 2 → Σ j, Fin (size j)) (Fin 2 → Σ j, Fin (size j)) (LaurentSeries k) :=
  squareValue Λ (rMatrixSeries D d w h)

/-- The entries of the braiding. -/
lemma algebraMap_braidingMatrix (p' p : (Σ j, Fin (size j)) × Σ j, Fin (size j)) :
    algebraMap (PowerSeries k) (LaurentSeries k) (braidingMatrix Λ h p' p) =
      rValue Λ h ![p'.2, p'.1] ![p.1, p.2] := rfl

/-- The R-matrix series is the universal one. -/
lemma rMatrixSeries_eq : rMatrixSeries D d w h = universalRMatrix D.a d w := by
  refine (isUnit_quasiRMatrix D.a d w).mul_left_injective ?_
  show _ * _ = _ * _
  rw [universalRMatrix_mul_quasiRMatrix, rMatrixSeries, mul_assoc,
    PowerSeries.invOfUnit_mul _ 1 (by simp [constantCoeff_quasiRMatrix]), mul_one]

/-- The R-matrix exchanges the comultiplication of an element with its opposite. -/
lemma squareValue_flip_comul_mul (x : Free I k) :
    squareValue Λ (HAdic.flip (comul d x)) * rValue Λ h =
      rValue Λ h * squareValue Λ (comul d x) := by
  have hsym : ∀ i j, (d i : k) * D.a i j = d j * D.a j i := fun i j => by
    rw [h.coe_scaling, h.coe_scaling]
    have e := congrArg (fun z : ℤ => (z : k)) (D.symmetrizable i j)
    push_cast at e
    linear_combination e
  have := (isUniversalRMatrixFor_iff.1 (isUniversalRMatrixFor_universalRMatrix h.isFiniteType hsym
    h.isLongestWord)).2.flip_comul_mul x
  rw [rValue, rMatrixSeries_eq, ← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub]
  exact squareValue_eq_zero Λ this

omit [Fintype I] [DecidableEq I] in
/-- The value of the symbol `E i`. -/
lemma laurentMatrix_E (i : I) :
    laurentMatrix k _ (HAdic.extend (sumAction Λ) (PowerSeries.C (freeE i))) =
      sumRep Λ (QuantumGroup.E i) := by
  rw [laurentMatrix_extend_sumAction, sumRep_apply]
  simp only [HAdic.extend_apply_C, (Λ _).rep_E]

omit [Fintype I] [DecidableEq I] in
/-- The value of the symbol `F i`. -/
lemma laurentMatrix_F (i : I) :
    laurentMatrix k _ (HAdic.extend (sumAction Λ) (PowerSeries.C (freeF i))) =
      sumRep Λ (QuantumGroup.F i) := by
  rw [laurentMatrix_extend_sumAction, sumRep_apply]
  simp only [HAdic.extend_apply_C, (Λ _).rep_F]

include h in
omit [Fintype I] [DecidableEq I] in
/-- The values of `K_i` and of its inverse. -/
lemma laurentMatrix_kSeries (i : I) :
    laurentMatrix k _ (HAdic.extend (sumAction Λ) (kSeries d i (freeH i : Free I k))) =
        sumRep Λ (QuantumGroup.K (Finsupp.single i 1)) ∧
      laurentMatrix k _ (HAdic.extend (sumAction Λ) (kSeries d i (-freeH i : Free I k))) =
        sumRep Λ (QuantumGroup.K (-Finsupp.single i 1)) := by
  have hev := evaluates_sum Λ h.coe_scaling
  constructor
  · rw [kSeries, extend_expSeries_of_apply (sumAction Λ)
      (y := cartanExponent d (fun i => Matrix.diagonal fun x => (sumWeight Λ x i : k))
        (Finsupp.single i 1))]
    · exact hev.map_K _
    · rw [cartanExponent_single, one_zsmul, map_smul, hev.action_H]
      exact (map_smul (constSeries k _) _ _).symm
  · rw [kSeries, extend_expSeries_of_apply (sumAction Λ)
      (y := cartanExponent d (fun i => Matrix.diagonal fun x => (sumWeight Λ x i : k))
        (-Finsupp.single i 1))]
    · exact hev.map_K _
    · rw [map_neg, cartanExponent_single, one_zsmul, map_smul, map_neg, hev.action_H, smul_neg,
        map_neg]
      exact congrArg Neg.neg (map_smul (constSeries k _) _ _).symm

/-- The exchange at `F i`. -/
theorem rValue_mul_comul_F (i : I) :
    rValue Λ h * (onLeg 0 (sumRep Λ (QuantumGroup.F i)) *
          onLeg 1 (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1))) +
        onLeg 1 (sumRep Λ (QuantumGroup.F i))) =
      (onLeg 1 (sumRep Λ (QuantumGroup.F i)) *
          onLeg 0 (sumRep Λ (QuantumGroup.K (-Finsupp.single i 1))) +
        onLeg 0 (sumRep Λ (QuantumGroup.F i))) * rValue Λ h := by
  have e := squareValue_flip_comul_mul Λ h (freeF i)
  simp only [comul, freeF, FreeAlgebra.lift_ι_apply, Sum.elim_inr, map_add, map_mul, HAdic.flip,
    HAdic.mapAlgHom_placeLegs_legSeries, squareValue_legSeries] at e
  rw [← freeF, laurentMatrix_F, (laurentMatrix_kSeries Λ h i).2] at e
  exact e.symm

/-- The exchange at `E i`. -/
theorem rValue_mul_comul_E (i : I) :
    rValue Λ h * (onLeg 0 (sumRep Λ (QuantumGroup.E i)) +
        onLeg 0 (sumRep Λ (QuantumGroup.K (Finsupp.single i 1))) *
          onLeg 1 (sumRep Λ (QuantumGroup.E i))) =
      (onLeg 1 (sumRep Λ (QuantumGroup.E i)) +
        onLeg 1 (sumRep Λ (QuantumGroup.K (Finsupp.single i 1))) *
          onLeg 0 (sumRep Λ (QuantumGroup.E i))) * rValue Λ h := by
  have e := squareValue_flip_comul_mul Λ h (freeE i)
  simp only [comul, freeE, FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr, map_add, map_mul,
    HAdic.flip, HAdic.mapAlgHom_placeLegs_legSeries, squareValue_legSeries] at e
  rw [← freeE, laurentMatrix_E, (laurentMatrix_kSeries Λ h i).1] at e
  exact e.symm

/-- A vector killed by factors that are one or kill it, one of which kills it. -/
lemma prod_mulVec_eq_zero {K ι : Type*} [CommRing K] [Fintype ι] [DecidableEq ι] {v : ι → K} :
    ∀ {l : List (Matrix ι ι K)}, (∀ X ∈ l, X = 1 ∨ X *ᵥ v = 0) → (∃ X ∈ l, X *ᵥ v = 0) →
      l.prod *ᵥ v = 0
  | [], _, h => absurd h (by simp)
  | X :: l, h, he => by
    by_cases hl : ∃ Y ∈ l, Y *ᵥ v = 0
    · rw [List.prod_cons, ← Matrix.mulVec_mulVec,
        prod_mulVec_eq_zero (fun Y hY => h Y (List.mem_cons_of_mem _ hY)) hl, Matrix.mulVec_zero]
    · push Not at hl
      have hone : l.prod = 1 := List.prod_eq_one fun Y hY =>
        (h Y (List.mem_cons_of_mem _ hY)).resolve_right (hl Y hY)
      obtain ⟨Y, hY, hv⟩ := he
      rcases List.mem_cons.1 hY with rfl | hY
      · rw [List.prod_cons, hone, mul_one, hv]
      · exact absurd hv (hl Y hY)

omit [Fintype I] [DecidableEq I] in
/-- The value of a product of powers. -/
lemma laurentMatrix_extend_prod_pow (y : Fin w.length → PowerSeries (Free I k))
    (n : Fin w.length → ℕ) :
    laurentMatrix k _ (HAdic.extend (sumAction Λ) (List.ofFn fun r => y r ^ n r).reverse.prod) =
      (List.ofFn fun r =>
        laurentMatrix k _ (HAdic.extend (sumAction Λ) (y r)) ^ n r).reverse.prod := by
  simp only [map_list_prod, List.map_reverse, List.map_ofFn, Function.comp_def, map_pow]

variable {g : J → I → ℤ} {tops : ∀ j, Fin (size j)}
  (hΛ : ∀ j, IsSimpleLattice (Λ j) (g j) (tops j))
  (hg : ∀ j, D.weightLattice.IsDominant (g j))

include h hΛ hg in
omit [Fintype I] in
/-- A proper term of the quasi-R-matrix has no entry in a column whose second vector has highest
weight, nor in a row whose first vector has. -/
lemma squareValue_quasiRTerm {n : Fin w.length → ℕ} (hn : n ≠ 0)
    {z x : Fin 2 → Σ j, Fin (size j)}
    (htop : (∃ j, x 1 = ⟨j, tops j⟩) ∨ ∃ j, z 0 = ⟨j, tops j⟩) :
    squareValue Λ (quasiRTerm D.a d w n) z x = 0 := by
  have hev := evaluates_sum Λ h.coe_scaling
  have hq := laurentParam_pow_ne_one (one_ne_zero (α := k))
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hn
  rw [quasiRTerm, squareValue_scalarSeries_mul, Matrix.smul_apply, map_mul,
    squareValue_legSeries, squareValue_legSeries, onLeg_mul_onLeg_apply,
    laurentMatrix_extend_prod_pow, laurentMatrix_extend_prod_pow]
  simp only [hev.map_rootVectorE hq, hev.map_rootVectorF hq]
  rcases htop with ⟨j, hx⟩ | ⟨j, hz⟩
  · have hE := prod_mulVec_eq_zero (v := Pi.single (⟨j, tops j⟩ : Σ j, Fin (size j)) 1)
      (l := (List.ofFn fun t : Fin w.length => sumRep Λ (QuantumGroup.rootVectorE D.rootLattice
        (laurentParam (1 : k)) w t) ^ n t).reverse) (fun X hX => ?_) ⟨_, List.mem_reverse.2
          (List.mem_ofFn.2 ⟨r, rfl⟩), ?_⟩
    · have h0 := congrFun hE (z 1)
      rw [Matrix.mulVec_single_one, Pi.zero_apply, Matrix.col_apply, ← hx] at h0
      rw [h0, mul_zero, smul_zero]
    · obtain ⟨t, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hX)
      rcases Nat.eq_zero_or_eq_succ_pred (n t) with e | e
      · exact Or.inl (by simp [e])
      · refine Or.inr ?_
        rw [e, pow_succ, ← Matrix.mulVec_mulVec, sumRep_rootVectorE_mulVec Λ hΛ h.isFiniteType
          h.isLongestWord.1, Matrix.mulVec_zero]
    · rw [← Nat.succ_pred_eq_of_ne_zero hr, pow_succ, ← Matrix.mulVec_mulVec,
        sumRep_rootVectorE_mulVec Λ hΛ h.isFiniteType h.isLongestWord.1, Matrix.mulVec_zero]
  · have hF := prod_mulVec_eq_zero (v := Pi.single (⟨j, tops j⟩ : Σ j, Fin (size j)) 1)
      (l := ((List.ofFn fun t : Fin w.length => sumRep Λ (QuantumGroup.rootVectorF D.rootLattice
        (laurentParam (1 : k)) w t) ^ n t).reverse.map Matrix.transpose).reverse) (fun X hX => ?_)
      ⟨_, List.mem_reverse.2 (List.mem_map.2 ⟨_, List.mem_reverse.2
          (List.mem_ofFn.2 ⟨r, rfl⟩), rfl⟩), ?_⟩
    · rw [← Matrix.transpose_list_prod, Matrix.mulVec_transpose] at hF
      have h0 := congrFun hF (x 0)
      rw [Matrix.single_vecMul, one_smul, Pi.zero_apply, Matrix.row_apply, ← hz] at h0
      rw [h0, zero_mul, smul_zero]
    · obtain ⟨Y, hY, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hX)
      obtain ⟨t, rfl⟩ := List.mem_ofFn.1 (List.mem_reverse.1 hY)
      rcases Nat.eq_zero_or_eq_succ_pred (n t) with e | e
      · exact Or.inl (by simp [e])
      · refine Or.inr ?_
        rw [e, pow_succ', Matrix.mulVec_transpose, ← Matrix.vecMul_vecMul,
          vecMul_sumRep_rootVectorF Λ hΛ h.isFiniteType hg h.isLongestWord.1, Matrix.zero_vecMul]
    · rw [← Nat.succ_pred_eq_of_ne_zero hr, pow_succ', Matrix.mulVec_transpose,
        ← Matrix.vecMul_vecMul,
        vecMul_sumRep_rootVectorF Λ hΛ h.isFiniteType hg h.isLongestWord.1, Matrix.zero_vecMul]

include h hΛ hg in
omit [Fintype I] in
/-- There the quasi-R-matrix has the entries of the identity. -/
lemma squareValue_quasiRMatrix {z x : Fin 2 → Σ j, Fin (size j)}
    (htop : (∃ j, x 1 = ⟨j, tops j⟩) ∨ ∃ j, z 0 = ⟨j, tops j⟩) :
    squareValue Λ (quasiRMatrix D.a d w) z x = (1 : Matrix _ _ (LaurentSeries k)) z x := by
  set φ := kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ()
  have hterm : ∀ n : Fin w.length → ℕ, n ≠ 0 →
      matrixEntry z x (HAdic.extend φ (quasiRTerm D.a d w n)) = 0 := fun n hn =>
    HahnSeries.ofPowerSeries_injective (Γ := ℤ)
      ((squareValue_quasiRTerm Λ h hΛ hg hn htop).trans (map_zero _).symm)
  have hlow : ∀ (n : Fin w.length → ℕ) (i : ℕ), (∃ r, i < n r) →
      coeff i (quasiRTerm D.a d w n) = 0 := by
    rintro n i ⟨r, hr⟩
    have hdvd : (X : PowerSeries k) ^ n r ∣ ∏ s, (-1) ^ n s *
        ((q d (w.get s) ^ (-((n s).choose 2 : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
        invFactorial d (w.get s) (n s) * ((q d (w.get s) : PowerSeries k) -
          (((q d (w.get s))⁻¹ : (PowerSeries k)ˣ) : PowerSeries k)) ^ n s :=
      (dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (X_dvd_iff.2 (constantCoeff_q_sub_inv d _)) _)
        _).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ r))
    rw [quasiRTerm, coeff_scalarSeries_mul]
    refine Finset.sum_eq_zero fun p hp ↦ ?_
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    rw [X_pow_dvd_iff.1 hdvd p.1 (by omega), zero_smul]
  have hentry : matrixEntry z x (HAdic.extend φ (quasiRMatrix D.a d w)) =
      matrixEntry z x (HAdic.extend φ 1) := by
    refine PowerSeries.ext fun N => ?_
    have hcoeff : ∀ i ≤ N, coeff i (quasiRMatrix D.a d w) =
        ∑ n : Fin w.length → Fin (N + 1), coeff i (quasiRTerm D.a d w fun r => n r) := by
      intro i hi
      rw [quasiRMatrix, coeff_mk]
      refine (Finset.sum_map Finset.univ ⟨fun (n : Fin w.length → Fin (i + 1)) r =>
        Fin.castLE (Nat.succ_le_succ hi) (n r), fun a b e => funext fun r =>
          Fin.castLE_injective _ (congrFun e r)⟩ fun n : Fin w.length → Fin (N + 1) =>
            coeff i (quasiRTerm D.a d w fun r => n r)).symm.trans ?_
      refine Finset.sum_subset (Finset.subset_univ _) fun n _ hn => hlow _ _ ?_
      by_contra hall
      push Not at hall
      exact hn (Finset.mem_map.2 ⟨fun r => ⟨n r, Nat.lt_succ_of_le (hall r)⟩, Finset.mem_univ _,
        rfl⟩)
    have hsum : coeff N (HAdic.extend φ (quasiRMatrix D.a d w)) =
        ∑ n : Fin w.length → Fin (N + 1),
          coeff N (HAdic.extend φ (quasiRTerm D.a d w fun r => n r)) := by
      simp only [HAdic.coeff_extend]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p hp => ?_
      have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [hcoeff p.1 (by omega), map_sum, map_sum]
    rw [coeff_matrixEntry, coeff_matrixEntry, hsum, Matrix.sum_apply,
      Finset.sum_eq_single (fun _ => 0)]
    · simp [quasiRTerm, invFactorial, qFactorial, scalarSeries]
    · intro n _ hn
      have := congrArg (coeff N) (hterm (fun r => n r) fun e => hn (funext fun r =>
        Fin.ext (congrFun e r)))
      simpa using this
    · simp
  rw [← map_one (squareValue Λ)]
  exact congrArg (HahnSeries.ofPowerSeries ℤ k) hentry

include h in
/-- The Cartan factor is diagonal with the powers of `exp (ℏ / 2L)` that the R-matrix needs. -/
lemma squareValue_cartanFactor :
    squareValue Λ (cartanFactor (gramMatrix D.a d)⁻¹) = Matrix.diagonal fun z =>
      ((laurentParam ((D.weightDenominator : k)⁻¹) ^ (D.symmetriserGcd *
        D.weightExponent (sumWeight Λ (z 0)) (sumWeight Λ (z 1))) : (LaurentSeries k)ˣ) :
          LaurentSeries k) := by
  have hev := evaluates_sum Λ h.coe_scaling
  set φ := kroneckerRep (fun _ : Unit => sumAction Λ) fun _ : Fin 2 => ()
  set C := (gramMatrix D.a d)⁻¹
  let ev : (Fin 2 → Σ j, Fin (size j)) → k := fun z => algebraMap ℚ k (1 / 2) *
    ∑ i, ∑ j, C i j * ((sumWeight Λ (z 0) i : k) * (sumWeight Λ (z 1) j : k))
  have hleg : ∀ (p : Fin 2) i,
      φ (PiTensorProduct.singleAlgHom (R := k) (A := fun _ : Fin 2 ↦ Free I k) p (freeH i)) =
        PowerSeries.C (Matrix.diagonal fun z : Fin 2 → Σ j, Fin (size j) =>
          (sumWeight Λ (z p) i : k)) := fun p i => by
    simp only [φ, kroneckerRep, tensorPowerLift_single, AlgHom.comp_apply, hev.action_H,
      PowerSeries.mapAlgHom_apply, PowerSeries.map_C, RingHom.coe_coe]
    congr 1
    exact (show legMatrix k (fun _ : Fin 2 => Σ j, Fin (size j)) p
      (Matrix.diagonal fun x => (sumWeight Λ x i : k)) = _ from Matrix.ext fun a b => by
        rw [legMatrix_apply, Matrix.diagonal_apply, Matrix.diagonal_apply]
        by_cases hab : a = b
        · subst hab; simp
        · rw [if_neg hab]
          split_ifs with h1 h2
          · exact absurd (funext fun q => by
              rcases eq_or_ne q p with rfl | hq
              exacts [h2, h1 q hq]) hab
          all_goals rfl)
  have hy : φ (algebraMap ℚ k (1 / 2) • ∑ i, ∑ j, C i j • cartanPair i j) =
      PowerSeries.C (Matrix.diagonal ev) := by
    simp only [map_smul, map_sum, cartanPair, map_mul, hleg]
    simp only [← map_mul, Matrix.diagonal_mul_diagonal]
    refine PowerSeries.ext fun m => ?_
    simp only [PowerSeries.coeff_smul, map_sum, coeff_C]
    rcases m with _ | m
    · refine Matrix.ext fun a b => ?_
      rcases eq_or_ne a b with rfl | hab
      · simp [ev, Matrix.sum_apply, Finset.mul_sum]
      · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hab]
    · simp
  rw [squareValue, RingHom.comp_apply]
  change laurentMatrix k _ (HAdic.extend φ (cartanFactor C)) = _
  rw [cartanFactor, extend_expSeries_of_apply φ hy, laurentMatrix_expSeries_diagonal]
  refine congrArg Matrix.diagonal (funext fun z => ?_)
  set μ := sumWeight Λ (z 0)
  set ν := sumWeight Λ (z 1)
  rw [laurentParam, ← map_zpow, ← QuantumGroup.formalExp_intCast_mul]
  refine congrArg (fun t : k => HahnSeries.ofPowerSeries ℤ k
    ((QuantumGroup.formalExp t : (PowerSeries k)ˣ) : PowerSeries k)) ?_
  -- the inverse of the Gram matrix is `d dot⁻¹ d`
  have : CharZero k := algebraRat.charZero k
  let W : Matrix I I ℚ := Matrix.of fun i j => (D.d i : ℚ) * D.dotMatrix⁻¹ i j * D.d j
  have hW : C = W.map (algebraMap ℚ k) := by
    refine Matrix.inv_eq_right_inv ?_
    have hG : gramMatrix D.a d =
        (Matrix.of fun i j => (D.a j i : ℚ) / D.d i).map (algebraMap ℚ k) := by
      ext i j
      simp [gramMatrix, Matrix.map_apply, Units.val_inv_eq_inv_val, h.coe_scaling, div_eq_mul_inv]
    rw [hG, ← Matrix.map_mul, ← Matrix.map_one (algebraMap ℚ k) (map_zero _) (map_one _)]
    congr 1
    have hdot := Matrix.mul_nonsing_inv D.dotMatrix
      ((Matrix.isUnit_iff_isUnit_det _).1 (by convert h.isFiniteType.isUnit_dotMatrix; rfl))
    ext i j
    have e : ∀ l, (D.a l i : ℚ) / D.d i * W l j =
        (D.dotMatrix i l * D.dotMatrix⁻¹ l j) * ((D.d j : ℚ) / D.d i) := fun l => by
      have hil : D.dotMatrix i l = (D.d l : ℚ) * D.a l i := by
        simp only [CartanDatum.dotMatrix, Matrix.of_apply, CartanDatum.dot]
        exact_mod_cast D.symmetrizable i l
      simp only [W, Matrix.of_apply, hil]
      ring
    simp only [Matrix.mul_apply, Matrix.of_apply, e, ← Finset.sum_mul]
    rw [← Matrix.mul_apply, hdot]
    rcases eq_or_ne i j with rfl | hij
    · simp [(Nat.cast_ne_zero (R := ℚ)).2 (D.d_pos i).ne']
    · simp [hij]
  have hq : (D.symmetriserGcd : ℚ) * D.weightExponent μ ν =
      D.weightDenominator * ∑ i, ∑ j, W i j * (μ i * ν j) := by
    rw [D.weightExponent_cast, mul_left_comm]
    congr 1
    rcases isEmpty_or_nonempty I with hI | hI
    · simp [CartanDatum.weightForm, dotProduct]
    · obtain rfl : ‹DecidableEq I› = Classical.decEq I := Subsingleton.elim _ _
      rw [CartanDatum.weightForm, mul_div_cancel₀ _
        (Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne')]
      simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, W, Matrix.of_apply]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hk := congrArg (algebraMap ℚ k) hq
  simp only [map_mul, map_natCast, map_intCast, map_sum] at hk
  have hL : (D.weightDenominator : k) ≠ 0 :=
    Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
  simp only [ev, hW, Matrix.map_apply, μ, ν] at hk ⊢
  push_cast
  rw [hk]
  field_simp

include hΛ hg in
/-- The column at a pair with the second vector of highest weight and the row at a pair with the
first one so are those of the Cartan factor. -/
theorem rValue_apply_top {z x : Fin 2 → Σ j, Fin (size j)}
    (htop : (∃ j, x 1 = ⟨j, tops j⟩) ∨ ∃ j, z 0 = ⟨j, tops j⟩) :
    rValue Λ h z x = if z = x then
      ((laurentParam ((D.weightDenominator : k)⁻¹) ^ (D.symmetriserGcd *
        D.weightExponent (sumWeight Λ (x 0)) (sumWeight Λ (x 1))) : (LaurentSeries k)ˣ) :
          LaurentSeries k) else 0 := by
  have hR : rValue Λ h * squareValue Λ (quasiRMatrix D.a d w) =
      squareValue Λ (cartanFactor (gramMatrix D.a d)⁻¹) := by
    rw [rValue, rMatrixSeries_eq, ← map_mul, universalRMatrix_mul_quasiRMatrix]
  obtain ⟨u, hu⟩ := (isUnit_quasiRMatrix D.a d w).map (squareValue Λ)
  rw [squareValue_cartanFactor Λ h] at hR
  set P : (Fin 2 → Σ j, Fin (size j)) → LaurentSeries k := fun z =>
    ((laurentParam ((D.weightDenominator : k)⁻¹) ^ (D.symmetriserGcd *
      D.weightExponent (sumWeight Λ (z 0)) (sumWeight Λ (z 1))) : (LaurentSeries k)ˣ) :
        LaurentSeries k)
  have hone := fun {z x : Fin 2 → Σ j, Fin (size j)}
      (ht : (∃ j, x 1 = ⟨j, tops j⟩) ∨ ∃ j, z 0 = ⟨j, tops j⟩) =>
    squareValue_quasiRMatrix Λ h hΛ hg ht
  rw [← hu] at hR hone
  rcases htop with hx | hz
  · have e := congrFun (congrFun hR z) x
    rw [Matrix.mul_apply, Finset.sum_eq_single x (fun y _ hy => ?_) (by simp), hone (Or.inl hx),
      Matrix.one_apply_eq, mul_one, Matrix.diagonal_apply] at e
    · rw [e]
      split_ifs with hzx
      · rw [hzx]
      · rfl
    · rw [hone (Or.inl hx), Matrix.one_apply_ne hy, mul_zero]
  · have hrow : ∀ y : Fin 2 → Σ j, Fin (size j), u.inv z y =
        (1 : Matrix _ _ (LaurentSeries k)) z y := fun y => by
      have e := congrFun (congrFun u.val_inv z) y
      rwa [Matrix.mul_apply, Finset.sum_eq_single z
        (fun t _ ht => by rw [hone (Or.inr hz), Matrix.one_apply_ne ht.symm, zero_mul]) (by simp),
        hone (Or.inr hz), Matrix.one_apply_eq, one_mul] at e
    rw [← Units.eq_mul_inv_iff_mul_eq] at hR
    rw [hR, Matrix.diagonal_mul, ← Units.inv_eq_val_inv, hrow, Matrix.one_apply]
    split_ifs with hzx
    · rw [mul_one, hzx]
    · rw [mul_zero]

end Canon.FormalQuantumGroup

end
