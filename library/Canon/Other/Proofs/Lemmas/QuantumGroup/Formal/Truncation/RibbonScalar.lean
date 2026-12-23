import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.HighestVector.Basic
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Rep
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.RibbonElement
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Truncation.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.ClosureTrace.LatticeRelations

/-!
# The scalar of the ribbon element on a module of dominant highest weight

On the lattice in the simple module of highest weight `l` the ribbon element `g⁻¹ u` of
`U_ℏ / ℏ ^ N` is `exp (-ℏ (l | l + 2ρ) / 2)`: it is `∑ a g b` for `R⁻¹ = ∑ a ⊗ b`, whose
column at a highest weight vector is that of the inverse of the Cartan factor.

## Main definitions

* `Canon.CartanDatum.ribbonExponent`: `-(l | l + 2ρ) / 2` as a polynomial in the values of `l`.

## Main statements

* `Canon.FormalQuantumGroup.truncRep_truncRibbon`: the scalar.
* `Canon.FormalQuantumGroup.truncFunctional_balancedTrace_truncRibbon_mul`: the quantum trace.
-/

open scoped TensorProduct
open PowerSeries Matrix

noncomputable section

namespace Canon.CartanDatum

variable {I : Type*} [Fintype I]

/-- The exponent `-(l | l + 2ρ) / 2`, as a polynomial in the values of `l` on the coroots, for the
form with `(α_i | α_i) = 2 d i` and `2ρ` the sum of the roots of the word. -/
def ribbonExponent (D : CartanDatum I) (w : List I) : MvPolynomial I ℚ :=
  open scoped Classical in
  -(MvPolynomial.C (1 / 2 : ℚ)) *
    ((∑ i, ∑ j, MvPolynomial.C ((D.d i : ℚ) * D.dotMatrix⁻¹ i j * D.d j) *
        (MvPolynomial.X i * MvPolynomial.X j)) +
      ∑ i, MvPolynomial.C (((∑ r : Fin w.length, D.wordRoot w r i : ℤ) : ℚ) * D.d i) *
        MvPolynomial.X i)

/-- The value of the exponent. -/
theorem eval_ribbonExponent [Nonempty I] (D : CartanDatum I) (w : List I) (l : I → ℤ) :
    MvPolynomial.eval (fun i ↦ (l i : ℚ)) (D.ribbonExponent w) =
      -(1 / 2) * ((D.symmetriserGcd : ℚ) * D.weightForm l l +
        ∑ i, ((∑ r : Fin w.length, D.wordRoot w r i : ℤ) : ℚ) * D.d i * l i) := by
  classical
  have hg : (D.symmetriserGcd : ℚ) ≠ 0 := Nat.cast_ne_zero.2 D.symmetriserGcd_pos.ne'
  rw [weightForm, mul_div_cancel₀ _ hg, ribbonExponent]
  simp only [map_mul, map_neg, map_add, map_sum, MvPolynomial.eval_C, MvPolynomial.eval_X,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  congr 1
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end Canon.CartanDatum

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} {N : ℕ}

variable (D w) in
/-- The series `exp (-ℏ (l | l + 2ρ) / 2)`. -/
def ribbonScalar (k : Type*) [Field k] [CharZero k] [Algebra ℚ k] (l : I → ℤ) : (PowerSeries k)ˣ :=
  QuantumGroup.formalExp
    (algebraMap ℚ k (MvPolynomial.eval (fun i ↦ (l i : ℚ)) (D.ribbonExponent w)))

variable [IsSymmetrisedCartan D.a d] (h : IsStandardData D d w)

/-- The ribbon element is `∑ a g b` for the inverse `∑ a ⊗ b` of the R-matrix. -/
theorem truncRibbon_eq_mul'_truncRInv :
    truncRibbon N h = LinearMap.mul' (TruncScalar k N) (Truncation D.a d N)
      ((LinearMap.mulLeft (TruncScalar k N) (truncBalanced D d w N 1)).lTensor _
        (truncRInv N h)) := by
  have hR := isUniversalRMatrix_truncR N h
  have hinv : (HopfAlgebra.antipode (TruncScalar k N)).rTensor _ (truncR N h) = truncRInv N h :=
    left_inv_eq_right_inv hR.antipode_rTensor_mul (truncRInv_mul_truncR N h).2
  obtain ⟨s, hs⟩ := exists_sum_tmul (truncR N h)
  rw [← hinv, ← antipode_truncRibbon h, truncRibbon, HopfAlgebra.antipode_mul_antidistrib,
    antipode_truncBalanced, neg_neg, truncDrinfeld, hs, drinfeldElement_sum]
  simp only [map_sum, Finset.sum_mul, LinearMap.rTensor_tmul, LinearMap.lTensor_tmul,
    LinearMap.mul'_apply, LinearMap.mulLeft_apply, HopfAlgebra.antipode_mul_antidistrib,
    antipode_antipode_truncation h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [mul_assoc, mul_assoc (truncBalanced D d w N 1 * i.2), truncBalanced_neg_mul, mul_one]

omit [Fintype I] [DecidableEq I] [CharZero k] [IsSymmetrisedCartan D.a d] in
/-- The Kronecker square of a lattice representation is that of its sum over one colour. -/
theorem matrixEntry_kroneckerRep_sumAction {n : ℕ} (Λ : LatticeRep D (1 : k) d n)
    (u : PowerSeries (⨂[k] _ : Fin 2, Free I k)) (z x : Fin 2 → Fin n) :
    matrixEntry (fun p ↦ (⟨(), z p⟩ : Σ _ : Unit, Fin n)) (fun p ↦ ⟨(), x p⟩)
        (HAdic.extend (kroneckerRep (fun _ : Unit ↦ sumAction fun _ : Unit ↦ Λ)
          fun _ : Fin 2 ↦ ()) u) =
      matrixEntry z x
        (HAdic.extend (kroneckerRep (fun _ : Unit ↦ Λ.action) fun _ : Fin 2 ↦ ()) u) := by
  let e : (Fin 2 → Fin n) ≃ (Fin 2 → Σ _ : Unit, Fin n) :=
    Equiv.arrowCongr (Equiv.refl _) (Equiv.uniqueSigma fun _ : Unit ↦ Fin n).symm
  have hP : kroneckerRep (fun _ : Unit ↦ sumAction fun _ : Unit ↦ Λ) (fun _ : Fin 2 ↦ ()) =
      (mapAlgHom (Matrix.reindexAlgEquiv k k e).toAlgHom).comp
        (kroneckerRep (fun _ : Unit ↦ Λ.action) fun _ : Fin 2 ↦ ()) := by
    refine PiTensorProduct.algHom_ext fun p ↦ AlgHom.ext fun a ↦ PowerSeries.ext fun m ↦ ?_
    simp only [AlgHom.comp_apply, kroneckerRep, tensorPowerLift_single, mapAlgHom_apply, coeff_map,
      RingHom.coe_coe]
    refine Matrix.ext fun y y' ↦ ?_
    change legMatrix k (fun _ : Fin 2 ↦ Σ _ : Unit, Fin n) p _ y y' =
      legMatrix k (fun _ : Fin 2 ↦ Fin n) p (coeff m (Λ.action a)) (e.symm y) (e.symm y')
    have hb : ∀ (b : Free I k) (q q' : Fin n),
        coeff m (sumAction (fun _ : Unit ↦ Λ) b) ⟨(), q⟩ ⟨(), q'⟩ = coeff m (Λ.action b) q q' :=
      fun b q q' ↦ by rw [coeff_sumAction, Matrix.blockDiagonal'_apply_eq]
    rw [legMatrix_apply, legMatrix_apply]
    have hiff : (∀ j : Fin 2, j ≠ p → y j = y' j) ↔ ∀ j, j ≠ p → e.symm y j = e.symm y' j :=
      forall₂_congr fun j _ ↦ ⟨fun hj ↦ congrArg Sigma.snd hj,
        fun hj ↦ Sigma.ext (Subsingleton.elim _ _) (heq_of_eq hj)⟩
    by_cases hy : ∀ j : Fin 2, j ≠ p → y j = y' j
    · rw [if_pos hy, if_pos (hiff.1 hy)]
      exact hb a (y p).2 (y' p).2
    · rw [if_neg hy, if_neg (hiff.not.1 hy)]
  rw [hP, HAdic.extend_map_left, show (fun p ↦ (⟨(), z p⟩ : Σ _ : Unit, Fin n)) = e z from rfl,
    show (fun p ↦ (⟨(), x p⟩ : Σ _ : Unit, Fin n)) = e x from rfl]
  refine PowerSeries.ext fun m ↦ ?_
  simp [mapAlgHom_apply]

variable {n : ℕ} {Λ : LatticeRep D (1 : k) d n} {top : Fin n} {l : I → ℤ}

include h in
omit [DecidableEq I] [CharZero k] [IsSymmetrisedCartan D.a d] in
/-- The balanced element is diagonal on a lattice. -/
theorem toHom_balancedSeries (a b : Fin n) :
    matrixEntry a b (Λ.toMatrixRep.toHom (FormalQuantumGroup.mk D.a d (balancedSeries D d w 1))) =
      if a = b then ((QuantumGroup.formalExp (algebraMap ℚ k (-(1 / 2) *
        ∑ i, ((∑ r : Fin w.length, D.wordRoot w r i : ℤ) : ℚ) * D.d i * Λ.weight a i)) :
          (PowerSeries k)ˣ) : PowerSeries k) else 0 := by
  set μ : Fin n → k := fun a ↦ algebraMap ℚ k (-(1 / 2) *
    ∑ i, ((∑ r : Fin w.length, D.wordRoot w r i : ℤ) : ℚ) * D.d i * Λ.weight a i)
  rw [MatrixRep.toHom_mk, balancedSeries,
    extend_expSeries_of_apply Λ.action (y := Matrix.diagonal μ)]
  · refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
    have e := congrFun (congrFun (laurentMatrix_expSeries_diagonal (k := k) μ) a) b
    rw [laurentMatrix_apply, Matrix.diagonal_apply] at e
    rw [e]
    split_ifs <;> simp [μ]
  · rw [map_sum]
    refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, Λ.action_H, smul_constant]) ?_
    rw [← map_sum]
    refine congrArg _ (Matrix.ext fun p q ↦ ?_)
    rcases eq_or_ne p q with rfl | hpq
    · simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul, μ,
        half, h.coe_scaling]
      push_cast
      simp only [map_intCast, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [← Finset.mul_sum]
      ring
    · simp [Matrix.sum_apply, Matrix.diagonal_apply_ne _ hpq]

variable (hΛ : Λ.IsHighest top l) (hs : IsSimpleLattice Λ l top)
  (hl : D.weightLattice.IsDominant l)

include hΛ hs hl in
omit [IsSymmetrisedCartan D.a d] in
/-- The column of the inverse R-matrix at a pair with second vector of highest weight. -/
theorem matrixEntry_rMatrixInvSeries (i e c : Fin n) :
    matrixEntry ![i, e] ![c, top] (HAdic.extend
        (kroneckerRep (fun _ : Unit ↦ Λ.action) fun _ : Fin 2 ↦ ()) (rMatrixInvSeries D d w h)) =
      if i = c ∧ e = top then ((QuantumGroup.formalExp (algebraMap ℚ k
        (-(1 / 2) * (D.symmetriserGcd * D.weightForm (Λ.weight c) l))) : (PowerSeries k)ˣ) :
          PowerSeries k) else 0 := by
  set Λs : ∀ _ : Unit, LatticeRep D (1 : k) d n := fun _ ↦ Λ
  set f : (Fin 2 → Fin n) → Fin 2 → Σ _ : Unit, Fin n := fun z p ↦ ⟨(), z p⟩
  have hone : squareValue Λs (rMatrixInvSeries D d w h) * rValue Λs h = 1 := by
    rw [rValue, ← map_mul, (rMatrixInvSeries_mul_rMatrixSeries D d w h).1, map_one]
  refine HahnSeries.ofPowerSeries_injective (Γ := ℤ) ?_
  rw [← matrixEntry_kroneckerRep_sumAction]
  change squareValue Λs (rMatrixInvSeries D d w h) (f ![i, e]) (f ![c, top]) = _
  have htop : (∃ j, f ![c, top] 1 = ⟨j, top⟩) ∨ ∃ j, f ![i, e] 0 = ⟨j, top⟩ := Or.inl ⟨(), rfl⟩
  have key := congrFun (congrFun hone (f ![i, e])) (f ![c, top])
  rw [Matrix.mul_apply, Finset.sum_eq_single (f ![c, top])
    (fun y _ hy ↦ by
      rw [rValue_apply_top Λs h (g := fun _ ↦ l) (tops := fun _ ↦ top) (fun _ ↦ hs) (fun _ ↦ hl)
        (Or.inl ⟨(), rfl⟩), if_neg hy, mul_zero])
    (by simp),
    rValue_apply_top Λs h (g := fun _ ↦ l) (tops := fun _ ↦ top) (fun _ ↦ hs) (fun _ ↦ hl)
      (Or.inl ⟨(), rfl⟩), if_pos rfl, ← Units.eq_mul_inv_iff_mul_eq] at key
  rw [key, Matrix.one_apply]
  have hiff : f ![i, e] = f ![c, top] ↔ i = c ∧ e = top :=
    ⟨fun h ↦ ⟨congrArg Sigma.snd (congrFun h 0), congrArg Sigma.snd (congrFun h 1)⟩,
      fun h ↦ by rw [h.1, h.2]⟩
  by_cases hd : i = c ∧ e = top
  · rw [if_pos hd, if_pos (hiff.2 hd), one_mul, laurentParam, ← map_zpow, ← map_inv, Units.coe_map,
      ← QuantumGroup.formalExp_intCast_mul]
    have hexp : ∀ x : k, (QuantumGroup.formalExp x)⁻¹ = QuantumGroup.formalExp (-x) := fun x ↦
      inv_eq_of_mul_eq_one_right (by
        rw [← QuantumGroup.formalExp_add, add_neg_cancel]
        exact Units.ext (by simp [QuantumGroup.formalExp]))
    rw [hexp]
    refine congrArg (fun t : k ↦ HahnSeries.ofPowerSeries ℤ k
      ((QuantumGroup.formalExp t : (PowerSeries k)ˣ) : PowerSeries k)) ?_
    have hk := congrArg (algebraMap ℚ k) (D.weightExponent_cast (Λ.weight c) l)
    simp only [map_mul, map_natCast, map_intCast] at hk
    have hL : (D.weightDenominator : k) ≠ 0 := Nat.cast_ne_zero.2 D.weightDenominator_pos.ne'
    simp only [sumWeight, f, Λs, Matrix.cons_val_zero, Matrix.cons_val_one, hΛ.weight_top]
    push_cast
    rw [hk]
    simp only [map_div₀, map_one, map_ofNat]
    field_simp
  · rw [if_neg hd, if_neg (hiff.not.2 hd), map_zero, zero_mul]

include h hΛ hs hl in
/-- The ribbon element at the highest weight vector. -/
theorem truncRep_truncRibbon_top [Nonempty I] (i : Fin n) :
    Λ.toMatrixRep.truncRep (truncRibbon N h) i top =
      if i = top then Ideal.Quotient.mk _ (ribbonScalar D w k l : PowerSeries k) else 0 := by
  rw [truncRibbon_eq_mul'_truncRInv, truncRInv, truncBalanced,
    MatrixRep.truncRep_mul'_mulLeft_truncSquare,
    ← map_zero (Ideal.Quotient.mk _), ← apply_ite (Ideal.Quotient.mk _)]
  congr 1
  simp only [toHom_balancedSeries h, matrixEntry_rMatrixInvSeries h hΛ hs hl]
  split_ifs with hi
  · subst hi
    rw [Finset.sum_eq_single i (fun c _ hc ↦ Finset.sum_eq_zero fun e _ ↦ by
        rw [if_neg fun he : i = c ∧ e = i ↦ hc he.1.symm, mul_zero]) (by simp),
      Finset.sum_eq_single i (fun e _ he ↦ by
        rw [if_neg (fun h : i = e ↦ he h.symm), zero_mul]) (by simp), if_pos rfl, if_pos ⟨rfl, rfl⟩,
      hΛ.weight_top, ← Units.val_mul, ← QuantumGroup.formalExp_add, ← map_add, ribbonScalar,
      D.eval_ribbonExponent]
    congr 3
    ring
  · refine Finset.sum_eq_zero fun c _ ↦ Finset.sum_eq_zero fun e _ ↦ ?_
    by_cases hce : i = c ∧ e = top
    · rw [if_neg fun h : c = e ↦ hi (hce.1.trans (h.trans hce.2)), zero_mul]
    · rw [if_neg hce, mul_zero]

include h hΛ hs hl in
/-- **The scalar.** The ribbon element acts by `exp (-ℏ (l | l + 2ρ) / 2)`. -/
theorem truncRep_truncRibbon [Nonempty I] :
    Λ.toMatrixRep.truncRep (truncRibbon N h) =
      Matrix.scalar (Fin n) (Ideal.Quotient.mk _ (ribbonScalar D w k l : PowerSeries k)) := by
  set M := Λ.toMatrixRep.truncRep (truncRibbon N h)
  set θ : TruncScalar k N := Ideal.Quotient.mk _ (ribbonScalar D w k l : PowerSeries k)
  set π : PowerSeries k →+* TruncScalar k N := Ideal.Quotient.mk _
  have key : ∀ v : Fin n → PowerSeries k, M *ᵥ (π ∘ v) = θ • (π ∘ v) := by
    intro v
    have hv : v ∈ Submodule.span (PowerSeries k) (Set.range fun u : List I ↦
        fun a ↦ matrixEntry a top (Λ.action (u.map freeF).prod)) := hΛ.span_eq_top ▸ trivial
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      set F := Λ.toMatrixRep.truncRep (truncMk D.a d N (PowerSeries.C (u.map freeF).prod))
      have hF : (π ∘ fun a ↦ matrixEntry a top (Λ.action (u.map freeF).prod)) =
          F *ᵥ Pi.single top 1 := funext fun a ↦ by
        simp [F, π, MatrixRep.toHom_mk, HAdic.extend_apply_C]
      have hM : M *ᵥ Pi.single top 1 = θ • Pi.single top 1 := funext fun a ↦ by
        rw [Matrix.mulVec_single_one, Matrix.col_apply]
        refine (truncRep_truncRibbon_top h hΛ hs hl a).trans ?_
        rcases eq_or_ne a top with rfl | ha
        · simp [θ]
        · simp [ha]
      rw [hF, Matrix.mulVec_mulVec, ← map_mul, (commute_truncRibbon h _).eq, map_mul,
        ← Matrix.mulVec_mulVec, hM, Matrix.mulVec_smul]
    | zero => simp [show π ∘ (0 : Fin n → PowerSeries k) = 0 from funext fun _ ↦ map_zero π]
    | add x y _ _ hx hy =>
      rw [show π ∘ (x + y) = π ∘ x + π ∘ y from funext fun _ ↦ map_add π _ _, Matrix.mulVec_add,
        hx, hy, smul_add]
    | smul r x _ hx =>
      rw [show π ∘ (r • x) = π r • (π ∘ x) from funext fun _ ↦ map_mul π _ _, Matrix.mulVec_smul,
        hx, smul_comm]
  refine Matrix.ext fun a b ↦ ?_
  have e := congrFun (key (Pi.single b 1)) a
  rw [show π ∘ (Pi.single b 1 : Fin n → PowerSeries k) = Pi.single b 1 from
    funext fun c ↦ by rcases eq_or_ne c b with rfl | hc <;> simp [*],
    Matrix.mulVec_single_one, Matrix.col_apply] at e
  rw [e, Matrix.scalar_apply, Matrix.diagonal_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp
  · simp [hab]

include h hΛ hs hl in
/-- The ribbon element multiplies the quantum trace by the scalar. -/
theorem truncFunctional_balancedTrace_truncRibbon_mul [Nonempty I] (x : Truncation D.a d N) :
    truncFunctional (Λ.toMatrixRep.balancedTrace w) (truncRibbon N h * x) =
      Ideal.Quotient.mk _ (ribbonScalar D w k l : PowerSeries k) *
        truncFunctional (Λ.toMatrixRep.balancedTrace w) x := by
  obtain ⟨z, hz⟩ := truncMk_surjective (truncRibbon N h)
  rw [← hz]
  refine MatrixRep.truncFunctional_balancedTrace_mul _ (fun a b ↦ ?_)
    (hz ▸ commute_truncRibbon h) x
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, ← MatrixRep.truncRep_truncMk, hz,
    truncRep_truncRibbon h hΛ hs hl, Matrix.scalar_apply, Matrix.diagonal_apply]
  split_ifs <;> simp

end Canon.FormalQuantumGroup

end
