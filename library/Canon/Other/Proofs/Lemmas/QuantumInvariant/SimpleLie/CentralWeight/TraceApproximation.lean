import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreTrace
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.TwistUniqueness
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.CartanTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.GaussInterpolation
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.TwistForm

/-!
# The twist forms as limits of combinations of quantum traces

For every `G` there is a combination of the quantum traces of colours, at any dominant weights on
which no nonzero polynomial of degree at most `G` vanishes, which agrees with `t ^ G` times a twist
form at the rescaled monomials of degree `p` up to `t ^ (2 G + 1 - p)`. The same combination
interpolates the normalised Gauss functional.

## Main statements

* `Canon.CartanDatum.IsFiniteType.eq_zero_of_forall_eval_dominant`: the dominant elements of the
  root lattice are dense for polynomials.
* `Canon.FormalQuantumGroup.IsStandardData.exists_trace_approx_of_functional`: the approximation.
-/

noncomputable section

open PowerSeries

namespace Canon

namespace CartanDatum

variable {I : Type*} [Fintype I] {D : CartanDatum I} {k : Type*} [Field k]

/-- A polynomial vanishing at the dominant elements of the root lattice is zero. -/
theorem IsFiniteType.eq_zero_of_forall_eval_dominant [CharZero k] (h : D.IsFiniteType)
    (P : MvPolynomial I k)
    (hP : ∀ y ∈ {y : I →₀ ℤ | D.weightLattice.IsDominant (D.weightLattice.rootHom y)},
      MvPolynomial.eval (fun i ↦ (y i : k)) P = 0) : P = 0 := by
  refine MvPolynomial.funext_set (fun _ ↦ Set.range (Nat.cast : ℕ → k))
    (fun _ ↦ Set.infinite_range_of_injective Nat.cast_injective) fun x hx ↦ ?_
  choose z hz using fun i ↦ hx i (Set.mem_univ i)
  obtain rfl : (fun i ↦ (z i : k)) = x := funext hz
  rw [map_zero]
  set z' : I →₀ ℤ := Finsupp.equivFunOnFinite.symm fun i ↦ (z i : ℤ)
  set p : Polynomial k := MvPolynomial.aeval
    (fun i ↦ Polynomial.C (z i : k) + Polynomial.C (D.twoRho i : k) * Polynomial.X) P
  have hp : ∀ s : k, p.eval s =
      MvPolynomial.eval (fun i ↦ (z i : k) + (D.twoRho i : k) * s) P := fun s ↦ by
    have e : (Polynomial.aeval s).comp (MvPolynomial.aeval fun i ↦
        Polynomial.C (z i : k) + Polynomial.C (D.twoRho i : k) * Polynomial.X) =
        MvPolynomial.aeval fun i ↦ (z i : k) + (D.twoRho i : k) * s :=
      MvPolynomial.algHom_ext fun i ↦ by simp
    simpa [p, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun e P
  set S : ℕ := Finset.univ.sup fun i ↦ (-(D.weightLattice.rootHom z' i)).toNat
  have hvan : ∀ s : ℕ, S ≤ s → p.eval (s : k) = 0 := fun s hs ↦ by
    have := hP (z' + (s : ℤ) • D.twoRho) fun i ↦ by
      have h2 := congrFun h.rootHom_twoRho_eq i
      have h3 : (-(D.weightLattice.rootHom z' i)).toNat ≤ s :=
        (Finset.le_sup (f := fun i ↦ (-(D.weightLattice.rootHom z' i)).toNat)
          (Finset.mem_univ i)).trans hs
      have h4 : D.weightLattice.rootHom z' i + (s : ℤ) * 2 ≥ 0 := by omega
      have e : D.weightLattice.rootHom (z' + (s : ℤ) • D.twoRho) i =
          D.weightLattice.rootHom z' i + (s : ℤ) * 2 := by
        rw [map_add, map_zsmul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h2]
        simp [CartanDatum.weylVector]
      simpa [CartanDatum.weightLattice] using (e ▸ h4 :)
    rw [hp, ← this]
    congr 2
    funext i
    simp [z', mul_comm]
  have hp0 : p = 0 := Polynomial.eq_zero_of_infinite_isRoot p
    (((Set.Ici_infinite S).image Nat.cast_injective.injOn).mono
      (by rintro _ ⟨s, hs, rfl⟩; exact hvan s hs))
  simpa [hp0] using (hp 0).symm

variable [Algebra ℚ k]

/-- The coefficient of `t ^ n` of the series of a weight function has degree at most `n`. -/
theorem totalDegree_coeff_cartanSeries_le (f : AddMonoidAlgebra (PowerSeries k) (I →₀ ℤ)) (n : ℕ) :
    (coeff n (D.cartanSeries k f)).totalDegree ≤ n := by
  induction f using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add f g hf hg =>
    rw [map_add, map_add]
    exact (MvPolynomial.totalDegree_add _ _).trans (max_le hf hg)
  | single y c =>
    rw [cartanSeries_single, ← mul_assoc, ← map_mul, coeff_mul]
    refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun p hp ↦ ?_)
    rw [PowerSeries.coeff_map, FormalQuantumGroup.expSeries, coeff_mk]
    have := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
    have h1 : (cartanLinear k y).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun i _ ↦
        (MvPolynomial.totalDegree_smul_le _ _).trans (MvPolynomial.totalDegree_X i).le)
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    rw [MvPolynomial.totalDegree_C, zero_add]
    refine ((MvPolynomial.totalDegree_smul_le _ _).trans
        (MvPolynomial.totalDegree_pow _ _)).trans ?_
    calc p.2 * _ ≤ p.2 * 1 := Nat.mul_le_mul_left _ h1
      _ ≤ n := by omega

end CartanDatum

namespace FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [DecidableEq I] [CharZero k] in
/-- A power of `v` has constant term one. -/
theorem constantCoeff_rootHalfParameter_zpow (n : ℤ) :
    constantCoeff ((rootHalfParameter k ^ n : (PowerSeries k)ˣ) : PowerSeries k) = 1 := by
  rw [rootHalfParameter_zpow, ← coeff_zero_eq_constantCoeff_apply, HAdic.coeff_squareParameter]
  simp [QuantumGroup.formalExp, coeff_rescale]

omit [DecidableEq I] in
/-- The quantum dimension of a colour is a unit. -/
theorem LatticeRep.isUnit_rootTrace_one (h : IsStandardData D d w) {n : ℕ} {c : k}
    (Λ : LatticeRep D c d n) (top : Fin n) : IsUnit (Λ.toMatrixRep.rootTrace w 1) := by
  have e := Λ.rootTrace_K (w := w) h.coe_scaling 0
  rw [K_eq_mk, show cartanSymbol d (0 : I →₀ ℤ) = 0 by simp [cartanSymbol], expSeries_zero_eq_one,
    map_one, map_one] at e
  rw [isUnit_iff_constantCoeff, e, map_sum]
  simp only [constantCoeff_rootHalfParameter_zpow, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_one]
  exact (Nat.cast_ne_zero.2 (Fin.pos top).ne').isUnit

omit [DecidableEq I] in
/-- The value at `ρ` of the character of a dominant element of the root lattice is a unit. -/
theorem isUnit_weightValue_rootCharacter (h : IsStandardData D d w) {y : I →₀ ℤ}
    (hy : D.weightLattice.IsDominant (D.weightLattice.rootHom y)) :
    IsUnit (D.weightValue (rootParameter k) D.weylVector
      (D.rootCharacter (PowerSeries k) y)) := by
  have hD := h.isFiniteType
  obtain ⟨n, Λ, top, -, -, hχ⟩ := exists_colourRep h hy
  have e := LatticeRep.rootTrace_K_eq_pairingValue h hχ (0 : I →₀ ℤ)
  simp only [neg_zero, smul_zero, zero_add] at e
  rw [K_eq_mk,
    show cartanSymbol d (0 : I →₀ ℤ) = 0 by simp [cartanSymbol], expSeries_zero_eq_one, map_one,
    map_one] at e
  obtain ⟨χ, hχ'⟩ := hD.exists_mapDomain_eq_weylCharacter hy
  have hpair : ∀ (v : (PowerSeries k)ˣ) (f : AddMonoidAlgebra ℤ (I →₀ ℤ)),
      D.pairingValue v D.twoRho (AddMonoidAlgebra.mapDomain D.weightLattice.rootHom f) =
        D.weightValue (v ^ 2) D.weylVector
          (AddMonoidAlgebra.mapRingHom (I →₀ ℤ) (Int.castRingHom (PowerSeries k)) f) := by
    intro v f
    induction f using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add f g hf hg => simp only [AddMonoidAlgebra.mapDomain_add, map_add, hf, hg]
    | single z c =>
      rw [AddMonoidAlgebra.mapDomain_single, CartanDatum.pairingValue_single,
        AddMonoidAlgebra.mapRingHom_single, CartanDatum.weightValue_single,
        hD.weightPairing_twoRho_rootHom, ← zpow_natCast v 2, ← zpow_mul]
      simp
  rw [← hχ', hpair, ← hD.rootCharacter_eq hχ', inv_pow, rootHalfParameter_sq] at e
  have hu := Λ.isUnit_rootTrace_one h top
  rw [e] at hu
  have e1 := hD.weightValue_rootCharacter_mul_weylProduct (R := PowerSeries k) hy
    (rootHalfParameter k)⁻¹
  have e2 := hD.weightValue_rootCharacter_mul_weylProduct (R := PowerSeries k) hy
    (rootHalfParameter k)
  rw [hD.weylProduct_inv, hD.weylProduct_inv, mul_left_comm, ← e2, inv_pow, rootHalfParameter_sq]
    at e1
  rwa [mul_right_cancel₀ (weylProduct_rootHalfParameter_ne_zero hD)
    (mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) e1)] at hu

namespace IsStandardData

variable (h : IsStandardData D d w)

omit [CharZero k] in
/-- The quantum trace of a rescaled monomial is divisible by `t` to its degree. -/
theorem X_pow_dvd_rootTrace_coreMonomial {n : ℕ} (φ : MatrixRep D.a d n) (J : PBWIndex w) :
    (X : PowerSeries k) ^ J.degree ∣ φ.rootTrace w (h.coreMonomial J : RootPower D.a d 1) := by
  rw [coe_coreMonomial, map_smul, smul_eq_mul]
  exact dvd_mul_right _ _

/-- **Approximation by traces**, for a functional with the properties of a twist form: its values
at the `K_{-2y}` and the trace property. -/
theorem exists_trace_approx_of_functional (ε : ℤˣ) (G : ℕ) {ι : Type*} [Fintype ι] (m : ι → I → ℤ)
    (hm : ∀ i, D.weightLattice.IsDominant (m i))
    (hsep : ∀ P : MvPolynomial I k, P.totalDegree ≤ G →
      (∀ i, MvPolynomial.eval (fun j ↦ (m i j : k)) P = 0) → P = 0)
    {n : ι → ℕ} (Λ : ∀ i, LatticeRep D (1 : k) d (n i)) (top : ∀ i, Fin (n i))
    (hχ : ∀ i, D.weylCharacter (m i) = ∑ a, AddMonoidAlgebra.single ((Λ i).weight a) 1) :
    ∃ b : ι → PowerSeries k,
      (∀ (M : ℕ) (F : PowerSeries (MvPolynomial I k)) (z : PowerSeries k),
        (∀ p < M, (coeff p F).totalDegree ≤ G) →
        (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
            D.twistDenominator (rootParameter k) ε * z =
          D.gaussSeries ε (D.cartanSeries k D.denominatorSquare * F) →
        (X : PowerSeries k) ^ (G + M) ∣ (∑ i, b i * ((Λ i).toMatrixRep.rootTrace w 1 *
          cartanEval (fun j ↦ ((D.d j * m i j : ℤ) : k)) F)) - X ^ G * z) ∧
      ∀ τ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k,
        (∀ y : I →₀ ℤ, D.weightLattice.IsDominant (D.weightLattice.rootHom y) → ∀ hy,
          τ ⟨rootLeg D.a d 0 (K D.a d (2 • (-y))), hy⟩ =
            ((rootParameter k ^ (-(ε : ℤ) * D.twistExponentOfRoot y) : (PowerSeries k)ˣ) :
              PowerSeries k)) →
        (∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, ∀ hab hba,
          τ ⟨rootLeg D.a d 0
              (a * b * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hab⟩ =
            τ ⟨rootLeg D.a d 0
              (b * a * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hba⟩) →
        ∀ J : PBWIndex w, (X : PowerSeries k) ^ (2 * G + 1) ∣ X ^ J.degree *
          ((∑ i, b i * (Λ i).toMatrixRep.rootTrace w (h.coreMonomial J : RootPower D.a d 1)) -
            X ^ G * τ (h.coreMonomial J)) := by
  classical
  have hD := h.isFiniteType
  obtain ⟨b', hb'⟩ := hD.exists_gauss_interpolation (k := k) ε G m hsep
  have hdim := fun i ↦ (Λ i).isUnit_rootTrace_one h (top i)
  have hcancel : ∀ i (x : PowerSeries k),
      b' i * ↑((hdim i).unit⁻¹) * ((Λ i).toMatrixRep.rootTrace w 1 * x) = b' i * x := fun i x ↦ by
    rw [mul_assoc, ← mul_assoc _ _ x, IsUnit.val_inv_mul, one_mul]
  refine ⟨fun i ↦ b' i * ↑((hdim i).unit⁻¹), fun M F z hF hz ↦ ?_, fun τ hτK hτtr J ↦ ?_⟩
  · simp only [hcancel]
    exact hb' M F z hF hz
  let σ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k :=
    ∑ i, (b' i * (↑((hdim i).unit⁻¹) : PowerSeries k)) •
      ((Λ i).toMatrixRep.rootTrace w ∘ₗ (coreTensorPower D d w h 1).subtype) -
        (X : PowerSeries k) ^ G • τ
  have hσ : ∀ x, σ x = (∑ i, b' i * ↑((hdim i).unit⁻¹) *
      (Λ i).toMatrixRep.rootTrace w (x : RootPower D.a d 1)) - X ^ G * τ x := fun x ↦ by
    simp [σ, smul_eq_mul]
  rw [← hσ]
  set g := FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)
  set g' := FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))
  have hg'g : g' * g = 1 := by
    have := congrArg (evenValue D.a d) (rootBalanced_mul_neg (D := D) (d := d) (w := w) (-1))
    rwa [rootBalanced, rootBalanced, neg_neg, ← map_mul, evenValue_rootLeg,
      ← map_one (rootLeg D.a d (0 : Fin 1)), evenValue_rootLeg] at this
  refine h.X_pow_dvd_X_pow_mul_apply σ (fun a ha b hb hab hba ↦ ?_)
    (Y := {y | D.weightLattice.IsDominant (D.weightLattice.rootHom y)})
    hD.eq_zero_of_forall_eval_dominant (fun y hy ↦ ?_) J
  · rw [hσ, hσ, hτtr a ha b hb hab hba]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
    rw [MatrixRep.rootTrace_apply, MatrixRep.rootTrace_apply,
      (Λ i).toMatrixRep.sum_rootEntry_mul_comm (rootLeg D.a d 0 g),
      (Λ i).toMatrixRep.sum_rootEntry_mul_comm (rootLeg D.a d 0 g)]
    simp only [map_mul, mul_assoc]
    rw [← map_mul (rootLeg D.a d (0 : Fin 1)) g' g, hg'g, map_one, mul_one, mul_one]
    exact (Λ i).toMatrixRep.sum_rootEntry_mul_comm _ _
  · -- the values at `K_{-2y}`
    set Dy := D.weightValue (rootParameter k) D.weylVector (D.rootCharacter (PowerSeries k) y)
    refine (isUnit_weightValue_rootCharacter h hy).dvd_mul_right.1 ?_
    rw [hσ, sub_mul, Finset.sum_mul, hτK y hy, mul_assoc ((X : PowerSeries k) ^ G)]
    set F := D.cartanSeries k (CartanDatum.mirror (D.rootCharacter (PowerSeries k) y))
    have hz : (Nat.card D.weightLattice.weylGroup : PowerSeries k) *
        D.twistDenominator (rootParameter k) ε *
          (((rootParameter k ^ (-(ε : ℤ) * D.twistExponentOfRoot y) : (PowerSeries k)ˣ) :
            PowerSeries k) * Dy) =
        D.gaussSeries ε (D.cartanSeries k D.denominatorSquare * F) := by
      rw [← map_mul, CartanDatum.gaussSeries_cartanSeries,
        hD.gaussValue_denominatorSquare_mul_mirror, ← rootHalfParameter_sq,
        hD.gaussValue_denominatorSquare_mul_rootCharacter hy]
      simp only [rootHalfParameter_sq, Dy]
      ring
    have key := hb' (G + 1) F _
      (fun p hp ↦ (CartanDatum.totalDegree_coeff_cartanSeries_le _ p).trans (by omega)) hz
    rw [two_mul, add_assoc]
    convert key using 2
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, LatticeRep.rootTrace_K_mul h (hm i) (hχ i) hy, hcancel]

omit [CharZero k] in
/-- The approximation read off the divisibility: to order `G` at every monomial and to order
`G + N` at those of degree at most `G + 1 - N`. -/
theorem X_pow_dvd_trace_approx {G : ℕ} {ι : Type*} [Fintype ι] {n : ι → ℕ}
    (φ : ∀ i, MatrixRep D.a d (n i)) (b : ι → PowerSeries k) (t : PowerSeries k) (J : PBWIndex w)
    (hJ : (X : PowerSeries k) ^ (2 * G + 1) ∣ X ^ J.degree *
      ((∑ i, b i * (φ i).rootTrace w (h.coreMonomial J : RootPower D.a d 1)) - X ^ G * t)) :
    (X : PowerSeries k) ^ G ∣
        (∑ i, b i * (φ i).rootTrace w (h.coreMonomial J : RootPower D.a d 1)) - X ^ G * t ∧
      ∀ N, J.degree + N ≤ G + 1 → (X : PowerSeries k) ^ (G + N) ∣
        (∑ i, b i * (φ i).rootTrace w (h.coreMonomial J : RootPower D.a d 1)) - X ^ G * t := by
  have h2 : ∀ N, J.degree + N ≤ G + 1 → (X : PowerSeries k) ^ (G + N) ∣
      (∑ i, b i * (φ i).rootTrace w (h.coreMonomial J : RootPower D.a d 1)) - X ^ G * t :=
    fun N hN ↦ by
      refine (mul_dvd_mul_iff_left (pow_ne_zero J.degree (X_ne_zero (R := k)))).1 ?_
      rw [← pow_add]
      exact (pow_dvd_pow X (by omega)).trans hJ
  refine ⟨?_, h2⟩
  rcases le_or_gt J.degree (G + 1) with hd | hd
  · simpa using h2 0 hd
  · refine dvd_sub (Finset.dvd_sum fun i _ ↦ dvd_mul_of_dvd_right ?_ _) (dvd_mul_right _ _)
    exact (pow_dvd_pow X (by omega)).trans (h.X_pow_dvd_rootTrace_coreMonomial (φ i) J)

end IsStandardData

end FormalQuantumGroup

end Canon

end
