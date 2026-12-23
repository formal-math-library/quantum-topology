import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.Lift
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Mathlib.RingTheory.Kaehler.Polynomial

/-!
# Tests for differential frames

In characteristic zero the partial derivatives are a frame of the differential operators on affine
space, the Weyl algebra; in characteristic `p` the derivative is none on the line, and the linear
endomorphisms of the functions on the line have no frame at all.  The derivations of a frame commute,
commuting derivations are those of a ring with a frame, and this ring is unique.
-/

noncomputable section

open MvPolynomial DerivedGeometry

namespace DifferentialFrame.Tests

universe u

/-! ### Values -/

/-- The Weyl algebra: in characteristic zero the differential operators on affine space have a
frame, whose derivations are the partial derivatives. -/
theorem exists_frame_affineSpace (k : Type*) [Field k] [CharZero k] (n : ℕ) :
    ∃ Φ : DifferentialFrame (MvPolynomial (Fin n) k)
        (differentialOperators k (MvPolynomial (Fin n) k)) n,
      (∀ f g, (Φ.coeff f).1 g = f * g) ∧ (∀ i g, (Φ.op i).1 g = pderiv i g) ∧
        ∀ i g, Φ.der i g = pderiv i g := by
  let c : CoordinateSystem k (MvPolynomial (Fin n) k) (Fin n) :=
    ⟨X, KaehlerDifferential.mvPolynomialBasis k (Fin n),
      fun i => KaehlerDifferential.mvPolynomialBasis_apply k (Fin n) i⟩
  have hc : ∀ i, c.deriv i = pderiv i := fun i => c.derivation_ext fun j => by
    classical
    rw [c.deriv_coord]
    simp [c, pderiv_X, Pi.single_apply, eq_comm]
  exact ⟨c.differentialFrame, fun f g => rfl, fun i g => Derivation.congr_fun (hc i) g,
    fun i g => Derivation.congr_fun (hc i) g⟩

/-- In characteristic `p` the derivative on the line is no operator of a frame: its `p`-th power
vanishes. -/
theorem not_exists_frame_charP (k : Type*) [Field k] (p : ℕ) [Fact p.Prime] [CharP k p] :
    ¬ ∃ Φ : DifferentialFrame (Polynomial k) (differentialOperators k (Polynomial k)) 1,
      ∀ g, (Φ.op 0).1 g = Polynomial.derivative g := by
  rintro ⟨Φ, hΦ⟩
  have hpow : ∀ m g, ((Φ.op 0) ^ m).1 g = Polynomial.derivative^[m] g := by
    intro m
    induction m with
    | zero => exact fun g => rfl
    | succ m ih =>
      intro g
      rw [pow_succ', Function.iterate_succ_apply', ← ih g]
      exact hΦ _
  have h0 : (Φ.op 0) ^ p = 0 := Subtype.ext (LinearMap.ext fun g => by
    rw [hpow, ← Polynomial.factorial_smul_hasseDeriv]
    change p.factorial • Polynomial.hasseDeriv p g = 0
    rw [← Nat.cast_smul_eq_nsmul k, (CharP.cast_eq_zero_iff k p _).2
      (Nat.dvd_factorial (Fact.out (p := p.Prime)).pos le_rfl), zero_smul])
  have h1 : Φ.nf (X 0 ^ p) = 0 := by
    rw [X_pow_eq_monomial, nf_monomial, map_one, one_mul, opMonomial, monomialHom_single, h0]
  exact pow_ne_zero p (X_ne_zero (R := Polynomial k) (0 : Fin 1))
    ((map_eq_zero_iff _ Φ.nf.injective).1 h1)

/-- The linear endomorphisms of the functions on the line have no frame over the functions:
evaluation at a point has no order. -/
theorem not_exists_frame_end (k : Type*) [Field k] (n : ℕ) :
    ¬ ∃ Φ : DifferentialFrame (Polynomial k) (Module.End k (Polynomial k)) n,
      ∀ f g, Φ.coeff f g = f * g := by
  rintro ⟨Φ, hΦ⟩
  let e : Module.End k (Polynomial k) := Polynomial.monomial 0 ∘ₗ Polynomial.lcoeff k 0
  have he : e * Φ.coeff Polynomial.X = 0 := LinearMap.ext fun g => by
    change Polynomial.monomial 0 ((Φ.coeff Polynomial.X g).coeff 0) = 0
    rw [hΦ, Polynomial.mul_coeff_zero, Polynomial.coeff_X_zero, zero_mul, map_zero]
  have key : ∀ d j, Φ.coeff (Polynomial.X ^ j) * e ∉ Φ.orderLT d := by
    intro d
    induction d with
    | zero =>
      intro j h
      rw [orderLT_zero, AddSubgroup.mem_bot] at h
      have h1 := congrArg (fun P : Module.End k (Polynomial k) => P 1) h
      change Φ.coeff (Polynomial.X ^ j) (Polynomial.monomial 0 ((1 : Polynomial k).coeff 0)) = 0 at h1
      rw [hΦ, Polynomial.coeff_one_zero, Polynomial.monomial_zero_one, mul_one] at h1
      exact pow_ne_zero j Polynomial.X_ne_zero h1
    | succ d ih =>
      intro j h
      have h1 := Φ.commutator_coeff_mem h Polynomial.X
      rw [mul_assoc, he, mul_zero, zero_sub, ← mul_assoc, ← map_mul, ← pow_succ', neg_mem_iff] at h1
      exact ih _ h1
  obtain ⟨d, hd⟩ := Φ.exists_mem_orderLT e
  exact key (d + 1) 0 (by rwa [pow_zero, map_one, one_mul])

/-! ### Properties -/

section

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

/-- Without derivations `D` is `R`. -/
theorem coeff_bijective (Φ : DifferentialFrame R D 0) : Function.Bijective Φ.coeff := by
  refine ⟨Φ.coeff_injective, fun P => ?_⟩
  obtain ⟨s, rfl⟩ := Φ.nf.surjective P
  obtain ⟨a, rfl⟩ := C_surjective (Fin 0) s
  exact ⟨a, (Φ.nf_C a).symm⟩

/-- The derivations of a frame commute. -/
theorem der_commute (Φ : DifferentialFrame R D n) (i j : Fin n) (f : R) :
    Φ.der i (Φ.der j f) = Φ.der j (Φ.der i f) := by
  refine Φ.coeff_injective ?_
  have h : ∀ i g, Φ.coeff (Φ.der i g) = Φ.op i * Φ.coeff g - Φ.coeff g * Φ.op i := fun i g => by
    rw [Φ.op_coeff, add_sub_cancel_left]
  have hij := (Φ.op_commute i j).eq
  simp only [h, mul_sub, sub_mul, ← mul_assoc, hij]
  simp only [mul_assoc, hij]
  abel

/-- Functions and the operators of the frame generate `D`. -/
theorem ringHom_ext (Φ : DifferentialFrame R D n) {φ ψ : D →+* E}
    (hc : ∀ f, φ (Φ.coeff f) = ψ (Φ.coeff f)) (ho : ∀ i, φ (Φ.op i) = ψ (Φ.op i)) : φ = ψ := by
  refine RingHom.ext fun P => ?_
  induction P using Φ.operator_induction with
  | add P Q hP hQ => rw [map_add, map_add, hP, hQ]
  | mono c α =>
    rw [map_mul, map_mul, hc, opMonomial, map_monomialHom, map_monomialHom]
    simp only [ho]

/-- A ring with a frame is determined by the derivations. -/
theorem existsUnique_ringEquiv (Φ : DifferentialFrame R D n) (Ψ : DifferentialFrame R E n)
    (h : Φ.der = Ψ.der) :
    ∃! e : D ≃+* E, (∀ f, e (Φ.coeff f) = Ψ.coeff f) ∧ ∀ i, e (Φ.op i) = Ψ.op i := by
  let e := Φ.lift Ψ.coeff Ψ.op Ψ.op_commute fun i f => by rw [h, Ψ.op_coeff]
  let e' := Ψ.lift Φ.coeff Φ.op Φ.op_commute fun i f => by rw [← h, Φ.op_coeff]
  have he : ∀ f, e (Φ.coeff f) = Ψ.coeff f := Φ.lift_coeff _ _ _ _
  have he' : ∀ f, e' (Ψ.coeff f) = Φ.coeff f := Ψ.lift_coeff _ _ _ _
  have ho : ∀ i, e (Φ.op i) = Ψ.op i := Φ.lift_op _ _ _ _
  have ho' : ∀ i, e' (Ψ.op i) = Φ.op i := Ψ.lift_op _ _ _ _
  refine ⟨.ofRingHom e e' (ringHom_ext Ψ (fun f => by simp [he, he']) fun i => by simp [ho, ho'])
    (ringHom_ext Φ (fun f => by simp [he, he']) fun i => by simp [ho, ho']), ⟨he, ho⟩,
    fun g hg => RingEquiv.ext fun P => ?_⟩
  exact congrArg (fun φ : D →+* E => φ P) (ringHom_ext Φ (φ := g.toRingHom) (ψ := e)
    (fun f => (hg.1 f).trans (he f).symm) fun i => (hg.2 i).trans (ho i).symm)

end

/-! ### The formal differential operators of commuting derivations -/

section

variable {R : Type u} [CommRing R] {n : ℕ}

/-- A derivation acting on the coefficients of polynomials. -/
def onCoeff (d : Derivation ℤ R R) : MvPolynomial (Fin n) R →+ MvPolynomial (Fin n) R :=
  AddMonoidAlgebra.liftNC ((C : R →+* MvPolynomial (Fin n) R).toAddMonoidHom.comp
    (d : R →ₗ[ℤ] R).toAddMonoidHom) (monomialOneHom R (Fin n))

theorem onCoeff_monomial (d : Derivation ℤ R R) (α : Fin n →₀ ℕ) (c : R) :
    onCoeff d (monomial α c) = monomial α (d c) :=
  (AddMonoidAlgebra.liftNC_single _ _ _ _).trans (by
    change C (d c) * monomial α 1 = _
    rw [C_mul_monomial, mul_one])

/-- The operator of a derivation on symbols: multiplication by its variable plus the derivation of
the coefficients. -/
def symbolOperator (der : Fin n → Derivation ℤ R R) (i : Fin n) :
    AddMonoid.End (MvPolynomial (Fin n) R) :=
  AddMonoidHom.mulLeft (X i) + onCoeff (der i)

theorem symbolOperator_monomial (der : Fin n → Derivation ℤ R R) (i : Fin n) (α : Fin n →₀ ℕ)
    (c : R) : symbolOperator der i (monomial α c) =
      monomial (Finsupp.single i 1 + α) c + monomial α (der i c) := by
  change X i * monomial α c + onCoeff (der i) (monomial α c) = _
  rw [onCoeff_monomial, X, monomial_mul, one_mul]

/-- Two additive maps on polynomials agree when they agree on monomials. -/
theorem end_ext {f g : AddMonoid.End (MvPolynomial (Fin n) R)}
    (h : ∀ α c, f (monomial α c) = g (monomial α c)) : f = g := by
  refine AddMonoidHom.ext fun s => ?_
  induction s using MvPolynomial.induction_on' with
  | monomial α c => exact h α c
  | add p q hp hq => exact (map_add f p q).trans ((congrArg₂ _ hp hq).trans (map_add g p q).symm)

/-- Commuting derivations are those of a frame, in any characteristic. -/
theorem exists_frame (der : Fin n → Derivation ℤ R R)
    (h : ∀ i j f, der i (der j f) = der j (der i f)) :
    ∃ (D : Type u) (_ : Ring D) (Φ : DifferentialFrame R D n), Φ.der = der := by
  let S := MvPolynomial (Fin n) R
  let coef : R →+* AddMonoid.End S := Module.toAddMonoidEnd R S
  let op := symbolOperator der
  have hop : ∀ i j, Commute (op i) (op j) := fun i j => end_ext fun α c => by
    change symbolOperator der i (symbolOperator der j _) =
      symbolOperator der j (symbolOperator der i _)
    simp only [symbolOperator_monomial, map_add, h i j,
      add_left_comm (Finsupp.single i 1) (Finsupp.single j 1) α]
    abel
  have hcoef : ∀ i f, op i * coef f = coef f * op i + coef (der i f) := fun i f =>
    end_ext fun α c => by
      change symbolOperator der i (f • monomial α c) =
        f • symbolOperator der i (monomial α c) + der i f • monomial α c
      simp only [smul_monomial, symbolOperator_monomial, smul_add, smul_eq_mul, Derivation.leibniz,
        map_add, add_assoc, mul_comm c]
  let N := normalFormHom coef op hop
  have hmon : ∀ α c, N (monomial α c) = coef c * monomialHom op hop (.ofAdd α) := fun α c =>
    AddMonoidAlgebra.liftNC_single _ _ _ _
  have hpow : ∀ α β, monomialHom op hop (.ofAdd α) (monomial β (1 : R)) = monomial (α + β) 1 := by
    intro α
    induction α using Finsupp.induction_linear with
    | zero =>
      intro β
      rw [ofAdd_zero, map_one, zero_add]
      rfl
    | add α α' ih ih' =>
      intro β
      rw [ofAdd_add, map_mul]
      exact (congrArg _ (ih' β)).trans ((ih _).trans (by rw [add_assoc]))
    | single i e =>
      rw [monomialHom_single]
      induction e with
      | zero =>
        intro β
        rw [Finsupp.single_zero, zero_add, pow_zero]
        rfl
      | succ e ih =>
        intro β
        rw [pow_succ]
        refine (congrArg _ (symbolOperator_monomial der i β 1)).trans ?_
        rw [Derivation.map_one_eq_zero, monomial_zero, add_zero]
        refine (ih _).trans ?_
        rw [← add_assoc, ← Finsupp.single_add]
  -- the normal form is recovered from its value at `1`
  have hone : ∀ s : S, N s 1 = s := fun s => by
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [hmon]
      refine (congrArg (c • ·) (hpow α 0)).trans ?_
      rw [add_zero, smul_monomial, smul_eq_mul, mul_one]
    | add p q hp hq =>
      rw [map_add]
      exact (AddMonoidHom.add_apply (N p) (N q) 1).trans (congrArg₂ (· + ·) hp hq)
  let T := Subring.closure (Set.range coef ∪ Set.range op)
  have hT : ∀ P ∈ T, ∀ s, P * N s = N (P s) := by
    intro P hP
    induction hP using Subring.closure_induction with
    | mem P hP =>
      intro s
      induction s using MvPolynomial.induction_on' with
      | monomial α c =>
        rcases hP with ⟨f, rfl⟩ | ⟨i, rfl⟩
        · refine Eq.trans ?_ (congrArg N (smul_monomial f)).symm
          rw [hmon, hmon, ← mul_assoc, ← map_mul, smul_eq_mul]
        · refine Eq.trans ?_ (congrArg N (symbolOperator_monomial der i α c)).symm
          rw [map_add, hmon, hmon, hmon, ← mul_assoc, hcoef, add_mul, mul_assoc, ofAdd_add, map_mul,
            monomialHom_single, pow_one]
      | add p q hp hq => rw [map_add, mul_add, hp, hq, ← map_add, ← map_add]
    | zero => exact fun s => (zero_mul _).trans (map_zero N).symm
    | one => exact fun s => one_mul _
    | add P Q _ _ hP hQ =>
      intro s
      rw [add_mul, hP, hQ, ← map_add]
      rfl
    | neg P _ hP =>
      intro s
      exact (neg_mul P (N s)).trans ((congrArg Neg.neg (hP s)).trans (map_neg N (P s)).symm)
    | mul P Q _ _ hP hQ =>
      intro s
      rw [mul_assoc, hQ, hP]
      rfl
  let coef' : R →+* T := coef.codRestrict T fun f => Subring.subset_closure (.inl ⟨f, rfl⟩)
  let op' (i : Fin n) : T := ⟨op i, Subring.subset_closure (.inr ⟨i, rfl⟩)⟩
  have hop' : ∀ i j, Commute (op' i) (op' j) := fun i j => Subtype.ext (hop i j)
  have hN : ∀ s, (normalFormHom coef' op' hop' s).1 = N s := fun s => by
    induction s using MvPolynomial.induction_on' with
    | monomial α c =>
      rw [hmon]
      refine (congrArg Subtype.val (AddMonoidAlgebra.liftNC_single _ _ _ _)).trans ?_
      exact congrArg (coef c * ·) (map_monomialHom T.subtype op' hop' _)
    | add p q hp hq => rw [map_add, map_add, ← hp, ← hq]; rfl
  refine ⟨T, inferInstance, ⟨coef', der, op', hop', fun i f => Subtype.ext (hcoef i f),
    fun s t hst => ?_, fun P => ⟨P.1 1, Subtype.ext ?_⟩⟩, rfl⟩
  · rw [← hone s, ← hone t, ← hN, ← hN, hst]
  · have h1 : N 1 = 1 := by
      rw [← C_1, ← monomial_zero', hmon, map_one, ofAdd_zero, map_one, one_mul]
    rw [hN, ← hT P.1 P.2 1, h1, mul_one]

end

end DifferentialFrame.Tests

end
