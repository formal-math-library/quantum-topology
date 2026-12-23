import Canon.Skein.QuantumTorus.ChekhovFock.Center.RankTwo
import Canon.Skein.QuantumTorus.ChekhovFock.Center.RankTwo.Sanity

noncomputable section

namespace QuantumTorusRankTwoAgreement

open LinearMap.BilinForm LinearMap.BilinForm.QuantumTorus ChekhovFockCenterSanity

section General

variable {R : Type*} [CommRing R] {E : Type*} [AddCommGroup E]

/-- The action of `Z_a` on `R[E]` by `e_b ↦ ω^{B(a,b)} e_{a+b}`. -/
def shiftAction (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a : E) : Module.End R (E →₀ R) :=
  Finsupp.linearCombination R fun b => ((ω ^ B a b : Rˣ) : R) • Finsupp.single (a + b) 1

/-- The value of the action of `Z_a` on a single `r e_b`. -/
theorem shiftAction_single (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a b : E) (r : R) :
    shiftAction ω B a (Finsupp.single b r) =
      Finsupp.single (a + b) (r * ((ω ^ B a b : Rˣ) : R)) := by
  simp [shiftAction, Finsupp.smul_single, smul_eq_mul, mul_comm]

/-- The regular representation of the quantum torus on `R[E]`, `Z_a ↦ shiftAction a`. -/
def regularRep (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    QuantumTorus R ω B →ₐ[R] Module.End R (E →₀ R) :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (shiftAction ω B), by
    rintro x y (⟨a, b, rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · simp only [map_mul, AlgHom.commutes, FreeAlgebra.lift_ι_apply]
      refine Finsupp.lhom_ext fun d r => ?_
      simp only [Module.End.mul_apply, shiftAction_single, Module.algebraMap_end_apply,
        Finsupp.smul_single, smul_eq_mul, add_assoc, map_add, LinearMap.add_apply]
      congr 1
      simp only [zpow_add, Units.val_mul]
      ring
    · simp only [FreeAlgebra.lift_ι_apply, map_one]
      refine Finsupp.lhom_ext fun d r => ?_
      simp [shiftAction_single]⟩

/-- The coordinate map of the quantum torus: `z ↦ z · e_0` in the regular representation. -/
def coordMap (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) : QuantumTorus R ω B →ₗ[R] (E →₀ R) :=
  LinearMap.applyₗ (Finsupp.single 0 1) ∘ₗ (regularRep ω B).toLinearMap

/-- The coordinate map sends `Z_a` to the indicator `e_a`. -/
theorem coordMap_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a : E) :
    coordMap ω B (monomial R ω B a) = Finsupp.single a 1 := by
  simp [coordMap, regularRep, monomial, shiftAction_single]

/-- The monomials `Z_a` span the quantum torus over `R`. -/
theorem span_monomial (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    Submodule.span R (Set.range (monomial R ω B)) = ⊤ := by
  set M := Submodule.span R (Set.range (monomial R ω B))
  have hmul : ∀ x y, x ∈ M → y ∈ M → x * y ∈ M := by
    intro x y hx hy
    have h : M * M ≤ M := by
      rw [Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
      change monomial R ω B a * monomial R ω B b ∈ M
      rw [monomial_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a + b, rfl⟩)
    exact h (Submodule.mul_mem_mul hx hy)
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective R _ x
  induction y using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, ← monomial_zero ω B]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  | grade1 a => exact Submodule.subset_span ⟨a, rfl⟩
  | mul a b ha hb => rw [map_mul]; exact hmul _ _ ha hb
  | add a b ha hb => rw [map_add]; exact add_mem ha hb

/-- The monomial basis `(Z_a)_{a ∈ E}` of the quantum torus `T_ω(E)` over `R`. -/
def monomialBasis (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) :
    Module.Basis E R (QuantumTorus R ω B) :=
  Module.Basis.ofRepr <| LinearEquiv.ofLinearMap (coordMap ω B)
    (Finsupp.linearCombination R (monomial R ω B))
    (Finsupp.lhom_ext fun a r => by
      simp [map_smul, coordMap_monomial, Finsupp.smul_single])
    (LinearMap.ext_on_range (span_monomial ω B) fun a => by
      simp [coordMap_monomial])

/-- The `a`-th vector of the monomial basis is the monomial `Z_a`. -/
theorem monomialBasis_apply (ω : Rˣ) (B : LinearMap.BilinForm ℤ E) (a : E) :
    monomialBasis ω B a = monomial R ω B a := by
  simp [monomialBasis]

end General

section RankTwo

variable (R : Type*) [CommRing R]

/-- Korinman's generator `X = Z_{(1,0)}` of `W_q`, the monomial at index `0`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
def rankTwoX (q : Rˣ) : RankTwo R q := monomial R q rankTwoForm (Pi.single 0 1)

/-- Korinman's generator `Y = Z_{(0,1)}` of `W_q`, the monomial at index `1`; with this labelling
`XY = qYX` (the other labelling gives `W_{q^{-1}}`).
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
def rankTwoY (q : Rˣ) : RankTwo R q := monomial R q rankTwoForm (Pi.single 1 1)

/-- Korinman's relation `XY = qYX` in `W_q`, for the named generators `X` and `Y`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem rankTwoX_mul_rankTwoY (q : Rˣ) :
    rankTwoX R q * rankTwoY R q = (q : R) • (rankTwoY R q * rankTwoX R q) := by
  rw [rankTwoX, rankTwoY, monomial_mul, monomial_mul, smul_smul, add_comm (Pi.single 1 1)]
  congr 1
  simp [rankTwoForm]

/-- The monomials of `W_q` in `X` and `Y`: `Z_{(m,n)} = Y^n X^m` for `m n : ℕ`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem monomial_eq_rankTwoY_pow_mul_rankTwoX_pow (q : Rˣ) (m n : ℕ) :
    monomial R q rankTwoForm ![(m : ℤ), (n : ℤ)] = rankTwoY R q ^ n * rankTwoX R q ^ m := by
  have hX : ∀ k : ℕ, rankTwoX R q ^ k = monomial R q rankTwoForm ![(k : ℤ), 0] := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, ← monomial_zero (R := R) q rankTwoForm]
      congr 1
      funext i
      fin_cases i <;> simp
    | succ k ih =>
      have h1 : rankTwoForm ![(k : ℤ), 0] (Pi.single 0 1) = 0 := by simp [rankTwoForm]
      have h2 : ![(k : ℤ), 0] + Pi.single 0 1 = ![((k + 1 : ℕ) : ℤ), 0] := by
        funext i
        fin_cases i <;> simp
      rw [pow_succ, ih, rankTwoX, monomial_mul, h1, h2, zpow_zero, Units.val_one, one_smul]
  have hY : ∀ k : ℕ, rankTwoY R q ^ k = monomial R q rankTwoForm ![0, (k : ℤ)] := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, ← monomial_zero (R := R) q rankTwoForm]
      congr 1
      funext i
      fin_cases i <;> simp
    | succ k ih =>
      have h1 : rankTwoForm ![0, (k : ℤ)] (Pi.single 1 1) = 0 := by simp [rankTwoForm]
      have h2 : ![0, (k : ℤ)] + Pi.single 1 1 = ![0, ((k + 1 : ℕ) : ℤ)] := by
        funext i
        fin_cases i <;> simp
      rw [pow_succ, ih, rankTwoY, monomial_mul, h1, h2, zpow_zero, Units.val_one, one_smul]
  have h1 : rankTwoForm ![0, (n : ℤ)] ![(m : ℤ), 0] = 0 := by simp [rankTwoForm]
  have h2 : ![0, (n : ℤ)] + ![(m : ℤ), 0] = ![(m : ℤ), (n : ℤ)] := by
    funext i
    fin_cases i <;> simp
  rw [hX, hY, monomial_mul, h1, h2, zpow_zero, Units.val_one, one_smul]

/-- The monomials `Z_a`, `a ∈ ℤ²`, form an `R`-basis of `W_q`: the monomial basis of the
quantum torus of `(ℤ², B)`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
def rankTwoBasis (q : Rˣ) : Module.Basis (Fin 2 → ℤ) R (RankTwo R q) :=
  monomialBasis q rankTwoForm

/-- The basis vector of `W_q` at `a ∈ ℤ²` is the monomial `Z_a`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem rankTwoBasis_apply (q : Rˣ) (a : Fin 2 → ℤ) :
    rankTwoBasis R q a = monomial R q rankTwoForm a :=
  monomialBasis_apply q rankTwoForm a

/-- The monomials of `W_q` are linearly independent over `R`.
Catalogue: qt-con-the-quantum-torus-wq-its-involution-and-eigenspace-decomposi. -/
theorem linearIndependent_monomial_rankTwo (q : Rˣ) :
    LinearIndependent R (monomial R q rankTwoForm) := by
  have h : ⇑(rankTwoBasis R q) = monomial R q rankTwoForm := funext (rankTwoBasis_apply R q)
  exact h ▸ (rankTwoBasis R q).linearIndependent

end RankTwo

end QuantumTorusRankTwoAgreement
