import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.SkewMonoidAlgebra.Lift
import Mathlib.LinearAlgebra.Pi

/-!
# The quantum torus

For a commutative ring `R` and a unit `q` of it, the quantum torus is the `R`-algebra on two
invertible generators `L` and `M` with the commutation rule `L * M = q * M * L`. It is realised as
the skew monoid algebra of Laurent polynomials in `M`, twisted by the group of powers of `L`, so
that the monomials `M ^ a * L ^ b` form a basis by construction. It acts on two-sided sequences in
an `R`-module, `M` by the scalars `q ^ n` and `L` by the shift.
-/

noncomputable section

open LaurentPolynomial

namespace Canon

variable {R : Type*} [CommRing R]

/-- The monoid of exponents of shift operators, written multiplicatively and tagged by the unit
`q` by which these shifts rescale the multiplication operators: a synonym of `Multiplicative G`,
so that the action of the shifts on Laurent polynomials may depend on `q`.

-/
@[nolint unusedArguments]
def QShift (_q : Rˣ) (G : Type*) : Type _ := Multiplicative G

namespace QShift

variable {q : Rˣ} {G : Type*}

/-- The shift with a given exponent. -/
def of (q : Rˣ) (k : G) : QShift q G := Multiplicative.ofAdd k

/-- The exponent of a shift. -/
def exp (g : QShift q G) : G := Multiplicative.toAdd g

instance instCommMonoid [AddCommMonoid G] : CommMonoid (QShift q G) :=
  Multiplicative.commMonoid

instance instCommGroup [AddCommGroup G] : CommGroup (QShift q G) :=
  Multiplicative.commGroup

@[simp] lemma exp_of (k : G) : (of q k).exp = k := rfl

@[simp] lemma of_exp (g : QShift q G) : of q g.exp = g := rfl

@[simp] lemma exp_one [AddCommMonoid G] : (1 : QShift q G).exp = 0 := rfl

@[simp] lemma exp_mul [AddCommMonoid G] (g h : QShift q G) : (g * h).exp = g.exp + h.exp := rfl

lemma of_zero [AddCommMonoid G] : of q (0 : G) = 1 := rfl

lemma of_add [AddCommMonoid G] (k l : G) : of q (k + l) = of q k * of q l := rfl

end QShift

/-- The skew monoid algebra of a monoid `G` over `k` for a given action `φ` of `G` on `k`: its
multiplication is the one of `SkewMonoidAlgebra k G` for that action. -/
@[nolint unusedArguments]
abbrev SkewAlgebraUnder (k G : Type*) [Semiring k] [Monoid G] (_φ : MulSemiringAction G k) :
    Type _ :=
  SkewMonoidAlgebra k G

/-- The ring endomorphism of Laurent polynomials that multiplies the variable by a unit `u`. -/
def laurentScale (u : Rˣ) : R[T;T⁻¹] →+* R[T;T⁻¹] :=
  eval₂ C (Units.map (C : R →+* R[T;T⁻¹]).toMonoidHom u * (isUnit_T 1).unit)

lemma laurentScale_C (u : Rˣ) (r : R) : laurentScale u (C r) = C r :=
  eval₂_C _ _ r

lemma laurentScale_T (u : Rˣ) (n : ℤ) : laurentScale u (T n) = C ((u ^ n : Rˣ) : R) * T n := by
  rw [laurentScale, eval₂_T, mul_zpow, Units.val_mul, ← map_zpow]
  congr 1
  induction n using Int.induction_on with
  | zero => simp
  | succ k hk => rw [zpow_add_one, Units.val_mul, hk, IsUnit.unit_spec, ← T_add]
  | pred k hk =>
    rw [zpow_sub_one, Units.val_mul, hk, T_sub]
    congr 1
    apply Units.inv_eq_of_mul_eq_one_right
    rw [IsUnit.unit_spec, ← T_add, add_neg_cancel, T_zero]

lemma laurentScale_one (p : R[T;T⁻¹]) : laurentScale 1 p = p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => rw [map_add, hp, hp']
  | C_mul_T n r => simp [laurentScale_C, laurentScale_T]

lemma laurentScale_mul (u v : Rˣ) (p : R[T;T⁻¹]) :
    laurentScale (u * v) p = laurentScale u (laurentScale v p) := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | C_mul_T n r =>
    simp only [map_mul, laurentScale_C, laurentScale_T, mul_zpow, Units.val_mul]
    ring

instance QShift.instMulSemiringActionLaurent (q : Rˣ) :
    MulSemiringAction (QShift q ℤ) R[T;T⁻¹] where
  smul g p := laurentScale (q ^ g.exp) p
  one_smul p := by
    change laurentScale (q ^ (1 : QShift q ℤ).exp) p = p
    rw [exp_one, zpow_zero, laurentScale_one]
  mul_smul g h p := by
    change laurentScale (q ^ (g * h).exp) p = laurentScale _ (laurentScale _ p)
    rw [exp_mul, zpow_add, laurentScale_mul]
  smul_zero _ := map_zero _
  smul_add _ := map_add _
  smul_one _ := map_one _
  smul_mul _ := map_mul _

lemma QShift.smul_laurent_def {q : Rˣ} (g : QShift q ℤ) (p : R[T;T⁻¹]) :
    g • p = laurentScale (q ^ g.exp) p := rfl

instance QShift.instSMulCommClassLaurent (q : Rˣ) :
    SMulCommClass (QShift q ℤ) R R[T;T⁻¹] where
  smul_comm g r p := by
    simp only [smul_laurent_def, LaurentPolynomial.smul_eq_C_mul, map_mul, laurentScale_C]

/-- The quantum torus of a commutative ring `R` at a unit `q`: the `R`-algebra on two invertible
generators `L` and `M` subject to `L * M = q * M * L`. An element is a finite sum of terms
`a(M) * L ^ k`, with `a` a Laurent polynomial over `R`, multiplied by
`a(M) * L ^ k * (b(M) * L ^ l) = a(M) * b(q ^ k * M) * L ^ (k + l)`.


-/
abbrev QuantumTorus (R : Type*) [CommRing R] (q : Rˣ) : Type _ :=
  SkewAlgebraUnder R[T;T⁻¹] (QShift q ℤ) (QShift.instMulSemiringActionLaurent q)

namespace QuantumTorus

open SkewMonoidAlgebra

variable (q : Rˣ)

/-- The element `a(M) * L ^ k` of the quantum torus. -/
def term (a : R[T;T⁻¹]) (k : ℤ) : QuantumTorus R q := single (QShift.of q k) a

/-- The monomial `M ^ a * L ^ b` of the quantum torus. -/
def monomial (a b : ℤ) : QuantumTorus R q := term q (T a) b

lemma term_mul_term (a b : R[T;T⁻¹]) (k l : ℤ) :
    term q a k * term q b l = term q (a * laurentScale (q ^ k) b) (k + l) := by
  rw [term, term, single_mul_single]
  rfl

lemma monomial_mul_monomial (a b c d : ℤ) :
    monomial q a b * monomial q c d =
      ((q ^ (b * c) : Rˣ) : R) • monomial q (a + c) (b + d) := by
  rw [monomial, monomial, term_mul_term, laurentScale_T, ← zpow_mul, monomial, term, term,
    smul_single, LaurentPolynomial.smul_eq_C_mul, T_add]
  congr 1
  ring

lemma monomial_zero_zero : monomial q (0 : ℤ) 0 = 1 := by
  rw [monomial, term, T_zero, QShift.of_zero]
  rfl

/-- The invertible generator `M`, which multiplies a sequence by the powers of `q`. -/
def M : (QuantumTorus R q)ˣ where
  val := monomial q 1 0
  inv := monomial q (-1) 0
  val_inv := by simp [monomial_mul_monomial, monomial_zero_zero]
  inv_val := by simp [monomial_mul_monomial, monomial_zero_zero]

/-- The invertible generator `L`, which shifts a sequence by one step. -/
def L : (QuantumTorus R q)ˣ where
  val := monomial q 0 1
  inv := monomial q 0 (-1)
  val_inv := by simp [monomial_mul_monomial, monomial_zero_zero]
  inv_val := by simp [monomial_mul_monomial, monomial_zero_zero]

/-- The relation between the two generators. -/
lemma L_mul_M : (L q : QuantumTorus R q) * M q = (q : R) • ((M q : QuantumTorus R q) * L q) := by
  simp [L, M, monomial_mul_monomial]

/-- The monomials `M ^ a * L ^ b` form an `R`-basis of the quantum torus. -/
def monomialBasis : Module.Basis (ℤ × ℤ) R (QuantumTorus R q) :=
  .ofRepr (((SkewMonoidAlgebra.coeffLinearEquiv (k := R[T;T⁻¹]) (G := QShift q ℤ) (S := R)).trans
    ((Finsupp.mapRange.linearEquiv (AddMonoidAlgebra.coeffLinearEquiv R)).trans
      (Finsupp.curryLinearEquiv R).symm)).trans
    (Finsupp.domLCongr ((Equiv.prodComm _ _).trans
      (Equiv.prodCongr (Equiv.refl ℤ) ⟨QShift.exp, QShift.of q, fun _ => rfl, fun _ => rfl⟩))))

@[simp] lemma monomialBasis_apply (a b : ℤ) : monomialBasis q (a, b) = monomial q a b := by
  rw [monomialBasis, Module.Basis.coe_ofRepr]
  simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, Finsupp.domLCongr_symm,
    Finsupp.domLCongr_single, LinearEquiv.symm_symm]
  simp [Finsupp.curryLinearEquiv, monomial, term, SkewMonoidAlgebra.coeffLinearEquiv,
    AddMonoidAlgebra.coeffLinearEquiv, -LaurentPolynomial.single_eq_C_mul_T]
  rfl

variable {V : Type*} [AddCommGroup V] [Module R V]

/-- Multiplication of a two-sided sequence `f` by the values `p(q ^ n)` of a Laurent
polynomial `p`. -/
def mulOperator (q : Rˣ) : R[T;T⁻¹] →+* Module.End R (ℤ → V) where
  toFun p := LinearMap.pi fun n => (eval₂ (RingHom.id R) (q ^ n) p) • LinearMap.proj n
  map_one' := by ext f n; simp
  map_mul' p p' := by ext f n; simp [mul_smul]
  map_zero' := by ext f n; simp
  map_add' p p' := by ext f n; simp [add_smul]

/-- The shift of a two-sided sequence `f` to `n ↦ f (n + k)`. -/
def shiftOperator : QShift q ℤ →* Module.End R (ℤ → V) where
  toFun g := LinearMap.funLeft R V fun n => n + g.exp
  map_one' := by ext f n; simp [LinearMap.funLeft]
  map_mul' g h := by ext f n; simp [LinearMap.funLeft, add_assoc]

lemma eval₂_laurentScale (n k : ℤ) (p : R[T;T⁻¹]) :
    eval₂ (RingHom.id R) (q ^ n) (laurentScale (q ^ k) p) =
      eval₂ (RingHom.id R) (q ^ (n + k)) p := by
  induction p using LaurentPolynomial.induction_on' with
  | add p p' hp hp' => simp only [map_add, hp, hp']
  | C_mul_T m r =>
    simp only [map_mul, laurentScale_C, laurentScale_T, eval₂_C, eval₂_T, RingHom.id_apply]
    rw [← Units.val_mul, ← mul_zpow, ← zpow_add, add_comm k n]

/-- The action of the quantum torus on two-sided sequences with values in an `R`-module:
`(M f) n = q ^ n • f n` and `(L f) n = f (n + 1)`.

-/
def act : QuantumTorus R q →+* Module.End R (ℤ → V) :=
  liftNCRingHom (mulOperator q) (shiftOperator q) fun {x g} => by
    ext f n
    simp [mulOperator, shiftOperator, LinearMap.funLeft, QShift.smul_laurent_def,
      eval₂_laurentScale]

lemma act_term (a : R[T;T⁻¹]) (k : ℤ) (f : ℤ → V) (n : ℤ) :
    act q (term q a k) f n = eval₂ (RingHom.id R) (q ^ n) a • f (n + k) := by
  change liftNC ((mulOperator q : R[T;T⁻¹] →+* Module.End R (ℤ → V)) :
    R[T;T⁻¹] →+ Module.End R (ℤ → V)) (shiftOperator q) (single (QShift.of q k) a) f n = _
  rw [liftNC_single]
  rfl

lemma act_monomial (a b : ℤ) (f : ℤ → V) (n : ℤ) :
    act q (monomial q a b) f n = ((q ^ (n * a) : Rˣ) : R) • f (n + b) := by
  rw [monomial, act_term, eval₂_T, ← zpow_mul]

end QuantumTorus

end Canon
