import Canon.Lemmas.QuantumGroup.AntipodeAxioms
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The quantum coordinate ring `O_q(SL(2))`

For a commutative ring `R` and a unit `q` of `R`, `QuantumGroup.OqSL2 R q` is the Hopf algebra
over `R` on four generators `a`, `b`, `c`, `d` (the entries of a `2 × 2` quantum matrix) subject to

`c a = q a c`, `d b = q b d`, `b a = q a b`, `d c = q c d`, `b c = c b`,
`a d - q⁻¹ b c = 1`, `d a - q c b = 1`,

with the comultiplication `Δ a = a ⊗ a + b ⊗ c`, `Δ b = a ⊗ b + b ⊗ d`, `Δ c = c ⊗ a + d ⊗ c`,
`Δ d = c ⊗ b + d ⊗ d`, the counit `ε a = ε d = 1`, `ε b = ε c = 0` and the antipode `S a = d`,
`S b = -q b`, `S c = -q⁻¹ c`, `S d = a`.

Costantino and Lê write `O_{q²}(SL(2))` for `OqSL2 R (q ^ 2)`.

Kashiwara's canonical basis of this algebra, `QuantumGroup.OqSL2.kashiwaraBasis R q`, consists of
the ordered monomials `c ^ l a ^ m b ^ n` and `c ^ l d ^ m b ^ n` with `m ≥ 1`.

## Implementation notes

The algebra is built first, as `QuantumGroup.OqSL2.Presented R q`, the quotient of the free
algebra on the four matrix entries by the seven relations.  The three structure maps are defined
on it by its universal property, `QuantumGroup.OqSL2.Presented.lift`, which asks that the map of
the free algebra identify related elements; `QuantumGroup.OqSL2.Presented.lift_rel` shows that
this holds for four elements that satisfy the seven relations.  The axioms of a Hopf algebra are
algebra identities, or are stable under products, so they are checked on the four generators.
`QuantumGroup.OqSL2.bundle` packs the algebra with its ring structure and its Hopf algebra
structure, and `OqSL2 R q` is the type of the pack.
-/

open scoped TensorProduct

open MulOpposite

namespace QuantumGroup

variable (R : Type*) [CommRing R] (q : Rˣ)

/-- The defining relations of `O_q(SL(2))`, as a relation on the free algebra on the four matrix
entries `(i, j)`; entry `(0, 0)` is `a`, `(0, 1)` is `b`, `(1, 0)` is `c` and `(1, 1)` is `d`. -/
def OqSL2.rel : FreeAlgebra R (Fin 2 × Fin 2) → FreeAlgebra R (Fin 2 × Fin 2) → Prop :=
  fun x y =>
    let a : FreeAlgebra R (Fin 2 × Fin 2) := FreeAlgebra.ι R (0, 0)
    let b : FreeAlgebra R (Fin 2 × Fin 2) := FreeAlgebra.ι R (0, 1)
    let c : FreeAlgebra R (Fin 2 × Fin 2) := FreeAlgebra.ι R (1, 0)
    let d : FreeAlgebra R (Fin 2 × Fin 2) := FreeAlgebra.ι R (1, 1)
    (x, y) ∈ ({(c * a, q • (a * c)), (d * b, q • (b * d)), (b * a, q • (a * b)),
      (d * c, q • (c * d)), (b * c, c * b), (a * d - q⁻¹ • (b * c), 1),
      (d * a - q • (c * b), 1)} :
        Set (FreeAlgebra R (Fin 2 × Fin 2) × FreeAlgebra R (Fin 2 × Fin 2)))

namespace OqSL2

/-- The algebra of `O_q(SL(2))`: the quotient of the free `R`-algebra on the four matrix entries
by the seven relations `OqSL2.rel`. -/
def Presented : Type _ := RingQuot (OqSL2.rel R q)

namespace Presented

variable {R q}

instance instRing : Ring (Presented R q) :=
  inferInstanceAs (Ring (RingQuot (OqSL2.rel R q)))

instance instAlgebra : Algebra R (Presented R q) :=
  inferInstanceAs (Algebra R (RingQuot (OqSL2.rel R q)))

variable (R q) in
/-- The quotient map from the free algebra on the four matrix entries onto `O_q(SL(2))`. -/
def mk : FreeAlgebra R (Fin 2 × Fin 2) →ₐ[R] Presented R q := RingQuot.mkAlgHom R (rel R q)

/-- The quotient map identifies related elements of the free algebra. -/
theorem mk_rel {x y : FreeAlgebra R (Fin 2 × Fin 2)} (h : rel R q x y) : mk R q x = mk R q y :=
  RingQuot.mkAlgHom_rel R h

/-- The quotient map onto `O_q(SL(2))` is surjective. -/
theorem mk_surjective : Function.Surjective (mk R q) := RingQuot.mkAlgHom_surjective R (rel R q)

/-- The class in the algebra of the free generator `(i, j)`: the entry in row `i` and column `j`
of the quantum matrix. -/
def gen (i j : Fin 2) : Presented R q := mk R q (FreeAlgebra.ι R (i, j))

/-- The upper left entry of the quantum matrix. -/
def a : Presented R q := gen 0 0

/-- The upper right entry of the quantum matrix. -/
def b : Presented R q := gen 0 1

/-- The lower left entry of the quantum matrix. -/
def c : Presented R q := gen 1 0

/-- The lower right entry of the quantum matrix. -/
def d : Presented R q := gen 1 1

/-- The generator `a` is the class of the free generator `(0, 0)`. -/
theorem mk_ι_zero_zero : mk R q (FreeAlgebra.ι R (0, 0)) = a := rfl

/-- The generator `b` is the class of the free generator `(0, 1)`. -/
theorem mk_ι_zero_one : mk R q (FreeAlgebra.ι R (0, 1)) = b := rfl

/-- The generator `c` is the class of the free generator `(1, 0)`. -/
theorem mk_ι_one_zero : mk R q (FreeAlgebra.ι R (1, 0)) = c := rfl

/-- The generator `d` is the class of the free generator `(1, 1)`. -/
theorem mk_ι_one_one : mk R q (FreeAlgebra.ι R (1, 1)) = d := rfl

/-- In `O_q(SL(2))`, `c a = q a c`. -/
theorem c_mul_a : (c * a : Presented R q) = q • (a * c) := by
  have h : rel R q (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (0, 0))
      (q • (FreeAlgebra.ι R (0, 0) * FreeAlgebra.ι R (1, 0))) := by simp [rel]
  simpa [Units.smul_def, mk_ι_zero_zero, mk_ι_one_zero] using mk_rel h

/-- In `O_q(SL(2))`, `d b = q b d`. -/
theorem d_mul_b : (d * b : Presented R q) = q • (b * d) := by
  have h : rel R q (FreeAlgebra.ι R (1, 1) * FreeAlgebra.ι R (0, 1))
      (q • (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (1, 1))) := by simp [rel]
  simpa [Units.smul_def, mk_ι_zero_one, mk_ι_one_one] using mk_rel h

/-- In `O_q(SL(2))`, `b a = q a b`. -/
theorem b_mul_a : (b * a : Presented R q) = q • (a * b) := by
  have h : rel R q (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (0, 0))
      (q • (FreeAlgebra.ι R (0, 0) * FreeAlgebra.ι R (0, 1))) := by simp [rel]
  simpa [Units.smul_def, mk_ι_zero_zero, mk_ι_zero_one] using mk_rel h

/-- In `O_q(SL(2))`, `d c = q c d`. -/
theorem d_mul_c : (d * c : Presented R q) = q • (c * d) := by
  have h : rel R q (FreeAlgebra.ι R (1, 1) * FreeAlgebra.ι R (1, 0))
      (q • (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (1, 1))) := by simp [rel]
  simpa [Units.smul_def, mk_ι_one_zero, mk_ι_one_one] using mk_rel h

/-- In `O_q(SL(2))`, `b c = c b`. -/
theorem b_mul_c : (b * c : Presented R q) = c * b := by
  have h : rel R q (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (1, 0))
      (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (0, 1)) := by simp [rel]
  simpa [mk_ι_zero_one, mk_ι_one_zero] using mk_rel h

/-- In `O_q(SL(2))`, `a d - q⁻¹ b c = 1`. -/
theorem a_mul_d_sub : (a * d - q⁻¹ • (b * c) : Presented R q) = 1 := by
  have h : rel R q (FreeAlgebra.ι R (0, 0) * FreeAlgebra.ι R (1, 1) -
      q⁻¹ • (FreeAlgebra.ι R (0, 1) * FreeAlgebra.ι R (1, 0))) 1 := by simp [rel]
  simpa [Units.smul_def, mk_ι_zero_zero, mk_ι_zero_one, mk_ι_one_zero, mk_ι_one_one]
    using mk_rel h

/-- In `O_q(SL(2))`, `d a - q c b = 1`. -/
theorem d_mul_a_sub : (d * a - q • (c * b) : Presented R q) = 1 := by
  have h : rel R q (FreeAlgebra.ι R (1, 1) * FreeAlgebra.ι R (0, 0) -
      q • (FreeAlgebra.ι R (1, 0) * FreeAlgebra.ι R (0, 1))) 1 := by simp [rel]
  simpa [Units.smul_def, mk_ι_zero_zero, mk_ι_zero_one, mk_ι_one_zero, mk_ι_one_one]
    using mk_rel h

section lift

variable {B : Type*} [Ring B] [Algebra R B]

/-- The assignment of four elements of an algebra to the four free generators. -/
def liftFun (a' b' c' d' : B) : Fin 2 × Fin 2 → B := fun p => !![a', b'; c', d'] p.1 p.2

/-- Four elements of an `R`-algebra that satisfy the defining relations of `O_q(SL(2))`: the
algebra map of the free algebra that sends the four free generators to them identifies related
elements. -/
theorem lift_rel (a' b' c' d' : B) (hca : c' * a' = q • (a' * c'))
    (hdb : d' * b' = q • (b' * d')) (hba : b' * a' = q • (a' * b'))
    (hdc : d' * c' = q • (c' * d')) (hbc : b' * c' = c' * b')
    (had : a' * d' - q⁻¹ • (b' * c') = 1) (hda : d' * a' - q • (c' * b') = 1)
    ⦃x y : FreeAlgebra R (Fin 2 × Fin 2)⦄ (h : rel R q x y) :
    FreeAlgebra.lift R (liftFun a' b' c' d') x = FreeAlgebra.lift R (liftFun a' b' c' d') y := by
  simp only [rel, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩
  all_goals simp [liftFun, Units.smul_def] at *
  all_goals assumption

/-- The universal property of `O_q(SL(2))`: an assignment `f` of elements of an `R`-algebra to
the four free generators, such that the algebra map of the free algebra given by `f` identifies
related elements, determines an algebra map out of `O_q(SL(2))`.  By `lift_rel` this holds when
the four elements satisfy the defining relations. -/
def lift (f : Fin 2 × Fin 2 → B)
    (hf : ∀ ⦃x y : FreeAlgebra R (Fin 2 × Fin 2)⦄, rel R q x y →
      FreeAlgebra.lift R f x = FreeAlgebra.lift R f y) :
    Presented R q →ₐ[R] B :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R f, hf⟩

variable (f : Fin 2 × Fin 2 → B)
  (hf : ∀ ⦃x y : FreeAlgebra R (Fin 2 × Fin 2)⦄, rel R q x y →
    FreeAlgebra.lift R f x = FreeAlgebra.lift R f y)

/-- The lift of an assignment composed with the quotient map is the map of the free algebra. -/
theorem lift_mk (x : FreeAlgebra R (Fin 2 × Fin 2)) :
    lift f hf (mk R q x) = FreeAlgebra.lift R f x :=
  RingQuot.liftAlgHom_mkAlgHom_apply _ _ _ _

/-- The lift of an assignment sends the entry `(i, j)` of the quantum matrix to its value. -/
@[simp]
theorem lift_gen (i j : Fin 2) : lift f hf (gen i j) = f (i, j) := by
  rw [gen, lift_mk, FreeAlgebra.lift_ι_apply]

@[simp]
theorem lift_a : lift f hf a = f (0, 0) := lift_gen f hf 0 0

@[simp]
theorem lift_b : lift f hf b = f (0, 1) := lift_gen f hf 0 1

@[simp]
theorem lift_c : lift f hf c = f (1, 0) := lift_gen f hf 1 0

@[simp]
theorem lift_d : lift f hf d = f (1, 1) := lift_gen f hf 1 1

end lift

section ext

variable {B : Type*} [Semiring B] [Algebra R B]

/-- Two algebra maps out of `O_q(SL(2))` that agree on the four generators are equal. -/
theorem algHom_ext {f g : Presented R q →ₐ[R] B} (ha : f a = g a) (hb : f b = g b) (hc : f c = g c)
    (hd : f d = g d) : f = g := by
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext ⟨i, j⟩
  fin_cases i <;> fin_cases j
  · exact ha
  · exact hb
  · exact hc
  · exact hd

/-- Induction principle for `O_q(SL(2))`: a property that holds for scalars and the four
generators and is preserved by sums and products holds for every element. -/
theorem induction_on {P : Presented R q → Prop} (x : Presented R q)
    (algebraMap : ∀ r : R, P (algebraMap R (Presented R q) r)) (a : P a) (b : P b) (c : P c)
    (d : P d) (add : ∀ x y, P x → P y → P (x + y)) (mul : ∀ x y, P x → P y → P (x * y)) :
    P x := by
  obtain ⟨y, rfl⟩ := mk_surjective x
  induction y using FreeAlgebra.induction with
  | grade0 r => simpa using algebraMap r
  | grade1 p =>
    obtain ⟨i, j⟩ := p
    fin_cases i <;> fin_cases j
    · exact a
    · exact b
    · exact c
    · exact d
  | add x y hx hy => rw [map_add]; exact add _ _ hx hy
  | mul x y hx hy => rw [map_mul]; exact mul _ _ hx hy

end ext

/-- In `O_q(SL(2))`, `a d = 1 + q⁻¹ c b`. -/
theorem a_mul_d : (a * d : Presented R q) = 1 + q⁻¹ • (c * b) := by
  rw [← b_mul_c, ← a_mul_d_sub (q := q)]; abel

/-- In `O_q(SL(2))`, `d a = 1 + q c b`. -/
theorem d_mul_a : (d * a : Presented R q) = 1 + q • (c * b) := by
  rw [← d_mul_a_sub (q := q)]; abel


/-- The entries of the product of two commuting quantum matrices satisfy `c a = q a c`. -/
theorem comul_rel_ca :
    ((c ⊗ₜ[R] a + d ⊗ₜ[R] c) * (a ⊗ₜ[R] a + b ⊗ₜ[R] c) : Presented R q ⊗[R] Presented R q) =
      q • ((a ⊗ₜ[R] a + b ⊗ₜ[R] c) * (c ⊗ₜ[R] a + d ⊗ₜ[R] c)) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, c_mul_a, d_mul_b, b_mul_c,
    a_mul_d, d_mul_a, Units.smul_def, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_smul, Units.mul_inv, one_smul]
  abel

/-- The entries of the product of two commuting quantum matrices satisfy `d b = q b d`. -/
theorem comul_rel_db :
    ((c ⊗ₜ[R] b + d ⊗ₜ[R] d) * (a ⊗ₜ[R] b + b ⊗ₜ[R] d) : Presented R q ⊗[R] Presented R q) =
      q • ((a ⊗ₜ[R] b + b ⊗ₜ[R] d) * (c ⊗ₜ[R] b + d ⊗ₜ[R] d)) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, c_mul_a, d_mul_b, b_mul_c,
    a_mul_d, d_mul_a, Units.smul_def, TensorProduct.add_tmul, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_smul, Units.mul_inv, one_smul]
  abel

/-- The entries of the product of two commuting quantum matrices satisfy `b a = q a b`. -/
theorem comul_rel_ba :
    ((a ⊗ₜ[R] b + b ⊗ₜ[R] d) * (a ⊗ₜ[R] a + b ⊗ₜ[R] c) : Presented R q ⊗[R] Presented R q) =
      q • ((a ⊗ₜ[R] a + b ⊗ₜ[R] c) * (a ⊗ₜ[R] b + b ⊗ₜ[R] d)) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, b_mul_a, d_mul_c, b_mul_c,
    a_mul_d, d_mul_a, Units.smul_def, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_smul, Units.mul_inv, one_smul]
  abel

/-- The entries of the product of two commuting quantum matrices satisfy `d c = q c d`. -/
theorem comul_rel_dc :
    ((c ⊗ₜ[R] b + d ⊗ₜ[R] d) * (c ⊗ₜ[R] a + d ⊗ₜ[R] c) : Presented R q ⊗[R] Presented R q) =
      q • ((c ⊗ₜ[R] a + d ⊗ₜ[R] c) * (c ⊗ₜ[R] b + d ⊗ₜ[R] d)) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, b_mul_a, d_mul_c, b_mul_c,
    a_mul_d, d_mul_a, Units.smul_def, TensorProduct.tmul_add, ← TensorProduct.smul_tmul',
    TensorProduct.tmul_smul, smul_add, smul_smul, Units.mul_inv, one_smul]
  abel

/-- The entries of the product of two commuting quantum matrices satisfy `b c = c b`. -/
theorem comul_rel_bc :
    ((a ⊗ₜ[R] b + b ⊗ₜ[R] d) * (c ⊗ₜ[R] a + d ⊗ₜ[R] c) : Presented R q ⊗[R] Presented R q) =
      (c ⊗ₜ[R] a + d ⊗ₜ[R] c) * (a ⊗ₜ[R] b + b ⊗ₜ[R] d) := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, c_mul_a, d_mul_b, b_mul_a,
    d_mul_c, b_mul_c, a_mul_d, d_mul_a, Units.smul_def, TensorProduct.tmul_add,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul]
  abel

/-- The entries of the product of two commuting quantum matrices satisfy `a d - q⁻¹ b c = 1`. -/
theorem comul_rel_ad :
    ((a ⊗ₜ[R] a + b ⊗ₜ[R] c) * (c ⊗ₜ[R] b + d ⊗ₜ[R] d) -
      q⁻¹ • ((a ⊗ₜ[R] b + b ⊗ₜ[R] d) * (c ⊗ₜ[R] a + d ⊗ₜ[R] c)) :
      Presented R q ⊗[R] Presented R q) = 1 := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, b_mul_a, d_mul_c, b_mul_c,
    a_mul_d, d_mul_a, Units.smul_def, TensorProduct.tmul_add, TensorProduct.add_tmul,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul, Units.inv_mul,
    one_smul, Algebra.TensorProduct.one_def]
  abel

/-- The entries of the product of two commuting quantum matrices satisfy `d a - q c b = 1`. -/
theorem comul_rel_da :
    ((c ⊗ₜ[R] b + d ⊗ₜ[R] d) * (a ⊗ₜ[R] a + b ⊗ₜ[R] c) -
      q • ((c ⊗ₜ[R] a + d ⊗ₜ[R] c) * (a ⊗ₜ[R] b + b ⊗ₜ[R] d)) :
      Presented R q ⊗[R] Presented R q) = 1 := by
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, c_mul_a, d_mul_b, b_mul_a,
    d_mul_c, b_mul_c, a_mul_d, d_mul_a, Units.smul_def, TensorProduct.tmul_add,
    TensorProduct.add_tmul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add,
    smul_smul, Units.mul_inv, one_smul, Algebra.TensorProduct.one_def]
  abel

/-- The images of the generators under the antipode satisfy `c a = q a c` in the opposite
algebra. -/
theorem antipode_rel_ca :
    (op (-(q⁻¹ • c)) * op d : (Presented R q)ᵐᵒᵖ) = q • (op d * op (-(q⁻¹ • c))) := by
  simp only [← op_mul, ← op_smul, d_mul_c, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    smul_neg, smul_smul, mul_inv_cancel, inv_mul_cancel, one_smul]

/-- The images of the generators under the antipode satisfy `d b = q b d` in the opposite
algebra. -/
theorem antipode_rel_db :
    (op a * op (-(q • b)) : (Presented R q)ᵐᵒᵖ) = q • (op (-(q • b)) * op a) := by
  simp only [← op_mul, ← op_smul, b_mul_a, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    smul_neg, smul_smul]

/-- The images of the generators under the antipode satisfy `b a = q a b` in the opposite
algebra. -/
theorem antipode_rel_ba :
    (op (-(q • b)) * op d : (Presented R q)ᵐᵒᵖ) = q • (op d * op (-(q • b))) := by
  simp only [← op_mul, ← op_smul, d_mul_b, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    smul_neg, smul_smul]

/-- The images of the generators under the antipode satisfy `d c = q c d` in the opposite
algebra. -/
theorem antipode_rel_dc :
    (op a * op (-(q⁻¹ • c)) : (Presented R q)ᵐᵒᵖ) = q • (op (-(q⁻¹ • c)) * op a) := by
  simp only [← op_mul, ← op_smul, c_mul_a, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc,
    smul_neg, smul_smul, mul_inv_cancel, inv_mul_cancel, one_smul]

/-- The images of the generators under the antipode satisfy `b c = c b` in the opposite
algebra. -/
theorem antipode_rel_bc :
    (op (-(q • b)) * op (-(q⁻¹ • c)) : (Presented R q)ᵐᵒᵖ) = op (-(q⁻¹ • c)) * op (-(q • b)) := by
  simp only [← op_mul, b_mul_c, mul_neg, neg_mul, mul_smul_comm, smul_mul_assoc, smul_neg,
    smul_smul, mul_inv_cancel, inv_mul_cancel, one_smul, neg_neg]

/-- The images of the generators under the antipode satisfy `a d - q⁻¹ b c = 1` in the opposite
algebra. -/
theorem antipode_rel_ad :
    (op d * op a - q⁻¹ • (op (-(q • b)) * op (-(q⁻¹ • c))) : (Presented R q)ᵐᵒᵖ) = 1 := by
  simp only [← op_mul, ← op_smul, ← op_sub, a_mul_d, mul_neg, neg_mul, mul_smul_comm,
    smul_mul_assoc, smul_neg, smul_smul, mul_inv_cancel, one_smul, neg_neg, add_sub_cancel_right,
    op_one]

/-- The images of the generators under the antipode satisfy `d a - q c b = 1` in the opposite
algebra. -/
theorem antipode_rel_da :
    (op a * op d - q • (op (-(q⁻¹ • c)) * op (-(q • b))) : (Presented R q)ᵐᵒᵖ) = 1 := by
  simp only [← op_mul, ← op_smul, ← op_sub, b_mul_c, d_mul_a, mul_neg, neg_mul, mul_smul_comm,
    smul_mul_assoc, smul_neg, smul_smul, inv_mul_cancel, one_smul, neg_neg, add_sub_cancel_right,
    op_one]

/-- The identity matrix satisfies the defining relations: the algebra map of the free algebra
that sends the generators `(0, 0)` and `(1, 1)` to `1` and the other two to `0` identifies
related elements. -/
theorem counit_rel ⦃x y : FreeAlgebra R (Fin 2 × Fin 2)⦄ (h : rel R q x y) :
    FreeAlgebra.lift R (liftFun (1 : R) 0 0 1) x = FreeAlgebra.lift R (liftFun (1 : R) 0 0 1) y :=
  lift_rel 1 0 0 1 (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) (by simp) h

/-- The comultiplication of the algebra: the algebra map `Δ` to the tensor square with
`Δ a = a ⊗ a + b ⊗ c`, `Δ b = a ⊗ b + b ⊗ d`, `Δ c = c ⊗ a + d ⊗ c` and `Δ d = c ⊗ b + d ⊗ d`,
that is, the matrix of generators goes to the product of two copies of itself, the left factors
of the entries in the first tensor factor. -/
noncomputable def comul : Presented R q →ₐ[R] Presented R q ⊗[R] Presented R q :=
  lift (liftFun (a ⊗ₜ a + b ⊗ₜ c) (a ⊗ₜ b + b ⊗ₜ d) (c ⊗ₜ a + d ⊗ₜ c) (c ⊗ₜ b + d ⊗ₜ d))
    (lift_rel _ _ _ _ comul_rel_ca comul_rel_db comul_rel_ba comul_rel_dc comul_rel_bc
      comul_rel_ad comul_rel_da)

/-- The counit of the algebra: the algebra map `ε` to the ground ring with `ε a = ε d = 1` and
`ε b = ε c = 0`, the evaluation at the identity matrix. -/
def counit : Presented R q →ₐ[R] R :=
  lift (liftFun 1 0 0 1) counit_rel

/-- The antipode of the algebra, as an algebra map `S` to the opposite algebra (so it reverses
products): `S a = d`, `S b = -q b`, `S c = -q⁻¹ c` and `S d = a`. -/
def antipode : Presented R q →ₐ[R] (Presented R q)ᵐᵒᵖ :=
  lift (liftFun (op d) (op (-(q • b))) (op (-(q⁻¹ • c))) (op a))
    (lift_rel _ _ _ _ antipode_rel_ca antipode_rel_db antipode_rel_ba antipode_rel_dc
      antipode_rel_bc antipode_rel_ad antipode_rel_da)

/-- The comultiplication of `a`. -/
@[simp]
theorem comul_a : comul (a : Presented R q) = a ⊗ₜ a + b ⊗ₜ c := lift_a ..

/-- The comultiplication of `b`. -/
@[simp]
theorem comul_b : comul (b : Presented R q) = a ⊗ₜ b + b ⊗ₜ d := lift_b ..

/-- The comultiplication of `c`. -/
@[simp]
theorem comul_c : comul (c : Presented R q) = c ⊗ₜ a + d ⊗ₜ c := lift_c ..

/-- The comultiplication of `d`. -/
@[simp]
theorem comul_d : comul (d : Presented R q) = c ⊗ₜ b + d ⊗ₜ d := lift_d ..

/-- The counit of `a`. -/
@[simp]
theorem counit_a : counit (a : Presented R q) = 1 := lift_a ..

/-- The counit of `b`. -/
@[simp]
theorem counit_b : counit (b : Presented R q) = 0 := lift_b ..

/-- The counit of `c`. -/
@[simp]
theorem counit_c : counit (c : Presented R q) = 0 := lift_c ..

/-- The counit of `d`. -/
@[simp]
theorem counit_d : counit (d : Presented R q) = 1 := lift_d ..

/-- The antipode of `a`. -/
@[simp]
theorem antipode_a : antipode (a : Presented R q) = op d := lift_a ..

/-- The antipode of `b`. -/
@[simp]
theorem antipode_b : antipode (b : Presented R q) = op (-(q • b)) := lift_b ..

/-- The antipode of `c`. -/
@[simp]
theorem antipode_c : antipode (c : Presented R q) = op (-(q⁻¹ • c)) := lift_c ..

/-- The antipode of `d`. -/
@[simp]
theorem antipode_d : antipode (d : Presented R q) = op a := lift_d ..

/-- The comultiplication of `O_q(SL(2))` is coassociative. -/
theorem comul_coassoc :
    (Algebra.TensorProduct.assoc R R R (Presented R q) (Presented R q)
        (Presented R q)).toAlgHom.comp
      ((Algebra.TensorProduct.map comul (.id R (Presented R q))).comp comul) =
      (Algebra.TensorProduct.map (.id R (Presented R q)) comul).comp comul := by
  apply algHom_ext <;>
  simp [TensorProduct.add_tmul, TensorProduct.tmul_add] <;> abel

/-- The counit of `O_q(SL(2))` is a left counit for the comultiplication. -/
theorem counit_rTensor :
    (Algebra.TensorProduct.map counit (.id R (Presented R q))).comp comul =
      (Algebra.TensorProduct.lid R (Presented R q)).symm := by
  apply algHom_ext <;> simp

/-- The counit of `O_q(SL(2))` is a right counit for the comultiplication. -/
theorem counit_lTensor :
    (Algebra.TensorProduct.map (.id R (Presented R q)) counit).comp comul =
      (Algebra.TensorProduct.rid R R (Presented R q)).symm := by
  apply algHom_ext <;> simp

/-- The antipode of `O_q(SL(2))` satisfies `∑ S x₁ * x₂ = ε x`. -/
theorem mul_antipode_rTensor_comul (x : Presented R q) :
    LinearMap.mul' R (Presented R q) ((unopLinearMap antipode).rTensor (Presented R q) (comul x)) =
      algebraMap R (Presented R q) (counit x) := by
  induction x using induction_on with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  | a => simp [d_mul_a, smul_mul_assoc, b_mul_c]
  | b => simp [d_mul_b, smul_mul_assoc]
  | c => simp [smul_mul_assoc, c_mul_a, smul_smul]
  | d => simp [a_mul_d, smul_mul_assoc]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact mul_rTensor_comul_mul comul counit antipode hx hy

/-- The antipode of `O_q(SL(2))` satisfies `∑ x₁ * S x₂ = ε x`. -/
theorem mul_antipode_lTensor_comul (x : Presented R q) :
    LinearMap.mul' R (Presented R q) ((unopLinearMap antipode).lTensor (Presented R q) (comul x)) =
      algebraMap R (Presented R q) (counit x) := by
  induction x using induction_on with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one, Algebra.TensorProduct.one_def]
  | a => simp [a_mul_d, mul_smul_comm, b_mul_c]
  | b => simp [mul_smul_comm, b_mul_a]
  | c => simp [mul_smul_comm, d_mul_c, smul_smul]
  | d => simp [d_mul_a, mul_smul_comm]
  | add x y hx hy => simp only [map_add, hx, hy]
  | mul x y hx hy => exact mul_lTensor_comul_mul comul counit antipode hx hy

noncomputable instance instBialgebra : Bialgebra R (Presented R q) :=
  Bialgebra.ofAlgHom comul counit comul_coassoc counit_rTensor counit_lTensor

noncomputable instance instHopfAlgebra : HopfAlgebra R (Presented R q) where
  antipode := unopLinearMap antipode
  mul_antipode_rTensor_comul := LinearMap.ext mul_antipode_rTensor_comul
  mul_antipode_lTensor_comul := LinearMap.ext mul_antipode_lTensor_comul

end Presented

/-- The algebra `Presented R q` with its ring structure and with its Hopf algebra structure over
`R`: the comultiplication `Presented.comul`, the counit `Presented.counit` and the antipode
`Presented.antipode`. -/
@[reducible]
noncomputable def bundle : (A : Type _) × (_ : Ring A) × HopfAlgebra R A :=
  ⟨Presented R q, Presented.instRing, Presented.instHopfAlgebra⟩

end OqSL2

/-- The quantum coordinate ring `O_q(SL(2))` over a commutative ring `R`, at a unit `q` of `R`:
the Hopf algebra over `R` generated as an algebra by `a`, `b`, `c`, `d` with relations
`c a = q a c`, `d b = q b d`, `b a = q a b`, `d c = q c d`, `b c = c b`, `a d - q⁻¹ b c = 1` and
`d a - q c b = 1`, with the comultiplication `Δ a = a ⊗ a + b ⊗ c`, `Δ b = a ⊗ b + b ⊗ d`,
`Δ c = c ⊗ a + d ⊗ c`, `Δ d = c ⊗ b + d ⊗ d`, the counit `ε a = ε d = 1`, `ε b = ε c = 0` and
the antipode `S`, which reverses products, with `S a = d`, `S b = -q b`, `S c = -q⁻¹ c`,
`S d = a`.

See more: costantino-le-stated-skein p.24
Convention: the parameter is the scalar in `b a = q a b`, so the source's `O_{q²}(SL(2))` is `OqSL2 R (q ^ 2)`, with `S b = -q² b` and `S c = -q⁻² c`. -/
def OqSL2 : Type _ := (OqSL2.bundle R q).1

namespace OqSL2

variable {R q}

instance instRing : Ring (OqSL2 R q) :=
  inferInstanceAs (Ring (bundle R q).1)

instance instAlgebra : Algebra R (OqSL2 R q) :=
  inferInstanceAs (Algebra R (bundle R q).1)

noncomputable instance instBialgebra : Bialgebra R (OqSL2 R q) :=
  inferInstanceAs (Bialgebra R (bundle R q).1)

noncomputable instance instHopfAlgebra : HopfAlgebra R (OqSL2 R q) :=
  (bundle R q).2.2

/-- The ring structure of `O_q(SL(2))` is the one packed in `OqSL2.bundle`. -/
theorem instRing_eq : (instRing : Ring (OqSL2 R q)) = (bundle R q).2.1 :=
  rfl

/-- The bialgebra structure of `O_q(SL(2))` is the one under its Hopf algebra structure. -/
theorem instBialgebra_eq :
    (instBialgebra : Bialgebra R (OqSL2 R q)) = instHopfAlgebra.toBialgebra :=
  rfl

/-- The entry in row `i` and column `j` of the quantum matrix: the class in `O_q(SL(2))` of the
free generator `(i, j)`. -/
def gen (i j : Fin 2) : OqSL2 R q := Presented.gen i j

/-- The generator `a` of `O_q(SL(2))`, the upper left entry of the quantum matrix.

See more: costantino-le-stated-skein p.24 -/
def a : OqSL2 R q := gen 0 0

/-- The generator `b` of `O_q(SL(2))`, the upper right entry of the quantum matrix.

See more: costantino-le-stated-skein p.24 -/
def b : OqSL2 R q := gen 0 1

/-- The generator `c` of `O_q(SL(2))`, the lower left entry of the quantum matrix.

See more: costantino-le-stated-skein p.24 -/
def c : OqSL2 R q := gen 1 0

/-- The generator `d` of `O_q(SL(2))`, the lower right entry of the quantum matrix.

See more: costantino-le-stated-skein p.24 -/
def d : OqSL2 R q := gen 1 1

variable (R q) in
/-- Kashiwara's canonical basis of `O_q(SL(2))`, as a set of elements: the monomials
`c ^ l a ^ m b ^ n` for natural numbers `l`, `m`, `n`, together with the monomials
`c ^ l d ^ m b ^ n` for natural numbers `l`, `n` and `m ≥ 1`.

See more: costantino-le-stated-skein p.28 -/
def kashiwaraBasis : Set (OqSL2 R q) :=
  {x | ∃ l m n : ℕ, x = c ^ l * a ^ m * b ^ n} ∪
    {x | ∃ l m n : ℕ, 1 ≤ m ∧ x = c ^ l * d ^ m * b ^ n}

end OqSL2

end QuantumGroup
