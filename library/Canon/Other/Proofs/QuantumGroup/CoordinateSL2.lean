import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# The quantum coordinate algebra of SL(2)

For a commutative ring `R` with a unit `q`, the algebra `O_q(SL(2))` on generators `a`, `b`, `c`,
`d`, with its comultiplication, counit, and Kashiwara's canonical basis.
-/

noncomputable section

open TensorProduct

namespace Canon

variable {R : Type*} [CommRing R]

namespace CoordinateSL2

/-- The four matrix entries used as generators, as positions (row, column) in a `2 × 2` matrix. -/
abbrev Entry : Type := Fin 2 × Fin 2

/-- The entry in the first row and first column. -/
@[match_pattern] abbrev Entry.a : Entry := (0, 0)

/-- The entry in the first row and second column. -/
@[match_pattern] abbrev Entry.b : Entry := (0, 1)

/-- The entry in the second row and first column. -/
@[match_pattern] abbrev Entry.c : Entry := (1, 0)

/-- The entry in the second row and second column. -/
@[match_pattern] abbrev Entry.d : Entry := (1, 1)

lemma Entry.eq_or (x : Entry) : x = .a ∨ x = .b ∨ x = .c ∨ x = .d := by
  revert x
  decide

/-- The defining relations of the quantum coordinate algebra, read at four elements of an algebra:
the seven pairs of a left and a right side. -/
def Rel {A : Type*} [Ring A] [Algebra R A] (q : Rˣ) (a b c d x y : A) : Prop :=
    x = c * a ∧ y = (q : R) • (a * c) ∨
    x = d * b ∧ y = (q : R) • (b * d) ∨
    x = b * a ∧ y = (q : R) • (a * b) ∨
    x = d * c ∧ y = (q : R) • (c * d) ∨
    x = c * b ∧ y = b * c ∨
    x = a * d ∧ y = 1 + ((q⁻¹ : Rˣ) : R) • (b * c) ∨
    x = d * a ∧ y = 1 + (q : R) • (b * c)

section Rel

variable {A : Type*} [Ring A] [Algebra R A] {q : Rˣ} {a b c d : A}

lemma Rel.c_a : Rel q a b c d (c * a) ((q : R) • (a * c)) :=
  .inl ⟨rfl, rfl⟩

lemma Rel.d_b : Rel q a b c d (d * b) ((q : R) • (b * d)) :=
  .inr (.inl ⟨rfl, rfl⟩)

lemma Rel.b_a : Rel q a b c d (b * a) ((q : R) • (a * b)) :=
  .inr (.inr (.inl ⟨rfl, rfl⟩))

lemma Rel.d_c : Rel q a b c d (d * c) ((q : R) • (c * d)) :=
  .inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))

lemma Rel.c_b : Rel q a b c d (c * b) (b * c) :=
  .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩))))

lemma Rel.a_d : Rel q a b c d (a * d) (1 + ((q⁻¹ : Rˣ) : R) • (b * c)) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl⟩)))))

lemma Rel.d_a : Rel q a b c d (d * a) (1 + (q : R) • (b * c)) :=
  .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl⟩)))))

end Rel

/-- The relations on the free generators. -/
def freeRel (q : Rˣ) : FreeAlgebra R Entry → FreeAlgebra R Entry → Prop :=
  Rel q (FreeAlgebra.ι R .a) (FreeAlgebra.ι R .b) (FreeAlgebra.ι R .c) (FreeAlgebra.ι R .d)

end CoordinateSL2

/-- The quantum coordinate algebra `O_q(SL(2))` on the four matrix entries, subject to `Rel`:
neighbouring entries in a row or column commute up to the factor `q`, the off-diagonal ones
commute, and both forms of the quantum determinant are one.


-/
def CoordinateSL2 (q : Rˣ) : Type _ := RingQuot (CoordinateSL2.freeRel q)

namespace CoordinateSL2

variable {q : Rˣ}

instance : Ring (CoordinateSL2 q) := inferInstanceAs (Ring (RingQuot (freeRel q)))

instance : Algebra R (CoordinateSL2 q) := inferInstanceAs (Algebra R (RingQuot (freeRel q)))

variable (q) in
/-- The quotient map from the free algebra. -/
def mk : FreeAlgebra R Entry →ₐ[R] CoordinateSL2 q := RingQuot.mkAlgHom R (freeRel q)

/-- The generator in the given position. -/
def gen (x : Entry) : CoordinateSL2 q := mk q (FreeAlgebra.ι R x)

/-- The generators satisfy the relations. -/
lemma eq_of_rel {x y : CoordinateSL2 q}
    (h : Rel q (gen .a : CoordinateSL2 q) (gen .b) (gen .c) (gen .d) x y) : x = y := by
  rcases h with ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  all_goals simp only [gen, ← map_mul, ← map_smul, ← map_one (mk q), ← map_add]
  all_goals exact RingQuot.mkAlgHom_rel R (by simp [freeRel, Rel])

section lift

variable {A : Type*} [Ring A] [Algebra R A] (a b c d : A)
  (h : ∀ ⦃x y⦄, Rel q a b c d x y → x = y)

/-- The value at each generator. -/
def values : Entry → A
  | .a => a
  | .b => b
  | .c => c
  | .d => d

/-- Four elements satisfying the relations give a homomorphism. -/
def lift : CoordinateSL2 q →ₐ[R] A :=
  RingQuot.liftAlgHom R ⟨FreeAlgebra.lift R (values a b c d), fun x y hxy => by
    rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [map_mul, map_smul, map_add, map_one, FreeAlgebra.lift_ι_apply] <;>
      exact h (by simp [Rel, values])⟩

@[simp] lemma lift_gen (x : Entry) : lift a b c d h (gen x) = values a b c d x :=
  (RingQuot.liftAlgHom_mkAlgHom_apply R _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end lift

lemma algHom_ext {A : Type*} [Semiring A] [Algebra R A] {f g : CoordinateSL2 q →ₐ[R] A}
    (h : ∀ x, f (gen x) = g (gen x)) : f = g :=
  RingQuot.ringQuot_ext' R f g (FreeAlgebra.hom_ext (funext h))

private lemma comul_rel ⦃x y : CoordinateSL2 q ⊗[R] CoordinateSL2 q⦄
    (h : Rel q ((gen .a : CoordinateSL2 q) ⊗ₜ[R] (gen .a : CoordinateSL2 q) + gen .b ⊗ₜ gen .c)
      (gen .a ⊗ₜ gen .b + gen .b ⊗ₜ gen .d) (gen .c ⊗ₜ gen .a + gen .d ⊗ₜ gen .c)
      (gen .c ⊗ₜ gen .b + gen .d ⊗ₜ gen .d) x y) : x = y := by
  have ca := eq_of_rel (q := q) .c_a
  have db := eq_of_rel (q := q) .d_b
  have ba := eq_of_rel (q := q) .b_a
  have dc := eq_of_rel (q := q) .d_c
  have cb := eq_of_rel (q := q) .c_b
  have ad := eq_of_rel (q := q) .a_d
  have da := eq_of_rel (q := q) .d_a
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp only [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.one_def, add_mul,
      mul_add, ca, db, ba, dc, cb, ad, da, TensorProduct.add_tmul, TensorProduct.tmul_add,
      ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_add, smul_smul, Units.mul_inv,
      Units.inv_mul, one_smul] <;>
    match_scalars <;> ring

/-- The comultiplication of `O_q(SL(2))`, matrix multiplication on the generators.

-/
def comul : CoordinateSL2 q →ₐ[R] CoordinateSL2 q ⊗[R] CoordinateSL2 q :=
  lift _ _ _ _ comul_rel

private lemma counit_rel ⦃x y : R⦄ (h : Rel q 1 0 0 1 x y) : x = y := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
      ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp

/-- The counit of `O_q(SL(2))`, the identity matrix on the generators.

-/
def counit : CoordinateSL2 q →ₐ[R] R := lift 1 0 0 1 counit_rel

/-- Kashiwara's canonical basis of `O_q(SL(2))`, as a set: the monomials `c^l a^m b^n` and those
`c^l d^m b^n` with `m > 0`.


-/
def canonicalBasis (q : Rˣ) : Set (CoordinateSL2 q) :=
  {x | (∃ l m n : ℕ, x = gen .c ^ l * gen .a ^ m * gen .b ^ n) ∨
    ∃ l m n : ℕ, 0 < m ∧ x = gen .c ^ l * gen .d ^ m * gen .b ^ n}

end CoordinateSL2

end Canon

end
