/-
The localized `q`-Weyl algebra.
-/
import Mathlib.Algebra.FreeAlgebra
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.RingQuot
import Mathlib.RingTheory.Localization.FractionRing

/-!
# The localized `q`-Weyl algebra

Let `K = ℚ(q, Q₁, …, Q_r)` be the field of rational functions over `ℚ` in `r + 1` indeterminates.
The localized `q`-Weyl algebra `B_r` is the ring generated over `K` by symbols `E₁, …, E_r`
subject to the relations `E_i E_j = E_j E_i`, `E_i q = q E_i` and
`E_i Q_j = q ^ δ_ij Q_j E_i`.  It contains `K`, which is not central in it when `r ≥ 1`.

## Main definitions

* `QHolonomic.LocalizedQWeylAlgebra r`: the ring `B_r`.
* `QHolonomic.LocalizedQWeylAlgebra.ofField`: the inclusion of `K` in `B_r`.
* `QHolonomic.LocalizedQWeylAlgebra.E`: the generators `E_i`.
* `QHolonomic.LocalizedQWeylAlgebra.lift`: the universal property of `B_r`.
-/

namespace QHolonomic

namespace LocalizedQWeylAlgebra

/-- The field `ℚ(q, Q₁, …, Q_r)` of rational functions over `ℚ` in `r + 1` indeterminates: the
indeterminate with index `none` is `q`, the one with index `some i` is `Q i`. -/
abbrev RatField (r : ℕ) : Type :=
  FractionRing (MvPolynomial (Option (Fin r)) ℚ)

/-- The indeterminate `q`, as an element of the field of rational functions. -/
noncomputable def q (r : ℕ) : RatField r :=
  algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) (MvPolynomial.X none)

/-- The indeterminate `Q i`, as an element of the field of rational functions. -/
noncomputable def Q {r : ℕ} (i : Fin r) : RatField r :=
  algebraMap (MvPolynomial (Option (Fin r)) ℚ) (RatField r) (MvPolynomial.X (some i))

/-- The defining relations of the localized `q`-Weyl algebra, on the free `ℚ`-algebra on a letter
`Sum.inl a` for each rational function `a` and a letter `Sum.inr i` for each symbol `E i`.  The
first three make the letters of the rational functions add and multiply as the rational functions
do, so that the quotient is the free ring over the field on the symbols `E i`; the last three are
the relations `E i * E j = E j * E i`, `E i * q = q * E i` and
`E i * Q j = q ^ δ i j * Q j * E i`. -/
def Rel (r : ℕ) (x y : FreeAlgebra ℚ (RatField r ⊕ Fin r)) : Prop :=
  (x = FreeAlgebra.ι ℚ (Sum.inl 1) ∧ y = 1) ∨
  (∃ a b : RatField r, x = FreeAlgebra.ι ℚ (Sum.inl (a + b)) ∧
      y = FreeAlgebra.ι ℚ (Sum.inl a) + FreeAlgebra.ι ℚ (Sum.inl b)) ∨
  (∃ a b : RatField r, x = FreeAlgebra.ι ℚ (Sum.inl (a * b)) ∧
      y = FreeAlgebra.ι ℚ (Sum.inl a) * FreeAlgebra.ι ℚ (Sum.inl b)) ∨
  (∃ i j : Fin r, x = FreeAlgebra.ι ℚ (Sum.inr i) * FreeAlgebra.ι ℚ (Sum.inr j) ∧
      y = FreeAlgebra.ι ℚ (Sum.inr j) * FreeAlgebra.ι ℚ (Sum.inr i)) ∨
  (∃ i : Fin r, x = FreeAlgebra.ι ℚ (Sum.inr i) * FreeAlgebra.ι ℚ (Sum.inl (q r)) ∧
      y = FreeAlgebra.ι ℚ (Sum.inl (q r)) * FreeAlgebra.ι ℚ (Sum.inr i)) ∨
  (∃ i j : Fin r, x = FreeAlgebra.ι ℚ (Sum.inr i) * FreeAlgebra.ι ℚ (Sum.inl (Q j)) ∧
      y = FreeAlgebra.ι ℚ (Sum.inl (q r)) ^ (if i = j then 1 else 0) *
        FreeAlgebra.ι ℚ (Sum.inl (Q j)) * FreeAlgebra.ι ℚ (Sum.inr i))

end LocalizedQWeylAlgebra

/-- The localized `q`-Weyl algebra `B_r`: the ring generated over the field
`K = ℚ(q, Q₁, …, Q_r)` of rational functions by symbols `E₁, …, E_r`, subject to the relations
`E i * E j = E j * E i`, `E i * q = q * E i` and `E i * Q j = q ^ δ i j * Q j * E i`, where
`δ i j` is `1` for `i = j` and `0` otherwise.  The field `K` is a subring of `B_r`, by
`QHolonomic.LocalizedQWeylAlgebra.ofField`, and for `r ≥ 1` it is not central.

See more: garoufalidis-le-q-holonomic p.18
See more: garoufalidis-le-q-holonomic p.6
See more: garoufalidis-le-q-holonomic p.18
Convention: the ring is presented as a `ℚ`-algebra on the letters `E i` and one letter for each element of `K`, the letters of `K` being added and multiplied as in `K`; for `r = 0` it is the field `ℚ(q)`. -/
def LocalizedQWeylAlgebra (r : ℕ) : Type :=
  RingQuot (LocalizedQWeylAlgebra.Rel r)
deriving Ring, Algebra ℚ

namespace LocalizedQWeylAlgebra

variable {r : ℕ}

/-- The inclusion of the field of rational functions in the localized `q`-Weyl algebra. -/
noncomputable def ofField : RatField r →+* LocalizedQWeylAlgebra r where
  toFun a := RingQuot.mkAlgHom ℚ (Rel r) (FreeAlgebra.ι ℚ (Sum.inl a))
  map_one' := (RingQuot.mkAlgHom_rel ℚ (s := Rel r) (Or.inl ⟨rfl, rfl⟩)).trans (map_one _)
  map_mul' a b :=
    (RingQuot.mkAlgHom_rel ℚ (s := Rel r)
      (Or.inr (Or.inr (Or.inl ⟨a, b, rfl, rfl⟩)))).trans (map_mul _ _ _)
  map_zero' := by
    have h := (RingQuot.mkAlgHom_rel ℚ (s := Rel r)
      (Or.inr (Or.inl ⟨(0 : RatField r), 0, rfl, rfl⟩))).trans (map_add _ _ _)
    rw [add_zero] at h
    exact left_eq_add.1 h
  map_add' a b :=
    (RingQuot.mkAlgHom_rel ℚ (s := Rel r)
      (Or.inr (Or.inl ⟨a, b, rfl, rfl⟩))).trans (map_add _ _ _)

/-- The generator `E i` of the localized `q`-Weyl algebra. -/
noncomputable def E (i : Fin r) : LocalizedQWeylAlgebra r :=
  RingQuot.mkAlgHom ℚ (Rel r) (FreeAlgebra.ι ℚ (Sum.inr i))

variable {B : Type*} [Ring B] [Algebra ℚ B]

/-- The universal property of the localized `q`-Weyl algebra: a ring homomorphism `f` from the
field of rational functions to a ring `B` and elements `e i` of `B` such that the two sides of
every defining relation take the same value, the letter of `a` being sent to `f a` and the
letter of `E i` to `e i`, give a homomorphism from `B_r` to `B` that restricts to `f` on the
field and sends `E i` to `e i`. -/
noncomputable def lift (f : RatField r →+* B) (e : Fin r → B)
    (h : ∀ ⦃x y : FreeAlgebra ℚ (RatField r ⊕ Fin r)⦄, Rel r x y →
      FreeAlgebra.lift ℚ (Sum.elim f e) x = FreeAlgebra.lift ℚ (Sum.elim f e) y) :
    LocalizedQWeylAlgebra r →ₐ[ℚ] B :=
  RingQuot.liftAlgHom ℚ ⟨FreeAlgebra.lift ℚ (Sum.elim f e), h⟩

/-- The homomorphism `lift f e h` restricts to `f` on the field of rational functions. -/
theorem lift_ofField (f : RatField r →+* B) (e : Fin r → B)
    (h : ∀ ⦃x y : FreeAlgebra ℚ (RatField r ⊕ Fin r)⦄, Rel r x y →
      FreeAlgebra.lift ℚ (Sum.elim f e) x = FreeAlgebra.lift ℚ (Sum.elim f e) y)
    (a : RatField r) : lift f e h (ofField a) = f a :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- The homomorphism `lift f e h` sends the generator `E i` to `e i`. -/
theorem lift_E (f : RatField r →+* B) (e : Fin r → B)
    (h : ∀ ⦃x y : FreeAlgebra ℚ (RatField r ⊕ Fin r)⦄, Rel r x y →
      FreeAlgebra.lift ℚ (Sum.elim f e) x = FreeAlgebra.lift ℚ (Sum.elim f e) y)
    (i : Fin r) : lift f e h (E i) = e i :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℚ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

end LocalizedQWeylAlgebra

end QHolonomic
