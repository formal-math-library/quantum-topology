import Canon.Published3.Surface.ChainProduct
import Canon.Published3.Surface.LickorishTwist
import Mathlib

/-!
# Tests for the product of the chain relation

* For two, three and four elements: `(s t) ^ 6`, `(s t u) ^ 4` and `(s t u v) ^ 10`.
* The chain relations themselves, for the twists about the curves of a surface of genus one and two
  acting on its free fundamental group: the twist about the boundary is the conjugation by it.
-/

namespace Published3.ChainProductTest

variable {M : Type*} [Monoid M]

/-- One element. -/
theorem chainProduct_one (s : M) : chainProduct ![s] = s ^ 2 := by
  simp [chainProduct]

/-- Two elements. -/
theorem chainProduct_two (s t : M) : chainProduct ![s, t] = (s * t) ^ 6 := by
  simp [chainProduct]

/-- Three elements. -/
theorem chainProduct_three (s t u : M) : chainProduct ![s, t, u] = (s * t * u) ^ 4 := by
  simp [chainProduct, mul_assoc, show ¬ Even 3 by decide]

/-- Four elements. -/
theorem chainProduct_four (s t u v : M) :
    chainProduct ![s, t, u, v] = (s * t * u * v) ^ 10 := by
  simp [chainProduct, mul_assoc, show Even 4 by decide]

/-- The letter `a₀`. -/
def a : FreeGroup (Fin 2 ⊕ Fin 2) := .of (.inl 0)

/-- The letter `b₀`. -/
def b : FreeGroup (Fin 2 ⊕ Fin 2) := .of (.inr 0)

/-- The letter `a₁`. -/
def c : FreeGroup (Fin 2 ⊕ Fin 2) := .of (.inl 1)

/-- The letter `b₁`. -/
def d : FreeGroup (Fin 2 ⊕ Fin 2) := .of (.inr 1)

/-- The endomorphism with the given values at the letters `a₀`, `b₀`, `a₁`, `b₁`. -/
def word (w x y z : FreeGroup (Fin 2 ⊕ Fin 2)) : Monoid.End (FreeGroup (Fin 2 ⊕ Fin 2)) :=
  (FreeGroup.lift (Sum.elim ![w, y] ![x, z]) : FreeGroup (Fin 2 ⊕ Fin 2) →* _)

/-- The twists about the curves of a chain in the surface of genus two. -/
def twist : Fin 4 → Monoid.End (FreeGroup (Fin 2 ⊕ Fin 2)) :=
  ![lickorishTwist (.inl 0), lickorishTwist (.inr (.inl 0)), lickorishTwist (.inr (.inr 0)),
    lickorishTwist (.inr (.inl 1))]

/-- The chain relation for two curves: the twist about the boundary `[a₀, b₀]` of the first handle
is the conjugation by it on this handle. -/
theorem chain_relation_two (e : FreeGroup (Fin 2 ⊕ Fin 2)) (he : e = a * b * a⁻¹ * b⁻¹) :
    chainProduct ![twist 0, twist 1] = word (e⁻¹ * a * e) (e⁻¹ * b * e) c d := by
  have h : (twist 0 * twist 1) ^ 3 =
      word (b * a⁻¹ * b⁻¹) (b * a * b⁻¹ * a⁻¹ * b⁻¹) c d := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with y | y <;> fin_cases y <;> decide
  rw [chainProduct_two, pow_mul _ 3 2, h, he]
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rcases y with y | y <;> fin_cases y <;> decide

/-- The chain relation for three curves: the two boundary curves are `e = [a₀, b₀] a₁` and `a₁`. -/
theorem chain_relation_three (e : FreeGroup (Fin 2 ⊕ Fin 2)) (he : e = a * b * a⁻¹ * b⁻¹ * c) :
    chainProduct ![twist 0, twist 1, twist 2] =
      word (e⁻¹ * a * e) (e⁻¹ * b * e) (e⁻¹ * c * e) (d * e) * word a b c (d * c) := by
  have h1 : twist 0 * twist 1 * twist 2 =
      word (b⁻¹) (c⁻¹ * b * a * b⁻¹)
        (c⁻¹ * b * a * b⁻¹ * a⁻¹ * b⁻¹ * c * b * a * b * a⁻¹ * b⁻¹ * c)
        (d * b * a * b * a⁻¹ * b⁻¹ * c) := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with y | y <;> fin_cases y <;> decide
  have h2 : (twist 0 * twist 1 * twist 2) ^ 2 =
      word (b * a⁻¹ * b⁻¹ * c) (c⁻¹ * b * a * b⁻¹ * a⁻¹ * b⁻¹)
        (c⁻¹ * b * a * b⁻¹ * a⁻¹ * a⁻¹ * b⁻¹ * c * b * a * a * b * a⁻¹ * b⁻¹ * c)
        (d * b * a * a * b * a⁻¹ * b⁻¹ * c) := by
    rw [h1]
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with y | y <;> fin_cases y <;> decide
  rw [chainProduct_three, pow_mul _ 2 2, h2, he]
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rcases y with y | y <;> fin_cases y <;> decide

/-- The chain relation for four curves: the twist about the boundary of the surface is the
conjugation by it. -/
theorem chain_relation_four (e : FreeGroup (Fin 2 ⊕ Fin 2))
    (he : e = a * b * a⁻¹ * b⁻¹ * (c * d * c⁻¹ * d⁻¹)) :
    chainProduct ![twist 0, twist 1, twist 2, twist 3] =
      word (e⁻¹ * a * e) (e⁻¹ * b * e) (e⁻¹ * c * e) (e⁻¹ * d * e) := by
  have h1 : twist 0 * twist 1 * twist 2 * twist 3 =
      word (b⁻¹) (c⁻¹ * b * a * b⁻¹) (c⁻¹ * b * a * b⁻¹ * a⁻¹ * b⁻¹ * c * d⁻¹)
        (d * b * a * b * a⁻¹ * b⁻¹ * c) := by
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with y | y <;> fin_cases y <;> decide
  have h2 : (twist 0 * twist 1 * twist 2 * twist 3) ^ 2 =
      word (b * a⁻¹ * b⁻¹ * c) d
        (d * b * a⁻¹ * b⁻¹ * c * d⁻¹ * c⁻¹ * b * a * b⁻¹ * a⁻¹ * b⁻¹ * d⁻¹)
        (d * b * a * b⁻¹ * d⁻¹) := by
    rw [h1]
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with y | y <;> fin_cases y <;> decide
  have h5 : (twist 0 * twist 1 * twist 2 * twist 3) ^ 5 =
      word (d * b * a⁻¹ * b⁻¹ * d⁻¹) (d * b * a * b⁻¹ * a⁻¹ * b⁻¹ * d⁻¹)
        (d * b * a * b⁻¹ * a⁻¹ * c⁻¹ * d⁻¹) (d * c * d⁻¹ * c⁻¹ * d⁻¹) := by
    rw [pow_succ _ 4, pow_mul _ 2 2, h2, h1]
    refine FreeGroup.ext_hom _ _ fun y => ?_
    rcases y with y | y <;> fin_cases y <;> decide
  rw [chainProduct_four, pow_mul _ 5 2, h5, he]
  refine FreeGroup.ext_hom _ _ fun y => ?_
  rcases y with y | y <;> fin_cases y <;> decide

end Published3.ChainProductTest
