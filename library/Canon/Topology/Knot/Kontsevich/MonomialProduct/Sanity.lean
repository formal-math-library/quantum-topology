import Canon.Topology.Knot.Kontsevich.MonomialProduct
import Mathlib.Tactic.NormNum

/-!
# Tests for the product of non-associative monomials

The written form of a monomial is the list of its symbols `x`, `(` and `)`. The product of `u`
and `v` is written as `u` followed by `v`, each in parentheses unless it is `x`; thus
`x · x = xx`, `xx · xx = (xx)(xx)`, and `(xx) · x`, `x · (xx)` are the two distinct monomials of
degree `3`. Degrees add, the factors of a product are determined by it, every monomial of degree
greater than one is a product and `x` is not.
-/

namespace NonAssocMonomial.ProductSanity

/-- The symbols in the written form of a non-associative monomial: the variable and the two
parentheses. -/
inductive Symbol
  | x
  | left
  | right
  deriving DecidableEq

/-- A written monomial as a factor: enclosed in a pair of parentheses when its degree exceeds
one, unchanged when it is `x`. -/
def asFactor (w : FreeMagma Unit) (l : List Symbol) : List Symbol :=
  if w.length = 1 then l else Symbol.left :: l ++ [Symbol.right]

/-- The written form of a monomial: `x` is written `x`, and a monomial with outermost factors
`u` and `v` is written as `u` followed by `v`, each as a factor. -/
def written : FreeMagma Unit → List Symbol
  | .of _ => [Symbol.x]
  | .mul u v => asFactor u (written u) ++ asFactor v (written v)

/-- The monomial `x`. -/
def x : FreeMagma Unit :=
  FreeMagma.of ()

/-- The product is written as its first factor followed by its second, each with an extra pair
of parentheses when its degree exceeds one. -/
theorem written_product (u v : FreeMagma Unit) :
    written (product u v) = asFactor u (written u) ++ asFactor v (written v) :=
  rfl

/-- `x · x = xx`. -/
theorem written_product_x_x : written (product x x) = [Symbol.x, Symbol.x] := by
  decide

/-- `xx · xx = (xx)(xx)`. -/
theorem written_product_xx_xx :
    written (product (product x x) (product x x)) =
      [Symbol.left, Symbol.x, Symbol.x, Symbol.right,
        Symbol.left, Symbol.x, Symbol.x, Symbol.right] := by
  decide

/-- `xx · x = (xx)x`. -/
theorem written_product_xx_x :
    written (product (product x x) x) = [Symbol.left, Symbol.x, Symbol.x, Symbol.right, Symbol.x] := by
  decide

/-- `x · xx = x(xx)`. -/
theorem written_product_x_xx :
    written (product x (product x x)) = [Symbol.x, Symbol.left, Symbol.x, Symbol.x, Symbol.right] := by
  decide

/-- The product is not associative: `(xx)x` and `x(xx)` differ. -/
theorem product_xx_x_ne : product (product x x) x ≠ product x (product x x) := by
  decide

/-- The degree of a product is the sum of the degrees of its factors. -/
theorem length_product (u v : FreeMagma Unit) :
    (product u v).length = u.length + v.length :=
  rfl

/-- A product determines its two factors. -/
theorem product_eq_product_iff (u v u' v' : FreeMagma Unit) :
    product u v = product u' v' ↔ u = u' ∧ v = v' := by
  constructor
  · intro h
    injection h with h₁ h₂
    exact ⟨h₁, h₂⟩
  · rintro ⟨rfl, rfl⟩
    rfl

/-- The monomial `x` is not a product. -/
theorem x_ne_product (u v : FreeMagma Unit) : x ≠ product u v := by
  intro h
  injection h

/-- Every monomial of degree greater than one is a product. -/
theorem exists_eq_product (w : FreeMagma Unit) (hw : 1 < w.length) :
    ∃ u v, w = product u v := by
  cases w with
  | of a => exact absurd hw (lt_irrefl 1)
  | mul u v => exact ⟨u, v, rfl⟩

/-- The only monomial of degree one is `x`. -/
theorem eq_x_of_length_eq_one (w : FreeMagma Unit) (hw : w.length = 1) : w = x := by
  cases w with
  | of a => rfl
  | mul u v =>
    have hu := u.length_pos
    have hv := v.length_pos
    have : u.length + v.length = 1 := hw
    omega

/-- There are exactly two monomials of degree three, `(xx)x` and `x(xx)`. -/
theorem eq_of_length_eq_three (w : FreeMagma Unit) (hw : w.length = 3) :
    w = product (product x x) x ∨ w = product x (product x x) := by
  cases w with
  | of a => exact absurd (show (1 : ℕ) = 3 from hw) (by decide)
  | mul u v =>
    have hu := u.length_pos
    have hv := v.length_pos
    have hsum : u.length + v.length = 3 := hw
    rcases Nat.lt_or_ge u.length 2 with h | h
    · right
      have hu1 : u.length = 1 := by omega
      have hv2 : v.length = 2 := by omega
      obtain rfl := eq_x_of_length_eq_one u hu1
      cases v with
      | of a => exact absurd (show (1 : ℕ) = 2 from hv2) (by decide)
      | mul a b =>
        have ha := a.length_pos
        have hb := b.length_pos
        have hab : a.length + b.length = 2 := hv2
        obtain rfl := eq_x_of_length_eq_one a (by omega)
        obtain rfl := eq_x_of_length_eq_one b (by omega)
        rfl
    · left
      have hv1 : v.length = 1 := by omega
      have hu2 : u.length = 2 := by omega
      obtain rfl := eq_x_of_length_eq_one v hv1
      cases u with
      | of a => exact absurd (show (1 : ℕ) = 2 from hu2) (by decide)
      | mul a b =>
        have ha := a.length_pos
        have hb := b.length_pos
        have hab : a.length + b.length = 2 := hu2
        obtain rfl := eq_x_of_length_eq_one a (by omega)
        obtain rfl := eq_x_of_length_eq_one b (by omega)
        rfl

end NonAssocMonomial.ProductSanity
