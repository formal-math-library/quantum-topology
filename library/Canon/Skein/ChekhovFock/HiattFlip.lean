import Canon.Skein.ChekhovFock.Fraction
import Canon.Surface.IdealTriangulation.Flip

/-!
# Hiatt's coordinate change for a diagonal exchange

Let `side` label the sides of finitely many triangles and let `side'` be obtained from it by the
diagonal exchange at an edge `i` shared by two faces.  Hiatt extended the coordinate change of
Chekhov and Fock between the fraction algebras of the Chekhov–Fock algebras with parameter
`q = ω ^ 4` to the square root fraction algebras with parameter `ω`.  This file says when an
isomorphism between the two square root fraction algebras is that extension, by giving its value
on every balanced monomial.  For a square with four distinct sides these are the values given by
Bonahon and Wong on their normal form of the balanced monomials.

## Main definitions

* `Skein.ChekhovFock.IsHiattFlip ω side side' f₁ k₁ f₂ k₂ θ`: `side'` is the diagonal exchange of
  `side` in the square of the faces `f₁`, `f₂`, and `θ` is Hiatt's isomorphism from the square root
  fraction algebra of `side'` onto that of `side`.
* `Skein.ChekhovFock.flipFactor q x s`: the factor `F s (x)` in the values of the isomorphism, a
  product of `s` factors `1 + q ^ (2 a + 1) x` or, for `s < 0`, the inverse of such a product.
-/

namespace Skein

namespace ChekhovFock

/-- The factor `F s (x)` in the values of Hiatt's coordinate change, for a unit `q` of the ring of
scalars and an element `x` of a division algebra: the product
`(1 + q x) (1 + q ^ 3 x) ⋯ (1 + q ^ (2 s - 1) x)` of `s` factors when `s ≥ 0`, and the inverse of
the product `(1 + q⁻¹ x) (1 + q⁻³ x) ⋯ (1 + q ^ (2 s + 1) x)` of `-s` factors when `s < 0`. -/
def flipFactor {K : Type*} [CommRing K] {D : Type*} [DivisionRing D] [Algebra K D] (q : Kˣ)
    (x : D) (s : ℤ) : D :=
  if 0 ≤ s then
    ((List.range s.toNat).map fun a : ℕ => 1 + ((q ^ (2 * (a : ℤ) + 1) : Kˣ) : K) • x).prod
  else
    ((List.range (-s).toNat).map
      fun a : ℕ => 1 + ((q ^ (-(2 * (a : ℤ) + 1)) : Kˣ) : K) • x).prod⁻¹

/-- The isomorphism `θ` from the square root fraction algebra of the labelling `side'` onto that
of `side` is *Hiatt's coordinate change for the diagonal exchange* in the square of the faces
`f₁ ≠ f₂`, glued along the edge `i = side f₁ k₁ = side f₂ k₂`, when `side'` is the labelling after
that exchange and `θ` has the following values on balanced monomials.

See more: bonahon-wong-representations-III p.33
Convention: one closed formula on all balanced monomials, also when sides of the square are the same edge; for four distinct sides it is the source's formula on its normal form; for balanced `k` the half of `k a - k b + k c - k d` is an integer; the inverted products are never zero; monomials are Weyl ordered.

Let `a, b` be the sides of `f₁` and `c, d` the sides of `f₂` that follow the diagonal
counterclockwise, let `X i` be the square of the generator of the edge `i` for `side`, and put
`q = ω ^ 4`.  For a balanced weight `k` of `side'`, the monomial of `side'` with exponent `k` is
sent to `F s (X i)` times the monomial of `side` whose exponent is `k` away from `i` and
`k b + k d - k i` at `i`.  Here `s = (k a - k b + k c - k d) / 2` and `F s (X)`, the factor
`flipFactor q X s`, is the product `(1 + q X) (1 + q ^ 3 X) ⋯ (1 + q ^ (2 s - 1) X)` when
`s ≥ 0`, and the inverse of `(1 + q⁻¹ X) (1 + q⁻³ X) ⋯ (1 + q ^ (2 s + 1) X)` when `s < 0`.

When the four sides of the square are distinct edges, these are the values by which Bonahon and
Wong describe Hiatt's isomorphism. In their labels the diagonal is `e₁`, the faces are
`(e₁, e₂, e₅)` and `(e₁, e₄, e₃)`, and `Z'`, `Z` are the generators after and before the
exchange; a balanced monomial is a product of powers of `Z' e₁ Z' e₂ Z' e₄`, `Z' e₂ Z' e₃`,
`Z' e₄ Z' e₅`, `(Z' e₂) ^ 2`, `(Z' e₄) ^ 2` and of a monomial away from the square, and its image
is obtained by replacing these factors by `ω ^ 4 Z e₁ Z e₂ Z e₄ + (Z e₁)⁻¹ Z e₂ Z e₄`,
`ω Z e₁ Z e₂ Z e₃`, `ω Z e₁ Z e₄ Z e₅`, `(1 + ω ^ 4 (Z e₁) ^ 2) (Z e₂) ^ 2`,
`(1 + ω ^ 4 (Z e₁) ^ 2) (Z e₄) ^ 2` and the same monomial away from the square. The formula
above is also meant for a square some of whose sides are the same edge.

On the monomials with even exponents these are the formulas of Chekhov and Fock for the
generators `X j`: for instance the square of the generator of `a` goes to `(1 + q X i)` times the
square of the generator of `a`, and that of `i` to its inverse. -/
def IsHiattFlip {F E : Type*} [Fintype F] [DecidableEq F] [DecidableEq E] {R : Type*}
    [CommRing R] [IsDomain R] (ω : Rˣ) (side side' : F → Fin 3 → E) (f₁ : F) (k₁ : Fin 3)
    (f₂ : F) (k₂ : Fin 3) (θ : balancedFraction ω side' ≃ₐ[R] balancedFraction ω side) : Prop :=
  f₁ ≠ f₂ ∧ side f₁ k₁ = side f₂ k₂ ∧ side' = Surface.flipSide side f₁ k₁ f₂ k₂ ∧
    ∀ k ∈ Surface.balancedExponents side', ∀ x : balancedFraction ω side',
      (x : QuantumTorus.FractionField R ω (Surface.edgeForm side')) =
          QuantumTorus.toFractionField ω (Surface.edgeForm side') (monomial ω side' k) →
        (θ x : QuantumTorus.FractionField R ω (Surface.edgeForm side)) =
          flipFactor (ω ^ 4)
              (QuantumTorus.toFractionField ω (Surface.edgeForm side)
                (monomial ω side (2 • Pi.single (side f₁ k₁) 1)))
              ((k (side f₁ (k₁ + 1)) - k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 1)) -
                k (side f₂ (k₂ + 2))) / 2) *
            QuantumTorus.toFractionField ω (Surface.edgeForm side)
              (monomial ω side (Function.update k (side f₁ k₁)
                (k (side f₁ (k₁ + 2)) + k (side f₂ (k₂ + 2)) - k (side f₁ k₁))))

end ChekhovFock

end Skein
