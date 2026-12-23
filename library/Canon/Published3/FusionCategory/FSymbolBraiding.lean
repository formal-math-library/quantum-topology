import Canon.Published3.FusionCategory.FSymbolSystem

/-!
# Braidings of a system of F-symbols

A braided fusion category without fusion multiplicities is given by its fusion rules, its F-symbols
and its R-symbols, the scalars by which the exchange of two particles acts on the splitting spaces.

* `Published3.FSymbolSystem.Braiding`: R-symbols for a system of F-symbols, subject to the two
  hexagon equations.
-/

universe v u

namespace Published3

/-- A **braiding** of a system `T` of F-symbols: the R-symbols of a braided fusion category with
these F-symbols. The scalar `R a b c` is that of the counterclockwise exchange, a map from the
splitting space `V_c^{ab}` to `V_c^{ba}`, and `RInv a b c` is that of the clockwise exchange between
the same spaces. The laws are:

* `c` occurs in the product of `b` and `a` if it occurs in the product of `a` and `b`, and an
  R-symbol is zero unless it does;
* a counterclockwise exchange followed by a clockwise one is the identity;
* the two hexagon equations: whether `a` moves past `b` and `c` one after the other or at once, the
  scalars are the same, for counterclockwise as for clockwise exchanges.

See more: kitaev-anyons p.80
See more: kitaev-anyons p.81
Convention: there are no fusion multiplicities, so that the exchanges are scalars; the source's are unitary, here they are invertible, with values in any commutative ring. -/
structure FSymbolSystem.Braiding {k : Type v} [CommRing k] {S : Type u} [Fintype S] [DecidableEq S]
    (T : FSymbolSystem k S) where
  /-- The R-symbols: the scalars of the counterclockwise exchange of `a` and `b`. -/
  R : S → S → S → k
  /-- The scalars of the clockwise exchange of `a` and `b`. -/
  RInv : S → S → S → k
  N_comm : ∀ a b c, T.N a b c → T.N b a c
  R_support : ∀ a b c, R a b c ≠ 0 → T.N a b c
  RInv_support : ∀ a b c, RInv a b c ≠ 0 → T.N a b c
  R_mul_RInv : ∀ a b c, T.N a b c → R a b c * RInv b a c = 1
  hexagon : ∀ a b c d e f, ∑ g, T.F a b c d e g * R a g d * T.F b c a d g f =
    R a b e * T.F b a c d e f * R a c f
  hexagon_clockwise : ∀ a b c d e f, ∑ g, T.F a b c d e g * RInv a g d * T.F b c a d g f =
    RInv a b e * T.F b a c d e f * RInv a c f

end Published3
