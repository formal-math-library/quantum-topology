import Canon.Lemmas.FSymbol.Normalized

/-!
# Systems of F-symbols

A fusion category without fusion multiplicities is given by numbers: its fusion rules and its
F-symbols, the matrix entries of the associativity isomorphisms in bases of the splitting spaces.
Here the numbers stand alone, with the laws that they satisfy.

* `Published3.FSymbolSystem`: fusion rules with F-symbols, subject to the pentagon equation, the
  triangle equation and the duality axiom.
-/

universe v u

namespace Published3

/-- A **system of F-symbols** with values in `k` on the finite set `S` of labels: fusion rules
without multiplicities, so that all fusion coefficients are `0` or `1`, and the F-symbols, or
6j-symbols, of a fusion category with these rules.

The entry `F a b c d e f` stands in the row `e` and the column `f` of the F-matrix `F_d^{abc}`,
which expands the tree splitting `d` into `e` and `c` and then `e` into `a` and `b` in the trees
splitting `d` into `a` and `f` and then `f` into `b` and `c`. The laws are:

* the vacuum is a unit of the fusion rules;
* an F-symbol is zero unless the fusion rules allow both trees;
* the F-matrices are invertible, and `FInv` consists of the entries of the inverse matrices;
* an F-symbol with the vacuum in one of its three places is `1` if the fusion rules allow the trees;
  the triangle equation is the case of the middle place, from which the other two follow;
* the pentagon equation: the two chains of F-matrices from the trees `((a b) c) d` to the trees
  `a (b (c d))` have the same product;
* the duality axiom: every label `a` has an antiparticle `b`, a label for which the entry of the
  matrix `F_a^{aba}` in the row and the column of the vacuum is invertible.

See more: bbcw-symmetry-fractionalization-defects p.14
See more: bbcw-symmetry-fractionalization-defects p.12
See more: walker-wang-3-1-tqfts p.6
See more: kitaev-anyons p.68
See more: kitaev-anyons p.69
See more: kitaev-anyons p.74
Convention: there are no fusion multiplicities; the source's F-matrices are unitary, here the values lie in any commutative ring and the matrices are invertible. -/
structure FSymbolSystem (k : Type v) [CommRing k] (S : Type u) [Fintype S] [DecidableEq S] where
  /-- The fusion rules: `N a b c` says that `c` occurs in the product of `a` and `b`. -/
  N : S → S → S → Prop
  [decidableN : ∀ a b c, Decidable (N a b c)]
  /-- The label of the vacuum. -/
  vacuum : S
  /-- The F-symbols: `F a b c d e f` has the row `e` and the column `f`. -/
  F : S → S → S → S → S → S → k
  /-- The entries of the inverse matrices: `FInv a b c d f e` has the row `f` and the column `e`. -/
  FInv : S → S → S → S → S → S → k
  vacuum_left : ∀ a b, N vacuum a b ↔ a = b
  vacuum_right : ∀ a b, N a vacuum b ↔ a = b
  F_support : ∀ a b c d e f, F a b c d e f ≠ 0 → N a b e ∧ N e c d ∧ N b c f ∧ N a f d
  FInv_support : ∀ a b c d f e, FInv a b c d f e ≠ 0 → N a b e ∧ N e c d ∧ N b c f ∧ N a f d
  F_mul_FInv : ∀ a b c d e e', ∑ f, F a b c d e f * FInv a b c d f e' =
    if e = e' ∧ N a b e ∧ N e c d then 1 else 0
  FInv_mul_F : ∀ a b c d f f', ∑ e, FInv a b c d f e * F a b c d e f' =
    if f = f' ∧ N b c f ∧ N a f d then 1 else 0
  triangle : ∀ a b c, N a b c → F a vacuum b c a b = 1
  pentagon : ∀ a b c d e f g l k,
    F f c d e g l * F a b l e f k = ∑ h, F a b c g f h * F a h d e g k * F b c d k h l
  F_vacuum_left : ∀ a b c, N a b c → F vacuum a b c a c = 1 := fun _ _ _ h =>
    FSymbol.Normalized.left_unit triangle (fun s t u w v x y q p => pentagon s t u w v x y q p)
      F_support ⟨F_mul_FInv, FInv_mul_F⟩ vacuum_left h
  F_vacuum_right : ∀ a b c, N a b c → F a b vacuum c c b = 1 := fun _ _ _ h =>
    FSymbol.Normalized.right_unit triangle (fun s t u w v x y q p => pentagon s t u w v x y q p)
      F_support ⟨F_mul_FInv, FInv_mul_F⟩ vacuum_right h
  exists_antiparticle : ∀ a, ∃ b, IsUnit (F a b a a vacuum vacuum)

instance FSymbolSystem.instDecidableN {k : Type v} [CommRing k] {S : Type u} [Fintype S]
    [DecidableEq S] (T : FSymbolSystem k S) (a b c : S) : Decidable (T.N a b c) :=
  T.decidableN a b c

end Published3
