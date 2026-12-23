import Canon.Lemmas.FSymbol.Realization

/-!
# Splitting bases and F-symbols of a multiplicity-free fusion category

In a fusion category without fusion multiplicities the splitting space `V_c^{ab}` of three simple
objects, the space of the morphisms from `c` to `a ⊗ b`, is zero or a line. Splitting bases
consist of a basis vector of each of these lines and of the dual basis vectors in the spaces of
the morphisms from `a ⊗ b` to `c`. They give two bases of the space of the splittings of `d`
into `a`, `b` and `c`, the left and the right splitting trees. The matrix between the two is the
F-matrix `F_d^{abc}`, and its entries are the F-symbols, or 6j-symbols.

## Main definitions

* `Published3.SplittingBases`: the bases of the splitting spaces and their dual bases.
* `Published3.SplittingBases.leftSplittingTree`, `Published3.SplittingBases.rightSplittingTree`:
  the two trees that split `d` into `a`, `b` and `c`.
* `Published3.SplittingBases.leftFusionTree`, `Published3.SplittingBases.rightFusionTree`: the two
  trees that fuse `a`, `b` and `c` into `d`, dual to the splitting trees.
* `Published3.SplittingBases.fSymbol`, `Published3.SplittingBases.fSymbolInv`: the entries of the
  F-matrix and of its inverse.
* `Published3.SplittingBases.rescale`: the bases after a gauge transformation.
-/

universe w v u uS

namespace Published3

open CategoryTheory MonoidalCategory

/-- **Splitting bases** of a `k`-linear monoidal category `C`, with a bilinear tensor product, whose
simple objects have the finite set `S` of labels. The fusion rules `N` have no multiplicities: `N a b c` says that `c` occurs in
the product of `a` and `b`, and then it occurs once. The label of the vacuum is `vacuum`.

The data are the object `X a` of each label `a`, whose endomorphisms are the scalars; for labels
`a`, `b` and `c` a basis vector `v a b c` of the splitting space `V_c^{ab}`, the space of the
morphisms from `X c` to `X a ⊗ X b`, and the dual basis vector `w a b c`, a morphism from
`X a ⊗ X b` to `X c`; and an isomorphism of the unit object with `X vacuum`. The laws are:

* there are no non-zero morphisms between the objects of two different labels;
* `v a b c` followed by `w a b c` is the identity of `X c` if `N a b c` holds, and both vectors
  are zero if it does not;
* the identity of `X a ⊗ X b` is the sum over all labels `c` of `w a b c` followed by `v a b c`;
* the vacuum splits off trivially: `c` occurs in the product of `a` and the vacuum, in either
  order, only for `c = a`, and the basis vectors of these products are the inverses of the unit
  isomorphisms of `C`.

See more: frs-tft-construction-rcft p.18
See more: kitaev-anyons p.68
See more: kitaev-anyons p.69
See more: bbcw-symmetry-fractionalization-defects p.12
Convention: there are no fusion multiplicities, the case in which bbcw leaves out the labels `μ` of the vertices (p. 12). The source's bases are orthonormal for a Hermitian inner product over the complex numbers; here the ground ring is any commutative ring and the second basis is dual to the first. The objects `X a` need not generate `C`. -/
structure SplittingBases (k : Type w) [CommRing k] (C : Type u) [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {S : Type uS}
    [Fintype S] (N : S → S → S → Prop) (vacuum : S) extends FSymbol.Realization k C N where
  /-- The isomorphism of the unit object with the object of the vacuum label. -/
  unitIso : 𝟙_ C ≅ X vacuum
  isUnital : toRealization.IsUnital vacuum unitIso

namespace SplittingBases

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {S : Type uS} [Fintype S]
  {N : S → S → S → Prop} {vacuum : S} (B : SplittingBases k C N vacuum)

/-- The **left splitting tree** with the inner label `e`: the morphism from `d` to `(a ⊗ b) ⊗ c`
that splits `d` into `e` and `c` and then `e` into `a` and `b`, by the chosen basis vectors. For
the labels `e` allowed by the fusion rules these trees are a basis of the morphisms from `d` to
`(a ⊗ b) ⊗ c`.

See more: kitaev-anyons p.68
See more: bbcw-symmetry-fractionalization-defects p.13 -/
def leftSplittingTree (a b c d e : S) : B.X d ⟶ (B.X a ⊗ B.X b) ⊗ B.X c :=
  B.v e c d ≫ B.v a b e ▷ B.X c

/-- The **right splitting tree** with the inner label `f`: the morphism from `d` to `a ⊗ (b ⊗ c)`
that splits `d` into `a` and `f` and then `f` into `b` and `c`, by the chosen basis vectors. For
the labels `f` allowed by the fusion rules these trees are a basis of the morphisms from `d` to
`a ⊗ (b ⊗ c)`.

See more: kitaev-anyons p.68
See more: bbcw-symmetry-fractionalization-defects p.13 -/
def rightSplittingTree (a b c d f : S) : B.X d ⟶ B.X a ⊗ (B.X b ⊗ B.X c) :=
  B.v a f d ≫ B.X a ◁ B.v b c f

/-- The **left fusion tree** with the inner label `e`: the morphism from `(a ⊗ b) ⊗ c` to `d` that
fuses `a` and `b` into `e` and then `e` and `c` into `d`, by the dual basis vectors. These trees
are dual to the left splitting trees.

See more: kitaev-anyons p.68
See more: bbcw-symmetry-fractionalization-defects p.12 -/
def leftFusionTree (a b c d e : S) : (B.X a ⊗ B.X b) ⊗ B.X c ⟶ B.X d :=
  B.w a b e ▷ B.X c ≫ B.w e c d

/-- The **right fusion tree** with the inner label `f`: the morphism from `a ⊗ (b ⊗ c)` to `d` that
fuses `b` and `c` into `f` and then `a` and `f` into `d`, by the dual basis vectors. These trees
are dual to the right splitting trees.

See more: kitaev-anyons p.68
See more: bbcw-symmetry-fractionalization-defects p.12 -/
def rightFusionTree (a b c d f : S) : B.X a ⊗ (B.X b ⊗ B.X c) ⟶ B.X d :=
  B.X a ◁ B.w b c f ≫ B.w a f d

/-- The **F-symbol**, or 6j-symbol, with the row `e` and the column `f` of the F-matrix
`F_d^{abc}`: the associativity isomorphism carries the left splitting tree with the inner label
`e` to the sum over all `f` of the right splitting trees with the inner labels `f`, multiplied by
these coefficients. It is zero unless the fusion rules allow both trees.

See more: bbcw-symmetry-fractionalization-defects p.13
See more: kitaev-anyons p.68 -/
def fSymbol (a b c d e f : S) : k :=
  B.toRealization.fSymbol a b c d e f

/-- The **inverse F-symbol** with the row `f` and the column `e` of the inverse of the F-matrix
`F_d^{abc}`: the inverse associativity isomorphism carries the right splitting tree with the inner
label `f` to the sum over all `e` of the left splitting trees with the inner labels `e`, multiplied
by these coefficients. It is zero unless the fusion rules allow both trees.

See more: bbcw-symmetry-fractionalization-defects p.13 -/
def fSymbolInv (a b c d f e : S) : k :=
  B.toRealization.fSymbolInv a b c d f e

/-- The splitting bases after a **gauge transformation**: the basis vector of the splitting space
`V_c^{ab}` is multiplied by an invertible scalar `g a b c`, and the dual basis vector by the
inverse scalar. The basis vectors of the products with the vacuum are all multiplied by one scalar
`z`, and so is the isomorphism of the unit object with the object of the vacuum.

See more: bbcw-symmetry-fractionalization-defects p.22
Convention: without fusion multiplicities the transformations of the source are multiplications by scalars; these may be any invertible scalars of the ground ring, in place of phases. -/
def rescale (g : S → S → S → kˣ) {z : kˣ}
    (hg : ∀ a, g vacuum a a = z ∧ g a vacuum a = z) : SplittingBases k C N vacuum where
  toRealization := B.toRealization.rescale g
  unitIso := show 𝟙_ C ≅ B.X vacuum from
    { hom := (z : k) • B.unitIso.hom
      inv := ((z⁻¹ : kˣ) : k) • B.unitIso.inv
      hom_inv_id := by simp [smul_smul]
      inv_hom_id := by simp [smul_smul] }
  isUnital :=
    { fusion_left := B.isUnital.fusion_left
      fusion_right := B.isUnital.fusion_right
      v_left := fun a => show (g vacuum a a : k) • B.v vacuum a a =
          (λ_ (B.X a)).inv ≫ ((z : k) • B.unitIso.hom) ▷ B.X a by
        rw [(hg a).1, B.isUnital.v_left, MonoidalLinear.smul_whiskerRight, Linear.comp_smul]
      v_right := fun a => show (g a vacuum a : k) • B.v a vacuum a =
          (ρ_ (B.X a)).inv ≫ B.X a ◁ ((z : k) • B.unitIso.hom) by
        rw [(hg a).2, B.isUnital.v_right, MonoidalLinear.whiskerLeft_smul, Linear.comp_smul] }

end SplittingBases

end Published3
