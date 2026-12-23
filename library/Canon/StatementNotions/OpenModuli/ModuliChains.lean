/-
The category of chains on the moduli spaces of open surfaces.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.Laws

/-!
# The category of chains on the moduli spaces of open surfaces

The chains on the moduli spaces of Riemann surfaces with open boundaries, with coefficients in a
power of the determinant lines, are the morphisms of a category.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains`: the category, with its composition in
  `ModuliChains.category`.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open SurfaceChains

/-- An object `(O, s, t)` of the category of chains on the moduli spaces of Riemann surfaces with
open boundaries, with coefficients in the `d`-th power of the determinant lines: a boundary type.
The ground field and `d` only tell the categories apart.

See more: costello-tcft-calabi-yau p.18
See more: costello-tcft-calabi-yau p.20
Convention: only the objects; the morphisms are given in `ModuliChains.category`, their grading and differential in `ModuliChains.chainDGCategory`, and disjoint union in `ModuliChains.disjointUnion`. -/
structure ModuliChains (K : Type u) (d : ℤ) (L : Type u) : Type u where
  /-- The boundary type. -/
  boundary : OpenBoundary L

namespace ModuliChains

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {L : Type u}

/-- The coefficients of the chains from `X` to `Y`: the `d`-th powers of the determinant lines. -/
abbrev coefficients (X Y : ModuliChains K d L) : LocalSystem K X.boundary.1 Y.boundary.1 :=
  det K d X.boundary Y.boundary

/-- The category `O^d_Λ` of chains for the set `Λ` of D-branes: the morphisms are the complexes of
chains on the moduli spaces of surfaces without closed boundaries, with coefficients in the `d`-th
powers of the determinant lines.  Surfaces are composed by gluing, and the identities are the
thinnest strips.

See more: costello-tcft-calabi-yau p.20
Convention: the source's gluing, with each determinant line of degree `e` rescaled by `(-1)^(e (e - 1) / 2)`, so that the earlier surface comes first. Grading, differential and disjoint union are given by definitions of their own. -/
instance category : Category.{u} (ModuliChains K d L) where
  Hom X Y := (moduliComplex K X.boundary.1 Y.boundary.1).obj (det K d X.boundary Y.boundary)
  id X := strips K d (.refl X.boundary.1)
  comp f g := SurfaceChains.comp K d _ _ _ g f
  id_comp f := comp_strips_refl f
  comp_id f := strips_refl_comp f
  assoc f g h := (comp_assoc h g f).symm

end ModuliChains

end StatementNotions.OpenModuli

end
