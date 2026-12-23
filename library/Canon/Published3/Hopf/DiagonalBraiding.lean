/-
Diagonal Yetter–Drinfeld modules over an abelian group, given by group elements and characters.
-/
import Mathlib.Algebra.Field.Defs
import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Diagonal braidings from group elements and characters

Elements `gᵢ` and characters `χᵢ` of an abelian group `Γ` make the vector space with the basis `xᵢ`
a Yetter–Drinfeld module over the group algebra: `xᵢ` has the degree `gᵢ`, and `Γ` acts on it by
`χᵢ`.  Its braiding is diagonal: it sends `xᵢ ⊗ xⱼ` to the multiple `χⱼ(gᵢ)` of `xⱼ ⊗ xᵢ`.

## Main definitions

* `Published3.DiagonalDatum k Γ I`: the elements `gᵢ` and the characters `χᵢ`.
* `Published3.DiagonalDatum.braiding D`: the matrix `qᵢⱼ = χⱼ(gᵢ)` of the braiding.
* `Published3.CartanCondition q a`: the condition `qᵢⱼ qⱼᵢ = qᵢᵢ ^ aᵢⱼ`.
-/

namespace Published3

variable {k Γ I : Type*} [Field k] [CommGroup Γ]

/-- The **data of a diagonal Yetter–Drinfeld module** over the abelian group `Γ`: for each member
`xᵢ` of a basis its degree `gᵢ` in `Γ` and the character `χᵢ` by which `Γ` acts on it.

See more: andruskiewitsch-schneider-pointed-hopf p.8 -/
structure DiagonalDatum (k Γ I : Type*) [Field k] [CommGroup Γ] where
  /-- The degrees `gᵢ`. -/
  g : I → Γ
  /-- The characters `χᵢ`. -/
  χ : I → Γ →* kˣ

/-- The **matrix of the braiding** of a diagonal Yetter–Drinfeld module: `qᵢⱼ = χⱼ(gᵢ)`, since the
braiding sends `xᵢ ⊗ xⱼ` to `gᵢ xⱼ ⊗ xᵢ`.

See more: andruskiewitsch-schneider-pointed-hopf p.8 ; mpsw-cohomology-finite-dimensional p.5 -/
def DiagonalDatum.braiding (D : DiagonalDatum k Γ I) (i j : I) : kˣ :=
  D.χ j (D.g i)

/-- The **Cartan condition** on the matrix `q` of a diagonal braiding and an integral matrix `a`:
`qᵢⱼ qⱼᵢ = qᵢᵢ ^ aᵢⱼ` for all `i` and `j`.

See more: mpsw-cohomology-finite-dimensional p.5 -/
def CartanCondition (q : I → I → kˣ) (a : Matrix I I ℤ) : Prop :=
  ∀ i j, q i j * q j i = q i i ^ a i j

end Published3
