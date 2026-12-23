/-
The ribbon category `Rep_q^fd(G)` of a connected reductive group over its ring of definition.
-/
import Canon.QuantumGroup.LusztigRepBraiding
import Canon.TensorCat.LinearRibbonCat
import Canon.Lemmas.QuantumGroup.LusztigRep.RibbonLaurent

/-!
# `Rep_q^fd(G)` as a ribbon category over `ℤ[q^(1/d), q^(-1/d)]`

Let `G` be a connected reductive group with weight lattice `Λ`.  The braiding and the ribbon
structure of `Rep_q(G)` depend on the data `D : QuantumGroup.RibbonDatum G k q`: an integer
`d`, a symmetric bilinear form `B` on `Λ` with values in `(1/d)ℤ`, a `d`-th root of `q` in `k`
and a homomorphism `φ : Λ → ℤ/2`.  The ring of definition is the ring `ℤ[q^(1/d), q^(-1/d)]` of
Laurent polynomials in the variable `q^(1/d)`: the data are over `ℤ[T, T⁻¹]` and their root of
`q` is the variable `T`, so that `q = T ^ d`.

Over this ring the objects of the ribbon category are the objects of `Rep_q(G)` that are free
of finite rank (`QuantumGroup.FreeLusztigRep`): these have duals, and a finitely generated
module with torsion has none.  The braiding `τ ∘ Π Θ̄` of Lusztig's construction and the ribbon
structure of `φ` are determined by their values on highest weight vectors,
`c (v ⊗ w) = q^B (x, y) • w ⊗ v` and `θ v = ((-1) ^ φ(x) * q^B (x, x + 2ρ)) • v` for a highest
weight vector `v` of degree `x` and a vector `w` of degree `y`: there is exactly one braiding
with these values, and for it exactly one ribbon structure
(`QuantumGroup.RibbonDatum.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent`).

## Main definition

* `QuantumGroup.RibbonDatum.laurentRibbon D hD`: the ribbon category `Rep_q^fd(G)` over the
  ring of definition, an object of `TensorCat.LinearRibbonCat ℤ[T, T⁻¹]`.
-/

open CategoryTheory MonoidalCategory

open scoped LaurentPolynomial

noncomputable section

namespace QuantumGroup

namespace RibbonDatum

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℤ[T;T⁻¹]ˣ}

/-- The **ribbon category `Rep_q^fd(G)` over its ring of definition**
`ℤ[q^(1/d), q^(-1/d)]`, for a connected reductive group `G` and the data `D` of an integer `d`,
a bilinear form `B`, a root of `q` and a homomorphism `φ : Λ → ℤ/2`, given over the ring
`ℤ[T, T⁻¹]` of Laurent polynomials with the root of `q` the variable `T`, so that `q = T ^ d`.

* Its objects are the objects of `Rep_q(G)` over `ℤ[T, T⁻¹]` whose underlying module is free of
  finite rank, and its morphisms are those of `Rep_q(G)`; the tensor product and the duals are
  those of `Rep_q(G)`.
* Its braiding `c` is the one that Lusztig's construction assigns to the bilinear map `q^B`:
  for all objects `X`, `Y`, every vector `v` of `X` of degree `x` that is killed by all divided
  powers `E_i^(n)` with `n ≥ 1` and every vector `w` of `Y` of degree `y`,
  `c_(X,Y) (v ⊗ w) = q^B (x, y) • w ⊗ v`.
* Its twist `θ` is the ribbon structure of `φ` for this braiding:
  `θ_(X ⊗ Y) = (θ_X ⊗ θ_Y) ∘ c_(Y,X) ∘ c_(X,Y)`, `(θ_X)^* = θ_(X^*)`, and `θ_X` multiplies a
  vector `v` as above by `(-1) ^ φ(x) * q^B (x, x + 2ρ)`, where `2ρ` is the sum of the positive
  roots.

Over this ring there is exactly one pair of a braiding and a twist with these values
(`existsUnique_isRMatrixBraiding_isRibbonTwist_laurent`), and the definition takes its two
components.  The braiding is the restriction of `τ ∘ Π Θ̄` on the generic fibres, where `τ`
exchanges the factors, `Π` multiplies `v ⊗ w` by `q^B (x, y)` and `Θ̄` is the quasi-R-matrix;
the twist is the one of the pivotal structure `(-1) ^ φ K_2ρ` and of the Drinfeld morphism of
the braiding.

A finitely generated module with torsion has no dual, so that over this ring the finitely
generated objects of `Rep_q(G)` do not form a ribbon category; over the field of fractions the
objects that are free of finite rank are the finitely generated ones.

See more: gjs-finiteness-skein-modules p.33
See more: gjs-finiteness-skein-modules p.16
See more: gjs-finiteness-skein-modules p.9
Convention: the objects are free of finite rank over the ring, as on the source's p.33 over `ℂ⟦ħ⟧`: finitely generated modules with torsion have no duals; braiding and twist are the one pair with the values of Lusztig's `τ ∘ Π Θ̄` and of the ribbon structure of `φ` on highest weight vectors, unique there. -/
def laurentRibbon (D : RibbonDatum G ℤ[T;T⁻¹] q)
    (hD : (D.qRoot : ℤ[T;T⁻¹]) = LaurentPolynomial.T 1) :
    TensorCat.LinearRibbonCat ℤ[T;T⁻¹] where
  Obj := FreeLusztigRep G ℤ[T;T⁻¹] q
  braided := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD :
    ∃! R : BraidedCategory (FreeLusztigRep G ℤ[T;T⁻¹] q) ×
        (𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q) ≅ 𝟭 (FreeLusztigRep G ℤ[T;T⁻¹] q)),
      letI := R.1
      FreeLusztigRep.IsRMatrixBraiding D ∧ FreeLusztigRep.IsRibbonTwist D R.2).exists.choose.1
  twist := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose.2
  isRibbon := (D.existsUnique_isRMatrixBraiding_isRibbonTwist_laurent hD).exists.choose_spec.2.1

end RibbonDatum

end QuantumGroup

end
