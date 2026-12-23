import Canon.QuantumTrace.GluingHom
import Canon.Lemmas.QuantumTrace.GluingPullback
import Mathlib.Algebra.Category.AlgCat.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# The balanced Chekhov–Fock algebra of a glued triangulation

When two triangulated punctured surfaces are glued along a boundary edge of each, or one
triangulated punctured surface is glued to itself along two of its boundary edges, the ideal
triangulations pass to the glued surface: this is the glued triangulation.  For a nonzero
complex number `ω`, the balanced Chekhov–Fock algebra of the glued triangulation is then
regarded as a subalgebra of another algebra: of the tensor product of the balanced
Chekhov–Fock algebras of the two pieces in the first case, and of the balanced Chekhov–Fock
algebra of the surface that was glued in the second.  In both cases the inclusion is the gluing
map, which sends a Weyl ordered monomial to the Weyl ordered monomial with the same exponents
read on the edges of the pieces.

## Main definitions

* `Surface.IdealTriangulation.Gluing.balancedEmbedding G ω`: for a gluing `G` of `(S₁, T₁)` and
  `(S₂, T₂)` into `(S, T)`, the embedding of the balanced Chekhov–Fock algebra of `T` into the
  tensor product of those of `T₁` and `T₂`.
* `Surface.IdealTriangulation.SelfGluing.balancedEmbedding G ω`: for a self-gluing `G` of
  `(S₁, T₁)` into `(S, T)`, the embedding of the balanced Chekhov–Fock algebra of `T` into that
  of `T₁`.
* `Surface.IdealTriangulation.gluedEmbedding D ω`: the two cases together, for a glued
  triangulation `T` and the datum `D` of what it is glued from.
-/

open scoped TensorProduct

namespace Surface.IdealTriangulation

universe u v w

/-- Let `G` glue the triangulated surfaces `(S₁, T₁)` and `(S₂, T₂)` along a boundary edge of
each into the triangulated surface `(S, T)`, so that `T` is the *glued triangulation*.  For a
nonzero complex number `ω`, this is the injective algebra map through which the balanced
Chekhov–Fock algebra of `T` is regarded as a subalgebra of the tensor product over `ℂ` of the
balanced Chekhov–Fock algebras of `T₁` and `T₂`.

It sends the Weyl ordered monomial of `T` with a balanced exponent `k` to the tensor product of
the Weyl ordered monomials of `T₁` and of `T₂` with exponents `k ∘ G.edgeMap₁` and
`k ∘ G.edgeMap₂`.  So the generator of the glued edge gives the tensor product of the
generators of the two edges that were glued, and the generator of any other edge gives the
generator of the edge it comes from, in the factor of its piece.

This is the gluing map of the disjoint union of the two surfaces, glued to itself along the two
edges, when the balanced algebra of the disjoint union is identified with the tensor product: a
monomial of the union is a product of a monomial of each piece, and goes to their tensor
product.

See more: bonahon-wong-quantum-traces p.14
Convention: this is the source's case of two separate surfaces; its case of one surface glued to itself is `Surface.IdealTriangulation.SelfGluing.balancedEmbedding`; the glued triangulation and the two inclusions are the data `G`. -/
noncomputable def Gluing.balancedEmbedding {S₁ S₂ S : Type u} [TopologicalSpace S₁]
    [TopologicalSpace S₂] [TopologicalSpace S] {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂]
    [Fintype F] {E₁ E₂ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
    {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E} (G : Gluing T₁ T₂ T)
    (ω : ℂˣ) :
    Skein.ChekhovFock.balanced ω T.side →ₐ[ℂ]
      Skein.ChekhovFock.balanced ω T₁.side ⊗[ℂ] Skein.ChekhovFock.balanced ω T₂.side :=
  ((Algebra.TensorProduct.map
        (Skein.QuantumTorus.latticeEquiv ω (edgeForm T₁.side)
          (balancedExponents T₁.side)).toAlgHom
        (Skein.QuantumTorus.latticeEquiv ω (edgeForm T₂.side)
          (balancedExponents T₂.side)).toAlgHom).comp
      (Skein.QuantumTorus.mapTensor G.balancedPullback₁ G.balancedPullback₂
        G.restrict_edgeForm_eq)).comp
    (Skein.QuantumTorus.latticeEquiv ω (edgeForm T.side) (balancedExponents T.side)).symm.toAlgHom

/-- Let `G` exhibit the triangulated surface `(S, T)` as the triangulated surface `(S₁, T₁)`
with two distinct boundary edges glued to each other, so that `T` is the *glued triangulation*.
For a nonzero complex number `ω`, this is the injective algebra map through which the balanced
Chekhov–Fock algebra of `T` is regarded as a subalgebra of the balanced Chekhov–Fock algebra of
`T₁`.

It sends the Weyl ordered monomial of `T` with a balanced exponent `k` to the Weyl ordered
monomial of `T₁` with exponent `k ∘ G.edgeMap`.  So the generator of the glued edge gives the
Weyl ordered product of the generators of the two edges that were glued, and the generator of
any other edge gives the generator of the edge it comes from.

See more: bonahon-wong-quantum-traces p.14
Convention: this is the source's case of one surface glued to itself; its case of two separate surfaces, with the tensor product of their balanced algebras, is `Surface.IdealTriangulation.Gluing.balancedEmbedding`; the glued triangulation and the quotient map are the data `G`. -/
noncomputable def SelfGluing.balancedEmbedding {S₁ S : Type u} [TopologicalSpace S₁]
    [TopologicalSpace S] {F₁ F : Type v} [Fintype F₁] [Fintype F] {E₁ E : Type w}
    {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E} (G : SelfGluing T₁ T)
    (ω : ℂˣ) :
    Skein.ChekhovFock.balanced ω T.side →ₐ[ℂ] Skein.ChekhovFock.balanced ω T₁.side :=
  ((Skein.QuantumTorus.latticeEquiv ω (edgeForm T₁.side)
        (balancedExponents T₁.side)).toAlgHom.comp
      (Skein.QuantumTorus.map G.balancedPullback G.restrict_edgeForm_eq)).comp
    (Skein.QuantumTorus.latticeEquiv ω (edgeForm T.side) (balancedExponents T.side)).symm.toAlgHom

/-- What a glued triangulation `(S, T)` is glued from: two separate triangulated surfaces, along a
boundary edge of each, or one triangulated surface, along two different boundary edges.  An
element of this type is a way in which `(S, T)` is the glued surface with the glued triangulation.

See more: bonahon-wong-quantum-traces p.13
Convention: the two cases are the data `Gluing` and `SelfGluing`, in which glued sides have opposite directions, so that the orientations agree; a single pair of boundary edges is glued. -/
inductive GluedFrom {S : Type u} [TopologicalSpace S] {F : Type v} [Fintype F] {E : Type w}
    (T : IdealTriangulation S F E) : Type (max u v w + 1)
  /-- Two separate surfaces, glued along a boundary edge of each. -/
  | separate {S₁ S₂ : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] {F₁ F₂ : Type v}
      [Fintype F₁] [Fintype F₂] {E₁ E₂ : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
      {T₂ : IdealTriangulation S₂ F₂ E₂} (G : Gluing T₁ T₂ T)
  /-- One surface, glued to itself along two different boundary edges. -/
  | single {S₁ : Type u} [TopologicalSpace S₁] {F₁ : Type v} [Fintype F₁] {E₁ : Type w}
      {T₁ : IdealTriangulation S₁ F₁ E₁} (G : SelfGluing T₁ T)

/-- The algebra of the pieces: the tensor product over `ℂ` of the balanced Chekhov–Fock algebras
of two separate surfaces, or the balanced Chekhov–Fock algebra of the one surface. -/
noncomputable def GluedFrom.piecesAlgebra {S : Type u} [TopologicalSpace S] {F : Type v}
    [Fintype F] {E : Type w} {T : IdealTriangulation S F E} (ω : ℂˣ) :
    GluedFrom.{u, v, w} T → AlgCat.{w} ℂ
  | @GluedFrom.separate _ _ _ _ _ _ S₁ S₂ _ _ F₁ F₂ _ _ E₁ E₂ T₁ T₂ _ =>
    AlgCat.of ℂ
      (Skein.ChekhovFock.balanced ω T₁.side ⊗[ℂ] Skein.ChekhovFock.balanced ω T₂.side)
  | @GluedFrom.single _ _ _ _ _ _ S₁ _ F₁ _ E₁ T₁ _ => AlgCat.of ℂ (Skein.ChekhovFock.balanced ω T₁.side)

/-- The glued triangulation `T` and the algebra map through which its balanced Chekhov–Fock
algebra, for a nonzero complex number `ω`, is regarded as a subalgebra: of the tensor product of
the balanced algebras of `T₁` and `T₂` when `T` is glued from two separate surfaces, and of the
balanced algebra of `T₁` when it is `T₁` glued to itself.  In both cases the map is the gluing
map, which is injective, and takes the Weyl ordered monomial of a balanced exponent `k` to the
Weyl ordered monomials of the exponents `k` pulled back to the edges of the pieces.

See more: bonahon-wong-quantum-traces p.13
See more: bonahon-wong-quantum-traces p.14
See more: bonahon-wong-representations-I p.16
See more: bonahon-wong-quantum-traces p.14
Convention: the glued triangulation enters with the datum `D` of what it is glued from, separate surfaces or a self-gluing; glued sides have opposite directions, so that the orientations agree. -/
noncomputable def gluedEmbedding {S : Type u} [TopologicalSpace S] {F : Type v} [Fintype F]
    {E : Type w} {T : IdealTriangulation S F E} (D : GluedFrom.{u, v, w} T) (ω : ℂˣ) :
    Skein.ChekhovFock.balanced ω T.side →ₐ[ℂ] D.piecesAlgebra ω :=
  match D with
  | @GluedFrom.separate _ _ _ _ _ _ S₁ S₂ _ _ F₁ F₂ _ _ E₁ E₂ T₁ T₂ G => G.balancedEmbedding ω
  | @GluedFrom.single _ _ _ _ _ _ S₁ _ F₁ _ E₁ T₁ G => G.balancedEmbedding ω

end Surface.IdealTriangulation
