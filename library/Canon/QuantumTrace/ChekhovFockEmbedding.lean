/-
The gluing embeddings of the Chekhov–Fock algebras of triangulated punctured surfaces.
-/
import Canon.Lemmas.QuantumTrace.TorusMap
import Canon.Skein.ChekhovFock
import Mathlib.Analysis.Complex.Basic

/-!
# The gluing embeddings of Chekhov–Fock algebras

The Chekhov–Fock algebra of an ideal triangulation, for a non-zero complex number `ω`, has one
invertible generator for each edge, and two generators commute up to a power of `ω²` read from
the corners of the faces.  When a triangulated surface is glued from two triangulated surfaces
along a boundary edge of each, its Chekhov–Fock algebra embeds in the tensor product of the
Chekhov–Fock algebras of the two pieces.  When it is obtained from one triangulated surface by
gluing two of its boundary edges to each other, its Chekhov–Fock algebra embeds in the
Chekhov–Fock algebra of that surface.

## Main definitions

* `Surface.IdealTriangulation.Gluing.chekhovFockEmbedding G ω`: the embedding for a gluing `G`
  of two triangulated surfaces.
* `Surface.IdealTriangulation.SelfGluing.chekhovFockEmbedding G ω`: the embedding for a
  self-gluing `G` of one triangulated surface.
-/

open scoped TensorProduct

namespace Surface.IdealTriangulation

universe u v w

/-- The *gluing embedding* of Chekhov–Fock algebras for a non-zero complex number `ω`.  Let `G`
glue the triangulated surfaces `(S₁, T₁)` and `(S₂, T₂)` along a boundary edge of each into the
triangulated surface `(S, T)`.  This is the algebra map `Φ` from the Chekhov–Fock algebra of `T`
to the tensor product over `ℂ` of the Chekhov–Fock algebras of `T₁` and `T₂` that sends the Weyl
ordered monomial with exponent `k` on the edges of `T` to the tensor product of the Weyl ordered
monomials whose exponents are `k` read on the edges of `T₁` and on those of `T₂`.  So its values
on the generators of the edges of `T` are the following.

* For the edge `e` made of the two glued edges `e₁` of `T₁` and `e₂` of `T₂`:
  `Φ Z_e = Z_{e₁} ⊗ Z_{e₂}`.
* For an edge that comes from an edge `e'` of `T₁` other than `e₁`: `Φ Z_e = Z_{e'} ⊗ 1`.
* For an edge that comes from an edge `e'` of `T₂` other than `e₂`: `Φ Z_e = 1 ⊗ Z_{e'}`.

The map is injective, and when `T` has finitely many edges it is the only algebra map with
these values on the generators.

Here the Chekhov–Fock algebra of a triangulation is `Skein.ChekhovFock ℂ ω` of its sides: the
generators satisfy `Z_i * Z_j = ω ^ (2 * σ i j) • (Z_j * Z_i)`, where `σ i j = a i j - a j i` and
`a i j` counts the corners of the faces at which, turning counterclockwise about the vertex, an
end of the edge `j` comes directly after an end of the edge `i`.

See more: bonahon-wong-representations-I p.16
Convention: the glued triangulation and the two inclusions are the data `G`; Φ is given on all Weyl monomials, exponents read along the edge maps of `G`, which is (1)–(3) on generators; every triangulation with finitely many faces, without the source's conditions of connectedness and Euler characteristic. -/
noncomputable def Gluing.chekhovFockEmbedding {S₁ S₂ S : Type u} [TopologicalSpace S₁]
    [TopologicalSpace S₂] [TopologicalSpace S] {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂]
    [Fintype F] {E₁ E₂ E : Type w} {T₁ : IdealTriangulation S₁ F₁ E₁}
    {T₂ : IdealTriangulation S₂ F₂ E₂} {T : IdealTriangulation S F E} (G : Gluing T₁ T₂ T)
    (ω : ℂˣ) :
    Skein.ChekhovFock ℂ ω T.side →ₐ[ℂ]
      Skein.ChekhovFock ℂ ω T₁.side ⊗[ℂ] Skein.ChekhovFock ℂ ω T₂.side :=
  Skein.QuantumTorus.mapTensor (LinearMap.funLeft ℤ ℤ G.edgeMap₁).toAddMonoidHom
    (LinearMap.funLeft ℤ ℤ G.edgeMap₂).toAddMonoidHom fun a b => (G.edgeForm_eq a b).symm

/-- The *self-gluing embedding* of Chekhov–Fock algebras for a non-zero complex number `ω`.  Let
`G` exhibit the triangulated surface `(S, T)` as the triangulated surface `(S₁, T₁)` with two
different boundary edges `e₁` and `e₂` glued to each other.  This is the algebra map `Φ` from
the Chekhov–Fock algebra of `T` to the Chekhov–Fock algebra of `T₁` that sends the Weyl ordered
monomial with exponent `k` on the edges of `T` to the Weyl ordered monomial whose exponent is
`k` read on the edges of `T₁`.  So its values on the generators of the edges of `T` are the
following.

* For the edge `e` made of the two glued edges: `Φ Z_e` is the Weyl ordered product
  `ω ^ (-σ e₁ e₂) • (Z_{e₁} * Z_{e₂})` of the generators of `e₁` and `e₂`, with `σ` the
  commutation exponents of `T₁`.
* For an edge that comes from another edge `e'` of `T₁`: `Φ Z_e = Z_{e'}`.

The map is injective, and when `T` has finitely many edges it is the only algebra map with
these values on the generators.

See more: bonahon-wong-representations-I p.16
Convention: the glued triangulation and the quotient map are the data `G`; Φ is given on all Weyl monomials, exponents read along the edge map of `G`, which is (1'), (2') on generators; every triangulation with finitely many faces, without the source's conditions of connectedness and Euler characteristic. -/
noncomputable def SelfGluing.chekhovFockEmbedding {S₁ S : Type u} [TopologicalSpace S₁]
    [TopologicalSpace S] {F₁ F : Type v} [Fintype F₁] [Fintype F] {E₁ E : Type w}
    {T₁ : IdealTriangulation S₁ F₁ E₁} {T : IdealTriangulation S F E} (G : SelfGluing T₁ T)
    (ω : ℂˣ) :
    Skein.ChekhovFock ℂ ω T.side →ₐ[ℂ] Skein.ChekhovFock ℂ ω T₁.side :=
  Skein.QuantumTorus.map (LinearMap.funLeft ℤ ℤ G.edgeMap).toAddMonoidHom
    fun a b => (G.edgeForm_eq a b).symm

end Surface.IdealTriangulation
