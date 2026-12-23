/-
The embeddings of Chekhov–Fock algebras induced by gluings of triangulated surfaces.
-/
import Canon.Skein.ChekhovFock
import Canon.Lemmas.QuantumTrace.TorusMap
import Canon.Lemmas.Skein.QuantumTorusLattice
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Chekhov–Fock algebras under gluing

When a triangulated surface is obtained by gluing two triangulated surfaces along a boundary edge
of each, the Chekhov–Fock algebra of the glued triangulation embeds in the tensor product of the
Chekhov–Fock algebras of the two pieces: the generator of the glued edge goes to the tensor
product of the generators of the two glued edges, and the generator of any other edge to the
generator of the edge it comes from, in its factor.  The embedding carries the balanced
subalgebra into the tensor product of the balanced subalgebras.  When a triangulated surface is
obtained by gluing one triangulated surface to itself along two boundary edges, its balanced
Chekhov–Fock algebra embeds in the balanced Chekhov–Fock algebra of that surface.  In both cases
a Weyl ordered monomial goes to the Weyl ordered monomial, or the tensor product of the two Weyl
ordered monomials, whose exponents are the exponents of the images of the edges.  These are the
embeddings in which the State Sum Property of the quantum trace of Bonahon and Wong is read.

## Main definitions

* `Surface.IdealTriangulation.Gluing.chekhovFockHom G w`: the embedding for a gluing of two
  surfaces.
* `Surface.IdealTriangulation.SelfGluing.balancedHom G w`: the embedding of balanced algebras
  for a self-gluing.
-/

open scoped TensorProduct

namespace Surface.IdealTriangulation

universe u v w

variable {S₁ S₂ S : Type u} [TopologicalSpace S₁] [TopologicalSpace S₂] [TopologicalSpace S]
  {F₁ F₂ F : Type v} [Fintype F₁] [Fintype F₂] [Fintype F] {E₁ E₂ E : Type w}
  {T₁ : IdealTriangulation S₁ F₁ E₁} {T₂ : IdealTriangulation S₂ F₂ E₂}
  {T : IdealTriangulation S F E} {R : Type*} [CommRing R]

/-- The canonical embedding of Chekhov–Fock algebras induced by a gluing `G` of two triangulated
surfaces `(S₁, T₁)` and `(S₂, T₂)` into `(S, T)`: the algebra map `Φ` from the Chekhov–Fock
algebra of `T` to the tensor product of the Chekhov–Fock algebras of `T₁` and `T₂` that sends
the Weyl ordered monomial with exponent `k : E → ℤ` to the tensor product of the Weyl ordered
monomials with exponents `k ∘ G.edgeMap₁` and `k ∘ G.edgeMap₂`.

So `Φ Z_e = Z_{e₁} ⊗ Z_{e₂}` for the generator of the glued edge `e`, which comes from the edge
`e₁` of `T₁` and the edge `e₂` of `T₂`; `Φ Z_e = Z_{e'} ⊗ 1` for an edge that comes from an
edge `e'` of `T₁` only, and `Φ Z_e = 1 ⊗ Z_{e'}` for an edge that comes from an edge `e'` of
`T₂` only.  These values determine `Φ`.  The map is injective, and it carries the balanced
subalgebra of `T` into the tensor product of the balanced subalgebras of `T₁` and `T₂`.

See more: bonahon-wong-representations-I p.16
Convention: `R` is any commutative ring and `w` any unit of it, the source taking `R = ℂ`. -/
noncomputable def Gluing.chekhovFockHom (G : Gluing T₁ T₂ T) (w : Rˣ) :
    Skein.ChekhovFock R w T.side →ₐ[R]
      Skein.ChekhovFock R w T₁.side ⊗[R] Skein.ChekhovFock R w T₂.side :=
  Skein.QuantumTorus.mapTensor (LinearMap.funLeft ℤ ℤ G.edgeMap₁).toAddMonoidHom
    (LinearMap.funLeft ℤ ℤ G.edgeMap₂).toAddMonoidHom fun a b => (G.edgeForm_eq a b).symm

/-- The embedding of balanced Chekhov–Fock algebras induced by a self-gluing `G` of a
triangulated surface `(S₁, T₁)` into `(S, T)`: the algebra map from the balanced algebra of `T`
to the balanced algebra of `T₁` that sends the Weyl ordered monomial with balanced exponent
`k : E → ℤ` to the Weyl ordered monomial with exponent `k ∘ G.edgeMap`.

So the generator `Z_e` of the glued edge contributes the Weyl ordered product of the generators
of the two glued edges, `w ^ (-σ) • (Z_{e₁} * Z_{e₂})` with `σ` the value of the edge form on
the two edges, and the generator of any other edge contributes the generator of the edge it
comes from. The map is injective: through it the balanced algebra of `T` is contained in the
balanced algebra of `T₁`.

See more: korinman-stated-skein-survey p.18 ; bonahon-wong-quantum-traces p.14 ; bonahon-wong-representations-I p.16
Convention: defined on the balanced subalgebras; `R` is any commutative ring and `w` any unit of it, the sources taking `R = ℂ`. -/
noncomputable def SelfGluing.balancedHom (G : SelfGluing T₁ T) (w : Rˣ) :
    Skein.ChekhovFock.balanced w T.side →ₐ[R] Skein.ChekhovFock.balanced w T₁.side :=
  ((Skein.QuantumTorus.latticeEquiv w (edgeForm T₁.side)
        (balancedExponents T₁.side)).toAlgHom.comp
    (Skein.QuantumTorus.map G.balancedPullback G.restrict_edgeForm_eq)).comp
    (Skein.QuantumTorus.latticeEquiv w (edgeForm T.side) (balancedExponents T.side)).symm.toAlgHom

end Surface.IdealTriangulation
