import Canon.Published2.LocalCoefficients.Cochains
import Canon.Published2.LocalCoefficients.Tensor

/-!
# The cup product with local coefficients

Two cochains with coefficients in systems `L` and `M` on the same space have a cup product.  On a
simplex the first cochain is evaluated on the front face and the second one on the back face.  The
two values are paired by a bilinear pairing of the two systems with values in a third system `N`.

## Main definition

* `Published2.LocalCoefficients.cup B h`: the cup product of `p`-cochains with `q`-cochains for the
  pairing `B`, for `p + q = n`.
-/

universe u v w w'

open CategoryTheory
open scoped TensorProduct

noncomputable section

namespace Published2.LocalCoefficients

variable {R : Type v} [CommRing R] {X : Type u} [TopologicalSpace X]
  {L : LocalSystem.{u, v, w} R X} {M : LocalSystem.{u, v, w'} R X}
  {N : LocalSystem.{u, v, max w w'} R X}

/-- The **cup product** of cochains with local coefficients, for a bilinear pairing of the systems
`L` and `M` with values in `N`, given as a map `B` from `L ⊗ M` to `N`.  Let `a` be a `p`-cochain
with coefficients in `L` and `b` a `q`-cochain with coefficients in `M`.  On a singular simplex `σ`
of dimension `n = p + q` the product has the value `B (a(σ') ⊗ b(σ''))`.  Here `σ'` is the front
`p`-face of `σ`, spanned by the vertices `0, …, p`, and `σ''` the back `q`-face, spanned by the
vertices `p, …, n`; the value on `σ''` is transported from the vertex `p` to the vertex `0` inside
`σ`.

See more: goldman-invariant-functions p.12
See more: goldman-invariant-functions p.13
Original citation: Davis, Kirk (2001), Lecture Notes in Algebraic Topology, p.78.
See more: Friedl, Nagel, Orson, Powell, A survey of the foundations of four-manifold theory in the
topological category, arXiv:1910.07372, §A.2, Lemma A.11; Friedl, Algebraic topology I-VI
Convention: the source has flat vector bundles and smooth simplices; no sign is put in front, so the coboundary of a product is `δa ∪ b + (-1)ᵖ a ∪ δb`. -/
def cup (B : tensor L M ⟶ N) {p q n : ℕ} (h : p + q = n) :
    Cochain L p →ₗ[R] Cochain M q →ₗ[R] Cochain N n :=
  LinearMap.mk₂ R
    (fun a b σ => (TensorProduct.mk R _ _).compr₂ (B.app ⟨σ (stdSimplex.vertex 0)⟩).hom
      (coalong L (simplexMap fun i => ⟨i, by omega⟩) a σ)
      (coalong M (simplexMap fun i => ⟨p + i, by omega⟩) b σ))
    (fun a a' b => funext fun σ => by
      rw [map_add, Pi.add_apply, map_add]
      rfl)
    (fun r a b => funext fun σ => by
      rw [map_smul, Pi.smul_apply, map_smul]
      rfl)
    (fun a b b' => funext fun σ => by
      rw [map_add, Pi.add_apply, map_add]
      rfl)
    (fun r a b => funext fun σ => by
      rw [map_smul, Pi.smul_apply, map_smul]
      rfl)

end Published2.LocalCoefficients
