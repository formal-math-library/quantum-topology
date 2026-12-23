/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Naturality.FlatModel
import Canon.Lemmas.Skein.Closure.Span
import Canon.Lemmas.Skein.SplittingChain
import Canon.Skein.Splitting.Statements

/-!
# Splitting stated skein algebras: proofs

The triangular decomposition of `Canon.Skein.Splitting.Statements` is proved: cutting a
punctured bordered surface along all the edges of an ideal triangulation embeds its stated
skein algebra in the tensor product of the stated skein algebras of the faces.

* The homomorphism is the composite of the splitting maps of the glued edges
  (`Skein.exists_isIteratedSplitting`), which is the triangular decomposition
  (`Skein.IsIteratedSplitting.isTriangularDecomposition`) and the only one
  (`Skein.IsTriangularDecomposition.eq`).
* It is injective (`Skein.IsTriangularDecomposition.injective_of_forall_ofSide`,
  `Skein.IsTriangularDecomposition.injective_ofSide`): the stated skein module of a glued space
  of ideal triangles is spanned by plus normal stated tangles of pairwise different types, and
  the images of these have pairwise different leading terms.
* For a disjoint union of triangles it is bijective
  (`Skein.IsIteratedSplitting.bijective_of_injective`), and otherwise it comes with a chain of
  gluings of two boundary edges (`Skein.exists_chain_of_isIteratedSplitting`).
-/

open scoped Manifold ContDiff TensorProduct
open Function

universe u v w

namespace Skein

open Surface Surface.IdealTriangulation

/-- **Triangular decomposition** of the stated skein algebra (Lê, *Triangular decomposition of
skein algebras*, §3.3, (32)): for a punctured bordered surface `S` with a smooth ideal
triangulation `Δ`, the faces being read on one ideal triangle, there is exactly one
homomorphism of algebras `ρ` from the stated skein algebra of `S` to the tensor power of the
stated skein algebra of the triangle which sends the class of a stated tangle transverse to the
edges to the sum of the tensor products of the classes of its pieces, over the states at the
points where it crosses the edges; `ρ` is injective; it is bijective if no two sides are glued,
and otherwise it is the isomorphism for the disjoint union of the faces after the composite of
the splitting homomorphisms of a chain of gluings of two boundary edges which gives `S` back.

Route: the published proof is one line.  Theorem 3.1 of the source gives, for the gluing of
two boundary edges, the splitting homomorphism with its formula, part (a), and its injectivity,
part (b), whose proof uses the basis of the stated skein module of Theorem 2.11 and the leading
terms of §2.12; `ρ_Δ` is the composite over the gluings which give `S` back from the disjoint
union of its faces, and the stated skein algebra of a disjoint union is the tensor product.
* For Theorem 3.1 (a) and the composite: `Skein.exists_isIteratedSplitting` composes the
  splitting maps of the glued edges, each given by the cut theorem
  `Skein.IsWallCut.existsUnique_linearMap_finsum_lifts`, by induction on the number of glued
  edges.  The composite has the formula of the statement
  (`Skein.IsIteratedSplitting.isTriangularDecomposition`), which determines it
  (`Skein.IsTriangularDecomposition.eq`).
* For the chain of gluings: `Skein.exists_chain_of_isIteratedSplitting` lists the surfaces
  between the disjoint union of the faces and `S`, with the gluings
  (`Surface.IdealTriangulation.SelfGluing.isEdgeGluing`) and their splitting homomorphisms;
  these surfaces are punctured bordered because they have smooth ideal triangulations
  (`Surface.IdealTriangulation.IsSmooth.isPuncturedBordered`).
* For the disjoint union of the faces: `Skein.IsIteratedSplitting.bijective_of_injective`, from
  `Skein.StatedSkein.bijective_of_tprod_boundaryPart`.

Departure: part (b) of Theorem 3.1 is not proved for a single gluing, and Theorem 2.11 is not
used; the injectivity is proved for the composite `ρ_Δ` directly, by leading terms in the
tensor power.
* `Skein.IsTriangularDecomposition.injective_of_forall_ofSide` reduces the surface to the glued
  space of its triangles with the flat structure, by a diffeomorphism which respects the faces.
* `Skein.IsTriangularDecomposition.injective_of_span_isPlusNormal`: `ρ_Δ` is injective as soon
  as the stated skein module is spanned by the classes of plus normal stated tangles
  (`Skein.IsPlusNormal`: transverse to the edges, the pieces in the faces arcs between two
  different sides) of pairwise different types, the type being the numbers of points on the
  inner edges and of ends with the states `+` and `-` on the boundary edges.  After the
  coactions at the sides of the faces and the triangle trace, the image of such a tangle has an
  invertible coefficient at an index which determines the type, and all its other coefficients
  lie lower (`Skein.IsTriangularDecomposition.exists_leadingCoord`).
* `Skein.IsTriangularDecomposition.injective_ofSide` gives such a spanning family for a glued
  space of triangles, by induction on the number of ends of a stated tangle.  The tangle is
  closed up in a surface without boundary, obtained by gluing fans of triangles to the
  boundary sides (`Surface.ClosurePattern`, `Surface.ClosurePattern.exists_closure_tangle`).
  There the plus normal tangles over the multicurves in normal position span the stated skein
  module (`Skein.exists_isPlusNormal_span_eq_top`, from the basis of multicurves of the skein
  module of a surface without boundary).  The terms of the expansion of the closed-up tangle
  have at most as many points on the sides of the fans as the tangle has strands there
  (`Surface.ClosurePattern.tot_le_of_endCount_boundaryPart_eq`, by the leading terms again).
  Cutting the fans off and contracting them by linear forms which read the states of the
  strands (`Surface.ClosurePattern.exists_earForms`,
  `Surface.ClosurePattern.contract_cut_eq_mk`) gives the tangle back as a combination of the
  parts in the surface of these terms; such a part has fewer ends, or its states are sorted on
  every boundary side by the boundary relations, up to tangles with fewer ends
  (`Surface.ClosurePattern.mk_ofParam_mem_of_sorted`), and the sorted parts are plus normal
  tangles determined by their types (`Surface.ClosurePattern.IsMember.eq`). -/
theorem triangular_decomposition_proved (R : Type v) [CommRing R] (r : Rˣ) {F : Type w}
    {E : Type*} {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
    [IsManifold (𝓡∂ 2) ∞ D] (o' : Manifold.Orientation (𝓡∂ 2) D)
    (τ : Surface.IdealTriangulation D Unit (Fin 3)) (hτ : Surface.IsIdealTriangle o' τ)
    {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
    [IsManifold (𝓡∂ 2) ∞ S] (o : Manifold.Orientation (𝓡∂ 2) S)
    (hS : Surface.IsPuncturedBordered o)
    (Δ : Surface.IdealTriangulation S F E) (hΔ : Δ.IsSmooth (𝓡∂ 2) o)
    (χ : F → D → S) (hχ : Δ.IsFaceMapFamily τ χ) :
    ∃ ρ : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
      IsTriangularDecomposition Δ τ ρ ∧ Function.Injective ρ ∧
      (∀ ρ' : StatedSkein o R r →ₐ[R] ⨂[R] _ : F, StatedSkein o' R r,
        IsTriangularDecomposition Δ τ ρ' → ρ' = ρ) ∧
      ((∀ f k f' k', Δ.side f k = Δ.side f' k' → f = f' ∧ k = k') → Function.Bijective ρ) ∧
      ((∃ f k f' k', Δ.side f k = Δ.side f' k' ∧ (f, k) ≠ (f', k')) →
        ∃ (n : ℕ) (X : Fin (n + 1) → Type u) (_ : ∀ i, TopologicalSpace (X i))
          (_ : ∀ i, ChartedSpace (EuclideanHalfSpace 2) (X i))
          (_ : ∀ i, IsManifold (𝓡∂ 2) ∞ (X i))
          (oX : ∀ i, Manifold.Orientation (𝓡∂ 2) (X i))
          (Δ₀ : Surface.IdealTriangulation (X 0) F (F × Fin 3)) (ι : F → D → X 0)
          (e : StatedSkein (oX 0) R r ≃ₐ[R] ⨂[R] _ : F, StatedSkein o' R r)
          (a b : ∀ i, Set (X i)) (p : ∀ i : Fin n, X i.castSucc → X i.succ)
          (pS : X (Fin.last n) → S)
          (θ : ∀ i : Fin n, StatedSkein (oX i.succ) R r →ₐ[R] StatedSkein (oX i.castSucc) R r)
          (θS : StatedSkein o R r →ₐ[R] StatedSkein (oX (Fin.last n)) R r)
          (q : ∀ i, X i → S) (σ : ∀ i, StatedSkein o R r →ₐ[R] StatedSkein (oX i) R r),
          (∀ i, Surface.IsPuncturedBordered (oX i)) ∧
          Δ₀.IsSmooth (𝓡∂ 2) (oX 0) ∧ (∀ f k, Δ₀.side f k = (f, k)) ∧
          Δ₀.IsFaceMapFamily τ ι ∧ IsTriangularDecomposition Δ₀ τ e.toAlgHom ∧
          (∀ i : Fin n, Surface.IsEdgeGluing (oX i.castSucc) (oX i.succ) (a i.castSucc)
            (b i.castSucc) (p i)) ∧
          (∀ i : Fin n, IsSplittingHom (a i.castSucc) (b i.castSucc) (p i) (θ i)) ∧
          Surface.IsEdgeGluing (oX (Fin.last n)) o (a (Fin.last n)) (b (Fin.last n)) pS ∧
          IsSplittingHom (a (Fin.last n)) (b (Fin.last n)) pS θS ∧
          q (Fin.last n) = pS ∧ (∀ i : Fin n, q i.castSucc = q i.succ ∘ p i) ∧
          (∀ f, q 0 ∘ ι f = χ f) ∧
          σ (Fin.last n) = θS ∧ (∀ i : Fin n, σ i.castSucc = (θ i).comp (σ i.succ)) ∧
          ρ = e.toAlgHom.comp (σ 0)) := by
  have _ := hS
  obtain ⟨ρ, hρ⟩ := exists_isIteratedSplitting R r hτ.2.2 hΔ
  refine ⟨ρ, hρ.isTriangularDecomposition,
    hρ.isTriangularDecomposition.injective_of_forall_ofSide
      fun _ _ _ _ _ _ hρ₀ => hρ₀.injective_ofSide,
    fun ρ' hρ' => hρ'.eq hρ.isTriangularDecomposition, fun hside => ?_, fun hglued => ?_⟩
  · exact hρ.bijective_of_injective fun p q hpq =>
      Prod.ext (hside _ _ _ _ hpq).1 (hside _ _ _ _ hpq).2
  · refine exists_chain_of_isIteratedSplitting hρ hχ fun hinj => ?_
    obtain ⟨f, k, f', k', hs, hne⟩ := hglued
    exact hne (hinj (a₁ := (f, k)) (a₂ := (f', k')) hs)

end Skein
