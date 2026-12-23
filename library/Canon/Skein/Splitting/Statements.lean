/-
Statements of the splitting theorem for stated skein algebras and of the triangular
decomposition.
-/
import Canon.Skein.Splitting
import Canon.Surface.IdealTriangle
import Canon.Surface.IdealTriangulation.FaceMapFamily
import Canon.Surface.PuncturedBordered
import Canon.Surface.IdealTriangulation.Smooth

/-!
# Splitting stated skein algebras: statements

Lê's splitting theorem: cutting a punctured bordered surface along an ideal arc embeds its
stated skein algebra into that of the cut surface, by the sum over the lifts of a tangle, and
cuts along disjoint arcs commute.  Cutting along all the edges of an ideal triangulation embeds
the stated skein algebra into the tensor product of the stated skein algebras of the faces.
-/

open scoped Manifold ContDiff TensorProduct

universe u v w

namespace Skein

/-- **Splitting theorem** for stated skein algebras.  Let `R` be a commutative ring and `r` a
unit of `R`, in the role of the square root of the quantum parameter.

(a), (b): let `S₀` be a punctured bordered surface, smooth and oriented, and let the oriented
surface `S` be obtained from `S₀` by gluing two different boundary edges `a` and `b` of `S₀`
to each other, with the projection `pr : S₀ → S`; thus `pr '' a` is an ideal arc in the interior
of `S` and `S₀` is the result of cutting `S` along it.  Then there is exactly one homomorphism
of `R`-algebras `θ` from the stated skein algebra of `S` to the stated skein algebra of `S₀`
that sends the class of every stated tangle vertically transverse to the arc to the sum of the
classes of its lifts; and `θ` is injective.

(c): let `a₁`, `b₁`, `a₂`, `b₂` be boundary edges of a punctured bordered surface `S`, let `S₁`
be `S` with `a₁` glued to `b₁`, let `S₂` be `S` with `a₂` glued to `b₂`, and let `S₁₂` be
obtained both from `S₁` by gluing the images of `a₂` and `b₂` and from `S₂` by gluing the images
of `a₁` and `b₁`, the two composite projections from `S` to `S₁₂` being equal; thus the images
of `a₁` and of `a₂` are two disjoint ideal arcs in the interior of `S₁₂`, and `S` is the result
of cutting `S₁₂` along both.  Then the two composites of splitting homomorphisms from the
stated skein algebra of `S₁₂` to that of `S`, through `S₁` and through `S₂`, are equal: cutting
along two disjoint ideal arcs can be done in either order.

Catalogue: qt-thm-splitting-homomorphism-theorem-for-stated-skein-algebras

Convention: the cut surface is the given one and the surface containing the arc is its quotient by the gluing of two boundary edges, which is how the sources set up cutting along an ideal arc; surfaces are thickened by the whole real line.
First proved or stated (we believe): Lê (2018), Triangular decomposition of skein algebras. -/
theorem splitting_homomorphism (R : Type v) [CommRing R] (r : Rˣ) :
    (∀ (S₀ S : Type u) [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
        [IsManifold (𝓡∂ 2) ∞ S₀] [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
        [IsManifold (𝓡∂ 2) ∞ S] (o₀ : Manifold.Orientation (𝓡∂ 2) S₀)
        (o : Manifold.Orientation (𝓡∂ 2) S) (a b : Set S₀) (pr : S₀ → S),
        Surface.IsPuncturedBordered o₀ → Surface.IsEdgeGluing o₀ o a b pr →
        ∃ θ : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r,
          IsSplittingHom a b pr θ ∧ Function.Injective θ ∧
          ∀ θ' : StatedSkein o R r →ₐ[R] StatedSkein o₀ R r,
            IsSplittingHom a b pr θ' → θ' = θ) ∧
    ∀ (S S₁ S₂ S₁₂ : Type u) [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
      [IsManifold (𝓡∂ 2) ∞ S] [TopologicalSpace S₁] [ChartedSpace (EuclideanHalfSpace 2) S₁]
      [IsManifold (𝓡∂ 2) ∞ S₁] [TopologicalSpace S₂] [ChartedSpace (EuclideanHalfSpace 2) S₂]
      [IsManifold (𝓡∂ 2) ∞ S₂] [TopologicalSpace S₁₂] [ChartedSpace (EuclideanHalfSpace 2) S₁₂]
      [IsManifold (𝓡∂ 2) ∞ S₁₂] (o : Manifold.Orientation (𝓡∂ 2) S)
      (o₁ : Manifold.Orientation (𝓡∂ 2) S₁) (o₂ : Manifold.Orientation (𝓡∂ 2) S₂)
      (o₁₂ : Manifold.Orientation (𝓡∂ 2) S₁₂) (a₁ b₁ a₂ b₂ : Set S) (p₁ : S → S₁) (p₂ : S → S₂)
      (q₁ : S₁ → S₁₂) (q₂ : S₂ → S₁₂),
      Surface.IsPuncturedBordered o →
      Surface.IsEdgeGluing o o₁ a₁ b₁ p₁ → Surface.IsEdgeGluing o o₂ a₂ b₂ p₂ →
      Surface.IsEdgeGluing o₁ o₁₂ (p₁ '' a₂) (p₁ '' b₂) q₁ →
      Surface.IsEdgeGluing o₂ o₁₂ (p₂ '' a₁) (p₂ '' b₁) q₂ → q₁ ∘ p₁ = q₂ ∘ p₂ →
      ∀ (θ₁ : StatedSkein o₁ R r →ₐ[R] StatedSkein o R r)
        (θ₂ : StatedSkein o₂ R r →ₐ[R] StatedSkein o R r)
        (η₁ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₁ R r)
        (η₂ : StatedSkein o₁₂ R r →ₐ[R] StatedSkein o₂ R r),
        IsSplittingHom a₁ b₁ p₁ θ₁ → IsSplittingHom a₂ b₂ p₂ θ₂ →
        IsSplittingHom (p₁ '' a₂) (p₁ '' b₂) q₁ η₁ →
        IsSplittingHom (p₂ '' a₁) (p₂ '' b₁) q₂ η₂ →
        θ₁.comp η₁ = θ₂.comp η₂ := sorry

/-- **Triangular decomposition** of the stated skein algebra.  Let `R` be a commutative ring and
`r` a unit of `R`, in the role of the square root of the quantum parameter.  Let `D` be an ideal
triangle: a smooth oriented surface with a parametrisation `τ` by the closed triangle minus its
three vertices, smooth up to the sides, that numbers the sides counterclockwise.  Let `S` be a
punctured bordered surface with a smooth ideal triangulation `Δ` whose faces are indexed by `F`,
and let `χ f : D → S` be the characteristic map of the face `f`.

Then there is exactly one homomorphism of `R`-algebras `ρ` from the stated skein algebra of `S`
to the tensor product over `R`, indexed by the faces, of copies of the stated skein algebra of
the triangle, such that the class of every stated tangle vertically transverse to the edges goes
to the sum, over the choices of a state at each point where the tangle crosses an edge, of the
tensor product over the faces of the classes of the pieces of the tangle; and `ρ` is injective.

Moreover `ρ` is the composite of the splitting homomorphisms of gluings that give `S` back from
the disjoint union of its faces.  If no two sides of faces are glued in `Δ`, so that `S` is
itself the disjoint union of its faces, then `ρ` is bijective: the stated skein algebra of a
disjoint union of triangles is the tensor product of those of the triangles.  Otherwise there
are punctured bordered surfaces `X 0, …, X n` as follows.  The surface `X 0` is the disjoint
union of the faces: it has a smooth ideal triangulation `Δ₀` with the same set of faces in which
every side is an edge by itself, so that no two sides are glued, with the characteristic maps
`ι f : D → X 0`, and its triangular decomposition `e` is an isomorphism of algebras from the
stated skein algebra of `X 0` onto the tensor product.  Each `X (i + 1)` is obtained from `X i`
by gluing two boundary edges `a i` and `b i`, with the projection `p i` and the splitting
homomorphism `θ i`, and `S` is obtained from `X n` by gluing its boundary edges `a n` and `b n`,
with the projection `pS` and the splitting homomorphism `θS`.  The composite projection from
`X 0` to `S` restricts to `χ f` on the face `f`.  And `ρ` is `e` after the composite
`θ 0 ∘ ⋯ ∘ θ (n - 1) ∘ θS`.  Here `q i : X i → S` are the composite projections and `σ i`, from
the stated skein algebra of `S` to that of `X i`, the composites of the splitting homomorphisms
`θ i, …, θ (n - 1), θS`.

Catalogue: qt-cor-triangular-decomposition-of-a-stated-skein-algebra

Convention: every face is read on one copy of the ideal triangle, so the tensor product is a tensor power; the map is fixed by the explicit formula, and a chain of gluings giving the surface back from its faces is asserted to exist, with the map as the composite of its splitting homomorphisms.
First proved or stated (we believe): Lê (2018), Triangular decomposition of skein algebras. -/
theorem triangular_decomposition (R : Type v) [CommRing R] (r : Rˣ) {F : Type w} {E : Type*}
    {D : Type u} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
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
          ρ = e.toAlgHom.comp (σ 0)) := sorry

end Skein
