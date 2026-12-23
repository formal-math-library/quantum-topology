/-
Heegaard diagrams of an oriented link in a three-manifold.
-/
import Canon.FloerAnalysis.Moves
import Canon.Manifold3.LinkDiagram
import Canon.Published2.LinkFloer.Diagram

/-!
# Diagrams of a link in a three-manifold

A Heegaard diagram `(Σ, α, β, w, z)` with `k` basepoints of each kind on an abstract surface is a
diagram of an oriented link in a three-manifold when the surface can be embedded as a Heegaard
surface on which the circles and the basepoints form a Heegaard diagram compatible with the link.
The basepoints are labelled in pairs `w i`, `z i` on the same component of the link.

## Main definitions

* `Published2.LinkFloer.LinkDiagram.IsLinkDiagramOf D o L c`: the diagram `D` is a diagram of the
  link `L`, with the pair number `i` of basepoints on the component `c i`.
-/

open Set

open scoped Manifold ContDiff

namespace Published2.LinkFloer.LinkDiagram

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- The diagram `D = (Σ, α, β, w, z)` is a *diagram of the oriented link* `L` in the oriented
three-manifold `(M, o)`, with the basepoints `w i` and `z i` on the component `c i` of `L`.

There are a Heegaard splitting `(H₁, H₂)` of `M` and an embedding `ι` of `Σ` onto the Heegaard
surface, oriented as the boundary of `H₁`, that takes the circles and the basepoints of `D` to a
Heegaard diagram compatible with `L`: the lower circles bound discs in `H₁` and the upper circles
in `H₂`, and `L` meets the surface in the basepoints, passes from `H₁` to `H₂` at the points `w`
and back at the points `z`.  A component may carry several pairs of basepoints.

See more: manolescu-ozsvath-sarkar-combinatorial p.13 ; manolescu-ozsvath-sarkar-combinatorial p.7
Convention: any oriented three-manifold, the sphere in the source; the `k` pairs of basepoints are numbered through, and `c` tells their components, which the source writes into the labels `(i, j)`. -/
def IsLinkDiagramOf (D : LinkDiagram) (o : Manifold.Orientation (𝓡 3) M) {l : ℕ}
    (L : Knot.Link (𝓡 3) M l) (c : Fin D.k → Fin l) : Prop :=
  ∃ (H₁ H₂ : Set M) (ι : D.Surface → M),
    HeegaardFloer.IsComplexHeegaardDiagram o D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) ι ∧
    Manifold3.IsLinkDiagram D.genus D.k H₁ H₂
      (fun i => ι ∘ D.lower (Fin.cast D.genus_add_k_sub_one i))
      (fun i => ι ∘ D.upper (Fin.cast D.genus_add_k_sub_one i)) (ι ∘ D.w) (ι ∘ D.z) L ∧
    ∀ i, ι (D.w i) ∈ range (L (c i)) ∧ ι (D.z i) ∈ range (L (c i))

end Published2.LinkFloer.LinkDiagram
