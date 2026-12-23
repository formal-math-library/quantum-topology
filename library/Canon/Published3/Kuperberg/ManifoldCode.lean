/-
Heegaard diagrams with redundant circles in an oriented 3-manifold, and their crossing codes.
-/
import Canon.Manifold3.HeegaardCode
import Canon.Published3.Kuperberg.CrossingCode

/-!
# The crossing code of a Heegaard diagram in a 3-manifold

Let `(H₁, H₂)` be a Heegaard splitting of a closed oriented 3-manifold.  The circles of a Heegaard
diagram on it may be more than the genus; the diagram is then a minimal one together with redundant
circles.  When the circles are parametrised, the angles at the crossings and the signs give the
crossing code of the diagram.

## Main definitions

* `Published3.IsExtendedDiagram o g H₁ H₂ α β`: lower circles `α` and upper circles `β` form a
  Heegaard diagram, perhaps with redundant circles.
* `Published3.CrossingCode.IsCodeOf C o g H₁ H₂ α β`: the code `C` records this diagram.
* `Published3.CrossingCode.Presents C o g`: the code `C` records a diagram of the manifold.
-/

open scoped Manifold ContDiff Real
open Function Set Topology

namespace Published3

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {m n : ℕ} {X : Type*}

/-- The lower circles `α` and the upper circles `β` form a **Heegaard diagram, perhaps with
redundant circles**, on the Heegaard splitting `(H₁, H₂)` of genus `g` of a manifold with
orientation `o`. The circles of each family are simple closed curves on the Heegaard surface and
disjoint from one another, the lower circles cross the upper ones transversely, and `g` circles of
each family already form a Heegaard diagram, so that the others are redundant.

See more: kuperberg-noninvolutory-hopf p.7
Convention: instead of asking that the circles of a family cut the surface into planar pieces and bound discs in their handlebody, we ask for a minimal diagram among them, as the source's remark on redundant circles allows. -/
def IsExtendedDiagram (o : Manifold.Orientation I M) (g : ℕ) (H₁ H₂ : Set M)
    (α : Fin m → Circle → M) (β : Fin n → Circle → M) : Prop :=
  IsEmbedding (uncurry α) ∧ IsEmbedding (uncurry β) ∧
  range (uncurry α) ⊆ H₁ ∩ H₂ ∧ range (uncurry β) ⊆ H₁ ∩ H₂ ∧
  (∃ (s : Fin g → Fin m) (t : Fin g → Fin n),
    Manifold3.IsHeegaardDiagram g H₁ H₂ (α ∘ s) (β ∘ t)) ∧
  ∀ i j u v, α i u = β j v → ∃ ε, Manifold3.IsHeegaardCrossing o H₁ H₂ (α i) (β j) u v ε

namespace CrossingCode

/-- `C` is **the crossing code of the Heegaard diagram** `(α, β)` on the Heegaard splitting
`(H₁, H₂)` of genus `g`, in a manifold with orientation `o`. The crossings are the common points of
the lower and the upper circles. They have the signs given by the code, and the code lists those on
a circle in the order in which the circle meets them after its base point, the image of `1`. No base
point is a crossing.

See more: kuperberg-noninvolutory-hopf p.7
See more: kuperberg-noninvolutory-hopf p.9
Convention: the parametrisation of a circle gives its direction and its base point; the surface is oriented by the normal from the lower to the upper side. -/
def IsCodeOf (C : CrossingCode m n X) (o : Manifold.Orientation I M) (g : ℕ) (H₁ H₂ : Set M)
    (α : Fin m → Circle → M) (β : Fin n → Circle → M) : Prop :=
  IsExtendedDiagram o g H₁ H₂ α β ∧
  ∃ s t : X → ℝ, (∀ x, s x ∈ Ioo 0 (2 * π) ∧ t x ∈ Ioo 0 (2 * π)) ∧
    (∀ i, (C.lower i).Pairwise fun x y => s x < s y) ∧
    (∀ j, (C.upper j).Pairwise fun x y => t x < t y) ∧
    (∀ i j, ∀ x ∈ C.lower i, x ∈ C.upper j →
      Manifold3.IsHeegaardCrossing o H₁ H₂ (α i) (β j) (Circle.exp (s x)) (Circle.exp (t x))
        (C.sign x)) ∧
    ∀ i j u v, α i u = β j v → ∃ x ∈ C.lower i, x ∈ C.upper j ∧ Circle.exp (s x) = u

/-- The code `C` **presents** the closed 3-manifold `M` with its orientation `o`: it is the crossing
code of a Heegaard diagram of genus `g` of `M`, perhaps with redundant circles.

See more: kuperberg-noninvolutory-hopf p.7 -/
def Presents (C : CrossingCode m n X) (o : Manifold.Orientation I M) (g : ℕ) : Prop :=
  ∃ (H₁ H₂ : Set M) (α : Fin m → Circle → M) (β : Fin n → Circle → M), C.IsCodeOf o g H₁ H₂ α β

end CrossingCode

end Published3
