/-
Markings of a Heegaard splitting of an oriented 3-manifold.
-/
import Canon.Casson.Heegaard

/-!
# Markings of a Heegaard splitting

Let `(H₁, H₂)` be a Heegaard splitting of genus `g` of an oriented 3-manifold.  A marking names the
three fundamental groups of the splitting: standard generators of the group of the Heegaard surface
`H₁ ∩ H₂`, with one relation, and free generators of the groups of the two handlebodies.  The
relation does not see the orientation of the surface, which is that of the boundary of `H₁`: the
mirror image of standard generators satisfies it too.  So a marking also asks that the first pair of
standard generators crosses positively.

In the three systems of generators, the map from the first homology of the surface to that of the
two handlebodies is an integer matrix.

## Main definitions

* `Published2.Casson.CrossPositively o α β`: two loops on the surface cross once, positively.
* `Published2.Casson.HeegaardMarking o hs`: the markings.
* `Published2.Casson.HeegaardMarking.homologyMatrix m`: the matrix.
-/

open scoped Manifold ContDiff unitInterval Topology

namespace Published2.Casson

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M]

/-- Two elements `α`, `β` of the fundamental group of the surface `H₁ ∩ H₂` **cross positively**:
they are the classes of loops `p`, `q` that meet only at the base point, and there `q` crosses `p`
from right to left.

The crossing is read in a chart `ψ` of the oriented 3-manifold, centred at the base point, in which
the surface is the plane of the first two coordinates and the third one points out of `H₁`.  The
loop `p` leaves the base point along the positive first axis and comes back along the negative one,
and `q` does the same along the second axis.

See more: standard notion (S. Akbulut and J. McCarthy, Casson's invariant for oriented homology 3-spheres, 1990)
Convention: the surface is oriented as the boundary of `H₁`, outward normal first, so the intersection number `α · β` is `1`. -/
def CrossPositively (o : Manifold.Orientation (𝓡 3) M) {H₁ H₂ : Set M} {x₀ : ↥(H₁ ∩ H₂)}
    (α β : FundamentalGroup ↥(H₁ ∩ H₂) x₀) : Prop :=
  ∃ (ψ : EuclideanSpace ℝ (Fin 3) → M) (p q : Path x₀ x₀),
    Casson.IsCassonOrientation.IsDiscChart o H₁ H₂ ψ ∧ ψ 0 = x₀ ∧
    FundamentalGroup.fromPath (.mk p) = α ∧ FundamentalGroup.fromPath (.mk q) = β ∧
    (∀ s t : I, p s = q t → (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) ∧
    ∀ᶠ t in 𝓝[>] (0 : I), ∃ a > 0, ∃ b > 0, ∃ c > 0, ∃ d > 0,
      (p t : M) = ψ !₂[a, 0, 0] ∧ (p.symm t : M) = ψ !₂[-b, 0, 0] ∧
        (q t : M) = ψ !₂[0, c, 0] ∧ (q.symm t : M) = ψ !₂[0, -d, 0]

/-- A **marking** of the Heegaard splitting `(H₁, H₂)` of genus `g` of an oriented 3-manifold: a
base point on the Heegaard surface `H₁ ∩ H₂`, standard generators `a i`, `b i` of the fundamental
group of the surface, of which the first two cross positively, and free generators of the
fundamental groups of the two handlebodies.

See more: standard notion (S. Akbulut and J. McCarthy, Casson's invariant for oriented homology 3-spheres, 1990)
Convention: the relation of the standard generators is `⁅a 0, b 0⁆ ⋯ ⁅a (g - 1), b (g - 1)⁆ = 1`, in the product of Mathlib's fundamental group; the surface is oriented as the boundary of `H₁`; in genus zero there is no first pair. -/
structure HeegaardMarking [T2Space M] (o : Manifold.Orientation (𝓡 3) M) {g : ℕ} {H₁ H₂ : Set M}
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) where
  /-- The base point, on the Heegaard surface. -/
  base : ↥(H₁ ∩ H₂)
  /-- The first elements of the pairs of standard generators. -/
  a : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) base
  /-- The second elements of the pairs of standard generators. -/
  b : Fin g → FundamentalGroup ↥(H₁ ∩ H₂) base
  /-- They are standard generators. -/
  isStandardGenerators : SU2Rep.IsStandardGenerators a b
  /-- The first pair crosses positively. -/
  crossPositively (h : 0 < g) : CrossPositively o (a ⟨0, h⟩) (b ⟨0, h⟩)
  /-- Free generators of the group of the first handlebody. -/
  fst : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₁ ⟨base, base.2.1⟩)
  /-- Free generators of the group of the second handlebody. -/
  snd : FreeGroupBasis (Fin g) (FundamentalGroup ↥H₂ ⟨base, base.2.2⟩)

/-- The integer matrix, in the generators of a marking, of the map `H₁(Σ) → H₁(H₁) ⊕ H₁(H₂)` from
the first homology of the Heegaard surface `Σ = H₁ ∩ H₂` to that of the two handlebodies.  The
columns belong to the generators `a 0, b 0, a 1, b 1, …` of the surface; a column lists the exponent
sums of the generator in the free generators of the first handlebody, then those in the free
generators of the second one.

See more: abouzaid-manolescu-sheaf-theoretic-model p.15
See more: standard textbooks
See more: standard notion (S. Akbulut and J. McCarthy, Casson's invariant for oriented homology 3-spheres, 1990)
Convention: the symplectic order of the generators of the surface and the first handlebody before the second one, as for the orientations of the second source; the matrix is formed for every closed 3-manifold, not only for homology spheres, where it is invertible. -/
noncomputable def HeegaardMarking.homologyMatrix [T2Space M] {o : Manifold.Orientation (𝓡 3) M}
    {g : ℕ} {H₁ H₂ : Set M} {hs : Manifold3.IsHeegaardSplitting g H₁ H₂}
    (m : HeegaardMarking o hs) : Matrix (Fin (2 * g)) (Fin (2 * g)) ℤ :=
  let generator (s : Fin (2 * g)) : FundamentalGroup ↥(H₁ ∩ H₂) m.base :=
    let k := finProdFinEquiv.symm (s.cast (Nat.mul_comm 2 g))
    ![m.a k.1, m.b k.1] k.2
  Casson.IsCassonOrientation.homologyMatrix generator m.fst m.snd
    (FundamentalGroup.map (.inclusion Set.inter_subset_left) m.base)
    (FundamentalGroup.map (.inclusion Set.inter_subset_right) m.base)

end Published2.Casson
