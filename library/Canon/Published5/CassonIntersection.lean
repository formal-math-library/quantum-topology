/-
Casson's intersection number of the representation spaces of a Heegaard splitting.
-/
import Canon.Casson.Heegaard
import Canon.Manifold.CompactIsotopy
import Canon.Manifold.Intersection

/-!
# Casson's intersection number of a Heegaard splitting

Let `(H₁, H₂)` be a Heegaard splitting of genus `g` of an oriented integral homology 3-sphere `M`,
with Heegaard surface `Σ = H₁ ∩ H₂`, oriented as the boundary of `H₁`. For a subset `X` of `M` write
`R*(X)` for the irreducible locus of the `SU(2)`-representation space of its fundamental group.
Restriction of representations maps the two manifolds `R*(H₁)` and `R*(H₂)`, of dimension `3 g - 3`,
into the manifold `R*(Σ)`, of dimension `6 g - 6`. Casson's conventions orient the three manifolds,
so every transverse intersection point of the two images has a sign. When a compactly supported
isotopy of `R*(Σ)` has made the images transverse, the sum of the signs is the intersection number
`⟨R*(H₁), R*(H₂)⟩`. It is minus twice the Casson invariant of `M`.

## Main definitions

* `Published5.Casson.HasLocalSign o hs hx₀ φ q ε`: the images of `R*(H₁)`, moved by `φ`, and of
  `R*(H₂)` meet transversally at the point `q` of `R*(Σ)`, with the sign `ε`.
* `Published5.Casson.HasIntersectionNumber o hs hx₀ n`: some compactly supported isotopy makes the
  two images transverse, with the intersection number `n`.
* `Published5.Casson.intersectionNumber o hs hx₀`: the intersection number `⟨R*(H₁), R*(H₂)⟩`.
-/

open scoped Manifold ContDiff

namespace Published5.Casson

section Restriction

variable {M : Type*} [TopologicalSpace M]

/-- The irreducible locus `R*(X)` of the `SU(2)`-representation space of the fundamental group at
`x` of a subset `X` of `M`. -/
abbrev Locus (X : Set M) {x : M} (hx : x ∈ X) :
    Set (SU2Rep.RepSpace (FundamentalGroup ↥X ⟨x, hx⟩)) :=
  SU2Rep.irreducibleLocus (FundamentalGroup ↥X ⟨x, hx⟩)

/-- The map `r` from `R*(X)` to `R*(Y)`, for a subset `Y` of `X`, is the restriction of
representations: it sends the class of `ρ` to the class of `ρ ∘ i`, where `i` is the homomorphism
of fundamental groups induced by the inclusion of `Y` in `X`. -/
def IsRestriction {X Y : Set M} (h : Y ⊆ X) {x : M} (hx : x ∈ Y)
    (r : Locus X (h hx) → Locus Y hx) : Prop :=
  ∀ c, SU2Rep.RepSpace.IsRestriction
    (FundamentalGroup.map ⟨Set.inclusion h, continuous_inclusion h⟩ ⟨x, hx⟩) c.1 (r c).1

end Restriction

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  {g : ℕ} {H₁ H₂ : Set M} {x₀ : M}

/-- **The local sign of an intersection point** of the representation spaces of the two pieces of
a Heegaard splitting `(H₁, H₂)` of the integral homology sphere `M`, oriented by `o`.  The map `φ`
of `R*(Σ)` to itself, in practice the end of an isotopy, moves the image of `R*(H₁)`.  The
predicate says that `q` is a point of `R*(Σ)` at which the moved image `φ (R*(H₁))` meets the image
of `R*(H₂)` transversally, and that `ε` is the sign of this point: `1` if a positive basis of the
tangent space of `R*(H₁)` followed by one of the tangent space of `R*(H₂)` gives a positive basis
of the tangent space of `R*(Σ)`, and `-1` otherwise, for orientations of the three manifolds that
follow Casson's conventions.

Original citation: Akbulut, McCarthy, Casson's invariant for oriented homology 3-spheres.
See more: Lee, Li, Floer homologies for Lagrangian intersections and instantons, arXiv:math/9506221, §1,
(1.1)
Convention: the first piece comes first; `φ` is its perturbation, the identity if none is needed, and a point has at most one sign if `φ` is injective; reversing the orientations of both R*(H₁) and R*(H₂), which Casson's conventions leave free, does not change the sign; a point that is not a transverse intersection point has no sign, and there are none if M is not an integral homology sphere. -/
def HasLocalSign (o : Manifold.Orientation (𝓡 3) M) (hs : Manifold3.IsHeegaardSplitting g H₁ H₂)
    (hx₀ : x₀ ∈ H₁ ∩ H₂) (φ : Locus (H₁ ∩ H₂) hx₀ → Locus (H₁ ∩ H₂) hx₀)
    (q : Locus (H₁ ∩ H₂) hx₀) (ε : ℤ) : Prop :=
  haveI := hs.hasTraceCharts_fst hx₀.1
  haveI := hs.hasTraceCharts_snd hx₀.2
  haveI := hs.hasTraceCharts_inter hx₀
  ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (Locus H₁ hx₀.1))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (Locus H₂ hx₀.2))
    (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (Locus (H₁ ∩ H₂) hx₀))
    (r₁ : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀) (r₂ : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀)
    (x₁ : Locus H₁ hx₀.1) (x₂ : Locus H₂ hx₀.2),
    Casson.IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS ∧
      IsRestriction Set.inter_subset_left hx₀ r₁ ∧ IsRestriction Set.inter_subset_right hx₀ r₂ ∧
        φ (r₁ x₁) = q ∧ r₂ x₂ = q ∧
          Manifold.intersectionSign o₁ o₂ oS (φ ∘ r₁) r₂ x₁ x₂ = ε ∧ ε ≠ 0

/-- **Casson's intersection number** of a Heegaard splitting `(H₁, H₂)` of the integral homology
sphere `M`, oriented by `o`, as a relation: for orientations that follow Casson's conventions there
is a compactly supported isotopy `ψ` of `R*(Σ)` such that the image of `R*(H₁)`, moved by `ψ 1`, and
the image of `R*(H₂)` are transverse and meet in finitely many points, and their intersection
number is `n`.

Original citation: Akbulut, McCarthy, Casson's invariant for oriented homology 3-spheres.
See more: Lee, Li, Floer homologies for Lagrangian intersections and instantons, arXiv:math/9506221, §1,
(1.1)
Convention: the first piece comes first and is the one moved; the factor of Casson's formula, -1/2 for Σ oriented as ∂H₁, is not part of the number; if M is not an integral homology sphere no integer qualifies. -/
def HasIntersectionNumber (o : Manifold.Orientation (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂) (n : ℤ) : Prop :=
  haveI := hs.hasTraceCharts_fst hx₀.1
  haveI := hs.hasTraceCharts_snd hx₀.2
  haveI := hs.hasTraceCharts_inter hx₀
  ∃ (o₁ : Manifold.Orientation (𝓡 (3 * g - 3)) (Locus H₁ hx₀.1))
    (o₂ : Manifold.Orientation (𝓡 (3 * g - 3)) (Locus H₂ hx₀.2))
    (oS : Manifold.Orientation (𝓡 (6 * g - 6)) (Locus (H₁ ∩ H₂) hx₀))
    (r₁ : Locus H₁ hx₀.1 → Locus (H₁ ∩ H₂) hx₀) (r₂ : Locus H₂ hx₀.2 → Locus (H₁ ∩ H₂) hx₀)
    (ψ : ℝ → Locus (H₁ ∩ H₂) hx₀ ≃ₘ⟮𝓡 (6 * g - 6), 𝓡 (6 * g - 6)⟯ Locus (H₁ ∩ H₂) hx₀),
    Casson.IsCassonOrientation g o H₁ H₂ x₀ hx₀ hs o₁ o₂ oS ∧
      IsRestriction Set.inter_subset_left hx₀ r₁ ∧ IsRestriction Set.inter_subset_right hx₀ r₂ ∧
        Manifold.IsCompactlySupportedIsotopy (𝓡 (6 * g - 6)) ψ ∧
          Manifold.Transverse (𝓡 (3 * g - 3)) (𝓡 (3 * g - 3)) (𝓡 (6 * g - 6)) (ψ 1 ∘ r₁) r₂ ∧
            (Set.range (ψ 1 ∘ r₁) ∩ Set.range r₂).Finite ∧
              Manifold.intersectionNumber o₁ o₂ oS (ψ 1 ∘ r₁) r₂ = n

open scoped Classical in
/-- **Casson's intersection number** `⟨R*(H₁), R*(H₂)⟩` of a Heegaard splitting `(H₁, H₂)` of the
integral homology sphere `M`, oriented by `o`: the integer `n` with
`HasIntersectionNumber o hs hx₀ n`.  There is exactly one by Casson's theorem: the number does not
depend on the isotopy, and it is minus twice the Casson invariant of `M`.

Original citation: Akbulut, McCarthy, Casson's invariant for oriented homology 3-spheres.
See more: Lee, Li, Floer homologies for Lagrangian intersections and instantons, arXiv:math/9506221, §1,
(1.1)
Convention: the value is `0` unless exactly one integer qualifies; for an integral homology sphere exactly one does, by Casson's theorem, and if M is not an integral homology sphere none does, so the value is `0`. -/
noncomputable def intersectionNumber (o : Manifold.Orientation (𝓡 3) M)
    (hs : Manifold3.IsHeegaardSplitting g H₁ H₂) (hx₀ : x₀ ∈ H₁ ∩ H₂) : ℤ :=
  if h : ∃! n, HasIntersectionNumber o hs hx₀ n then h.choose else 0

end Published5.Casson
