/-
Linking numbers of loops in the complement of a Seifert surface with curves in the surface.
-/
import Canon.Lemmas.Links3.Knot.SurfaceLinkingMap
import Canon.Published3.Knot.SeifertSurface

/-!
# The linking map of a Seifert surface

Let `a₁, …, a_r` be closed curves in a Seifert surface.  A loop in the complement of the surface has
a linking number with each of them.  These numbers depend only on the class of the loop in the first
homology of the complement, and they define a homomorphism to `ℤ^r`.

If the link has a component, the complement of the surface is connected, and its first homology is
the abelianised fundamental group.  If moreover the classes of the curves form a basis of the first
homology of the surface, the homomorphism is the isomorphism of Alexander duality.

## Main definition

* `Published3.SeifertSurface.linkingMap`: the homomorphism.
-/

open scoped ContDiff Manifold unitInterval

noncomputable section

attribute [local instance 2000] chartedSpaceSelf

namespace Published3.SeifertSurface

variable {n : ℕ} {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} (S : SeifertSurface L) {r : ℕ}
  (a : Fin r → C(Circle, S.carrier))

/-- The homomorphism `θ` from the first homology of the complement of the Seifert surface `S` to
`ℤ^r` sends the class of every loop that is traced by a smooth closed curve `γ` of period `2π` to
the linking numbers of the curves `a i` with `γ`. -/
def IsLinkingMap {x : ↥S.carrierᶜ}
    (θ : Additive (Abelianization (FundamentalGroup ↥S.carrierᶜ x)) →+ (Fin r → ℤ)) : Prop :=
  ∀ (γ : ℝ → EuclideanSpace ℝ (Fin 3)) (ℓ : Path x x), ContDiff ℝ ∞ γ →
    Function.Periodic γ (2 * Real.pi) →
    (∀ s : I, (ℓ s : EuclideanSpace ℝ (Fin 3)) = γ (2 * Real.pi * s)) →
      θ (.ofMul (.of (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk ℓ)))) =
        fun i => Knot.lk (fun t => a i (Circle.exp t)) γ

variable (ha : ∀ i, ContDiff ℝ ∞ fun t : ℝ => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3)))
  (x : ↥S.carrierᶜ)

include ha in
/-- There is exactly one such homomorphism. -/
theorem existsUnique_isLinkingMap :
    ∃! θ : Additive (Abelianization (FundamentalGroup ↥S.carrierᶜ x)) →+ (Fin r → ℤ),
      S.IsLinkingMap a θ := by
  obtain ⟨θ, hθ⟩ := SurfaceLinking.exists_map
    (fun i t => (a i (Circle.exp t) : EuclideanSpace ℝ (Fin 3))) ha
    (fun i t => by simp only [Circle.periodic_exp t]) (fun i t => (a i (Circle.exp t)).2) x
  obtain ⟨ν, ⟨⟨g, hg⟩, -⟩, -⟩ := S.isOrientedSurface
  exact ⟨θ, hθ, fun θ' hθ' => SurfaceLinking.map_unique _
    (isCompact_iff_compactSpace.2 hg.compactSpace).isClosed hθ' hθ⟩

/-- The **linking map** of the smooth closed curves `a₁, …, a_r` in the Seifert surface `S`: the
homomorphism from the first homology of the complement of `S` to `ℤ^r` that sends the class of a
loop to its linking numbers with the curves.

Original citation: Lickorish, An Introduction to Knot Theory.
See more: standard notion (Benedetti, Lectures on Differential Topology, arXiv:1907.10297)
Convention: the first homology is the abelianised fundamental group at `x`; the curves `a i` are any smooth closed curves in the surface, in the usual case a basis of its first homology. For a link without components the surface is closed, and the map is that of the component of its complement with `x`. -/
def linkingMap : Additive (Abelianization (FundamentalGroup ↥S.carrierᶜ x)) →+ (Fin r → ℤ) :=
  (S.existsUnique_isLinkingMap a ha x).choose

end Published3.SeifertSurface
