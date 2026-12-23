/-
Link cobordisms that change a link only over a disc of the plane, and their isotopies.
-/
import Canon.Knot.SurfaceInFourSpace
import Canon.Diagram.Projection

/-!
# Link cobordisms over a disc

A cobordism between two tangle diagrams in a disc acts on every link whose diagram shows the first
tangle in the disc: it is that cobordism over the disc and the product of the link with the interval
over the rest of the plane.  Such link cobordisms, and the isotopies that move nothing over the
outside of the disc, are described here.

## Main definitions

* `Published3.IsSupportedOver S c r`: the link cobordism `S` is a product outside the disc.
* `Published3.IsIsotopicOver S S' c r`: an isotopy over the disc carries `S` onto `S'`.
-/

open scoped Manifold ContDiff

namespace Published3

variable {n₀ n₁ : ℕ}
  {L₀ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₀}
  {L₁ : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) n₁}

/-- The link cobordism `S` from `L₀` to `L₁` is **supported over the disc** with centre `c` and
radius `r` in the plane: it is a cobordism between the tangles that the two links show over that
disc, and the product of the link `L₀` with the interval `[0, 1]` over the rest of the plane. The
product reaches a little into the disc: it begins at the rim of a smaller disc with the same centre.

See more: bar-natan-tangles-cobordisms p.31
See more: bar-natan-tangles-cobordisms p.30
See more: bar-natan-tangles-cobordisms p.31
Convention: the plane is that of the first two coordinates of `ℝ³`; the disc is round; the cobordism is a product near the rim of the disc, so that its part over the disc ends there in vertical segments. -/
def IsSupportedOver (S : Knot.SurfaceInFourSpace L₀ L₁) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Prop :=
  ∃ s, 0 < s ∧ s < r ∧ ∀ x, s ≤ dist (Diagram.vertProj x) c →
    ∀ t ∈ Set.Icc (0 : ℝ) 1, (x, t) ∈ S.surface ↔ x ∈ L₀.carrier

/-- The link cobordisms `S` and `S'` from `L₀` to `L₁` are **isotopic over the disc** with centre
`c` and radius `r` in the plane: a smooth family of diffeomorphisms `ψ u` of `ℝ³ × ℝ` starts at the
identity and carries `S` onto `S'` at the time `u = 1`, with its orientation, while every `ψ u`
fixes the points at the heights `0` and `1` and the points over the outside of a smaller disc with
the same centre. Every `ψ u` then maps `ℝ³ × [0, 1]` onto itself.

See more: bar-natan-tangles-cobordisms p.32
Convention: the isotopy is an ambient one, with a parameter that runs over the real line, and rests near the rim of the disc; that `ψ 1` respects the orientations is said with the parametrizations that present them. -/
def IsIsotopicOver (S S' : Knot.SurfaceInFourSpace L₀ L₁) (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    Prop :=
  ∃ ψ : ℝ → (EuclideanSpace ℝ (Fin 3) × ℝ) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 3) × ℝ)⟯ (EuclideanSpace ℝ (Fin 3) × ℝ),
    ContDiff ℝ ∞ (fun p : ℝ × (EuclideanSpace ℝ (Fin 3) × ℝ) => ψ p.1 p.2) ∧
      (∀ p, ψ 0 p = p) ∧
      (∀ u x, ψ u (x, 0) = (x, 0) ∧ ψ u (x, 1) = (x, 1)) ∧
      (∃ s, 0 < s ∧ s < r ∧ ∀ u x t, s ≤ dist (Diagram.vertProj x) c → ψ u (x, t) = (x, t)) ∧
      ψ 1 '' S.surface = S'.surface ∧
      ∀ U φ, Knot.IsHalfPlaneChart S.surface S.coframe U φ →
        Knot.IsHalfPlaneChart S'.surface S'.coframe U (ψ 1 ∘ φ)

end Published3
