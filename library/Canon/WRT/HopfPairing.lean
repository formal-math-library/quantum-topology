/-
The Hopf pairing of the skein modules of the two handlebodies of a Heegaard splitting of the
3-sphere, as a sesquilinear form.
-/
import Canon.WRT.HeegaardSplitting

/-!
# The Hopf pairing of a Heegaard splitting of the 3-sphere

A Heegaard splitting of the 3-sphere presents the sphere as two copies of a handlebody glued
along their boundaries.  A framed link of the first copy and a framed link of the second copy
together form a framed link of the sphere, and the Kauffman bracket of this link is the value
of the Hopf pairing on the classes of the two links.  The first copy sits in the sphere with
the orientation of the sphere and the second with the opposite orientation, so the pairing is
linear in the skeins of the first copy and conjugate-linear in the skeins of the second.

## Main definition

* `WRT.IsHopfPairing s A β`: the form `β` is the Hopf pairing of the Heegaard splitting `s` at
  the complex unit `A`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The form `β` is the **Hopf pairing** of the Heegaard splitting `s` of the 3-sphere at the
complex unit `A`.  The form is linear in its first variable, a skein of the first handlebody
with the orientation of the sphere, and conjugate-linear in its second variable, a skein of the
second handlebody with the orientation opposite to that of the sphere.  It is the Hopf pairing
when, for every framed link `L₁` of the first handlebody, every framed link `L₂` of the second
and every framed link `L` of the sphere whose points are those of `L₁` and `L₂`, the class of
`L` in the skein module of the sphere is `β [L₁] [L₂]` times the class of the empty link: the
value of the form on two framed links is the Kauffman bracket of their union, normalised to `1`
on the empty link.

See more: korinman-stated-skein-survey p.39
Convention: a predicate on forms: exactly one form satisfies it when the conjugate of `A` is `A⁻¹`; `A` is any complex unit; the copies of `H_g` are the interiors of the two handlebodies of the splitting, the second with the orientation opposite to the sphere's; `⟨L⟩ = r`: class of `L` = `r` • class of `∅`. -/
def IsHopfPairing (s : HeegaardSplitting oF g) (A : ℂˣ)
    (β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper)
    (L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)),
    (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
        Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (L₂ : Set s.upper) →
      SkeinModule.mk s.orientation ℂ A L =
        β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
            (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) •
          SkeinModule.mk s.orientation ℂ A ∅

end WRT
