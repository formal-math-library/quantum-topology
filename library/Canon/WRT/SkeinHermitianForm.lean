/-
The Hermitian form on the skein-theoretic space of a surface at an odd index.
-/
import Canon.WRT.BHMVSpace
import Canon.WRT.Bracket
import Canon.WRT.Pair
import Canon.Skein.CurveClass
import Canon.Skein.Functoriality
import Canon.Surface.SmoothLoop

/-!
# The Hermitian form of the theory of Blanchet, Habegger, Masbaum and Vogel

At an odd index `p` the space of a closed surface `F` carries the Hermitian form that pairs two
fillings of `F` to the invariant of the closed manifold made of the first and the mirror image of
the second.  For the handlebody `H` inside the 3-sphere the double `H ∪ -H` is surgery with
framing `0` on a system of meridians of `H` pushed to the outside.  So the value on the vectors of
two links is the Kauffman bracket of the first, the mirror image of the second and such meridians
coloured by the Kirby colour, divided by `D ^ (g + 1)`, where `D = √p / |A² - A⁻²|` is the
positive total quantum dimension.

## Main definition

* `WRT.IsBHMVHermitianForm s p A B`: the form `B` on `WRT.BHMVSpace s ℂ A` is this form.
-/

open scoped Manifold ContDiff
open Metric Polynomial

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The system of curves `γ` of the Heegaard surface is a system of meridians of the first
handlebody of `s`: `g` disjoint smooth circles that together do not separate the surface, each
of which bounds a singular disc, embedded on its rim, in the closed handlebody. -/
def HeegaardSplitting.IsMeridianSystem (s : HeegaardSplitting oF g) (γ : Fin g → Set F) : Prop :=
  (∀ i, Surface.IsSmoothLoop J (γ i)) ∧ Pairwise (fun i j => Disjoint (γ i) (γ j)) ∧
    IsConnected (⋃ i, γ i)ᶜ ∧
    ∀ i, ∃ D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1, ContinuousOn D (closedBall 0 1) ∧
      (∀ w ∈ closedBall (0 : ℂ) 1, D w ∉ s.upper) ∧ Set.InjOn D (sphere 0 1) ∧
      D '' sphere 0 1 = (fun x => s.bicollar (x, 0)) '' γ i

/-- The skein of the surface made of the curves of the system `γ`, each coloured by the Kirby
colour of the index `p` without twists, stacked in the order of their numbers. -/
def kirbyColouredSystem (oF : Manifold.Orientation J F) (p : ℕ) (A : ℂˣ) (γ : Fin g → Set F) :
    SkeinAlgebra oF ℂ A :=
  ((List.finRange g).map fun i =>
    aeval (R := ℂ) (A := SkeinAlgebra oF ℂ A) (curveClass oF ℂ A (γ i))
      (twistedColor A (levelColours p) 0)).prod

/-- The form `B` is the **Hermitian form of the theory** at the odd index `p ≥ 3` and the
primitive `2p`-th root of unity `A` on the space of the genus `g` Heegaard splitting `s`: it is
linear in the first variable, conjugate-linear in the second and Hermitian, and it pairs a link
`L₁` of the handlebody `H` and a link `L₂` of the collar of its boundary to the invariant of
`H ∪ -H` with `L₁` and the mirror image of `L₂` in it.  That invariant is read in the 3-sphere:
for every system `γ` of meridians of `H` it is `D ^ (-g - 1)` times the Kauffman bracket, `1` on
the empty link, of `L₁`, the mirror image of `L₂` (the image under `(x, t) ↦ (x, -t)`) stacked
above it and, above both, the curves `γ` coloured by the Kirby colour with the framing of the
surface, where `D = √p / |A² - A⁻²|` is the positive total quantum dimension.  So the form is the
one by gluing, the invariant of the closed manifold that two fillings make:
`ComparisonTheorems.SkeinHermitianForm.isBHMVHermitianForm_iff_isGluingForm`.

See more: charles-marche-multicurves p.7
See more: detcherry-kalfagianni-gromov-norm p.10
See more: detcherry-kalfagianni-gromov-norm p.9
See more: larsen-wang-density-so-3 p.16
Convention: ⟨[N₁],[N₂]⟩ = ⟨N₁ ∪ -N₂⟩ for the fillings N = (H, L), the invariant by surgery on the meridians (signature 0); linear in the first slot; D > 0, so Z(S²×S¹) = 1, Z(S³) = 1/D and a unitary theory is positive; links in the collar give all vectors as the operators span End V; false for p, A outside the theory; the form ( , ) of Gilmer–Masbaum p.16 is D times this one. -/
def IsBHMVHermitianForm (s : HeegaardSplitting oF g) (p : ℕ) (A : ℂˣ)
    (B : BHMVSpace s ℂ A →ₗ[ℂ] BHMVSpace s ℂ A →ₛₗ[starRingEnd ℂ] ℂ) : Prop :=
  (Odd p ∧ 3 ≤ p ∧ IsPrimitiveRoot A (2 * p)) ∧
    (∀ v w, B w v = starRingEnd ℂ (B v w)) ∧
    ∀ γ : Fin g → Set F, s.IsMeridianSystem γ →
      ∀ (L₁ : FramedLink (𝓡 3) s.lower) (L₂ L₂' : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ))
        (u : SkeinModule s.lowerOrientation ℂ A) (z : ℂ),
        (L₂' : Set (F × ℝ)) = Prod.map id (Neg.neg : ℝ → ℝ) '' (L₂ : Set (F × ℝ)) →
        BHMVSpace.mk s ℂ A u = skeinOperator s ℂ A
            (kirbyColouredSystem oF p A γ * SkeinModule.mk (thickenedOrientation oF) ℂ A L₂')
            (BHMVSpace.ofLink s ℂ A L₁) →
        SkeinModule.map s.lowerOrientation s.orientation ℂ A Subtype.val u =
            z • SkeinModule.mk s.orientation ℂ A ∅ →
        B (BHMVSpace.ofLink s ℂ A L₁) (skeinOperator s ℂ A
            (SkeinModule.mk (thickenedOrientation oF) ℂ A L₂) (BHMVSpace.ofLink s ℂ A ∅)) =
          (((Real.sqrt p / ‖(A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2‖) ^ (g + 1) : ℝ) : ℂ)⁻¹ * z

end WRT
