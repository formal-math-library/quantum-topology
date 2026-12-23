/-
The Miller–Morita–Mumford classes of the mapping class group of a surface with one boundary
circle.
-/
import Canon.GroupCohomology.TrivialCup
import Canon.StableMappingClass.FibreIntegral
import Canon.StableMappingClass.Stability
import Canon.StableMappingClass.SurfaceBundle
import Canon.Surface.ClosedOriented

/-!
# Miller–Morita–Mumford classes

The class `κᵢ` of the mapping class group `Γ` of a surface with one boundary circle is the
integral, along the fibres of the universal bundle of the closed surfaces obtained by capping
the boundary with a disc, of the `(i+1)`st power of the Euler class of the vertical tangent
bundle.

## Main definitions

* `StableMappingClass.cupPow a m`: the power `a ^ (m + 1)` of a two-class.
* `StableMappingClass.IsKappaClassOfBundle o Sg x cap i κ`: `κ` is `κᵢ` of the universal bundle
  of the surfaces capped by `cap`.
* `StableMappingClass.IsKappaClass o g i κ`: `κ` is `κᵢ`.
-/

open scoped Manifold ContDiff

universe u

namespace StableMappingClass

/-- The power `a ^ (m + 1)` of a class of degree two for the cup product, in degree `2 m + 2`. -/
noncomputable def cupPow {k G : Type u} [CommRing k] [Group G]
    (a : groupCohomology (Rep.trivial k G k) 2) :
    (m : ℕ) → groupCohomology (Rep.trivial k G k) (2 * m + 2)
  | 0 => a
  | m + 1 => groupCohomology.trivialCup (2 * m + 2) 2 (cupPow a m) a

/-- The number `r` is the value of the Euler class of the tangent bundle on the fundamental class
of a closed surface of genus `g ≥ 2`, the Euler characteristic `2 - 2g`, which is not zero. -/
def IsFibreEulerNumber (g : ℕ) (r : ℚ) : Prop :=
  2 ≤ g ∧ r = 2 - 2 * (g : ℚ)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S)

/-- The class `κ ∈ H^(2i)(Mod(S); ℚ)` is the **`i`th Miller–Morita–Mumford class of the universal
bundle of capped surfaces** for the capping `cap : Mod(S) → Mod(S', x)`: the surface `S` is glued
to a disc along a map `e` into the closed surface `S'` of genus `g ≥ 2`, the point `x` lying off
`S`, `cap` is extension by the identity along `e`, `ev` is the Euler class of the vertical tangent
bundle of the universal bundle, and `κ` is the integral of `ev ^ (i + 1)` along the fibre for the
fundamental class of the fibre on which `ev` takes the value `2 - 2g`.

See more: standard notion (Church–Farb–Thibault, On the geometric nature of characteristic classes of surface
bundles, arXiv:1103.0218, §1 (after Morita, 1987), for the universal bundle; Madsen and Weiss, The
stable moduli space of Riemann surfaces: Mumford's conjecture, 1.1)
Convention: the bundle is the universal one of the capped surfaces over the classifying space of `Mod(S)`, read through fundamental groups, not a bundle over another base; it needs genus `g ≥ 2`, where `2 - 2g ≠ 0` fixes the fundamental class of the fibre; for `g ≤ 1` the relation is empty. -/
def IsKappaClassOfBundle {S' : Type} [TopologicalSpace S']
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S'] [IsManifold (𝓡 2) ∞ S'] {g : ℕ}
    (Sg : Surface.ClosedOriented S' g) (x : S')
    (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')) (i : ℕ)
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)) : Prop :=
  ∃ e : S → S', IsGluingOn o Sg.orientation e 0 1 ∧ x ∉ Set.range e ∧
    IsPointedExtensionHom o Sg.orientation x cap e ∧
    ∃ ev : groupCohomology (Rep.trivial ℚ (bundleGroup o Sg.orientation x cap) ℚ) 2,
      IsVerticalEulerClass o Sg.orientation x cap ev ∧
        ∃ r : ℚ, IsFibreEulerNumber g r ∧
          ∃ T : ∀ n : ℕ, (Fin n → Surface.Mod o (∅ : Set S)) →
              FibreChain ℚ (Surface.Mod o (∅ : Set S)) (bundleGroup o Sg.orientation x cap)
                (n + 2),
            IsFibreValue (bundleProj o Sg.orientation x cap) ev (T 0 ![]) r ∧
              IsFibreIntegral (bundleProj o Sg.orientation x cap) T (cupPow ev i) κ

/-- The class `κ ∈ H^(2i)(Mod(S); ℚ)` is the **Miller–Morita–Mumford class** `κᵢ` of the surface
`S` of genus `g` with one boundary circle: `S` is glued to a disc along a map `e` into a closed
surface of genus `g`, `x` is a point of that disc off `S`, `cap` is the capping homomorphism, the
extension by the identity along `e`, and `κ` is the `i`th class of the universal bundle of these
capped surfaces, the integral of `ev ^ (i + 1)` along the fibre for the Euler class `ev` of the
vertical tangent bundle.

See more: standard notion (Morita, Structure of the mapping class groups of surfaces: a survey and a prospect,
arXiv:math/9911258, Section 3 (after Morita, 1987); Madsen and Weiss, The stable moduli space of
Riemann surfaces: Mumford's conjecture, 1.1; Church, Farb and Thibault, On the geometric nature of
characteristic classes of surface bundles, arXiv:1103.0218)
Convention: genus `g ≥ 2`, the setting of Mumford's conjecture; for `g ≤ 1` there are none, an empty relation. `κᵢ` is Morita's `eᵢ`, from the tangent bundle, so `κ₀` is the constant `2 - 2g`; the classes of the relative dualising bundle are `(-1)^(i+1)` times these. -/
def IsKappaClass (g i : ℕ)
    (κ : groupCohomology (Rep.trivial ℚ (Surface.Mod o (∅ : Set S)) ℚ) (2 * i)) : Prop :=
  ∃ (S' : Type) (_ : TopologicalSpace S') (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S')
    (_ : IsManifold (𝓡 2) ∞ S') (Sg : Surface.ClosedOriented S' g) (x : S')
    (cap : Surface.Mod o (∅ : Set S) →* Surface.Mod Sg.orientation ({x} : Set S')) (e : S → S'),
    IsGluingOn o Sg.orientation e 0 1 ∧ x ∉ Set.range e ∧
      IsPointedExtensionHom o Sg.orientation x cap e ∧ IsKappaClassOfBundle o Sg x cap i κ

end StableMappingClass
