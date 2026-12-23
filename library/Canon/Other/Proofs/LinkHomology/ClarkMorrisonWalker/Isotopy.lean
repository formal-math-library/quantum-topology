import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.SphereLink

/-!
# Isotopies of oriented links in the three-sphere

An isotopy of links in the sphere is a smooth family of links that rests before time `0` and
after time `1`; two isotopies are isotopic when a smooth family of isotopies joins them. The track
of an isotopy is the cobordism whose slices are its stages.
-/

noncomputable section

open scoped ContDiff

namespace Canon

/-- An isotopy between two oriented links in the three-sphere: a smooth family of links, at times
up to `0` the first and from time `1` on the second with its components numbered and
parametrised afresh.


-/
structure SphereIsotopy (L₀ L₁ : SphereLink) where
  /-- The moving components, by time and parameter. -/
  curve : Fin L₀.numComponents → ℝ → ℝ → EuclideanSpace ℝ (Fin 4)
  norm_curve : ∀ i s t, ‖curve i s t‖ = 1
  smooth : ∀ i, ContDiff ℝ ∞ (Function.uncurry (curve i))
  periodic : ∀ i s, Function.Periodic (curve i s) 1
  deriv_ne_zero : ∀ i s t, deriv (curve i s) t ≠ 0
  eq_imp : ∀ i j s t t', curve i s t = curve j s t' → i = j ∧ ∃ k : ℤ, t' = t + k
  start_eq : ∀ i s, s ≤ 0 → curve i s = L₀.curve i
  /-- The component that each component becomes. -/
  component : Fin L₀.numComponents ≃ Fin L₁.numComponents
  /-- The parameter of the second link at a parameter of the first. -/
  reparam : Fin L₀.numComponents → CircleReparam
  final_eq : ∀ i s t, 1 ≤ s → curve i s t = L₁.curve (component i) ((reparam i).toFun t)

namespace SphereIsotopy

variable {L₀ L₁ : SphereLink}

/-- Two isotopies are isotopic: a smooth family of isotopies between the same links leads from
the one to the other.


-/
def IsIsotopic (f g : SphereIsotopy L₀ L₁) : Prop :=
  ∃ family : ℝ → SphereIsotopy L₀ L₁,
    family 0 = f ∧ family 1 = g ∧ (∀ u, (family u).component = f.component) ∧
      ∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (family p.1).curve i p.2.1 p.2.2

end SphereIsotopy

namespace LinkCobordism

variable {L₀ L₁ : Link}

/-- The cobordism is the track of the isotopy: at each time its slice is the link that the
isotopy has there.

-/
def IsTrackOf (T : LinkCobordism L₀ L₁)
    (f : SphereIsotopy L₀.toSphereLink L₁.toSphereLink) : Prop :=
  ∀ τ ∈ Set.Icc (0 : ℝ) 1, ∃ (L : Link) (e : Fin L₀.numComponents ≃ Fin L.numComponents),
    T.IsSliceAt τ L ∧ ∀ i t, f.curve i τ t = (toSphereThree (L.curve (e i) t)).1

/-- The cobordism is the track of some isotopy of its first link onto its second.

-/
def IsTrack (T : LinkCobordism L₀ L₁) : Prop :=
  ∃ f, T.IsTrackOf f

end LinkCobordism

end Canon
