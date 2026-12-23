/-
The skein module of a handlebody as a left module over the skein algebra of its boundary.
-/
import Canon.WRT.HeegaardSplitting
import Canon.Lemmas.WRT.HandlebodyModule

/-!
# The skein module of a handlebody as a module over the skein algebra of its boundary

A handlebody of genus `g` is bounded by the closed surface of genus `g`.  A collar of the
boundary is a copy of the thickened surface inside the handlebody, so a framed link of the
thickened surface can be placed in the handlebody near its boundary.  Every framed link of the
handlebody can be pushed off the collar, and adding the copy of a link of the thickened surface
makes the skein module of the handlebody a left module over the skein algebra of the boundary
surface.

The handlebody is the first handlebody of a Heegaard splitting of the 3-sphere of genus `g`,
which carries the identification of its boundary with the surface and the collar.

## Main definition

* `WRT.handlebodyAction s R A`: the action `[L₁] · [L₂] = [i(L₁) ∪ L₂]` of the skein algebra of
  the boundary surface on the skein module of the handlebody, a left module structure.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The **action of the skein algebra of the boundary surface on the skein module of a
handlebody** of genus `g`: the product `x · u` of a skein `x` of the thickened surface `F × ℝ`
and a skein `u` of the handlebody, which makes the skein module of the handlebody a left module
over the skein algebra of `F`.  The handlebody is the first handlebody of the Heegaard splitting
`s` of genus `g` of the 3-sphere along `F`, and `i` is the collar of its boundary, on which
increasing heights approach the boundary.  The action is the module structure, a linear map to
the endomorphisms which sends the unit to the identity and a product `x * y` to `y` followed by
`x`, for which the classes of a framed link `L₁` of the thickened surface and of a framed link
`L₂` of the handlebody that does not meet the collar have the product
`[L₁] · [L₂] = [i(L₁) ∪ L₂]`; every framed link of the handlebody is isotopic to one that does
not meet the collar.  Exactly one linear map has these properties
(`WRT.HeegaardSplitting.existsUnique_moduleCollarAction`), and the definition takes it.

See more: korinman-stated-skein-survey p.38
See more: korinman-stated-skein-survey p.39
Convention: `H_g` is the first handlebody of a Heegaard splitting `s` of genus `g` of the 3-sphere along `F`: interior `s.lower`, collar `s.collar`, outer end on top; the module structure is its structure map `x ↦ (u ↦ x · u)`, the only linear map with the two laws and these values; any ring and unit `A`. -/
def handlebodyAction [T2Space F] (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinAlgebra oF R A →ₗ[R] Module.End R (SkeinModule s.lowerOrientation R A) :=
  Exists.choose (ExistsUnique.exists
    (show ∃! act : SkeinAlgebra oF R A →ₗ[R] Module.End R (SkeinModule s.lowerOrientation R A),
        (act 1 = 1 ∧ ∀ x y : SkeinAlgebra oF R A, act (x * y) = act x * act y) ∧
          ∀ (L₁ : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (L₂ K : FramedLink (𝓡 3) s.lower),
            Disjoint (Set.range s.collar) (L₂ : Set s.lower) →
            (K : Set s.lower) = s.collar '' (L₁ : Set (F × ℝ)) ∪ (L₂ : Set s.lower) →
              act (SkeinModule.mk (thickenedOrientation oF) R A L₁)
                (SkeinModule.mk s.lowerOrientation R A L₂) =
                  SkeinModule.mk s.lowerOrientation R A K
      from s.existsUnique_moduleCollarAction R A))

end WRT
