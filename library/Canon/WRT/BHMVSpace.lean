/-
The Witten–Reshetikhin–Turaev spaces in skein form: the skein module of a handlebody divided by
the kernel of the Hopf pairing, the action of skeins of a collar, and the operators they induce.
-/
import Canon.WRT.HeegaardSplitting
import Canon.Lemmas.WRT.HeegaardPairing

/-!
# The Witten–Reshetikhin–Turaev spaces of a surface, in skein form

A Heegaard splitting of the 3-sphere along a closed oriented surface `F` cuts the sphere into two
handlebodies with common boundary `F`.  A framed link of the first handlebody and a framed link
of the second together form a framed link of the sphere; this gives the Hopf pairing of the two
skein modules, with values in the skein module of the sphere.  The skein module of the first
handlebody divided by the kernel of the pairing is the space that the Witten–Reshetikhin–Turaev
theory attaches to `F`.

A collar of the boundary lets skeins of the thickened surface act on skeins of the handlebody:
push the link of the handlebody off the collar and add the link of the collar.  This action maps
the kernel of the pairing into itself, and the operators induced on the quotient form the
Witten–Reshetikhin–Turaev representation of the skein algebra of the surface.

## Main definitions

* `WRT.BHMVSpace.hopfPairing s R A`: the Hopf pairing of the skein modules of the two
  handlebodies of the Heegaard splitting `s`.
* `WRT.BHMVSpace s R A`: the skein module of the first handlebody modulo the kernel of the Hopf
  pairing; `WRT.BHMVSpace.mk s R A` is the quotient map.
* `WRT.BHMVSpace.ofLink s R A L`: the vector represented by a framed link `L` of the first
  handlebody, the class of the link in that quotient.
* `WRT.BHMVSpace.collarAction s R A`: the action `[L] · [L'] = [i(L) ∪ L']` of the skeins of the
  thickened surface on the skein module of the first handlebody.
* `WRT.skeinOperator s R A x`: the operator induced by the skein `x` of the surface on the
  quotient.

## Main statements

* `WRT.BHMVSpace.kernel_le_comap_collarAction`: the action of a skein of the surface maps the
  kernel of the Hopf pairing into itself.

The pairing and the action are the unique bilinear maps with the stated values on framed links;
their existence and uniqueness are `WRT.HeegaardSplitting.existsUnique_unionPairing` and
`WRT.HeegaardSplitting.existsUnique_collarAction`.
-/

open scoped Manifold ContDiff

noncomputable section

namespace WRT

open Skein

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ}

/-- The Hopf pairing of a Heegaard splitting `s` of the 3-sphere, with values in the skein
module of the sphere: the bilinear map sending the classes of a framed link `L₁` of the first
handlebody and of a framed link `L₂` of the second to the class of the framed link of the
sphere formed by `L₁` and `L₂` together.  There is exactly one such bilinear map
(`WRT.HeegaardSplitting.existsUnique_unionPairing`). -/
def BHMVSpace.hopfPairing (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule s.lowerOrientation R A →ₗ[R] SkeinModule s.upperOrientation R A →ₗ[R]
      SkeinModule s.orientation R A :=
  Classical.choose (s.existsUnique_unionPairing R A)

/-- The kernel of the Hopf pairing: the skeins of the first handlebody whose pairing with every
skein of the second handlebody vanishes. -/
def BHMVSpace.kernel (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    Submodule R (SkeinModule s.lowerOrientation R A) :=
  LinearMap.ker (BHMVSpace.hopfPairing s R A)

/-- The Witten–Reshetikhin–Turaev space in skein form of the surface `F`, for a Heegaard
splitting `s` of the 3-sphere along `F`: the skein module of the first handlebody divided by the
kernel of the Hopf pairing with the second handlebody, that is, by the skeins of the first
handlebody whose union with every skein of the second handlebody vanishes in the skein module
of the sphere.  The source writes `V_A(Σ_g)` for this space, with `R = ℂ` and `A` a root of
unity.

See more: korinman-stated-skein-survey p.39
Convention: the handlebodies are given by their interiors, oriented as parts of the sphere; the pairing is valued in the skein module of the sphere (the ring, by ∅ ↦ 1; same kernel) and is the unique bilinear map given on links by union; any ring and unit `A`. -/
def BHMVSpace (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) : Type _ :=
  SkeinModule s.lowerOrientation R A ⧸ BHMVSpace.kernel s R A

instance (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    AddCommGroup (BHMVSpace s R A) :=
  Submodule.Quotient.addCommGroup _

instance (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    Module R (BHMVSpace s R A) :=
  Submodule.Quotient.module _

/-- The class of a skein of the first handlebody in the space of the Heegaard splitting, modulo
the kernel of the Hopf pairing, as a linear map from the skein module onto the space. -/
def BHMVSpace.mk (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule s.lowerOrientation R A →ₗ[R] BHMVSpace s R A :=
  (BHMVSpace.kernel s R A).mkQ

/-- The vector of the Witten–Reshetikhin–Turaev space represented by a framed link `L` of the
first handlebody: the class of `L` in the skein module of the handlebody, modulo the kernel of
the Hopf pairing.  These vectors span the space.  The vector represented by the empty link is
`BHMVSpace.ofLink s R A ∅`.

See more: korinman-stated-skein-survey p.40 ; korinman-stated-skein-survey p.39
Convention: the link is a framed link of the interior of the first handlebody. -/
def BHMVSpace.ofLink (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    (L : FramedLink (𝓡 3) s.lower) : BHMVSpace s R A :=
  BHMVSpace.mk s R A (SkeinModule.mk s.lowerOrientation R A L)

/-- The action of the skein algebra of the surface `F` on the skein module of the first
handlebody of a Heegaard splitting `s`, through the collar `i` of the boundary: the bilinear map
sending the classes of a framed link `L` of the thickened surface and of a framed link `L'` of
the handlebody that does not meet the collar to the class of the framed link `i(L) ∪ L'`.  Every
framed link of the handlebody can be pushed off the collar by an isotopy, and there is exactly
one such bilinear map (`WRT.HeegaardSplitting.existsUnique_collarAction`). -/
def BHMVSpace.collarAction (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ) :
    SkeinModule (thickenedOrientation oF) R A →ₗ[R] SkeinModule s.lowerOrientation R A →ₗ[R]
      SkeinModule s.lowerOrientation R A :=
  Classical.choose (s.existsUnique_collarAction R A)

/-- The action of a skein of the surface on the skein module of the first handlebody maps the
kernel of the Hopf pairing into itself, so it passes to the quotient: a link of the collar of
the first handlebody can be moved across the Heegaard surface into the second handlebody. -/
theorem BHMVSpace.kernel_le_comap_collarAction (s : HeegaardSplitting oF g) (R : Type*)
    [CommRing R] (A : Rˣ) (x : SkeinAlgebra oF R A) :
    BHMVSpace.kernel s R A ≤ (BHMVSpace.kernel s R A).comap (BHMVSpace.collarAction s R A x) :=
  s.ker_le_comap_of_forall (Classical.choose_spec (s.existsUnique_unionPairing R A)).1
    (Classical.choose_spec (s.existsUnique_collarAction R A)).1 x

/-- The operator on the Witten–Reshetikhin–Turaev space induced by a skein `x` of the surface
`F`: the endomorphism sending the vector of a skein `u` of the first handlebody to the vector of
`x · u`, where `x` acts on `u` through the collar `i` of the boundary: the class of a framed link
`L` of the thickened surface sends the class of a framed link `L'` of the handlebody off the
collar to the class of `i(L) ∪ L'`.  As `x` runs over the skein algebra of the surface these
operators form the Witten–Reshetikhin–Turaev representation.

See more: korinman-stated-skein-survey p.39
Convention: the skein algebra of the surface is the skein module of `F × ℝ`; the collar is the part of the two-sided collar between the heights `-1` and `0`; the action through the collar is the unique bilinear map with the stated values on links, and it preserves the kernel of the Hopf pairing. -/
def skeinOperator (s : HeegaardSplitting oF g) (R : Type*) [CommRing R] (A : Rˣ)
    (x : SkeinAlgebra oF R A) : Module.End R (BHMVSpace s R A) :=
  (BHMVSpace.kernel s R A).mapQ (BHMVSpace.kernel s R A) (BHMVSpace.collarAction s R A x)
    (BHMVSpace.kernel_le_comap_collarAction s R A x)

end WRT
