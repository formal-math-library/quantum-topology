import Canon.RepresentationTheory.GeometricLanglands.Satake.Orbit
import Canon.RepresentationTheory.GeometricLanglands.Satake.PerverseSheaf

universe w v u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra

namespace CategoryTheory.ShriekSheafFormalism

variable {X : Type u} (F : ShriekSheafFormalism.{w} (Type u))

/-- `M ∈ D(X)` is supported on `Z ⊆ X`: `M ≅ j_!j^*M` for the inclusion `j : Z ↪ X` (the stalks
of `M` vanish off `Z`).
See more: beilinson-drinfeld-hitchin, p. 201, prose (preceding 5.3.3).
See more: mirkovic-vilonen-geometric-satake, §10, unnumbered (p. 31, prose, just before §11).
Catalogue: rt-def-satake-category, rt-def-k-projective-subcategory-equivariant-perverse-sheaves. -/
def IsSupportedOn (Z : Set X) : ObjectProperty (F.D X) :=
  fun M => Nonempty ((F.pushShriek (TypeCat.ofHom (Subtype.val : Z → X))).obj
    ((F.pull (TypeCat.ofHom (Subtype.val : Z → X))).obj M) ≅ M)

/-- `M ∈ D(X)` is smooth (constructible) along the strata `S i ⊆ X`: every restriction `j_i^*M`
to a stratum is lisse, for `lisse Y` the lisse objects of `D(Y)` (locally constant cohomology
sheaves; smooth D-modules).
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 72, prose.
Catalogue: rt-con-category-g-constructible-perverse-sheaves-affine-grassmannia. -/
def IsSmoothAlong (lisse : ∀ Y : Type u, ObjectProperty (F.D Y)) {ι : Type*} (S : ι → Set X) :
    ObjectProperty (F.D X) :=
  fun M => ∀ i, lisse (S i) ((F.pull (TypeCat.ofHom (Subtype.val : S i → X))).obj M)

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry.AffineGrassmannian

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N] (F : ShriekSheafFormalism.{w} (Type u))

/-- `M ∈ D(Gr_G)` has finite-dimensional support: it is supported on a finite union of
`G(O)`-orbits `Orb_λ`, `λ ∈ X_•(T)`.
See more: beilinson-drinfeld-hitchin, p. 201, prose (preceding 5.3.3).
Catalogue: rt-def-satake-category. -/
def IsOrbitFinitelySupported (G : SplitReductiveGroup k H ι M N) :
    ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  fun A => ∃ s : Finset N, F.IsSupportedOn (⋃ lam ∈ s, coweightOrbit G lam) A

/-- The objects of `P_{G(O)}`: objects of the heart `perv` of `D(Gr_G)` (perverse sheaves,
holonomic D-modules) which are constructible along the stratification of `Gr_G` by the
`G(O)`-orbits `Orb_λ` (every restriction to an orbit is lisse) and are supported on finitely many
orbits.
See more: decataldo-migliorini-decomposition, §4.5, unnumbered, p. 72, prose.
Catalogue: rt-con-category-g-constructible-perverse-sheaves-affine-grassmannia. -/
def IsOrbitConstructible (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (lisse : ∀ Y : Type u, ObjectProperty (F.D Y)) (G : SplitReductiveGroup k H ι M N) :
    ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  perv ⊓ F.IsSmoothAlong lisse (coweightOrbit G) ⊓ IsOrbitFinitelySupported F G

/-- The Satake category `P = P_{G(O)}(Gr_G)`: the full subcategory of the heart `perv` of
`D(Gr_G)` (coherent, equivalently holonomic, D-modules; or perverse sheaves) on the objects
smooth along the stratification of `Gr_G` by the `G(O)`-orbits `Orb_λ`, with finite-dimensional
support.
See more: beilinson-drinfeld-hitchin, p. 201, prose (preceding 5.3.3).
Catalogue: rt-def-satake-category. -/
abbrev SatakeCategory (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (lisse : ∀ Y : Type u, ObjectProperty (F.D Y)) (G : SplitReductiveGroup k H ι M N) :
    Type _ :=
  (IsOrbitConstructible F perv lisse G).FullSubcategory

/-- The objects of `P_{G(O)}(Gr_G)` in the equivariant reading: `G(O)`-equivariant objects of
the heart `perv` of `D(Gr_G)` (`IsSpherical`) with finite-dimensional support, i.e. supported on
finitely many `G(O)`-orbits `Orb_λ`.
See more: fgkv-geometric-whittaker, §7.1, prose, p.30.
See more: mirkovic-vilonen-geometric-satake, §2, p.6, prose.
Catalogue: rt-def-category-g-equivariant-perverse-sheaves-affine-grassmannian,
rt-con-spherical-perverse-sheaves-affine-grassmannian. -/
def IsFinitelySupportedSpherical (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) : ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  IsSpherical k H F perv ⊓ IsOrbitFinitelySupported F G

/-- The category `P_{G(O)}(Gr_G)` of `G(O)`-equivariant objects of the heart `perv` of `D(Gr_G)`
(perverse sheaves) with finite-dimensional support: the full subcategory of `SphericalHecke` on
the objects supported on finitely many orbits (Mirković–Vilonen's `lim P_{G_O}(Gr_n, k)`).
See more: fgkv-geometric-whittaker, §7.1, prose, p.30.
See more: mirkovic-vilonen-geometric-satake, §2, p.6, prose.
Catalogue: rt-def-category-g-equivariant-perverse-sheaves-affine-grassmannian,
rt-con-spherical-perverse-sheaves-affine-grassmannian. -/
abbrev FinitelySupportedSpherical (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) : Type _ :=
  (IsFinitelySupportedSpherical F perv G).FullSubcategory

/-- The objects of `P^{k-proj}_{G(O)}(Z, k)`: objects `A` of `P_{G(O)}(Gr_G)` (`G(O)`-equivariant,
in the heart `perv`, supported on finitely many orbits) supported on `Z` whose hypercohomology
`H^*(Gr, A) = cohom(p_!A)` is a projective `Λ`-module, for `p : Gr_G → pt` and
`cohom : D(pt) ⥤ Mod_Λ` the total cohomology.
See more: mirkovic-vilonen-geometric-satake, §10, unnumbered (p. 31, prose, just before §11).
Catalogue: rt-def-k-projective-subcategory-equivariant-perverse-sheaves. -/
def IsKProjectiveSpherical (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (Z : Set (AffineGrassmannian k H k)) {Λ : Type v}
    [CommRing Λ] (cohom : F.D (𝟙_ (Type u)) ⥤ ModuleCat.{v} Λ) :
    ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  IsFinitelySupportedSpherical F perv G ⊓ F.IsSupportedOn Z ⊓
    fun A => Module.Projective Λ (cohom.obj ((F.pushShriek (toUnit _)).obj A))

/-- The `k`-projective subcategory `P^{k-proj}_{G(O)}(Z, k)` of `P_{G(O)}(Z, k)`: the full
subcategory on the `G(O)`-equivariant perverse objects supported on `Z` and on finitely many
orbits with projective hypercohomology.
See more: mirkovic-vilonen-geometric-satake, §10, unnumbered (p. 31, prose, just before §11).
Catalogue: rt-def-k-projective-subcategory-equivariant-perverse-sheaves. -/
abbrev KProjectiveSpherical (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (Z : Set (AffineGrassmannian k H k)) {Λ : Type v}
    [CommRing Λ] (cohom : F.D (𝟙_ (Type u)) ⥤ ModuleCat.{v} Λ) : Type _ :=
  (IsKProjectiveSpherical F perv G Z cohom).FullSubcategory

end AlgebraicGeometry.AffineGrassmannian
