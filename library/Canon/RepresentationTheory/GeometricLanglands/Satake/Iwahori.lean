import Canon.RepresentationTheory.GeometricLanglands.Satake.SphericalPerverse
import Mathlib.CategoryTheory.GradedObject

universe w u

noncomputable section

open CategoryTheory MonoidalCategory HopfAlgebra

namespace AlgebraicGeometry

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]

/-- The parahoric subgroup `I_{P,x} ⊆ L⁺(G)_x = ∏_{y ∈ x} G(k[[t_y]])` attached to `P ⊆ G(k)` at
a point `x ∈ Ran(X)` (a finite set of points of the curve `X`, with a uniformiser at each): the
arcs whose reduction `t_y ↦ 0` lies in `P` at every `y ∈ x`. For `P` a Borel subgroup it is the
Iwahori subgroup at `x`; for a single point it is `parahoricSubgroup`.
See more: glc-iii-parabolic-induction, §6.7.2.
Catalogue: rt-def-parahoric-subgroup-2. -/
def ranParahoricSubgroup {X : Type*} (x : Finset X) (P : Subgroup (Points k H k)) :
    Subgroup (x → ArcGroup k H k) :=
  Subgroup.pi Set.univ fun _ => parahoricSubgroup k H P

namespace AffineGrassmannian

section Strata

variable {k H} {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N]

/-- The Cartan (`G(O)`-orbit) stratification `{Gr^λ}_{λ ∈ X_*(T)^+}` of `Gr_G`: the stratum of a
dominant coweight `λ` is the `G(O)`-orbit `Gr^λ = G(O) · t^λ G(O)` of the point `t^λ`
(for `G = GL_n`, `t^λ = diag(π^{λ_1}, …, π^{λ_n})`).
See more: fgkv-geometric-whittaker, §4.2, unnumbered (pp. 17-18).
Catalogue: rt-con-cartan-orbit-stratification-affine-grassmannian. -/
def cartanStratification (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) :
    b.dominantCoweights → Set (AffineGrassmannian k H k) :=
  fun lam => coweightOrbit G lam

end Strata

section Iwahori

variable {ι M N : Type*} [Finite ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N] (F : ShriekSheafFormalism.{w} (Type u))

/-- The left action `I_B × Gr_G ⟶ Gr_G`, `(g, x) ↦ g · x`, of the parahoric `I_B ⊆ G(O)` of
`B ⊆ G(k)` (the Iwahori subgroup `I` when `B` is a Borel subgroup).
See more: ginzburg-perverse-loop-group, §1.10, unnumbered (p. 22, prose).
Catalogue: rt-def-category-i-equivariant-perverse-sheaves-affine-grassmannian. -/
def iwahoriAction (B : Subgroup (Points k H k)) :
    ↥(parahoricSubgroup k H B) ⊗ AffineGrassmannian k H k ⟶ AffineGrassmannian k H k :=
  TypeCat.ofHom fun p => ArcGroup.toLoopGroup k H k p.1 • p.2

variable {k H}

/-- The objects of `P_I(Gr)`: objects of the heart `perv` of `D(Gr_G)` (perverse sheaves) which
are `I`-equivariant for the Iwahori `I = I_B` (`iwahoriAction`) and have compact support, i.e. are
supported on finitely many `G(O)`-orbits.
See more: ginzburg-perverse-loop-group, §1.10, unnumbered (p. 22, prose).
Catalogue: rt-def-category-i-equivariant-perverse-sheaves-affine-grassmannian. -/
def IsIwahoriPerverse (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (B : Subgroup (Points k H k)) :
    ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  perv ⊓ F.IsEquivariant (iwahoriAction k H B) ⊓ IsOrbitFinitelySupported F G

/-- The category `P_I(Gr)` of `I`-equivariant perverse sheaves on `Gr_G` with compact support,
for the Iwahori `I = I_B` of `B ⊆ G(k)`: the full subcategory of `D(Gr_G)` on `IsIwahoriPerverse`.
It contains `P(Gr) = P_{G(O)}(Gr)` (`FinitelySupportedSpherical`).
See more: ginzburg-perverse-loop-group, §1.10, unnumbered (p. 22).
Catalogue: rt-def-category-i-equivariant-perverse-sheaves-affine-grassmannian. -/
abbrev IwahoriPerverse (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (B : Subgroup (Points k H k)) : Type _ :=
  (IsIwahoriPerverse F perv G B).FullSubcategory

end Iwahori

section Transform

variable {k H} {ι N : Type*} {M : Type u} [Finite ι] [AddCommGroup M] [AddCommGroup N]
  [Module.Finite ℤ M] [Module.Finite ℤ N] (F : ShriekSheafFormalism.{w} (Type u))
  {HB : Type u} [CommRing HB] [HopfAlgebra k HB]

/-- The unnormalised constant term `CT_B = q_! i^* : D(Gr_G) ⥤ D(Gr_T)` along
`Gr_T ←q— Gr_B —i→ Gr_G`, for `iB : B → G` and `qB : B → T = B/U` (on coordinate rings), `T` the
torus `Spec k[X^*(T)]` of `G`.
See more: zhu-intro-affine-grassmannians, §5.3, unnumbered (p. 64).
Catalogue: rt-con-categorical-satake-transform. -/
def satakeConstantTerm (iB : H →ₐc[k] HB) (qB : AddMonoidAlgebra k M →ₐc[k] HB) :
    F.D (AffineGrassmannian k H k) ⥤ F.D (AffineGrassmannian k (AddMonoidAlgebra k M) k) :=
  F.pull (TypeCat.ofHom (AffineGrassmannian.map k HB iB)) ⋙
    F.pushShriek (TypeCat.ofHom (AffineGrassmannian.map k HB qB))

/-- The categorical Satake transform `CT : Sat_G ⥤ Sat_T`, `Sat_G = P_{G(O)}(Gr_G)`, with `Sat_T`
read as `X_*(T)`-graded objects of `D(pt)` (`Gr_T ≅ X_*(T)` is discrete): `CT(A)_λ` is the stalk
at `t^λ ∈ Gr_T` of `CT_B(A) = q_! i^* A`, shifted by `[⟨2ρ, λ⟩]` (`2ρ` the sum of the positive
roots of the base `b` of `B`).
See more: zhu-intro-affine-grassmannians, §5.3, unnumbered (p. 64).
Catalogue: rt-con-categorical-satake-transform. -/
def categoricalSatakeTransform [Fintype ι] (perv : ObjectProperty (F.D (AffineGrassmannian k H k)))
    (G : SplitReductiveGroup k H ι M N) (b : G.rootDatum.Base) (iB : H →ₐc[k] HB)
    (qB : AddMonoidAlgebra k M →ₐc[k] HB) :
    FinitelySupportedSpherical F perv G ⥤ GradedObject N (F.D (𝟙_ (Type u))) :=
  Functor.pi' fun lam => ObjectProperty.ι _ ⋙ satakeConstantTerm F iB qB ⋙
    F.pull (TypeCat.ofHom fun _ : 𝟙_ (Type u) =>
      (QuotientGroup.mk (tPow k _ (G.cocharacter lam)) :
        AffineGrassmannian k (AddMonoidAlgebra k M) k)) ⋙
    shiftFunctor _ (G.rootDatum.toLinearMap b.twoRho lam)

end Transform

end AffineGrassmannian

end AlgebraicGeometry
