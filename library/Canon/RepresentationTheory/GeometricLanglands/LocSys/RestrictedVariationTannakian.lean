import Canon.RepresentationTheory.GeometricLanglands.Satake.SphericalPerverse
import Mathlib.Algebra.Category.CommAlgCat.Basic
import Mathlib.Algebra.Category.Grp.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.DirectSum.Basic
import Mathlib.Algebra.Module.Submodule.Bilinear
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.TStructure.Basic

universe w u v₁ v₂ v₃ u₁ u₂ u₃

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace CategoryTheory.LaxBraidedFunctor

open Triangulated

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] [BraidedCategory A]
  {B : Type u₃} [Category.{v₃} B] [Preadditive B] [HasZeroObject B] [HasShift B ℤ]
  [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [MonoidalCategory B]
  [SymmetricCategory B]
  {D : Type u₂} [Category.{v₂} D] [Preadditive D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [MonoidalCategory D]
  [SymmetricCategory D]

/-- A point of `Maps(Rep(G), H)` with values in `D = QCoh(S) ⊗ H`: a lax braided functor
`F : Rep(G) → D` that is symmetric monoidal (`ε`, `μ` invertible), exact, right t-exact
(`F(D^{≤n}) ⊆ D^{≤n}`) and continuous: it preserves coproducts (AGKRRV footnote 11, §0.9.4,
read on the homotopy category as in `Tannakian.Gentle`). For `D = QCoh(S) ⊗ QLisse(X)` these
would be the `S`-points of `LocSys^restr_G(X)` (§1.4.2, §0.5.4), which the library cannot form.
See more: agkrrv-restricted-variation, §1.8.1, unnumbered (p. 32).
See more: agkrrv-restricted-variation, §1.4.2, unnumbered, eq. (1.7) (p. 28).
See more: agkrrv-restricted-variation, §0.5.4, unnumbered (p. 10).
Catalogue: rt-def-prestack-maps-h. -/
def IsRightTExactBraided (tB : TStructure B) (tD : TStructure D) :
    ObjectProperty (LaxBraidedFunctor B D) := fun F =>
  IsIso (Functor.LaxMonoidal.ε F.toFunctor) ∧
    (∀ X Y : B, IsIso (Functor.LaxMonoidal.μ F.toFunctor X Y)) ∧
    (∃ _ : F.toFunctor.CommShift ℤ, F.toFunctor.IsTriangulated) ∧
    (∀ (n : ℤ) (X : B), tB.le n X → tD.le n (F.obj X)) ∧
    ∀ J : Type v₃, PreservesColimitsOfShape (Discrete J) F.toFunctor

/-- The fibre of `Maps(Rep(P), H) → Maps(Rep(M), H)` (precomposition with `i : Rep(M) → Rep(P)`)
over the residual gerbe `pt/Stab_M(σ_M)`: the points `τ` of `Maps(Rep(P), H)` with
`i^* τ ≅ σ_M` as symmetric monoidal functors. Its full subcategory is
`Maps(Rep(P), H)_{σ_M}`; for `D = QCoh(S × X_dR)` it would be `LocSys^dR_{P,σ_M}(X)` (§4.3.1),
which the library cannot form.
See more: agkrrv-restricted-variation, §3.2.7, unnumbered (p. 44).
See more: agkrrv-restricted-variation, §4.3.1 (p. 56).
Catalogue: rt-con-maps-h-m-fiber-fixed-irreducible-levi-local-system. -/
def IsInParabolicFiber (i : A ⥤ B) [i.Braided] (tB : TStructure B) (tD : TStructure D)
    (σ : LaxBraidedFunctor A D) : ObjectProperty (LaxBraidedFunctor B D) := fun τ =>
  IsRightTExactBraided tB tD τ ∧ Nonempty (LaxBraidedFunctor.of (i ⋙ τ.toFunctor) ≅ σ)

/-- An (`e'`-)point `σ` of `Maps(Rep(G), H)` is irreducible relative to the family `P`, given as
the family `res i : Rep(G) → Rep(P_i)` of restrictions, when every fibre of `p^{P_i}` over `σ`
is empty.
See more: agkrrv-restricted-variation, §3.2.3, unnumbered (p. 44).
Catalogue: rt-def-irreducible-point-maps-h. -/
def IsIrreduciblePoint {ι : Type w} {P : ι → Type u₃} [∀ i, Category.{v₃} (P i)]
    [∀ i, Preadditive (P i)] [∀ i, HasZeroObject (P i)] [∀ i, HasShift (P i) ℤ]
    [∀ i (n : ℤ), (shiftFunctor (P i) n).Additive] [∀ i, Pretriangulated (P i)]
    [∀ i, MonoidalCategory (P i)] [∀ i, SymmetricCategory (P i)] (res : ∀ i, A ⥤ P i)
    [∀ i, (res i).Braided] (tP : ∀ i, TStructure (P i)) (tD : TStructure D)
    (σ : LaxBraidedFunctor A D) : Prop :=
  ∀ i τ, ¬ IsInParabolicFiber (res i) (tP i) tD σ τ

end CategoryTheory.LaxBraidedFunctor

namespace AlgebraicGeometry.AffineGroupScheme

variable {k : Type u} [CommRing k]

/-- The prestack `MapsGrp(H, G)`: an `A`-point is a homomorphism of group schemes over `Spec A`,
`H_A → G_A`, i.e. a morphism of group functors on `A`-algebras (`Under A`); base change along
`A → A'` restricts to `A'`-algebras.
See more: agkrrv-restricted-variation, §2.5.3, unnumbered, eq. (2.11) (p. 40).
Catalogue: rt-def-prestack-mapsgrp-group-scheme-homomorphisms. -/
def mapsGrp (H G : CommAlgCat.{u} k ⥤ GrpCat.{u}) : CommAlgCat.{u} k ⥤ Type (u + 1) where
  obj A := Under.forget A ⋙ H ⟶ Under.forget A ⋙ G
  map f := TypeCat.ofHom fun φ =>
    { app := fun X => φ.app ((Under.map f).obj X)
      naturality := fun _ _ g => φ.naturality ((Under.map f).map g) }
  map_id _ := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun φ => NatTrans.ext <| funext
    fun ⟨⟨⟨⟩⟩, X, g⟩ => congrArg (β := H.obj X ⟶ G.obj X)
      (fun h => φ.app ⟨⟨⟨⟩⟩, X, h⟩) (Category.id_comp g)
  map_comp f f' := TypeCat.Hom.ext <| TypeCat.Fun.ext <| funext fun φ => NatTrans.ext <| funext
    fun ⟨⟨⟨⟩⟩, X, g⟩ => congrArg (β := H.obj X ⟶ G.obj X)
      (fun h => φ.app ⟨⟨⟨⟩⟩, X, h⟩) (Category.assoc f f' g)

end AlgebraicGeometry.AffineGroupScheme

namespace CategoryTheory.Functor

variable {e : Type u} [Field e] {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A `Fil_Λ`-lift of a symmetric monoidal functor `ω : C → Vect_e` (for `C = Rep(G)^{c,♥}`
and `ω = F_σ` the fibre functor of a `G`-torsor, `Λ = R`, a linearly ordered abelian group):
increasing, exhaustive, separated `Λ`-filtrations of every `ω(X)`, jumping on the right (each
is constant on some `[r, s)`, `s > r`, as `Σ_{⟨χ, λ⟩ ≤ r}` is), preserved by every `ω(f)`, with
`Fil(1)` the unit filtration and `Fil(X ⊗ Y)_r = Σ_a μ(Fil(X)_a ⊗ Fil(Y)_{r-a})`. These
correspond to pairs `(σ_P, λ)`.
See more: agkrrv-restricted-variation, §25.4.7-25.4.8, unnumbered (p. 266).
Catalogue: rt-con-parabolic-reductions-g-torsor-correspond-filtered-lifts-fibe. -/
structure FilteredLift (ω : C ⥤ ModuleCat.{u} e) [ω.Monoidal] (Λ : Type w) [AddCommGroup Λ]
    [LinearOrder Λ] [IsOrderedAddMonoid Λ] where
  /-- The filtration `(F_σ(X))_r`. -/
  fil (X : C) : Λ → Submodule e (ω.obj X)
  /-- It is increasing. -/
  monotone_fil (X : C) : Monotone (fil X)
  /-- It is exhaustive. -/
  exists_fil_eq_top (X : C) : ∃ r, fil X r = ⊤
  /-- It is separated. -/
  exists_fil_eq_bot (X : C) : ∃ r, fil X r = ⊥
  /-- It jumps on the right: it is constant on some `[r, s)` with `s > r`. -/
  fil_eventually_const (X : C) (r : Λ) : ∃ s, r < s ∧ ∀ t, r ≤ t → t < s → fil X t = fil X r
  /-- Morphisms are filtered. -/
  map_fil_le {X Y : C} (f : X ⟶ Y) (r : Λ) : (fil X r).map (ω.map f).hom ≤ fil Y r
  /-- The unit is `e` in degree `0`. -/
  fil_unit (r : Λ) : fil (𝟙_ C) r = if 0 ≤ r then ⊤ else ⊥
  /-- The filtration on a tensor product: `fil (X ⊗ Y) r` is the supremum over `a` of the images
under `μ` of the products of `fil X a` and `fil Y (r - a)`. -/
  fil_tensor (X Y : C) (r : Λ) : fil (X ⊗ Y) r =
    ⨆ a : Λ, Submodule.map (LaxMonoidal.μ ω X Y).hom
      (Submodule.map₂ (TensorProduct.mk e (ω.obj X) (ω.obj Y)) (fil X a) (fil Y (r - a)))

end CategoryTheory.Functor

namespace MulAction

/-- The derived `G_O`-invariants of compactly supported functions on `X_f`: each orbit `o`
contributes `coh K n = H^n(K, k)` for `K = G_{O,x}` the stabiliser of its point `x = o.out`
(the cohomology of the classifying stack), in place of the one copy of `k` of the naive
invariants. Stabilisers along an orbit are conjugate
(`MulAction.stabilizer_smul_eq_stabilizer_map_conj`), so for `coh` invariant under conjugation,
as cohomology is, the summand does not depend on the point chosen.
See more: ben-zvi-sakellaridis-venkatesh-relative, p. 201, prose.
Catalogue: rt-con-derived-sense-g-o-invariants-x-f. -/
abbrev derivedOrbitInvariants (Γ X : Type*) [Group Γ] [MulAction Γ X]
    (coh : Subgroup Γ → ℕ → Type w) [∀ K n, AddCommGroup (coh K n)] (n : ℕ) :
    Type _ :=
  DirectSum (orbitRel.Quotient Γ X) fun o => coh (stabilizer Γ o.out) n

end MulAction

namespace AlgebraicGeometry.AffineGrassmannian

open HopfAlgebra

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {ι M N : Type*} [Fintype ι] [AddCommGroup M] [AddCommGroup N] [Module.Finite ℤ M]
  [Module.Finite ℤ N] (F : ShriekSheafFormalism.{w} (Type u))

/-- `Sat_G^T`: the objects of `Sat_G = P_{G(O)}(Gr_G)` isomorphic to a finite direct sum of
Tate twists `IC_μ(i)`, `μ` dominant, of the intersection complexes of `Gr_{≤μ}` normalised by
`IC_μ|_{Gr_μ} = ℚ_ℓ[⟨2ρ, μ⟩]`.
See more: zhu-intro-affine-grassmannians, §5.5, unnumbered (p. 79).
Catalogue: rt-con-subcategory-sat-g-t-spanned-shifted-ic-sheaves-dominant-cowe. -/
def IsSatakeTate [HasFiniteCoproducts (F.D (AffineGrassmannian k H k))]
    (perv : ObjectProperty (F.D (AffineGrassmannian k H k))) (G : SplitReductiveGroup k H ι M N)
    (b : G.rootDatum.Base)
    (tate : ℤ → F.D (AffineGrassmannian k H k) ⥤ F.D (AffineGrassmannian k H k)) :
    ObjectProperty (FinitelySupportedSpherical F perv G) := fun A =>
  ∃ (n : ℕ) (μ : Fin n → N) (_ : ∀ j, μ j ∈ b.dominantCoweights) (i : Fin n → ℤ)
    (ic : ∀ j, F.IntersectionComplex perv (orbitClosure G b (μ j)) (coweightOrbit G (μ j))
      (G.rootDatum.toLinearMap b.twoRho (μ j))),
    Nonempty (A.obj ≅ ∐ fun j => (tate (i j)).obj (ic j).obj)

end AlgebraicGeometry.AffineGrassmannian
