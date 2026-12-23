import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.AlgebraicGeometry.AffineGrassmannian.LoopAction
import Canon.AlgebraicGeometry.Perverse.EquivariantSheaf
import Canon.Comodule.Basic
import Canon.RepresentationTheory.Hecke.Geometric
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.CategoryTheory.Monoidal.Types.Basic
import Mathlib.RepresentationTheory.FDRep

universe w v₁ v₂ v₃ u₁ u₂ u₃ u

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory HopfAlgebra WithConv
open ComplementaryLemmas ComplementaryLemmas.ShriekSheafFormalism

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u₁} [Category.{v₁} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- `act^*M ≅ pr₂^*M` on `K × X`, for `M ∈ D(X)` and `act : K × X ⟶ X`. For a connected group `K`
and `M` in the heart this says that `M` is `K`-equivariant. In general an equivariant object carries
such an isomorphism, compatible with the multiplication of `K`: see `CategoricalHecke`.
See more: frenkel-langlands-loop-groups, §10.2.3, unnumbered (p. 314).
Catalogue: rt-con-categorical-hecke-algebra-h-k-k-equivariant-d-modules-g-k. -/
def IsEquivariant {K X : C} (act : K ⊗ X ⟶ X) : ObjectProperty (F.D X) :=
  fun M => Nonempty ((F.pull act).obj M ≅ (F.pull (snd K X)).obj M)

/-- The categorical Hecke algebra `H(G((t)), K)`: the `K`-equivariant objects of the heart `perv` of
`D(X)`, for the left action of `K` on `X = G((t))/K`. An object carries a lifting of the action of
`K`, compatible with the multiplication of `K`, and the morphisms respect it.
See more: frenkel-langlands-loop-groups, §10.2.3, unnumbered (p. 314).
Catalogue: rt-con-categorical-hecke-algebra-h-k-k-equivariant-d-modules-g-k. -/
abbrev CategoricalHecke [IsCoherent F] (K : C) [GrpObj K] {X : C} [ModObj K X]
    (perv : ObjectProperty (F.D X)) : Type _ :=
  EquivariantSheaf F K perv

/-- The inverse image of `pr₁^*M ⊗ pr₂^*A` along `(l, y)` is `l^*M ⊗ y^*A`. -/
def _root_.ComplementaryLemmas.ShriekSheafFormalism.pullExternal {T L Y : C} (l : T ⟶ L) (y : T ⟶ Y)
    (M : F.D L) (A : F.D Y) :
    (F.pull (lift l y)).obj ((F.pull (fst L Y)).obj M ⊗ (F.pull (snd L Y)).obj A) ≅
      (F.pull l).obj M ⊗ (F.pull y).obj A :=
  (Functor.Monoidal.μIso (F.pull (lift l y)) _ _).symm ≪≫
    tensorIso (((F.pullComp (lift l y) (fst L Y)).app M).symm ≪≫ eqToIso (by rw [lift_fst]))
      (((F.pullComp (lift l y) (snd L Y)).app A).symm ≪≫ eqToIso (by rw [lift_snd]))

variable {F} {K L Y X Z : C} [GrpObj K] [RightActObj K L] [ModObj K Y]
  (d : BalancedQuotient K L Y X Z)

/-- If `q^*N ≅ π^*M ⊠ A` on `L × Y`, then the inverse image of `N` along `[l, y]` is
`π(l)^*M ⊗ y^*A`. -/
def _root_.ComplementaryLemmas.ShriekSheafFormalism.balancedFibre {N : F.D Z} {M : F.D X} {A : F.D Y}
    (e : (F.pull d.q).obj N ≅
      (F.pull (fst L Y)).obj ((F.pull d.π).obj M) ⊗ (F.pull (snd L Y)).obj A)
    {T : C} (l : T ⟶ L) (y : T ⟶ Y) :
    (F.pull (lift l y ≫ d.q)).obj N ≅ (F.pull (l ≫ d.π)).obj M ⊗ (F.pull y).obj A :=
  (F.pullComp (lift l y) d.q).app N ≪≫ (F.pull (lift l y)).mapIso e ≪≫ pullExternal F l y _ _ ≪≫
    whiskerRightIso ((F.pullComp l d.π).symm.app M) _

variable (F) in
/-- The twisted product `M ⊠~ A ∈ D(L ×^K Y)` of `M ∈ D(L/K)` and a `K`-equivariant `A` in the heart
`perv` of `D(Y)`, with `q^*(M ⊠~ A) ≅ π^*M ⊠ A` on `L × Y`, for the quotients `π : L ⟶ L/K` and
`q : L × Y ⟶ L ×^K Y`. The isomorphism respects the action of `K` on `A`: as `[l g, y] = [l, g y]`,
its inverse images at `(l g, y)` and `(l, g y)` differ by the lifting of the action of `g` to `A`.
See more: zhu-intro-affine-grassmannians, §A.1.2, unnumbered (p. 86).
Catalogue: rt-con-tensor-action-rep-dc-mod-hecke-convolution. -/
structure TwistedProduct [IsCoherent F] (perv : ObjectProperty (F.D Y)) where
  /-- `(M, A) ↦ M ⊠~ A`. -/ obj : F.D X × F.CategoricalHecke K perv ⥤ F.D Z
  /-- `q^*(M ⊠~ A) ≅ pr₁^*π^*M ⊗ pr₂^*A`. -/
  pullIso : obj ⋙ F.pull d.q ≅ (F.pull d.π ⋙ F.pull (fst L Y)).prod
    (EquivariantSheaf.forget K perv ⋙ F.pull (snd L Y)) ⋙ tensor (F.D (L ⊗ Y))
  /-- The isomorphism respects the action of `K` on `A`. -/
  pullIso_smul (M : F.D X) (A : F.CategoricalHecke K perv) {T : C} (l : T ⟶ L) (g : T ⟶ K)
    (y : T ⟶ Y) :
    (balancedFibre d (pullIso.app (M, A)) (lift l g ≫ RightActObj.act) y).hom ≫
        (eqToHom (by rw [d.lift_act_π]) ⊗ₘ A.obj.hom g y (g • y) rfl) =
      eqToHom (by rw [d.lift_act_q]) ≫ (balancedFibre d (pullIso.app (M, A)) l (g • y)).hom

variable {d} in
/-- The functors `(M, V) ↦ H_V ⋆ M` by which the algebraic representations of the Langlands dual
group, `Hd` its ring of regular functions, act by Hecke convolution: `m_!(M ⊠~ H_V)` along
`m : L ×^K Y ⟶ W`, for a functor `V ↦ H_V` to the `K`-equivariant objects. For `K = G[[t]]` this is
geometric Satake; for the action on `Dc-mod` the spaces `X = Y = W` are the affine Grassmannian, the
sheaves are critically twisted, and `m[g, y] = g·y`. The page does not define `⋆`; the formula
`m_!(M ⊠~ H_V)` is a convention of this library.
See more: frenkel-langlands-loop-groups, §10.3.6, unnumbered (p. 330).
Catalogue: rt-con-tensor-action-rep-dc-mod-hecke-convolution. -/
def heckeAction [IsCoherent F] {perv : ObjectProperty (F.D Y)} {k Hd : Type*} [Field k]
    [CommRing Hd] [HopfAlgebra k Hd] (T : F.TwistedProduct d perv) {W : C} {m : Z ⟶ W}
    (_hm : F.compactifiable m) (S : FDComod k Hd ⥤ F.CategoricalHecke K perv) :
    F.D X × FDComod k Hd ⥤ F.D W :=
  (𝟭 _).prod S ⋙ T.obj ⋙ F.pushShriek m

end CategoryTheory.ShriekSheafFormalism

namespace CategoryTheory

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  (P : Type u₃) [Category.{v₃} P]

/-- A functor `P ⥤ C(F₁, F₂; T)` by its components `P ⥤ A`, `P ⥤ B`, `F₁(a) ⟶ b ⟶ F₂(a)` over `T_a`.
See more: mirkovic-vilonen-geometric-satake, (A.5)-(A.6).
Catalogue: rt-con-g-equivariant-gluing-functor-via-local-systems-g. -/
structure GluingFunctorData (F₁ F₂ : A ⥤ B) (T : F₁ ⟶ F₂) where
  /-- The `A`-component. -/ toA : P ⥤ A
  /-- The `B`-component. -/ toB : P ⥤ B
  /-- `m : F₁(a) ⟶ b`. -/ m : toA ⋙ F₁ ⟶ toB
  /-- `n : b ⟶ F₂(a)`. -/ n : toB ⟶ toA ⋙ F₂
  /-- `n ∘ m = T_a`. -/ m_comp_n : ∀ p, m.app p ≫ n.app p = T.app (toA.obj p)

variable (A B) in
/-- The data of (A.5): `P = P_S̃(G × Z)`, `A = P_S(G × U)`, `B` (`k`-local systems on `G`),
`j̃^*`, `ᵖj̃_!`, `ᵖj̃_*`, `F̃_λ = Rπ_! i^*`, `ᵖj̃_!j̃^* ⟶ 𝟭 ⟶ ᵖj̃_*j̃^*` and `ᵖj̃_! ⟶ ᵖj̃_*`.
See more: mirkovic-vilonen-geometric-satake, (A.5)-(A.6).
Catalogue: rt-con-g-equivariant-gluing-functor-via-local-systems-g. -/
structure OpenGluingDatum where
  /-- `j̃^*`. -/ restrict : P ⥤ A
  /-- `ᵖj̃_!`. -/ extendShriek : A ⥤ P
  /-- `ᵖj̃_*`. -/ extendStar : A ⥤ P
  /-- `F̃_λ = Rπ_! i^*`. -/ stalk : P ⥤ B
  /-- `ᵖj̃_!j̃^* ⟶ 𝟭`. -/ counit : restrict ⋙ extendShriek ⟶ 𝟭 P
  /-- `𝟭 ⟶ ᵖj̃_*j̃^*`. -/ unit : 𝟭 P ⟶ restrict ⋙ extendStar
  /-- `ᵖj̃_! ⟶ ᵖj̃_*`. -/ norm : extendShriek ⟶ extendStar
  /-- `ᵖj̃_!j̃^*F ⟶ F ⟶ ᵖj̃_*j̃^*F` composes to the norm map at `j̃^*F`. -/
  counit_comp_unit : ∀ p, counit.app p ≫ unit.app p = norm.app (restrict.obj p)

variable {P} in
/-- `Ẽ : P ⥤ C(F̃₁, F̃₂; T̃)`, `F̃ ↦ (F̃|_{G×U}, F̃_λ(F̃))` with the factorisation `F̃_λ` of
`ᵖj̃_!j̃^*F̃ ⟶ F̃ ⟶ ᵖj̃_*j̃^*F̃`.
See more: mirkovic-vilonen-geometric-satake, (A.5)-(A.6).
Catalogue: rt-con-g-equivariant-gluing-functor-via-local-systems-g. -/
def OpenGluingDatum.gluingFunctor (D : OpenGluingDatum A B P) :
    GluingFunctorData P (D.extendShriek ⋙ D.stalk) (D.extendStar ⋙ D.stalk)
      (Functor.whiskerRight D.norm D.stalk) :=
  ⟨D.restrict, D.stalk, Functor.whiskerRight D.counit D.stalk, Functor.whiskerRight D.unit D.stalk,
    fun p => by simp only [Functor.whiskerRight_app, ← Functor.map_comp, D.counit_comp_unit]⟩

end CategoryTheory

/-- `μ ↦ ⟨μ, 2ρ_GF⟩ = ⟨μ, 2ρ_G − 2ρ_F⟩`, for bases of `G` and of its Levi `F` on one torus.
See more: beilinson-drinfeld-hitchin, §5.3.28, equation (279).
Catalogue: rt-con-diagram-gr-g-gr-p-gr-f-stratification-category-p-f. -/
def RootPairing.Base.leviDegree {ι ι' M N : Type*} [Fintype ι] [Fintype ι'] [AddCommGroup M]
    [AddCommGroup N] {PG : RootDatum ι M N} {PF : RootDatum ι' M N} (bG : PG.Base) (bF : PF.Base) :
    N →ₗ[ℤ] ℤ :=
  PG.toLinearMap (bG.twoRho - bF.twoRho)

namespace AlgebraicGeometry.AffineGrassmannian

variable (k : Type u) [CommRing k] (H : Type u) [CommRing H] [HopfAlgebra k H]
  {ι ι' M N : Type*} [Fintype ι] [Fintype ι'] [AddCommGroup M] [AddCommGroup N]
  {PG : RootDatum ι M N} {PF : RootDatum ι' M N}

/-- `Gr_G → Gr_{G'}` induced by `φ : H' → H` (`G → G'`), through `G(R) → G'(R)`
(`HopfAlgebra.Points.comap`); the maps `i`, `π` of (279).
See more: beilinson-drinfeld-hitchin, §5.3.28, equation (279).
Catalogue: rt-con-diagram-gr-g-gr-p-gr-f-stratification-category-p-f. -/
def map {H' : Type u} [CommRing H'] [HopfAlgebra k H'] (φ : H' →ₐc[k] H) :
    AffineGrassmannian k H k → AffineGrassmannian k H' k :=
  Quotient.map' (Points.comap k φ _) fun a b hab => by
    obtain ⟨g, hg⟩ := QuotientGroup.leftRel_apply.mp hab
    exact QuotientGroup.leftRel_apply.mpr
      ⟨Points.comap k φ _ g, by rw [← map_inv, ← map_mul, ← hg]; rfl⟩

/-- The left action `G(O) × Gr_G ⟶ Gr_G`, `(g, x) ↦ g·x`.
See more: frenkel-langlands-loop-groups, §10.3.5, unnumbered (p. 327).
Catalogue: rt-def-categorical-spherical-hecke-category-h-g-t. -/
def arcAction : ArcGroup k H k ⊗ AffineGrassmannian k H k ⟶ AffineGrassmannian k H k :=
  TypeCat.ofHom fun p => ArcGroup.toLoopGroup k H k p.1 • p.2

/-- The spherical Hecke category `H(G((t)), G[[t]])`: the `G[[t]]`-equivariant objects of the heart
`perv` (D-modules, perverse sheaves) of `D(Gr)`, for a sheaf theory on the functors of `k`-algebras.
The affine Grassmannian `Gr` is the functor `R ↦ G(R((t)))/G(R[[t]])`, on which `R ↦ G(R[[t]])` acts
by left translations.
See more: frenkel-langlands-loop-groups, §10.3.5, unnumbered (p. 327).
Catalogue: rt-def-categorical-spherical-hecke-category-h-g-t. -/
def SphericalHecke (F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u)) [IsCoherent F]
    (perv : ObjectProperty (F.D (loopCosetFunctor k H))) : Type _ :=
  F.CategoricalHecke (arcGroup k H).X perv
deriving Category

/-- The sheaf on the affine Grassmannian beneath an object of the spherical Hecke category. -/
def _root_.ComplementaryLemmas.sphericalSheaf (F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u))
    [IsCoherent F] (perv : ObjectProperty (F.D (loopCosetFunctor k H))) :
    SphericalHecke k H F perv ⥤ F.D (loopCosetFunctor k H) where
  obj M := M.obj.obj
  map f := f.hom.hom

/-- The objects `M` of `D(Gr)` supported on a set `S` of `k`-points of the affine Grassmannian: the
inverse image `x^*M` is zero for every `x ∈ Gr(k)` outside `S`. -/
def _root_.ComplementaryLemmas.supportedOn (F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u))
    (S : Set (AffineGrassmannian k H k)) : ObjectProperty (F.D (loopCosetFunctor k H)) :=
  fun M => ∀ x : 𝟙_ _ ⟶ loopCosetFunctor k H, x.app (.of k k) PUnit.unit ∉ S →
    Limits.IsZero ((F.pull x).obj M)

/-- `i(GR_P^ζ) ⊆ GR_G`, `GR_P^ζ = π⁻¹(GR_F^ζ)`, `GR_F^ζ = ⋃_{μ ∈ ζ} Orb_μ`, `ζ ∈ X_*(T)/ℤΦ_F^∨`.
See more: beilinson-drinfeld-hitchin, §5.3.28, equation (279).
Catalogue: rt-con-diagram-gr-g-gr-p-gr-f-stratification-category-p-f. -/
def parabolicStratum {HP HF : Type u} [CommRing HP] [HopfAlgebra k HP] [CommRing HF]
    [HopfAlgebra k HF] (i : H →ₐc[k] HP) (π : HF →ₐc[k] HP) (PF : RootDatum ι' M N)
    (cochar : N → HF →ₐc[k] LaurentPolynomial k) (ζ : PF.DualCenterCharacters) :
    Set (AffineGrassmannian k H k) :=
  map k HP i '' (map k HP π ⁻¹'
    ⋃ (μ : N) (_ : (PF.corootSpan ℤ).mkQ μ = ζ), cartanOrbit k HF (cochar μ))

/-- `GR_F^n ⊆ GR_F` (`H` is `F`'s): the union of `Orb_μ` with `⟨μ, 2ρ_GF⟩ = n`.
See more: beilinson-drinfeld-hitchin, §5.3.28, equation (279).
Catalogue: rt-con-diagram-gr-g-gr-p-gr-f-stratification-category-p-f. -/
def leviDegreePiece (bG : PG.Base) (bF : PF.Base) (cochar : N → H →ₐc[k] LaurentPolynomial k)
    (n : ℤ) : Set (AffineGrassmannian k H k) :=
  ⋃ (μ : N) (_ : bG.leviDegree bF μ = n), cartanOrbit k H (cochar μ)

/-- `P_F'' = ⊕ₙ P_F^n[-n]`: the `M` with `(j_{n!}j_n^*M)[n]` perverse for `j_n : GR_F^n ↪ GR_F`.
See more: beilinson-drinfeld-hitchin, §5.3.28, equation (279).
Catalogue: rt-con-diagram-gr-g-gr-p-gr-f-stratification-category-p-f. -/
def shiftedLeviPerverse (F : ShriekSheafFormalism.{w} (Type u))
    (perv : ObjectProperty (F.D (AffineGrassmannian k H k))) (bG : PG.Base) (bF : PF.Base)
    (cochar : N → H →ₐc[k] LaurentPolynomial k) : ObjectProperty (F.D (AffineGrassmannian k H k)) :=
  fun M => ∀ n : ℤ, perv ((shiftFunctor _ n).obj ((F.pushShriek (TypeCat.ofHom
    (Subtype.val : leviDegreePiece k H bG bF cochar n → _))).obj
      ((F.pull (TypeCat.ofHom Subtype.val)).obj M)))

/-- `Gr^ε`: the union of `Orb_μ` with `⟨2ρ, μ⟩ ≡ ε` mod 2 (`dim Orb_μ = ⟨2ρ, μ_dom⟩`).
See more: mirkovic-vilonen-geometric-satake, §6, p. 20, prose.
Catalogue: rt-con-parity-decomposition-gr-gr-gr-induced-z2-grading-pgo. -/
def parityPiece (b : PG.Base) (cochar : N → H →ₐc[k] LaurentPolynomial k) (ε : ZMod 2) :
    Set (AffineGrassmannian k H k) :=
  ⋃ (μ : N) (_ : b.parity μ = ε), cartanOrbit k H (cochar μ)

/-- The degree-`ε` part of `P_{G(O)}(Gr, k) = SphericalHecke k H F perv`: the objects supported on
`Gr^ε`.
See more: mirkovic-vilonen-geometric-satake, §6, p. 20, prose.
Catalogue: rt-con-parity-decomposition-gr-gr-gr-induced-z2-grading-pgo. -/
def sphericalParity (F : ShriekSheafFormalism.{w} (CommAlgCat.{u} k ⥤ Type u)) [IsCoherent F]
    (perv : ObjectProperty (F.D (loopCosetFunctor k H))) (b : PG.Base)
    (cochar : N → H →ₐc[k] LaurentPolynomial k) (ε : ZMod 2) :
    ObjectProperty (SphericalHecke k H F perv) :=
  (supportedOn k H F (parityPiece k H b cochar ε)).inverseImage (sphericalSheaf k H F perv)

end AlgebraicGeometry.AffineGrassmannian
