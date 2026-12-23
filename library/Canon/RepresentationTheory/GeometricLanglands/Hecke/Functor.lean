import Canon.RepresentationTheory.GeometricLanglands.Satake
import Mathlib.AlgebraicGeometry.Limits

noncomputable section

universe w v u

open CategoryTheory Limits MonoidalCategory

namespace CategoryTheory.ShriekSheafFormalism

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  (F : ShriekSheafFormalism.{w} C)

/-- The abelianized Hecke correspondence `^L_ab Hecke^{μ,x̃} ⊂ ^LHiggs × ^LHiggs`, the graph of the
translation isomorphism `^LTrans_{μ,x̃}`: the span `p = 𝟙`, `q = ^LTrans_{μ,x̃}` out of `^LHiggs`.
See more: donagi-pantev-langlands-hitchin, Appendix A, p. 67-68, prose.
Catalogue: rt-con-hecke-modification-2. -/
def abelianizedHeckeCorrespondence {Higgs : C} (trans : Higgs ≅ Higgs) : WalkingSpan ⥤ C :=
  span (𝟙 Higgs) trans.hom

/-- The abelianized Hecke functor `^L_ab H_{μ,x̃}(K) = q_*(p^*K ⊗ O)`, the integral transform along
`abelianizedHeckeCorrespondence` whose kernel is the structure sheaf `O` of the graph.
See more: donagi-pantev-langlands-hitchin, Appendix A, p. 67-68, prose.
Catalogue: rt-con-hecke-modification-2. -/
def abelianizedHeckeFunctor {Higgs : C} (trans : Higgs ≅ Higgs) : F.D Higgs ⥤ F.D Higgs :=
  F.pull (𝟙 Higgs) ⋙ tensorRight (𝟙_ (F.D Higgs)) ⋙ F.pushShriek trans.hom

/-- FGV's `'xH_n^λ : D(Q^{-µ,x}) → D(Q^{-µ-λ,x})`,
`K ↦ 'h→_!('h←^*K ⊗ 'q^*IC_λ) ⊗ Q_ℓ(dim Bun_n/2)[dim Bun_n]`, for `'h← : Z ⟶ Q`, `'h→ : Z ⟶ Q'`
and `'q : Z ⟶ Y` of `Z^{λ,µ,x}`, `IC_λ ∈ D(Y)`, `tate = Q_ℓ(dim Bun_n/2)` on `Q'`, and
`dim Bun_n = n²(g - 1)` for a curve of genus `g`.
See more: fgv-whittaker-patterns, §A.1, unnumbered.
Catalogue: rt-con-hecke-functor-q-stacks-xh-n. -/
def primeHeckeFunctor {Z Q Q' Y : C} (hl : Z ⟶ Q) (hr : Z ⟶ Q') (q : Z ⟶ Y) (ic : F.D Y)
    (tate : F.D Q') (n g : ℕ) : F.D Q ⥤ F.D Q' :=
  F.pull hl ⋙ tensorRight ((F.pull q).obj ic) ⋙ F.pushShriek hr ⋙ tensorRight tate ⋙
    shiftFunctor (F.D Q') ((n : ℤ) ^ 2 * ((g : ℤ) - 1))

end CategoryTheory.ShriekSheafFormalism

namespace AlgebraicGeometry

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The Hecke correspondence `Bun ←h← Hecke →h→ X° × Bun` (`Bun = Bun_G^{x_1,…,x_n}`), as a
surrogate for the moduli space: a span `Bun ← Hecke → X° × Bun` together with, for each
`b = (x, P')`, an identification `fiberGr b` of the fibre of `h→` over `b` with
`Gr_G = G(K)/G(O)`, in the role of `Gr_x^{P'}` trivialised on `D_x`. The type enforces only this:
`h←` and `fiberGr` are free data, and `Bun`, `X°` are arbitrary types, not tied to `G` or to a
curve.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, prose.
Catalogue: rt-con-hecke-correspondence-2. -/
structure HeckeCorrespondence (Bun Xo : Type u) where
  /-- `Hecke`, in the role of the moduli of `(P, P', x, φ)`. -/
  hecke : Type u
  hLeft : hecke → Bun
  hRight : hecke → Xo × Bun
  /-- An identification, free data, of the fibre of `h→` over `b = (x, P')` with `Gr_G`, in the
  role of `Gr_x^{P'} ≅ Gr_G`. -/
  fiberGr (b : Xo × Bun) : {z // hRight z = b} ≃ AffineGrassmannian k H k

namespace HeckeCorrespondence

variable {k H} {Bun Xo : Type u} (Hc : HeckeCorrespondence k H Bun Xo)

/-- The stratum of relative position `λ`: the `z` whose point of `Gr_x^{P'}` lies in `Orb_λ`
(independent of the trivialisation, `Orb_λ` being `G(O)`-stable).
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, prose.
Catalogue: rt-con-hecke-correspondence-2. -/
def stratum (lam : H →ₐc[k] LaurentPolynomial k) : Set Hc.hecke :=
  {z | Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩ ∈ AffineGrassmannian.cartanOrbit k H lam}

variable {E LG : Type u} [Field E] [Group LG] (F : ShriekSheafFormalism.{w} (Type u))
  {perv : ObjectProperty (F.D (AffineGrassmannian k H k))}
  (S : FDRep E LG ⥤
    (perv ⊓ F.IsEquivariant (AffineGrassmannian.arcAction k H)).FullSubcategory)

/-- The relative position `Hecke → Gr_G`: the identifications `fiberGr` of the fibres of `h→` with
`Gr_G`, put together to one map. -/
def position : Hc.hecke ⟶ AffineGrassmannian k H k :=
  TypeCat.ofHom fun z => Hc.fiberGr (Hc.hRight z) ⟨z, rfl⟩

/-- `V ↦ F_V^glob ∈ D(Hecke)`, the spread of the Satake sheaves `S(V)`, which are `G(O)`-equivariant
objects of the heart `perv` of `D(Gr_G)`. It is the inverse image of `S(V)` under the relative
position `Hecke → Gr_G`, so it is a functor of `V`, and any two choices are isomorphic. On each fibre
`Gr_x^{P'} ≅ Gr_G` of `h→` it restricts to `S(V)`. As `S(V)` is `G(O)`-equivariant, other
trivialisations of the `P'` on the discs `D_x` give isomorphic sheaves `F_V^glob`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, prose.
Catalogue: rt-con-hecke-correspondence-2. -/
structure GlobalKernel where
  /-- `V ↦ F_V^glob`. -/
  kernel : FDRep E LG ⥤ F.D Hc.hecke
  /-- `F_V^glob` is the inverse image of `S(V)`, naturally in `V`. -/
  iso : kernel ≅ S ⋙ ObjectProperty.ι _ ⋙ F.pull Hc.position

variable {Hc F S}

/-- The Hecke functor `H_V(M) = h→_!(h←^*M ⊗ F_V^glob)` from `D(Bun)` to `D(X° × Bun)`.
See more: frenkel-gaitsgory-local-geometric-langlands, §0.1, prose.
Catalogue: rt-con-hecke-correspondence-2. -/
def GlobalKernel.heckeFunctor (K : Hc.GlobalKernel F S) (V : FDRep E LG) :
    F.D Bun ⥤ F.D (Xo × Bun) :=
  F.pull (TypeCat.ofHom Hc.hLeft) ⋙ tensorRight (K.kernel.obj V) ⋙
    F.pushShriek (TypeCat.ofHom Hc.hRight)

variable (Hc F) in
/-- The minuscule Hecke functor `H_i : D(Bun) → D(Bun × X°)`: pull back along `h←` and push forward
along `(h→, s)`, both restricted to the stratum `H_i = Hecke^λ` (`λ = ω_i`, for `Bun_n`).
See more: agkrrv-restricted-variation, §20.3.1, unnumbered.
Catalogue: rt-con-minuscule-hecke-functor. -/
def minusculeHeckeFunctor (lam : H →ₐc[k] LaurentPolynomial k) : F.D Bun ⥤ F.D (Bun × Xo) :=
  F.pull (TypeCat.ofHom fun z : Hc.stratum lam => Hc.hLeft z) ⋙
    F.pushShriek (TypeCat.ofHom fun z : Hc.stratum lam => (Hc.hRight z).swap)

/-- The Hecke property for `E` ramified at `y` (`Bun = Bun_{G,y}`): the Hecke functors are those of
a correspondence over `X ∖ y`, and `H_V(M) ≅ V_{E|_{X∖y}} ⊠ M` for every `V`, where `Eloc V` is
`V_E` on `X` and `E|_{X∖y}` is its pullback to `X ∖ y`.
See more: frenkel-lectures-langlands-cft, §9.7, p. 118, prose.
Catalogue: rt-con-hecke-functors-hecke-property-modified-local-system-ramified. -/
def GlobalKernel.IsRamifiedEigensheaf {X : Type u} {y : X}
    {Hc : HeckeCorrespondence k H Bun {x : X // x ≠ y}} (K : Hc.GlobalKernel F S)
    (Eloc : FDRep E LG → F.D X) (M : F.D Bun) : Prop :=
  ∀ V, Nonempty ((K.heckeFunctor V).obj M ≅
    (F.pull (TypeCat.ofHom (Prod.fst : {x : X // x ≠ y} × Bun → _))).obj
      ((F.pull (TypeCat.ofHom (Subtype.val : {x : X // x ≠ y} → X))).obj (Eloc V)) ⊗
    (F.pull (TypeCat.ofHom (Prod.snd : {x : X // x ≠ y} × Bun → Bun))).obj M)

end HeckeCorrespondence

/-- `X ∖ x`, for a closed point `x`.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
def Scheme.puncture (X : Scheme.{u}) (x : X) (hx : IsClosed ({x} : Set X)) : X.Opens :=
  ⟨{x}ᶜ, hx.isOpen_compl⟩

/-- The non-separated curve `X(x) = X₋ ⊔_{X∖x} X₊`, two copies of `X` glued along `X ∖ x`.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
def Scheme.nonseparatedCurve (X : Scheme.{u}) (x : X) (hx : IsClosed ({x} : Set X)) : Scheme.{u} :=
  pushout (X.puncture x hx).ι (X.puncture x hx).ι

/-- `Bun_G(X₋, x₋) ← Bun_G(X(x), x₋ ∪ x₊) → Bun_G(X₊, x₊)`, with
`Bun_G(X(x), x₋ ∪ x₊) = Bun_G(X, x) ×_{Bun_G(X∖x)} Bun_G(X, x)` the 2-fibre product of groupoids
along the restriction `res`: the comma category `Comma res res`, whose objects are
`(P₋, P₊, φ : P₋|_{X∖x} ≅ P₊|_{X∖x})`, carrying the gluing isomorphism `φ`. The span is the functor
`(Comma.fst, Comma.snd)` to `B × B`, its two legs.
See more: ben-zvi-nadler-betti, §4.5, unnumbered.
Catalogue: rt-con-hecke-correspondence-bung-iwahori-level-structure. -/
def iwahoriHeckeCorrespondence {B B₀ : Type u} [Groupoid.{v} B] [Groupoid.{v} B₀] (res : B ⥤ B₀) :
    Comma res res ⥤ B × B :=
  (Comma.fst res res).prod' (Comma.snd res res)

end AlgebraicGeometry
