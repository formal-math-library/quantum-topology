import Canon.RepresentationTheory.HarishChandraBimodule.Cell
import Canon.CategoryTheory.Monoidal.Center
import Mathlib.CategoryTheory.Functor.Derived.LeftDerived

universe w w'

open CategoryTheory MonoidalCategory Limits LaurentPolynomial

namespace CategoryTheory

variable {A A' : Type*} [Category A] [Category A'] {C C' : Type*} [Category C] [Category C']
  [MonoidalCategory C] [MonoidalCategory C']

/-- A *central structure* on `F : A ⥤ C`: a half-braiding on each `F X`, natural in `X`. With
`toCenter` it is the datum of a lift of `F` to the Drinfeld centre `Z(C)`; for `F = Γ(G,-)`,
`C = HC`, it is the canonical central structure on global sections of `G`-equivariant
`D(G)`-modules.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.6, unnumbered (p. 12).
Catalogue: rt-con-global-sections-functor-g-equivariant-d-modules-drinfeld-cen. -/
structure Functor.CentralStructure (F : A ⥤ C) where
  /-- The half-braiding `F X ⊗ U ≅ U ⊗ F X`. -/
  halfBraiding : ∀ X, HalfBraiding (F.obj X)
  /-- Each `F f` is a morphism of half-braided objects. -/
  comm : ∀ {X Y : A} (f : X ⟶ Y) (U : C),
    (F.map f ▷ U) ≫ ((halfBraiding Y).β U).hom = ((halfBraiding X).β U).hom ≫ (U ◁ F.map f)

namespace Functor.CentralStructure

variable {F : A ⥤ C} (h : F.CentralStructure)

/-- The functor `A ⥤ Z(C)`, `X ↦ (F X, β_X)`, defined by a central structure; for `F = Γ(G,-)`
this is `Γ(G,-) : D(G)-mod^G → Z(HC)`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.6, unnumbered (p. 12).
Catalogue: rt-con-global-sections-functor-g-equivariant-d-modules-drinfeld-cen. -/
@[simps]
def toCenter : A ⥤ Center C where
  obj X := ⟨F.obj X, h.halfBraiding X⟩
  map f := ⟨F.map f, h.comm f⟩
  map_id X := Center.ext _ _ (F.map_id X)
  map_comp f g := Center.ext _ _ (F.map_comp f g)

/-- The central structure on `G ⋙ F` restricted from one on `F`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.3, unnumbered (p. 10).
Catalogue: rt-con-exact-functor-c-cs-z. -/
def precomp (G : A' ⥤ A) : (G ⋙ F).CentralStructure where
  halfBraiding Y := h.halfBraiding (G.obj Y)
  comm f U := h.comm (G.map f) U

/-- `CS → Z(DHC)`: for `F = RΓ ∘ p_o ∘ ĤC : D(CS) → DHC` with its central structure, the lift
to the centre `Z(C)` of its restriction to the heart `CS` (in degree `0`). Its half-braidings are
against all of `C = DHC`; `ĥc`, with values in `Z(HC)`, is `HeartCorestriction.toCenter`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.3, unnumbered (p. 10).
Catalogue: rt-con-exact-functor-c-cs-z. -/
noncomputable def heartToCenter {S : Type*} [Category S] [Abelian S] [HasDerivedCategory.{w} S]
    {F : DerivedCategory S ⥤ C} (h : F.CentralStructure) : S ⥤ Center C :=
  (h.precomp (DerivedCategory.singleFunctor S 0)).toCenter

/-- A *corestriction to the heart* of the central functor `F : D(S) ⥤ C` along a lax monoidal
functor `ι : C₀ ⥤ C` (intended: the fully faithful inclusion `HC ⊂ DHC`, lax monoidal with `μ` the
truncation to `H⁰` of the derived convolution): a functor `F₀ : S ⥤ C₀` with
`e : F₀ ⋙ ι ≅ F ∘ (-)[0]` and a central structure on `F₀` which `ι` carries to that of `F`: the
half-braiding of `F` at `X[0]` against `ι U₀`, conjugated by `e` and followed by `μ`, is `μ`
followed by `ι` of that of `F₀ X` at `U₀`. For fully faithful `ι` it is unique; that it exists and
`ĥc` is exact is Proposition 3.1 (a statement).
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.3, unnumbered (p. 10).
Catalogue: rt-con-exact-functor-c-cs-z. -/
structure HeartCorestriction {S : Type*} [Category S] [Abelian S] [HasDerivedCategory.{w} S]
    {F : DerivedCategory S ⥤ C} (h : F.CentralStructure) {C₀ : Type*} [Category C₀]
    [MonoidalCategory C₀] (ι : C₀ ⥤ C) [ι.LaxMonoidal] (F₀ : S ⥤ C₀)
    (e : F₀ ⋙ ι ≅ DerivedCategory.singleFunctor S 0 ⋙ F) where
  /-- The central structure on `F₀`. -/
  central : F₀.CentralStructure
  /-- `ι` carries it to the central structure of `F` on the heart, through `μ` of `ι`. -/
  compat : ∀ (X : S) (U : C₀),
    (e.app X).hom ▷ ι.obj U ≫
        ((h.halfBraiding ((DerivedCategory.singleFunctor S 0).obj X)).β (ι.obj U)).hom ≫
          ι.obj U ◁ (e.app X).inv ≫ Functor.LaxMonoidal.μ ι _ _ =
      Functor.LaxMonoidal.μ ι _ _ ≫ ι.map ((central.halfBraiding X).β U).hom

/-- `ĥc : CS → Z(HC)`, the lift to the centre of `HC` given by a corestriction to the heart.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §3.3, unnumbered (p. 10).
Catalogue: rt-con-exact-functor-c-cs-z. -/
abbrev HeartCorestriction.toCenter {S : Type*} [Category S] [Abelian S]
    [HasDerivedCategory.{w} S] {F : DerivedCategory S ⥤ C} {h : F.CentralStructure}
    {C₀ : Type*} [Category C₀] [MonoidalCategory C₀] {ι : C₀ ⥤ C} [ι.LaxMonoidal] {F₀ : S ⥤ C₀}
    {e : F₀ ⋙ ι ≅ DerivedCategory.singleFunctor S 0 ⋙ F} (d : h.HeartCorestriction ι F₀ e) :
    S ⥤ Center C₀ :=
  d.central.toCenter

/-- A central structure on the functor `F' : A' ⥤ C'` induced on subquotients, *descended* from
`h`. Here `p : A ⥤ A'` is the quotient functor of the source, and `q : P ⥤ C'` is the quotient
functor of a full subcategory `P ⊆ C` closed under `⊗` (`hP`). `q` comes with comparison isos
`μ : q M ⊗ q N ≅ q (M ⊗ N)`, with no unit and no coherence required. `F` takes values in `P`
(`hF`), and `e : p ⋙ F' ≅ F ⋙ q`. At `p X` and `q U` (`U ∈ P`), its half-braiding is `q` of
that of `F X` at `U`, conjugated by `e` and `μ`. Intended: `F = Γ^λ̂(G,-)` on
`A = CS_{≤c}`, `P = HC_{≤c}` (a two-sided tensor ideal, with no unit unless `c = {1}`), and
`q : HC_{≤c} → HC_c`. This is the central structure on `Γ^λ̂(G,-) : CS_c → HC_c`, and
`toCenter` is `hc_c : CS_c → Z(HC_c)`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 19).
Catalogue: rt-con-central-structure-restricted-global-sections-functor-cell-su. -/
structure Descent (p : A ⥤ A') (P : ObjectProperty C) (hP : ∀ M N, P M → P N → P (M ⊗ N))
    (q : P.FullSubcategory ⥤ C')
    (μ : ∀ (M N : C) (hM : P M) (hN : P N),
      q.obj ⟨M, hM⟩ ⊗ q.obj ⟨N, hN⟩ ≅ q.obj ⟨M ⊗ N, hP M N hM hN⟩)
    (hF : ∀ X, P (F.obj X)) (F' : A' ⥤ C') (e : p ⋙ F' ≅ P.lift F hF ⋙ q) where
  /-- The central structure on `F'`. -/
  central : F'.CentralStructure
  /-- It is induced by `h` through `e` and the comparisons `μ` of `q`. -/
  compat : ∀ (X : A) (U : C) (hU : P U),
    ((central.halfBraiding (p.obj X)).β (q.obj ⟨U, hU⟩)).hom =
      (e.app X).hom ▷ q.obj ⟨U, hU⟩ ≫ (μ _ _ (hF X) hU).hom ≫
        q.map (ObjectProperty.homMk ((h.halfBraiding X).β U).hom) ≫
          (μ _ _ hU (hF X)).inv ≫ q.obj ⟨U, hU⟩ ◁ (e.app X).inv

/-- `hc_c : CS_c → Z(HC_c)`, the lift to the centre given by a descended central structure.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 19).
Catalogue: rt-con-central-structure-restricted-global-sections-functor-cell-su. -/
abbrev Descent.toCenter {p : A ⥤ A'} {P : ObjectProperty C}
    {hP : ∀ M N, P M → P N → P (M ⊗ N)} {q : P.FullSubcategory ⥤ C'}
    {μ : ∀ (M N : C) (hM : P M) (hN : P N),
      q.obj ⟨M, hM⟩ ⊗ q.obj ⟨N, hN⟩ ≅ q.obj ⟨M ⊗ N, hP M N hM hN⟩}
    {hF : ∀ X, P (F.obj X)} {F' : A' ⥤ C'} {e : p ⋙ F' ≅ P.lift F hF ⋙ q}
    (d : h.Descent p P hP q μ hF F' e) : A' ⥤ Center C' :=
  d.central.toCenter

/-- The central structure of `B_c(F) = Γ^λ̂(G,F) ∗ I_c mod HC_{<c}` *induced* from a central
structure `hΓ` on `Γ`. The projection `q : P ⥤ C'` is defined only on a full subcategory
`P ⊆ C` (intended: the objects of `HC_{≤c}` whose image in `HC_c` is semisimple, `q` the
projection to `HC_{c,ss}`). Each `Γ F ⊗ I` lies in `P` (`hΓI`; for `I = I_c`, by the ideal
property and Proposition 5.5). The structure is a central structure on `F ↦ q(Γ F ⊗ I)` whose
half-braiding at `q U` (`U ∈ P`) is `q` of that of `Γ F` at `U`, conjugated by the comparisons
`μ : q(M ⊗ I) ⊗ q N ≅ q(M ⊗ N)` and `μ' : q N ⊗ q(M ⊗ I) ≅ q(N ⊗ M)`. These are given only
where `q` is defined on all three objects (`I = I_c` acting as the unit of `HC_{c,ss}`).
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 22).
Catalogue: rt-con-functor-b-c-semisimplified-character-sheaves-center-harish-c. -/
structure CellCenter {Γ : A ⥤ C} (hΓ : Γ.CentralStructure) (I : C) (P : ObjectProperty C)
    (hΓI : ∀ X, P (Γ.obj X ⊗ I)) (q : P.FullSubcategory ⥤ C')
    (μ : ∀ (M N : C) (hMI : P (M ⊗ I)) (hN : P N) (hMN : P (M ⊗ N)),
      q.obj ⟨M ⊗ I, hMI⟩ ⊗ q.obj ⟨N, hN⟩ ≅ q.obj ⟨M ⊗ N, hMN⟩)
    (μ' : ∀ (M N : C) (hMI : P (M ⊗ I)) (hN : P N) (hNM : P (N ⊗ M)),
      q.obj ⟨N, hN⟩ ⊗ q.obj ⟨M ⊗ I, hMI⟩ ≅ q.obj ⟨N ⊗ M, hNM⟩) where
  /-- The central structure on `F ↦ q(Γ F ⊗ I)`. -/
  central : (P.lift (Γ ⋙ tensorRight I) hΓI ⋙ q).CentralStructure
  /-- It is induced by `hΓ` through `μ` and `μ'`. -/
  compat : ∀ (X : A) (U : C) (hU : P U) (hXU : P (Γ.obj X ⊗ U)) (hUX : P (U ⊗ Γ.obj X)),
    ((central.halfBraiding X).β (q.obj ⟨U, hU⟩)).hom =
      (μ _ _ (hΓI X) hU hXU).hom ≫ q.map (ObjectProperty.homMk ((hΓ.halfBraiding X).β U).hom) ≫
        (μ' _ _ (hΓI X) hU hUX).inv

/-- `B_c : CS_{c,ss} → Z(HC_{c,ss})`, `F ↦ q(Γ F ⊗ I)` lifted by its induced central structure.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.4, prose (p. 22).
Catalogue: rt-con-functor-b-c-semisimplified-character-sheaves-center-harish-c. -/
abbrev CellCenter.toCenter {Γ : A ⥤ C} {hΓ : Γ.CentralStructure} {I : C} {P : ObjectProperty C}
    {hΓI : ∀ X, P (Γ.obj X ⊗ I)} {q : P.FullSubcategory ⥤ C'}
    {μ : ∀ (M N : C) (hMI : P (M ⊗ I)) (hN : P N) (hMN : P (M ⊗ N)),
      q.obj ⟨M ⊗ I, hMI⟩ ⊗ q.obj ⟨N, hN⟩ ≅ q.obj ⟨M ⊗ N, hMN⟩}
    {μ' : ∀ (M N : C) (hMI : P (M ⊗ I)) (hN : P N) (hNM : P (N ⊗ M)),
      q.obj ⟨N, hN⟩ ⊗ q.obj ⟨M ⊗ I, hMI⟩ ≅ q.obj ⟨N ⊗ M, hNM⟩}
    (b : hΓ.CellCenter I P hΓI q μ μ') : A ⥤ Center C' :=
  b.central.toCenter

end Functor.CentralStructure

/-- A *lift through the centre* of a commutator functor `F : C ⥤ B` along the right adjoint
`I : C ⥤ Z(C)` of the forgetful functor (with commutator structure `hI`): a functor `Ã : Z(C) ⥤ B`
with `I ⋙ Ã ≅ F` carrying `hI` to `hF`. For `F = Ind_c` on `HC_{c,ss}`, `Ã` is `A_c`; the source
asserts that such a lift along `I` exists (a statement, not proved here).
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2/5.3, unnumbered (p. 20).
Catalogue: rt-con-functor-drinfeld-center-cell-subquotient-character-sheaves. -/
structure Functor.CommutatorStructure.CenterLift {B : Type*} [Category B] {F : C ⥤ B}
    (hF : F.CommutatorStructure) {I : C ⥤ Center C} (_adj : Center.forget C ⊣ I)
    (hI : I.CommutatorStructure) where
  /-- The functor `Ã : Z(C) ⥤ B` (`A_c`). -/
  functor : Center C ⥤ B
  /-- `Ã ∘ I ≅ F`. -/
  iso : I ⋙ functor ≅ F
  /-- The isomorphism intertwines the commutator structures. -/
  comm_iso : ∀ M N : C, functor.map (hI.comm M N).hom ≫ (iso.app (N ⊗ M)).hom =
    (iso.app (M ⊗ N)).hom ≫ (hF.comm M N).hom

namespace Functor

variable {S : Type*} [Category S] [Abelian S] [HasDerivedCategory.{w} S]
  {T : Type*} [Category T] [Abelian T] [HasDerivedCategory.{w'} T] (F : S ⥤ T) [F.Additive]
  [(F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).HasLeftDerivedFunctor
    (HomotopyCategory.quasiIso S (ComplexShape.up ℤ))]

/-- `LInd : D(HC) → D(CS)`, the total left derived functor of `F` (intended:
`V ↦ D(G) ⊗_{U^λ̂ ⊗ U^{-λ-2ρ}} V`), the right Kan extension of `K(F)` along `Qh`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-left-derived-induction-functor-harish-chandra-bimodules-char. -/
noncomputable def derivedLeft : DerivedCategory S ⥤ DerivedCategory T :=
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalLeftDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso S (ComplexShape.up ℤ))

/-- `Ind = H⁰ ∘ LInd : HC → CS`, on objects of the heart placed in degree `0`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-induction-functor-ind-zeroth-cohomology-lind. -/
noncomputable def derivedLeftH0 : S ⥤ T :=
  DerivedCategory.singleFunctor S 0 ⋙ F.derivedLeft ⋙ DerivedCategory.homologyFunctor T 0

/-- `Ind_c : HC_{c,ss} → CS_{c,ss}`: a functor sending semisimple objects to semisimple objects
(intended: `Ind` on cell subquotients), restricted to the full subcategories of semisimple objects.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.2, unnumbered (p. 19).
Catalogue: rt-con-induction-functor-restricted-semisimplified-cell-subquotient. -/
abbrev restrictSemisimple (G : S ⥤ T) (hG : ∀ X, ObjectProperty.semisimple S X →
    ObjectProperty.semisimple T (G.obj X)) :
    (ObjectProperty.semisimple S).FullSubcategory ⥤ (ObjectProperty.semisimple T).FullSubcategory :=
  ObjectProperty.lift _ ((ObjectProperty.semisimple S).ι ⋙ G) fun X => hG _ X.2

end Functor

end CategoryTheory

namespace CoxeterSystem

variable {B W H : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Ring H] [Algebra ℤ[T;T⁻¹] H] (c : Module.Basis W ℤ[T;T⁻¹] H)
  {C : Type*} [Category C] [Abelian C] (IC : W → C) {S : Type*} [Category S] [Abelian S]
  (Γ : S ⥤ C)

/-- `CS_{≤c}`: the Serre subcategory of `M` with `Γ M ∈ HC_{≤c}` (the Serre closure of the
inverse image, equal to it for `Γ` exact).
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
abbrev pulledCellFiltrationLE (x : W) : ObjectProperty S :=
  ObjectProperty.serreClosure ((cs.cellFiltrationLE c IC x).inverseImage Γ)

/-- `CS_{<c}`: the Serre subcategory of `M` with `Γ M ∈ HC_{<c}`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
abbrev pulledCellFiltrationLT (x : W) : ObjectProperty S :=
  ObjectProperty.serreClosure ((cs.cellFiltrationLT c IC x).inverseImage Γ)

/-- `CS_{<c} ⊆ CS_{≤c}`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
instance (x : W) : Fact (cs.pulledCellFiltrationLT c IC Γ x ≤ cs.pulledCellFiltrationLE c IC Γ x) :=
  ⟨fun _ hX => hX _ inferInstance fun Y hY _ _ hP =>
    hP Y ((Fact.out : cs.cellFiltrationLT c IC x ≤ cs.cellFiltrationLE c IC x) _ hY)⟩

/-- `CS_c = CS_{≤c}/CS_{<c}`: the full subcategory of the Serre quotient `CS/CS_{<c}` on the
essential image of `CS_{≤c}`; abelian, since that image is a Serre class.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
abbrev PulledCellSubquotient (x : W) : Type _ :=
  ((cs.pulledCellFiltrationLE c IC Γ x).map
    (cs.pulledCellFiltrationLT c IC Γ x).isoModSerre.Q).FullSubcategory

variable [HasDerivedCategory.{w} S]

/-- `DCS_{≤c}`: the triangulated subcategory of `D(CS)` generated by `CS_{≤c}` in degree `0`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
abbrev pulledDerivedCellFiltrationLE (x : W) : ObjectProperty (DerivedCategory S) :=
  ObjectProperty.triangulatedClosure
    ((cs.pulledCellFiltrationLE c IC Γ x).map (DerivedCategory.singleFunctor S 0))

/-- `DCS_{<c}`: the triangulated subcategory of `D(CS)` generated by `CS_{<c}` in degree `0`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
abbrev pulledDerivedCellFiltrationLT (x : W) : ObjectProperty (DerivedCategory S) :=
  ObjectProperty.triangulatedClosure
    ((cs.pulledCellFiltrationLT c IC Γ x).map (DerivedCategory.singleFunctor S 0))

/-- The triangulated quotient `DCS_c = DCS_{≤c}/DCS_{<c}`: the full subcategory of the
localization of `D(CS)` at `trW` of `DCS_{<c}` on the essential image of `DCS_{≤c}`.
See more: Bezrukavnikov, Finkelberg, Ostrik, Character D-modules via Drinfeld center of
Harish-Chandra bimodules, §5.1, unnumbered (p. 18).
Catalogue: rt-con-two-sided-cell-filtration-category-character-sheaves-pulled-. -/
abbrev PulledDerivedCellSubquotient (x : W) : Type _ :=
  ((cs.pulledDerivedCellFiltrationLE c IC Γ x).map
    (cs.pulledDerivedCellFiltrationLT c IC Γ x).trW.Q).FullSubcategory

end CoxeterSystem
