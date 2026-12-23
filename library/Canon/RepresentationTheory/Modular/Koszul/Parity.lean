import Canon.CategoryTheory.Bicategory.Linear.Completion
import Canon.RepresentationTheory.Modular.Koszul.MixedDerived
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory
import Mathlib.CategoryTheory.Idempotents.Biproducts
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.CategoryTheory.Preadditive.Mat
import Mathlib.Data.Complex.Basic

open CategoryTheory MonoidalCategory Limits Idempotents

namespace CategoryTheory

variable (B : Type*) (D : Type*) [Category* D] [MonoidalCategory D] [Preadditive D]
  [HasShift D ℤ] [HasBinaryBiproducts D]

/-- The convolution category `(D^b(B\G/B,k), ⋆)` of a Kac–Moody group with simple reflections
`B`, with the objects `E_s = k_{P_s/B}[1]` (`P_s/B ≅ ℙ¹` the closed Schubert curve): `⋆` is
`k`-bilinear and commutes with shifts in each variable, and `E_s ⋆ E_s ≅ E_s[1] ⊕ E_s[-1]`
(`H^•(ℙ¹)`, shift-symmetric by the normalisation `[1]`). Not carried: sheaves, equivariance,
parity vanishing, `End^•(k_{B/B}) = R`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
structure BottSamelsonDatum (k : Type*) [CommRing k] [Linear k D] [MonoidalPreadditive D]
    [MonoidalLinear k D] where
  /-- `E_s = k_{P_s/B}[1]`. -/
  E : B → D
  /-- `X[n] ⋆ Y ≅ (X ⋆ Y)[n]`. -/
  shiftTensorIso : ∀ (n : ℤ) (X Y : D), (X⟦n⟧) ⊗ Y ≅ (X ⊗ Y)⟦n⟧
  /-- `X ⋆ Y[n] ≅ (X ⋆ Y)[n]`. -/
  tensorShiftIso : ∀ (n : ℤ) (X Y : D), X ⊗ (Y⟦n⟧) ≅ (X ⊗ Y)⟦n⟧
  /-- `E_s ⋆ E_s ≅ E_s[1] ⊕ E_s[-1]`. -/
  selfConvolutionIso : ∀ s, E s ⊗ E s ≅ (E s)⟦(1 : ℤ)⟧ ⊞ (E s)⟦(-1 : ℤ)⟧

namespace BottSamelsonDatum

variable {B D} {k : Type*} [CommRing k] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  (P : BottSamelsonDatum B D k)

/-- The Bott–Samelson parity complex `E_w = E_{s₁} ⋆ (⋯ ⋆ (E_{sₙ} ⋆ k_{B/B}))` of an expression
`w = (s₁, …, sₙ)`; `E_∅ = k_{B/B}`, the unit of `⋆`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-bott-samelson-sheaf-complex. -/
def bottSamelson (w : List B) : D := (w.map P.E).foldr (· ⊗ ·) (𝟙_ D)

/-- `E_v ⋆ E_w ≅ E_{vw}`, by the associators and `k_{B/B} ⋆ X ≅ X`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
def concatIso (w : List B) :
    ∀ v : List B, P.bottSamelson v ⊗ P.bottSamelson w ≅ P.bottSamelson (v ++ w)
  | [] => λ_ _
  | _ :: v => α_ _ _ _ ≪≫ whiskerLeftIso _ (concatIso w v)

/-- `ParityBS(B\G/B,k)`: objects isomorphic to a shift `E_w[n]` of a Bott–Samelson complex.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
def parityBS : ObjectProperty D :=
  fun X ↦ ∃ (w : List B) (n : ℤ), Nonempty (X ≅ (P.bottSamelson w)⟦n⟧)

/-- `ParityBS(B\G/B,k)` is stable under `⋆` (`E_v[m] ⋆ E_w[n] ≅ E_{vw}[m + n]`) and contains
`k_{B/B} = E_∅[0]`, so it is a monoidal category.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose). -/
instance : P.parityBS.IsMonoidal where
  prop_unit := ⟨[], 0, ⟨((shiftFunctorZero' D _ (by omega)).app _).symm⟩⟩
  prop_tensor := by
    rintro X Y ⟨v, m, ⟨e⟩⟩ ⟨w, n, ⟨f⟩⟩
    exact ⟨v ++ w, m + n, ⟨(e ⊗ᵢ f) ≪≫ P.tensorShiftIso _ _ _ ≪≫
      (shiftFunctor D _).mapIso (P.shiftTensorIso _ _ _) ≪≫
      ((shiftFunctorAdd' D _ _ _ (by omega)).app _).symm ≪≫
      (shiftFunctor D _).mapIso (P.concatIso w v)⟩⟩

/-- The monoidal category `(ParityBS(B\G/B,k), ⋆)`, a strictly full subcategory of `D`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
abbrev ParityBS : Type _ := P.parityBS.FullSubcategory

/-- The additive envelope `Parity^⊕_BS(B\G/B,k)`: formal finite direct sums of objects of
`ParityBS` with matrices of morphisms. It is monoidal by `Mat_.monoidalCategory`
(`Canon.CategoryTheory.Bicategory.Linear.Completion`), `(⊕ᵢ Xᵢ) ⋆ (⊕ⱼ Yⱼ) = ⊕_{(i,j)} Xᵢ ⋆ Yⱼ`,
extending `⋆` on `ParityBS`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-category-bott-samelson-parity-complexes-additive-envelope. -/
abbrev ParityBSAdditive : Type _ := Mat_ P.ParityBS

/-- `Parity(B\G/B,k)`, the Karoubian envelope of `Parity^⊕_BS(B\G/B,k)` (Krull–Schmidt when `k`
is a field or a complete local ring; the envelope itself exists for every `k`).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.2, unnumbered (prose).
Catalogue: rt-con-karoubian-envelope-parity. -/
abbrev Parity : Type _ := Karoubi (Mat_ P.ParityBS)

/-- The monoidal category of `B`-equivariant parity complexes: an additive
monoidal structure on `Parity = Karoubi (Mat_ ParityBS)` for which the inclusion of
`(ParityBS(B\G/B,k), ⋆)` is monoidal (so `⊗` extends `⋆` to sums and summands).
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §1.4, unnumbered (prose).
Catalogue: rt-con-monoidal-category-b-equivariant-parity-complexes. -/
structure ParityConvolution where
  /-- The convolution `⋆` on `Parity(B\G/B,k)`. -/
  [monoidal : MonoidalCategory (Karoubi (Mat_ P.ParityBS))]
  /-- `⋆` is additive in each variable. -/
  [monoidalPreadditive : MonoidalPreadditive (Karoubi (Mat_ P.ParityBS))]
  /-- The inclusion `ParityBS ⥤ Parity` is monoidal. -/
  [inclusionMonoidal : (Mat_.embedding P.ParityBS ⋙ toKaroubi (Mat_ P.ParityBS)).Monoidal]

/-- Bezrukavnikov–Yun's monoidal category `(Semis(B\G/B,ℂ), ⋆)`: `B`-equivariant semisimple
complexes on `G/B` (the deformation along `H^•_B(pt)` of the `B`-constructible ones), i.e. sums of
shifted `IC_w`; by the decomposition theorem these are the summands of sums of shifted `E_w`, so
`Parity(B\G/B,ℂ)`, with the convolution `c`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §1.3, unnumbered (prose).
Catalogue: rt-con-b-equivariant-semisimple-complexes-g-b-deformed-along-polyno. -/
abbrev SemisimpleComplexes [Linear ℂ D] [MonoidalLinear ℂ D] (P : BottSamelsonDatum B D ℂ)
    (_c : P.ParityConvolution) : Type _ :=
  Karoubi (Mat_ P.ParityBS)

/-- The convolution `⋆` on `Semis(B\G/B,ℂ)`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §1.3, unnumbered (prose). -/
instance [Linear ℂ D] [MonoidalLinear ℂ D] (P : BottSamelsonDatum B D ℂ)
    (c : P.ParityConvolution) : MonoidalCategory (P.SemisimpleComplexes c) :=
  c.monoidal

/-- `ForFM_RE∨ : ParityBS(B∨\G∨/B∨,k) ⥤ D^mix(B∨\G∨/U∨,k) = K^b(A)` (`P` the datum of `G∨` on
`X∨ = B∨\G∨`, `A = Parity^⊕_BS(B∨\G∨/U∨,k)`): the additive forgetful functor
`forget : ParityBS ⥤ A` then degree `0`. `ParityBS` acts on `A` by additive `F ⋆ -` (unital,
associative), and `For(F ⋆ G) ≅ F ⋆ For(G)` naturally in `F` and `G`; on `K^b(A)` the action is
termwise (`ForgetToMixed.actMixed`). These data alone do not make `forget` the forgetful functor:
the zero functor satisfies them. The forgetful functor is the one with `ForgetToMixed.IsForgetful`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered (prose).
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
structure ForgetToMixed (A : Type*) [Category* A] [Preadditive A] where
  /-- The action `F ↦ F ⋆ -`. -/
  act : P.ParityBS ⥤ A ⥤ A
  [act_additive : ∀ F, (act.obj F).Additive]
  /-- `E_∅ ⋆ - ≅ 𝟭`. -/
  actUnitIso : act.obj (𝟙_ _) ≅ 𝟭 A
  /-- `(F ⋆ G) ⋆ - ≅ F ⋆ (G ⋆ -)`. -/
  actTensorIso : ∀ F G, act.obj (F ⊗ G) ≅ act.obj G ⋙ act.obj F
  /-- The forgetful functor `ParityBS(B∨\G∨/B∨,k) ⥤ Parity^⊕_BS(B∨\G∨/U∨,k)`. -/
  forget : P.ParityBS ⥤ A
  [forget_additive : forget.Additive]
  /-- `For(F ⋆ G) ≅ F ⋆ For(G)`, naturally in `F` and `G` (an isomorphism of bifunctors). -/
  forgetTensorIso : curriedTensor P.ParityBS ⋙ (Functor.whiskeringRight _ _ _).obj forget ≅
    act ⋙ (Functor.whiskeringLeft _ _ _).obj forget

attribute [instance] ForgetToMixed.act_additive ForgetToMixed.forget_additive

/-- The morphisms `X ⟶ Y` that come from `H^{>0}_{B∨}(pt)` acting on `Y` from the right: sums of
composites `X ⟶ Y ⋆ k[-n] ⟶ Y ⋆ k = Y` with `n > 0`, where `k = k_{B/B}` is the unit of `⋆` and the
second map is `Y ⋆ r` for a class `r : k[-n] ⟶ k`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered (prose).
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
def augmentation {D : Type*} [Category* D] [MonoidalCategory D] [Preadditive D] [HasShift D ℤ]
    (X Y : D) : AddSubgroup (X ⟶ Y) :=
  AddSubgroup.closure {f | ∃ n : ℤ, 0 < n ∧ ∃ (r : (𝟙_ D)⟦-n⟧ ⟶ 𝟙_ D)
    (g : X ⟶ Y ⊗ (𝟙_ D)⟦-n⟧), f = g ≫ Y ◁ r ≫ (ρ_ Y).hom}

variable {P} in
/-- `forget` is the functor that forgets the equivariance under the torus on the right: it is given
on morphisms by `Hom(For(X), For(Y)) = Hom(X, Y) ⊗_R k` for `R = H^•_{B∨}(pt)`, so it is surjective
on morphisms and kills those that come from `R^{>0}`, and every object of `A` is a finite direct sum
of objects `For(X)`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered (prose).
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
structure ForgetToMixed.IsForgetful {A : Type*} [Category* A] [Preadditive A]
    (F : P.ForgetToMixed A) : Prop where
  /-- `Hom(X, Y) ⟶ Hom(For(X), For(Y))` is surjective. -/
  map_surjective (X Y : P.ParityBS) : Function.Surjective (F.forget.map : (X ⟶ Y) → _)
  /-- Its kernel is `R^{>0} Hom^•(X, Y)` in degree `0`. -/
  map_eq_zero_iff {X Y : P.ParityBS} (f : X ⟶ Y) :
    F.forget.map f = 0 ↔ f.hom ∈ augmentation X.obj Y.obj
  /-- The objects of `A` are the finite direct sums of objects `For(X)`. -/
  exists_isBilimit (Z : A) : ∃ (n : ℕ) (X : Fin n → P.ParityBS)
    (b : Bicone fun i ↦ F.forget.obj (X i)), Nonempty b.IsBilimit ∧ Nonempty (b.pt ≅ Z)

/-- The functor `ForFM_RE∨ = single ∘ forget : ParityBS(B∨\G∨/B∨,k) ⥤ D^mix(B∨\G∨/U∨,k)`.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered (prose).
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
noncomputable def ForgetToMixed.functor {A : Type*} [Category* A] [Preadditive A] [HasZeroObject A]
    (F : P.ForgetToMixed A) : P.ParityBS ⥤ MixedDerivedCategory A :=
  F.forget ⋙ MixedDerivedCategory.single A

variable {P} in
/-- The termwise action `X ⋆ -` of `ParityBS(B∨\G∨/B∨,k)` on `D^mix(B∨\G∨/U∨,k) = K^b(A)`: the
additive functor `X ⋆ - : A ⥤ A` applied to each term of a bounded complex.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §5.1, unnumbered (prose).
Catalogue: rt-con-flag-variety-parity-complexes-mixed-derived-category-g-forge. -/
noncomputable def ForgetToMixed.actMixed {A : Type*} [Category* A] [Preadditive A]
    (F : P.ForgetToMixed A) (X : P.ParityBS) : MixedDerivedCategory A ⥤ MixedDerivedCategory A :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (F.act.obj X).mapHomotopyCategory _) (fun K ↦ by
    obtain ⟨a, b, _, _⟩ := K.2
    exact ⟨a, b, inferInstanceAs (CochainComplex.IsStrictlyGE
      (((F.act.obj X).mapHomologicalComplex _).obj K.1.as) a), inferInstanceAs
      (CochainComplex.IsStrictlyLE (((F.act.obj X).mapHomologicalComplex _).obj K.1.as) b)⟩)

end BottSamelsonDatum

end CategoryTheory

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W) (hb : P.IsBalanced) (hd : P.IsDemazureSurjective)

/-- The additive envelope `D^⊕_BS(𝔥,W)` of the diagrammatic category `D_BS(𝔥,W)`
(`DiagrammaticBottSamelsonCategory`): formal finite direct sums of the shifted Bott–Samelson
objects `B_w(n)`. The morphisms are matrices of combinations of diagrams of degree `0` for these
shifts.
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.1, unnumbered (prose).
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
def AdditiveEnvelope : Type _ := Mat_ (DiagrammaticBottSamelsonCategory P cs hb hd)

noncomputable instance : Category (AdditiveEnvelope P cs hb hd) :=
  inferInstanceAs (Category (Mat_ _))

noncomputable instance : Preadditive (AdditiveEnvelope P cs hb hd) :=
  inferInstanceAs (Preadditive (Mat_ _))

/-- The Karoubian envelope `D(𝔥,W)` of `D^⊕_BS(𝔥,W)`: its objects are the direct summands of the
sums of shifted Bott–Samelson objects. (The source takes it for `k` a field or a complete local
ring, when it is a Krull–Schmidt category; the envelope exists for every domain `k`.)
See more: Achar–Makisumi–Riche–Williamson, *Koszul duality for Kac–Moody groups and characters of
  tilting modules*, §2.1, unnumbered (prose).
Catalogue: rt-con-additive-karoubian-envelopes-dbs. -/
def KaroubianEnvelope : Type _ := Karoubi (AdditiveEnvelope P cs hb hd)

noncomputable instance : Category (KaroubianEnvelope P cs hb hd) :=
  inferInstanceAs (Category (Karoubi _))

noncomputable instance : Preadditive (KaroubianEnvelope P cs hb hd) :=
  inferInstanceAs (Preadditive (Karoubi _))

end CoxeterMatrix.Realization.DiagrammaticHeckeModel
