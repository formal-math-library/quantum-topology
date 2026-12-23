import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf
import Canon.AlgebraicGeometry.Perverse.FourierDeligne.Sanity
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.Components
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Averaging.Sanity
import Mathlib.Algebra.Field.Rat
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open CategoryTheory.ShriekSheafFormalism
open scoped CategoryTheory.AddMonObj

namespace AlgebraicGeometry.Laumon

/-- With two extension classes `β_1 = pr_1`, `β_2 = pr_2` on `Q̃ = 𝔽₂ × 𝔽₂` (`n = 3`) and
`L_E = ℚ_ℓ` over a point, `F_E` is `ℚ_ℓ` in degree `0` with trace `ψ(x + y)`: `β` is the sum of
all the classes, and the twist is by the nontrivial character.
Catalogue: rt-con-sheaf-f-e-q. -/
theorem laumonWhittakerSheaf_model_two_classes :
    laumonWhittakerSheaf model (toUnit (Fin 2 ⊗ Fin 2)) 3
        (![fst (Fin 2) (Fin 2), snd (Fin 2) (Fin 2)] : Fin 2 → (Fin 2 ⊗ Fin 2 ⟶ Fin 2))
        (𝟙_ (model.D (𝟙_ Type))) psiSheaf =
      (⟨(1, fun q => psi (q.1 + q.2))⟩ : model.D (Fin 2 ⊗ Fin 2)) := by
  refine Discrete.ext (Prod.ext (mul_one 1) (funext fun q => ?_))
  show (1 : ℚ) * psi (q.1 + (q.2 + 0)) = psi (q.1 + q.2)
  rw [one_mul, add_zero]

/-- The sheaf–function dictionary for one extension class (`n = 2`): `F_E` sits in the degree of
`L_E` and has trace function `q ↦ L_E(α q) · ψ(β q)`.
Catalogue: rt-con-sheaf-f-e-q. -/
theorem laumonWhittakerSheaf_model_one_class {Qt Coh : Type} (α : Qt ⟶ Coh) (β : Qt ⟶ Fin 2)
    (LE : model.D Coh) :
    laumonWhittakerSheaf model α 2 (fun _ => β) LE psiSheaf =
      (⟨(LE.as.1, fun q => LE.as.2 (α q) * psi (β q))⟩ : model.D Qt) := by
  refine Discrete.ext (Prod.ext (mul_one _) (funext fun q => ?_))
  show LE.as.2 (α q) * psi (β q + 0) = LE.as.2 (α q) * psi (β q)
  rw [add_zero]

/-- In every formalism, for `n = 1` there is no extension class, `β = 0`, and the Artin–Schreier
twist disappears: `F_E ≅ α^*L_E`.
Catalogue: rt-con-sheaf-f-e-q. -/
theorem laumonWhittakerSheaf_one_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {Qt Coh A : C} [AddMonObj A] (α : Qt ⟶ Coh)
    (β : Fin (1 - 1) → (Qt ⟶ A)) (LE : F.D Coh) (I : F.NontrivialCharacterSheaf A) :
    Nonempty (laumonWhittakerSheaf F α 1 β LE I ≅ (F.pull α).obj LE) :=
  ⟨whiskerLeftIso _ ((F.pullComp (toUnit Qt) AddMonObj.zero).app I.obj ≪≫
    (F.pull (toUnit Qt)).mapIso I.zeroIso ≪≫
    (Functor.Monoidal.εIso (F.pull (toUnit Qt))).symm) ≪≫ ρ_ _⟩

open ComplementaryLemmas.ShriekSheaf VanishingAveragingSanity in
/-- For functions on the points over the field with four elements, with `n = 2`, genus `0`
(`n²(g-1) = -4`), the descent condition pins down the pull-back of `S⁰_E`:
`ρ^*S⁰_E = F_{E,2} ⊗ ℚ_ℓ(-2)[-4]` is `4² · F_{E,2}`.
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
theorem EigensheafDescent.pull_perv_model {P : Type*} [Category P] {Cn E0 : Space F₄}
    (j : P ⥤ valModel.D Cn) (ρ : E0 ⟶ Cn) (FEn : valModel.D E0)
    (S : EigensheafDescent valModel valTwist j (𝟭 _) ρ 2 0 FEn)
    (x : (rationalPoints F₄).obj E0) :
    ((valModel.pull ρ).obj S.perv).as x = 16 * FEn.as x := by
  refine (congrFun (Discrete.eq_of_hom S.descent.hom) x).trans ((normalize_apply _ FEn x).trans ?_)
  norm_num

/-- In genus one (`n²(g-1) = 0`), in every formalism, the descent carries no shift and no
twist: `ρ^*S⁰_E ≅ F_{E,n}`.
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
theorem EigensheafDescent.pull_perv_iso_of_genus_one {C : Type*} [Category C]
    [CartesianMonoidalCategory C] {F : ShriekSheafFormalism C} {κ : Type*} [Field κ]
    {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full] [ι.Faithful] {τ : F.HalfTateTwist ι} {P PC : Type*}
    [Category P] [Category PC] {j : P ⥤ PC} {Cn E0 : C} {real : PC ⥤ F.D Cn} {ρ : E0 ⟶ Cn} {n : ℕ}
    {FEn : F.D E0} (S : EigensheafDescent F τ j real ρ n 1 FEn) :
    Nonempty ((F.pull ρ).obj (real.obj S.perv) ≅ FEn) := by
  have hm : (n : ℤ) ^ 2 * (((1 : ℕ) : ℤ) - 1) = 0 := by simp
  exact ⟨S.descent ≪≫ (shiftFunctorZero' (C := F.D E0) _ hm).app _ ≪≫
    whiskerLeftIso FEn ((F.pull (toUnit E0)).mapIso (eqToIso (congrArg τ.obj hm) ≪≫ τ.zeroIso) ≪≫
      (Functor.Monoidal.εIso (F.pull (toUnit E0))).symm) ≪≫ ρ_ FEn⟩

/-- If `C_n` is empty (every object of `Perv(C_n)` is zero), the Goresky–MacPherson extension
`S_E` is zero and so is `Aut_E`, for any restriction `i^*` preserving zero morphisms.
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
theorem EigensheafDescent.isZero_autE {C : Type*} [Category C] [CartesianMonoidalCategory C]
    {F : ShriekSheafFormalism C} {κ : Type*} [Field κ] {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full]
    [ι.Faithful] {τ : F.HalfTateTwist ι} {P PC PB : Type*} [Category P] [Category PC] [Category PB]
    [HasZeroMorphisms P] [HasZeroMorphisms PB] {j : P ⥤ PC} {Cn E0 : C} {real : PC ⥤ F.D Cn}
    {ρ : E0 ⟶ Cn} {n g : ℕ} {FEn : F.D E0}
    (S : EigensheafDescent F τ j real ρ n g FEn) (i : P ⥤ PB) [i.PreservesZeroMorphisms]
    (hC : ∀ Y : PC, IsZero Y) : IsZero (S.autE i) :=
  i.map_isZero (S.ext.isZero_of_mono (𝟙 _) (hC _))

section Example

open ComplementaryLemmas.ShriekSheaf VanishingAveragingSanity
open scoped ZeroObject

/-- The half Tate twists of sheaves on the components of spaces are constant, as the affine line has
the cohomology of a point. -/
def componentTwist (κ : Type) [Field κ] : (componentSheaves κ).HalfTateTwist coyoneda where
  obj _ := 𝟙_ _
  zeroIso := Iso.refl _
  addIso _ _ := (λ_ _).symm
  compactifiable := trivial
  affineLineIso := pushLineIso κ

/-- Vector spaces as sheaves on the point. -/
def pointSheaf : ModuleCat.{0} ℚ ⥤ (componentSheaves F₄).D (cst PUnit) :=
  Functor.pi' fun _ => (Monoidal.equivalenceTransported ULiftHom.equiv).functor

/-- A map between zero objects is a zero object of the category of maps. -/
theorem isZero_arrow {A : Type*} [Category* A] {B : Arrow A} (hl : IsZero B.left)
    (hr : IsZero B.right) : IsZero B :=
  ⟨fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.to_ Y.left) (hr.to_ Y.right) (hl.eq_of_src _ _)⟩,
    fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_src _ _) (hr.eq_of_src _ _)⟩⟩,
   fun Y ↦ ⟨⟨⟨Arrow.homMk (hl.from_ Y.left) (hr.from_ Y.right) (hr.eq_of_tgt _ _)⟩,
    fun _ ↦ Arrow.hom_ext _ _ (hl.eq_of_tgt _ _) (hr.eq_of_tgt _ _)⟩⟩⟩

/-- The extension by zero of `ℚ` from the open point of a space with one open and one closed point,
whose sheaves are the maps of vector spaces. -/
def extensionByZero :
    IntermediateExtension (Arrow.rightFunc (C := ModuleCat.{0} ℚ)) (𝟙_ (ModuleCat.{0} ℚ)) where
  obj := Arrow.mk (0 : (0 : ModuleCat.{0} ℚ) ⟶ 𝟙_ _)
  iso := Iso.refl _
  isZero_of_mono f _ h := isZero_arrow (IsZero.of_mono f.left (isZero_zero _)) h
  isZero_of_epi {B} g _ h := by
    let u : B ⟶ Arrow.mk (0 : B.left ⟶ (0 : ModuleCat.{0} ℚ)) := Arrow.homMk (𝟙 _) 0
    let v : B ⟶ Arrow.mk (0 : B.left ⟶ (0 : ModuleCat.{0} ℚ)) := Arrow.homMk 0 0
    have huv : u = v := (cancel_epi g).1 (Arrow.hom_ext _ _ ((isZero_zero _).eq_of_src _ _)
      ((isZero_zero _).eq_of_tgt _ _))
    exact isZero_arrow ((IsZero.iff_id_eq_zero _).2 (congrArg CommaMorphism.left huv)) h

/-- The sheaf `S⁰_E = ℚ` on a point `C_1`, in genus `0`, with its pull-back
`ℚ ≅ F_{E,1} ⊗ ℚ_ℓ(-1/2)[-1]` to the two points of `E⁰_1`, and its extension by zero to a space with
one more point. The sheaves are families of vector spaces on the components of spaces over the field
with four elements.
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
def pointDescent :
    EigensheafDescent (componentSheaves F₄) (componentTwist F₄)
      (Arrow.rightFunc (C := ModuleCat.{0} ℚ)) pointSheaf
      (cstMap fun _ ↦ PUnit.unit : cst (Fin 2) ⟶ cst PUnit) 1 0 (𝟙_ _) where
  perv := 𝟙_ _
  descent := (λ_ (𝟙_ ((componentSheaves F₄).D (cst (Fin 2))))).symm ≪≫
    whiskerLeftIso _ (Functor.Monoidal.εIso ((componentSheaves F₄).pull (toUnit (cst (Fin 2)))))
  ext := extensionByZero

/-- The sheaf `Aut_E` of the example is not zero.
Catalogue: rt-con-perverse-sheaf-aute-union-bun-d-n-d-c-g-n. -/
theorem not_isZero_pointDescent_autE :
    ¬ IsZero (pointDescent.autE (Arrow.rightFunc (C := ModuleCat.{0} ℚ))) := fun h ↦ by
  have := congrArg (fun f ↦ (ModuleCat.Hom.hom f) (1 : ℚ))
    ((IsZero.iff_id_eq_zero (𝟙_ (ModuleCat.{0} ℚ))).1 h)
  exact one_ne_zero (α := ℚ) this

end Example

end AlgebraicGeometry.Laumon

end
