import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Complex
import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Eigensheaf.Sanity

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits
open CategoryTheory.ShriekSheafFormalism
open MonoidalCategory.MonoidalRightAction

noncomputable section

namespace AlgebraicGeometry.Laumon

/-- In the model, with `Q̃ = 𝔽₂`, one extension class `β = id` (`n = 2`), `α` to a point,
`L_E = ℚ_ℓ` and `ν̃ : Q̃ → pt`, `S'_E` is `ℚ_ℓ`'s degree with trace `Σ_{x ∈ 𝔽₂} ψ(x) = 0`: the
direct image sums `F_E` over the fibres of `ν̃`, and `F_E` carries the nontrivial character.
Catalogue: rt-def-complex-s-e-m-n. -/
theorem laumonWhittakerPushforward_model_point :
    laumonWhittakerPushforward model (toUnit (Fin 2)) (toUnit (Fin 2)) 2
        (fun _ => 𝟙 (Fin 2)) (𝟙_ (model.D (𝟙_ Type))) psiSheaf =
      (⟨(1, fun _ => 0)⟩ : model.D (𝟙_ Type)) := by
  refine Discrete.ext (Prod.ext (mul_one 1) (funext fun y => ?_))
  show ∑ᶠ x ∈ {x : Fin 2 | toUnit (Fin 2) x = y}, (1 : ℚ) * psi (x + 0) = 0
  have hs : {x : Fin 2 | toUnit (Fin 2) x = y} = Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim (α := PUnit) _ _
  have h1 : (1 : Fin 2) ≠ 0 := by decide
  rw [hs, finsum_mem_univ, finsum_eq_sum_of_fintype, Fin.sum_univ_two]
  simp [psi, h1]

/-- In every formalism, for `n = 1` (no extension class, `β = 0`) the Whittaker twist
disappears: `S'_E ≅ ν̃_!(α^*L_E)`.
Catalogue: rt-def-complex-s-e-m-n. -/
theorem laumonWhittakerPushforward_one_iso {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {Qt Coh Mn A : C} [AddMonObj A] (ν : Qt ⟶ Mn) (α : Qt ⟶ Coh)
    (β : Fin (1 - 1) → (Qt ⟶ A)) (LE : F.D Coh) (I : F.NontrivialCharacterSheaf A) :
    Nonempty (laumonWhittakerPushforward F ν α 1 β LE I ≅
      (F.pushShriek ν).obj ((F.pull α).obj LE)) :=
  ⟨(F.pushShriek ν).mapIso (laumonWhittakerSheaf_one_iso F α β LE I).some⟩

/-- In every formalism, the direct image along `ν̃ = 𝟙_{Q̃}` is `F_E` itself (by `𝟙_! ≅ 𝟭`): no
shift, no twist is added to `F_E`.
Catalogue: rt-def-complex-s-e-m-n. -/
theorem laumonWhittakerPushforward_id {C : Type*} [Category C] [CartesianMonoidalCategory C]
    (F : ShriekSheafFormalism C) {Qt Coh A : C} [AddMonObj A] (α : Qt ⟶ Coh) (n : ℕ)
    (β : Fin (n - 1) → (Qt ⟶ A)) (LE : F.D Coh) (I : F.NontrivialCharacterSheaf A) :
    Nonempty (laumonWhittakerPushforward F (𝟙 Qt) α n β LE I ≅
      laumonWhittakerSheaf F α n β LE I) :=
  ⟨(F.pushShriekId Qt).app _⟩

end AlgebraicGeometry.Laumon

namespace CategoryTheory

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅

variable {M : Type u₁} {QZ : Type u₂} {MZ : Type u₃} {V : Type u₄} [Category.{v₁} M]
  [Category.{v₂} QZ] [Category.{v₃} MZ] [Category.{v₄} V] [MonoidalCategory V]
  [MonoidalRightAction V M]

/-- On a Hecke eigen-object whose underlying object of `M ⊗ QCoh(Z)` is a pure tensor `m ⊠ F`,
the functor (13.15) returns `m ⊙ᵣ Γ_!(F)`.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem heckeGammaShriek_obj_pure {H : Type u₅} [Category.{v₅} H] {boxtimes : M ⥤ QZ ⥤ MZ}
    {Γ : QZ ⥤ V} (oblvZ : H ⥤ MZ) (E : IdTensorFunctor boxtimes Γ) (h : H) (m : M) (F : QZ)
    (e : oblvZ.obj h ≅ (boxtimes.obj m).obj F) :
    Nonempty ((heckeGammaShriek oblvZ E).obj h ≅ m ⊙ᵣ Γ.obj F) :=
  ⟨E.functor.mapIso e ≪≫ (E.pureIso.app m).app F⟩

/-- The functor (13.15) is continuous whenever `oblv_{Hecke,Z}` is.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem heckeGammaShriek_preservesColimits {H : Type u₅} [Category.{v₅} H]
    {boxtimes : M ⥤ QZ ⥤ MZ} {Γ : QZ ⥤ V} (oblvZ : H ⥤ MZ) (E : IdTensorFunctor boxtimes Γ)
    [PreservesColimitsOfSize.{v₁, v₁} oblvZ] :
    PreservesColimits (heckeGammaShriek oblvZ E) :=
  comp_preservesColimits oblvZ E.functor

/-- For `Z = pt` (`QCoh(pt) = Vect`, `m ⊠ W = m ⊙ᵣ W`, `Γ_! = 𝟭`), `Id_M` is
`Id_M ⊗ Γ_!`. -/
def IdTensorFunctor.point : IdTensorFunctor (MZ := M) (curriedAction V M).flip (𝟭 V) where
  functor := 𝟭 M
  pureIso := Iso.refl _

/-- For `Z = pt`, with `Γ_! = 𝟭 Vect` and `M ⊗ Vect ≃ M` the action, an `Id_M ⊗ Γ_!` exists (the
identity): the laws of `IdTensorFunctor` are consistent.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem idTensorFunctor_point_nonempty :
    Nonempty (IdTensorFunctor (MZ := M) (curriedAction V M).flip (𝟭 V)) :=
  ⟨IdTensorFunctor.point⟩

end CategoryTheory

namespace CategoryTheory.VanishingComplexSanity

open ZeroObject

universe vc uc

/-- The binary coproduct as a functor `C × C ⥤ C`, `(X, Y) ↦ X ⨿ Y`. -/
def coprodPair (C : Type uc) [Category.{vc} C] [HasBinaryCoproducts C] : C × C ⥤ C :=
  { obj := fun X => X.1 ⨿ X.2
    map := fun f => coprod.map f.1 f.2 }

/-- The binary coproduct is left adjoint to the diagonal `C ⥤ C × C`. -/
def coprodPairAdjunction (C : Type uc) [Category.{vc} C] [HasBinaryCoproducts C] :
    coprodPair C ⊣ Functor.diag C :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := (coprod.inl ≫ f, coprod.inr ≫ f)
          invFun g := coprod.desc g.1 g.2
          left_inv _ := coprod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _)
          right_inv _ := CategoryTheory.Prod.hom_ext (coprod.inl_desc _ _) (coprod.inr_desc _ _) }
      homEquiv_naturality_left_symm := fun _ _ => (coprod.map_desc _ _ _ _).symm
      homEquiv_naturality_right := fun _ _ =>
        CategoryTheory.Prod.hom_ext (Category.assoc _ _ _).symm (Category.assoc _ _ _).symm }

/-- With a zero object, the first projection `C × C ⥤ C` is left adjoint to
`X ↦ (X, 0)`. -/
def fstZeroAdjunction (C : Type uc) [Category.{vc} C] [HasZeroMorphisms C] [HasZeroObject C] :
    CategoryTheory.Prod.fst C C ⊣ (𝟭 C).prod' ((Functor.const C).obj 0) :=
  Adjunction.mkOfHomEquiv
    { homEquiv _ _ :=
        { toFun f := (f, 0)
          invFun g := g.1
          left_inv _ := rfl
          right_inv _ := CategoryTheory.Prod.hom_ext rfl ((isZero_zero C).eq_of_tgt _ _) }
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ =>
        CategoryTheory.Prod.hom_ext rfl ((isZero_zero C).eq_of_tgt _ _) }

/-- `X ⨿ 0 ≅ X`, naturally in `X`. -/
def coprodZeroNatIso (C : Type uc) [Category.{vc} C] [HasZeroMorphisms C] [HasZeroObject C]
    [HasBinaryCoproducts C] :
    (𝟭 C).prod' ((Functor.const C).obj 0) ⋙ coprodPair C ≅ 𝟭 C :=
  NatIso.ofComponents (fun X => coprodZeroIso X) (fun {X Y} g => by
    change coprod.map g (𝟙 0) ≫ (coprodZeroIso Y).hom = (coprodZeroIso X).hom ≫ g
    refine coprod.hom_ext ?_ ?_
    · rw [coprod.inl_map_assoc, inr_coprodZeroIso_hom, Category.comp_id, ← Category.assoc,
        inr_coprodZeroIso_hom, Category.id_comp]
    · exact (isZero_zero C).eq_of_src _ _)

/-- A fully faithful functor that is surjective on objects is dense (each object is
`F.obj X`, and `(X, 𝟙)` is terminal over it). -/
theorem isDense_of_full_faithful {C : Type uc} {D : Type*} [Category.{vc} C] [Category D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (hF : Function.Surjective F.obj) : F.IsDense :=
  { isDenseAt := fun Y => by
      obtain ⟨X, rfl⟩ := hF Y
      exact ⟨IsColimit.ofIsoColimit
        (colimitOfDiagramTerminal (CostructuredArrow.mkIdTerminal (S := F) (Y := X)) _)
        (Cocone.ext (Iso.refl _) (fun j =>
          (CostructuredArrow.w ((CostructuredArrow.mkIdTerminal (S := F) (Y := X)).from j)).trans
            (Category.id_comp _).symm))⟩ }

end CategoryTheory.VanishingComplexSanity

namespace CategoryTheory

open ZeroObject

universe v₆ u₆ v₇ u₇

/-- The laws of `IdTensorFunctor` do not determine `Id_M ⊗ Γ_!` up to isomorphism without a
density hypothesis: for `M = V = E = ModuleCat ℚ`, `QZ = V`, `Γ_! = 𝟭`, `MZ = M × E` and
`m ⊠ F = (m ⊙ᵣ F, 0)`, there are two `Id_M ⊗ Γ_!` (`fst` and `fst ⨿ snd`) with no isomorphism
between their functors.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem idTensorFunctor_not_unique_without_density :
    ∃ E₁ E₂ : IdTensorFunctor (V := ModuleCat.{0} ℚ)
      ((curriedAction (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).flip ⋙
        (Functor.whiskeringRight (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
          (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)).obj
          ((𝟭 (ModuleCat.{0} ℚ)).prod' ((Functor.const (ModuleCat.{0} ℚ)).obj 0)))
      (𝟭 (ModuleCat.{0} ℚ)), IsEmpty (E₁.functor ≅ E₂.functor) := by
  have := (VanishingComplexSanity.coprodPairAdjunction
    (ModuleCat.{0} ℚ)).leftAdjoint_preservesColimits
  have := (VanishingComplexSanity.fstZeroAdjunction
    (ModuleCat.{0} ℚ)).leftAdjoint_preservesColimits
  refine ⟨{ functor := CategoryTheory.Prod.fst _ _, pureIso := Iso.refl _ },
    { functor := VanishingComplexSanity.coprodPair (ModuleCat.{0} ℚ)
      pureIso := Functor.isoWhiskerLeft (curriedAction (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).flip
        ((Functor.whiskeringRight _ _ _).mapIso
          (VanishingComplexSanity.coprodZeroNatIso (ModuleCat.{0} ℚ))) },
    ⟨fun i => ?_⟩⟩
  let Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (0, ModuleCat.of ℚ ℚ)
  have hz : IsZero ((0 : ModuleCat.{0} ℚ) ⨿ ModuleCat.of ℚ ℚ) :=
    (isZero_zero _).of_iso (i.app Y).symm
  have h1 : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := by
    rw [← coprod.inr_desc (0 : (0 : ModuleCat.{0} ℚ) ⟶ ModuleCat.of ℚ ℚ) (𝟙 _),
      hz.eq_of_tgt coprod.inr 0, zero_comp]
  have h2 : IsZero (ModuleCat.of ℚ ℚ) := (IsZero.iff_id_eq_zero _).mpr h1
  have h3 := ModuleCat.isZero_iff_subsingleton.mp h2
  exact one_ne_zero (Subsingleton.elim (α := ℚ) 1 0)

/-- The `boxtimes` of `idTensorFunctor_not_unique_without_density`, `m ⊠ F = (m ⊙ᵣ F, 0)` into
`ModuleCat ℚ × ModuleCat ℚ`, is not `PureTensorsDense`: a map out of `(0, ℚ)` is seen by no pure
tensor on its second factor, so `𝟙` and `(𝟙, 0)` would agree and `ℚ` would be zero.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem not_pureTensorsDense_prod_zero :
    ¬ PureTensorsDense
      ((curriedAction (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)).flip ⋙
        (Functor.whiskeringRight (ModuleCat.{0} ℚ) (ModuleCat.{0} ℚ)
          (ModuleCat.{0} ℚ × ModuleCat.{0} ℚ)).obj
          ((𝟭 (ModuleCat.{0} ℚ)).prod' ((Functor.const (ModuleCat.{0} ℚ)).obj 0))) := by
  rintro ⟨S, p, hp⟩
  let Y : ModuleCat.{0} ℚ × ModuleCat.{0} ℚ := (0, ModuleCat.of ℚ ℚ)
  have h : (𝟙 Y : Y ⟶ Y) = ((𝟙 (0 : ModuleCat.{0} ℚ), 0) : Y ⟶ Y) :=
    (hp.1 Y).some.hom_ext' (fun _ _ =>
      CategoryTheory.Prod.hom_ext rfl ((isZero_zero (ModuleCat.{0} ℚ)).eq_of_src _ _))
  have h1 : 𝟙 (ModuleCat.of ℚ ℚ) = 0 := congrArg (fun f => f.2) h
  have h2 : IsZero (ModuleCat.of ℚ ℚ) := (IsZero.iff_id_eq_zero _).mpr h1
  have h3 := ModuleCat.isZero_iff_subsingleton.mp h2
  exact one_ne_zero (Subsingleton.elim (α := ℚ) 1 0)

/-- For `Z = pt` (`MZ = M`, `m ⊠ W = m ⊙ᵣ W`, `Γ_! = 𝟭`) every `Id_M ⊗ Γ_!` is isomorphic to
`Id_M`, with no density hypothesis: evaluate the law on pure tensors at `W = 𝟙_ V` and use the
unitor `m ⊙ᵣ 𝟙_ V ≅ m`.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem idTensorFunctor_point_unique {M : Type u₆} {V : Type u₇} [Category.{v₆} M]
    [Category.{v₇} V] [MonoidalCategory V] [MonoidalRightAction V M] :
    ∀ E : IdTensorFunctor (MZ := M) (curriedAction V M).flip (𝟭 V),
      Nonempty (E.functor ≅ 𝟭 M) := fun E =>
  ⟨(Functor.leftUnitor E.functor).symm ≪≫
    Functor.isoWhiskerRight (actionUnitNatIso V M).symm E.functor ≪≫
    Functor.isoWhiskerRight E.pureIso ((evaluation V M).obj (𝟙_ V)) ≪≫ actionUnitNatIso V M⟩

/-- `PureTensorsDense` is satisfiable off the degenerate cases: for small categories `A`, `B`,
`MZ = A × B` and `boxtimes = curry 𝟭` (every object `(a, b)` is the pure tensor `a ⊠ b`), the
pure tensors are dense, on the family `S = A × B`, `p = id`.
Catalogue: rt-con-functor-hecke-m-m-via. -/
theorem pureTensorsDense_curry_id :
    ∀ (A B : Type u₆) [SmallCategory A] [SmallCategory B],
      PureTensorsDense (Functor.curry.obj (𝟭 (A × B))) := by
  intro A B _ _
  refine ⟨A × B, id, ?_⟩
  have : (inducedFunctor (id : A × B → A × B)).IsDense :=
    VanishingComplexSanity.isDense_of_full_faithful _ (fun Y => ⟨Y, rfl⟩)
  exact Functor.IsDense.of_iso ((Functor.rightUnitor _).symm ≪≫
    Functor.isoWhiskerLeft (inducedFunctor id) (Functor.currying.counitIso.app (𝟭 (A × B))).symm)

end CategoryTheory
