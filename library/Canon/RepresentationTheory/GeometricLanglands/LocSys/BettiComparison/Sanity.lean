import Canon.RepresentationTheory.GeometricLanglands.LocSys.BettiComparison
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.Algebra.Category.FGModuleCat.Colimits
import Mathlib.CategoryTheory.Sites.CoverLifting
import Mathlib.Topology.Sheaves.Skyscraper

universe u₁ v₁ u₂ v₂ u

open CategoryTheory Limits MonoidalCategory TopologicalSpace Opposite

noncomputable section

attribute [local instance] Sheaf.monoidalCategory Sheaf.symmetricCategory

namespace AlgebraicGeometry

variable {R : Type u} [CommRing R]

/-- On an empty space every sheaf of `R`-modules is terminal (its only open is `∅`).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
def isTerminalSheafOfIsEmpty {X : TopCat.{u}} [IsEmpty X]
    (G : Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)) : IsTerminal G :=
  have hU : ∀ U : Opens X, U = ⊥ := fun U => by ext x; exact isEmptyElim x
  IsTerminal.ofUniqueHom
    (fun F => ObjectProperty.homMk
      { app := fun U => (TopCat.Sheaf.isTerminalOfEqEmpty (X := X) G (hU U.unop)).from _
        naturality := fun _ V _ =>
          (TopCat.Sheaf.isTerminalOfEqEmpty (X := X) G (hU V.unop)).hom_ext _ _ })
    (fun _ _ => Sheaf.hom_ext (NatTrans.ext (funext fun U =>
      (TopCat.Sheaf.isTerminalOfEqEmpty (X := X) G (hU U.unop)).hom_ext _ _)))

variable (𝒜 : Type u₁) [Category.{v₁} 𝒜] [MonoidalCategory 𝒜] [SymmetricCategory 𝒜]

/-- The constant functor `𝒜 → Shv(X; R)` at the unit sheaf.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
abbrev constUnitSheaf (X : TopCat.{u}) :
    𝒜 ⥤ Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R) :=
  (Functor.const 𝒜).obj (𝟙_ _)

/-- On an empty space the constant functor at the unit sheaf is lax braided (every
structure morphism is the unique morphism to a terminal object).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
instance constUnitSheafLaxBraided (X : TopCat.{u}) [IsEmpty X] :
    (constUnitSheaf 𝒜 (R := R) X).LaxBraided where
  ε := (isTerminalSheafOfIsEmpty _).from _
  μ _ _ := (isTerminalSheafOfIsEmpty _).from _
  μ_natural_left _ _ := (isTerminalSheafOfIsEmpty _).hom_ext _ _
  μ_natural_right _ _ := (isTerminalSheafOfIsEmpty _).hom_ext _ _
  associativity _ _ _ := (isTerminalSheafOfIsEmpty _).hom_ext _ _
  left_unitality _ := (isTerminalSheafOfIsEmpty _).hom_ext _ _
  right_unitality _ := (isTerminalSheafOfIsEmpty _).hom_ext _ _
  braided _ _ := (isTerminalSheafOfIsEmpty _).hom_ext _ _

/-- The Betti local-system stack of the empty space is a point: on the empty space the groupoid
of `R`-points has an object, and any two objects are isomorphic.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
theorem bettiLocalSystemsOfSheaves_nonempty_and_connected_of_isEmpty (X : TopCat.{u}) [IsEmpty X]
    (e : Type*) [Field e] [Algebra e R] [Preadditive 𝒜] [Linear e 𝒜] :
    Nonempty (bettiLocalSystemsOfSheaves 𝒜 X R e) ∧
      ∀ a b : bettiLocalSystemsOfSheaves 𝒜 X R e, Nonempty (a ⟶ b) := by
  have hT := isTerminalSheafOfIsEmpty (R := R) (X := X)
  refine ⟨⟨⟨⟨LaxBraidedFunctor.of (constUnitSheaf 𝒜 X), ?_⟩⟩⟩, fun a b => ⟨⟨?_⟩⟩⟩
  · refine ⟨isIso_of_isTerminal (hT _) (hT _) _, fun _ _ => isIso_of_isTerminal (hT _) (hT _) _,
      fun _ x => isEmptyElim x, ⟨fun _ _ _ => ⟨fun {_} => ⟨fun {c} _ => ⟨?_⟩⟩⟩⟩,
      ⟨fun _ _ => (hT _).hom_ext _ _⟩⟩
    exact
      { desc := fun s => (hT s.pt).from _
        fac := fun _ _ => (hT _).hom_ext _ _
        uniq := fun _ _ _ => (hT _).hom_ext _ _ }
  · exact ObjectProperty.isoMk _ (LaxBraidedFunctor.isoOfComponents
      (fun _ => ⟨(hT _).from _, (hT _).from _, (hT _).hom_ext _ _, (hT _).hom_ext _ _⟩)
      (fun _ => (hT _).hom_ext _ _) ((hT _).hom_ext _ _) (fun _ _ => (hT _).hom_ext _ _))

omit [MonoidalCategory 𝒜] [SymmetricCategory 𝒜] in
/-- On a nonempty space the unit sheaf (sheafified constant presheaf `R`) is nonzero when
`R ≠ 0`: it maps onto the skyscraper sheaf `R` at a point.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
theorem not_isZero_unitSheaf [Nontrivial R] {X : TopCat.{u}} (x : X) :
    ¬ IsZero (𝟙_ (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R))) := by
  classical
  intro hZ
  have h1 : IsZero ((presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)).obj
      (𝟙_ _)) := hZ.of_iso (Functor.Monoidal.εIso _).symm
  let P : TopCat.Presheaf (ModuleCat.{u} R) X := 𝟙_ ((Opens X)ᵒᵖ ⥤ ModuleCat.{u} R)
  let d : P.stalk x ⟶ ModuleCat.of R R :=
    colimit.desc ((OpenNhds.inclusion x).op ⋙ P) ⟨ModuleCat.of R R,
      { app := fun _ => 𝟙 (ModuleCat.of R R), naturality := fun _ _ _ => rfl }⟩
  have key : colimit.ι ((OpenNhds.inclusion x).op ⋙ P) (op ⟨⊤, Opens.mem_top x⟩) ≫ d =
      𝟙 (ModuleCat.of R R) := colimit.ι_desc _ _
  have hsub : ∀ f g : P ⟶ skyscraperPresheaf x (ModuleCat.of R R), f = g := fun _ _ =>
    ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} R)).homEquiv P
      (skyscraperSheaf x (ModuleCat.of R R))).symm.injective (h1.eq_of_src _ _)
  have h2 : d = 0 :=
    (StalkSkyscraperPresheafAdjunctionAuxs.fromStalk_to_skyscraper x d).symm.trans
      ((congrArg (StalkSkyscraperPresheafAdjunctionAuxs.fromStalk x) (hsub _ _)).trans
        (StalkSkyscraperPresheafAdjunctionAuxs.fromStalk_to_skyscraper x 0))
  have h4 : 𝟙 (ModuleCat.of R R) = 0 := by
    rw [← key, h2]; exact comp_zero
  have h5 := congrArg (fun g => ModuleCat.Hom.hom g (1 : R)) h4
  simp only [ModuleCat.hom_id, LinearMap.id_coe, id_eq, ModuleCat.hom_zero, LinearMap.zero_apply,
    one_ne_zero] at h5

/-- Non-instance of the lax version: on a nonempty space with `R ≠ 0`, no Betti local system
sends the unit of `Rep(G)` to the zero sheaf (its unit `ε : 𝟙 ≅ F(𝟙)` is an isomorphism).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
theorem bettiLocalSystemsOfSheaves_unit_not_isZero [Nontrivial R] {X : TopCat.{u}} (x : X)
    (e : Type*) [Field e] [Algebra e R] [Preadditive 𝒜] [Linear e 𝒜]
    (F : bettiLocalSystemsOfSheaves 𝒜 X R e) : ¬ IsZero (F.of.obj.obj (𝟙_ 𝒜)) := by
  intro h
  obtain ⟨hε, -, -, -, -⟩ := F.of.property
  exact not_isZero_unitSheaf x (h.of_iso (asIso (Functor.LaxMonoidal.ε F.of.obj.toFunctor)))

/-- Non-instance of the non-linear version (`Rep(1) = Vect^fd_e`): on a nonempty space with
`R ≠ 0`, a tensor functor `F : FGModuleCat e → Shv(X; R)` that acts on a scalar endomorphism
`c • 𝟙` of the unit by `σ c • 𝟙`, for a field automorphism `σ` of `e` moving `c` (as the
`σ`-twisted fibre functor `V ↦ V ⊗_{e,σ} R` does), is not a Betti local system: `e`-linearity
would force `(σ c - c) • 𝟙 = 0` on `F(𝟙) ≅ 𝟙`, which is nonzero.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
theorem not_isBettiLocalSystemFunctor_of_twisted [Nontrivial R] {X : TopCat.{u}} (x : X)
    (e : Type u) [Field e] [Algebra e R] (σ : e ≃+* e) (c : e) (hc : σ c ≠ c)
    (F : LaxBraidedFunctor (FGModuleCat.{u} e)
      (Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} R)))
    (hF : F.toFunctor.map (c • 𝟙 (𝟙_ (FGModuleCat.{u} e))) =
      σ c • 𝟙 (F.obj (𝟙_ (FGModuleCat.{u} e)))) :
    ¬ IsBettiLocalSystemFunctor (FGModuleCat.{u} e) X R e F := by
  rintro ⟨hε, -, -, -, hlin⟩
  have h1 : (σ c - c) • 𝟙 (F.obj (𝟙_ (FGModuleCat.{u} e))) = 0 := by
    rw [sub_smul, ← hF, Functor.map_smul, F.toFunctor.map_id, sub_self]
  have h2 : 𝟙 (F.obj (𝟙_ (FGModuleCat.{u} e))) = 0 := by
    have h3 := congrArg (fun g => (σ c - c)⁻¹ • g) h1
    simp only [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hc), one_smul, smul_zero] at h3
    exact h3
  exact not_isZero_unitSheaf x (((IsZero.iff_id_eq_zero _).mpr h2).of_iso
    (asIso (Functor.LaxMonoidal.ε F.toFunctor)))

section Const

variable (C : Type u₁) [Category.{v₁} C] (D : Type u₂) [Category.{v₂} D] [MonoidalCategory D]

/-- The constant-functor functor `D ⥤ (C ⥤ D)` is monoidal for the pointwise monoidal
structure on `C ⥤ D` (unit and tensorator are identities).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
instance constMonoidal : (Functor.const C : D ⥤ C ⥤ D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (C ⥤ D))
      μIso := fun V W =>
        { hom := { app := fun _ => 𝟙 (V ⊗ W) }
          inv := { app := fun _ => 𝟙 (V ⊗ W) } }
      μIso_hom_natural_left := fun _ _ => by
        ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, NatTrans.comp_app,
          Monoidal.whiskerRight_app, Functor.const_map_app, Category.comp_id, Category.id_comp]
      μIso_hom_natural_right := fun _ _ => by
        ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, NatTrans.comp_app,
          Monoidal.whiskerLeft_app, Functor.const_map_app, Category.comp_id, Category.id_comp]
      associativity := fun _ _ _ => by
        ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, NatTrans.comp_app,
          Monoidal.whiskerRight_app, id_whiskerRight, Functor.const_map_app, Category.id_comp,
          Monoidal.associator_hom_app, Monoidal.whiskerLeft_app, whiskerLeft_id, Category.comp_id]
      left_unitality := fun _ => by
        ext
        simp only [Monoidal.tensorObj_obj, Monoidal.tensorUnit_obj, Functor.const_obj_obj,
          Monoidal.leftUnitor_hom_app, Iso.refl_hom, id_whiskerRight, Category.id_comp,
          NatTrans.comp_app, Functor.const_map_app]
      right_unitality := fun _ => by
        ext
        simp only [Monoidal.tensorObj_obj, Functor.const_obj_obj, Monoidal.tensorUnit_obj,
          Monoidal.rightUnitor_hom_app, Iso.refl_hom, whiskerLeft_id, Category.id_comp,
          NatTrans.comp_app, Functor.const_map_app] }

/-- The constant-functor functor `D ⥤ (C ⥤ D)` is braided.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
instance constBraided [BraidedCategory D] : (Functor.const C : D ⥤ C ⥤ D).Braided where
  braided _ _ := by
    ext
    exact (Category.id_comp _).trans (Category.comp_id _).symm

/-- The constant-functor functor `D ⥤ (C ⥤ D)` is linear.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
instance constLinear (e : Type*) [Semiring e] [Preadditive D] [Linear e D] :
    (Functor.const C : D ⥤ C ⥤ D).Linear e where
  map_smul _ _ := rfl

end Const

/-- The restriction of a constant sheaf of `R`-modules to an open `U` is constant.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
theorem isConstant_sheafRestrict_constantSheaf {Y : TopCat.{u}} (U : Opens Y)
    (V : ModuleCat.{u} R) : (U.sheafRestrict.obj ((constantSheaf (Opens.grothendieckTopology Y)
      (ModuleCat.{u} R)).obj V)).IsConstant (Opens.grothendieckTopology U) := by
  have H : Topology.IsOpenEmbedding
      (TopCat.Hom.hom (TopCat.ofHom (X := TopCat.of U) ⟨_, continuous_subtype_val⟩)) :=
    U.isOpenEmbedding
  have := H.functor_isContinuous
  have : H.isOpenMap.functor.IsCocontinuous (Opens.grothendieckTopology U)
      (Opens.grothendieckTopology Y) := by
    rw [H.isOpenMap.adjunction.isCocontinuous_iff_coverPreserving]
    exact coverPreserving_opens_map (X := TopCat.of U) (Y := Y)
      (TopCat.ofHom ⟨_, continuous_subtype_val⟩)
  exact Sheaf.isConstant_of_iso _
    ((H.isOpenMap.functor.pushforwardContinuousSheafificationCompatibility (ModuleCat.{u} R)
      (Opens.grothendieckTopology U) (Opens.grothendieckTopology Y)).app
        ((Functor.const _).obj V)).symm

variable (X : TopCat.{u}) (e : Type u) [Field e]

/-- Sheafification of presheaves of `e`-modules is braided for Mathlib's sheaf monoidal
structure (the instance `Sheaf.symmetricCategory` made local here).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
instance presheafToSheafBraided :
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} e)).Braided :=
  (inferInstance : letI := Sheaf.braidedCategory (Opens.grothendieckTopology X) (ModuleCat.{u} e)
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} e)).Braided)

/-- Sheafification of presheaves of `e`-modules is `e`-linear (the unit of the
sheafification adjunction is natural and the inclusion of sheaves is linear).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
instance presheafToSheafLinear :
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} e)).Linear e := by
  rw [Functor.linear_iff]
  intro P r
  apply ((sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{u} e)).homEquiv
    P _).injective
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, Adjunction.unit_naturality,
    Linear.smul_comp, Category.id_comp, Functor.map_smul, CategoryTheory.Functor.map_id,
    Linear.comp_smul]
  exact congrArg (r • ·) (Category.comp_id _).symm

/-- The constant-sheaf fibre functor `Vect^fd_e → Shv(X; e)`, `V ↦ V_X`, the
sheafification of the constant presheaf with value `V` (Mathlib's `constantSheaf`).
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
abbrev constantFiberFunctor : FGModuleCat.{u} e ⥤
    Sheaf (Opens.grothendieckTopology X) (ModuleCat.{u} e) :=
  (ModuleCat.isFG e).ι ⋙ Functor.const _ ⋙
    presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} e)

/-- Admission at a non-degenerate parameter (the nonemptiness half, `R = e`): for
`𝒜 = FGModuleCat e = Rep(1)` and every space `X`, the groupoid `LocSysBetti_1(X)(Spec e)` has an
object, the constant-sheaf functor `V ↦ V_X`: it is symmetric monoidal, right exact, `e`-linear,
and its values are constant, hence locally constant.
See more: agkrrv-restricted-variation, §4.5.8, unnumbered.
Catalogue: rt-def-betti-local-systems. -/
theorem bettiLocalSystemsOfSheaves_fgModuleCat_nonempty :
    Nonempty (bettiLocalSystemsOfSheaves (FGModuleCat.{u} e) X e e) := by
  have : PreservesFiniteColimits (ModuleCat.isFG.{u} e).ι :=
    inferInstanceAs (PreservesFiniteColimits (forget₂ (FGModuleCat.{u} e) (ModuleCat.{u} e)))
  have : PreservesFiniteColimits (Functor.const (Opens X)ᵒᵖ ⋙
      presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{u} e)) :=
    comp_preservesFiniteColimits _ _
  have hF : PreservesFiniteColimits (constantFiberFunctor X e) :=
    comp_preservesFiniteColimits _ _
  let F := constantFiberFunctor X e
  exact ⟨⟨⟨LaxBraidedFunctor.of F, inferInstanceAs (IsIso (Functor.LaxMonoidal.ε F)),
    fun V W => inferInstanceAs (IsIso (Functor.LaxMonoidal.μ F V W)),
    fun V _ => ⟨⊤, trivial, isConstant_sheafRestrict_constantSheaf ⊤ V.obj⟩,
    hF, inferInstanceAs (F.Linear e)⟩⟩⟩

end AlgebraicGeometry
