import Canon.PrTensor.Presentation.Proofs.Model4.Labels.GlobularCells

/-!
# Composites of strict cells in the globular part

The triangles and prisms of composites of strict cells are globular, since their faces are cells.
So composites of strict cells give composites of the globular cells.

## Main definitions and results

* `BraidedDualizability.BrTensModel.StrictCells4.Composites.globular`: the composites in the
  globular part.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel

open Canon Canon.MultiSimplicialSpace PrTensor

variable {k : Type u} [Field k] {S : SubBrTens k} {X : GammaSpace.{u + 1} 4}

/-- A map of spaces of morphisms sends identities to identities. -/
theorem map_identity_mapHom {n : ℕ} {W Z : MultiSimplicialSpace.{u} (n + 1)} (ι : W ⟶ Z)
    (p : W.Object) :
    (MultiSimplicialSpace.identity p).map (mapHom ι p p) =
      MultiSimplicialSpace.identity (p.map ι) :=
  Subtype.ext (map_degenerate ι p _)

/-- Identities of equal objects agree. -/
theorem identity_homOfEq {n : ℕ} {Z : MultiSimplicialSpace.{u} (n + 1)} {x x' : Z.Object}
    (h : x = x') :
    MultiSimplicialSpace.identity x' = homOfEq h h (MultiSimplicialSpace.identity x) := by
  subst h
  rfl

namespace StrictCells4.Composites

variable {K : StrictCells4 S X} (P : K.Composites)

include P in
theorem identity_three_globular {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}
    (F : S.Three M N) :
    MultiSimplicialSpace.identity (K.globular.three F) = K.globular.four (𝟙 F.1) := by
  have e : (MultiSimplicialSpace.identity (K.globular.three F)).map (mapHom (mapHom (mapHom (mapHom
      (globularLevelι X 1) (K.globular.obj A) (K.globular.obj B)) (K.globular.one C)
      (K.globular.one D)) (K.globular.two M) (K.globular.two N)) (K.globular.three F)
        (K.globular.three F)) =
      (K.globular.four (𝟙 F.1)).map (mapHom (mapHom (mapHom (mapHom (globularLevelι X 1)
      (K.globular.obj A) (K.globular.obj B)) (K.globular.one C) (K.globular.one D))
        (K.globular.two M) (K.globular.two N)) (K.globular.three F) (K.globular.three F)) := by
    refine (map_identity_mapHom _ _).trans ?_
    refine (identity_homOfEq (map_globularLiftThree (K.three F)).symm).trans ?_
    rw [P.identity_three F]
    exact (map_globularLiftFour (K.four (𝟙 F.1))).symm
  exact ((((isDegreewiseInjective_globularLevelι X 1).mapHom (K.globular.obj A)
    (K.globular.obj B)).mapHom (K.globular.one C) (K.globular.one D)).mapHom
      (K.globular.two M) (K.globular.two N)).mapHom (K.globular.three F) (K.globular.three F) _ _ e

include P in
theorem exists_fourComp_globular {A B : S.Obj} {C D : S.One A B} {M N : S.Two C D}
    {F F' F'' : S.Three M N} (η : F.1 ⟶ F'.1) (θ : F'.1 ⟶ F''.1) :
    ∃ σ, IsComposite (K.globular.four η) (K.globular.four θ) (K.globular.four (η ≫ θ)) σ := by
  obtain ⟨σ, h₂, h₀, h₁⟩ := P.exists_fourComp η θ
  have g₃ := mem_globular_triangle (σ := σ) ((congrArg (· ∈ _) h₂).mpr (K.four η).2)
    ((congrArg (· ∈ _) h₀).mpr (K.four θ).2) ((congrArg (· ∈ _) h₁).mpr (K.four (η ≫ θ)).2)
    (mem_globular_zeroIndex σ)
  exact ⟨(((isDegreewiseInjective_globularLevelι X 1).mapHom
        (K.globular.obj A) (K.globular.obj B)).mapHom
        (K.globular.one C) (K.globular.one D)).liftMor σ
      (((isDegreewiseInjective_globularLevelι X 1).mapHom
        (K.globular.obj A) (K.globular.obj B)).liftMor σ.1
        ((isDegreewiseInjective_globularLevelι X 1).liftMor σ.1.1 ⟨σ.1.1.1,
          mem_globular_hom _ (mem_globular_hom _ (mem_globular_hom _ g₃))⟩ rfl) rfl) rfl,
    Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ((congrArg (fun w => w.1.1.1) h₂).trans
      (val_globularLiftFour (K.four η)).symm)))),
    Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ((congrArg (fun w => w.1.1.1) h₀).trans
      (val_globularLiftFour (K.four θ)).symm)))),
    Subtype.ext (Subtype.ext (Subtype.ext (Subtype.ext ((congrArg (fun w => w.1.1.1) h₁).trans
      (val_globularLiftFour (K.four (η ≫ θ))).symm))))⟩

/-- The triangle of a composite of central algebras in the globular part. -/
def globularOneComp {A B E : S.Obj} {C : S.One A B} {D : S.One B E} {CD : S.One A E}
    (c : CentralAlg.Composite C.1 D.1 CD.1) : ((globularGamma X).level 1).Simplices 2 :=
  ⟨P.oneComp c, mem_globular_triangle
    ((congrArg (· ∈ _) (P.isComposite_oneComp c).1).mpr (K.one C).2)
    ((congrArg (· ∈ _) (P.isComposite_oneComp c).2.1).mpr (K.one D).2)
    ((congrArg (· ∈ _) (P.isComposite_oneComp c).2.2).mpr (K.one CD).2)
    (mem_globular_zeroIndex (P.oneComp c))⟩

theorem isComposite_globularOneComp {A B E : S.Obj} {C : S.One A B} {D : S.One B E}
    {CD : S.One A E} (c : CentralAlg.Composite C.1 D.1 CD.1) :
    IsComposite (K.globular.one C) (K.globular.one D) (K.globular.one CD) (P.globularOneComp c) :=
  ⟨Subtype.ext (P.isComposite_oneComp c).1, Subtype.ext (P.isComposite_oneComp c).2.1,
    Subtype.ext (P.isComposite_oneComp c).2.2⟩

/-- The prism of a composite of bimodule categories along an object in the globular part. -/
def globularTwoHComp {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E}
    {CC DD : S.One A E} {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1}
    {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1} {M : S.Two C₁ D₁} {N : S.Two C₂ D₂}
    {Q : S.Two CC DD} (c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1) :
    (Hom (P.globularOneComp cC) (P.globularOneComp cD)).Object :=
  ((isDegreewiseInjective_globularLevelι X 1).sliceMap (op ⦋2⦌)).liftMor (P.twoHComp c)
    ⟨(P.twoHComp c).1, mem_globular_triangle
      ((congrArg (· ∈ _) (P.faces_twoHComp c).1).mpr (K.two M).1.2)
      ((congrArg (· ∈ _) (P.faces_twoHComp c).2.1).mpr (K.two N).1.2)
      ((congrArg (· ∈ _) (P.faces_twoHComp c).2.2).mpr (K.two Q).1.2)
      (mem_globular_hom _ (mem_globular_zeroIndex (P.twoHComp c)))⟩ rfl

theorem faces_globularTwoHComp {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E}
    {CC DD : S.One A E} {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1}
    {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1} {M : S.Two C₁ D₁} {N : S.Two C₂ D₂}
    {Q : S.Two CC DD} (c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1) :
    mapCell₁ (faceMap _ 2) (P.globularTwoHComp c).1 = cell (K.globular.two M) ∧
      mapCell₁ (faceMap _ 0) (P.globularTwoHComp c).1 = cell (K.globular.two N) ∧
      mapCell₁ (faceMap _ 1) (P.globularTwoHComp c).1 = cell (K.globular.two Q) :=
  ⟨Subtype.ext (P.faces_twoHComp c).1, Subtype.ext (P.faces_twoHComp c).2.1,
    Subtype.ext (P.faces_twoHComp c).2.2⟩

/-- The triangle of a composite of bimodule categories along a 1-morphism in the globular part. -/
def globularTwoComp {A B : S.Obj} {C D E : S.One A B} {M : S.Two C D} {N : S.Two D E}
    {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    (Hom (K.globular.obj A) (K.globular.obj B)).Simplices 2 :=
  (isDegreewiseInjective_globularLevelι X 1).liftMor (P.twoComp c)
    ⟨(P.twoComp c).1, mem_globular_hom _ (mem_globular_triangle
      ((congrArg (· ∈ _) (P.isComposite_twoComp c).1).mpr (K.two M).2)
      ((congrArg (· ∈ _) (P.isComposite_twoComp c).2.1).mpr (K.two N).2)
      ((congrArg (· ∈ _) (P.isComposite_twoComp c).2.2).mpr (K.two Q).2)
      (mem_globular_zeroIndex (P.twoComp c)))⟩ rfl

theorem isComposite_globularTwoComp {A B : S.Obj} {C D E : S.One A B} {M : S.Two C D}
    {N : S.Two D E} {Q : S.Two C E} (c : CenteredBimod.Composite M.1 N.1 Q.1) :
    IsComposite (K.globular.two M) (K.globular.two N) (K.globular.two Q) (P.globularTwoComp c) :=
  ⟨Subtype.ext (Subtype.ext (congrArg Subtype.val (P.isComposite_twoComp c).1 :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val (P.isComposite_twoComp c).2.1 :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val (P.isComposite_twoComp c).2.2 :))⟩

/-- The triangle of a composite of functors in the globular part. -/
def globularThreeCompose {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D}
    (F : S.Three M N) (F' : S.Three N Q) :
    (Hom (K.globular.one C) (K.globular.one D)).Simplices 2 :=
  ((isDegreewiseInjective_globularLevelι X 1).mapHom
      (K.globular.obj A) (K.globular.obj B)).liftMor (P.threeCompose F F')
    ((isDegreewiseInjective_globularLevelι X 1).liftMor (P.threeCompose F F').1
      ⟨(P.threeCompose F F').1.1, mem_globular_hom _ (mem_globular_hom _ (mem_globular_triangle
        ((congrArg (· ∈ _) (P.isComposite_threeCompose F F').1).mpr (K.three F).2)
        ((congrArg (· ∈ _) (P.isComposite_threeCompose F F').2.1).mpr (K.three F').2)
        ((congrArg (· ∈ _) (P.isComposite_threeCompose F F').2.2).mpr
          (K.three ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩).2)
        (mem_globular_zeroIndex (P.threeCompose F F'))))⟩ rfl) rfl

theorem isComposite_globularThreeCompose {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D}
    (F : S.Three M N) (F' : S.Three N Q) :
    IsComposite (K.globular.three F) (K.globular.three F')
      (K.globular.three ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩) (P.globularThreeCompose F F') :=
  ⟨Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun w => w.1.1) (P.isComposite_threeCompose F F').1))),
    Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun w => w.1.1) (P.isComposite_threeCompose F F').2.1))),
    Subtype.ext (Subtype.ext (Subtype.ext
      (congrArg (fun w => w.1.1) (P.isComposite_threeCompose F F').2.2)))⟩

-- The statement quotes long dependent types of the presentation.
set_option maxHeartbeats 1600000 in
theorem exists_threeHComp_globular {A B E : S.Obj} {C₁ D₁ : S.One A B} {C₂ D₂ : S.One B E}
    {CC DD : S.One A E} {cC : CentralAlg.Composite C₁.1 C₂.1 CC.1}
    {cD : CentralAlg.Composite D₁.1 D₂.1 DD.1} {M M' : S.Two C₁ D₁} {N N' : S.Two C₂ D₂}
    {Q Q' : S.Two CC DD} {c : CenteredBimod.HComposite M.1 N.1 cC cD Q.1}
    {c' : CenteredBimod.HComposite M'.1 N'.1 cC cD Q'.1} {J : Type (u + 1)}
    [Category.{u + 1} J] {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)}
    {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)} (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j)) (h : CenteredBimod.IsHInducedDiagram c c' Φ₁ Φ₂ Φ₃) :
    ∃ x : J → (Hom (P.globularTwoHComp c) (P.globularTwoHComp c')).Object,
      (∀ j, mapCell₂ (faceMap _ 2) (cell (x j)) = cell₃ (K.globular.three ⟨Φ₁.obj j, h₁ j⟩) ∧
        mapCell₂ (faceMap _ 0) (cell (x j)) = cell₃ (K.globular.three ⟨Φ₂.obj j, h₂ j⟩) ∧
        mapCell₂ (faceMap _ 1) (cell (x j)) = cell₃ (K.globular.three ⟨Φ₃.obj j, h₃ j⟩)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ ω : (Hom (x i) (x j)).Object,
        mapCell₃ (faceMap _ 2) (cell₃ ω) =
            cell₄ (K.globular.four (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩)
              (Φ₁.map s)) ∧
          mapCell₃ (faceMap _ 0) (cell₃ ω) =
            cell₄ (K.globular.four (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩)
              (Φ₂.map s)) ∧
          mapCell₃ (faceMap _ 1) (cell₃ ω) =
            cell₄ (K.globular.four (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩)
              (Φ₃.map s)) := by
  obtain ⟨x, hx, hω⟩ := P.exists_threeHComp h₁ h₂ h₃ h
  refine ⟨fun j => (((isDegreewiseInjective_globularLevelι X 1).sliceMap (op ⦋2⦌)).mapHom
      (P.globularOneComp cC) (P.globularOneComp cD)).liftMor (x j)
      (((isDegreewiseInjective_globularLevelι X 1).sliceMap (op ⦋2⦌)).liftMor (x j).1
        ⟨(x j).1.1, mem_globular_triangle
          ((congrArg (· ∈ _) (hx j).1).mpr (K.three ⟨Φ₁.obj j, h₁ j⟩).1.1.2)
          ((congrArg (· ∈ _) (hx j).2.1).mpr (K.three ⟨Φ₂.obj j, h₂ j⟩).1.1.2)
          ((congrArg (· ∈ _) (hx j).2.2).mpr (K.three ⟨Φ₃.obj j, h₃ j⟩).1.1.2)
          (mem_globular_hom _ (mem_globular_hom _ (mem_globular_zeroIndex (x j))))⟩ rfl) rfl,
    fun j => ⟨Subtype.ext (hx j).1, Subtype.ext (hx j).2.1, Subtype.ext (hx j).2.2⟩,
    fun {i j} s => ?_⟩
  obtain ⟨ω, e₂, e₀, e₁⟩ := hω s
  exact ⟨((((isDegreewiseInjective_globularLevelι X 1).sliceMap (op ⦋2⦌)).mapHom
      (P.globularOneComp cC) (P.globularOneComp cD)).mapHom
      (P.globularTwoHComp c) (P.globularTwoHComp c')).liftMor ω
      ((((isDegreewiseInjective_globularLevelι X 1).sliceMap (op ⦋2⦌)).mapHom
        (P.globularOneComp cC) (P.globularOneComp cD)).liftMor ω.1
        (((isDegreewiseInjective_globularLevelι X 1).sliceMap (op ⦋2⦌)).liftMor ω.1.1
          ⟨ω.1.1.1, mem_globular_triangle
            ((congrArg (· ∈ _) e₂).mpr
              (K.four (F := ⟨_, h₁ i⟩) (F' := ⟨_, h₁ j⟩) (Φ₁.map s)).1.1.1.2)
            ((congrArg (· ∈ _) e₀).mpr
              (K.four (F := ⟨_, h₂ i⟩) (F' := ⟨_, h₂ j⟩) (Φ₂.map s)).1.1.1.2)
            ((congrArg (· ∈ _) e₁).mpr
              (K.four (F := ⟨_, h₃ i⟩) (F' := ⟨_, h₃ j⟩) (Φ₃.map s)).1.1.1.2)
            (mem_globular_hom _ (mem_globular_hom _ (mem_globular_hom _
              (mem_globular_zeroIndex ω))))⟩ rfl) rfl) rfl,
    Subtype.ext e₂, Subtype.ext e₀, Subtype.ext e₁⟩

-- The statement quotes long dependent types of the presentation.
set_option maxHeartbeats 1600000 in
theorem exists_threeComp_globular {A B : S.Obj} {C D E : S.One A B} {M M' : S.Two C D}
    {N N' : S.Two D E} {Q Q' : S.Two C E} {c : CenteredBimod.Composite M.1 N.1 Q.1}
    {c' : CenteredBimod.Composite M'.1 N'.1 Q'.1} {J : Type (u + 1)} [Category.{u + 1} J]
    {Φ₁ : J ⥤ (M.1 ⟶ M'.1)} {Φ₂ : J ⥤ (N.1 ⟶ N'.1)} {Φ₃ : J ⥤ (Q.1 ⟶ Q'.1)}
    (h₁ : ∀ j, S.three (Φ₁.obj j)) (h₂ : ∀ j, S.three (Φ₂.obj j))
    (h₃ : ∀ j, S.three (Φ₃.obj j))
    (h : BimodCatB.IsInducedDiagram c.toComposite c'.toComposite
      (Φ₁ ⋙ CenteredBimod.toHomFunctor M.1 M'.1) (Φ₂ ⋙ CenteredBimod.toHomFunctor N.1 N'.1)
      (Φ₃ ⋙ CenteredBimod.toHomFunctor Q.1 Q'.1)) :
    ∃ x : J → (Hom (P.globularTwoComp c) (P.globularTwoComp c')).Object,
      (∀ j, mapCell₁ (faceMap _ 2) (x j).1 = cell (K.globular.three ⟨Φ₁.obj j, h₁ j⟩) ∧
        mapCell₁ (faceMap _ 0) (x j).1 = cell (K.globular.three ⟨Φ₂.obj j, h₂ j⟩) ∧
        mapCell₁ (faceMap _ 1) (x j).1 = cell (K.globular.three ⟨Φ₃.obj j, h₃ j⟩)) ∧
      ∀ {i j : J} (s : i ⟶ j), ∃ ω : (Hom (x i) (x j)).Object,
        mapCell₂ (faceMap _ 2) (cell ω) =
            cell₃ (K.globular.four (F := ⟨Φ₁.obj i, h₁ i⟩) (F' := ⟨Φ₁.obj j, h₁ j⟩)
              (Φ₁.map s)) ∧
          mapCell₂ (faceMap _ 0) (cell ω) =
            cell₃ (K.globular.four (F := ⟨Φ₂.obj i, h₂ i⟩) (F' := ⟨Φ₂.obj j, h₂ j⟩)
              (Φ₂.map s)) ∧
          mapCell₂ (faceMap _ 1) (cell ω) =
            cell₃ (K.globular.four (F := ⟨Φ₃.obj i, h₃ i⟩) (F' := ⟨Φ₃.obj j, h₃ j⟩)
              (Φ₃.map s)) := by
  obtain ⟨x, hx, hω⟩ := P.exists_threeComp h₁ h₂ h₃ h
  refine ⟨fun j => (((isDegreewiseInjective_globularLevelι X 1).mapHom
      (K.globular.obj A) (K.globular.obj B)).sliceMap (op ⦋2⦌)).liftMor (x j)
      ((isDegreewiseInjective_globularLevelι X 1).liftMor (x j).1
        ⟨(x j).1.1, mem_globular_hom _ (mem_globular_triangle
          ((congrArg (· ∈ _) (hx j).1).mpr (K.three ⟨Φ₁.obj j, h₁ j⟩).1.2)
          ((congrArg (· ∈ _) (hx j).2.1).mpr (K.three ⟨Φ₂.obj j, h₂ j⟩).1.2)
          ((congrArg (· ∈ _) (hx j).2.2).mpr (K.three ⟨Φ₃.obj j, h₃ j⟩).1.2)
          (mem_globular_hom _ (mem_globular_zeroIndex (x j))))⟩ rfl) rfl,
    fun j => ⟨Subtype.ext (Subtype.ext (congrArg Subtype.val (hx j).1 :)),
      Subtype.ext (Subtype.ext (congrArg Subtype.val (hx j).2.1 :)),
      Subtype.ext (Subtype.ext (congrArg Subtype.val (hx j).2.2 :))⟩, fun {i j} s => ?_⟩
  obtain ⟨ω, e₂, e₀, e₁⟩ := hω s
  exact ⟨((((isDegreewiseInjective_globularLevelι X 1).mapHom
      (K.globular.obj A) (K.globular.obj B)).sliceMap (op ⦋2⦌)).mapHom
      (P.globularTwoComp c) (P.globularTwoComp c')).liftMor ω
      ((((isDegreewiseInjective_globularLevelι X 1).mapHom
        (K.globular.obj A) (K.globular.obj B)).sliceMap (op ⦋2⦌)).liftMor ω.1
        ((isDegreewiseInjective_globularLevelι X 1).liftMor ω.1.1
          ⟨ω.1.1.1, mem_globular_hom _ (mem_globular_triangle
            ((congrArg (· ∈ _) e₂).mpr
              (K.four (F := ⟨_, h₁ i⟩) (F' := ⟨_, h₁ j⟩) (Φ₁.map s)).1.1.2)
            ((congrArg (· ∈ _) e₀).mpr
              (K.four (F := ⟨_, h₂ i⟩) (F' := ⟨_, h₂ j⟩) (Φ₂.map s)).1.1.2)
            ((congrArg (· ∈ _) e₁).mpr
              (K.four (F := ⟨_, h₃ i⟩) (F' := ⟨_, h₃ j⟩) (Φ₃.map s)).1.1.2)
            (mem_globular_hom _ (mem_globular_hom _ (mem_globular_zeroIndex ω))))⟩ rfl) rfl) rfl,
    Subtype.ext (Subtype.ext (congrArg Subtype.val e₂ :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val e₀ :)),
    Subtype.ext (Subtype.ext (congrArg Subtype.val e₁ :))⟩

-- The statement quotes long dependent types of the presentation.
set_option maxHeartbeats 1600000 in
theorem exists_whisker_globular {A B : S.Obj} {C D : S.One A B} {M N Q : S.Two C D}
    {F F₁ : S.Three M N} {F' F'₁ : S.Three N Q} (η : F.1 ⟶ F₁.1) (θ : F'.1 ⟶ F'₁.1) :
    ∃ ω : (Hom (P.globularThreeCompose F F') (P.globularThreeCompose F₁ F'₁)).Object,
      mapCell₁ (faceMap _ 2) ω.1 = cell (K.globular.four η) ∧
        mapCell₁ (faceMap _ 0) ω.1 = cell (K.globular.four θ) ∧
        mapCell₁ (faceMap _ 1) ω.1 =
          cell (K.globular.four (F := ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
            (F' := ⟨F₁.1 ≫ F'₁.1, S.three_comp F₁.2 F'₁.2⟩)
            (Bicategory.whiskerRight η F'.1 ≫ Bicategory.whiskerLeft F₁.1 θ)) := by
  obtain ⟨ω, e₂, e₀, e₁⟩ := P.exists_whisker η θ
  exact ⟨((((isDegreewiseInjective_globularLevelι X 1).mapHom
      (K.globular.obj A) (K.globular.obj B)).mapHom
      (K.globular.one C) (K.globular.one D)).sliceMap (op ⦋2⦌)).liftMor ω
      (((isDegreewiseInjective_globularLevelι X 1).mapHom
        (K.globular.obj A) (K.globular.obj B)).liftMor ω.1
        ((isDegreewiseInjective_globularLevelι X 1).liftMor ω.1.1
          ⟨ω.1.1.1, mem_globular_hom _ (mem_globular_hom _ (mem_globular_triangle
            ((congrArg (· ∈ _) e₂).mpr (K.four η).1.2)
            ((congrArg (· ∈ _) e₀).mpr (K.four θ).1.2)
            ((congrArg (· ∈ _) e₁).mpr
              (K.four (F := ⟨F.1 ≫ F'.1, S.three_comp F.2 F'.2⟩)
                (F' := ⟨F₁.1 ≫ F'₁.1, S.three_comp F₁.2 F'₁.2⟩)
                (Bicategory.whiskerRight η F'.1 ≫ Bicategory.whiskerLeft F₁.1 θ)).1.2)
            (mem_globular_hom _ (mem_globular_zeroIndex ω))))⟩ rfl) rfl) rfl,
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) e₂))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) e₀))),
    Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun w => w.1.1) e₁)))⟩

/-- Composites of strict cells as composites of the globular cells. -/
def globular : K.globular.Composites where
  identity_three := P.identity_three_globular
  exists_fourComp := P.exists_fourComp_globular
  oneComp := P.globularOneComp
  isComposite_oneComp := P.isComposite_globularOneComp
  twoHComp := P.globularTwoHComp
  faces_twoHComp := P.faces_globularTwoHComp
  exists_threeHComp := P.exists_threeHComp_globular
  twoComp := P.globularTwoComp
  isComposite_twoComp := P.isComposite_globularTwoComp
  exists_threeComp := P.exists_threeComp_globular
  threeCompose := P.globularThreeCompose
  isComposite_threeCompose := P.isComposite_globularThreeCompose
  exists_whisker := P.exists_whisker_globular

end StrictCells4.Composites

end BraidedDualizability.BrTensModel

end
