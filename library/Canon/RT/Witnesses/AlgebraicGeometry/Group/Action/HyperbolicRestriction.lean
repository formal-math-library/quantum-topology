import Canon.AlgebraicGeometry.Group.Action.HyperbolicRestriction
import Mathlib.Algebra.Category.ModuleCat.Adjunctions
import Mathlib.CategoryTheory.Limits.Indization.FilteredColimits
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Abelian.FunctorCategory

universe v u₁ u₂

open CategoryTheory Limits Opposite

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Group.Action.HyperbolicRestriction

variable {A : Type u₁} [Category.{v} A] {B : Type u₂} [Category.{v} B] {G : A ⥤ B} {R : B ⥤ A}
  (adj : G ⊣ R)

/-- `Hom(a, R -) ≅ Hom(G a, -)`, as presheaves on `Bᵒᵖ`. -/
def yonedaCompIso (a : Aᵒᵖ) : R.op.op ⋙ yoneda.obj a ≅ yoneda.obj (op (G.obj a.unop)) :=
  NatIso.ofComponents
    (fun X => Equiv.toIso ((opEquiv _ _).trans ((adj.homEquiv _ _).symm.trans (opEquiv _ _).symm)))
    (by
      intro X Y f
      ext g
      apply Quiver.Hom.unop_inj
      simp [Adjunction.homEquiv_naturality_right_symm, opEquiv])

include adj in
/-- `Hom(P, R -)` is pro-representable when `Hom(P, -)` is: `⸣lim aᵢ⸣ ↦ ⸢lim G aᵢ⸣`. -/
theorem isProRepresentable_comp {P : A ⥤ Type v} (hP : IsProRepresentable P) :
    IsProRepresentable (R ⋙ P) := by
  let p := hP.presentation
  let Φ := (Functor.whiskeringLeft _ _ (Type v)).obj R.op.op
  let e : unopUnop B ⋙ R ⋙ P ≅ colimit (p.F ⋙ yoneda ⋙ Φ) :=
    (Iso.refl _ : unopUnop B ⋙ R ⋙ P ≅ Φ.obj (unopUnop A ⋙ P)) ≪≫
      Φ.mapIso (p.coconeIsColimit.coconePointUniqueUpToIso (colimit.isColimit _)) ≪≫
        preservesColimitIso Φ _
  exact IsIndObject.map e.inv (isIndObject_colimit _ _ fun i =>
    IsIndObject.map (yonedaCompIso adj (p.F.obj i)).inv (isIndObject_yoneda _))

/-- `(R ⋙ H, Hη)` is the left Kan extension of `H` along the left adjoint `G`. -/
theorem isLeftKanExtension_comp {E : Type*} [Category E] (H : A ⥤ E) :
    (R ⋙ H).IsLeftKanExtension (Functor.whiskerRight adj.unit H) :=
  ⟨⟨IsInitial.ofUniqueHom
    (fun K => StructuredArrow.homMk
      (Functor.whiskerLeft R K.hom ≫ Functor.whiskerRight adj.counit K.right) (by
        ext a
        change H.map (adj.unit.app a) ≫ K.hom.app (R.obj (G.obj a)) ≫
          K.right.map (adj.counit.app (G.obj a)) = K.hom.app a
        have h : H.map (adj.unit.app a) ≫ K.hom.app (R.obj (G.obj a)) =
            K.hom.app a ≫ K.right.map (G.map (adj.unit.app a)) := K.hom.naturality _
        rw [reassoc_of% h, ← K.right.map_comp, adj.left_triangle_components, K.right.map_id]
        exact Category.comp_id _))
    (fun K m => by
      ext b
      have h : H.map (adj.unit.app (R.obj b)) ≫ m.right.app (G.obj (R.obj b)) =
          K.hom.app (R.obj b) := congr_app (StructuredArrow.w m) (R.obj b)
      change m.right.app b = K.hom.app (R.obj b) ≫ K.right.map (adj.counit.app b)
      have n : H.map (R.map (adj.counit.app b)) ≫ m.right.app b =
          m.right.app (G.obj (R.obj b)) ≫ K.right.map (adj.counit.app b) :=
        m.right.naturality (adj.counit.app b)
      have e : ∀ x : H.obj (R.obj b) ⟶ K.right.obj b,
          x = (H.map (adj.unit.app (R.obj b)) ≫ H.map (R.map (adj.counit.app b))) ≫ x := by
        intro x
        rw [← H.map_comp, adj.right_triangle_components]
        simp
      refine (e _).trans ?_
      erw [Category.assoc, n, ← Category.assoc, h])⟩⟩

/-- `Pro(G)` for a left adjoint `G ⊣ R`: `Hom(P, -) ↦ Hom(P, R -)`, unit `Hom(P, η)`. -/
def proExtensionOfAdjunction : G.ProExtension where
  functor := (ObjectProperty.lift IsProRepresentable
    ((IsProRepresentable (C := A)).ι ⋙ (Functor.whiskeringLeft B A (Type v)).obj R)
      fun P => isProRepresentable_comp adj P.2).op
  unit P := Functor.whiskerRight adj.unit P.unop.obj
  isLeftKanExtension P := isLeftKanExtension_comp adj P.unop.obj
  unit_naturality f :=
    NatTrans.ext (funext fun a => (f.unop.hom.naturality (adj.unit.app a)).symm)

/-- `Pro(ℚ[-]) : Pro(Set) ⥤ Pro(Vect_ℚ)`, `⸣lim Xᵢ⸣ ↦ ⸢lim ℚ[Xᵢ]⸣`, for the free vector space
functor, left adjoint to the forgetful functor: `Hom(P, -) ↦ Hom(P, forget -)`. -/
def freeRationalProExtension : (ModuleCat.free.{0} ℚ).ProExtension :=
  proExtensionOfAdjunction (ModuleCat.adj ℚ)

end RT.Witnesses.AlgebraicGeometry.Group.Action.HyperbolicRestriction

open CategoryTheory Limits Opposite

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Group.Action.HyperbolicRestriction

section Lift

variable {V W : Type*} [Category* V] [Category* W] [Preadditive V] [Preadditive W]
  {F : V ⥤ W} {G : W ⥤ V} [F.Additive] [G.Additive] {ι : Type*} (c : ComplexShape ι)

/-- An adjunction `F ⊣ G` of additive functors, applied termwise, is an adjunction between the
induced functors on homotopy categories. -/
def adjMapHomotopyCategory (adj : F ⊣ G) : F.mapHomotopyCategory c ⊣ G.mapHomotopyCategory c :=
  Adjunction.mkOfUnitCounit
  { unit :=
    { app K := (HomotopyCategory.quotient V c).map
        { f i := adj.unit.app (K.as.X i)
          comm' i j _ := (adj.unit.naturality (K.as.d i j)).symm }
      naturality := by
        rintro ⟨K⟩ ⟨L⟩ ⟨φ : K ⟶ L⟩
        change (HomotopyCategory.quotient V c).map φ ≫ (HomotopyCategory.quotient V c).map _ =
          (HomotopyCategory.quotient V c).map _ ≫ (HomotopyCategory.quotient V c).map _
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        ext i
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
        exact adj.unit.naturality (φ.f i) }
    counit :=
    { app K := (HomotopyCategory.quotient W c).map
        { f i := adj.counit.app (K.as.X i)
          comm' i j _ := (adj.counit.naturality (K.as.d i j)).symm }
      naturality := by
        rintro ⟨K⟩ ⟨L⟩ ⟨φ : K ⟶ L⟩
        change (HomotopyCategory.quotient W c).map _ ≫ (HomotopyCategory.quotient W c).map _ =
          (HomotopyCategory.quotient W c).map _ ≫ (HomotopyCategory.quotient W c).map φ
        rw [← Functor.map_comp, ← Functor.map_comp]
        congr 1
        ext i
        rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f]
        exact adj.counit.naturality (φ.f i) }
    left_triangle := by
      ext ⟨K⟩
      refine ((HomotopyCategory.quotient W c).map_comp _ _).symm.trans (congrArg _ ?_)
      ext i
      exact (congrArg (fun x => _ ≫ x) (Category.id_comp _)).trans
        (adj.left_triangle_components (K.X i))
    right_triangle := by
      ext ⟨K⟩
      refine ((HomotopyCategory.quotient V c).map_comp _ _).symm.trans (congrArg _ ?_)
      ext i
      exact (congrArg (fun x => _ ≫ x) (Category.id_comp _)).trans
        (adj.right_triangle_components (K.X i)) }

end Lift

section ClosedPoint

attribute [local instance] HasDerivedCategory.standard

/-- Sheaves of `ℚ`-vector spaces on a point. -/
abbrev Vq := ModuleCat.{0} ℚ

/-- The two-point discrete space `Y`, as a discrete category. -/
abbrev Y₂ := Discrete (Fin 2)

/-- Sheaves of `ℚ`-vector spaces on the discrete space `Y`: a vector space at each point. -/
abbrev ShY := Y₂ ⥤ Vq

/-- The point `y₀` of `Y`, the image of the closed immersion `i : pt ↪ Y`. -/
abbrev y₀ : Y₂ := ⟨0⟩

/-- `i^* = i^!`: the stalk at `y₀`. -/
abbrev iUp : ShY ⥤ Vq := (evaluation Y₂ Vq).obj y₀

/-- `i_* = i_!`: the skyscraper at `y₀`, the right adjoint of the stalk. -/
abbrev iLow : Vq ⥤ ShY := evaluationRightAdjoint Vq y₀

lemma isZero_sigma {ι : Type} [IsEmpty ι] (d : Vq) : IsZero (∐ fun _ : ι => d) := by
  rw [IsZero.iff_id_eq_zero]
  exact Sigma.hom_ext _ _ fun b => isEmptyElim b
lemma isZero_pi {ι : Type} [IsEmpty ι] (d : Vq) : IsZero (∏ᶜ fun _ : ι => d) := by
  rw [IsZero.iff_id_eq_zero]
  exact Pi.hom_ext _ _ fun b => isEmptyElim b
/-- The comparison of the two extensions by zero, `∐_{y₀ ⟶ t} d ⟶ ∏_{t ⟶ y₀} d`. -/
def extMap (d : Vq) (t : Y₂) :
    ((evaluationLeftAdjoint Vq y₀).obj d).obj t ⟶ ((evaluationRightAdjoint Vq y₀).obj d).obj t :=
  Sigma.desc fun _ => Pi.lift fun _ => 𝟙 d
lemma extMap_ι_π (d : Vq) (t : Y₂) (f : y₀ ⟶ t) (g : t ⟶ y₀) :
    Sigma.ι (fun _ : y₀ ⟶ t => d) f ≫ extMap d t ≫ Pi.π (fun _ : t ⟶ y₀ => d) g = 𝟙 d := by
  erw [Sigma.ι_desc_assoc, Pi.lift_π]
lemma extMap_ι_π_assoc (d : Vq) (t : Y₂) (f : y₀ ⟶ t) (g : t ⟶ y₀) {e : Vq} (h : d ⟶ e) :
    Sigma.ι (fun _ : y₀ ⟶ t => d) f ≫ extMap d t ≫ Pi.π (fun _ : t ⟶ y₀ => d) g ≫ h = h := by
  erw [Sigma.ι_desc_assoc, Pi.lift_π_assoc, Category.id_comp]
instance isIso_extMap (d : Vq) (t : Y₂) : IsIso (extMap d t) := by
  by_cases h : t = y₀
  · subst h
    refine ⟨⟨Pi.π (fun _ : y₀ ⟶ y₀ => d) (𝟙 _) ≫ Sigma.ι (fun _ : y₀ ⟶ y₀ => d) (𝟙 _), ?_, ?_⟩⟩
    · refine Sigma.hom_ext _ _ fun f => ?_
      rw [Subsingleton.elim f (𝟙 _)]
      erw [extMap_ι_π_assoc, Category.comp_id]
    · refine Pi.hom_ext _ _ fun g => ?_
      rw [Subsingleton.elim g (𝟙 _)]
      erw [Category.assoc, Category.assoc, extMap_ι_π, Category.comp_id]
  · have : IsEmpty (y₀ ⟶ t) := ⟨fun f => h (Discrete.ext f.down.down).symm⟩
    have : IsEmpty (t ⟶ y₀) := ⟨fun f => h (Discrete.ext f.down.down)⟩
    exact (isZero_sigma d).isIso (isZero_pi d) _
/-- `∐_{y₀ ⟶ t} d ≅ ∏_{t ⟶ y₀} d`, naturally in `t`. -/
def extIsoObj (d : Vq) : (evaluationLeftAdjoint Vq y₀).obj d ≅ iLow.obj d :=
  NatIso.ofComponents (fun t => asIso (extMap d t)) (by
    intro t t' φ
    refine Sigma.hom_ext _ _ fun f => Pi.hom_ext _ _ fun g => ?_
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    erw [Sigma.ι_desc_assoc, extMap_ι_π, Pi.lift_π, extMap_ι_π])

lemma extIsoObj_hom_app (d : Vq) (t : Y₂) : (extIsoObj d).hom.app t = extMap d t := rfl

/-- The two extensions by zero at `y₀` agree. -/
def extIso : evaluationLeftAdjoint Vq y₀ ≅ iLow :=
  NatIso.ofComponents extIsoObj (by
    intro d d' φ
    ext t : 2
    refine Sigma.hom_ext _ _ fun f => Pi.hom_ext _ _ fun g => ?_
    erw [NatTrans.comp_app, NatTrans.comp_app, extIsoObj_hom_app, extIsoObj_hom_app]
    erw [Category.assoc, Category.assoc, Category.assoc, Category.assoc]
    erw [Sigma.ι_desc_assoc, Category.assoc, extMap_ι_π, Pi.lift_π, extMap_ι_π_assoc,
      Category.comp_id])

/-- `i^* ⊣ i_*`. -/
def adjUp : iUp ⊣ iLow := evaluationAdjunctionLeft Vq y₀

/-- `i_! ⊣ i^!`: the skyscraper is also the left adjoint of the stalk. -/
def adjLow : iLow ⊣ iUp := (evaluationAdjunctionRight Vq y₀).ofNatIsoLeft extIso

instance : iLow.IsLeftAdjoint := ⟨_, ⟨adjLow⟩⟩
instance : iLow.IsRightAdjoint := ⟨_, ⟨adjUp⟩⟩
instance : iUp.IsLeftAdjoint := ⟨_, ⟨adjUp⟩⟩
instance : iUp.IsRightAdjoint := ⟨_, ⟨adjLow⟩⟩
instance : iLow.Additive := Functor.additive_of_preserves_binary_products _
instance : iUp.Additive := Functor.additive_of_preserves_binary_products _

/-- `D(pt)`, the derived category of `ℚ`-vector spaces. -/
abbrev Dpt := DerivedCategory Vq

/-- `D(Y)`, the derived category of sheaves of `ℚ`-vector spaces on `Y`. -/
abbrev DY := DerivedCategory ShY

/-- `i^* = i^!` on derived categories. -/
abbrev dUp : DY ⥤ Dpt := iUp.mapDerivedCategory

/-- `Ri_* = Ri_!` on derived categories. -/
abbrev dLow : Dpt ⥤ DY := iLow.mapDerivedCategory

instance : CatCommSq (iUp.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh
    DerivedCategory.Qh dUp := ⟨iUp.mapDerivedCategoryFactorsh.symm⟩

instance : CatCommSq (iLow.mapHomotopyCategory (ComplexShape.up ℤ)) DerivedCategory.Qh
    DerivedCategory.Qh dLow := ⟨iLow.mapDerivedCategoryFactorsh.symm⟩

/-- `i^* ⊣ Ri_*` on derived categories. -/
def dAdjUp : dUp ⊣ dLow :=
  (adjMapHomotopyCategory (ComplexShape.up ℤ) adjUp).localization DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ _) DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) dUp dLow

/-- `Ri_! ⊣ i^!` on derived categories. -/
def dAdjLow : dLow ⊣ dUp :=
  (adjMapHomotopyCategory (ComplexShape.up ℤ) adjLow).localization DerivedCategory.Qh
    (HomotopyCategory.quasiIso _ _) DerivedCategory.Qh (HomotopyCategory.quasiIso _ _) dLow dUp

/-- The derived categories of the spaces: `false ↦ D(pt)`, `true ↦ D(Y)`. -/
def Sp : Bool → Type 1
  | false => Dpt
  | true => DY

instance instCategorySp : ∀ b, Category.{1} (Sp b)
  | false => inferInstanceAs (Category Dpt)
  | true => inferInstanceAs (Category DY)

instance instPreadditiveSp : ∀ b, Preadditive (Sp b)
  | false => inferInstanceAs (Preadditive Dpt)
  | true => inferInstanceAs (Preadditive DY)

instance instHasZeroObjectSp : ∀ b, HasZeroObject (Sp b)
  | false => inferInstanceAs (HasZeroObject Dpt)
  | true => inferInstanceAs (HasZeroObject DY)

instance instHasShiftSp : ∀ b, HasShift (Sp b) ℤ
  | false => inferInstanceAs (HasShift Dpt ℤ)
  | true => inferInstanceAs (HasShift DY ℤ)

instance instShiftAdditiveSp : ∀ b (n : ℤ), (shiftFunctor (Sp b) n).Additive
  | false, n => inferInstanceAs (shiftFunctor Dpt n).Additive
  | true, n => inferInstanceAs (shiftFunctor DY n).Additive

instance instPretriangulatedSp : ∀ b, Pretriangulated (Sp b)
  | false => inferInstanceAs (Pretriangulated Dpt)
  | true => inferInstanceAs (Pretriangulated DY)

/-- `i^* = i^!` as a functor `D(Y) ⥤ D(pt)` between the categories of the spaces. -/
def dUpS : Sp true ⥤ Sp false := dUp

/-- `Ri_* = Ri_!` as a functor `D(pt) ⥤ D(Y)` between the categories of the spaces. -/
def dLowS : Sp false ⥤ Sp true := dLow

instance : dUpS.CommShift ℤ := inferInstanceAs (dUp.CommShift ℤ)
instance : dLowS.CommShift ℤ := inferInstanceAs (dLow.CommShift ℤ)
instance : dUpS.IsTriangulated := inferInstanceAs dUp.IsTriangulated
instance : dLowS.IsTriangulated := inferInstanceAs dLow.IsTriangulated

/-- `i^* ⊣ Ri_*` between the categories of the spaces. -/
def dAdjUpS : dUpS ⊣ dLowS := dAdjUp

/-- `Ri_! ⊣ i^!` between the categories of the spaces. -/
def dAdjLowS : dLowS ⊣ dUpS := dAdjLow

/-- The inverse images `f^* = f^!` along `X ≤ Y`: `i^*` along the arrow, `𝟭` on identities. -/
def pb : ∀ X Y : Bool, X ≤ Y → (Sp Y ⥤ Sp X)
  | false, false, _ => 𝟭 (Sp false)
  | true, true, _ => 𝟭 (Sp true)
  | false, true, _ => dUpS
  | true, false, h => absurd h (by decide)

/-- The direct images `Rf_* = Rf_!` along `X ≤ Y`: `Ri_*` along the arrow, `𝟭` on identities. -/
def pf : ∀ X Y : Bool, X ≤ Y → (Sp X ⥤ Sp Y)
  | false, false, _ => 𝟭 (Sp false)
  | true, true, _ => 𝟭 (Sp true)
  | false, true, _ => dLowS
  | true, false, h => absurd h (by decide)

/-- The shift-commutation of `pb`. -/
@[instance_reducible]
def pbCommShift : ∀ X Y h, (pb X Y h).CommShift ℤ
  | false, false, _ => inferInstanceAs ((𝟭 (Sp false)).CommShift ℤ)
  | true, true, _ => inferInstanceAs ((𝟭 (Sp true)).CommShift ℤ)
  | false, true, _ => inferInstanceAs (dUpS.CommShift ℤ)
  | true, false, h => absurd h (by decide)

/-- The shift-commutation of `pf`. -/
@[instance_reducible]
def pfCommShift : ∀ X Y h, (pf X Y h).CommShift ℤ
  | false, false, _ => inferInstanceAs ((𝟭 (Sp false)).CommShift ℤ)
  | true, true, _ => inferInstanceAs ((𝟭 (Sp true)).CommShift ℤ)
  | false, true, _ => inferInstanceAs (dLowS.CommShift ℤ)
  | true, false, h => absurd h (by decide)

lemma pbIsTriangulated : ∀ X Y h, letI := pbCommShift X Y h; (pb X Y h).IsTriangulated
  | false, false, _ => inferInstanceAs (𝟭 (Sp false)).IsTriangulated
  | true, true, _ => inferInstanceAs (𝟭 (Sp true)).IsTriangulated
  | false, true, _ => inferInstanceAs dUpS.IsTriangulated
  | true, false, h => absurd h (by decide)

lemma pfIsTriangulated : ∀ X Y h, letI := pfCommShift X Y h; (pf X Y h).IsTriangulated
  | false, false, _ => inferInstanceAs (𝟭 (Sp false)).IsTriangulated
  | true, true, _ => inferInstanceAs (𝟭 (Sp true)).IsTriangulated
  | false, true, _ => inferInstanceAs dLowS.IsTriangulated
  | true, false, h => absurd h (by decide)

/-- `f^* ⊣ Rf_*`. -/
def pbAdj : ∀ X Y h, pb X Y h ⊣ pf X Y h
  | false, false, _ => Adjunction.id
  | true, true, _ => Adjunction.id
  | false, true, _ => dAdjUpS
  | true, false, h => absurd h (by decide)

/-- `Rf_! ⊣ f^!`. -/
def pfAdj : ∀ X Y h, pf X Y h ⊣ pb X Y h
  | false, false, _ => Adjunction.id
  | true, true, _ => Adjunction.id
  | false, true, _ => dAdjLowS
  | true, false, h => absurd h (by decide)

/-- `pb X X ≅ 𝟭`. -/
def pbId : ∀ X, pb X X le_rfl ≅ 𝟭 (Sp X)
  | false => Iso.refl _
  | true => Iso.refl _

/-- `pb X Z ≅ pb Y Z ⋙ pb X Y` for `X ≤ Y ≤ Z`. -/
def pbComp : ∀ X Y Z : Bool, ∀ (h₁ : X ≤ Y) (h₂ : Y ≤ Z),
    pb X Z (h₁.trans h₂) ≅ pb Y Z h₂ ⋙ pb X Y h₁
  | false, false, false, _, _ => (Functor.leftUnitor _).symm
  | false, false, true, _, _ => (Functor.rightUnitor _).symm
  | false, true, true, _, _ => (Functor.leftUnitor _).symm
  | true, true, true, _, _ => (Functor.leftUnitor _).symm
  | false, true, false, _, h => absurd h (by decide)
  | true, false, _, h, _ => absurd h (by decide)
  | true, true, false, _, h => absurd h (by decide)

lemma pbComp_assoc {X Y Z W : Bool} (hf : X ≤ Y) (hg : Y ≤ Z) (hh : Z ≤ W) :
    (pbComp X Z W (hf.trans hg) hh).hom ≫
      Functor.whiskerLeft (pb Z W hh) (pbComp X Y Z hf hg).hom ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (pbComp Y Z W hg hh).inv (pb X Y hf) ≫
            (pbComp X Y W hf (hg.trans hh)).inv = 𝟙 _ := by
  cases X <;> cases Y <;> cases Z <;> cases W <;>
    first
    | exact absurd hf (by decide) | exact absurd hg (by decide) | exact absurd hh (by decide)
    | (ext K; simp [pbComp, pb])

lemma pbComp_id_left {X Y : Bool} (hf : X ≤ Y) :
    (pbComp X X Y le_rfl hf).hom ≫ Functor.whiskerLeft (pb X Y hf) (pbId X).hom ≫
      (Functor.rightUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [pbComp, pbId, pb])

lemma pbComp_id_right {X Y : Bool} (hf : X ≤ Y) :
    (pbComp X Y Y hf le_rfl).hom ≫ Functor.whiskerRight (pbId Y).hom (pb X Y hf) ≫
      (Functor.leftUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [pbComp, pbId, pb])

/-- The four functors of the closed immersion `i : pt ↪ Y = {y₀, y₁}` of finite discrete spaces,
on derived categories of sheaves of `ℚ`-vector spaces, over the category of spaces `Bool`
(`false ↦ pt`, `true ↦ Y`): `i^* = i^!` the stalk at `y₀`, `Ri_* = Ri_!` the skyscraper at `y₀`,
`i^* ⊣ Ri_*`, `Ri_! ⊣ i^!`, and forget-supports `Ri_! ⟶ Ri_*` the identity (`i` is proper). -/
def closedPointFormalism : CategoryTheory.Triangulated.FourFunctorFormalism Bool Sp where
  pushforward {X Y} f := pf X Y (leOfHom f)
  pushforwardProper {X Y} f := pf X Y (leOfHom f)
  pullback {X Y} f := pb X Y (leOfHom f)
  pullbackShriek {X Y} f := pb X Y (leOfHom f)
  commShift_pushforward {X Y} f := pfCommShift X Y (leOfHom f)
  commShift_pushforwardProper {X Y} f := pfCommShift X Y (leOfHom f)
  commShift_pullback {X Y} f := pbCommShift X Y (leOfHom f)
  commShift_pullbackShriek {X Y} f := pbCommShift X Y (leOfHom f)
  isTriangulated_pushforward {X Y} f := pfIsTriangulated X Y (leOfHom f)
  isTriangulated_pushforwardProper {X Y} f := pfIsTriangulated X Y (leOfHom f)
  isTriangulated_pullback {X Y} f := pbIsTriangulated X Y (leOfHom f)
  isTriangulated_pullbackShriek {X Y} f := pbIsTriangulated X Y (leOfHom f)
  adjPullback {X Y} f := pbAdj X Y (leOfHom f)
  adjShriek {X Y} f := pfAdj X Y (leOfHom f)
  pullbackId := pbId
  pullbackComp {X Y Z} f g := pbComp X Y Z (leOfHom f) (leOfHom g)
  pullback_assoc f g h :=
    (pbComp_assoc (leOfHom f) (leOfHom g) (leOfHom h)).trans (eqToHom_refl _ _).symm
  pullback_id_comp f := (pbComp_id_left (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullback_comp_id f := (pbComp_id_right (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriekId := pbId
  pullbackShriekComp {X Y Z} f g := pbComp X Y Z (leOfHom f) (leOfHom g)
  pullbackShriek_assoc f g h :=
    (pbComp_assoc (leOfHom f) (leOfHom g) (leOfHom h)).trans (eqToHom_refl _ _).symm
  pullbackShriek_id_comp f := (pbComp_id_left (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriek_comp_id f := (pbComp_id_right (leOfHom f)).trans (eqToHom_refl _ _).symm
  forgetSupports _ := 𝟙 _
  forgetSupports_id X := by
    cases X <;>
    · ext K
      rw [NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_apply_inv,
        conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
      simp [pf, pb, pbId, pbAdj, pfAdj]
  forgetSupports_comp {X Y Z} f g := by
    have hf := leOfHom f; have hg := leOfHom g
    cases X <;> cases Y <;> cases Z <;>
      first
      | exact absurd hf (by decide) | exact absurd hg (by decide)
      | (ext K
         rw [NatTrans.comp_app, NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom,
           conjugateIsoEquiv_apply_inv, conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
         simp [pf, pb, pbComp, pbAdj, pfAdj])

/-- A functor with a left adjoint on objects (`e : Hom(L d, c) ≃ Hom(d, ι c)`, natural in `c`)
has a pro-left adjoint: `Hom(d, ι -) ≅ Hom(L d, -)` is corepresentable. -/
theorem hasProLeftAdjoint_of_homEquiv {C D : Type*} [Category.{v} C] [Category.{v} D]
    (ι : C ⥤ D) (L : D → C) (e : ∀ d c, (L d ⟶ c) ≃ (d ⟶ ι.obj c))
    (he : ∀ d c c' (f : L d ⟶ c) (g : c ⟶ c'), e d c' (f ≫ g) = e d c f ≫ ι.map g) :
    ι.HasProLeftAdjoint := fun d =>
  ObjectProperty.prop_of_iso (IsIndObject (C := Cᵒᵖ))
    (Functor.isoWhiskerLeft _ (NatIso.ofComponents (F := coyoneda.obj (op (L d)))
      (G := ι ⋙ coyoneda.obj (op d)) (fun c => (e d c).toIso)
      (fun {c c'} g => by ext f; exact he d c c' f g)))
    (Pro.yoneda.obj (L d)).unop.property

/-- The full subcategory of all objects of `D(b)`. -/
abbrev AllSp (b : Bool) := ObjectProperty.FullSubcategory (fun _ : Sp b => True)

/-- The closed point `i : pt ↪ Y` of the category of spaces `Bool`. -/
abbrev pt₀ : (false : Bool) ⟶ true := homOfLE (by decide)

end ClosedPoint

end RT.Witnesses.AlgebraicGeometry.Group.Action.HyperbolicRestriction
