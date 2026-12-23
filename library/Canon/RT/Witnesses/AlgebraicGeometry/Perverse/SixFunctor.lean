import Canon.AlgebraicGeometry.Perverse.SixFunctor
import Canon.AlgebraicGeometry.Perverse.SixFunctor.Sanity
import Mathlib.Algebra.Homology.HomotopyCategory.Pretriangulated
import Mathlib.Algebra.Homology.Embedding.ExtendHomotopy
import Mathlib.Algebra.Homology.Opposite
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Linear.Yoneda
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.CategoryTheory.Adjunction.Evaluation
import Mathlib.CategoryTheory.Localization.Adjunction
import Mathlib.CategoryTheory.Abelian.FunctorCategory

open CategoryTheory Limits Opposite MonoidalCategory

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.SixFunctor

/-- The ring `ℚ × ℚ` of functions on the two-point scheme `Y`. -/
abbrev R := ℚ × ℚ

/-- The idempotent of the second point of `Y`. -/
abbrev e₂ : R := (0, 1)

/-- `D(pt × Y) = K(R)`, the homotopy category of `ℤ`-indexed cochain complexes of `R`-modules. -/
abbrev KR := HomotopyCategory (ModuleCat.{0} R) (ComplexShape.up ℤ)

/-- A complex is supported on the first point of `Y` if `e₂` kills each of its terms. -/
def Supp {ι : Type*} {c : ComplexShape ι} (K : HomologicalComplex (ModuleCat.{0} R) c) : Prop :=
  ∀ n (x : K.X n), e₂ • x = 0

/-- The subcategory `N ⊂ K(R)` of objects supported on the first point: those isomorphic to a
complex supported there. -/
def N : ObjectProperty KR := fun K =>
  ∃ L : CochainComplex (ModuleCat.{0} R) ℤ, Supp L ∧
    Nonempty (K ≅ (HomotopyCategory.quotient _ _).obj L)

/-- The dual `Hom_R(-, R)` on `R`-modules. -/
abbrev dualModule : (ModuleCat.{0} R)ᵒᵖ ⥤ ModuleCat.{0} R :=
  (linearYoneda R (ModuleCat.{0} R)).obj (ModuleCat.of R R)

/-- Degree negation `n ↦ -n`, embedding the shape of the dual complex into cochain complexes. -/
abbrev negEmb : (ComplexShape.up ℤ).symm.Embedding (ComplexShape.up ℤ) :=
  ComplexShape.Embedding.mk' _ _ (fun n => -n) neg_injective (by
    intro i j
    simp only [ComplexShape.symm_Rel, ComplexShape.up_Rel]
    omega)

/-- The dual complex `K ↦ Hom_R(K^{-•}, R)`, before passing to the homotopy category. -/
def dual₀ : (CochainComplex (ModuleCat.{0} R) ℤ)ᵒᵖ ⥤ KR :=
  HomologicalComplex.opFunctor _ _ ⋙ HomotopyCategory.quotient _ _ ⋙
    dualModule.mapHomotopyCategory _ ⋙ negEmb.extendHomotopyFunctor _

/-- The dual respects homotopies. -/
def dualityAux : KR ⥤ KRᵒᵖ :=
  CategoryTheory.Quotient.lift _ dual₀.rightOp (by
    rintro K L f g ⟨h⟩
    exact Quiver.Hom.unop_inj (congrArg
      (dualModule.mapHomotopyCategory _ ⋙ negEmb.extendHomotopyFunctor _).map
      (HomotopyCategory.eq_of_homotopy _ _ h.op)))

/-- The duality `𝔻 = Hom_R(-, R) : K(R)ᵒᵖ ⥤ K(R)`. -/
def duality : KRᵒᵖ ⥤ KR := dualityAux.leftOp

/-- The action of `R`-modules on `K(R)` by the termwise tensor product `M ⊗_R -`. -/
def act : ModuleCat.{0} R ⥤ KR ⥤ KR where
  obj M := (tensorLeft M).mapHomotopyCategory _
  map φ := NatTrans.mapHomotopyCategory ((tensoringLeft _).map φ) _
  map_id M := by
    rw [(tensoringLeft _).map_id]
    exact NatTrans.mapHomotopyCategory_id _ _
  map_comp φ ψ := by
    rw [(tensoringLeft _).map_comp]
    exact NatTrans.mapHomotopyCategory_comp _ _ _

lemma smul_eq_zero_of_isZero {P : ModuleCat.{0} R} (hP : IsZero P) (x : P) : e₂ • x = 0 :=
  have : Subsingleton P := ModuleCat.subsingleton_of_isZero hP
  Subsingleton.elim _ _

lemma supp_extend_X {ι : Type*} {c : ComplexShape ι}
    (K : HomologicalComplex (ModuleCat.{0} R) c) (hK : Supp K) (o : Option ι)
    (x : ↑(HomologicalComplex.extend.X (C := ModuleCat.{0} R) K o)) : e₂ • x = 0 := by
  cases o with
  | none => exact smul_eq_zero_of_isZero (HomologicalComplex.extend.isZero_X K rfl) x
  | some i => exact hK i x

lemma smul_dual_eq_zero {P : ModuleCat.{0} R} (hP : ∀ y : P, e₂ • y = 0)
    (f : P ⟶ ModuleCat.of R R) : e₂ • f = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun m => ?_)
  change e₂ • f.hom m = 0
  rw [← map_smul, hP, map_zero]

lemma supp_dual (L : CochainComplex (ModuleCat.{0} R) ℤ) (hL : Supp L) :
    Supp (((dualModule.mapHomologicalComplex _).obj
      ((HomologicalComplex.opFunctor _ _).obj (op L))).extend negEmb) :=
  fun n => supp_extend_X _ (fun i f => smul_dual_eq_zero (hL i) f) (negEmb.r n)

lemma smul_tensor_eq_zero {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P]
    (hP : ∀ y : P, e₂ • y = 0) (x : TensorProduct R M P) : e₂ • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact smul_zero _
  | tmul m y => rw [← TensorProduct.tmul_smul, hP, TensorProduct.tmul_zero]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

lemma duality_obj_quotient (L : CochainComplex (ModuleCat.{0} R) ℤ) :
    duality.obj (op ((HomotopyCategory.quotient _ _).obj L)) =
      (HomotopyCategory.quotient _ _).obj (((dualModule.mapHomologicalComplex _).obj
        ((HomologicalComplex.opFunctor _ _).obj (op L))).extend negEmb) := rfl

lemma supp_tensor (M : ModuleCat.{0} R) (L : CochainComplex (ModuleCat.{0} R) ℤ) (hL : Supp L) :
    Supp (((tensorLeft M).mapHomologicalComplex _).obj L) :=
  fun n x => smul_tensor_eq_zero (M := M) (hL n) x

/-- Gaitsgory's Property 0 (§2.12) for `S` a point and `Y = Spec (ℚ × ℚ)`, all four functors the
identity: the duality `Hom_R(-, R)` and the tensor action of `R`-modules preserve the
subcategory of complexes supported on the first point of `Y`. `N` is neither zero nor everything:
`N_T_P₁`, `not_isZero_T_P₁`, `not_N_T_R`. -/
theorem descendsToQuotient_point :
    (CategoryTheory.Triangulated.SixFunctorExample.const (Discrete PUnit.{1}) KR).DescendsToQuotient
      (fun _ => N) (fun _ => duality) (E := fun _ => ModuleCat.{0} R) (fun _ => act) where
  pullback _ _ h := h
  pullbackShriek _ _ h := h
  pushforward _ _ h := h
  pushforwardProper _ _ h := h
  duality _ K := by
    rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨_, supp_dual L hL,
      ⟨duality.mapIso i.op.symm ≪≫ eqToIso (duality_obj_quotient L)⟩⟩
  tensor _ M K := by
    rintro ⟨L, hL, ⟨i⟩⟩
    exact ⟨_, supp_tensor M L hL, ⟨(act.obj M).mapIso i⟩⟩

/-- The complex with `P` in every degree and zero differentials, `⊕ₙ P[n]`. -/
def T (P : ModuleCat.{0} R) : CochainComplex (ModuleCat.{0} R) ℤ where
  X _ := P
  d _ _ := 0

/-- The skyscraper `ℚ` at the first point of `Y`, as the `R`-module `R / (e₂)`. -/
abbrev P₁ : ModuleCat.{0} R := ModuleCat.of R (R ⧸ Submodule.span R {e₂})

lemma f_eq_zero_of_quotient_map_eq_zero {P P' : ModuleCat.{0} R} (φ : T P ⟶ T P')
    (hφ : (HomotopyCategory.quotient _ _).map φ = 0) (n : ℤ) : φ.f n = 0 := by
  have h := HomotopyCategory.homotopyOfEq φ 0 (by rw [hφ, Functor.map_zero])
  rw [h.comm n, dNext_eq _ (show (ComplexShape.up ℤ).Rel n (n + 1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (n - 1) n by simp)]
  simp only [T, zero_comp, comp_zero, HomologicalComplex.zero_f_apply]
  exact (add_zero _).trans (add_zero _)

lemma smul_id_eq_zero_of_N {K : KR} (hK : N K) : e₂ • 𝟙 K = 0 := by
  obtain ⟨L, hL, ⟨i⟩⟩ := hK
  have h0 : e₂ • 𝟙 L = 0 := by
    ext n x
    exact hL n x
  have h1 : e₂ • 𝟙 ((HomotopyCategory.quotient _ _).obj L) = 0 := by
    rw [← CategoryTheory.Functor.map_id, ← Functor.map_smul, h0, Functor.map_zero]
  calc e₂ • 𝟙 K = i.hom ≫ (e₂ • 𝟙 _) ≫ i.inv := by simp
    _ = 0 := by rw [h1, zero_comp, comp_zero]

/-- `⊕ₙ R[n]`, which has support on both points of `Y`, is not in `N`. -/
theorem not_N_T_R : ¬ N ((HomotopyCategory.quotient _ _).obj (T (ModuleCat.of R R))) := by
  intro hK
  have h := f_eq_zero_of_quotient_map_eq_zero (e₂ • 𝟙 (T (ModuleCat.of R R)))
    (by rw [Functor.map_smul, CategoryTheory.Functor.map_id]; exact smul_id_eq_zero_of_N hK) 0
  have h' := congrArg (fun g => g.hom (1 : R)) h
  change e₂ • (1 : R) = 0 at h'
  simp [Prod.ext_iff] at h'

lemma smul_quotient_eq_zero (x : R ⧸ Submodule.span R {e₂}) : e₂ • x = 0 := by
  induction x using Submodule.Quotient.induction_on with
  | H x =>
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton.2 ⟨x, by rw [smul_eq_mul, smul_eq_mul, mul_comm]⟩

lemma supp_T_P₁ : Supp (T P₁) := fun _ x => smul_quotient_eq_zero x

/-- `⊕ₙ P₁[n]` lies in `N`. -/
theorem N_T_P₁ : N ((HomotopyCategory.quotient _ _).obj (T P₁)) :=
  ⟨T P₁, supp_T_P₁, ⟨Iso.refl _⟩⟩

/-- `⊕ₙ P₁[n]` is not a zero object of `K(R)`: `N` is not the zero subcategory. -/
theorem not_isZero_T_P₁ : ¬ IsZero ((HomotopyCategory.quotient _ _).obj (T P₁)) := by
  intro hZ
  have h := f_eq_zero_of_quotient_map_eq_zero (𝟙 (T P₁))
    (by rw [CategoryTheory.Functor.map_id]; exact hZ.eq_of_src _ _) 0
  have h' := congrArg (fun g => g.hom (Submodule.Quotient.mk (1 : R))) h
  change Submodule.Quotient.mk (1 : R) = (0 : R ⧸ Submodule.span R {e₂}) at h'
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h'
  obtain ⟨r, hr⟩ := h'
  have := congrArg Prod.fst hr
  simp at this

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

/-- `Hom_R(P₁, -)` is additive. -/
instance : (ihom P₁).Additive where
  map_add {_ _ f g} := ModuleCat.hom_ext <| LinearMap.ext fun φ => by
    change φ ≫ (f + g) = φ ≫ f + φ ≫ g
    exact Preadditive.comp_add _ _ _ _ _ _

/-- `e₁ · - : P₁ = R / (e₂) ⟶ R`, the inclusion of the first point's functions. -/
def inclP₁ : P₁ ⟶ 𝟙_ (ModuleCat.{0} R) :=
  ModuleCat.ofHom (Submodule.liftQ _ (((1, 0) : R) • LinearMap.id) (by
    rw [Submodule.span_le]
    rintro _ rfl
    simp))

/-- `P₁ ⊗ - ⟶ 𝟭`, from `e₁ · - : P₁ ⟶ R`. -/
def counitP₁ : tensorLeft P₁ ⟶ 𝟭 (ModuleCat.{0} R) :=
  (tensoringLeft _).map inclP₁ ≫ (leftUnitorNatIso _).hom

/-- `P₁ ⊗ - ⟶ Hom_R(P₁, -)`: `P₁ ⊗ - ⟶ 𝟭 ⟶ Hom_R(P₁, -)`. -/
def forgetP₁ : tensorLeft P₁ ⟶ ihom P₁ :=
  counitP₁ ≫ conjugateEquiv Adjunction.id (ihom.adjunction P₁) counitP₁

/-- `P₁ ⊗_R -` on `K(R)`, termwise: restriction to the first point (`e₁ ⊗ -`). -/
abbrev tensP₁ : KR ⥤ KR := (tensorLeft P₁).mapHomotopyCategory _
/-- `Hom_R(P₁, -)` on `K(R)`, termwise. -/
abbrev homP₁ : KR ⥤ KR := (ihom P₁).mapHomotopyCategory _

/-- `P₁ ⊗_R - ⊣ Hom_R(P₁, -)` on `K(R)`. -/
def adjTH : tensP₁ ⊣ homP₁ := adjMapHomotopyCategory _ (ihom.adjunction P₁)

/-- `P₁ ⊗_R - ⟶ Hom_R(P₁, -)` on `K(R)`, termwise `forgetP₁`. -/
def forgetTH : tensP₁ ⟶ homP₁ := NatTrans.mapHomotopyCategory forgetP₁ _

section Along

variable (G G' : KR ⥤ KR)

/-- The functor attached to `X ≤ Y` in `Bool`: `G` on the arrow `false ⟶ true`, `𝟭` otherwise. -/
def along : Bool → Bool → (KR ⥤ KR)
  | false, true => G
  | false, false => 𝟭 KR
  | true, true => 𝟭 KR
  | true, false => 𝟭 KR

/-- The shift-commutation of `along G X Y`. -/
@[instance_reducible]
def alongCommShift [G.CommShift ℤ] : ∀ X Y, (along G X Y).CommShift ℤ
  | false, true => inferInstanceAs (G.CommShift ℤ)
  | false, false => inferInstanceAs ((𝟭 KR).CommShift ℤ)
  | true, true => inferInstanceAs ((𝟭 KR).CommShift ℤ)
  | true, false => inferInstanceAs ((𝟭 KR).CommShift ℤ)

/-- `along G X Y` is triangulated. -/
lemma alongIsTriangulated [G.CommShift ℤ] [G.IsTriangulated] :
    ∀ X Y, letI := alongCommShift G X Y; (along G X Y).IsTriangulated
  | false, true => inferInstanceAs G.IsTriangulated
  | false, false => inferInstanceAs (𝟭 KR).IsTriangulated
  | true, true => inferInstanceAs (𝟭 KR).IsTriangulated
  | true, false => inferInstanceAs (𝟭 KR).IsTriangulated

variable {G G'}

/-- `along G ⊣ along G'` from `G ⊣ G'`. -/
def alongAdj (adj : G ⊣ G') : ∀ X Y, along G X Y ⊣ along G' X Y
  | false, true => adj
  | false, false => Adjunction.id
  | true, true => Adjunction.id
  | true, false => Adjunction.id

/-- `along G ⟶ along G'` from `G ⟶ G'`. -/
def alongMap (α : G ⟶ G') : ∀ X Y, along G X Y ⟶ along G' X Y
  | false, true => α
  | false, false => 𝟙 _
  | true, true => 𝟙 _
  | true, false => 𝟙 _

variable (G)

/-- `along G X X ≅ 𝟭`. -/
def alongId : ∀ X, along G X X ≅ 𝟭 KR
  | false => Iso.refl _
  | true => Iso.refl _

/-- `along G X Z ≅ along G Y Z ⋙ along G X Y` for `X ≤ Y ≤ Z`. -/
def alongComp : ∀ X Y Z : Bool, X ≤ Y → Y ≤ Z → (along G X Z ≅ along G Y Z ⋙ along G X Y)
  | false, false, false, _, _ => (Functor.leftUnitor _).symm
  | false, false, true, _, _ => (Functor.rightUnitor _).symm
  | false, true, true, _, _ => (Functor.leftUnitor _).symm
  | true, true, true, _, _ => (Functor.leftUnitor _).symm
  | false, true, false, _, h => absurd h (by decide)
  | true, false, _, h, _ => absurd h (by decide)
  | true, true, false, _, h => absurd h (by decide)

/-- Associativity of `alongComp`. -/
lemma alongComp_assoc {X Y Z W : Bool} (hf : X ≤ Y) (hg : Y ≤ Z) (hh : Z ≤ W) :
    (alongComp G X Z W (hf.trans hg) hh).hom ≫
      Functor.whiskerLeft (along G Z W) (alongComp G X Y Z hf hg).hom ≫
        (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (alongComp G Y Z W hg hh).inv (along G X Y) ≫
            (alongComp G X Y W hf (hg.trans hh)).inv = 𝟙 _ := by
  cases X <;> cases Y <;> cases Z <;> cases W <;>
    first
    | exact absurd hf (by decide) | exact absurd hg (by decide) | exact absurd hh (by decide)
    | (ext K; simp [alongComp, along])

/-- Left unit law of `alongComp`. -/
lemma alongComp_id_left {X Y : Bool} (hf : X ≤ Y) :
    (alongComp G X X Y le_rfl hf).hom ≫ Functor.whiskerLeft (along G X Y) (alongId G X).hom ≫
      (Functor.rightUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [alongComp, alongId, along])

/-- Right unit law of `alongComp`. -/
lemma alongComp_id_right {X Y : Bool} (hf : X ≤ Y) :
    (alongComp G X Y Y hf le_rfl).hom ≫ Functor.whiskerRight (alongId G Y).hom (along G X Y) ≫
      (Functor.leftUnitor _).hom = 𝟙 _ := by
  cases X <;> cases Y <;>
    first | exact absurd hf (by decide) | (ext K; simp [alongComp, alongId, along])

end Along

/-- The four-functor formalism over `Bool` (one arrow `false ⟶ true`) on `K(R)`:
`f^* = Rf_! = P₁ ⊗_R -`, `Rf_* = f^! = Hom_R(P₁, -)` along the arrow, `𝟭` on identities. -/
def arrowFormalism :
    CategoryTheory.Triangulated.FourFunctorFormalism Bool (fun _ => KR) where
  pushforward {X Y} _ := along homP₁ X Y
  pushforwardProper {X Y} _ := along tensP₁ X Y
  pullback {X Y} _ := along tensP₁ X Y
  pullbackShriek {X Y} _ := along homP₁ X Y
  commShift_pushforward {X Y} _ := alongCommShift homP₁ X Y
  commShift_pushforwardProper {X Y} _ := alongCommShift tensP₁ X Y
  commShift_pullback {X Y} _ := alongCommShift tensP₁ X Y
  commShift_pullbackShriek {X Y} _ := alongCommShift homP₁ X Y
  isTriangulated_pushforward {X Y} _ := alongIsTriangulated homP₁ X Y
  isTriangulated_pushforwardProper {X Y} _ := alongIsTriangulated tensP₁ X Y
  isTriangulated_pullback {X Y} _ := alongIsTriangulated tensP₁ X Y
  isTriangulated_pullbackShriek {X Y} _ := alongIsTriangulated homP₁ X Y
  adjPullback {X Y} _ := alongAdj adjTH X Y
  adjShriek {X Y} _ := alongAdj adjTH X Y
  pullbackId := alongId tensP₁
  pullbackComp {X Y Z} f g := alongComp tensP₁ X Y Z (leOfHom f) (leOfHom g)
  pullback_assoc f g h :=
    (alongComp_assoc tensP₁ (leOfHom f) (leOfHom g) (leOfHom h)).trans (eqToHom_refl _ _).symm
  pullback_id_comp f := (alongComp_id_left tensP₁ (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullback_comp_id f := (alongComp_id_right tensP₁ (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriekId := alongId homP₁
  pullbackShriekComp {X Y Z} f g := alongComp homP₁ X Y Z (leOfHom f) (leOfHom g)
  pullbackShriek_assoc f g h :=
    (alongComp_assoc homP₁ (leOfHom f) (leOfHom g) (leOfHom h)).trans (eqToHom_refl _ _).symm
  pullbackShriek_id_comp f := (alongComp_id_left homP₁ (leOfHom f)).trans (eqToHom_refl _ _).symm
  pullbackShriek_comp_id f :=
    (alongComp_id_right homP₁ (leOfHom f)).trans (eqToHom_refl _ _).symm
  forgetSupports {X Y} _ := alongMap forgetTH X Y
  forgetSupports_id X := by
    cases X <;>
    · ext K
      rw [NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom, conjugateIsoEquiv_apply_inv,
        conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
      simp [alongMap, along, alongId, alongAdj]
  forgetSupports_comp {X Y Z} f g := by
    have hf := leOfHom f; have hg := leOfHom g
    cases X <;> cases Y <;> cases Z <;>
      first
      | exact absurd hf (by decide) | exact absurd hg (by decide)
      | (ext K
         rw [NatTrans.comp_app, NatTrans.comp_app, conjugateIsoEquiv_symm_apply_hom,
           conjugateIsoEquiv_apply_inv, conjugateEquiv_symm_apply_app, conjugateEquiv_apply_app]
         simp [alongMap, along, alongComp, alongAdj])

lemma smul_tensor_left_eq_zero {M P : Type} [AddCommGroup M] [Module R M] [AddCommGroup P]
    [Module R P] (hP : ∀ y : P, e₂ • y = 0) (x : TensorProduct R P M) : e₂ • x = 0 := by
  induction x using TensorProduct.induction_on with
  | zero => exact smul_zero _
  | tmul y m => rw [TensorProduct.smul_tmul', hP, TensorProduct.zero_tmul]
  | add x y hx hy => rw [smul_add, hx, hy, add_zero]

lemma smul_hom_P₁_eq_zero {M : ModuleCat.{0} R} (φ : P₁ ⟶ M) : e₂ • φ = 0 := by
  refine ModuleCat.hom_ext (LinearMap.ext fun p => ?_)
  change e₂ • φ.hom p = 0
  rw [← map_smul, smul_quotient_eq_zero, map_zero]

/-- `P₁ ⊗_R K` is supported on the first point, for every complex `K`. -/
lemma N_tensP₁ (K : KR) : N (tensP₁.obj K) :=
  ⟨_, fun n x => smul_tensor_left_eq_zero (M := K.as.X n) smul_quotient_eq_zero x, ⟨Iso.refl _⟩⟩

/-- `Hom_R(P₁, K)` is supported on the first point, for every complex `K`. -/
lemma N_homP₁ (K : KR) : N (homP₁.obj K) :=
  ⟨_, fun _ φ => smul_hom_P₁_eq_zero φ, ⟨Iso.refl _⟩⟩

/-- Gaitsgory's Property 0 (§2.12) for the category of spaces `Bool`, with one map
`false ⟶ true` acting on `D = K(R)`, `R = ℚ × ℚ`, by `f^* = Rf_! = P₁ ⊗_R -` and
`Rf_* = f^! = Hom_R(P₁, -)` (restriction to the first point of `Y = Spec R`): the four functors,
the duality `Hom_R(-, R)` and the tensor action of `R`-modules preserve the subcategory `N` of
complexes supported on the first point. -/
theorem descendsToQuotient :
    arrowFormalism.DescendsToQuotient (fun _ => N) (fun _ => duality)
      (E := fun _ => ModuleCat.{0} R) (fun _ => act) where
  pullback {X Y} _ K h := by
    cases X <;> cases Y
    exacts [h, N_tensP₁ K, h, h]
  pullbackShriek {X Y} _ K h := by
    cases X <;> cases Y
    exacts [h, N_homP₁ K, h, h]
  pushforward {X Y} _ K h := by
    cases X <;> cases Y
    exacts [h, N_homP₁ K, h, h]
  pushforwardProper {X Y} _ K h := by
    cases X <;> cases Y
    exacts [h, N_tensP₁ K, h, h]
  duality _ := descendsToQuotient_point.duality ⟨PUnit.unit⟩
  tensor _ := descendsToQuotient_point.tensor ⟨PUnit.unit⟩

/-- `N` is closed under isomorphisms. -/
lemma N_of_iso {K K' : KR} (e : K ≅ K') (h : N K') : N K := by
  obtain ⟨L, hL, ⟨i⟩⟩ := h
  exact ⟨L, hL, ⟨e ≪≫ i⟩⟩

/-- The map `false ⟶ true` of the category of spaces `Bool`. -/
abbrev arrow : (false : Bool) ⟶ true := homOfLE (by decide)

/-- `f^* = Rf_!` along the arrow is not the identity: it carries `⊕ₙ R[n]` into `N`. -/
theorem not_pullback_arrow_iso_id : ¬ Nonempty (arrowFormalism.pullback arrow ≅ 𝟭 KR) :=
  fun ⟨e⟩ => not_N_T_R (N_of_iso (e.app _).symm (N_tensP₁ _))

/-- `Rf_* = f^!` along the arrow is not the identity: it carries `⊕ₙ R[n]` into `N`. -/
theorem not_pushforward_arrow_iso_id : ¬ Nonempty (arrowFormalism.pushforward arrow ≅ 𝟭 KR) :=
  fun ⟨e⟩ => not_N_T_R (N_of_iso (e.app _).symm (N_homP₁ _))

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

/-- The perverse t-structure of a zero-dimensional space: the standard t-structure. -/
def tSp : ∀ b, CategoryTheory.Triangulated.TStructure (Sp b)
  | false => DerivedCategory.TStructure.t (C := Vq)
  | true => DerivedCategory.TStructure.t (C := ShY)


end ClosedPoint

end RT.Witnesses.AlgebraicGeometry.Perverse.SixFunctor
