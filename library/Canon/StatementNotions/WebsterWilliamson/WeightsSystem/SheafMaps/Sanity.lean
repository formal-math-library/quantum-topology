import Canon.AlgebraicGeometry.Sites.FlatCohomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.RestrictedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedHom.Comparison
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DerivedMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.HeartMaps
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.QuotientMaps

/-!
# Tests of the sheaves `Ext^j(K, L)`

* They are the cohomology sheaves of the complex `RHom(K, L)`, naturally in `K` and `L`.
* For sheaves `K` and `L`, the sheaf `Ext^0(K, L)` is the sheaf of the maps from `K` to `L`.
* For a sheaf `K`, the sheaves `Ext^j(K, L)` are the cohomology sheaves of `RHom(K, L)`, the right
  derived functor of this sheaf of maps.
* Distinguished triangles give exact sequences in both arguments, and shifts change the degree.
* The sheaves are zero in small degrees. In the first degree that is left, the maps between the
  restrictions form a sheaf.
* For the constant sheaf `K`, they are the cohomology sheaves of `L`, as functors of `L`.
* For the constant sheaf `K` with the values `R / r`, the sheaf `Ext^1(K, L)` is `L / r`.
* For sheaves `K` and `L`, they are the sheaves of the groups `Ext` of the restrictions.
* For the trivial topology, their sections over a terminal object are the groups `Ext`.
-/

namespace WebsterWilliamson.extSheaf.Sanity

open CategoryTheory DerivedCategory Limits MonoidalCategory Opposite Pretriangulated TensorProduct

variable {C : Type 1} [Category.{0} C] {J : GrothendieckTopology C} {R : Type} [CommRing R]

section Sheaves

variable [EssentiallySmall.{0} C] (K L : Sheaf J (ModuleCat.{0} R))

/-- The sections of the sheaf that belongs to a presheaf with gluing. -/
theorem bijective_toSheafify {P : Cᵒᵖ ⥤ ModuleCat.{0} R}
    (hP : Presieve.IsSheaf J (P ⋙ forget (ModuleCat.{0} R))) (X : C) :
    Function.Bijective ((toSheafify J P).app (op X)) := by
  have inj (Y : C) : Function.Injective ((toSheafify J P).app (op Y)) := fun s t h ↦
    (hP _ (Presheaf.equalizerSieve_mem J (toSheafify J P) s t h)).isSeparatedFor.ext
      fun _ _ hf ↦ hf
  refine ⟨inj X, fun s ↦ ?_⟩
  choose t ht using fun (Y : C) (g : Y ⟶ X) (hg : Presheaf.imageSieve (toSheafify J P) s g) ↦ hg
  have hx : Presieve.FamilyOfElements.Compatible (P := P ⋙ forget (ModuleCat.{0} R))
      (R := (Presheaf.imageSieve (toSheafify J P) s).arrows) t :=
    fun Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h ↦ inj Z ((map_app_map (toSheafify J P) (ht _ f₁ h₁) g₁).trans
      ((congrArg (fun k ↦ (sheafify J P).map k.op s) h).trans
        (map_app_map (toSheafify J P) (ht _ f₂ h₂) g₂).symm))
  obtain ⟨u, hu, -⟩ := hP _ (Presheaf.imageSieve_mem J (toSheafify J P) s) _ hx
  refine ⟨u, StatementNotions.WebsterWilliamson.section_ext ((presheafToSheaf J _).obj P)
    (Presheaf.imageSieve_mem J (toSheafify J P) s) fun Y g hg ↦ ?_⟩
  exact (ConcreteCategory.congr_hom ((toSheafify J P).naturality g.op) u).symm.trans
    ((congrArg ((toSheafify J P).app _) (hu g hg)).trans (ht _ g hg))

variable {K L} in
/-- The sections of the sheaf of maps, if the presheaf of maps is a sheaf. -/
theorem exists_mapsSheaf_equiv {D : Type*} [Category* D] [Preadditive D] [Linear R D]
    [LocallySmall.{0} D] {F : C ⥤ D ⥤ D} {N : D ⥤ Dᵒᵖ ⥤ Sheaf J (ModuleCat.{0} R)}
    (hN : N = mapsSheaf J R F) {K L : D} (h : Presieve.IsSheaf J
      (((mapsPresheaf R F).obj L).obj (op K) ⋙ forget (ModuleCat.{0} R))) :
    ∃ e : ∀ X : C, ((F.obj X).obj K ⟶ L) ≃ₗ[R] ((N.obj L).obj (op K)).obj.obj (op X),
      ∀ (X Y : C) (f : X ⟶ Y) x, e X ((F.map f).app K ≫ x) =
        ((N.obj L).obj (op K)).obj.map f.op (e Y x) := by
  subst hN
  let P := ((mapsPresheaf R F).obj L).obj (op K)
  exact ⟨fun X ↦ (mapsToEquiv R).trans (.ofBijective ((toSheafify J P).app (op X)).hom
    (bijective_toSheafify h X)), fun X Y f x ↦ (map_mapsSection R J F f x).symm⟩

theorem restrictedMapsEquiv_comp {X Y : C} (f : X ⟶ Y)
    (y : ((extendedRestriction J R).obj Y).obj K ⟶ L) :
    restrictedMapsEquiv X K L (((extendedRestriction J R).map f).app K ≫ y) =
      (presheafHom K.obj L.obj).map f.op (restrictedMapsEquiv Y K L y) :=
  NatTrans.ext (funext fun Z ↦ ModuleCat.hom_ext (LinearMap.ext fun s ↦
    restrictedApp_extendedRestriction_map_app f y Z.unop.hom s))

/-- The maps between the restrictions form a sheaf. -/
theorem isSheaf_mapsPresheaf : Presieve.IsSheaf J
    (((mapsPresheaf R (extendedRestriction J R)).obj L).obj (op K) ⋙ forget (ModuleCat.{0} R)) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).1 (Presheaf.IsSheaf.hom K.obj L.obj L.property)
  refine Presieve.isSheaf_of_nat_equiv (fun X ↦ ((mapsToEquiv R).symm.trans
    (restrictedMapsEquiv X K L)).symm.toEquiv) (fun {X Y} f x ↦ ?_) h
  obtain ⟨y, rfl⟩ := (restrictedMapsEquiv Y K L).surjective x
  have h₁ : ((mapsToEquiv R).symm.trans (restrictedMapsEquiv Y K L)).symm
      (restrictedMapsEquiv Y K L y) = mapsToEquiv R y :=
    congrArg (mapsToEquiv R) ((restrictedMapsEquiv Y K L).symm_apply_apply y)
  refine ((mapsToEquiv R).symm.trans (restrictedMapsEquiv X K L)).symm_apply_eq.2 ?_
  refine (restrictedMapsEquiv_comp K L f y).symm.trans (Eq.symm ?_)
  refine (congrArg (fun x ↦ ((mapsToEquiv R).symm.trans (restrictedMapsEquiv X K L))
    ((((mapsPresheaf R (extendedRestriction J R)).obj L).obj (op K)).map f.op x)) h₁).trans ?_
  refine (congrArg ((mapsToEquiv R).symm.trans (restrictedMapsEquiv X K L))
    (map_mapsToEquiv (((extendedRestriction J R).map f).app K) y)).trans ?_
  exact congrArg (restrictedMapsEquiv X K L) ((mapsToEquiv R).symm_apply_apply _)

variable [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

theorem nonempty_extSheaf_zero_iso :
    Nonempty (((extSheaf J R 0).obj (op ((Plus.singleFunctor _ 0).obj K))).obj
      ((Plus.singleFunctor _ 0).obj L) ≅
        ((mapsSheaf J R (extendedRestriction J R)).obj L).obj (op K)) :=
  ⟨((sheafMaps J R).mapIso
      ((shiftFunctorZero _ ℤ).app ((Plus.singleFunctor _ 0).obj L))).app _ ≪≫
    (mapsSheafSingle J (extendedRestriction J R) L).app (op K)⟩

/-- For sheaves `K` and `L`, the sheaf `Ext^0(K, L)` is the sheaf of maps: its sections over an
object are the maps between the restrictions of `K` and `L` to the object. -/
theorem exists_extSheaf_zero_equiv :
    ∃ e : ∀ X : C, (((extSheaf J R 0).obj (op ((Plus.singleFunctor _ 0).obj K))).obj
        ((Plus.singleFunctor _ 0).obj L)).obj.obj (op X) ≃ₗ[R]
          ((Over.forget X).op ⋙ K.obj ⟶ (Over.forget X).op ⋙ L.obj),
      ∀ (X Y : C) (f : X ⟶ Y) s, e X ((((extSheaf J R 0).obj (op ((Plus.singleFunctor _ 0).obj
        K))).obj ((Plus.singleFunctor _ 0).obj L)).obj.map f.op s) =
          (presheafHom K.obj L.obj).map f.op (e Y s) := by
  obtain ⟨φ⟩ := nonempty_extSheaf_zero_iso K L
  let P := ((mapsPresheaf R (extendedRestriction J R)).obj L).obj (op K)
  let t (X : C) := LinearEquiv.ofBijective ((toSheafify J P).app (op X)).hom
    (bijective_toSheafify (isSheaf_mapsPresheaf K L) X)
  let a (X : C) := ((sheafToPresheaf _ _ ⋙ (evaluation _ _).obj (op X)).mapIso φ).toLinearEquiv
  let b (X : C) := (a X).trans ((t X).symm.trans ((mapsToEquiv R).symm.trans
    (restrictedMapsEquiv X K L)))
  refine ⟨b, fun X Y f s ↦ ?_⟩
  obtain ⟨s, rfl⟩ := (a Y).symm.surjective s
  obtain ⟨s, rfl⟩ := (t Y).surjective s
  obtain ⟨y, rfl⟩ := (mapsToEquiv R).surjective s
  have h (Z : C) (z : ((extendedRestriction J R).obj Z).obj K ⟶ L) :
      b Z ((a Z).symm (t Z (mapsToEquiv R z))) = restrictedMapsEquiv Z K L z :=
    congrArg (restrictedMapsEquiv Z K L) ((mapsToEquiv R).symm_apply_eq.2
      ((t Z).symm_apply_eq.2 ((a Z).apply_symm_apply _)))
  refine Eq.trans ?_ (((h X _).trans (restrictedMapsEquiv_comp K L f y)).trans
    (congrArg ((presheafHom K.obj L.obj).map f.op) (h Y y).symm))
  refine congrArg _ (((ConcreteCategory.congr_hom (φ.inv.hom.naturality f.op)
    (t Y (mapsToEquiv R y))).symm).trans (congrArg (a X).symm ?_))
  exact (ConcreteCategory.congr_hom ((toSheafify J P).naturality f.op) (mapsToEquiv R y)).symm.trans
    (congrArg (t X) (map_mapsToEquiv (((extendedRestriction J R).map f).app K) y))

end Sheaves

section Complexes

variable [EssentiallySmall.{0} C]

variable (J R) in
/-- The sheaves `Ext^j(K, L)` are the cohomology sheaves of the complex `RHom(K, L)`, naturally in
`K` and `L`. -/
theorem nonempty_homology_derivedHom_iso [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
    (j : ℤ) : Nonempty (derivedHom J R ⋙ DerivedCategory.homologyFunctor _ j ≅
      Functor.uncurry.obj (extSheaf J R j)) :=
  (exists_derivedHom_homology_iso J R j).nonempty

instance : (J.W (A := ModuleCat.{0} R)).IsMonoidal :=
  GrothendieckTopology.W.transport_isMonoidal J _
    ((equivSmallModel.{0} C).inverse.inducedTopology J) (equivSmallModel.{0} C).inverse

/-- The linear combinations of the maps to `X`, in the restriction of the constant sheaf to `X`. -/
theorem exists_restriction_constant :
    ∃ w : ∀ X : C, yoneda.obj X ⋙ ModuleCat.free R ⟶ (((extendedRestriction J R).obj X).obj
        ((constantSheaf J (ModuleCat.{0} R)).obj (.of R R))).obj,
      (∀ X, J.W (w X)) ∧ ∀ {X Y : C} (a : X ⟶ Y),
        Functor.whiskerRight (yoneda.map a) (ModuleCat.free R) ≫ w Y =
          w X ≫ (((extendedRestriction J R).map a).app _).hom := by
  let P : C ⥤ Cᵒᵖ ⥤ ModuleCat.{0} R :=
    yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R)
  let t : 𝟙_ (Cᵒᵖ ⥤ ModuleCat.{0} R) ⟶
    ((constantSheaf J (ModuleCat.{0} R)).obj (.of R R)).obj := toSheafify J _
  have h (X : C) : J.W (P.obj X ◁ t) :=
    MorphismProperty.whiskerLeft_mem J.W _ _ (J.W_toSheafify _)
  refine ⟨fun X ↦ (ρ_ (P.obj X)).inv ≫ P.obj X ◁ t ≫ toSheafify J _, fun X ↦
    J.W.comp_mem _ _ (J.W.of_isIso _) (J.W.comp_mem _ _ (h X) (J.W_toSheafify _)),
      fun {X Y} a ↦ ?_⟩
  let K := ((constantSheaf J (ModuleCat.{0} R)).obj (.of R R)).obj
  have h : P.map a ≫ (ρ_ (P.obj Y)).inv ≫ P.obj Y ◁ t ≫ toSheafify J (P.obj Y ⊗ K) =
      ((ρ_ (P.obj X)).inv ≫ P.obj X ◁ t ≫ toSheafify J (P.obj X ⊗ K)) ≫
        sheafifyMap J (P.map a ▷ K) := by
    rw [Category.assoc, Category.assoc, ← toSheafify_naturality, whisker_exchange_assoc,
      rightUnitor_inv_naturality_assoc]
  exact h

variable [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))]

/-- For the constant sheaf `K`, the functor `Ext^j(K, L)` of `L` is the cohomology in degree `j`. -/
theorem nonempty_extSheaf_constant_iso (j : ℤ) :
    Nonempty ((extSheaf J R j).obj (op ((Plus.singleFunctor _ 0).obj
      ((constantSheaf J (ModuleCat.{0} R)).obj (.of R R)))) ≅ Plus.homologyFunctor _ j) := by
  obtain ⟨w, hw, h⟩ := exists_restriction_constant (J := J) (R := R)
  have hP {X Y : C} (a : X ⟶ Y) :
      (yoneda.obj Y ⋙ ModuleCat.free R).map a.op (ModuleCat.freeMk (𝟙 Y)) =
        (Functor.whiskerRight (yoneda.map a) (ModuleCat.free R)).app (op X)
          (ModuleCat.freeMk (𝟙 X)) := by
    simp
  obtain ⟨e⟩ := nonempty_mapsSheaf_represented_iso (J := J) (R := R) (E := extendedRestriction J R)
    (K := (constantSheaf J (ModuleCat.{0} R)).obj (.of R R)) (T := 𝟭 _)
    (e := fun X ↦ (w X).app (op X) (ModuleCat.freeMk (𝟙 X)))
    (fun X I ↦ ((((ModuleCat.adj R).whiskerRight Cᵒᵖ).homEquiv (yoneda.obj X) I.obj).trans
      yonedaEquiv).bijective.comp ((hw X I.obj I.property).comp
        (fullyFaithfulSheafToPresheaf J _).homEquiv.bijective)) (fun {X Y} a ↦
          congr($((w Y).naturality a.op) (ModuleCat.freeMk (𝟙 Y))).symm.trans
            ((congrArg ((w Y).app (op X)) (hP a)).trans
              congr(($(h a)).app (op X) (ModuleCat.freeMk (𝟙 X)))))
  exact nonempty_mapsSheaf_homology_iso (M := extSheaf J R) (fun _ ↦ rfl) e j

/-- A distinguished triangle gives exact sequences for a complex `L`. -/
theorem exact_extSheaf (L : Plus (Sheaf J (ModuleCat.{0} R))) (j : ℤ)
    {T : Triangle (Plus (Sheaf J (ModuleCat.{0} R)))} (hT : T ∈ distTriang _) :
    ∃ w, (ShortComplex.mk (((extSheaf J R j).map T.mor₂.op).app L)
      (((extSheaf J R j).map T.mor₁.op).app L) w).Exact :=
  ⟨_, exact_sheafMaps J R (L⟦j⟧) hT⟩

/-- A distinguished triangle gives exact sequences for a complex `K`. -/
instance isHomological_extSheaf_obj (K : Plus (Sheaf J (ModuleCat.{0} R))) (j : ℤ) :
    ((extSheaf J R j).obj (op K)).IsHomological :=
  isHomological_extSheaf R K j

/-- For a complex `K` in degrees at most `a` and a complex `L` in degrees at least `b`, the sheaf
`Ext^j(K, L)` is zero for `a + j < b`. -/
theorem extSheaf_eq_zero {K L : Plus (Sheaf J (ModuleCat.{0} R))} {a b j : ℤ} (hK : K.IsLE a)
    (hL : L.IsGE b) (h : a + j < b) {X : C}
    (s : (((extSheaf J R j).obj (op K)).obj L).obj.obj (op X)) : s = 0 :=
  have : (L⟦j⟧).IsGE (b - j) := Plus.TStructure.t.isGE_shift L b j (b - j) (by lia)
  sheafMaps_eq_zero_of_isLE J hK this (by lia) s

/-- For a complex `K` in degrees at most zero and a complex `L` in degrees at least `j`, the maps
from the restrictions of `K` to `L⟦j⟧` form a sheaf. It is the sheaf `Ext^j(K, L)`. -/
theorem exists_extSheaf_equiv {K L : Plus (Sheaf J (ModuleCat.{0} R))} {j : ℤ} (hK : K.IsLE 0)
    (hL : L.IsGE j) : ∃ e : ∀ X : C, (((derivedRestriction J R).obj X).obj K ⟶ L⟦j⟧) ≃ₗ[R]
        (((extSheaf J R j).obj (op K)).obj L).obj.obj (op X),
      ∀ (X Y : C) (f : X ⟶ Y) x, e X (((derivedRestriction J R).map f).app K ≫ x) =
        (((extSheaf J R j).obj (op K)).obj L).obj.map f.op (e Y x) := by
  obtain ⟨V, W, ⟨i⟩⟩ := exists_mapsPresheaf_iso (R := R) (E := extendedRestriction J R) hK
    (Plus.TStructure.t.isGE_shift L j j 0)
  exact exists_mapsSheaf_equiv (N := sheafMaps J R) (F := derivedRestriction J R) rfl
    (Presieve.isSheaf_iso J (Functor.isoWhiskerRight i.symm (forget _)) (isSheaf_mapsPresheaf V W))

/-- For a sheaf `K`, the functor `Ext^j(K, L)` of `L` is the cohomology in degree `j` of the right
derived functor of the functor `Ext^0(K, L)` of a sheaf `L`. -/
theorem nonempty_extSheaf_rightDerived_iso (K : Sheaf J (ModuleCat.{0} R)) (j : ℤ) :
    Nonempty ((extSheaf J R j).obj (op ((Plus.singleFunctor _ 0).obj K)) ≅
      (Plus.singleFunctor _ 0 ⋙ (extSheaf J R 0).obj
        (op ((Plus.singleFunctor _ 0).obj K))).rightDerivedFunctorPlus ⋙
          Plus.homologyFunctor _ j) :=
  nonempty_mapsSheaf_rightDerived_iso (M := extSheaf J R) (E := extendedRestriction J R)
    (fun _ ↦ rfl) K j

/-- The sheaves `Ext^j(K, L)` for a shift of `K`. -/
theorem nonempty_extSheaf_shift_iso (L : Plus (Sheaf J (ModuleCat.{0} R))) {a b j : ℤ}
    (h : b + a = j) : Nonempty ((shiftFunctor _ a).op ⋙ (extSheaf J R j).flip.obj L ≅
      (extSheaf J R b).flip.obj L) :=
  nonempty_mapsSheaf_source_iso (M := extSheaf J R) (E := extendedRestriction J R) (fun _ ↦ rfl) L h

/-- Let `r` be an element that is not a zero divisor. For the constant sheaf `K` with the values
`R / r` and a sheaf `L`, the sheaf `Ext^1(K, L)` is the cokernel of the multiplication by `r`. -/
theorem nonempty_extSheaf_quotient_iso {r : R} (hr : ∀ x, r * x = 0 → x = 0)
    (L : Sheaf J (ModuleCat.{0} R)) :
    Nonempty (((extSheaf J R 1).obj (op ((Plus.singleFunctor _ 0).obj
      ((constantSheaf J (ModuleCat.{0} R)).obj (.of R (R ⧸ Ideal.span {r})))))).obj
        ((Plus.singleFunctor _ 0).obj L) ≅ cokernel (r • 𝟙 L)) := by
  obtain ⟨e₀⟩ := nonempty_extSheaf_constant_iso (J := J) (R := R) 0
  obtain ⟨e₁⟩ := nonempty_extSheaf_constant_iso (J := J) (R := R) 1
  have hL := Plus.isZero_homology_of_isLE ((Plus.singleFunctor _ 0).obj L) 0 1 zero_lt_one
  exact nonempty_mapsSheaf_quotient_iso (M := extSheaf J R) (E := extendedRestriction J R)
    (fun _ ↦ rfl) (constantSheaf J _) hr (hL.of_iso (e₁.app _))
      (e₀.app ((Plus.singleFunctor _ 0).obj L) ≪≫ (singleFunctorCompHomologyFunctorIso _ 0).app L)

end Complexes

section Trivial

/-- The linear combinations of the maps to a terminal object. -/
noncomputable def freeTerminalIso {T : C} (hT : IsTerminal T) :
    yoneda.obj T ⋙ ModuleCat.free R ≅ 𝟙_ (Cᵒᵖ ⥤ ModuleCat.{0} R) :=
  Functor.isoWhiskerRight (NatIso.ofComponents fun Y ↦ (@Equiv.ofUnique (Y.unop ⟶ T) PUnit.{1}
    ⟨⟨hT.from _⟩, fun _ ↦ hT.hom_ext _ _⟩ _).toIso : yoneda.obj T ≅ (Functor.const _).obj PUnit)
      (ModuleCat.free R) ≪≫ NatIso.ofComponents fun _ ↦ (ModuleCat.FreeMonoidal.εIso R).symm

variable [EssentiallySmall.{0} C]

/-- The restriction to a terminal object. -/
noncomputable def restrictionTerminalIso {T : C} (hT : IsTerminal T) :
    (extendedRestriction J R).obj T ≅ 𝟭 _ :=
  Functor.isoWhiskerLeft (sheafToPresheaf J _) (Functor.isoWhiskerRight
    ((curriedTensor _).mapIso (freeTerminalIso hT) ≪≫ leftUnitorNatIso _) (presheafToSheaf J _)) ≪≫
      asIso (sheafificationAdjunction J _).counit

/-- Isomorphisms give an additive bijection between maps. -/
noncomputable def homAddEquiv {D : Type*} [Category* D] [Preadditive D] {X Y X' Y' : D} (α : X ≅ X')
    (β : Y ≅ Y') : (X ⟶ Y) ≃+ (X' ⟶ Y') :=
  AddEquiv.mk' (α.homCongr β) fun f g ↦ by simp

/-- The maps between shifts of objects in degree zero are the elements of the groups `Ext`. -/
noncomputable def mapsExtEquiv {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A]
    [HasExt.{0} A] (K L : A) (n : ℕ) : ((Plus.singleFunctor _ 0).obj K ⟶
      ((Plus.singleFunctor _ 0).obj L)⟦(n : ℤ)⟧) ≃+ Abelian.Ext K L n :=
  (AddEquiv.mk' (Functor.FullyFaithful.ofFullyFaithful Plus.ι).homEquiv
      fun _ _ ↦ Plus.ι.map_add).trans
    ((homAddEquiv ((Plus.singleFunctorιIso _ 0).app K) ((Plus.ι.commShiftIso (n : ℤ)).app _ ≪≫
      (shiftFunctor _ (n : ℤ)).mapIso ((Plus.singleFunctorιIso _ 0).app L))).trans
        Abelian.Ext.homAddEquiv.symm)

/-- For the trivial topology and sheaves `K` and `L`, the sections of `Ext^n(K, L)` over a terminal
object are the elements of the group `Ext`. -/
theorem nonempty_extSheaf_bot_equiv
    [HasDerivedCategory.{1} (Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{0} R))]
    [LocallySmall.{0} (Plus (Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{0} R)))]
    [HasExt.{0} (Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{0} R))] {T : C} (hT : IsTerminal T)
    (K L : Sheaf (⊥ : GrothendieckTopology C) (ModuleCat.{0} R)) (n : ℕ) :
    Nonempty ((((extSheaf ⊥ R n).obj (op ((Plus.singleFunctor _ 0).obj K))).obj
      ((Plus.singleFunctor _ 0).obj L)).obj.obj (op T) ≃+ Abelian.Ext K L n) := by
  let P := ((mapsPresheaf R (derivedRestriction ⊥ R)).obj
    (((Plus.singleFunctor _ 0).obj L)⟦(n : ℤ)⟧)).obj (op ((Plus.singleFunctor _ 0).obj K))
  have := isIso_toSheafify (⊥ : GrothendieckTopology C) (P := P) (Presheaf.isSheaf_bot _)
  let e₁ := (asIso ((toSheafify ⊥ P).app (op T))).toLinearEquiv
  let e₂ : (derivedRestriction ⊥ R).obj T ≅ 𝟭 (Plus (Sheaf ⊥ (ModuleCat.{0} R))) :=
    NatIso.mapDerivedPlus (restrictionTerminalIso hT) ≪≫ Functor.mapDerivedPlusId _
  exact ⟨e₁.symm.toAddEquiv.trans ((mapsToEquiv R).symm.toAddEquiv.trans
    ((homAddEquiv (e₂.app _) (.refl _)).trans (mapsExtEquiv K L n)))⟩

end Trivial

section Groups

variable {A : Type*} [Category* A] [Abelian A] [HasDerivedCategory A] [HasExt.{0} A]

theorem mapsExtEquiv_comp {K K' L : A} {n : ℕ} (f : K ⟶ K') (x : (Plus.singleFunctor _ 0).obj K' ⟶
      ((Plus.singleFunctor _ 0).obj L)⟦(n : ℤ)⟧) :
    mapsExtEquiv K L n ((Plus.singleFunctor _ 0).map f ≫ x) =
      (Abelian.Ext.mk₀ f).comp (mapsExtEquiv K' L n x) (zero_add n) := by
  have h (K : A) (x : (Plus.singleFunctor _ 0).obj K ⟶ ((Plus.singleFunctor _ 0).obj L)⟦(n : ℤ)⟧) :
      (mapsExtEquiv K L n x).hom = (Plus.singleFunctorιIso _ 0).inv.app K ≫ Plus.ι.map x ≫
        (Plus.ι.commShiftIso (n : ℤ)).hom.app _ ≫
          (shiftFunctor _ (n : ℤ)).map ((Plus.singleFunctorιIso _ 0).hom.app L) :=
    Abelian.Ext.homAddEquiv.apply_symm_apply _
  refine Abelian.Ext.ext ?_
  rw [Abelian.Ext.comp_hom, Abelian.Ext.mk₀_hom, ShiftedHom.mk₀_comp, h, h, Functor.map_comp]
  simp

variable [Linear R A] [LocallySmall.{0} (Plus A)]

/-- The maps to the shifts of an object in degree zero are the groups `Ext`. -/
noncomputable def mapsExtIso (L : A) (n : ℕ) :
    (Plus.singleFunctor A 0).op ⋙ (mapsTo R).obj (((Plus.singleFunctor A 0).obj L)⟦(n : ℤ)⟧) ⋙
      forget₂ (ModuleCat.{0} R) AddCommGrpCat ≅ (Abelian.extFunctor n).flip.obj L :=
  NatIso.ofComponents (fun K ↦ AddEquiv.toAddCommGrpIso
    ((mapsToEquiv R).symm.toAddEquiv.trans (mapsExtEquiv K.unop L n))) fun {K K'} f ↦ by
      ext x
      obtain ⟨x, rfl⟩ := (mapsToEquiv R).surjective x
      refine (congrArg (fun y ↦ mapsExtEquiv K'.unop L n ((mapsToEquiv R).symm y))
        (map_mapsToEquiv ((Plus.singleFunctor A 0).map f.unop) x)).trans ?_
      refine (congrArg _ ((mapsToEquiv R).symm_apply_apply _)).trans
        ((mapsExtEquiv_comp f.unop x).trans ?_)
      exact congrArg (fun y ↦ (Abelian.Ext.mk₀ f.unop).comp (mapsExtEquiv K.unop L n y)
        (zero_add n)) ((mapsToEquiv R).symm_apply_apply x).symm

variable [EssentiallySmall.{0} C]

instance : HasSheafify J AddCommGrpCat.{0} := hasSheafifyEssentiallySmallSite.{0} J _

instance : J.PreservesSheafification (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) where
  le P Q f hf := by
    have : J.WEqualsLocallyBijective AddCommGrpCat.{0} := .ofEssentiallySmall _
    let g := Functor.whiskerRight f (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})
    have : Presheaf.IsLocallyInjective J g :=
      ⟨fun {X} x y h ↦ hf.isLocallyInjective.equalizerSieve_mem (X := X) x y h⟩
    have : Presheaf.IsLocallySurjective J g :=
      ⟨fun {X} s ↦ hf.isLocallySurjective.imageSieve_mem (U := X) s⟩
    exact J.W_of_isLocallyBijective g

attribute [local instance] Sheaf.monoidalCategory

/-- The restrictions of a sheaf are tensor products of sheaves. -/
noncomputable def restrictionTensorIso (K : Sheaf J (ModuleCat.{0} R)) :
    (extendedRestriction J R).flip.obj K ≅ yoneda ⋙
      (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R) ⋙ presheafToSheaf J _ ⋙ tensorLeft K :=
  Functor.isoWhiskerLeft (yoneda ⋙ (Functor.whiskeringRight _ _ _).obj (ModuleCat.free R))
    (Functor.isoWhiskerRight (BraidedCategory.tensorLeftIsoTensorRight K.obj).symm
      (presheafToSheaf J _) ≪≫ (Functor.Monoidal.commTensorLeft (presheafToSheaf J _) K.obj).symm ≪≫
        Functor.isoWhiskerLeft (presheafToSheaf J _)
          ((curriedTensor _).mapIso (asIso ((sheafificationAdjunction J _).counit.app K))))

variable [HasDerivedCategory.{1} (Sheaf J (ModuleCat.{0} R))]
  [LocallySmall.{0} (Plus (Sheaf J (ModuleCat.{0} R)))] [HasExt.{0} (Sheaf J (ModuleCat.{0} R))]

/-- For sheaves `K` and `L`, the sheaf `Ext^n(K, L)` belongs to the presheaf of the groups `Ext`
from the restrictions of `K`, extended by zero, to `L`. -/
theorem nonempty_extSheaf_iso (K L : Sheaf J (ModuleCat.{0} R)) (n : ℕ) :
    Nonempty ((sheafCompose J (forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0})).obj
      (((extSheaf J R n).obj (op ((Plus.singleFunctor _ 0).obj K))).obj
        ((Plus.singleFunctor _ 0).obj L)) ≅ CategoryTheory.Sheaf.extSheaf J K L n) := by
  have h₁ : Nonempty (((extSheaf J R n).obj (op ((Plus.singleFunctor _ 0).obj K))).obj
      ((Plus.singleFunctor _ 0).obj L) ≅ (presheafToSheaf J _).obj
        (((extendedRestriction J R).flip.obj K ⋙ Plus.singleFunctor _ 0).op ⋙
          (mapsTo R).obj (((Plus.singleFunctor _ 0).obj L)⟦(n : ℤ)⟧))) :=
    ⟨(mapsSheafSingleIso _ K J).app _⟩
  obtain ⟨e₁⟩ := h₁
  exact ⟨(sheafCompose J _).mapIso e₁ ≪≫ ((sheafComposeNatIso J _ (sheafificationAdjunction J _)
    (sheafificationAdjunction J _)).app _).symm ≪≫ (presheafToSheaf J _).mapIso
      (Functor.isoWhiskerRight (Functor.isoWhiskerRight (Functor.opComp _ _) _) _ ≪≫
        Functor.associator _ _ _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (mapsExtIso L n) ≪≫
            Functor.isoWhiskerRight (NatIso.op (restrictionTensorIso K).symm) _)⟩

end Groups

end WebsterWilliamson.extSheaf.Sanity
