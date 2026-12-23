import Canon.CobordismLurie.AnyUniverse.Proofs.Assembly.Transport
import Canon.HigherCat.ArrowSpace
import Canon.Lemmas.HigherCat.HoPullbackPi

/-!
# Constructions on large targets which small pieces decide

A construction that assigns a space to every `Γ`-object in n-uple simplicial spaces of a universe
has *small support* when it takes inclusions of subdiagrams to monomorphisms and maps from small
simplicial sets to a value come from every subdiagram above some small one.  Levels, homotopy
coherent maps out of a small diagram, products over small sets, fibre products and homotopy fibre
products have small support.  A natural map between two such constructions is a weak equivalence
at a symmetric monoidal complete target of any universe as soon as it is one of Kan complexes at
the lifts of all small such targets, with duals if the large one has duals.

## Main definitions

* `StandardForms.AnySize.HasSmallSupport F`, `StandardForms.AnySize.KeepsKan F`
* `StandardForms.AnySize.levelOf m k`, `StandardForms.AnySize.coherentFrom P`,
  `StandardForms.AnySize.piConstruction F`: the constructions.

## Main results

* `StandardForms.AnySize.HasSmallSupport.isWeakEquivalence_app`: the reduction to small targets.
* `StandardForms.AnySize.HasSmallSupport.isWeakEquivalence_hoPullback_lift`: the same for the map
  of a square into the homotopy fibre product.
* `StandardForms.AnySize.HasSmallSupport.coherentFrom`, `StandardForms.AnySize.HasSmallSupport.pi`,
  `StandardForms.AnySize.HasSmallSupport.of_isPullback`,
  `StandardForms.AnySize.HasSmallSupport.hoPullback`: closure properties.
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat CobordismLurie
open CobordismLurie.AnyUniverse Limits

noncomputable section

namespace StandardForms.AnySize

variable {n : ℕ}

/-- A map of simplicial sets which is injective on simplices is a monomorphism. -/
theorem mono_of_injective {A B : SSet.{w}} (f : A ⟶ B)
    (h : ∀ m, Function.Injective (f.app m)) : Mono f :=
  have := fun m => (CategoryTheory.mono_iff_injective (f.app m)).2 (h m)
  NatTrans.mono_of_mono_app f

/-- The map of homotopy fibre products induced by monomorphisms is a monomorphism. -/
theorem mono_hoPullback_map {X Y Z X' Y' Z' : SSet.{w}} {f : X ⟶ Z} {g : Y ⟶ Z} {f' : X' ⟶ Z'}
    {g' : Y' ⟶ Z'} {α : X ⟶ X'} {β : Y ⟶ Y'} {γ : Z ⟶ Z'} [Mono α] [Mono β] [Mono γ]
    (hf : f ≫ γ = α ≫ f') (hg : g ≫ γ = β ≫ g') : Mono (hoPullback.map α β γ hf hg) := by
  refine ⟨fun {K} s t h => ?_⟩
  have h₁ := h =≫ hoPullback.fst _ _
  have h₂ := h =≫ hoPullback.snd _ _
  have h₃ := h =≫ hoPullback.path _ _
  rw [Category.assoc, Category.assoc, hoPullback.map_fst, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h₁
  rw [Category.assoc, Category.assoc, hoPullback.map_snd, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h₂
  rw [Category.assoc, Category.assoc, hoPullback.map_path, ← Category.assoc, ← Category.assoc,
    cancel_mono] at h₃
  exact hoPullback.hom_ext h₁ h₂ h₃

/-- **Small support**: a construction of spaces from `Γ`-objects which takes inclusions of
subdiagrams to monomorphisms and for which maps from small simplicial sets to a value come from
every subdiagram above some small one. -/
structure HasSmallSupport (F : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}) : Prop where
  /-- Inclusions of subdiagrams go to monomorphisms. -/
  mono : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n)
    (Y : SubDiagram (Functor.uncurry.obj C)), Mono (F.map Y.curriedIncl)
  /-- Maps from small simplicial sets come from every subdiagram above some small one. -/
  exists_support : ∀ (C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n) (K : SSet.{w}),
    (∀ m, Small.{0} (K.obj m)) → ∀ s : K ⟶ F.obj C,
      ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
        ∃ s' : K ⟶ F.obj Y.curried, s' ≫ F.map Y.curriedIncl = s

/-- A construction has Kan values on targets all whose levels are Kan complexes. -/
def KeepsKan (F : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}) : Prop :=
  ∀ C, HasKanLevels C → SSet.KanComplex (F.obj C)

/-- A level of the value at `⟨m⟩`, as a construction on `Γ`-objects. -/
def levelOf (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} :=
  (evaluation _ _).obj m ⋙ (evaluation _ _).obj k

/-- Homotopy coherent maps out of a diagram, as a construction on `Γ`-objects. -/
def coherentFrom (P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} where
  obj C := coherentNat P (Functor.uncurry.obj C)
  map i := coherentNat.postcomp P (Functor.uncurry.map i)
  map_id C := by
    rw [CategoryTheory.Functor.map_id]
    exact coherentNat.postcomp_id P _
  map_comp i j := by
    rw [Functor.map_comp]
    exact coherentNat.postcomp_comp P _ _

/-- Restriction of homotopy coherent maps along a map of diagrams, natural in the target. -/
def coherentFromPrecomp {P Q : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}} (t : P ⟶ Q) :
    coherentFrom Q ⟶ coherentFrom P where
  app C := coherentNat.precomp t (Functor.uncurry.obj C)
  naturality _ _ i := coherentNat.precomp_postcomp t (Functor.uncurry.map i)

/-- The product of a family of constructions. -/
def piConstruction {J : Type} (F : J → (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}) :
    (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w} where
  obj C := ∏ᶜ fun j => (F j).obj C
  map i := Limits.Pi.map fun j => (F j).map i

section Products

variable {J : Type} {F : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}
  {G H : J → (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}

/-- The natural map to a product of constructions given by natural maps to the factors. -/
def piConstruction.lift (η : ∀ j, F ⟶ G j) : F ⟶ piConstruction G where
  app C := Pi.lift fun j => (η j).app C
  naturality C C' i := Pi.hom_ext _ _ fun j => by
    refine (Category.assoc _ _ _).trans ((congrArg (F.map i ≫ ·) (Pi.lift_π _ j)).trans ?_)
    refine ((η j).naturality i).trans (Eq.symm ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Limits.Pi.map_π _ j)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (Pi.lift_π _ j))

/-- The product of a family of natural maps of constructions. -/
def piConstruction.map (η : ∀ j, G j ⟶ H j) : piConstruction G ⟶ piConstruction H where
  app C := Limits.Pi.map fun j => (η j).app C
  naturality C C' i := Pi.hom_ext _ _ fun j => by
    change (Limits.Pi.map (fun j => (G j).map i) ≫ Limits.Pi.map fun j => (η j).app C') ≫ _ =
      (Limits.Pi.map (fun j => (η j).app C) ≫ Limits.Pi.map fun j => (H j).map i) ≫ _
    simp

end Products

/-- The lift of a small target with Kan levels has Kan levels. -/
theorem hasKanLevels_liftGamma {Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n} (hZ : HasKanLevels Z) :
    HasKanLevels (liftGamma.{w} Z) := fun m K =>
  have := hZ m K
  CobordismGeneral.Localisation.kanComplex_ulift.{w} ((Z.obj m).obj K)

namespace KeepsKan

variable {F G H : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}

/-- The levels of a `Γ`-object with Kan levels are Kan complexes. -/
theorem levelOf (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) : KeepsKan (levelOf.{w} m k) :=
  fun _ hC => hC m k

/-- Homotopy coherent maps into Kan levels form a Kan complex. -/
theorem coherentFrom (P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}) :
    KeepsKan (coherentFrom P) :=
  fun _ hC => Bridge.kanComplex_coherentNat P fun d => hC d.1 d.2

/-- Products of constructions with Kan values have Kan values. -/
theorem pi {J : Type} {F : J → (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}
    (hF : ∀ j, KeepsKan (F j)) : KeepsKan (piConstruction F) := fun C hC =>
  have := fun j => hF j C hC
  kanComplex_pi fun j => (F j).obj C

/-- Homotopy fibre products of constructions with Kan values have Kan values. -/
theorem hoPullback (hF : KeepsKan F) (hG : KeepsKan G) (hH : KeepsKan H) (f : F ⟶ H) (g : G ⟶ H) :
    KeepsKan (hoPullbackFunctor f g) := fun C hC =>
  have := hF C hC
  have := hG C hC
  have := hH C hC
  kanComplex_hoPullback (f.app C) (g.app C)

end KeepsKan

namespace HasSmallSupport

variable {F G H P : (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}

open HomotopicalAlgebra SSet.modelCategoryQuillen in
/-- **Kan values are decided on small targets**: a construction with small support has a Kan value
at a symmetric monoidal complete target when it has Kan values at the lifts of the small ones. -/
theorem kanComplex_obj (hF : HasSmallSupport F) {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n}
    (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → SSet.KanComplex (F.obj (liftGamma.{w} Z))) :
    SSet.KanComplex (F.obj C) := by
  rw [SSet.KanComplex, isFibrant_iff, fibration_iff]
  intro X Y j hj
  simp only [J, MorphismProperty.iSup_iff] at hj
  obtain ⟨l, ⟨i⟩⟩ := hj
  refine ⟨fun {f g} _ => ?_⟩
  obtain ⟨T, hT, hs⟩ := hF.exists_support C _ (fun m => by
    have := CobordismGeneral.Localisation.small_stdSimplex_obj.{w} ⦋l + 1⦌ m
    infer_instance) f
  obtain ⟨Y, Z, e, hle, -, hZ, hd⟩ := exists_small_piece hC T hT
  obtain ⟨s, rfl⟩ := hs Y hle
  have := h Z hZ hd
  obtain ⟨σ, hσ⟩ := SSet.KanComplex.hornFilling (s ≫ F.map e.inv)
  refine ⟨⟨{ l := σ ≫ F.map (e.hom ≫ Y.curriedIncl)
             fac_left := ?_
             fac_right := by subsingleton }⟩⟩
  rw [← Category.assoc, ← hσ, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id_assoc]

/-- **Reduction to small targets**: a natural map between constructions with small support is a
weak equivalence at a symmetric monoidal complete target of any universe when it is one of Kan
complexes at the lift of every small such target, which may be taken to have duals if the large one
does. -/
theorem isWeakEquivalence_app (hF : HasSmallSupport F) (hG : HasSmallSupport G) (η : F ⟶ G)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → SSet.KanComplex (F.obj (liftGamma.{w} Z)) ∧
        SSet.KanComplex (G.obj (liftGamma.{w} Z)) ∧ IsWeakEquivalence (η.app (liftGamma.{w} Z))) :
    IsWeakEquivalence (η.app C) := by
  have := hF.kanComplex_obj hC fun Z hZ hd => (h Z hZ hd).1
  have := hG.kanComplex_obj hC fun Z hZ hd => (h Z hZ hd).2.1
  refine isWeakEquivalence_of_subDiagrams (X := Functor.uncurry.obj C) (η.app C)
    (fun _ => True)
    (fun Y _ => F.obj Y.curried) (fun Y _ => G.obj Y.curried) (fun Y _ => η.app Y.curried)
    (fun Y _ => F.map Y.curriedIncl) (fun Y _ => G.map Y.curriedIncl)
    (fun Y _ => η.naturality Y.curriedIncl) (fun Y _ m => ?_)
    (fun K hK s => ?_) (fun K hK s => ?_) fun T hT => ?_
  · have := hG.mono C Y
    exact (CategoryTheory.mono_iff_injective _).1
      (inferInstance : Mono ((G.map Y.curriedIncl).app m))
  · obtain ⟨T, hT, hY⟩ := hF.exists_support C K hK s
    exact ⟨T, hT, fun Y _ hle => hY Y hle⟩
  · obtain ⟨T, hT, hY⟩ := hG.exists_support C K hK s
    exact ⟨T, hT, fun Y _ hle => hY Y hle⟩
  · obtain ⟨Y, Z, e, hle, -, hZ, hd⟩ := exists_small_piece hC T hT
    obtain ⟨_, _, hη⟩ := h Z hZ hd
    refine ⟨Y, trivial, hle, kanComplex_of_isIso (F.map e.inv), kanComplex_of_isIso (G.map e.inv),
      ?_⟩
    refine IsWeakEquivalence.of_comp_left (isWeakEquivalence_of_isIso (F.map e.hom)) ?_
    rw [η.naturality]
    exact hη.comp (isWeakEquivalence_of_isIso _)

/-- The levels of a `Γ`-object have small support. -/
theorem levelOf (m : SegalGamma) (k : (Fin n → SimplexCategory)ᵒᵖ) :
    HasSmallSupport (levelOf.{w} m k) where
  mono _ Y := mono_of_injective _ (Y.curriedIncl_injective m k)
  exists_support _ _ hK s := exists_level_support hK m k s

/-- Homotopy coherent maps out of a small diagram have small support. -/
theorem coherentFrom {P : SegalGamma × (Fin n → SimplexCategory)ᵒᵖ ⥤ SSet.{w}}
    (hP : IsSmallDiagram P) : HasSmallSupport (coherentFrom P) where
  mono C Y := mono_of_injective _ fun m _ _ h => Subtype.ext (funext fun j => funext fun σ =>
    SSet.hom_ext fun m' => ConcreteCategory.hom_ext _ _ fun a => Y.curriedIncl_injective _ _ m'
      (congrArg (fun g => g.app m' a) (congrFun (congrFun (congrArg Subtype.val h) j) σ)))
  exists_support C K hK s := by
    obtain ⟨T, hT, h⟩ := exists_coherentNat_support hP hK s
    refine ⟨T, hT, fun Y hY => ?_⟩
    obtain ⟨s', hs'⟩ := h Y hY
    refine ⟨s' ≫ coherentNat.postcomp _ Y.uncurryCurriedIso.inv, ?_⟩
    show (s' ≫ _) ≫ coherentNat.postcomp _ (Functor.uncurry.map Y.curriedIncl) = s
    rw [Y.uncurry_map_curriedIncl, Category.assoc, ← coherentNat.postcomp_comp,
      Iso.inv_hom_id_assoc, hs']

/-- A product of constructions with small support over a small set has small support. -/
theorem pi {J : Type} {F : J → (SegalGamma ⥤ NUpleSimplicialSpace.{w} n) ⥤ SSet.{w}}
    (hF : ∀ j, HasSmallSupport (F j)) : HasSmallSupport (piConstruction F) where
  mono C Y := by
    have := fun j => (hF j).mono C Y
    exact inferInstanceAs (Mono (Limits.Pi.map fun j => (F j).map Y.curriedIncl))
  exists_support C K hK s := by
    choose T hT h using fun j => (hF j).exists_support C K hK (s ≫ Pi.π _ j)
    refine ⟨⨆ j, T j, isSmall_iSup hT, fun Y hY => ?_⟩
    choose s' hs' using fun j => h j Y ((le_iSup T j).trans hY)
    refine ⟨Pi.lift s', Pi.hom_ext _ _ fun j => (Category.assoc _ _ _).trans ?_⟩
    exact (congrArg (Pi.lift s' ≫ ·) (Limits.Pi.map_π _ j)).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (Pi.lift_π s' j)).trans (hs' j)))

/-- A fibre product of constructions with small support has small support. -/
theorem of_isPullback (hF : HasSmallSupport F) (hG : HasSmallSupport G) (hH : HasSmallSupport H)
    {fst : P ⟶ F} {snd : P ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (sq : ∀ C, IsPullback (fst.app C) (snd.app C) (f.app C) (g.app C)) : HasSmallSupport P where
  mono C Y := by
    have := hF.mono C Y
    have := hG.mono C Y
    refine ⟨fun s t h => (sq Y.curried).hom_ext ?_ ?_⟩
    · rw [← cancel_mono (F.map Y.curriedIncl), Category.assoc, Category.assoc, ← fst.naturality,
        reassoc_of% h]
    · rw [← cancel_mono (G.map Y.curriedIncl), Category.assoc, Category.assoc, ← snd.naturality,
        reassoc_of% h]
  exists_support C K hK s := by
    obtain ⟨T₁, hT₁, h₁⟩ := hF.exists_support C K hK (s ≫ fst.app C)
    obtain ⟨T₂, hT₂, h₂⟩ := hG.exists_support C K hK (s ≫ snd.app C)
    refine ⟨T₁ ⊔ T₂, hT₁.sup hT₂, fun Y hY => ?_⟩
    obtain ⟨a, ha⟩ := h₁ Y (le_sup_left.trans hY)
    obtain ⟨b, hb⟩ := h₂ Y (le_sup_right.trans hY)
    have := hH.mono C Y
    have w : a ≫ f.app Y.curried = b ≫ g.app Y.curried := by
      rw [← cancel_mono (H.map Y.curriedIncl), Category.assoc, Category.assoc, ← f.naturality,
        ← g.naturality, reassoc_of% ha, reassoc_of% hb, (sq C).w]
    refine ⟨(sq Y.curried).lift a b w, (sq C).hom_ext ?_ ?_⟩
    · rw [Category.assoc, fst.naturality, (sq Y.curried).lift_fst_assoc, ha]
    · rw [Category.assoc, snd.naturality, (sq Y.curried).lift_snd_assoc, hb]

/-- Families of paths in a construction with small support have small support. -/
theorem exists_path_support (hH : HasSmallSupport H)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} {K : SSet.{w}} (hK : ∀ m, Small.{0} (K.obj m))
    (p : K ⟶ pathSpace (H.obj C)) :
    ∃ T : SubDiagram (Functor.uncurry.obj C), T.IsSmall ∧ ∀ Y, T ≤ Y →
      ∃ p' : K ⟶ pathSpace (H.obj Y.curried), p' ≫ (ihom Δ[1]).map (H.map Y.curriedIncl) = p := by
  obtain ⟨T, hT, h⟩ := hH.exists_support C (Δ[1] ⊗ K) (fun m => by
    have := hK m
    have := CobordismGeneral.Localisation.small_stdSimplex_obj.{w} ⦋1⦌ m
    exact inferInstanceAs (Small.{0} ((Δ[1] : SSet.{w}).obj m × K.obj m)))
    (MonoidalClosed.uncurry p)
  refine ⟨T, hT, fun Y hY => ?_⟩
  obtain ⟨q, hq⟩ := h Y hY
  exact ⟨MonoidalClosed.curry q, by
    rw [← MonoidalClosed.curry_natural_right, hq, MonoidalClosed.curry_uncurry]⟩

/-- A homotopy fibre product of constructions with small support has small support. -/
theorem hoPullback (hF : HasSmallSupport F) (hG : HasSmallSupport G) (hH : HasSmallSupport H)
    (f : F ⟶ H) (g : G ⟶ H) : HasSmallSupport (hoPullbackFunctor f g) where
  mono C Y := by
    have := hF.mono C Y
    have := hG.mono C Y
    have := hH.mono C Y
    exact mono_hoPullback_map (f.naturality _).symm (g.naturality _).symm
  exists_support C K hK := fun (s : K ⟶ HigherCat.hoPullback (f.app C) (g.app C)) => by
    obtain ⟨T₁, hT₁, h₁⟩ := hF.exists_support C K hK (s ≫ hoPullback.fst _ _)
    obtain ⟨T₂, hT₂, h₂⟩ := hG.exists_support C K hK (s ≫ hoPullback.snd _ _)
    obtain ⟨T₃, hT₃, h₃⟩ := hH.exists_path_support hK (s ≫ hoPullback.path _ _)
    refine ⟨T₁ ⊔ T₂ ⊔ T₃, (hT₁.sup hT₂).sup hT₃, fun Y hY => ?_⟩
    obtain ⟨a, ha⟩ := h₁ Y ((le_sup_left.trans le_sup_left).trans hY)
    obtain ⟨b, hb⟩ := h₂ Y ((le_sup_right.trans le_sup_left).trans hY)
    obtain ⟨p, hp⟩ := h₃ Y (le_sup_right.trans hY)
    have := hH.mono C Y
    have h₀ : a ≫ f.app Y.curried = p ≫ pathSpace.ev _ 0 := by
      rw [← cancel_mono (H.map Y.curriedIncl), Category.assoc, Category.assoc, ← pathSpace.map_ev,
        ← f.naturality, reassoc_of% ha, reassoc_of% hp, hoPullback.condition₀]
    have h₁ : b ≫ g.app Y.curried = p ≫ pathSpace.ev _ 1 := by
      rw [← cancel_mono (H.map Y.curriedIncl), Category.assoc, Category.assoc, ← pathSpace.map_ev,
        ← g.naturality, reassoc_of% hb, reassoc_of% hp, hoPullback.condition₁]
    refine ⟨hoPullback.mk a b p h₀ h₁, ?_⟩
    show hoPullback.mk a b p h₀ h₁ ≫ hoPullback.map (F.map Y.curriedIncl) (G.map Y.curriedIncl)
      (H.map Y.curriedIncl) (f.naturality _).symm (g.naturality _).symm = s
    refine hoPullback.hom_ext ?_ ?_ ?_
    · rw [Category.assoc, hoPullback.map_fst, hoPullback.mk_fst_assoc, ha]
    · rw [Category.assoc, hoPullback.map_snd, hoPullback.mk_snd_assoc, hb]
    · rw [Category.assoc, hoPullback.map_path, hoPullback.mk_path_assoc, hp]

/-- **Homotopy fibre products are decided on small targets**: for a commuting square of
constructions with small support and Kan values, the map into the homotopy fibre product is a weak
equivalence at a symmetric monoidal complete target when it is one at the lift of every small such
target, which may be taken to have duals if the large one does. -/
theorem isWeakEquivalence_hoPullback_lift (hP : HasSmallSupport P) (hF : HasSmallSupport F)
    (hG : HasSmallSupport G) (hH : HasSmallSupport H) (kP : KeepsKan P) (kF : KeepsKan F)
    (kG : KeepsKan G) (kH : KeepsKan H) {a : P ⟶ F} {b : P ⟶ G} {f : F ⟶ H} {g : G ⟶ H}
    (e : ∀ C, a.app C ≫ f.app C = b.app C ≫ g.app C)
    {C : SegalGamma ⥤ NUpleSimplicialSpace.{w} n} (hC : IsSymmetricMonoidalComplete C)
    (h : ∀ Z : SegalGamma ⥤ NUpleSimplicialSpace.{0} n, IsSymmetricMonoidalComplete Z →
      (HasDuals C → HasDuals Z) → IsWeakEquivalence (hoPullback.lift (e (liftGamma.{w} Z)))) :
    IsWeakEquivalence (hoPullback.lift (e C)) := by
  have e' : a ≫ f = b ≫ g := NatTrans.ext (funext e)
  refine hP.isWeakEquivalence_app (hF.hoPullback hG hH f g) (hoPullbackFunctor.lift e') hC
    fun Z hZ hd => ?_
  have hK := hasKanLevels_liftGamma.{w} (hasKanLevels_of_complete hZ)
  exact ⟨kP _ hK, kF.hoPullback kG kH f g _ hK, h Z hZ hd⟩

end HasSmallSupport

end StandardForms.AnySize
