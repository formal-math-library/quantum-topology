import Canon.CobordismLurie.AnyUniverse.Proofs.Small.Adjoints
import Canon.Lemmas.CobordismLow.DimensionOne.BarArrows
import Canon.StandardForms.AnySize.Proofs.OnFamilies

/-!
# Adjunctions with fixed ends descend to small subdiagrams

The full sub-(∞,2)-categories on all families of objects form a construction with countable support.
So adjunctions in the full sub-(∞,2)-category on two objects descend to subdiagrams onto which
countable diagrams retract.

## Main results

* `StandardForms.AnySize.isCountablySupportedSpace_onFamilies`
* `StandardForms.AnySize.isAdjointPair_of_incl`: adjunctions with fixed ends descend.
-/

universe w

open CategoryTheory Simplicial Opposite HigherCat CobordismLurie.AnyUniverse
open HigherCat.NUpleSimplicialSpace (objMap)

noncomputable section

namespace StandardForms.AnySize

variable {D : Type} [SmallCategory D]

/-- A countable power of a construction with countable support has countable support. -/
theorem _root_.CobordismLurie.AnyUniverse.IsCountablySupported.power {κ : Type*} [Countable κ]
    {F G : (D ⥤ SSet.{w}) ⥤ Type w} (hF : IsCountablySupported F) (π : κ → (G ⟶ F))
    (hπ : ∀ X, Function.Bijective fun (a : G.obj X) k => (π k).app X a) :
    IsCountablySupported G where
  exists_preimage X a := by
    choose W f b hW hb using fun k => hF.exists_preimage X ((π k).app X a)
    obtain ⟨S, g, hS, hg⟩ := exists_common_cover hW f
    obtain ⟨c, hc⟩ := (hπ S.diagram).2 fun k => F.map (g k) (b k)
    refine ⟨S.diagram, S.incl, c, hS, (hπ X).1 (funext fun k => ?_)⟩
    have h := congrFun hc k
    dsimp only at h ⊢
    rw [NatTrans.naturality_apply, h, ← Functor.map_comp_apply, hg, hb]
  exists_map_eq {W X} f hW a b h := by
    obtain ⟨W', g, f', hW', hg, h'⟩ := IsCountablySupported.exists_map_eq_forall (fun _ : κ => hF) f
      hW (fun k => (π k).app W a) (fun k => (π k).app W b) fun k => by
        rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply, h]
    refine ⟨W', g, f', hW', hg, (hπ W').1 (funext fun k => ?_)⟩
    have h := h' k
    rwa [← NatTrans.naturality_apply, ← NatTrans.naturality_apply] at h

variable {Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} 2} {ι : Type w} [Countable ι]

/-- Families of objects, as a construction. -/
abbrev families (Φ : (D ⥤ SSet.{w}) ⥤ NUpleSimplicialSpace.{w} 2) (ι : Type w) :
    (D ⥤ SSet.{w}) ⥤ Type w where
  obj X := ι → (Φ.obj X).Obj
  map f := ↾fun x i => objMap (Φ.map f) (x i)

/-- Powers of constructions with countable support have countable support. -/
theorem isCountablySupportedSpace_vertexPower {F : (D ⥤ SSet.{w}) ⥤ SSet.{w}}
    (hF : IsCountablySupportedSpace F) (a : SimplexCategoryᵒᵖ) :
    IsCountablySupportedSpace (F ⋙ vertexPower.obj a) := fun m =>
  (hF m).power (fun v => { app := fun _ => ↾fun x => x v }) fun _ => Function.bijective_id

/-- The families of objects with one of their indices, as a construction. -/
def indexedFamilies (ι : Type w) : NUpleSimplicialSpace.{w} 2 ⥤ Type w where
  obj X := ι × (ι → X.Obj)
  map f := ↾imageFamily f

/-- The members of the families of objects, naturally. -/
def allLabelPoints (ι : Type w) :
    indexedFamilies ι ⋙ SimplicialObject.const (Type w) ⋙ Functor.const _ ⟶
      familyCopies ι ⋙ splitFirst 1 ⋙
        (evaluation SimplexCategoryᵒᵖ (NUpleSimplicialSpace.{w} 1)).obj (op ⦋0⦌) where
  app X := labelPoints ((familyCopies ι).obj X) (allFamilies X)
  naturality _ _ h := (labelPoints_comp ((familyCopies ι).map h) (imageFamily h)
    (objMap_familyCopies h)).symm

variable (hΦ : HasSupportedLevels Φ)
include hΦ

/-- Countable families of objects have countable support. -/
theorem isCountablySupported_families : IsCountablySupported (families Φ ι) :=
  (hΦ (op (zeroIndex 2)) (op ⦋0⦌)).power (fun i => { app := fun _ => ↾fun x => x i })
    fun _ => Function.bijective_id

/-- The copies for all families have countable support. -/
theorem hasSupportedLevels_familyCopies : HasSupportedLevels (Φ ⋙ familyCopies ι) := fun K m =>
  (((hΦ K m).prod (isCountablySupported_families (ι := ι) hΦ)).of_natIso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl))

/-- The full sub-(∞,2)-categories on all families of objects have countable support at every
level. -/
theorem isCountablySupportedSpace_onFamilies (a b : SimplexCategoryᵒᵖ) :
    IsCountablySupportedSpace
      (((Φ ⋙ onFamilies ι) ⋙ (evaluation _ _).obj a) ⋙ (evaluation _ _).obj b) := by
  have hP : HasSupportedLevels (Φ ⋙ familyCopies ι) := hasSupportedLevels_familyCopies hΦ
  have hL : IsCountablySupported (Φ ⋙ indexedFamilies ι) :=
    ((IsCountablySupported.const ι).prod (isCountablySupported_families (ι := ι) hΦ)).of_natIso
      (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)
  let E := (evaluation _ (NUpleSimplicialSpace.{w} 1)).obj a ⋙
    (evaluation _ SSet.{w}).obj (op fun _ => b.unop)
  let f := Functor.whiskerRight
    (Functor.whiskerLeft ((Φ ⋙ familyCopies ι) ⋙ splitFirst 1) (vertexMaps 1)) E
  let g := Functor.whiskerRight (Functor.whiskerLeft Φ (allLabelPoints ι)) (vertexPowers 1 ⋙ E)
  exact fun m => (IsCountablySupportedSpace.hoPullback f g (hP _)
    (isCountablySupportedSpace_vertexPower (F := (Φ ⋙ indexedFamilies ι) ⋙
      SimplicialObject.const (Type w)) (fun _ => hL) a)
    (isCountablySupportedSpace_vertexPower
      (hP (op ((consFunctor 1).obj (⦋0⦌, fun _ => b.unop)))) a) m).of_natIso
    (NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl)

section Levels

omit hΦ

/-- Bisimplicial spaces as 2-uple simplicial spaces, functorially. -/
def ofLevels : SimplicialObject (SimplicialObject SSet.{w}) ⥤ NUpleSimplicialSpace.{w} 2 :=
  Functor.uncurry ⋙ (Functor.whiskeringLeft _ _ _).obj
    ((pairIndexFunctor (0 : Fin 2) 1).op ⋙ (prodOpEquiv SimplexCategory).functor)

/-- The cells of a bisimplicial space read as a 2-uple simplicial space are its levels. -/
def cellsOfLevels (Y : SimplicialObject (SimplicialObject SSet.{w})) :
    (ofLevels.obj Y).cells 1 ≅ Y :=
  NatIso.ofComponents (fun a => NatIso.ofComponents (fun b => Iso.refl _) (by
    intro b b' θ
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (· ≫ _) ?_).trans (Category.id_comp _)
    exact congrArg (fun t => t.app b) (Y.map_id a))) (by
    intro a a' θ
    refine NatTrans.ext (funext fun b => ?_)
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    refine (congrArg (_ ≫ ·) ?_).trans (Category.comp_id _)
    exact (Y.obj a').map_id b)

end Levels

open HigherCat.AdmitsAdjoints in
/-- **Adjunctions with fixed ends descend** to subdiagrams onto which countable diagrams retract. -/
theorem isAdjointPair_of_incl {X : D ⥤ SSet.{w}} {Y : SubDiagram X} (hY : RetractsCountable Y)
    {x : ι → (Φ.obj Y.diagram).Obj} {x' : ι → (Φ.obj X).Obj} (i₀ : ι)
    (hx : ∀ i, objMap (Φ.map Y.incl) (x i) = x' (id i))
    (l r : (((onObjects (Φ.obj Y.diagram) x) _⦋1⦌) _⦋0⦌) _⦋0⦌)
    (h : IsAdjointPair (onObjects (Φ.obj X) x')
      ((((onObjects.map (Φ.map Y.incl) id hx).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l)
      ((((onObjects.map (Φ.map Y.incl) id hx).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)) :
    IsAdjointPair (onObjects (Φ.obj Y.diagram) x) l r := by
  let Ψ := Φ ⋙ onFamilies ι ⋙ ofLevels
  have hΨ : HasSupportedLevels Ψ := fun K =>
    isCountablySupportedSpace_onFamilies hΦ (op (K.unop 0)) (op (K.unop 1))
  have hF := isCountablySupported_cellsPoints hΨ 1 1
  have hP := isSupportedPred_isAdjointPair hΨ (j := 1)
    (F := FunctorToTypes.prod (cellsPoints Ψ 1 1) (cellsPoints Ψ 1 1)) (fun _ p => p.1)
    (fun _ p => p.2) (fun _ _ _ _ => rfl) fun _ _ _ _ => rfl
  have e := onObjects_map_toFamilies (Φ.map Y.incl) hx
  have h₁ := CobordismLow.DualLink.isAdjointPair_map (toFamilies (Φ.obj X) x') h
  have e' : ∀ s : (((onObjects (Φ.obj Y.diagram) x) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      ((((toFamilies (Φ.obj X) x').app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((onObjects.map (Φ.map Y.incl) id hx).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) s)) =
      (((((onFamilies ι).map (Φ.map Y.incl)).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((toFamilies (Φ.obj Y.diagram) x).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) s)) :=
    fun s => congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) s) e
  rw [e', e'] at h₁
  have h₂ := hP.of_incl (hF.prod hF) hY
    ((((toFamilies (Φ.obj Y.diagram) x).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l,
      (((toFamilies (Φ.obj Y.diagram) x).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)
    (CobordismLow.DualLink.isAdjointPair_map (cellsOfLevels _).inv h₁)
  have h₃ := CobordismLow.DualLink.isAdjointPair_map
    ((cellsOfLevels _).hom ≫ ofFamilies (Φ.obj Y.diagram) x i₀) h₂
  have e'' : ∀ s : (((onObjects (Φ.obj Y.diagram) x) _⦋1⦌) _⦋0⦌) _⦋0⦌,
      ((((ofFamilies (Φ.obj Y.diagram) x i₀).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((toFamilies (Φ.obj Y.diagram) x).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) s)) = s :=
    fun s => congrArg (fun t => ((t.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) s)
      (toFamilies_ofFamilies x i₀)
  have h₄ : IsAdjointPair (onObjects (Φ.obj Y.diagram) x)
    ((((ofFamilies (Φ.obj Y.diagram) x i₀).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((toFamilies (Φ.obj Y.diagram) x).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) l))
    ((((ofFamilies (Φ.obj Y.diagram) x i₀).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((toFamilies (Φ.obj Y.diagram) x).app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌) r)) := h₃
  rwa [e'', e''] at h₄

end StandardForms.AnySize
