import Canon.Bridge.Proofs.HigherCat.CoherentMapping.Properties
import Canon.CobordismLow.DimensionTwo.Proofs.DualPart.Edges
import Canon.Lemmas.HigherCat.CellBoundary
import Canon.Lemmas.HigherCat.HoPullbackFibrationFst
import Canon.Lemmas.HigherCat.Pointed
import Canon.TangleGeneral.Assembly.Proofs.Replacement
import Canon.TangleGeneral.Local.Proofs.Coherent
import Canon.TangleGeneral.Values.Proofs.Pointed.CubeBased

/-!
# Based edges of the based plane are endomorphisms

The cube of the earlier directions over an edge of the plane is the cell with a `⦋1⦌` in every
direction before the last, and its sides with the two ends of the edge are the boundary of this
cell.  So the edges of the based plane of the injective replacement of a target with both ends at
the base are the endomorphisms of the object in the dimension of the edge.

## Main definitions

* `TangleGeneral.Values.toPointedMaps S C x`: based maps into the replacement, as pointed maps.
* `TangleGeneral.Values.cubeCell j`: the cube over an edge, as the cell.
* `TangleGeneral.Values.basedEdgeToEnd j S hS C x`: based edges of the based plane, as
  endomorphisms.

## Main results

* `TangleGeneral.Values.isWeakEquivalence_basedEdgeToEnd`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite HigherCat Limits
open HomotopicalAlgebra SSet.modelCategoryQuillen
open CobordismGeneral.Values (consIndex)
open CobordismLow.DimensionTwo (DualPart.cellIndex)
open Canon (mapSpace)

noncomputable section

namespace TangleGeneral.Values

/-- A natural transformation, read among maps into the injective replacement. -/
theorem coherentNatIso_hom_ofNatTrans {D : Type} [SmallCategory D] {F G : D ⥤ SSet.{0}}
    (f : F ⟶ G) :
    (HigherCat.Bridge.coherentNatIso F G).hom.app (op ⦋0⦌) (coherentNat.ofNatTrans f) =
      mapSpace.ofHom (f ≫ Canon.InjectiveReplacement.unit G) := by
  refine NatTrans.ext (funext fun j ↦ Canon.InjectiveReplacement.hom_ext fun m σ a ↦ ?_)
  refine (Canon.InjectiveReplacement.prism_homEquiv _ σ a).trans ?_
  refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun z ↦ ?_
  change (f.app σ.right).app l ((F.map σ.hom).app l ((F.map a).app l z.1.1)) =
    (G.map (a ≫ σ.hom)).app l ((SSet.yonedaEquiv.symm ((f.app j).app l z.1.1)).app l
      (SSet.stdSimplex.objEquiv.symm (𝟙 l.unop)))
  rw [← NatTrans.comp_app_apply (F.map a), ← F.map_comp, ← NatTrans.comp_app_apply,
    f.naturality, NatTrans.comp_app_apply]
  exact congrArg ((G.map (a ≫ σ.hom)).app l) ((G.obj j).map_id_apply l _).symm

variable {N : ℕ} {W : Local.Diagram N}

variable (S : Local.Sub W) (C : Local.Diagram N) (x : NUpleSimplicialSpace.Obj C)

/-- Based maps into the injective replacement, as pointed maps. -/
def toPointedMaps :
    basedOn S (Canon.InjectiveReplacement.obj C) (imageObj (Canon.InjectiveReplacement.unit C) x) ⟶
      pointedMapSpace S.ι C x :=
  hoPullback.lift (pullback.condition (f := mapSpace.precomp S.ι _)) ≫
    hoPullback.map (HigherCat.Bridge.coherentNatIso W C).inv (𝟙 _)
      (HigherCat.Bridge.coherentNatIso S.toDiagram C).inv
      (by rw [HigherCat.Bridge.precomp_eq, Iso.inv_hom_id_assoc])
      (by
        rw [SSet.const_comp, Category.id_comp, constVertex,
          ← constAt_comp (Canon.InjectiveReplacement.unit C),
          ← coherentNatIso_hom_ofNatTrans, ← NatTrans.comp_app_apply, Iso.hom_inv_id]
        rfl)

variable {C}

/-- Based maps into the replacement are the pointed maps, for targets with Kan levels. -/
theorem isWeakEquivalence_toPointedMaps (hC : ∀ K, SSet.KanComplex (C.obj K)) :
    HigherCat.IsWeakEquivalence (toPointedMaps S C x) := by
  have hR := Canon.InjectiveReplacement.isInjectivelyFibrant hC
  have := Canon.mapSpace.kanComplex hR (X := W)
  have := Canon.mapSpace.kanComplex hR (X := S.toDiagram)
  have := HigherCat.Bridge.kanComplex_coherentNat W hC
  have := HigherCat.Bridge.kanComplex_coherentNat S.toDiagram hC
  have : SSet.KanComplex (Δ[0] : SSet.{0}) := kanComplex_stdSimplex_zero
  have := Canon.mapSpace.fibration_precomp S.ι hR
  exact (isWeakEquivalence_hoPullback_lift_of_fibration_fst (IsPullback.of_hasPullback _ _)).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_of_isIso _)
      (isWeakEquivalence_id _) (isWeakEquivalence_of_isIso _) _ _)

section Cube

variable {n : ℕ}

/-- A spread corepresented diagram is corepresented. -/
def spreadCorep (q : SimplexCategory) (K : Fin n → SimplexCategory) :
    (spread q n).obj (mapSpace.corep (op K)) ≅ mapSpace.corep (op ((consIndex q n).obj K)) :=
  NatIso.ofComponents (fun d ↦ NatIso.ofComponents (fun l ↦ Equiv.toIso
      { toFun := fun z : (d.unop 0 ⟶ q) × (op K ⟶ (tailPart n).obj d) ↦
          Quiver.Hom.op (Fin.cases z.1 (fun i ↦ z.2.unop i) :
            d.unop ⟶ (consIndex q n).obj K)
        invFun := fun g ↦ (g.unop 0, Quiver.Hom.op fun i ↦ g.unop i.succ)
        left_inv := fun _ ↦ rfl
        right_inv := fun g ↦ Quiver.Hom.unop_inj (funext fun i ↦ by
          induction i using Fin.cases <;> rfl) })
      fun _ ↦ rfl)
    fun {d d'} a ↦ by
      ext l z
      refine Quiver.Hom.unop_inj (funext fun i ↦ ?_)
      induction i using Fin.cases <;> rfl

/-- A cube over a corepresented diagram is corepresented. -/
def cubeCorep (j : ℕ) (K : Fin 2 → SimplexCategory) :
    (cube j).obj (mapSpace.corep (op K)) ≅ mapSpace.corep (op ((planeIndex j).obj K)) :=
  Nat.rec (motive := fun j ↦
      (cube j).obj (mapSpace.corep (op K)) ≅ mapSpace.corep (op ((planeIndex j).obj K)))
    (Iso.refl _)
    (fun j e ↦ (spread ⦋1⦌ (j + 2)).mapIso e ≪≫ spreadCorep ⦋1⦌ ((planeIndex j).obj K)) j

/-- An entry is constant. -/
abbrev IsConstant {A B : SimplexCategory} (f : A ⟶ B) : Prop :=
  ∀ a b, f.toOrderHom a = f.toOrderHom b

/-- The sides of the cube over an edge with its two ends are the simplices with a constant entry
before the last. -/
theorem mem_cubeSides_iff (j : ℕ)
    (S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
    (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
      (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
      S.Mem a ↔ IsConstant (a.unop 0))
    {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (g : ((mapSpace.corep (op ((planeIndex j).obj (DualPart.cellIndex 1 0)))).obj d).obj l) :
    (cubeSides j S).Mem (((cubeCorep j _).inv.app d).app l g) ↔
      ∃ i : Fin (j + 2), (i : ℕ) < j + 1 ∧ IsConstant (g.unop i) := by
  induction j
  case zero =>
    refine (hS g).trans ⟨fun h ↦ ⟨0, Nat.one_pos, h⟩, fun ⟨i, hi, h⟩ ↦ ?_⟩
    obtain rfl : i = 0 := Fin.ext (Nat.lt_one_iff.1 hi)
    exact h
  case succ j ih =>
    change IsConstant (g.unop 0) ∨ (cubeSides j S).Mem
      (((cubeCorep j (DualPart.cellIndex 1 0)).inv.app ((tailPart (j + 2)).obj d)).app l
        (Quiver.Hom.op fun i ↦ g.unop i.succ)) ↔ _
    refine (or_congr_right (ih (d := (tailPart (j + 2)).obj d) _)).trans ?_
    constructor
    · rintro (h | ⟨i, hi, h⟩)
      · exact ⟨0, Nat.succ_pos _, h⟩
      · exact ⟨i.succ, Nat.succ_lt_succ hi, h⟩
    · rintro ⟨i, hi, h⟩
      induction i using Fin.cases with
      | zero => exact Or.inl h
      | succ i => exact Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, h⟩

/-- The index of the cube over an edge is the cell. -/
theorem planeIndex_edge (j : ℕ) :
    (planeIndex j).obj (DualPart.cellIndex 1 0) = HigherCat.cellIndex (j + 2) (j + 1) := by
  induction j
  case zero =>
    funext i
    fin_cases i <;> rfl
  case succ j ih =>
    funext i
    induction i using Fin.cases with
    | zero => exact (if_pos (Nat.succ_pos _)).symm
    | succ i =>
      refine (congrFun ih i).trans ?_
      exact if_congr Nat.succ_lt_succ_iff.symm rfl rfl

/-- The cell is the cube over an edge. -/
def cubeCell (j : ℕ) :
    HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 1)) ≅
      (cube j).obj (mapSpace.corep (op (DualPart.cellIndex 1 0))) :=
  Functor.isoWhiskerRight (NatIso.ofComponents (fun d ↦ Equiv.toIso
      { toFun := fun f ↦ Quiver.Hom.op (ULift.down (α := d.unop ⟶ _) f ≫
          eqToHom (planeIndex_edge j).symm)
        invFun := fun g : op ((planeIndex j).obj (DualPart.cellIndex 1 0)) ⟶ d ↦
          ULift.up (g.unop ≫ eqToHom (planeIndex_edge j))
        left_inv := fun f ↦ congrArg ULift.up ((Category.assoc _ _ _).trans
          ((congrArg (ULift.down (α := d.unop ⟶ _) f ≫ ·) (eqToHom_trans _ _)).trans
            (Category.comp_id _)))
        right_inv := fun g ↦ Quiver.Hom.unop_inj (by
          simp only [Quiver.Hom.unop_op, Category.assoc, eqToHom_trans, eqToHom_refl]
          exact Category.comp_id _) })
      fun {d d'} a ↦ ConcreteCategory.hom_ext _ _ fun f ↦
        Quiver.Hom.unop_inj (Category.assoc _ _ _))
    (SimplicialObject.const Type) ≪≫ (cubeCorep j _).symm

/-- A map into a simplex of length one is not surjective exactly when it is constant, also after
renaming the target. -/
theorem not_surjective_iff_isConstant {A X Y : SimplexCategory} (hX : X.len = 1) (f : A ⟶ X)
    (e : X = Y) : ¬Function.Surjective f.toOrderHom ↔ IsConstant (f ≫ eqToHom e) := by
  subst e
  rw [eqToHom_refl, Category.comp_id]
  refine ⟨fun h a b ↦ Fin.ext ((val_eq_of_not_surjective hX f h a).trans
    (val_eq_of_not_surjective hX f h b).symm), fun h hs ↦ ?_⟩
  obtain ⟨a, ha⟩ := hs 0
  obtain ⟨b, hb⟩ := hs (Fin.last _)
  have := congrArg Fin.val (ha.symm.trans ((h a b).trans hb))
  simp [hX] at this

variable (j : ℕ) (S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))

include hS in
/-- The boundary of the cell is the sides of the cube over an edge with its two ends. -/
theorem mem_cubeSides_cubeCell_iff {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (f : ((HigherCat.representable.{0} (HigherCat.cellIndex (j + 2) (j + 1))).obj d).obj l) :
    (cubeSides j S).Mem (((cubeCell j).hom.app d).app l f) ↔
      f ∈ (representableBoundaryPresheaf.{0} (HigherCat.cellIndex (j + 2) (j + 1))).obj d := by
  refine (mem_cubeSides_iff j S hS (Quiver.Hom.op (ULift.down (α := d.unop ⟶ _) f ≫
    eqToHom (planeIndex_edge j).symm))).trans (Iff.trans ?_ (mem_cubeBoundary_iff f).symm)
  refine exists_congr fun i ↦ and_congr_right fun hi ↦ ?_
  have h1 : (HigherCat.cellIndex (j + 2) (j + 1) i).len = 1 := by simp [HigherCat.cellIndex, hi]
  rw [Quiver.Hom.unop_op]
  change IsConstant (_ ≫ (eqToHom (planeIndex_edge j).symm : _ ⟶ _) i) ↔ _
  rw [Functor.eqToHom_proj]
  exact (not_surjective_iff_isConstant h1 _ _).symm

/-- The boundary of the cell, as the sides of the cube. -/
def boundaryCell :
    HigherCat.representableBoundary.{0} (HigherCat.cellIndex (j + 2) (j + 1)) ⟶
      (cubeSides j S).toDiagram :=
  Local.Sub.lift (HigherCat.representableBoundaryι _ ≫ (cubeCell j).hom) _ fun z ↦
    (mem_cubeSides_cubeCell_iff j S hS z.1).2 z.2

include hS in
/-- The boundary of the cell is isomorphic to the sides of the cube. -/
theorem isIso_boundaryCell : IsIso (boundaryCell j S hS) := by
  have hb : ∀ {d : (Fin (j + 2) → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ},
      Function.Bijective (((cubeCell j).hom.app d).app l) :=
    fun {d l} ↦ (isIso_iff_bijective _).1 inferInstance
  exact Local.Sub.isIso_lift (HigherCat.representableBoundaryι _ ≫ (cubeCell j).hom)
    (cubeSides j S) (fun z ↦ (mem_cubeSides_cubeCell_iff j S hS z.1).2 z.2)
    (fun {_ _} a b e ↦ Subtype.ext (hb.1 e)) fun z hz ↦
    let ⟨f, hf⟩ := hb.2 z
    ⟨⟨f, (mem_cubeSides_cubeCell_iff j S hS f).1 (hf ▸ hz)⟩, hf⟩

end Cube

variable (j : ℕ) (S : Local.Sub (mapSpace.corep (op (DualPart.cellIndex 1 0))))
  (hS : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (a : ((mapSpace.corep (op (DualPart.cellIndex 1 0))).obj J).obj l),
    S.Mem a ↔ IsConstant (a.unop 0))
  (C : Local.Diagram (j + 2)) (x : NUpleSimplicialSpace.Obj C)

/-- The based edges of the based plane of the replacement, as endomorphisms of the object. -/
def basedEdgeToEnd :
    basedOn S (basedPlane j (Canon.InjectiveReplacement.obj C)
          (imageObj (Canon.InjectiveReplacement.unit C) x))
        (basedPoint j (Canon.InjectiveReplacement.obj C)
          (imageObj (Canon.InjectiveReplacement.unit C) x)) ⟶
      kEnd (j + 1) C x :=
  (cubeBasedIso j S _ _).hom ≫ toPointedMaps (cubeSides j S) C x ≫
    pointedMapSpace.map (boundaryCell j S hS) (cubeCell j).hom rfl C x

variable {C}

/-- **The based edges of the based plane are the endomorphisms of the object.** -/
theorem isWeakEquivalence_basedEdgeToEnd (hC : ∀ K, SSet.KanComplex (C.obj K)) :
    HigherCat.IsWeakEquivalence (basedEdgeToEnd j S hS C x) :=
  have := isIso_boundaryCell j S hS
  (isWeakEquivalence_of_isIso (cubeBasedIso j S (Canon.InjectiveReplacement.obj C)
    (imageObj (Canon.InjectiveReplacement.unit C) x)).hom).comp
    ((isWeakEquivalence_toPointedMaps _ x hC).comp
    (Local.isWeakEquivalence_pointedMap _ _ _ hC
      (HigherCat.Bridge.isWeakEquivalence_precomp
        (fun d ↦ isWeakEquivalence_of_isIso ((boundaryCell j S hS).app d)) hC)
      (HigherCat.Bridge.isWeakEquivalence_precomp
        (fun d ↦ isWeakEquivalence_of_isIso ((cubeCell j).hom.app d)) hC) x))

end TangleGeneral.Values
