import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Gluing
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.OverPoints
import Canon.TangleGeneral.Generation.Proofs.Attached
import Canon.TangleGeneral.Local.Proofs.Subdiagram

/-!
# Attaching a cell slot by slot

Let a larger class of families add new ones, none of which has an old face, and let the cell of a
multi-index times parameters map into the larger class, old exactly on its boundary.  If the new
families at each index have a slot, a map into the multi-index off the boundary, and at each slot
the parameters are weakly equivalent to the new families of that slot, then the larger class is
attached to the smaller one by the cell with parameters.  It is enough to read the new families
in a common space of values by maps which are weak equivalences at each slot and agree on the cell
with one weak equivalence of the parameters.

## Main definitions

* `TangleGeneral.Generation.OffBoundary`: the maps into a multi-index off its boundary.
* `TangleGeneral.Generation.newPart`, `slotPart`: the new families, and those of one slot.

## Main results

* `TangleGeneral.Generation.isAttached_of_slots`: slots which are parameters attach the cell.
* `TangleGeneral.Generation.isAttached_of_reading`: the same by readings of the new families.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram IsLocal Sub isLocal_of_levelwise)

noncomputable section

namespace TangleGeneral.Generation

variable {N : ℕ} (a : Fin N → SimplexCategory)

/-- A map into a multi-index lies on the boundary. -/
def IsOnBoundary {K : (Fin N → SimplexCategory)ᵒᵖ} (g : K.unop ⟶ a) : Prop :=
  ULift.up g ∈ (HigherCat.representableBoundaryPresheaf.{0} a).obj K

/-- The maps into a multi-index off its boundary, the slots of a cell at an index. -/
abbrev OffBoundary (K : (Fin N → SimplexCategory)ᵒᵖ) : Type :=
  {g : K.unop ⟶ a // ¬ IsOnBoundary a g}

variable {a} {F : Diagram N} {V W : Sub F}
  (hV : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l l' : SimplexCategoryᵒᵖ} (f : l ⟶ l')
    (z : (F.obj K).obj l), W.Mem z → V.Mem ((F.obj K).map f z) → V.Mem z)

/-- The families at an index which are in the larger class and not in the smaller one. -/
def newPart (K : (Fin N → SimplexCategory)ᵒᵖ) : (F.obj K).Subcomplex where
  obj _ := {z | W.Mem z ∧ ¬ V.Mem z}
  map f z hz := ⟨W.mem_map f hz.1, fun h ↦ hz.2 (hV f z hz.1 h)⟩

variable (q : ∀ K, (newPart hV K : SSet.{0}) ⟶ Canon.discreteSSet (OffBoundary a K))

/-- The new families of one slot. -/
def slotPart {K : (Fin N → SimplexCategory)ᵒᵖ} (t : OffBoundary a K) :
    (newPart hV K : SSet.{0}).Subcomplex where
  obj l := {z | ((q K).app l z : OffBoundary a K) = t}
  map f z hz := by
    change ((q K).app _ _ : OffBoundary a K) = t
    rw [NatTrans.naturality_apply (q K) f z]
    exact hz

variable {S : SSet.{0}} (φ : HigherCat.representable.{0} a ⋙ tensorRight S ⟶ F)
  (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l),
      W.Mem ((φ.app K).app l z))
  (hB : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l),
      V.Mem ((φ.app K).app l z) ↔ IsOnBoundary a z.1.down)
  (hq : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l)
    (h : (φ.app K).app l z ∈ (newPart hV K).obj l),
      ((q K).app l ⟨_, h⟩ : OffBoundary a K).1 = z.1.down)

/-- The map on new families. -/
abbrev newPartMap (K : (Fin N → SimplexCategory)ᵒᵖ) :
    ((newPart hV K).preimage (φ.app K) : SSet.{0}) ⟶ (newPart hV K : SSet.{0}) :=
  CategoryTheory.Subfunctor.fromPreimage (newPart hV K) (φ.app K)

/-- The copy of the parameters at one slot. -/
def cellLeg {K : (Fin N → SimplexCategory)ᵒᵖ} (t : OffBoundary a K) :
    S ⟶ ((newPart hV K).preimage (φ.app K) : SSet.{0}) :=
  SSet.Subcomplex.lift
    { app := fun l ↦ ↾fun s ↦
        ((ULift.up t.1, s) : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l) } (by
    rintro l _ ⟨s, rfl⟩
    exact ⟨hφ _, fun h ↦ t.2 ((hB _).1 h)⟩)

/-- The parameters as new families of one slot. -/
def slotLeg {K : (Fin N → SimplexCategory)ᵒᵖ} (t : OffBoundary a K) :
    S ⟶ (slotPart hV q t : SSet.{0}) :=
  SSet.Subcomplex.lift (cellLeg hV φ hφ hB t ≫ newPartMap hV φ K) (by
    rintro l _ ⟨s, rfl⟩
    exact Subtype.ext (hq K l _ _))

include hq in
/-- When the parameters are the new families of each slot up to weak equivalence, the map on new
families is a weak equivalence. -/
theorem isWeakEquivalence_newPartMap
    (hleg : ∀ K t, Canon.IsWeakEquivalence (slotLeg hV q φ hφ hB hq (K := K) t))
    (K : (Fin N → SimplexCategory)ᵒᵖ) : Canon.IsWeakEquivalence (newPartMap hV φ K) := by
  refine Canon.IsWeakEquivalence.of_overPoints (q K) (cellLeg hV φ hφ hB)
    (fun t ↦ (slotPart hV q t).ι) (slotLeg hV q φ hφ hB hq) (fun t ↦ rfl) (fun t l ↦ ?_)
    (fun t l ↦ ⟨Subtype.val_injective, Subtype.range_coe⟩) (hleg K)
  refine ⟨fun x y e ↦ congrArg (fun z ↦ z.1.2) e, Set.ext fun z ↦ ⟨?_, fun hz ↦ ⟨z.1.2, ?_⟩⟩⟩
  · rintro ⟨s, rfl⟩
    exact Subtype.ext (hq K l _ _)
  · refine Subtype.ext (Prod.ext (ULift.ext _ _ ?_) rfl)
    exact (congrArg Subtype.val hz).symm.trans (hq K l _ _)

/-- The attaching map of the boundary with parameters. -/
abbrev attachingMap :
    HigherCat.representableBoundary.{0} a ⋙ tensorRight S ⟶ V.toDiagram :=
  Sub.lift (Functor.whiskerRight (HigherCat.representableBoundaryι a) (tensorRight S) ≫ φ) V
    fun z ↦ (hB _).2 z.1.2

include hq in
/-- **Slots which are parameters attach the cell.** -/
theorem isAttached_of_slots (hVW : V ≤ W)
    (hleg : ∀ K t, Canon.IsWeakEquivalence (slotLeg hV q φ hφ hB hq (K := K) t)) :
    IsAttached (Functor.whiskerRight (HigherCat.representableBoundaryι a) (tensorRight S))
      (attachingMap φ hB) (Sub.lift φ W hφ) (Sub.homOfLE hVW) := by
  refine ⟨rfl, isLocal_of_levelwise fun K ↦ ?_⟩
  let i := Functor.whiskerRight (HigherCat.representableBoundaryι.{0} a) (tensorRight S)
  let b := attachingMap φ hB
  let j : (HigherCat.representableBoundary.{0} a ⋙ tensorRight S).obj K ⟶
      ((V.set K).preimage (φ.app K) : SSet.{0}) :=
    SSet.Subcomplex.lift (i.app K) (by
      rintro l _ ⟨z, rfl⟩
      exact (hB _).2 z.1.2)
  have : IsIso j :=
    (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
      ⟨fun x y e ↦ Prod.ext (Subtype.ext (congrArg (fun z ↦ z.1.1) e :))
        (congrArg (fun z ↦ z.1.2) e :), fun x ↦ ⟨(⟨x.1.1, (hB x.1).1 x.2⟩, x.1.2), rfl⟩⟩
  have sqP : IsPushout
      (SSet.Subcomplex.homOfLE (show (newPart hV K ⊓ V.set K).preimage (φ.app K) ≤
        (newPart hV K).preimage (φ.app K) from fun l z hz ↦ hz.1))
      (SSet.Subcomplex.homOfLE (show (newPart hV K ⊓ V.set K).preimage (φ.app K) ≤
        (V.set K).preimage (φ.app K) from fun l z hz ↦ hz.2) ≫ inv j)
      ((newPart hV K).preimage (φ.app K)).ι (i.app K) := by
    have hsup : (newPart hV K).preimage (φ.app K) ⊔ (V.set K).preimage (φ.app K) = ⊤ :=
      top_le_iff.1 fun l z _ ↦
        (em (V.Mem ((φ.app K).app l z))).symm.imp_left fun h ↦ ⟨hφ z, h⟩
    refine (SSet.Subcomplex.BicartSq.isPushout (A₁ := (newPart hV K ⊓ V.set K).preimage (φ.app K))
      ⟨hsup, rfl⟩).of_iso (Iso.refl _) (Iso.refl _) (asIso j).symm (SSet.Subcomplex.topIso _)
      rfl rfl rfl ?_
    exact (cancel_epi j).1 (by simp [j]; rfl)
  have sqQ := sqP.paste_vert ((IsPushout.of_hasPushout b i).map ((evaluation _ _).obj K)).flip
  have sqW : IsPushout (SSet.Subcomplex.homOfLE (show newPart hV K ⊓ V.set K ≤ newPart hV K from
        inf_le_left))
      (SSet.Subcomplex.homOfLE (show newPart hV K ⊓ V.set K ≤ V.set K from inf_le_right))
      (SSet.Subcomplex.homOfLE (show newPart hV K ≤ W.set K from fun l z hz ↦ hz.1))
      ((Sub.homOfLE hVW).app K) :=
    SSet.Subcomplex.BicartSq.isPushout
      ⟨(le_antisymm (sup_le (fun l z hz ↦ hz.1) fun l z hz ↦ hVW _ hz) fun l z hz ↦
        (em (V.Mem z)).symm.imp_left fun h ↦ ⟨hz, h⟩ : newPart hV K ⊔ V.set K = W.set K), rfl⟩
  refine Canon.IsWeakEquivalence.of_isPushout_map sqQ sqW
    (a := CategoryTheory.Subfunctor.fromPreimage (newPart hV K ⊓ V.set K) (φ.app K))
    (b := newPartMap hV φ K) (c := 𝟙 _) ?_ ?_ ?_ ?_ ?_
    (isWeakEquivalence_newPartMap hV q φ hφ hB hq hleg K) (.of_isIso (𝟙 _))
  · rfl
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ absurd x.2.2 x.2.1.2
  · exact (Category.assoc _ _ _).trans (congrArg (((newPart hV K).preimage (φ.app K)).ι ≫ ·)
      (congrArg (fun f ↦ NatTrans.app f K) (pushout.inr_desc _ (Sub.lift φ W hφ) _)))
  · exact (congrArg (fun f ↦ NatTrans.app f K) (pushout.inl_desc (Sub.homOfLE hVW) _ _)).trans
      (Category.id_comp _).symm
  · have : ∀ l, IsIso ((CategoryTheory.Subfunctor.fromPreimage (newPart hV K ⊓ V.set K)
        (φ.app K)).app l) := fun l ↦ (isIso_iff_bijective _).2
      ⟨fun x ↦ absurd x.2.2 x.2.1.2, fun x ↦ absurd x.2.2 x.2.1.2⟩
    have := NatIso.isIso_of_isIso_app
      (CategoryTheory.Subfunctor.fromPreimage (newPart hV K ⊓ V.set K) (φ.app K))
    exact @Canon.IsWeakEquivalence.of_isIso _ _ _ this

include hq in
/-- **Readings of the new families attach the cell.**  The new families are read in a space of
values, by weak equivalences at each slot, and the reading of the cell is a fixed weak equivalence
of the parameters. -/
theorem isAttached_of_reading (hVW : V ≤ W) {R : SSet.{0}} (ρ : S ⟶ R)
    (hρ : Canon.IsWeakEquivalence ρ) (r : ∀ K, (newPart hV K : SSet.{0}) ⟶ R)
    (hr : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (t : OffBoundary a K),
      Canon.IsWeakEquivalence ((slotPart hV q t).ι ≫ r K))
    (hcell : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
      (z : ((HigherCat.representable.{0} a ⋙ tensorRight S).obj K).obj l)
      (h : (φ.app K).app l z ∈ (newPart hV K).obj l), (r K).app l ⟨_, h⟩ = ρ.app l z.2) :
    IsAttached (Functor.whiskerRight (HigherCat.representableBoundaryι a) (tensorRight S))
      (attachingMap φ hB) (Sub.lift φ W hφ) (Sub.homOfLE hVW) :=
  isAttached_of_slots hV q φ hφ hB hq hVW fun K t ↦
    (Canon.IsWeakEquivalence.comp_iff_left (hr K t)).1 <| by
      convert hρ using 1
      exact SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun s ↦ hcell K l _ _

end TangleGeneral.Generation
