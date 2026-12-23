import Canon.TangleGeneral.Generation.Proofs.Slots

/-!
# Attaching a cell relative to a part of its parameters

A birth is attached as a path: the cell with parameters in a space `T` is attached along its
boundary with parameters together with the cell over a part `T₀` of them, the two ends.  The
families which the map reaches outside the old class form a part of the larger class at each
index, which may meet the old class.  When this part has a slot, and at each slot it is `T` and
its old part is `T₀`, up to weak equivalence, the larger class is attached.

## Main definitions

* `TangleGeneral.Generation.relBoundary a T₀`: the boundary times the parameters with the cell
  times `T₀`.

## Main results

* `TangleGeneral.Generation.isAttached_of_part`: attaching along a map, part by part.
* `TangleGeneral.Generation.isAttached_of_relSlots`: relative slots attach the cell.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Limits
open TangleGeneral.Local (Diagram IsLocal Sub isLocal_of_levelwise)

noncomputable section

namespace TangleGeneral.Generation

variable {N : ℕ} {F : Diagram N} {V W : Sub F}

/-- **Attaching part by part.**  If at each index the larger class is the smaller one and a part,
and the attached diagram is, up to weak equivalence, this part and its meet with the smaller
class, then the larger class is attached along what is sent into the smaller one. -/
theorem isAttached_of_part {P : Diagram N} (φ : P ⟶ F) (A : Sub P)
    (hA : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (P.obj K).obj l),
      V.Mem ((φ.app K).app l z) ↔ A.Mem z)
    (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ} (z : (P.obj K).obj l),
      W.Mem ((φ.app K).app l z))
    (hVW : V ≤ W) (R : ∀ K, (F.obj K).Subcomplex) (hsup : ∀ K, R K ⊔ V.set K = W.set K)
    (hR : ∀ K, Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage (R K) (φ.app K)))
    (hRV : ∀ K, Canon.IsWeakEquivalence
      (CategoryTheory.Subfunctor.fromPreimage (R K ⊓ V.set K) (φ.app K))) :
    IsAttached A.ι (Sub.lift (A.ι ≫ φ) V fun z ↦ (hA z.1).2 z.2) (Sub.lift φ W hφ)
      (Sub.homOfLE hVW) := by
  refine ⟨rfl, isLocal_of_levelwise fun K ↦ ?_⟩
  let b : A.toDiagram ⟶ V.toDiagram := Sub.lift (A.ι ≫ φ) V fun z ↦ (hA z.1).2 z.2
  let j : (A.toDiagram.obj K) ⟶ ((V.set K).preimage (φ.app K) : SSet.{0}) :=
    SSet.Subcomplex.lift (A.ι.app K) (by
      rintro l _ ⟨z, rfl⟩
      exact (hA z.1).2 z.2)
  have : IsIso j :=
    (NatTrans.isIso_iff_isIso_app _).2 fun l ↦ (isIso_iff_bijective _).2
      ⟨fun x y e ↦ Subtype.ext (congrArg Subtype.val e :),
        fun x ↦ ⟨⟨x.1, (hA x.1).1 x.2⟩, rfl⟩⟩
  have sqP : IsPushout
      (SSet.Subcomplex.homOfLE (show (R K ⊓ V.set K).preimage (φ.app K) ≤
        (R K).preimage (φ.app K) from fun l z hz ↦ hz.1))
      (SSet.Subcomplex.homOfLE (show (R K ⊓ V.set K).preimage (φ.app K) ≤
        (V.set K).preimage (φ.app K) from fun l z hz ↦ hz.2) ≫ inv j)
      ((R K).preimage (φ.app K)).ι (A.ι.app K) := by
    have hcover : (R K).preimage (φ.app K) ⊔ (V.set K).preimage (φ.app K) = ⊤ :=
      top_le_iff.1 fun l z _ ↦
        (show (φ.app K).app l z ∈ (R K ⊔ V.set K).obj l from (hsup K).symm ▸ hφ z :)
    refine (SSet.Subcomplex.BicartSq.isPushout (A₁ := (R K ⊓ V.set K).preimage (φ.app K))
      ⟨hcover, rfl⟩).of_iso (Iso.refl _) (Iso.refl _) (asIso j).symm (SSet.Subcomplex.topIso _)
      rfl rfl rfl ?_
    exact (cancel_epi j).1 (by simp [j]; rfl)
  have sqQ := sqP.paste_vert
    ((IsPushout.of_hasPushout b A.ι).map ((evaluation _ _).obj K)).flip
  have sqW : IsPushout (SSet.Subcomplex.homOfLE (show R K ⊓ V.set K ≤ R K from inf_le_left))
      (SSet.Subcomplex.homOfLE (show R K ⊓ V.set K ≤ V.set K from inf_le_right))
      (SSet.Subcomplex.homOfLE (show R K ≤ W.set K from hsup K ▸ le_sup_left))
      ((Sub.homOfLE hVW).app K) :=
    SSet.Subcomplex.BicartSq.isPushout ⟨hsup K, rfl⟩
  refine Canon.IsWeakEquivalence.of_isPushout_map sqQ sqW
    (a := CategoryTheory.Subfunctor.fromPreimage (R K ⊓ V.set K) (φ.app K))
    (b := CategoryTheory.Subfunctor.fromPreimage (R K) (φ.app K)) (c := 𝟙 _) ?_ ?_ ?_ ?_
    (hRV K) (hR K) (.of_isIso (𝟙 _))
  · rfl
  · refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    exact congrArg (fun y ↦ (φ.app K).app l y.1) (ConcreteCategory.congr_hom
      (NatTrans.congr_app (IsIso.inv_hom_id j) l) ⟨x.1, x.2.2⟩)
  · exact (Category.assoc _ _ _).trans (congrArg (((R K).preimage (φ.app K)).ι ≫ ·)
      (congrArg (fun f ↦ NatTrans.app f K) (pushout.inr_desc _ (Sub.lift φ W hφ) _)))
  · exact (congrArg (fun f ↦ NatTrans.app f K) (pushout.inl_desc (Sub.homOfLE hVW) _ _)).trans
      (Category.id_comp _).symm

variable (a : Fin N → SimplexCategory) {T : SSet.{0}} (T₀ : T.Subcomplex)

/-- The boundary of a cell times parameters, with the cell over a part of the parameters. -/
def relBoundary : Sub (HigherCat.representable.{0} a ⋙ tensorRight T) :=
  Sub.ofMem (fun {_ l} z ↦ IsOnBoundary a z.1.down ∨ z.2 ∈ T₀.obj l)
    (fun f _ h ↦ h.imp id fun h ↦ T₀.map f h)
    fun g _ _ h ↦ h.imp (fun h ↦ (HigherCat.representableBoundaryPresheaf.{0} a).map g h) id

variable {a}

section Slots

variable (φ : HigherCat.representable.{0} a ⋙ tensorRight T ⟶ F)
  {K : (Fin N → SimplexCategory)ᵒᵖ} {R : (F.obj K).Subcomplex} (T' : T.Subcomplex)
  (q : (R : SSet.{0}) ⟶ Canon.discreteSSet (OffBoundary a K))
  (hmem : ∀ {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l),
      (φ.app K).app l z ∈ R.obj l ↔ ¬ IsOnBoundary a z.1.down ∧ z.2 ∈ T'.obj l)
  (hq : ∀ (l : SimplexCategoryᵒᵖ)
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l)
    (h : (φ.app K).app l z ∈ R.obj l),
      (q.app l ⟨_, h⟩ : OffBoundary a K).1 = z.1.down)

/-- The simplices of a part of one slot. -/
def partSlot (t : OffBoundary a K) : (R : SSet.{0}).Subcomplex where
  obj l := {z | (q.app l z : OffBoundary a K) = t}
  map f z hz := by
    change (q.app _ _ : OffBoundary a K) = t
    rw [NatTrans.naturality_apply q f z]
    exact hz

/-- The parameters at one slot. -/
def paramLeg (t : OffBoundary a K) : (T' : SSet.{0}) ⟶ (R.preimage (φ.app K) : SSet.{0}) :=
  SSet.Subcomplex.lift
    { app := fun l ↦ ↾fun s : T'.obj l ↦
        ((ULift.up t.1, s.1) :
          ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l) } (by
    rintro l _ ⟨s, rfl⟩
    exact (hmem _).2 ⟨t.2, s.2⟩)

/-- The parameters as simplices of the part of one slot. -/
def partLeg (t : OffBoundary a K) : (T' : SSet.{0}) ⟶ (partSlot q t : SSet.{0}) :=
  SSet.Subcomplex.lift
    (paramLeg φ T' hmem t ≫ CategoryTheory.Subfunctor.fromPreimage R (φ.app K)) (by
      rintro l _ ⟨s, rfl⟩
      exact Subtype.ext (hq l _ _))

include hq in
/-- A part which at each slot is a part of the parameters up to weak equivalence is reached by
the cell up to weak equivalence. -/
theorem isWeakEquivalence_fromPreimage_of_slots
    (hleg : ∀ t, Canon.IsWeakEquivalence (partLeg φ T' q hmem hq t)) :
    Canon.IsWeakEquivalence (CategoryTheory.Subfunctor.fromPreimage R (φ.app K)) := by
  refine Canon.IsWeakEquivalence.of_overPoints q (paramLeg φ T' hmem)
    (fun t ↦ (partSlot q t).ι) (partLeg φ T' q hmem hq) (fun t ↦ rfl) (fun t l ↦ ?_)
    (fun t l ↦ ⟨Subtype.val_injective, Subtype.range_coe⟩) hleg
  refine ⟨fun x y e ↦ Subtype.ext (congrArg (fun z ↦ z.1.2) e :),
    Set.ext fun z ↦ ⟨?_, fun hz ↦ ⟨⟨z.1.2, ((hmem z.1).1 z.2).2⟩, ?_⟩⟩⟩
  · rintro ⟨s, rfl⟩
    exact Subtype.ext (hq l _ _)
  · refine Subtype.ext (Prod.ext (ULift.ext _ _ ?_) rfl)
    exact (congrArg Subtype.val hz).symm.trans (hq l _ _)

end Slots

variable (φ : HigherCat.representable.{0} a ⋙ tensorRight T ⟶ F)
  (hφ : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l),
      W.Mem ((φ.app K).app l z))
  (hB : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l),
      V.Mem ((φ.app K).app l z) ↔ (relBoundary a T₀).Mem z)
  (R : ∀ K, (F.obj K).Subcomplex) (hsup : ∀ K, R K ⊔ V.set K = W.set K)
  (hmem : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l),
      (φ.app K).app l z ∈ (R K).obj l ↔ ¬ IsOnBoundary a z.1.down)
  (q : ∀ K, (R K : SSet.{0}) ⟶ Canon.discreteSSet (OffBoundary a K))
  (hq : ∀ (K : (Fin N → SimplexCategory)ᵒᵖ) (l : SimplexCategoryᵒᵖ)
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l)
    (h : (φ.app K).app l z ∈ (R K).obj l),
      ((q K).app l ⟨_, h⟩ : OffBoundary a K).1 = z.1.down)

/-- The slot of the old simplices of the part. -/
abbrev oldSlot (K : (Fin N → SimplexCategory)ᵒᵖ) :
    ((R K ⊓ V.set K : (F.obj K).Subcomplex) : SSet.{0}) ⟶
      Canon.discreteSSet (OffBoundary a K) :=
  SSet.Subcomplex.homOfLE (show R K ⊓ V.set K ≤ R K from inf_le_left) ≫ q K

include hB hmem in
/-- The cell reaches the old simplices of the part off the boundary over the part of the
parameters. -/
theorem mem_inf_iff {K : (Fin N → SimplexCategory)ᵒᵖ} {l : SimplexCategoryᵒᵖ}
    (z : ((HigherCat.representable.{0} a ⋙ tensorRight T).obj K).obj l) :
    (φ.app K).app l z ∈ (R K ⊓ V.set K).obj l ↔
      ¬ IsOnBoundary a z.1.down ∧ z.2 ∈ T₀.obj l :=
  ⟨fun h ↦ ⟨(hmem z).1 h.1, ((hB z).1 h.2).resolve_left ((hmem z).1 h.1)⟩,
    fun h ↦ ⟨(hmem z).2 h.1, (hB z).2 (Or.inr h.2)⟩⟩

include hsup in
/-- **Relative slots attach the cell.**  At each slot the part is the parameters and its old part
is their given part, up to weak equivalence. -/
theorem isAttached_of_relSlots (hVW : V ≤ W)
    (hleg : ∀ K t, Canon.IsWeakEquivalence (partLeg φ ⊤ (q K)
      (fun z ↦ (hmem z).trans ⟨fun h ↦ ⟨h, trivial⟩, And.left⟩) (hq K) t))
    (hleg₀ : ∀ K t, Canon.IsWeakEquivalence (partLeg φ T₀ (oldSlot R q K)
      (mem_inf_iff T₀ φ hB R hmem) (fun l z h ↦ hq K l z h.1) t)) :
    IsAttached (relBoundary a T₀).ι
      (Sub.lift ((relBoundary a T₀).ι ≫ φ) V fun z ↦ (hB z.1).2 z.2) (Sub.lift φ W hφ)
      (Sub.homOfLE hVW) :=
  isAttached_of_part φ (relBoundary a T₀) hB hφ hVW R hsup
    (fun K ↦ isWeakEquivalence_fromPreimage_of_slots φ ⊤ (q K) _ (hq K) (hleg K))
    fun K ↦ isWeakEquivalence_fromPreimage_of_slots φ T₀ (oldSlot R q K) _
      (fun l z h ↦ hq K l z h.1) (hleg₀ K)

end TangleGeneral.Generation
