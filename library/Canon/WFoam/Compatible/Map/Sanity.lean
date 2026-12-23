import Canon.WFoam.Compatible.Map
import Canon.WFoam.Compatible.Sanity
import Canon.Lemmas.FurtherTheory.WFoam.FoamMapOps
import Canon.Lemmas.WFoam.ArrowFlowRel
import Canon.Lemmas.WFoam.SKTG.InsertFoam
import Canon.Lemmas.WFoam.SKTG.InsertLoopFoam
import Canon.Lemmas.WFoam.SKTG.UnionShape

/-!
# Tests for the map from knotted trivalent graphs to w-tangled foams

The map sends the noose and the bare strand to their foams and a planar diagram to the class of the
same diagram read as a foam diagram; the images that the graph relation `IsFoamOf` gives are exactly
its values, and the square commutes exactly when the families are compatible in that sense. The
families that vanish commute; a family with the noose as its term of degree zero does not commute
with the family that vanishes, and neither does a family with the chord on the strand as its
term of degree one. The map commutes with the operations that both structures have: the
orientation switches and the unzips at every edge and for all directions, and the disjoint union;
insertions are read as the same insertions into the foam.
-/

namespace WFoamB

namespace CompatibleMapSanity

open WFoamB.Diagram SKTG IsCompatible

open CompatibleSanity hiding valid_toFoam cong_toFoam_of_isotopic

open SKTGStructureSanity (strandGraph)

open ChordSKTGSanity (cstrand)

/-- The graph relation is the graph of the map. -/
theorem isFoamOf_iff {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y : Σ β : oSkeletonSig.Kind, wTFo.Obj β} : IsFoamOf x y ↔ y = foamMap x := by
  obtain ⟨d, hd⟩ := Quot.exists_rep x.2.1
  have h : IsFoamOf x (foamMap x) := ⟨d, hd.symm, by
    show Quot.map IsFoamOf.toFoam (fun _ _ h => cong_toFoam_of_isotopic h) x.2.1 = _
    rw [← hd]
    rfl⟩
  exact ⟨fun hy => (IsFoamOf.existsUnique x).unique hy h, fun hy => hy ▸ h⟩

/-- On a planar diagram the map reads the same diagram as a foam diagram. -/
theorem foamMap_ofDiagram {d : Diagram Bool} (h : IsDiagram d) :
    (foamMap (ofDiagram d h)).2.1 = Quot.mk _ (IsFoamOf.toFoam d) :=
  rfl

/-- The noose goes to the merging vertex with a loop, the strand to the strand, and the two
images differ. -/
theorem foamMap_examples : foamMap sKTG.noose = nooseFoam ∧ foamMap strandGraph = strandFoam ∧
    foamMap sKTG.noose ≠ strandFoam :=
  ⟨(isFoamOf_iff.1 isFoamOf_examples.1).symm, (isFoamOf_iff.1 isFoamOf_examples.2).symm,
    fun e => (not_isFoamOf true).1 (isFoamOf_iff.2 e.symm)⟩

/-- In the image of the bubble the negative vertex is the foam vertex at which the edge splits
and the positive one that at which the two edges merge, with the legs `1` and `2` of the latter
exchanged. -/
theorem foamMap_bubble : (foamMap SKTGStructureSanity.bubbleGraph).2.1 =
    Quot.mk _ (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
      (End.leg 0 1, [], End.leg 1 1), (End.leg 0 2, [], End.leg 1 2),
      (End.leg 1 0, [], End.tangle 1)] [] []) :=
  (foamMap_ofDiagram _).trans (congrArg _ (toFoam_values true).1)

/-- The kind of the image is the skeleton of the graph read as a skeleton of foams. -/
theorem foamMap_kind {x : Σ β : sKTGSig.Kind, sKTG.Obj β} {g : Diagram Unit}
    (hg : Quot.mk _ g = x.1.1) (hw : Mark.wen ∉ g.marks) :
    (foamMap x).1.1 = Quot.mk _ ((IsFoamOf.toFoam g).skeleton : Diagram Bool) :=
  IsFoamOf.skeleton_eq (isFoamOf_iff.2 rfl) hg hw

open FlowPairing SKTG.Parity in
/-- The map sees more than the skeleton: a strand with a kink goes to another foam than the bare
strand. -/
theorem foamMap_kink :
    foamMap (ofDiagram (SKTGSanity.kink [Mark.over 0, Mark.under 0] true) (by decide)) ≠
      strandFoam := by
  intro h
  have he : (Quot.mk _ (IsFoamOf.toFoam (SKTGSanity.kink [Mark.over 0, Mark.under 0] true)) :
      FoamClass ORel ofoamAux) = Quot.mk _ SKTGSanity.strand :=
    (congrArg (fun y => y.2.1) h).trans (congrArg (Quot.mk _)
      (show properOp (rewire oneStrand) empty = SKTGSanity.strand by decide))
  let g : End → ZMod 2 := fun e => if e.isCap then 0 else 1
  have hne : pairing (fun _ => 1) g
      (IsFoamOf.toFoam (SKTGSanity.kink [Mark.over 0, Mark.under 0] true)) ≠
        pairing (fun _ => 1) g SKTGSanity.strand := by decide
  exact hne (pairing_eq_of_mk_eq_orientable he
    ⟨fun _ _ => rfl, fun v hv => absurd hv (Nat.not_lt_zero v)⟩
    ⟨by decide, fun v hv => absurd hv (Nat.not_lt_zero v)⟩ fun _ => rfl)

/-! ### The map and the operations -/

variable {x y z : Σ β : sKTGSig.Kind, sKTG.Obj β} {d e : Diagram Bool}

/-- On any diagram of a knotted graph the map reads the same diagram as a foam diagram. -/
theorem foamMap_mk (hx : x.2.1 = Quot.mk _ d) :
    (foamMap x).2.1 = Quot.mk _ (IsFoamOf.toFoam d) := by
  show Quot.map IsFoamOf.toFoam (fun _ _ h => cong_toFoam_of_isotopic h) x.2.1 = _
  rw [hx]
  rfl

/-- The map commutes with the orientation switch of every edge, for all directions of the edges
at its two ends: the foam of the switched graph is the switch of the foam at the same end, the
legs `1` and `2` being exchanged at the vertices at which edges merge. -/
theorem foamMap_switch (ε : End) (hd : IsDiagram d) (hx : x.2.1 = Quot.mk _ d)
    (hy : y.2.1 = SKTG.Class.unary (Sum.inl (Sum.inl ε)) x.2.1) :
    (foamMap y).2.1 = FoamClass.aux (Sum.inl (Sum.inl (flipEnd (IsFoamOf.foamType d) ε)))
      (foamMap x).2.1 := by
  have hs := toFoam_switchWith not ε hd.1.1
  rw [hx] at hy
  rw [foamMap_mk hy, foamMap_mk hx]
  refine congrArg (Quot.mk _) (Eq.symm ?_)
  refine (Diagram.properOp_of_valid (valid_toFoam hd.1) ?_).trans hs.symm
  show (Diagram.switch not _ _).Valid
  rw [← hs]
  exact valid_toFoam (hd.switch ε).1

/-- The map commutes with the orientation switch of a closed component: the same component of
the foam is read backwards, with the same changes of signs. -/
theorem foamMap_switchLoop (k : ℕ) (hx : x.2.1 = Quot.mk _ d)
    (hy : y.2.1 = SKTG.Class.unary (Sum.inl (Sum.inr k)) x.2.1) :
    (foamMap y).2.1 = Quot.mk _ (SKTG.switchLoop not k (IsFoamOf.toFoam d)) := by
  rw [hx] at hy
  rw [foamMap_mk hy]
  exact congrArg (Quot.mk _) (toFoam_switchLoop not k d)

/-- The map commutes with the unzip at every end, whether it applies or not and for all
directions and signs at the two vertices: the foam of the unzipped graph is the unzip of the
foam at the same end. -/
theorem foamMap_unzip (ε : End) (hd : IsDiagram d) (hx : x.2.1 = Quot.mk _ d)
    (hy : y.2.1 = SKTG.Class.unary (Sum.inr ε) x.2.1) :
    (foamMap y).2.1 = FoamClass.aux (Sum.inl (Sum.inr (Sum.inl
      (flipEnd (IsFoamOf.foamType d) ε)))) (foamMap x).2.1 := by
  have hv := valid_toFoam hd.1
  have hs := FurtherTheory.FoamMapOps.same_toFoam_unzip hd.1.1 hd.2.1 hd.2.2.1 ε
  rw [hx] at hy
  rw [foamMap_mk hy, foamMap_mk hx]
  exact (FurtherTheory.FoamMapOps.mk_eq_of_same (valid_toFoam (hd.unzip ε).1)
    (valid_unzipAt hv _) hs).trans
      (congrArg (Quot.mk _) (Diagram.properOp_of_valid hv (valid_unzipAt hv _)).symm)

/-- The map carries the disjoint union of two graphs with one end to the disjoint union of
their foams. -/
theorem foamMap_union (hd : IsDiagram d) (he : IsDiagram e) (hd1 : d.ends = 1)
    (he1 : e.ends = 1) (hx : x.2.1 = Quot.mk _ d) (hy : y.2.1 = Quot.mk _ e)
    (hz : z.2.1 = SKTG.Class.binary (Sum.inr (Sum.inl ())) x.2.1 y.2.1) :
    (foamMap z).2.1 = FoamClass.juxt (foamMap x).2.1 (foamMap y).2.1 := by
  rw [hx, hy, SKTG.Class.binary_mk _ hd he] at hz
  have e' : glue (Sum.inr (Sum.inl ())) d e = juxt d e := if_pos ⟨hd1, he1⟩
  rw [foamMap_mk (hz.trans (congrArg (Quot.mk _) e')), foamMap_mk hx, foamMap_mk hy]
  refine congrArg (Quot.mk _) ?_
  show _ = Diagram.juxt (Diagram.proper _) (Diagram.proper _)
  rw [proper_eq (valid_toFoam hd.1), proper_eq (valid_toFoam he.1), toFoam_juxt hd.1.1]

/-- The map carries an insertion into an edge to the insertion of the foam into the foam at the
same end. -/
theorem foamMap_insert (ε : End) (hd : IsDiagram d) (he : IsDiagram e)
    (hε : (d.strandAt ε).isSome) (hi : SKTG.Insertable e)
    (hx : x.2.1 = Quot.mk _ d) (hy : y.2.1 = Quot.mk _ e)
    (hz : z.2.1 = SKTG.Class.binary (Sum.inl (Sum.inl ε)) x.2.1 y.2.1) :
    (foamMap z).2.1 = Quot.mk _ (SKTG.insert (flipEnd (IsFoamOf.foamType d) ε)
      (IsFoamOf.toFoam d) (IsFoamOf.toFoam e)) := by
  rw [hx, hy, SKTG.Class.binary_mk _ hd he] at hz
  rw [foamMap_mk hz]
  exact congrArg (Quot.mk _) (toFoam_insert hd.1.1 he.1.1 hε hi)

/-- The map carries an insertion into a closed component to the insertion of the foam into the
component of the foam with the same number. -/
theorem foamMap_insertLoop {k : ℕ} (hd : IsDiagram d) (he : IsDiagram e)
    (hk : k < d.loops.length) (hi : SKTG.Insertable e)
    (hx : x.2.1 = Quot.mk _ d) (hy : y.2.1 = Quot.mk _ e)
    (hz : z.2.1 = SKTG.Class.binary (Sum.inl (Sum.inr k)) x.2.1 y.2.1) :
    (foamMap z).2.1 = Quot.mk _ (SKTG.insertLoop k (IsFoamOf.toFoam d) (IsFoamOf.toFoam e)) := by
  rw [hx, hy, SKTG.Class.binary_mk _ hd he] at hz
  rw [foamMap_mk hz]
  exact congrArg (Quot.mk _) (toFoam_insertLoop hd.1.1 he.1.1 hk hi)

/-- Switching an edge of the bubble gives a vertex with one edge in and one out, on which the
map is determined by the switch: its foam is the switched foam, with the vertices unchanged. -/
theorem foamMap_switch_bubble :
    IsFoamOf.toFoam (SKTG.switch (End.leg 0 1) (Diagram.mk 2 [false, true] 0
      [(End.tangle 0, [], End.leg 0 0), (End.leg 0 1, [], End.leg 1 2),
        (End.leg 0 2, [], End.leg 1 1), (End.leg 1 0, [], End.tangle 1)] [] [])) =
    Diagram.mk 2 [false, true] 0
      [(End.tangle 0, [], End.leg 0 0), (End.leg 1 1, [], End.leg 0 1),
        (End.leg 0 2, [], End.leg 1 2), (End.leg 1 0, [], End.tangle 1)] [] [] := by
  decide

/-- With one of the two edges of the bubble pointing down the positive vertex is the foam vertex at
which the edge splits and the negative one that at which the two edges merge: the sign and the
directions decide together. -/
theorem foamMap_bubble_down :
    (foamMap (ofDiagram (Diagram.mk 2 [true, false] 0 [(End.tangle 0, [], End.leg 0 0),
      (End.leg 1 2, [], End.leg 0 1), (End.leg 0 2, [], End.leg 1 1),
      (End.leg 1 0, [], End.tangle 1)] [] []) (by decide))).2.1 =
    Quot.mk _ (Diagram.mk 2 [false, true] 0 [(End.tangle 0, [], End.leg 0 0),
      (End.leg 1 1, [], End.leg 0 1), (End.leg 0 2, [], End.leg 1 2),
      (End.leg 1 0, [], End.tangle 1)] [] []) :=
  (foamMap_ofDiagram _).trans (congrArg _ (by decide))

variable (K : Type*) [Field K]

/-- The square commutes exactly when the value at every image is the image of the value. -/
theorem isSquareCompatible_iff
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m} :
    IsSquareCompatible K Zu Zw ↔ IsCompatible K Zu Zw :=
  ⟨fun h x y hy => by rw [isFoamOf_iff.1 hy]; exact h x,
    fun h x => h x (foamMap x) (isFoamOf_iff.2 rfl)⟩

/-- The combination that represents a term of `Zᵘ` may be chosen freely: the square commutes
exactly when every such combination goes to the term of `Zʷ`. -/
theorem isSquareCompatible_iff_forall
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m} :
    IsSquareCompatible K Zu Zw ↔ ∀ (x : Σ β : sKTGSig.Kind, sKTG.Obj β) (m : ℕ)
      (c : ChordRel.Diag →₀ K), ChordSpace.mk K c = (Zu x.1 x.2 m).1 →
        ArrowSpace.mk K true (alphaLin K c) = (Zw (foamMap x).1 (foamMap x).2 m).1 := by
  rw [isSquareCompatible_iff, isCompatible_iff_forall]
  exact ⟨fun h x => h x (foamMap x) (isFoamOf_iff.2 rfl),
    fun h x y hy => by rw [isFoamOf_iff.1 hy]; exact h x⟩

/-- Under a homomorphic expansion of the graphs a commuting family begins on the images of the
noose and of the strand with the skeleta of these foams, so it does not vanish. -/
theorem isSquareCompatible_degree_zero
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Zu)
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsSquareCompatible K Zu Zw) :
    (Zw (foamMap sKTG.noose).1 (foamMap sKTG.noose).2 0).1 =
        ArrowSpace.of K true (IsFoamOf.toFoam nooseDiagram) ∧
      (Zw (foamMap strandGraph).1 (foamMap strandGraph).2 0).1 =
        ArrowSpace.of K true (cstrand [] 0) ∧
      ¬ IsSquareCompatible K Zu (fun _ _ _ => 0) := by
  rw [foamMap_examples.1, foamMap_examples.2.1]
  obtain ⟨-, h1, h2⟩ := compatible_degree_zero K hZ ((isSquareCompatible_iff K).1 h)
  exact ⟨h2, h1, fun h' => (compatible_zero K).2 hZ ((isSquareCompatible_iff K).1 h')⟩

/-- In degree one a chord goes to the sum of its two orientations: the images of the two kinks
on the strand differ by the two arrows. -/
theorem isSquareCompatible_kink
    {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    (hZ : IsHomomorphicExpansionU K Zu)
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsSquareCompatible K Zu Zw) :
    let x : Σ β : sKTGSig.Kind, sKTG.Obj β :=
      ⟨_, ChordSKTGSanity.onStrand (SKTGSanity.kink [Mark.over 0, Mark.under 0] true) (by decide)
        (by decide)⟩
    let x' : Σ β : sKTGSig.Kind, sKTG.Obj β :=
      ⟨_, ChordSKTGSanity.onStrand (SKTGSanity.kink [Mark.under 0, Mark.over 0] false) (by decide)
        (by decide)⟩
    (Zw (foamMap x).1 (foamMap x).2 1).1 - (Zw (foamMap x').1 (foamMap x').2 1).1 =
      ArrowSpace.of K true (cstrand [Mark.over 0, Mark.under 0] 1) +
        ArrowSpace.of K true (cstrand [Mark.under 0, Mark.over 0] 1) :=
  compatible_kink K hZ ((isSquareCompatible_iff K).1 h) (isFoamOf_iff.2 rfl) (isFoamOf_iff.2 rfl)

/-- The sums of commuting families commute: the square is linear in the families. -/
theorem isSquareCompatible_add
    {Zu Zu' : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw Zw' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsSquareCompatible K Zu Zw) (h' : IsSquareCompatible K Zu' Zw') :
    IsSquareCompatible K (fun α x m => Zu α x m + Zu' α x m)
      fun α x m => Zw α x m + Zw' α x m := fun x m => by
  obtain ⟨c, h1, h2⟩ := h x m
  obtain ⟨c', h1', h2'⟩ := h' x m
  exact ⟨c + c', by rw [map_add, h1, h1']; rfl, by rw [map_add, map_add, h2, h2']; rfl⟩

/-- The term of degree zero of the noose in `𝒜ᵘ`. -/
theorem noose_mem : ChordSpace.of K (nooseDiagram : Diagram Unit) ∈
    ChordSpace K sKTG.noose.1 0 :=
  Submodule.subset_span ⟨_, ⟨by decide, rfl⟩, rfl, rfl⟩

/-- The family on the graphs that is the noose without chords on the kind of the noose in degree
zero and vanishes otherwise. -/
noncomputable def nooseFamily : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m :=
  open Classical in
  fun α _ m =>
    if h : α = sKTG.noose.1 ∧ m = 0 then h.1 ▸ h.2 ▸ ⟨_, noose_mem K⟩ else 0

/-- The families that vanish commute, and the family of the noose in degree zero does not commute
with the family that vanishes. -/
theorem isSquareCompatible_zero :
    IsSquareCompatible K (fun _ _ _ => 0) (fun _ _ _ => 0) ∧
      ¬ IsSquareCompatible K (nooseFamily K) (fun _ _ _ => 0) := by
  refine ⟨fun _ _ => ⟨0, map_zero _, by rw [map_zero, map_zero]; rfl⟩, fun h => ?_⟩
  obtain ⟨c, h1, h2⟩ := h sKTG.noose 0
  simp only [nooseFamily, and_self, dite_true] at h1
  have hd : ChordRel.IsChordDiagram (nooseDiagram : Diagram Unit) := by decide
  have e : ChordSpace.mk K c = ChordSpace.mk K (Finsupp.single ⟨nooseDiagram, hd⟩ 1) := by
    rw [h1]
    show ChordSpace.of K nooseDiagram = _
    rw [ChordSpace.of, ← ChordRel.chordSum_singleton ⟨nooseDiagram, hd⟩]
  have h0 := congrArg (augW K) ((mk_alphaLin_eq e).symm.trans h2)
  rw [augmentation_alphaLin,
    if_pos (show (nooseDiagram : Diagram Unit).Bare by decide)] at h0
  exact one_ne_zero (h0.trans (map_zero _))

/-- The chord on the strand in `𝒜ᵘ`, a term of degree one. -/
theorem chord_mem : ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) ∈
    ChordSpace K SKTGStructureSanity.strandGraph.1 1 :=
  Submodule.subset_span ⟨_, ⟨by decide, rfl⟩, rfl, rfl⟩

/-- The family on the graphs that is the chord on the kind of the strand in degree one and vanishes
otherwise. -/
noncomputable def chordFamily : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m :=
  open Classical in
  fun α _ m =>
    if h : α = SKTGStructureSanity.strandGraph.1 ∧ m = 1 then h.1 ▸ h.2 ▸ ⟨_, chord_mem K⟩ else 0

/-- `α` adds the two orientations: away from characteristic two they do not cancel, so the family
of the chord does not commute with the family that vanishes. -/
theorem isSquareCompatible_chord [CharZero K] :
    ¬ IsSquareCompatible K (chordFamily K) (fun _ _ _ => 0) := fun h => by
  obtain ⟨c, h1, h2⟩ := h strandGraph 1
  simp only [chordFamily, and_self, dite_true] at h1
  have hd : ChordRel.IsChordDiagram (cstrand [Mark.over 0, Mark.under 0] 1) := by decide
  have e : ChordSpace.mk K c =
      ChordSpace.mk K (Finsupp.single ⟨cstrand [Mark.over 0, Mark.under 0] 1, hd⟩ 1) := by
    rw [h1]
    show ChordSpace.of K (cstrand [Mark.over 0, Mark.under 0] 1) = _
    rw [ChordSpace.of, ← ChordRel.chordSum_singleton ⟨_, hd⟩]
  have h0 := (mk_alphaLin_eq e).symm.trans h2
  rw [(alphaLin_values K).1, map_add] at h0
  obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight (K := K) two_ne_zero true
    (fun _ => (1, 1)) (ArrowFlow.cls K (cstrand [Mark.over 0, Mark.under 0] 1))
  have h3 : φ (ArrowSpace.of K true (cstrand [Mark.over 0, Mark.under 0] 1)) +
      φ (ArrowSpace.of K true (cstrand [Mark.under 0, Mark.over 0] 1)) = 0 := by
    rw [← map_add]; exact (congrArg φ h0).trans (map_zero _)
  have hc : ArrowFlow.cls K (cstrand [Mark.under 0, Mark.over 0] 1) =
      ArrowFlow.cls K (cstrand [Mark.over 0, Mark.under 0] 1) := by rfl
  rw [hφ, hφ, if_pos hc, if_pos rfl, ArrowFlow.V_const_one (by decide) rfl rfl rfl (by decide),
    ArrowFlow.V_const_one (by decide) rfl rfl rfl (by decide), one_add_one_eq_two] at h3
  exact two_ne_zero h3

end CompatibleMapSanity

end WFoamB
