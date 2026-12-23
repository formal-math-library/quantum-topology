import Canon.Other.Proofs.Lemmas.TQFT.Extended.BordismCurves
import Canon.Other.Proofs.Lemmas.TQFT.Extended.PointSum
import Canon.Other.Proofs.TQFT.Extended.StructureSquares

/-!
# Splitting a bordism along a union of components

An open set which meets the prolonged curve of a Moore bordism in a closed set cuts it into two
parts, which are bordisms between the end points lying in them. The bordism is a relabelling of the
disjoint union of the parts, so it is isomorphic to that union composed with arcs at both ends.

## Main definitions

* `BordismPoints.restrict X s`: the points of `X` in `s`, with their signs.
* `MooreBordism.part M U`: the part of `M` in `U`.
* `MooreBordism.splitRelabelling M U`: the relabelling onto the disjoint union of the two parts.

## Main results

* `MooreBordism.nonempty_iso_split`: a bordism is the union of its parts between arcs.
-/

open Set Filter Topology CategoryTheory Bicategory
open scoped ContDiff

noncomputable section

namespace Canon

open SignedSubmanifold

universe u

variable {ε : Type u} [InvolutiveNeg ε] {X X' Y Y' : BordismPoints ε}

namespace BordismPoints

/-- The points of `X` in `s`, with their signs. -/
def restrict (X : BordismPoints ε) (s : Set BordismAmbient) : BordismPoints ε where
  toSubmanifold := .ofLocal (X.toSubmanifold.carrier ∩ s)
    (fun q v a => q ∈ s ∧ X.toSubmanifold.HasSign q v a)
    (fun {_ _ _} h => ⟨(X.toSubmanifold.isTangentFrame h.2).1, h.1⟩) (fun p hp => by
      refine ⟨X.toSubmanifold, ?_⟩
      filter_upwards [eventually_nhdsWithin_iff.1
        (X.toSubmanifold.isSubmanifold.eventually_eq hp.1)] with q hq
      exact ⟨and_iff_left_of_imp fun h => hq h ▸ hp.2,
        fun v a => and_iff_right_of_imp fun h =>
          hq (X.toSubmanifold.isTangentFrame h).1 ▸ hp.2⟩)
  isCompact := (X.finite_carrier.subset inter_subset_left).isCompact

/-- A point kept by a restriction keeps its sign. -/
theorem hasSign_restrict {s : Set BordismAmbient} {q : BordismAmbient}
    {v : Fin 0 → BordismAmbient} {a : ε} :
    (X.restrict s).toSubmanifold.HasSign q v a ↔ q ∈ s ∧ X.toSubmanifold.HasSign q v a :=
  Iff.rfl

end BordismPoints

namespace MooreBordism

variable (M : MooreBordism X Y) {U : Set (ℝ × BordismAmbient)}

/-- The components of the prolonged curve are closed. -/
theorem isClosed_component (p : ℝ × BordismAmbient) :
    IsClosed (connectedComponentIn M.toSubmanifold.carrier p) := by
  by_cases hp : p ∈ M.toSubmanifold.carrier
  · rw [connectedComponentIn_eq_image hp]
    exact M.isClosed_carrier.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_connectedComponent
  · rw [connectedComponentIn_eq_empty hp]
    exact isClosed_empty

/-- The points of `M` outside an open set form a closed set. -/
theorem isClosed_carrier_inter_compl (hU : IsOpen U) :
    IsClosed (M.toSubmanifold.carrier ∩ (M.toSubmanifold.carrier ∩ U)ᶜ) := by
  rw [inter_comm, inter_comm M.toSubmanifold.carrier, compl_inter, union_inter_distrib_right,
    compl_inter_self, union_empty]
  exact hU.isClosed_compl.inter M.isClosed_carrier

/-- An open set which cuts the curve in a closed set holds all or none of a connected piece. -/
theorem subset_or_disjoint_of_isPreconnected (hU : IsOpen U)
    (hC : IsClosed (M.toSubmanifold.carrier ∩ U)) {S : Set (ℝ × BordismAmbient)}
    (hS : IsPreconnected S) (hSM : S ⊆ M.toSubmanifold.carrier) : S ⊆ U ∨ Disjoint S U := by
  have h := isPreconnected_closed_iff.1 hS _ _ hC (M.isClosed_carrier_inter_compl hU)
  by_cases h₁ : (S ∩ (M.toSubmanifold.carrier ∩ U)).Nonempty
  · refine Or.inl fun p hp => by_contra fun hpU => ?_
    obtain ⟨r, -, hr, -, hr'⟩ := h (fun r hr => by
        by_cases hrU : r ∈ U
        exacts [Or.inl ⟨hSM hr, hrU⟩, Or.inr ⟨hSM hr, fun h' => hrU h'.2⟩]) h₁
      ⟨p, hp, hSM hp, fun h' => hpU h'.2⟩
    exact hr' hr
  · exact Or.inr (disjoint_left.2 fun p hp hpU => h₁ ⟨p, hp, hSM hp, hpU⟩)

/-- Near either end the membership of a point in `U` is that of its end point. -/
theorem exists_collar_mem_iff (hU : IsOpen U) (hC : IsClosed (M.toSubmanifold.carrier ∩ U)) :
    ∃ δ > 0, ∀ q ∈ M.toSubmanifold.carrier,
      (q.1 < δ → q.2 ∈ X.toSubmanifold.carrier ∧ (q ∈ U ↔ (0, q.2) ∈ U)) ∧
        (M.length - δ < q.1 →
          q.2 ∈ Y.toSubmanifold.carrier ∧ (q ∈ U ↔ (M.length, q.2) ∈ U)) := by
  obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
  refine ⟨δ, hδ, fun q hq => ⟨fun hqt => ?_, fun hqt => ?_⟩⟩
  · have hx : q.2 ∈ X.toSubmanifold.carrier := ((hX q ⟨hqt, trivial⟩).1.1 hq).2
    refine ⟨hx, ?_⟩
    rcases M.subset_or_disjoint_of_isPreconnected hU hC
      ((isPreconnected_Iio (a := δ)).prod (isPreconnected_singleton (x := q.2)))
      (fun r hr => (hX r ⟨hr.1, trivial⟩).1.2 ⟨trivial, by rw [hr.2]; exact hx⟩) with h | h
    · exact iff_of_true (h ⟨hqt, rfl⟩) (h ⟨hδ, rfl⟩)
    · exact iff_of_false (disjoint_left.1 h ⟨hqt, rfl⟩) (disjoint_left.1 h ⟨hδ, rfl⟩)
  · have hy : q.2 ∈ Y.toSubmanifold.carrier := ((hY q ⟨hqt, trivial⟩).1.1 hq).2
    have hL : M.length - δ < M.length := sub_lt_self _ hδ
    refine ⟨hy, ?_⟩
    rcases M.subset_or_disjoint_of_isPreconnected hU hC
      ((isPreconnected_Ioi (a := M.length - δ)).prod (isPreconnected_singleton (x := q.2)))
      (fun r hr => (hY r ⟨hr.1, trivial⟩).1.2 ⟨trivial, by rw [hr.2]; exact hy⟩) with h | h
    · exact iff_of_true (h ⟨hqt, rfl⟩) (h ⟨hL, rfl⟩)
    · exact iff_of_false (disjoint_left.1 h ⟨hqt, rfl⟩) (disjoint_left.1 h ⟨hL, rfl⟩)

/-- The part of the curve of `M` in an open set. -/
def partSubmanifold (U : Set (ℝ × BordismAmbient)) (hU : IsOpen U) :
    SignedSubmanifold ε 1 (ℝ × BordismAmbient) :=
  .ofLocal (M.toSubmanifold.carrier ∩ U) (fun q v a => q ∈ U ∧ M.toSubmanifold.HasSign q v a)
    (fun {_ _ _} h => ⟨(M.toSubmanifold.isTangentFrame h.2).1, h.1⟩) fun _ hp =>
      ⟨M.toSubmanifold, Filter.Eventually.mono (hU.mem_nhds hp.2) fun _ hq =>
        ⟨and_iff_left hq, fun _ _ => and_iff_right hq⟩⟩

/-- The part agrees with the curve in the open set. -/
theorem agreeOn_partSubmanifold (hU : IsOpen U) :
    AgreeOn U M.toSubmanifold (M.partSubmanifold U hU) :=
  fun _ hq => ⟨(and_iff_left hq).symm, fun _ _ => (and_iff_right hq).symm⟩

/-- The source points in `U`. -/
abbrev sourcePart (_M : MooreBordism X Y) (U : Set (ℝ × BordismAmbient)) : BordismPoints ε :=
  X.restrict ((fun x => (0, x)) ⁻¹' U)

/-- The target points in `U`. -/
abbrev targetPart (U : Set (ℝ × BordismAmbient)) : BordismPoints ε :=
  Y.restrict ((fun y => (M.length, y)) ⁻¹' U)

/-- The part of `M` in an open set which cuts it in a closed set. -/
def part (U : Set (ℝ × BordismAmbient)) (hU : IsOpen U)
    (hC : IsClosed (M.toSubmanifold.carrier ∩ U)) :
    MooreBordism (M.sourcePart U) (M.targetPart U) where
  length := M.length
  toSubmanifold := M.partSubmanifold U hU
  length_nonneg := M.length_nonneg
  isCompact_slab := M.isCompact_slab.of_isClosed_subset
    (hC.inter (isClosed_Icc.prod isClosed_univ)) (inter_subset_inter_left _ inter_subset_left)
  exists_collar := by
    obtain ⟨δ, hδ, hX, hY⟩ := M.exists_collar
    obtain ⟨δ', hδ', h⟩ := M.exists_collar_mem_iff hU hC
    refine ⟨min δ δ', lt_min hδ hδ', ?_, ?_⟩
    · refine agreeOn_of_hasSign (isOpen_Iio.prod isOpen_univ) (fun q hq => ?_) fun q hq hqM => ?_
      all_goals
        have hq₁ : q.1 < δ := (mem_Iio.1 hq.1).trans_le (min_le_left _ _)
        have hq₂ : q.1 < δ' := (mem_Iio.1 hq.1).trans_le (min_le_right _ _)
      · refine ⟨fun hm => ⟨trivial, ?_⟩, fun hm => ?_⟩
        · exact ⟨((h q hm.1).1 hq₂).1, ((h q hm.1).1 hq₂).2.1 hm.2⟩
        · have hm' := (hX q ⟨hq₁, trivial⟩).1.2 ⟨trivial, hm.2.1⟩
          exact ⟨hm', ((h q hm').1 hq₂).2.2 hm.2.2⟩
      · obtain ⟨v, a, hv⟩ := X.toSubmanifold.exists_hasSign ((h q hqM.1).1 hq₂).1
        refine ⟨_, a, ⟨hqM.2, ((hX q ⟨hq₁, trivial⟩).2 _ _).2
          (X.toSubmanifold.hasSign_cylinderFrame hv q.1)⟩, ?_⟩
        exact (M.sourcePart U).toSubmanifold.hasSign_cylinderFrame
          (p := q.2) ⟨((h q hqM.1).1 hq₂).2.1 hqM.2, hv⟩ q.1
    · refine agreeOn_of_hasSign (isOpen_Ioi.prod isOpen_univ) (fun q hq => ?_) fun q hq hqM => ?_
      all_goals
        have hq₁ : M.length - δ < q.1 :=
          (sub_le_sub_left (min_le_left δ δ') _).trans_lt (mem_Ioi.1 hq.1)
        have hq₂ : M.length - δ' < q.1 :=
          (sub_le_sub_left (min_le_right δ δ') _).trans_lt (mem_Ioi.1 hq.1)
      · refine ⟨fun hm => ⟨trivial, ?_⟩, fun hm => ?_⟩
        · exact ⟨((h q hm.1).2 hq₂).1, ((h q hm.1).2 hq₂).2.1 hm.2⟩
        · have hm' := (hY q ⟨hq₁, trivial⟩).1.2 ⟨trivial, hm.2.1⟩
          exact ⟨hm', ((h q hm').2 hq₂).2.2 hm.2.2⟩
      · obtain ⟨v, a, hv⟩ := Y.toSubmanifold.exists_hasSign ((h q hqM.1).2 hq₂).1
        refine ⟨_, a, ⟨hqM.2, ((hY q ⟨hq₁, trivial⟩).2 _ _).2
          (Y.toSubmanifold.hasSign_cylinderFrame hv q.1)⟩, ?_⟩
        exact (M.targetPart U).toSubmanifold.hasSign_cylinderFrame
          (p := q.2) ⟨((h q hqM.1).2 hq₂).2.1 hqM.2, hv⟩ q.1

/-- The points of a part. -/
theorem carrier_part (hU : IsOpen U) (hC : IsClosed (M.toSubmanifold.carrier ∩ U)) :
    (M.part U hU hC).toSubmanifold.carrier = M.toSubmanifold.carrier ∩ U :=
  rfl

/-- A part includes into the bordism. -/
theorem isSignedMap_partSubmanifold (hU : IsOpen U) :
    IsSignedMap id (M.partSubmanifold U hU) M.toSubmanifold :=
  .of_local (fun _ hq => hq.1) fun _ hp =>
    ⟨M.toSubmanifold, M.toSubmanifold, id, isSignedMap_id _,
      Filter.Eventually.mono (hU.mem_nhds hp.2) fun _ hq =>
        ⟨and_iff_left hq, fun _ _ => and_iff_right hq, fun _ => rfl⟩, fun _ _ h => h⟩

variable (hU : IsOpen U) (hC : IsClosed (M.toSubmanifold.carrier ∩ U))

open scoped Classical in
/-- The source points are those of the two parts. -/
def splitSource :
    X.DiffeoRep ((M.sourcePart U).disjUnion (M.sourcePart (M.toSubmanifold.carrier ∩ U)ᶜ)) :=
  BordismPoints.DiffeoRep.ofBijOn
    (fun x => if ((0 : ℝ), x) ∈ U then pointTags.left.toFun x else pointTags.right.toFun x)
    (pointTags.desc id id)
    (fun x hx => by
      dsimp only
      split_ifs with h
      exacts [Or.inl ⟨x, ⟨hx, h⟩, rfl⟩, Or.inr ⟨x, ⟨hx, fun h' => h h'.2⟩, rfl⟩])
    (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rw [pointTags.desc_left]; exact hx.1
      · rw [pointTags.desc_right]; exact hx.1)
    (fun x _ => by
      dsimp only
      split_ifs
      exacts [pointTags.desc_left _ _ x, pointTags.desc_right _ _ x])
    (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · simp only [pointTags.desc_left, id_eq]
        exact if_pos hx.2
      · simp only [pointTags.desc_right, id_eq]
        exact if_neg fun h => hx.2 ⟨(M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hx.1⟩, h⟩)
    fun x a ha => by
      split_ifs with h
      exacts [BordismPoints.hasSign_disjUnion_left (BordismPoints.hasSign_restrict.2 ⟨h, ha⟩),
        BordismPoints.hasSign_disjUnion_right
          (BordismPoints.hasSign_restrict.2 ⟨fun h' => h h'.2, ha⟩)]

open scoped Classical in
/-- The target points are those of the two parts. -/
def splitTarget :
    Y.DiffeoRep ((M.targetPart U).disjUnion (M.targetPart (M.toSubmanifold.carrier ∩ U)ᶜ)) :=
  BordismPoints.DiffeoRep.ofBijOn
    (fun y => if (M.length, y) ∈ U then pointTags.left.toFun y else pointTags.right.toFun y)
    (pointTags.desc id id)
    (fun x hx => by
      dsimp only
      split_ifs with h
      exacts [Or.inl ⟨x, ⟨hx, h⟩, rfl⟩, Or.inr ⟨x, ⟨hx, fun h' => h h'.2⟩, rfl⟩])
    (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · rw [pointTags.desc_left]; exact hx.1
      · rw [pointTags.desc_right]; exact hx.1)
    (fun x _ => by
      dsimp only
      split_ifs
      exacts [pointTags.desc_left _ _ x, pointTags.desc_right _ _ x])
    (by
      rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
      · simp only [pointTags.desc_left, id_eq]
        exact if_pos hx.2
      · simp only [pointTags.desc_right, id_eq]
        exact if_neg fun h => hx.2 ⟨(M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hx.1⟩, h⟩)
    fun x a ha => by
      split_ifs with h
      exacts [BordismPoints.hasSign_disjUnion_left (BordismPoints.hasSign_restrict.2 ⟨h, ha⟩),
        BordismPoints.hasSign_disjUnion_right
          (BordismPoints.hasSign_restrict.2 ⟨fun h' => h h'.2, ha⟩)]

open scoped Classical in
/-- The map of a bordism onto the union of its parts. -/
def splitMap (U : Set (ℝ × BordismAmbient)) (q : ℝ × BordismAmbient) : ℝ × BordismAmbient :=
  if q ∈ U then pointTags.prodId.left.toFun q else pointTags.prodId.right.toFun q

open scoped Classical in
/-- Cutting a bordism into its two parts, keeping time. -/
def splitRelabelling :
    M.Relabelling ((M.part U hU hC).disjUnion
      (M.part (M.toSubmanifold.carrier ∩ U)ᶜ hC.isOpen_compl
        (M.isClosed_carrier_inter_compl hU))) :=
  ⟨((splitMap U, pointTags.prodId.desc id id), M.splitSource, M.splitTarget),
    IsSignedMap.piecewise (U' := univ) (W' := univ) (W := (M.toSubmanifold.carrier ∩ U)ᶜ) hU
      hC.isOpen_compl
      (fun q _ => (em (q ∈ U)).imp_right fun h h' => h h'.2)
      (M.agreeOn_partSubmanifold hU) (M.agreeOn_partSubmanifold hC.isOpen_compl)
      (AgreeOn.refl _ _) (AgreeOn.refl _ _)
      (pointTags.prodId.isSignedMap_left _ _) (pointTags.prodId.isSignedMap_right _ _)
      (mapsTo_univ _ _) (mapsTo_univ _ _) fun _ hq => absurd ⟨hq.1, hq.2.1⟩ hq.2.2,
    pointTags.prodId.isSignedMap_desc (M.isSignedMap_partSubmanifold hU)
      (M.isSignedMap_partSubmanifold hC.isOpen_compl),
    (fun q _ => by
      simp only [splitMap]
      split_ifs
      exacts [pointTags.prodId.desc_left _ _ q, pointTags.prodId.desc_right _ _ q]),
    (by
      rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
      · simp only [Tagging.desc_left, id_eq, splitMap, if_pos hq.2]
      · simp only [Tagging.desc_right, id_eq]
        exact if_neg fun h => hq.2 ⟨hq.1, h⟩),
    (fun q _ => by
      simp only [splitMap]
      split_ifs <;> rfl),
    (max_self M.length).symm,
    (by
      obtain ⟨δ, hδ, h⟩ := M.exists_collar_mem_iff hU hC
      refine ⟨δ, hδ, fun q hq => ⟨fun hqt => ?_, fun hqt => ?_⟩⟩
      · show splitMap U q = _
        unfold splitMap
        by_cases hqU : q ∈ U
        · rw [if_pos hqU]
          exact Prod.ext rfl (if_pos (((h q hq).1 hqt).2.1 hqU)).symm
        · rw [if_neg hqU]
          exact Prod.ext rfl (if_neg (mt ((h q hq).1 hqt).2.2 hqU)).symm
      · show splitMap U q = _
        unfold splitMap
        by_cases hqU : q ∈ U
        · rw [if_pos hqU]
          exact Prod.ext rfl (if_pos (((h q hq).2 hqt).2.1 hqU)).symm
        · rw [if_neg hqU]
          exact Prod.ext rfl (if_neg (mt ((h q hq).2 hqt).2.2 hqU)).symm)⟩

/-- A bordism related by a relabelling to another is that one between arcs. -/
theorem Relabelling.nonempty_iso_arcs {f : X ⟶ Y} {g : X' ⟶ Y'} (φ : Relabelling f g) :
    Nonempty (f ≅ BordismPoints.arcsHom φ.source ≫ g ≫ BordismPoints.arcsHom φ.target.symm) :=
  let s := BordismPoints.squareIso
    (BordismPoints.SquareFrame.ofArcs φ φ.source φ.target (fun _ _ => rfl) fun _ _ => rfl)
  ⟨(ρ_ f).symm ≪≫ whiskerLeftIso f (BordismPoints.arcsEquivalence φ.target).unit ≪≫
    (α_ _ _ _).symm ≪≫
    whiskerRightIso s (BordismPoints.arcsHom φ.target.symm) ≪≫ α_ _ _ _⟩

/-- A bordism is isomorphic to the union of its two parts between arcs. -/
theorem nonempty_iso_split :
    Nonempty ((M : X ⟶ Y) ≅ BordismPoints.arcsHom M.splitSource ≫
      BordismPoints.sumHom (M.part U hU hC) (M.part (M.toSubmanifold.carrier ∩ U)ᶜ
        hC.isOpen_compl (M.isClosed_carrier_inter_compl hU)) ≫
      BordismPoints.arcsHom M.splitTarget.symm) :=
  Relabelling.nonempty_iso_arcs (M.splitRelabelling hU hC)

end MooreBordism

end Canon
