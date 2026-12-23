import Canon.Other.Proofs.Lemmas.LinkHomology.ClarkMorrisonWalker.RegionTransfer
import Canon.Other.Proofs.LinkHomology.ClarkMorrisonWalker.Relabelling

/-!
# Making disoriented surfaces

A surface all of whose regions have genus zero is given by saying which pieces of its boundary
lie on one region. Surfaces can be put side by side, turned upside down, and carried along
bijections of the diagrams at their ends.
-/

namespace Canon.ClarkMorrisonWalker

open BarNatan Sum

variable {S T S' T' : DisorientedSmoothing}

namespace DisorientedSurface

/-- The surface with regions of genus zero that has the given seams, and one region for each
value of `piece`, whose boundary is what `piece` sends to that value. -/
noncomputable def ofPieces {Z P : Type} [Fintype Z] [DecidableEq Z] [DecidableEq P]
    (seamOf : S.Mark ⊕ T.Mark → Z)
    (hends : ∀ z, (Finset.univ.filter fun m => seamOf m = z).card ≤ 2)
    (hentries : ∀ z, (Finset.univ.filter fun m => seamOf m = z ∧ isEntry S T m = true).card =
      (Finset.univ.filter fun m => seamOf m = z ∧ isEntry S T m = false).card)
    (piece : SurfaceAtom S T Z → P)
    (hpiece : ∀ x, piece (sideAtom seamOf (boundaryInterval S T x)) = piece (sideAtom seamOf x)) :
    DisorientedSurface S T where
  Seam := Z
  seamOf := seamOf
  card_ends_le := hends
  card_entries_eq := hentries
  regions := (Finset.univ.image piece).val.map fun q =>
    { boundary := {a | piece a = q}
      degree := 4 * (2 - (((Finset.univ.filter fun a => piece a = q).image
        (boundaryCurve seamOf)).card : ℤ)) -
          (Finset.univ.filter fun x => piece (sideAtom seamOf x) = q).card
      dots := 0 }
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Finset.filter_val, ← Finset.card_def, Finset.card_eq_one]
    refine ⟨piece a, ?_⟩
    ext q
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => h.2.symm, fun h => ⟨⟨a, h.symm⟩, h.symm⟩⟩
  isRegion p hp := by
    obtain ⟨q, -, rfl⟩ := Multiset.mem_map.1 hp
    have hs : ∀ x, x ∈ regionSides seamOf
        (⟨{a | piece a = q}, 0, 0⟩ : ComponentData (SurfaceAtom S T Z)) ↔
          piece (sideAtom seamOf x) = q := fun x => by simp [regionSides]
    refine ⟨fun x hx => ?_, 0, ?_⟩
    · exact (hs _).2 ((hpiece x).trans ((hs x).1 hx))
    · simp [regionSides]

/-- The atoms of an upside-down surface. -/
def swapAtom {Z : Type} : SurfaceAtom S T Z → SurfaceAtom T S Z :=
  Sum.elim (inr ∘ inl) (Sum.elim inl (inr ∘ inr))

/-- A surface turned upside down, from its target to its source: its reflection in the time
direction, the adjoint of Clark, Morrison and Walker.

-/
def reverse (Y : DisorientedSurface S T) : DisorientedSurface T S where
  Seam := Y.Seam
  seamOf m := Y.seamOf m.swap
  card_ends_le z := by
    refine le_of_eq_of_le ?_ (Y.card_ends_le z)
    exact Finset.card_equiv (Equiv.sumComm _ _) (by simp)
  card_entries_eq z := by
    have h : ∀ b, (Finset.univ.filter fun m => Y.seamOf m.swap = z ∧ isEntry T S m = b).card =
        (Finset.univ.filter fun m => Y.seamOf m = z ∧ isEntry S T m = !b).card := fun b =>
      Finset.card_equiv (Equiv.sumComm _ _) fun m => Finset.mem_filter.trans
        (Iff.trans (by rcases m with m | m <;> cases b <;> simp [isEntry]) Finset.mem_filter.symm)
    rw [h, h]
    exact (Y.card_entries_eq z).symm
  regions := Y.regions.map (ComponentData.map swapAtom)
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_)
      (Y.countP_eq_one (swapAtom a))
    simp only [ComponentData.map_boundary, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases b with b | b | b <;> exact hb
    · intro h
      exact ⟨_, h, by rcases a with a | a | a <;> rfl⟩
  isRegion p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    refine (Y.isRegion q hq).map (k := Prod.map Sum.swap id)
      (Function.LeftInverse.injective (g := swapAtom) ?_)
      (Sum.swap_leftInverse.injective.prodMap Function.injective_id)
      (fun x => by rcases x with ⟨m | m, b⟩ <;> rfl)
      (fun x => by rcases x with ⟨m | m, b⟩ <;> simp [boundaryInterval])
      fun y _ _ => ⟨(y.1.swap, y.2), by simp⟩
    rintro (a | a | a) <;> rfl

end DisorientedSurface

namespace DisorientedSurface

/-- A surface carried along relabellings of its ends. -/
def relabel (Y : DisorientedSurface S T) (α : Relabelling S S') (β : Relabelling T T') :
    DisorientedSurface S' T' where
  Seam := Y.Seam
  seamOf m := Y.seamOf (Sum.map α.mark.symm β.mark.symm m)
  card_ends_le z := by
    refine le_of_eq_of_le ?_ (Y.card_ends_le z)
    exact Finset.card_equiv (α.mark.symm.sumCongr β.mark.symm) (by simp)
  card_entries_eq z := by
    have h : ∀ b, (Finset.univ.filter fun m =>
        Y.seamOf (Sum.map α.mark.symm β.mark.symm m) = z ∧ isEntry S' T' m = b).card =
        (Finset.univ.filter fun m => Y.seamOf m = z ∧ isEntry S T m = b).card := fun b =>
      Finset.card_equiv (α.mark.symm.sumCongr β.mark.symm) fun m =>
        Finset.mem_filter.trans (Iff.trans (by
          rcases m with m | m
          · obtain ⟨m, rfl⟩ := α.mark.surjective m; simp [isEntry, α.isSink_mark]
          · obtain ⟨m, rfl⟩ := β.mark.surjective m; simp [isEntry, β.isSink_mark])
          Finset.mem_filter.symm)
    rw [h, h]
    exact Y.card_entries_eq z
  regions := Y.regions.map (ComponentData.map (Sum.map α.circle (Sum.map β.circle id)))
  countP_eq_one a := by
    rw [Multiset.countP_map, ← Multiset.countP_eq_card_filter]
    refine Eq.trans (Multiset.countP_congr rfl fun p _ => propext ?_)
      (Y.countP_eq_one (Sum.map α.circle.symm (Sum.map β.circle.symm id) a))
    simp only [ComponentData.map_boundary, Finset.mem_image]
    constructor
    · rintro ⟨b, hb, rfl⟩
      rcases b with b | b | b <;> simpa using hb
    · intro h
      exact ⟨_, h, by rcases a with a | a | a <;> simp⟩
  isRegion p hp := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    refine (Y.isRegion q hq).map (k := Prod.map (Sum.map α.mark β.mark) id)
      (α.circle.injective.sumMap (β.circle.injective.sumMap Function.injective_id))
      ((α.mark.injective.sumMap β.mark.injective).prodMap Function.injective_id)
      (fun x => by rcases x with ⟨m | m, b⟩ <;> simp [sideAtom])
      (fun x => by
        rcases x with ⟨m | m, b⟩
        · simp [boundaryInterval, α.interval_mark (m, b)]
        · simp [boundaryInterval, β.interval_mark (m, b)])
      fun y _ _ => ⟨(Sum.map α.mark.symm β.mark.symm y.1, y.2), by
        rcases y with ⟨m | m, b⟩ <;> simp⟩

/-- The atoms of the left surface of a juxtaposition. -/
def leftAtom {Z Z' : Type} :
    SurfaceAtom S T Z → SurfaceAtom (DisorientedSmoothing.disjointUnion S S')
      (DisorientedSmoothing.disjointUnion T T') (Z ⊕ Z') :=
  Sum.map inl (Sum.map inl (Prod.map inl id))

/-- The atoms of the right surface of a juxtaposition. -/
def rightAtom {Z Z' : Type} :
    SurfaceAtom S' T' Z' → SurfaceAtom (DisorientedSmoothing.disjointUnion S S')
      (DisorientedSmoothing.disjointUnion T T') (Z ⊕ Z') :=
  Sum.map inr (Sum.map inr (Prod.map inr id))

/-- Two surfaces put side by side, as a surface between the disjoint unions of their ends.

-/
def sideBySide (Y : DisorientedSurface S T) (Y' : DisorientedSurface S' T') :
    DisorientedSurface (DisorientedSmoothing.disjointUnion S S')
      (DisorientedSmoothing.disjointUnion T T') where
  Seam := Y.Seam ⊕ Y'.Seam
  seamOf := Sum.elim (Sum.map (fun m => Y.seamOf (inl m)) fun m => Y'.seamOf (inl m))
    (Sum.map (fun m => Y.seamOf (inr m)) fun m => Y'.seamOf (inr m))
  card_ends_le := by
    rintro (z | z)
    · refine le_of_eq_of_le ?_ (Y.card_ends_le z)
      refine (Finset.card_bij (fun m _ => Sum.map inl inl m) ?_ ?_ ?_).symm
      · rintro (m | m) h <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩ <;>
          simpa using (Finset.mem_filter.1 h).2
      · rintro (m | m) _ (m' | m') _ h <;> simpa using h
      · rintro ((m | m) | (m | m)) h <;> replace h := (Finset.mem_filter.1 h).2 <;> simp at h
        exacts [⟨inl m, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩,
          ⟨inr m, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩]
    · refine le_of_eq_of_le ?_ (Y'.card_ends_le z)
      refine (Finset.card_bij (fun m _ => Sum.map inr inr m) ?_ ?_ ?_).symm
      · rintro (m | m) h <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩ <;>
          simpa using (Finset.mem_filter.1 h).2
      · rintro (m | m) _ (m' | m') _ h <;> simpa using h
      · rintro ((m | m) | (m | m)) h <;> replace h := (Finset.mem_filter.1 h).2 <;> simp at h
        exacts [⟨inl m, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩,
          ⟨inr m, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩, rfl⟩]
  card_entries_eq := by
    rintro (z | z)
    · refine Eq.trans ?_ ((Y.card_entries_eq z).trans ?_)
      on_goal 1 => symm
      all_goals
        refine Finset.card_bij (fun m _ => Sum.map inl inl m) ?_ ?_ ?_
        · rintro (m | m) h <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩ <;>
            simpa [isEntry] using (Finset.mem_filter.1 h).2
        · rintro (m | m) _ (m' | m') _ h <;> simpa using h
        · rintro ((m | m) | (m | m)) h <;> replace h := (Finset.mem_filter.1 h).2 <;>
            simp [isEntry] at h
          exacts [⟨inl m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [isEntry] using h⟩, rfl⟩,
            ⟨inr m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [isEntry] using h⟩, rfl⟩]
    · refine Eq.trans ?_ ((Y'.card_entries_eq z).trans ?_)
      on_goal 1 => symm
      all_goals
        refine Finset.card_bij (fun m _ => Sum.map inr inr m) ?_ ?_ ?_
        · rintro (m | m) h <;> refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩ <;>
            simpa [isEntry] using (Finset.mem_filter.1 h).2
        · rintro (m | m) _ (m' | m') _ h <;> simpa using h
        · rintro ((m | m) | (m | m)) h <;> replace h := (Finset.mem_filter.1 h).2 <;>
            simp [isEntry] at h
          exacts [⟨inl m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [isEntry] using h⟩, rfl⟩,
            ⟨inr m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simpa [isEntry] using h⟩, rfl⟩]
  regions := Y.regions.map (ComponentData.map leftAtom) +
    Y'.regions.map (ComponentData.map rightAtom)
  countP_eq_one a := by
    rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter]
    rcases a with (a | a) | (a | a) | ⟨a | a, b⟩ <;>
      simp [leftAtom, rightAtom, Y.countP_eq_one, Y'.countP_eq_one]
  isRegion p hp := by
    rcases Multiset.mem_add.1 hp with hp | hp <;> obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
    · refine (Y.isRegion q hq).map (k := Prod.map (Sum.map inl inl) id)
        (inl_injective.sumMap (inl_injective.sumMap (inl_injective.prodMap Function.injective_id)))
        ((inl_injective.sumMap inl_injective).prodMap Function.injective_id)
        (fun x => by rcases x with ⟨m | m, b⟩ <;> rfl)
        (fun x => by rcases x with ⟨m | m, b⟩ <;> simp [boundaryInterval]) ?_
      rintro ⟨(m | m) | (m | m), b⟩ (a | a | a) h <;>
        simp [leftAtom, sideAtom, Prod.map, Prod.ext_iff] at h
      exacts [⟨(inl m, b), rfl⟩, ⟨(inr m, b), rfl⟩]
    · refine (Y'.isRegion q hq).map (k := Prod.map (Sum.map inr inr) id)
        (inr_injective.sumMap (inr_injective.sumMap (inr_injective.prodMap Function.injective_id)))
        ((inr_injective.sumMap inr_injective).prodMap Function.injective_id)
        (fun x => by rcases x with ⟨m | m, b⟩ <;> rfl)
        (fun x => by rcases x with ⟨m | m, b⟩ <;> simp [boundaryInterval]) ?_
      rintro ⟨(m | m) | (m | m), b⟩ (a | a | a) h <;>
        simp [rightAtom, sideAtom, Prod.map, Prod.ext_iff] at h
      exacts [⟨(inl m, b), rfl⟩, ⟨(inr m, b), rfl⟩]

end DisorientedSurface

end Canon.ClarkMorrisonWalker
