import Canon.Other.Proofs.Lemmas.Topology.DeckGroup
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLifts

/-!
# Sides of the translates of a point

In the universal covering the translates of two points lie on the same side of a lifted plane, up
to finitely many of them: a path between the points has finitely many translates meeting the
lifted plane. So which intersections of two sides hold infinitely many translates does not depend
on the point, nor does it change for the union of finitely many orbits.

## Main results

* `Canon.RegionLifts.LevelPieces.finite_sideAt_ne`
* `Canon.RegionLifts.LevelPieces.finite_iff_of_orbits`
-/

noncomputable section

open Set Filter Topology
open scoped unitInterval

namespace Canon.RegionLifts.LevelPieces

variable {F X E : Type*} [TopologicalSpace F] [TopologicalSpace X] [TopologicalSpace E] {n : ℕ}
  (D : LevelPieces F X n) {p : E → X} (hp : IsCoveringMap p)

/-- The covering moves are free. -/
lemma eq_of_smul_eq [PreconnectedSpace E] (hp : IsCoveringMap p) {g g' : deckTransformations p}
    {z : E} (h : g • z = g' • z) : g = g' :=
  Subtype.ext (Homeomorph.ext (congrFun (hp.eq_of_comp_eq g.1.continuous g'.1.continuous
    (funext fun y => (g.2 y).trans (g'.2 y).symm) z h)))

variable [T2Space X] [SimplyConnectedSpace E]

/-- Only finitely many translates of a compact set meet a lifted plane. -/
theorem finite_translates_meeting (e : D.Edge p) {K : Set E} (hK : IsCompact K) :
    {g : deckTransformations p | ∃ x ∈ K, g • x ∈ range (D.discLift hp e)}.Finite := by
  let pull : deckTransformations p → C(Plane, E) := fun g =>
    (⟨g⁻¹.1, g⁻¹.1.continuous⟩ : C(E, E)).comp (D.discLift hp e)
  refine ((PlaneLifts.finite_meeting hp (D.isClosedEmbedding_disc e.1) hK).preimage
    (f := pull) fun g _ g' _ h => ?_).subset ?_
  · obtain ⟨w, -⟩ := D.name_mem_discLift hp e
    exact inv_injective (eq_of_smul_eq hp (z := D.discLift hp e w)
      (congrArg (fun f : C(Plane, E) => f w) h))
  · rintro g ⟨x, hx, w, hw⟩
    refine ⟨funext fun u => (g⁻¹.2 _).trans (congrFun (D.comp_discLift hp e) u), x, ⟨w, ?_⟩, hx⟩
    show g⁻¹ • D.discLift hp e w = x
    rw [hw, inv_smul_smul]

/-- The translates of two points lie on different sides of a lifted plane only finitely often. -/
theorem finite_sideAt_ne (e : D.Edge p) (a b : E) :
    {g : deckTransformations p | D.sideAt hp e (g • a) ≠ D.sideAt hp e (g • b)}.Finite := by
  set α := PathConnectedSpace.somePath a b
  refine (D.finite_translates_meeting hp e (isCompact_range α.continuous)).subset fun g hg => ?_
  by_contra hno
  refine hg (D.sideAt_eq_of_joinedIn hp e ⟨α.map g.1.continuous, fun t ht => ?_⟩)
  exact hno ⟨α t, mem_range_self t, ht⟩

/-- The translates of a point with given sides of two lifted planes. -/
def quadrantAt (c : E) (e : D.Edge p) (a : Bool) (f : D.Edge p) (b : Bool) :
    Set (deckTransformations p) :=
  {g | D.sideAt hp e (g • c) = a ∧ D.sideAt hp f (g • c) = b}

/-- Whether infinitely many translates have given sides does not depend on the point. -/
theorem finite_quadrantAt_of_finite {c d : E} {e f : D.Edge p} {a b : Bool}
    (h : (D.quadrantAt hp c e a f b).Finite) : (D.quadrantAt hp d e a f b).Finite := by
  refine ((h.union (D.finite_sideAt_ne hp e c d)).union (D.finite_sideAt_ne hp f c d)).subset ?_
  rintro g ⟨h1, h2⟩
  by_contra hno
  simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hno
  exact hno.1.1 ⟨hno.1.2.trans h1, hno.2.trans h2⟩

variable [LocallyPathConnectedSpace E]

/-- For the points over finitely many points of the base, the intersection of two sides is finite
exactly when it holds finitely many translates of any one point. -/
theorem finite_iff_of_orbits {ι : Type*} [Finite ι] [Nonempty ι] {W : Type*} (pos : W → E)
    (hpos : Function.Injective pos) (z : ι → E) (hz : ∀ w, ∃ i, p (pos w) = p (z i))
    (hsurj : ∀ i (g : deckTransformations p), ∃ w, pos w = g • z i) (c : E) {e f : D.Edge p}
    {a b : Bool} :
    {w | D.sideAt hp e (pos w) = a ∧ D.sideAt hp f (pos w) = b}.Finite ↔
      (D.quadrantAt hp c e a f b).Finite := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    refine D.finite_quadrantAt_of_finite hp (c := z i) (((h.image pos).preimage
      (f := fun g : deckTransformations p => g • z i)
      fun g _ g' _ hg => eq_of_smul_eq hp hg).subset ?_)
    rintro g ⟨h1, h2⟩
    obtain ⟨w, hw⟩ := hsurj i g
    exact ⟨w, ⟨hw.symm ▸ h1, hw.symm ▸ h2⟩, hw⟩
  · refine Finite.of_finite_image ((finite_iUnion fun i : ι =>
      (D.finite_quadrantAt_of_finite hp (d := z i) h).image (· • z i)).subset ?_) hpos.injOn
    rintro _ ⟨w, ⟨h1, h2⟩, rfl⟩
    obtain ⟨i, hi⟩ := hz w
    obtain ⟨g, hg⟩ := exists_deckTransformation_apply_eq hp hi
    exact mem_iUnion.2 ⟨i, g, ⟨hg.symm ▸ h1, hg.symm ▸ h2⟩, hg⟩

end Canon.RegionLifts.LevelPieces
