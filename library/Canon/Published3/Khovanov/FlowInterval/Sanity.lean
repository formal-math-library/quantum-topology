/-
Tests for the intervals of the Khovanov flow category.
-/
import Canon.Published3.Khovanov.FlowInterval
import Canon.Khovanov.BurnsideFunctor
import Canon.Lemmas.Diagram.ExampleCodes
import Canon.Lemmas.Diagram.ExamplePlanar
import Canon.Lemmas.Khovanov.BurnsideExists

/-!
# Tests for the intervals of the Khovanov flow category

The intervals over one face of the cube are listed for two diagrams: for two overlapping circles,
whose face is a ladybug configuration and carries two intervals, and for a diagram whose face is
none.  For every planar code each chain along one side of a face is the end of exactly one
interval, as it must be in a compact 1-manifold whose intervals join the two sides.  Finally the
intervals are compared with the Khovanov functor to the Burnside category.
-/

namespace Published3

namespace FlowIntervalSanity

open Diagram Diagram.Example KhovanovB CategoryTheory

instance (D : PD) (s : D.State) (a b : D.Crossing) (w : D.Circle s → Bool)
    (x : D.Circle (Function.update s a true) → Bool)
    (y : D.Circle (Function.update s b true) → Bool) (z : EnhancedState D) :
    Decidable (IsFlowInterval D s a b w x y z) := by
  unfold IsFlowInterval
  infer_instance

/-- Two round circles, one lying over the other: the code of the Hopf diagram with the crossing `0`
changed. -/
def overlap : PD :=
  (⟨2, hopfEdge, hopfEdge_edge, hopfEdge_ne, PD.overOfOdd fun _ => true, PD.overOfOdd_rot _,
    0⟩ : PD).crossingChange (0 : Fin 2)

/-- A diagram of the unknot with two curls: the code of the two-crossing diagram of the unknot with
the crossing `0` changed. -/
def curls : PD :=
  (⟨2, twoCrossingUnknotEdge, twoCrossingUnknotEdge_edge, twoCrossingUnknotEdge_ne,
    PD.overOfOdd fun _ => true, PD.overOfOdd_rot _, 0⟩ : PD).crossingChange (0 : Fin 2)

/-- Value. Two overlapping circles, from the generator `x₋` over the state `11` to the generator
`x₊` over the state `00`: the chain through `x` and the chain through `y` are the ends of one
interval exactly when `x` takes two values and agrees with `y` on the circles that the right pair
matches. -/
theorem isFlowInterval_overlap (a b : overlap.Crossing) (hab : a < b)
    (x : overlap.Circle (Function.update (fun _ => false) a true) → Bool)
    (y : overlap.Circle (Function.update (fun _ => false) b true) → Bool) :
    IsFlowInterval overlap (fun _ => false) a b (fun _ => false) x y
        ⟨fun _ => true, fun _ => true⟩ ↔
      x (overlap.dartCircle _ (a, 0)) ≠ x (overlap.dartCircle _ (a, 2)) ∧
        x (overlap.dartCircle _ (a, 0)) = y (overlap.dartCircle _ (b, 1)) ∧
        x (overlap.dartCircle _ (a, 2)) = y (overlap.dartCircle _ (b, 3)) := by
  revert a b
  decide +kernel

/-- Value. Between these two generators of two overlapping circles there are two intervals. -/
theorem card_isFlowInterval_overlap (a b : overlap.Crossing) (hab : a < b) :
    Nat.card {p : (overlap.Circle (Function.update (fun _ => false) a true) → Bool) ×
        (overlap.Circle (Function.update (fun _ => false) b true) → Bool) //
      IsFlowInterval overlap (fun _ => false) a b (fun _ => false) p.1 p.2
        ⟨fun _ => true, fun _ => true⟩} = 2 := by
  rw [Nat.card_eq_fintype_card]
  revert a b
  decide +kernel

/-- Value. On the diagram `curls`, whose surgery arcs do not alternate, no two generators over the
states `00` and `11` have more than one interval between them, and some have one. -/
theorem card_isFlowInterval_curls (a b : curls.Crossing) (hab : a < b) :
    (∀ w l, Nat.card {p : (curls.Circle (Function.update (fun _ => false) a true) → Bool) ×
        (curls.Circle (Function.update (fun _ => false) b true) → Bool) //
      IsFlowInterval curls (fun _ => false) a b w p.1 p.2 ⟨fun _ => true, l⟩} ≤ 1) ∧
    ∃ w l, Nat.card {p : (curls.Circle (Function.update (fun _ => false) a true) → Bool) ×
        (curls.Circle (Function.update (fun _ => false) b true) → Bool) //
      IsFlowInterval curls (fun _ => false) a b w p.1 p.2 ⟨fun _ => true, l⟩} = 1 := by
  simp only [Nat.card_eq_fintype_card]
  revert a b
  decide +kernel

/-- Property. For a planar code the two sides of the face can be exchanged. -/
theorem isFlowInterval_symm {D : PD} (hD : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    {w : D.Circle s → Bool} {x : D.Circle (Function.update s a true) → Bool}
    {y : D.Circle (Function.update s b true) → Bool} {z : EnhancedState D}
    (h : IsFlowInterval D s a b w x y z) : IsFlowInterval D s b a w y x z := by
  obtain ⟨hab, hx, hy, hl⟩ := h
  refine ⟨hab.symm, hy, hx, ?_⟩
  rintro ⟨-, hb, ha, hba, hne⟩ Z₁ Z₂ hZ
  have hne' := LadybugFace.ne_swap hD hab.symm hb ha hba hne
  have hba' (i j : ZMod 4) := (hba j i).symm
  exact (hl ⟨hab, ha, hb, hba', hne'⟩ Z₂ Z₁
    ((LadybugFace.matched_symm hD hab ha hb hba' hne' Z₂ Z₁).2 hZ)).symm

/-- Link. A Khovanov functor to the Burnside category has bijections from its sets to the Khovanov
generators for which two pairs of composable elements, one on each side of a face, have the same
composite exactly when they have the same ends and the chains of their generators are the two ends
of one interval. -/
theorem exists_mapComp_eq_iff_isFlowInterval {D : PD} (hD : D.IsPlanar) {o : D.Orientation}
    {J : Set ℤ} {F : StrictlyUnitaryLaxFunctor (LocallyDiscrete (Burnside.Cube D.numCrossings))
      Burnside.FiniteSet.{0}} (hF : IsBurnsideFunctor D o J F) :
    ∃ e : ∀ s : D.State, (F.obj ⟨⟨s⟩⟩).carrier ≃
      {l : D.Circle s → Bool //
        (EnhancedState.mk s l).qDegree + (Finset.univ.filter fun c => D.sign o c = 1).card -
          2 * (Finset.univ.filter fun c => D.sign o c = -1).card ∈ J},
    ∀ (s : D.State) (a b : D.Crossing), a ≠ b → s a = false → s b = false →
      ∀ (f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩)
        (f₂ : (⟨⟨Function.update s a true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩)
        (g₂ : (⟨⟨Function.update s b true⟩⟩ :
            LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩)
        (p : (F.map f₁ ≫ F.map f₂).carrier) (q : (F.map g₁ ≫ F.map g₂).carrier),
        (F.mapComp f₁ f₂).toEquiv p = (F.mapComp g₁ g₂).toEquiv q ↔
          (F.map f₁).source p.1.2 = (F.map g₁).source q.1.2 ∧
            (F.map f₂).target p.1.1 = (F.map g₂).target q.1.1 ∧
            IsFlowInterval D s a b (e _ ((F.map f₂).target p.1.1)).1
              (e _ ((F.map f₁).target p.1.2)).1 (e _ ((F.map g₁).target q.1.2)).1
              ⟨_, (e _ ((F.map f₁).source p.1.2)).1⟩ := by
  obtain ⟨e, hedge, hface⟩ := hF
  refine ⟨e, fun s a b hab hsa hsb f₁ f₂ g₁ g₂ p q => ?_⟩
  have hba : Function.update s b true a = false := by rwa [Function.update_of_ne hab]
  have hab' : Function.update s a true b = false := by rwa [Function.update_of_ne hab.symm]
  have htop : Function.update (Function.update s a true) b true =
      Function.update (Function.update s b true) a true := Function.update_comm hab true true s
  refine (mapComp_eq_iff_of_clauses hD hedge hface hab hsa hsb f₁ f₂ g₁ g₂ p q).trans ?_
  refine and_congr_right fun h1 => and_congr_right fun h2 => ⟨fun h3 => ⟨hab, ?_, ?_, h3⟩,
    fun h => h.2.2.2⟩
  · refine ⟨?_, incidence_ne_zero_of_edges hedge hab' rfl f₁ p.1.2⟩
    have h := incidence_ne_zero_of_edges hedge hsa rfl f₂ p.1.1
    rwa [← p.2] at h
  · constructor
    · have h := incidence_ne_zero_of_edges hedge hsb rfl g₂ q.1.1
      rw [← q.2, ← h2] at h
      exact h
    · have h := incidence_ne_zero_of_edges hedge hba htop g₁ q.1.2
      rw [← h1] at h
      exact h

/-- Property. For a planar code every chain along one side of a face is an end of exactly one
interval. -/
theorem existsUnique_isFlowInterval {D : PD} (hD : D.IsPlanar) {s : D.State} {a b : D.Crossing}
    (hab : a ≠ b) (hsa : s a = false) (hsb : s b = false) {w : D.Circle s → Bool}
    {x : D.Circle (Function.update s a true) → Bool}
    {l : D.Circle (Function.update (Function.update s a true) b true) → Bool}
    (hw : differentialCoeff D ⟨_, x⟩ ⟨s, w⟩ ≠ 0) (hx : differentialCoeff D ⟨_, l⟩ ⟨_, x⟩ ≠ 0) :
    ∃! y, IsFlowInterval D s a b w x y ⟨_, l⟩ := by
  have hba : Function.update s b true a = false := by rwa [Function.update_of_ne hab]
  have hab' : Function.update s a true b = false := by rwa [Function.update_of_ne hab.symm]
  have htop : Function.update (Function.update s a true) b true =
      Function.update (Function.update s b true) a true := Function.update_comm hab true true s
  obtain ⟨F, e, hedge, hface⟩ := exists_cubeFunctor_of_isPlanar hD (fun _ _ => True)
    fun _ _ _ _ _ _ _ => trivial
  have hle (t : D.State) (c : D.Crossing) (i : D.Crossing) : t i ≤ Function.update t c true i := by
    rcases eq_or_ne i c with rfl | h
    · simp
    · simp [Function.update_of_ne h]
  let f₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s a true⟩⟩ :=
    ⟨⟨⟨hle _ b⟩⟩⟩
  let f₂ : (⟨⟨Function.update s a true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩ := ⟨⟨⟨hle s a⟩⟩⟩
  let g₁ : (⟨⟨Function.update (Function.update s a true) b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨Function.update s b true⟩⟩ :=
    ⟨⟨⟨fun i => (hle _ a i).trans (congrFun htop i).ge⟩⟩⟩
  let g₂ : (⟨⟨Function.update s b true⟩⟩ :
      LocallyDiscrete (Burnside.Cube D.numCrossings)) ⟶ ⟨⟨s⟩⟩ := ⟨⟨⟨hle s b⟩⟩⟩
  have hcard₂ := (hedge s a hsa f₂ ((e _).symm ⟨x, trivial⟩) ((e _).symm ⟨w, trivial⟩)).trans
    (if_neg (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hw))
  have hcard₁ := (hedge _ b hab' f₁ ((e _).symm ⟨l, trivial⟩) ((e _).symm ⟨x, trivial⟩)).trans
    (if_neg (by rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; exact hx))
  obtain ⟨⟨t₂, hs₂, ht₂⟩⟩ := (Nat.card_eq_one_iff_unique.1 hcard₂).2
  obtain ⟨⟨t₁, hs₁, ht₁⟩⟩ := (Nat.card_eq_one_iff_unique.1 hcard₁).2
  let p : (F.map f₁ ≫ F.map f₂).carrier := ⟨(t₂, t₁), ht₁.trans hs₂.symm⟩
  obtain ⟨q, hq⟩ := (F.mapComp g₁ g₂).toEquiv.surjective ((F.mapComp f₁ f₂).toEquiv p)
  obtain ⟨h1, h2, h3⟩ :=
    (mapComp_eq_iff_of_clauses hD hedge hface hab hsa hsb f₁ f₂ g₁ g₂ p q).1 hq.symm
  have hex : (e _ ((F.map f₁).target t₁)).1 = x := by rw [ht₁, Equiv.apply_symm_apply]
  have hy := incidence_ne_zero_of_edges hedge hsb rfl g₂ q.1.1
  have hl := incidence_ne_zero_of_edges hedge hba htop g₁ q.1.2
  rw [← q.2, ← h2, ht₂, Equiv.apply_symm_apply] at hy
  rw [← h1, hs₁, Equiv.apply_symm_apply] at hl
  refine ⟨(e _ ((F.map g₁).target q.1.2)).1, ⟨hab, ⟨hw, hx⟩, ⟨hy, hl⟩, fun h Z₁ Z₂ hZ =>
    (congrFun hex Z₁).symm.trans (h3 h Z₁ Z₂ hZ)⟩, ?_⟩
  rintro y ⟨-, -, ⟨hy', hl'⟩, hm⟩
  refine mid_eq_of_incidence hD hab hsa hsb htop hy' hy hl' hl fun h => ?_
  have hi : D.smooth s (a, if D.isOver (a, 0) then (1 : ZMod 4) else 0) =
      (a, (if D.isOver (a, 0) then (1 : ZMod 4) else 0) + 1) :=
    (LadybugFace.smooth_eq_succ_iff s a _).2 ((D.isOver_under a).trans hsa.symm)
  exact ⟨_, (hm h _ _ ⟨_, hi, rfl, rfl⟩).symm.trans
    ((congrFun hex _).symm.trans (h3 h _ _ ⟨_, hi, rfl, rfl⟩))⟩

end FlowIntervalSanity

end Published3
