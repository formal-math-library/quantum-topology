import Canon.Lemmas.HigherCat.WeakEquivalence
import Canon.Lemmas.Tangle.Higher.Colimit.EquivalenceCriterion
import Canon.Bridge.Proofs.HigherCat.WeakEquivalence
import Canon.TangleGeneral.Generation.Proofs.Arc.Stages

/-!
# The turns of framed arcs are a homotopy equivalence

Framed arcs read as turns with smooth directions, and every such family is read, after waiting,
from its standard straight arc. The three stages join a framed arc to the standard arc of its
turn, so the reading is a homotopy equivalence onto the turns with smooth directions.

## Main definitions

* `TangleGeneral.Generation.arcTurns`: the reading into turns with smooth directions.
* `TangleGeneral.Generation.arcModel`: the standard arcs as a simplicial map.

## Main results

* `TangleGeneral.Generation.isWeakEquivalence_arcTurns`, `isWeakEquivalence_arcRead`: the reading
  is a weak equivalence.
-/

open CategoryTheory Opposite Metric Function HigherBord HigherTangle HigherCat
open HigherTangle.Bridge (cylinderMap ι₀_cylinderMap ι₁_cylinderMap)

noncomputable section

namespace TangleGeneral.Generation

variable {k : ℕ} (K : Fin (k + 1) → ℕ) (c : ∀ i, Fin (K i)) (up : Bool)

/-- The reading of framed arcs into turns with smooth directions. -/
def arcTurns : arcSet K c up ⟶ (smoothTurnSet 0 k : SSet.{0}) :=
  SSet.Subcomplex.lift (arcRead K c up) (by
    rintro L _ ⟨A, rfl⟩
    exact (A : FramedArc K c up L.unop.len).isSmooth_startVector_turn)

/-- The reading is the one into all turns. -/
theorem arcTurns_ι : arcTurns K c up ≫ (smoothTurnSet 0 k).ι = arcRead K c up :=
  rfl

/-- The turns of a simplex of turns with smooth directions. -/
def turnsVal {L : SimplexCategoryᵒᵖ} (γ : (smoothTurnSet 0 k : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, Turn 0 k) :=
  γ.1

/-- **The standard arcs.** -/
def arcModel : (smoothTurnSet 0 k : SSet.{0}) ⟶ arcSet K c up where
  app L := TypeCat.ofHom fun γ =>
    FramedArc.model (turnsVal γ) (FramedArc.isSmooth_startVec γ.2)
  naturality L L' f := by
    ext γ : 3
    exact (FramedArc.spatial_model (K := K) (c := c) (up := up) f.unop.toOrderHom
      (turnsVal γ) (FramedArc.isSmooth_startVec γ.2) fun s => rfl).symm

/-- The map of framed arcs of a stage. -/
def stageMap (H : ∀ {l : ℕ}, (Fin (l + 1) → ℝ) → FramedArc K c up l → FramedArc K c up l)
    (hH : ∀ {l m : ℕ} (φ : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
      (A : FramedArc K c up l), (H w A).spatial φ = H (w ∘ φ) (A.spatial φ))
    (a : ℝ) : arcSet K c up ⟶ arcSet K c up where
  app _ := TypeCat.ofHom fun A => H (fun _ => a) A
  naturality L L' f := by
    ext A : 3
    exact (hH f.unop.toOrderHom (fun _ => a) A).symm

/-- The ends of a stage are homotopic. -/
theorem mk_stageMap_zero
    (H : ∀ {l : ℕ}, (Fin (l + 1) → ℝ) → FramedArc K c up l → FramedArc K c up l)
    (hH : ∀ {l m : ℕ} (φ : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
      (A : FramedArc K c up l), (H w A).spatial φ = H (w ∘ φ) (A.spatial φ)) :
    HomotopyClass.mk (stageMap K c up H hH 0) = HomotopyClass.mk (stageMap K c up H hH 1) := by
  have hn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (A : (arcSet K c up).obj L)
      (w : Fin (L.unop.len + 1) → ℝ), (arcSet K c up).map f (H w A) =
        H (w ∘ f.unop.toOrderHom) ((arcSet K c up).map f A) :=
    fun f A w => hH f.unop.toOrderHom w A
  exact HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap (X := arcSet K c up) (Y := arcSet K c up) (fun L A w => H w A) hn
      h₀ := ι₀_cylinderMap _ hn fun _ _ => rfl
      h₁ := ι₁_cylinderMap _ hn fun _ _ => rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- Every framed arc deforms to the standard arc of its turn. -/
theorem mk_arcTurns_arcModel :
    HomotopyClass.mk (arcTurns K c up ≫ arcModel K c up) = HomotopyClass.mk (𝟙 _) := by
  have h₁ := mk_stageMap_zero K c up (fun w A => A.waitStage w)
    fun φ w A => A.spatial_waitStage w φ
  have h₂ := mk_stageMap_zero K c up (fun w A => A.zoomStage w)
    fun φ w A => A.spatial_zoomStage w φ
  have h₃ := mk_stageMap_zero K c up (fun w A => A.straightStage w)
    fun φ w A => A.spatial_straightStage w φ
  have e₀ : stageMap K c up (fun w A => A.waitStage w)
      (fun φ w A => A.spatial_waitStage w φ) 0 = 𝟙 _ := by
    ext L A
    exact FramedArc.waitStage_zero A
  have e₁ : stageMap K c up (fun w A => A.waitStage w) (fun φ w A => A.spatial_waitStage w φ) 1 =
      stageMap K c up (fun w A => A.zoomStage w) (fun φ w A => A.spatial_zoomStage w φ) 0 := by
    ext L A
    exact FramedArc.waitStage_one_eq A
  have e₂ : stageMap K c up (fun w A => A.zoomStage w) (fun φ w A => A.spatial_zoomStage w φ) 1 =
      stageMap K c up (fun w A => A.straightStage w)
        (fun φ w A => A.spatial_straightStage w φ) 0 := by
    ext L A
    exact FramedArc.zoomStage_one_eq A
  have e₃ : stageMap K c up (fun w A => A.straightStage w)
      (fun φ w A => A.spatial_straightStage w φ) 1 = arcTurns K c up ≫ arcModel K c up := by
    ext L A
    exact FramedArc.straightStage_one_eq A
  rw [← e₃, ← h₃, ← e₂, ← h₂, ← e₁, ← h₁, e₀]

/-- Waiting keeps the starts of turns. -/
def waitTurn {l : ℕ} (w : Fin (l + 1) → ℝ) (γ : C(ExtSimplex l, Turn 0 k)) :
    C(ExtSimplex l, Turn 0 k) :=
  let L := (waitPath ⟨ExtSimplex.stepTime w, (isSmooth_stepTime w).continuous⟩
    (⟨fun p => (γ p.1).1 p.2, ((continuous_subtype_val.comp γ.continuous).comp
      continuous_fst).eval continuous_snd⟩ :
        C(ExtSimplex l × unitInterval,
          sphere (0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) 1))).curry
  ⟨fun s => ⟨L s, by simpa [L, waitTime_zero (stepTime_mem w s).1] using (γ s).2.1,
    by simpa [L, waitTime_one] using (γ s).2.2⟩, L.continuous.subtype_mk _⟩

/-- Waiting keeps the starting direction. -/
theorem startVector_waitTurn {l : ℕ} (w : Fin (l + 1) → ℝ) (γ : C(ExtSimplex l, Turn 0 k))
    (s : ExtSimplex l) : startVector (waitTurn w γ s) = startVector (γ s) := by
  simp [startVector, waitTurn, Turn.start, waitTime_zero (stepTime_mem w s).1]

/-- The standard arcs read as turns which have waited. -/
theorem turn_model {l : ℕ} (γ : C(ExtSimplex l, Turn 0 k))
    (hγ : ExtSimplex.IsSmooth (FramedArc.startVec γ)) (s : ExtSimplex l) (t : unitInterval) :
    ((FramedArc.model γ hγ : FramedArc K c up l).turn s).1 t = (γ s).1 (waitTime 1 t) := by
  simp only [FramedArc.turn_apply, FramedArc.model, FramedArc.ofPath]
  refine segmentPath_eq_waitPath _ _ _ _ (q := ((0 : ℝ), s)) (r := deriv squash 0)
    (deriv_squash_pos 0) ?_ t
  ext (i | i)
  · exact i.elim0
  change (Arc.velocity _ s 0) i = deriv squash 0 *
    ((γ s).1 0 : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i)
  induction i using Fin.lastCases with
  | last => simp [Arc.velocity_last, (γ s).2.1]
  | cast i =>
    rw [Arc.velocity_castSucc, Arc.deriv_line_pos]
    simp [Arc.line, standardIntervals, FramedArc.startVec, startVector, Turn.start]
    left
    ring

/-- The standard arcs read homotopically as the turns given. -/
theorem mk_arcModel_arcTurns :
    HomotopyClass.mk (arcModel K c up ≫ arcTurns K c up) = HomotopyClass.mk (𝟙 _) := by
  let H : ∀ L : SimplexCategoryᵒᵖ, (smoothTurnSet 0 k : SSet.{0}).obj L →
      (Fin (L.unop.len + 1) → ℝ) → (smoothTurnSet 0 k : SSet.{0}).obj L := fun L γ w =>
    ⟨waitTurn w (turnsVal γ), by
      have := γ.2
      change ExtSimplex.IsSmooth fun s => startVector (waitTurn w _ s)
      simp only [startVector_waitTurn]
      exact this⟩
  have hn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (γ : (smoothTurnSet 0 k : SSet.{0}).obj L)
      (w : Fin (L.unop.len + 1) → ℝ), (smoothTurnSet 0 k : SSet.{0}).map f (H L γ w) =
        H L' ((smoothTurnSet 0 k : SSet.{0}).map f γ) (w ∘ f.unop.toOrderHom) := by
    intro L L' f γ w
    refine Subtype.ext (ContinuousMap.ext fun (s : ExtSimplex L'.unop.len) =>
      Subtype.ext (ContinuousMap.ext fun t => ?_))
    change (turnsVal γ (ExtSimplex.map f.unop.toOrderHom s)).1
        (waitTime (ExtSimplex.stepTime w (ExtSimplex.map f.unop.toOrderHom s)) t) =
      (turnsVal γ (ExtSimplex.map f.unop.toOrderHom s)).1
        (waitTime (ExtSimplex.stepTime (w ∘ f.unop.toOrderHom) s) t)
    rw [ExtSimplex.stepTime_map]
  refine (HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap H hn
      h₀ := ι₀_cylinderMap H hn fun L γ =>
        Subtype.ext (ContinuousMap.ext fun (s : ExtSimplex L.unop.len) =>
        Subtype.ext (ContinuousMap.ext fun t => ?_))
      h₁ := ι₁_cylinderMap H hn fun L γ =>
        Subtype.ext (ContinuousMap.ext fun (s : ExtSimplex L.unop.len) =>
        Subtype.ext (ContinuousMap.ext fun t => ?_))
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }).symm
  · change ((turnsVal γ) s).1 (waitTime (ExtSimplex.stepTime (fun _ => 0) s) t) =
      ((turnsVal γ) s).1 t
    rw [ExtSimplex.stepTime_zero, waitTime_of_zero]
  · change ((turnsVal γ) s).1 (waitTime (ExtSimplex.stepTime (fun _ => 1) s) t) =
      ((FramedArc.model (turnsVal γ) (FramedArc.isSmooth_startVec γ.2) :
        FramedArc K c up L.unop.len).turn s).1 t
    rw [ExtSimplex.stepTime_one]
    exact (turn_model K c up (turnsVal γ) (FramedArc.isSmooth_startVec γ.2) s t).symm

/-- **Reading framed arcs is a weak equivalence onto the turns with smooth directions.** -/
theorem isWeakEquivalence_arcTurns : Canon.IsWeakEquivalence (arcTurns K c up) :=
  (Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_of_homotopyInverse _ (arcModel K c up)
    (mk_arcTurns_arcModel K c up) (mk_arcModel_arcTurns K c up))

/-- **Reading framed arcs as turns is a weak equivalence.** -/
theorem isWeakEquivalence_arcRead : Canon.IsWeakEquivalence (arcRead K c up) :=
  arcTurns_ι K c up ▸
    (isWeakEquivalence_arcTurns K c up).comp (isWeakEquivalence_smoothTurnSet_ι 0 k)

end TangleGeneral.Generation
