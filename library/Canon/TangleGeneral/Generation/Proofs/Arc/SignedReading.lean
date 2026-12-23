import Canon.TangleGeneral.Generation.Proofs.Arc.Reading

/-!
# Framed arcs with a mark which does not vanish at the extremum

The arc of a marked maximum has a mark which does not vanish on the direction at the extremum, so
it reads a turn with a sign. The marks with a given sign form a convex set, which contains the
sign times the direction: with these marks the stages of the reading of framed arcs show that
the reading with signs is a weak equivalence.

## Main definitions

* `TangleGeneral.Generation.FramedArc.markValue`: the mark on the direction at the extremum.
* `TangleGeneral.Generation.signedArcSet`: the framed arcs where it does not vanish.
* `TangleGeneral.Generation.signedArcRead`: their turns with signs.

## Main results

* `TangleGeneral.Generation.isWeakEquivalence_signedArcRead`: the reading is a weak equivalence.
-/

open CategoryTheory Opposite Metric Function HigherBord HigherTangle HigherCat
open HigherTangle.Bridge (cylinderMap ι₀_cylinderMap ι₁_cylinderMap)
open scoped Matrix

noncomputable section

namespace TangleGeneral.Generation

variable {k l m : ℕ} {K : Fin (k + 1) → ℕ} {c : ∀ i, Fin (K i)} {up : Bool}

namespace FramedArc

/-- The direction at a point of a framed arc. -/
def direction (A : FramedArc K c up l) : C(ℝ × ExtSimplex l, Fin (k + 1) → ℝ) :=
  ⟨fun q i => (A.lift (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1))) (Sum.inr i),
    continuous_pi fun _ => (PiLp.continuous_apply 2 _ _).comp (continuous_subtype_val.comp
      (A.lift.continuous.comp (continuous_id.prodMk continuous_const)))⟩

/-- The direction has length one. -/
theorem direction_dotProduct_self (A : FramedArc K c up l) (q : ℝ × ExtSimplex l) :
    A.direction q ⬝ᵥ A.direction q = 1 := by
  have h := EuclideanSpace.norm_sq_eq
    (A.lift (q, 0) : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
  rw [norm_eq_of_mem_sphere, one_pow, Fintype.sum_sum_type] at h
  simpa [direction, dotProduct, ← sq] using h.symm

/-- **The mark on the direction at the extremum.** -/
def markValue (A : FramedArc K c up l) : C(ExtSimplex l, ℝ) :=
  ⟨fun s => A.mark (0, s) ⬝ᵥ A.direction (0, s),
    (A.mark.continuous.comp (continuous_const.prodMk continuous_id)).dotProduct
      (A.direction.continuous.comp (continuous_const.prodMk continuous_id))⟩

/-- The value over a map of vertex sets. -/
theorem markValue_spatial (φ : Fin (m + 1) → Fin (l + 1)) (A : FramedArc K c up l)
    (s : ExtSimplex m) : (A.spatial φ).markValue s = A.markValue (ExtSimplex.map φ s) :=
  rfl

/-- The sign of a mark which does not vanish at the extremum: true when positive. -/
def sign (A : FramedArc K c up l) (h : ∀ s, A.markValue s ≠ 0) : C(ExtSimplex l, Bool) :=
  haveI : DecidablePred fun s => 0 < A.markValue s := Classical.decPred _
  ⟨fun s => decide (0 < A.markValue s), (continuous_bool_rng true).2 ⟨by
      convert isClosed_le (continuous_const (y := (0 : ℝ))) A.markValue.continuous using 1
      ext s
      simpa using ((h s).symm.le_iff_lt).symm, by
      convert isOpen_lt (continuous_const (y := (0 : ℝ))) A.markValue.continuous using 1
      ext s
      simp⟩⟩

/-- The sign is true exactly where the value is positive. -/
theorem sign_eq_true_iff (A : FramedArc K c up l) (h : ∀ s, A.markValue s ≠ 0)
    (s : ExtSimplex l) : A.sign h s = true ↔ 0 < A.markValue s := by
  simp [sign]

/-- The real sign of a truth value. -/
def signValue (b : Bool) : ℝ := cond b 1 (-1)

/-- **The framed arc marked by a sign times the direction.** -/
def withSign (A : FramedArc K c up l) (b : C(ExtSimplex l, Bool)) : FramedArc K c up l :=
  { A with mark := ⟨fun q => signValue (b q.2) • A.direction q,
      ((continuous_of_discreteTopology (f := signValue)).comp
        (b.continuous.comp continuous_snd)).smul A.direction.continuous⟩ }

/-- The value of a mark given by a sign. -/
theorem markValue_withSign (A : FramedArc K c up l) (b : C(ExtSimplex l, Bool))
    (s : ExtSimplex l) : (A.withSign b).markValue s = signValue (b s) := by
  change (signValue (b s) • A.direction (0, s)) ⬝ᵥ A.direction (0, s) = _
  rw [smul_dotProduct, A.direction_dotProduct_self, smul_eq_mul, mul_one]

/-- A mark given by a sign does not vanish at the extremum. -/
theorem markValue_withSign_ne_zero (A : FramedArc K c up l) (b : C(ExtSimplex l, Bool))
    (s : ExtSimplex l) : (A.withSign b).markValue s ≠ 0 := by
  rw [markValue_withSign]
  cases b s <;> simp [signValue]

/-- The sign of a mark given by a sign. -/
theorem sign_withSign (A : FramedArc K c up l) (b : C(ExtSimplex l, Bool)) :
    (A.withSign b).sign (A.markValue_withSign_ne_zero b) = b :=
  ContinuousMap.ext fun s => Bool.eq_iff_iff.2 <| by
    rw [sign_eq_true_iff, markValue_withSign]
    cases b s <;> simp [signValue]

variable (w : Fin (l + 1) → ℝ) (A : FramedArc K c up l) (h : ∀ s, A.markValue s ≠ 0)

/-- **The stage of the marks**: the mark moves to the sign times the direction. -/
def markStage : FramedArc K c up l :=
  { A with mark := ⟨fun q => (1 - ExtSimplex.stepTime w q.2) • A.mark q +
      ExtSimplex.stepTime w q.2 • (A.withSign (A.sign h)).mark q,
      (((isSmooth_one_sub_stepTime w).continuous.comp continuous_snd).smul
        A.mark.continuous).add
        (((isSmooth_stepTime w).continuous.comp continuous_snd).smul
          (A.withSign (A.sign h)).mark.continuous)⟩ }

/-- The marks of the stage do not vanish at the extremum: a sign is a convex condition. -/
theorem markValue_markStage_ne_zero (s : ExtSimplex l) :
    (A.markStage w h).markValue s ≠ 0 := by
  have e : (A.markStage w h).markValue s = (1 - ExtSimplex.stepTime w s) * A.markValue s +
      ExtSimplex.stepTime w s * (A.withSign (A.sign h)).markValue s := by
    change ((1 - ExtSimplex.stepTime w s) • A.mark (0, s) +
      ExtSimplex.stepTime w s • (A.withSign (A.sign h)).mark (0, s)) ⬝ᵥ A.direction (0, s) = _
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct]
    rfl
  rw [e, markValue_withSign]
  obtain ⟨h₀, h₁⟩ := stepTime_mem w s
  rcases (h s).lt_or_gt with hv | hv
  · have hb : A.sign h s = false :=
      Bool.eq_false_iff.2 fun hb => hv.not_gt ((A.sign_eq_true_iff h s).1 hb)
    rw [hb, signValue, cond_false]
    intro h'
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 h₁) hv.le]
  · rw [(A.sign_eq_true_iff h s).2 hv, signValue, cond_true]
    intro h'
    nlinarith [mul_nonneg (sub_nonneg.2 h₁) hv.le]

/-- The stage of the marks starts at the arc. -/
theorem markStage_zero : A.markStage (fun _ => 0) h = A :=
  ext rfl (fun _ => rfl) fun q => by simp [markStage, ExtSimplex.stepTime_zero]

/-- The stage of the marks ends at the sign times the direction. -/
theorem markStage_one : A.markStage (fun _ => 1) h = A.withSign (A.sign h) :=
  ext rfl (fun _ => rfl) fun q => by simp [markStage, ExtSimplex.stepTime_one]

include h in
/-- A mark which does not vanish keeps this over maps of vertex sets. -/
theorem markValue_spatial_ne_zero (φ : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    (A.spatial φ).markValue s ≠ 0 := by
  rw [markValue_spatial]
  exact h _

/-- The sign commutes with maps of vertex sets. -/
theorem sign_spatial (φ : Fin (m + 1) → Fin (l + 1)) (s : ExtSimplex m) :
    (A.spatial φ).sign (A.markValue_spatial_ne_zero h φ) s = A.sign h (ExtSimplex.map φ s) :=
  Bool.eq_iff_iff.2 <| by rw [sign_eq_true_iff, sign_eq_true_iff, markValue_spatial]

/-- A mark given by a sign commutes with maps of vertex sets. -/
theorem spatial_withSign (φ : Fin (m + 1) → Fin (l + 1)) {b : C(ExtSimplex l, Bool)}
    {b' : C(ExtSimplex m, Bool)} (hb : ∀ s, b (ExtSimplex.map φ s) = b' s) :
    (A.withSign b).spatial φ = (A.spatial φ).withSign b' :=
  ext rfl (fun _ => rfl) fun q => by
    change signValue (b (ExtSimplex.map φ q.2)) • (A.spatial φ).direction q =
      signValue (b' q.2) • (A.spatial φ).direction q
    rw [hb]

/-- The stage of the marks commutes with maps of vertex sets. -/
theorem spatial_markStage (φ : Fin (m + 1) → Fin (l + 1)) :
    (A.markStage w h).spatial φ =
      (A.spatial φ).markStage (w ∘ φ) (A.markValue_spatial_ne_zero h φ) :=
  ext rfl (fun _ => rfl) fun q => by
    change (1 - ExtSimplex.stepTime w (ExtSimplex.map φ q.2)) • (A.spatial φ).mark q +
      ExtSimplex.stepTime w (ExtSimplex.map φ q.2) •
        ((A.withSign (A.sign h)).spatial φ).mark q = _
    rw [A.spatial_withSign φ fun s => (A.sign_spatial h φ s).symm, ExtSimplex.stepTime_map]
    rfl

end FramedArc

variable (K c up)

/-- **The framed arcs whose mark does not vanish on the direction at the extremum.** -/
def signedArcSet : (arcSet K c up).Subcomplex where
  obj L := {A | ∀ s, (A : FramedArc K c up L.unop.len).markValue s ≠ 0}
  map f _ hA s := hA (ExtSimplex.map f.unop.toOrderHom s)

/-- The framed arc of a simplex of arcs with signs. -/
def arcVal {L : SimplexCategoryᵒᵖ} (A : (signedArcSet K c up : SSet.{0}).obj L) :
    FramedArc K c up L.unop.len :=
  A.1

/-- The turns with signs at the extrema, with smooth directions. -/
def signedArcTurns : (signedArcSet K c up : SSet.{0}) ⟶ (smoothSignedTurnSet 0 k : SSet.{0}) where
  app L := TypeCat.ofHom fun A => ⟨((arcVal K c up A).turn.prodMk ((arcVal K c up A).sign A.2) :
      C(ExtSimplex L.unop.len, Turn 0 k × Bool)), (arcVal K c up A).isSmooth_startVector_turn⟩
  naturality L L' f := by
    ext A
    refine Subtype.ext (ContinuousMap.ext fun (s : ExtSimplex L'.unop.len) =>
      Prod.ext rfl ?_)
    exact (arcVal K c up A).sign_spatial A.2 f.unop.toOrderHom s

/-- **The turns with signs at the extrema.** -/
def signedArcRead : (signedArcSet K c up : SSet.{0}) ⟶ signedTurnSet 0 k :=
  signedArcTurns K c up ≫ (smoothSignedTurnSet 0 k).ι

/-- The turns and signs of a simplex of turns with signs with smooth directions. -/
def signedTurnsVal {L : SimplexCategoryᵒᵖ} (γ : (smoothSignedTurnSet 0 k : SSet.{0}).obj L) :
    C(ExtSimplex L.unop.len, Turn 0 k × Bool) :=
  γ.1

/-- **The standard arcs marked by the signs.** -/
def signedArcModel : (smoothSignedTurnSet 0 k : SSet.{0}) ⟶ (signedArcSet K c up : SSet.{0}) where
  app L := TypeCat.ofHom fun γ =>
    ⟨(FramedArc.model (ContinuousMap.fst.comp (signedTurnsVal γ))
      (FramedArc.isSmooth_startVec γ.2)).withSign (ContinuousMap.snd.comp (signedTurnsVal γ)),
      FramedArc.markValue_withSign_ne_zero _ _⟩
  naturality L L' f := by
    ext γ : 3
    have e := FramedArc.spatial_withSign
      (FramedArc.model (ContinuousMap.fst.comp (signedTurnsVal γ))
        (FramedArc.isSmooth_startVec γ.2) : FramedArc K c up L.unop.len) f.unop.toOrderHom
      (b := ContinuousMap.snd.comp (signedTurnsVal γ))
      (b' := ContinuousMap.snd.comp (signedTurnsVal
        ((smoothSignedTurnSet 0 k : SSet.{0}).map f γ))) fun s => rfl
    refine (Subtype.ext ?_).symm
    exact (e.trans (congrArg (fun A => FramedArc.withSign A _)
      (FramedArc.spatial_model f.unop.toOrderHom (ContinuousMap.fst.comp (signedTurnsVal γ))
        (FramedArc.isSmooth_startVec γ.2)
        (γ' := ContinuousMap.fst.comp (signedTurnsVal
          ((smoothSignedTurnSet 0 k : SSet.{0}).map f γ)))
        (hγ' := FramedArc.isSmooth_startVec ((smoothSignedTurnSet 0 k : SSet.{0}).map f γ).2)
        fun s => rfl)))

/-- The map of a stage, marked by the sign of the arc. -/
def signedStageMap
    (H : ∀ {l : ℕ}, (Fin (l + 1) → ℝ) → FramedArc K c up l → FramedArc K c up l)
    (hH : ∀ {l m : ℕ} (φ : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
      (A : FramedArc K c up l), (H w A).spatial φ = H (w ∘ φ) (A.spatial φ))
    (a : ℝ) : (signedArcSet K c up : SSet.{0}) ⟶ (signedArcSet K c up : SSet.{0}) where
  app _ := TypeCat.ofHom fun A =>
    ⟨(H (fun _ => a) (arcVal K c up A)).withSign ((arcVal K c up A).sign A.2),
      FramedArc.markValue_withSign_ne_zero _ _⟩
  naturality L L' f := by
    ext A : 3
    refine (Subtype.ext ?_).symm
    exact ((FramedArc.spatial_withSign (H (fun _ => a) (arcVal K c up A)) f.unop.toOrderHom
      fun s => ((arcVal K c up A).sign_spatial A.2 _ s).symm).trans
        (congrArg (fun B => FramedArc.withSign B _) (hH _ _ _)))

/-- The ends of a stage marked by the signs are homotopic. -/
theorem mk_signedStageMap_zero
    (H : ∀ {l : ℕ}, (Fin (l + 1) → ℝ) → FramedArc K c up l → FramedArc K c up l)
    (hH : ∀ {l m : ℕ} (φ : Fin (m + 1) → Fin (l + 1)) (w : Fin (l + 1) → ℝ)
      (A : FramedArc K c up l), (H w A).spatial φ = H (w ∘ φ) (A.spatial φ)) :
    HomotopyClass.mk (signedStageMap K c up H hH 0) =
      HomotopyClass.mk (signedStageMap K c up H hH 1) := by
  let G : ∀ L : SimplexCategoryᵒᵖ, (signedArcSet K c up : SSet.{0}).obj L →
      (Fin (L.unop.len + 1) → ℝ) → (signedArcSet K c up : SSet.{0}).obj L := fun L A w =>
    ⟨(H w (arcVal K c up A)).withSign ((arcVal K c up A).sign A.2),
      FramedArc.markValue_withSign_ne_zero _ _⟩
  have hn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
      (A : (signedArcSet K c up : SSet.{0}).obj L) (w : Fin (L.unop.len + 1) → ℝ),
      (signedArcSet K c up : SSet.{0}).map f (G L A w) =
        G L' ((signedArcSet K c up : SSet.{0}).map f A) (w ∘ f.unop.toOrderHom) := by
    intro L L' f A w
    refine Subtype.ext ((FramedArc.spatial_withSign _ f.unop.toOrderHom fun s =>
      ((arcVal K c up A).sign_spatial A.2 _ s).symm).trans ?_)
    exact congrArg (fun B => FramedArc.withSign B _) (hH _ _ _)
  exact HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap G hn
      h₀ := ι₀_cylinderMap _ hn fun _ _ => rfl
      h₁ := ι₁_cylinderMap _ hn fun _ _ => rfl
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }

/-- Marks deform to the sign times the direction. -/
theorem mk_id_signedStageMap :
    HomotopyClass.mk (𝟙 (signedArcSet K c up : SSet.{0})) =
      HomotopyClass.mk (signedStageMap K c up (fun w A => A.waitStage w)
        (fun φ w A => A.spatial_waitStage w φ) 0) := by
  let G : ∀ L : SimplexCategoryᵒᵖ, (signedArcSet K c up : SSet.{0}).obj L →
      (Fin (L.unop.len + 1) → ℝ) → (signedArcSet K c up : SSet.{0}).obj L := fun L A w =>
    ⟨(arcVal K c up A).markStage w A.2, (arcVal K c up A).markValue_markStage_ne_zero w A.2⟩
  have hn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
      (A : (signedArcSet K c up : SSet.{0}).obj L) (w : Fin (L.unop.len + 1) → ℝ),
      (signedArcSet K c up : SSet.{0}).map f (G L A w) =
        G L' ((signedArcSet K c up : SSet.{0}).map f A) (w ∘ f.unop.toOrderHom) :=
    fun f A w => Subtype.ext ((arcVal K c up A).spatial_markStage w A.2 f.unop.toOrderHom)
  refine HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap G hn
      h₀ := ι₀_cylinderMap _ hn fun _ A => Subtype.ext ((arcVal K c up A).markStage_zero A.2)
      h₁ := ι₁_cylinderMap _ hn fun _ A => Subtype.ext ?_
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }
  exact ((arcVal K c up A).markStage_one A.2).trans
    (congrArg (fun B => FramedArc.withSign B _) (arcVal K c up A).waitStage_zero.symm)

/-- Every arc with a sign deforms to the standard arc of its turn and sign. -/
theorem mk_signedArcTurns_signedArcModel :
    HomotopyClass.mk (signedArcTurns K c up ≫ signedArcModel K c up) =
      HomotopyClass.mk (𝟙 _) := by
  have h₁ := mk_signedStageMap_zero K c up (fun w A => A.waitStage w)
    fun φ w A => A.spatial_waitStage w φ
  have h₂ := mk_signedStageMap_zero K c up (fun w A => A.zoomStage w)
    fun φ w A => A.spatial_zoomStage w φ
  have h₃ := mk_signedStageMap_zero K c up (fun w A => A.straightStage w)
    fun φ w A => A.spatial_straightStage w φ
  have e₁ : signedStageMap K c up (fun w A => A.waitStage w)
      (fun φ w A => A.spatial_waitStage w φ) 1 = signedStageMap K c up (fun w A => A.zoomStage w)
      (fun φ w A => A.spatial_zoomStage w φ) 0 := by
    ext L A
    exact Subtype.ext (congrArg (fun B => FramedArc.withSign B _) (FramedArc.waitStage_one_eq _))
  have e₂ : signedStageMap K c up (fun w A => A.zoomStage w)
      (fun φ w A => A.spatial_zoomStage w φ) 1 = signedStageMap K c up
      (fun w A => A.straightStage w) (fun φ w A => A.spatial_straightStage w φ) 0 := by
    ext L A
    exact Subtype.ext (congrArg (fun B => FramedArc.withSign B _) (FramedArc.zoomStage_one_eq _))
  have e₃ : signedStageMap K c up (fun w A => A.straightStage w)
      (fun φ w A => A.spatial_straightStage w φ) 1 =
      signedArcTurns K c up ≫ signedArcModel K c up := by
    ext L A
    exact Subtype.ext
      (congrArg (fun B => FramedArc.withSign B _) (FramedArc.straightStage_one_eq _))
  rw [← e₃, ← h₃, ← e₂, ← h₂, ← e₁, ← h₁, ← mk_id_signedStageMap]

/-- The standard arcs with signs read homotopically as what is given. -/
theorem mk_signedArcModel_signedArcTurns :
    HomotopyClass.mk (signedArcModel K c up ≫ signedArcTurns K c up) =
      HomotopyClass.mk (𝟙 _) := by
  let H : ∀ L : SimplexCategoryᵒᵖ, (smoothSignedTurnSet 0 k : SSet.{0}).obj L →
      (Fin (L.unop.len + 1) → ℝ) → (smoothSignedTurnSet 0 k : SSet.{0}).obj L := fun L γ w =>
    ⟨((waitTurn w (ContinuousMap.fst.comp (signedTurnsVal γ))).prodMk
      (ContinuousMap.snd.comp (signedTurnsVal γ)) :
        C(ExtSimplex L.unop.len, Turn 0 k × Bool)), by
      change ExtSimplex.IsSmooth fun s => startVector (waitTurn w _ s)
      simp only [startVector_waitTurn]
      exact γ.2⟩
  have hn : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L')
      (γ : (smoothSignedTurnSet 0 k : SSet.{0}).obj L) (w : Fin (L.unop.len + 1) → ℝ),
      (smoothSignedTurnSet 0 k : SSet.{0}).map f (H L γ w) =
        H L' ((smoothSignedTurnSet 0 k : SSet.{0}).map f γ) (w ∘ f.unop.toOrderHom) := by
    intro L L' f γ w
    refine Subtype.ext (ContinuousMap.ext fun (s : ExtSimplex L'.unop.len) =>
      Prod.ext (Subtype.ext (ContinuousMap.ext fun t => ?_)) rfl)
    change (signedTurnsVal γ (ExtSimplex.map f.unop.toOrderHom s)).1.1
        (waitTime (ExtSimplex.stepTime w (ExtSimplex.map f.unop.toOrderHom s)) t) =
      (signedTurnsVal γ (ExtSimplex.map f.unop.toOrderHom s)).1.1
        (waitTime (ExtSimplex.stepTime (w ∘ f.unop.toOrderHom) s) t)
    rw [ExtSimplex.stepTime_map]
  refine (HomotopyClass.mk_eq_of_homotopy
    { h := cylinderMap H hn
      h₀ := ι₀_cylinderMap H hn fun L γ => Subtype.ext (ContinuousMap.ext
        fun (s : ExtSimplex L.unop.len) =>
          Prod.ext (Subtype.ext (ContinuousMap.ext fun t => ?_)) rfl)
      h₁ := ι₁_cylinderMap H hn fun L γ => Subtype.ext (ContinuousMap.ext
        fun (s : ExtSimplex L.unop.len) => Prod.ext (Subtype.ext (ContinuousMap.ext fun t => ?_))
          (DFunLike.congr_fun (FramedArc.sign_withSign _ _) s).symm)
      rel := by
        ext _ ⟨⟨_, hx⟩, _⟩
        simp at hx }).symm
  · change (signedTurnsVal γ s).1.1 (waitTime (ExtSimplex.stepTime (fun _ => 0) s) t) =
      (signedTurnsVal γ s).1.1 t
    rw [ExtSimplex.stepTime_zero, waitTime_of_zero]
  · change (signedTurnsVal γ s).1.1 (waitTime (ExtSimplex.stepTime (fun _ => 1) s) t) =
      ((FramedArc.model (ContinuousMap.fst.comp (signedTurnsVal γ))
        (FramedArc.isSmooth_startVec γ.2) : FramedArc K c up L.unop.len).turn s).1 t
    rw [ExtSimplex.stepTime_one]
    exact (turn_model K c up (ContinuousMap.fst.comp (signedTurnsVal γ))
      (FramedArc.isSmooth_startVec γ.2) s t).symm

/-- **Reading arcs with signs is a weak equivalence.** -/
theorem isWeakEquivalence_signedArcRead : Canon.IsWeakEquivalence (signedArcRead K c up) :=
  ((Bridge.isWeakEquivalence_iff _).2 (isWeakEquivalence_of_homotopyInverse _
    (signedArcModel K c up) (mk_signedArcTurns_signedArcModel K c up)
    (mk_signedArcModel_signedArcTurns K c up))).comp
      (isWeakEquivalence_smoothSignedTurnSet_ι 0 k)

end TangleGeneral.Generation
