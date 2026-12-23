/-
Tests for the partial closure of a virtual tangle diagram.
-/
import Canon.Published.Virtual.PartialClosure
import Canon.Published.Virtual.TangleDiagram.Sanity

/-!
# Tests for the partial closure

* The strands are closed one after the other, the last one first, and no crossings are added.
* When a strand without crossings is added at the end of a diagram and then closed, the result is
  the diagram with a circle.
* When the right strand of a crossing is closed, the result is a curl.
-/

namespace Published.Virtual.PartialClosureSanity

open DirectedCircuitAlgebra DirectedCircuitAlgebra.WiringDiagram TangleDiagramSanity TangleDiagram

variable {p q m : ℕ}

theorem closingDiagram_arc_inl (a : Fin p) :
    (closingDiagram p q m).arc (.inl a) = .inr ⟨0, Fin.castAdd m a⟩ := rfl

theorem closingDiagram_arc_castAdd (i : Fin 1) (b : Fin q) :
    (closingDiagram p q m).arc (.inr ⟨i, Fin.castAdd m b⟩) = .inl b := by
  simp [closingDiagram]

theorem closingDiagram_arc_natAdd (i : Fin 1) (k : Fin m) :
    (closingDiagram p q m).arc (.inr ⟨i, Fin.natAdd q k⟩) = .inr ⟨0, Fin.natAdd p k⟩ := by
  simp [closingDiagram]

/-- Nothing is closed for `m = 0`. -/
theorem partialClosure_zero (T : TangleDiagram p q) : partialClosure (p := p) (q := q) 0 T = T := by
  have h : closingDiagram p q 0 = WiringDiagram.id (p, q) := by
    refine eq_of_arc_circles (fun x => ?_) rfl
    rcases x with a | ⟨i, b⟩
    · rfl
    · exact closingDiagram_arc_castAdd (m := 0) i b
  exact (congrArg (fun D => (Free Crossing).act D fun _ => T) h).trans ((Free Crossing).act_id _ T)

/-- The closure adds no crossings. -/
theorem numPositive_partialClosure (T : TangleDiagram (p + m) (q + m)) :
    (partialClosure m T).numPositive = T.numPositive :=
  (numPositive_wire (closingDiagram p q m) fun _ => T).trans (Fin.sum_univ_one _)

/-- Closing one strand and then `m` more is closing `m + 1` strands. -/
theorem closingDiagram_comp :
    (closingDiagram p q m).comp (fun _ => closingDiagram (p + m) (q + m) 1) =
      (closingDiagram p q (m + 1)).reindex (sigmaUnitLeft (Fin 1)) := by
  set G := glue (closingDiagram p q m) fun _ => closingDiagram (p + m) (q + m) 1 with hG
  have g₁ (b : Fin (q + m)) :
      G (.inl (.inr ⟨⟨0, 0⟩, Fin.castAdd 1 b⟩)) = .inr (.inl ⟨0, b⟩) := by
    refine (glue_inl_inr _ _ 0 0 _).trans ?_
    rw [closingDiagram_arc_castAdd]
    rfl
  have g₂ (k : Fin 1) :
      G (.inl (.inr ⟨⟨0, 0⟩, Fin.natAdd (q + m) k⟩)) =
        .inl (.inr ⟨⟨0, 0⟩, Fin.natAdd (p + m) k⟩) := by
    refine (glue_inl_inr _ _ 0 0 _).trans ?_
    rw [closingDiagram_arc_natAdd]
    rfl
  have g₃ (j : Fin 1) (b : Fin q) : G (.inr (.inl ⟨j, Fin.castAdd m b⟩)) = .inl (.inl b) := by
    rw [hG, glue_inr_inl, closingDiagram_arc_castAdd]
    rfl
  have g₄ (j : Fin 1) (k : Fin m) :
      G (.inr (.inl ⟨j, Fin.natAdd q k⟩)) = .inr (.inr ⟨0, Fin.natAdd p k⟩) := by
    rw [hG, glue_inr_inl, closingDiagram_arc_natAdd]
    rfl
  have g₅ (a : Fin (p + m)) :
      G (.inr (.inr ⟨0, a⟩)) = .inl (.inr ⟨⟨0, 0⟩, Fin.castAdd 1 a⟩) := rfl
  refine eq_of_arc_circles (fun x => ?_) ?_
  · rw [comp_arc]
    rcases x with a | ⟨⟨j, k⟩, b⟩
    · exact walkEquiv_eq_of_iterate _ _ _ 1 rfl
    · obtain rfl := Subsingleton.elim j 0
      obtain rfl := Subsingleton.elim k 0
      have h (c : Fin (q + (m + 1))) (y) (hy : (closingDiagram p q (m + 1)).arc (.inr ⟨0, c⟩) = y) :
          ((closingDiagram p q (m + 1)).reindex (sigmaUnitLeft (Fin 1))).arc (.inr ⟨⟨0, 0⟩, c⟩) =
            Sum.map id (fun z => ⟨⟨0, 0⟩, z.2⟩) y := by
        subst hy
        show ((Equiv.refl _).sumCongr _) ((closingDiagram p q (m + 1)).arc (.inr ⟨0, c⟩)) = _
        rcases (closingDiagram p q (m + 1)).arc (.inr ⟨0, c⟩) with b | ⟨i, a⟩
        · rfl
        · obtain rfl := Subsingleton.elim i 0
          rfl
      induction b using Fin.addCases with
      | left b =>
        induction b using Fin.addCases with
        | left b =>
          refine (walkEquiv_eq_of_iterate _ _ _ 1 ?_).trans
            (h (Fin.castAdd (m + 1) b) _ (closingDiagram_arc_castAdd 0 b)).symm
          simp only [Function.iterate_one, ← hG, g₁, Sum.elim_inr, g₃]
          rfl
        | right k =>
          refine (walkEquiv_eq_of_iterate _ _ _ 2 ?_).trans
            (h (Fin.natAdd q k.castSucc) _ (closingDiagram_arc_natAdd 0 k.castSucc)).symm
          simp only [Function.iterate_succ_apply, Function.iterate_zero_apply, ← hG, g₁,
            Sum.elim_inr, g₄, g₅]
          rfl
      | right k =>
        obtain rfl := Subsingleton.elim k 0
        refine (walkEquiv_eq_of_iterate _ _ _ 0 ?_).trans
            (h (Fin.natAdd q (Fin.last m)) _ (closingDiagram_arc_natAdd 0 (Fin.last m))).symm
        exact g₂ 0
  · rw [comp_circles, cycleCount_eq_zero]
    · rfl
    · rintro (⟨j, b⟩ | ⟨j, a⟩)
      · induction b using Fin.addCases with
        | left b => exact ⟨1, by simp [← hG, g₃]⟩
        | right k => exact ⟨2, by simp [← hG, g₄, g₅]⟩
      · obtain rfl := Subsingleton.elim j 0
        exact ⟨1, rfl⟩

/-- The strands are closed one after the other, the last one first. -/
theorem partialClosure_succ (T : TangleDiagram (p + (m + 1)) (q + (m + 1))) :
    partialClosure (m + 1) T = partialClosure m (partialClosure (p := p + m) (q := q + m) 1 T) := by
  refine ((Free Crossing).act_reindex (sigmaUnitLeft (Fin 1)) (closingDiagram p q (m + 1))
    fun _ => T).symm.trans ?_
  rw [← closingDiagram_comp]
  exact (Free Crossing).act_comp _ _ _

/-! ### Closing a strand that has no crossings -/

/-- The wiring diagram that adds a strand at the end of a tangle diagram. -/
def addStrandDiagram (p q : ℕ) : WiringDiagram (fun _ : Fin 1 => (p, q)) (p + 1, q + 1) where
  arc :=
    { toFun := fun
        | .inl a => Fin.lastCases (.inl (Fin.last q)) (fun a => .inr ⟨0, a⟩) a
        | .inr ⟨_, b⟩ => .inl b.castSucc
      invFun := fun
        | .inl b => Fin.lastCases (.inl (Fin.last p)) (fun b => .inr ⟨0, b⟩) b
        | .inr ⟨_, a⟩ => .inl a.castSucc
      left_inv := by
        rintro (a | ⟨i, b⟩)
        · induction a using Fin.lastCases <;> simp
        · obtain rfl := Subsingleton.elim i 0
          simp
      right_inv := by
        rintro (b | ⟨i, a⟩)
        · induction b using Fin.lastCases <;> simp
        · obtain rfl := Subsingleton.elim i 0
          simp }
  circles := 0

theorem addStrandDiagram_arc_castSucc (a : Fin p) :
    (addStrandDiagram p q).arc (.inl a.castSucc) = .inr ⟨0, a⟩ := by
  simp [addStrandDiagram]

theorem addStrandDiagram_arc_last :
    (addStrandDiagram p q).arc (.inl (Fin.last p)) = .inl (Fin.last q) := by
  simp [addStrandDiagram]

/-- A tangle diagram with one more strand, the last one, which has no crossings. -/
noncomputable def addStrand (T : TangleDiagram p q) : TangleDiagram (p + 1) (q + 1) :=
  wire (addStrandDiagram p q) fun _ => T

/-- A tangle diagram with one more circle, which has no crossings. -/
noncomputable def addCircle (T : TangleDiagram p q) : TangleDiagram p q :=
  wire { WiringDiagram.id (p, q) with circles := 1 } fun _ => T

/-- When a strand without crossings is added and closed, the result is a circle. -/
theorem partialClosure_addStrand (T : TangleDiagram p q) :
    partialClosure 1 (addStrand T) = addCircle T := by
  have h : (closingDiagram p q 1).comp (fun _ => addStrandDiagram p q) =
      WiringDiagram.reindex (sigmaUnitLeft (Fin 1))
        { WiringDiagram.id (p, q) with circles := 1 } := by
    set G := glue (closingDiagram p q 1) fun _ => addStrandDiagram p q with hG
    have g₁ (j : Fin 1) (b : Fin q) : G (.inr (.inl ⟨j, Fin.castAdd 1 b⟩)) = .inl (.inl b) := by
      rw [hG, glue_inr_inl, closingDiagram_arc_castAdd]
      rfl
    have g₂ (j k : Fin 1) :
        G (.inr (.inl ⟨j, Fin.natAdd q k⟩)) = .inr (.inr ⟨0, Fin.natAdd p k⟩) := by
      rw [hG, glue_inr_inl, closingDiagram_arc_natAdd]
      rfl
    have g₃ (a : Fin p) : G (.inr (.inr ⟨0, Fin.castAdd 1 a⟩)) = .inl (.inr ⟨⟨0, 0⟩, a⟩) := by
      refine (glue_inr_inr _ _ 0 _).trans ?_
      rw [show (addStrandDiagram p q).arc (.inl (Fin.castAdd 1 a)) = _ from
        addStrandDiagram_arc_castSucc a]
      rfl
    have g₄ : G (.inr (.inr ⟨0, Fin.natAdd p 0⟩)) = .inr (.inl ⟨0, Fin.natAdd q 0⟩) := by
      refine (glue_inr_inr _ _ 0 _).trans ?_
      rw [show (addStrandDiagram p q).arc (.inl (Fin.natAdd p 0)) = _ from
        addStrandDiagram_arc_last]
      rfl
    have g₅ (b : Fin q) : G (.inl (.inr ⟨⟨0, 0⟩, b⟩)) = .inr (.inl ⟨0, Fin.castAdd 1 b⟩) := rfl
    refine eq_of_arc_circles (fun x => ?_) ?_
    · rw [comp_arc]
      rcases x with a | ⟨⟨j, k⟩, b⟩
      · refine walkEquiv_eq_of_iterate _ _ _ 1 ?_
        exact g₃ a
      · obtain rfl := Subsingleton.elim j 0
        obtain rfl := Subsingleton.elim k 0
        refine walkEquiv_eq_of_iterate _ _ _ 1 ?_
        exact g₁ 0 b
    · rw [comp_circles, cycleCount_eq_one _ (.inl ⟨0, Fin.natAdd q 0⟩)]
      · rfl
      · have (n : ℕ) : (Sum.elim Sum.inl fun g => G (.inr g))^[n]
            (.inr (.inl ⟨0, Fin.natAdd q 0⟩)) = .inr (.inl ⟨0, Fin.natAdd q 0⟩) ∨
            (Sum.elim Sum.inl fun g => G (.inr g))^[n]
            (.inr (.inl ⟨0, Fin.natAdd q 0⟩)) = .inr (.inr ⟨0, Fin.natAdd p 0⟩) := by
          induction n with
          | zero => exact .inl rfl
          | succ n ih =>
            rw [Function.iterate_succ_apply']
            rcases ih with ih | ih
            · exact .inr ((congrArg _ ih).trans (g₂ 0 0))
            · exact .inl ((congrArg _ ih).trans g₄)
        rcases this _ with h | h <;> exact congrArg Sum.isRight h
      · have hl {g} {k : ℕ} (h : ((Sum.elim Sum.inl fun g => G (.inr g))^[k] (.inr g)).isLeft)
            (hr : ((Sum.elim Sum.inl fun g => G (.inr g))^[Fintype.card
              ((Σ _ : Fin 1, Fin (q + 1)) ⊕ (Σ _ : Fin 1, Fin (p + 1)))] (.inr g)).isRight) :
            False := by
          rw [← Sum.not_isLeft, iterate_card_isLeft G _ k h] at hr
          exact hr rfl
        rintro (⟨j, b⟩ | ⟨j, a⟩) hr
        · obtain rfl := Subsingleton.elim j 0
          induction b using Fin.addCases with
          | left b => exact (hl (k := 1) (congrArg Sum.isLeft (g₁ 0 b)) hr).elim
          | right k =>
            obtain rfl := Subsingleton.elim k 0
            exact .refl
        · obtain rfl := Subsingleton.elim j 0
          induction a using Fin.addCases with
          | left a => exact (hl (k := 1) (congrArg Sum.isLeft (g₃ a)) hr).elim
          | right k =>
            obtain rfl := Subsingleton.elim k 0
            exact .single (g₂ 0 0)
  refine ((Free Crossing).act_comp (closingDiagram p q 1) (fun _ => addStrandDiagram p q)
    fun _ => T).symm.trans ?_
  rw [h]
  exact (Free Crossing).act_reindex (sigmaUnitLeft (Fin 1)) _ fun _ => T

/-! ### Closing a crossing -/

/-- The wiring diagram of one crossing of two upward strands, with the upper ends numbered from left
to right. -/
def braidingDiagram : WiringDiagram (fun _ : Fin 1 => (2, 2)) (2, 2) where
  arc :=
    { toFun := Sum.elim (fun a => .inr ⟨0, a⟩) fun y => .inl y.2.rev
      invFun := Sum.elim (fun b => .inr ⟨0, b.rev⟩) fun y => .inl y.2
      left_inv := by decide
      right_inv := by decide }
  circles := 0

/-- The wiring diagram of the curl: a strand runs through a crossing from the lower left to the
upper right, and comes back from the lower right to the upper left. -/
def curlDiagram : WiringDiagram (fun _ : Fin 1 => (2, 2)) (1, 1) where
  arc :=
    { toFun := Sum.elim (fun _ => .inr ⟨0, 0⟩) fun y => if y.2 = 0 then .inr ⟨0, 1⟩ else .inl 0
      invFun := Sum.elim (fun _ => .inr ⟨0, 1⟩) fun y => if y.2 = 0 then .inl 0 else .inr ⟨0, 0⟩
      left_inv := by decide
      right_inv := by decide }
  circles := 0

/-- When the right strand of a crossing is closed, the result is a curl. -/
theorem partialClosure_braiding (c : Crossing 2 2) :
    partialClosure 1 (wire braidingDiagram fun _ => single c) =
      wire curlDiagram fun _ => single c := by
  have h : (closingDiagram 1 1 1).comp (fun _ => braidingDiagram) =
      curlDiagram.reindex (sigmaUnitLeft (Fin 1)) := by
    refine eq_of_arc_circles ?_ ?_
    · decide
    · rw [comp_circles, cycleCount_eq_zero]
      · rfl
      · have : ∀ g, ((Sum.elim Sum.inl fun g => glue (closingDiagram 1 1 1)
            (fun _ => braidingDiagram) (.inr g))^[4] (.inr g)).isLeft := by decide
        exact fun g => ⟨4, this g⟩
  refine ((Free Crossing).act_comp (closingDiagram 1 1 1) (fun _ => braidingDiagram)
    fun _ => single c).symm.trans ?_
  rw [h]
  exact (Free Crossing).act_reindex (sigmaUnitLeft (Fin 1)) _ fun _ => single c

end Published.Virtual.PartialClosureSanity
