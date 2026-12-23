import Canon.Other.Proofs.Lemmas.Category.Pivotal
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Trace
import Canon.Other.Proofs.Lemmas.Category.Pivotal.UnitTrace
import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.Category.Ribbon.PartialTrace
import Canon.Other.Proofs.Lemmas.Knot.Tangle.DiagramGenerators
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MoveColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationBraiding
import Canon.Other.Proofs.QuantumInvariant.RenormalizedInvariant

/-!
# The value of a closed ribbon graph at a level with a colour in the ideal

A horizontal line that meets a strand coloured in the ideal splits a closed graph into a morphism
out of the unit and one into it; the modified trace of their composite in the other order does
not depend on the line, is unchanged by the moves, and is the value of every cutting presentation.
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The dual of an object of an ideal lies in the ideal. -/
lemma IsObjectIdeal.rightDual {I : ObjectProperty C} (hI : IsObjectIdeal I) {V : C} (hV : I V) :
    I Vᘁ :=
  hI.of_retract
    { i := (ρ_ (Vᘁ : C)).inv ≫ (Vᘁ : C) ◁ η_ V Vᘁ ≫ (α_ (Vᘁ : C) V Vᘁ).inv
      r := ε_ V Vᘁ ▷ (Vᘁ : C) ≫ (λ_ (Vᘁ : C)).hom
      retract := by simp }
    (hI.tensor_right _ (hI.tensor_left _ hV))

/-- A line of ends with a colour in an ideal stands for an object of the ideal. -/
lemma IsObjectIdeal.endsObject_mem {I : ObjectProperty C} (hI : IsObjectIdeal I) :
    ∀ {s : List (TangleEnd C)}, (∃ a ∈ s, I a.1) → I (endsObject id s)
  | [], h => by simp at h
  | b :: s, ⟨a, ha, hIa⟩ => by
    rcases List.mem_cons.1 ha with rfl | ha
    · refine hI.tensor_right _ ?_
      obtain ⟨V, d⟩ := a
      cases d
      · exact hI.rightDual hIa
      · exact hIa
    · exact hI.tensor_left _ (IsObjectIdeal.endsObject_mem hI ⟨a, ha, hIa⟩)

section Pivotal

variable [PivotalCategory C]

/-- Closing up the dual factor of an evaluation followed by a coevaluation gives the identity. -/
lemma rightPartialTrace_evaluation_coevaluation (V : C) :
    rightPartialTrace Vᘁ (pivotalEvaluation V ≫ η_ V Vᘁ) = 𝟙 V := by
  have hpe : pivotalEvaluation Vᘁ = (Vᘁ : C) ◁ (PivotalCategory.pivotalIso V).inv ≫ ε_ V Vᘁ := by
    rw [pivotalEvaluation, pivotalIso_rightDual, rightAdjointMate_comp_evaluation]
  calc
    rightPartialTrace Vᘁ (pivotalEvaluation V ≫ η_ V Vᘁ)
      = 𝟙 _ ⊗≫ (V ◁ η_ Vᘁ (Vᘁ)ᘁ ≫ (PivotalCategory.pivotalIso V).hom ▷ ((Vᘁ : C) ⊗ (Vᘁ)ᘁ)) ⊗≫
          ε_ Vᘁ (Vᘁ)ᘁ ▷ (Vᘁ)ᘁ ⊗≫
            (η_ V Vᘁ ▷ (Vᘁ)ᘁ ≫ (V ⊗ (Vᘁ : C)) ◁ (PivotalCategory.pivotalIso V).inv) ⊗≫
                V ◁ ε_ V Vᘁ ⊗≫ 𝟙 _ := by
        rw [rightPartialTrace_eq, hpe, pivotalEvaluation]; monoidal
    _ = 𝟙 _ ⊗≫ (PivotalCategory.pivotalIso V).hom ⊗≫ ((Vᘁ)ᘁ ◁ η_ Vᘁ (Vᘁ)ᘁ ⊗≫ ε_ Vᘁ (Vᘁ)ᘁ ▷ (Vᘁ)ᘁ) ⊗≫
          (PivotalCategory.pivotalIso V).inv ⊗≫ (η_ V Vᘁ ▷ V ⊗≫ V ◁ ε_ V Vᘁ) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange, ← whisker_exchange (η_ V Vᘁ)]; monoidal
    _ = 𝟙 _ ⊗≫ ((PivotalCategory.pivotalIso V).hom ≫ (PivotalCategory.pivotalIso V).inv) ⊗≫ 𝟙 _ :=
        by
        rw [coevaluation_evaluation'', evaluation_coevaluation'']; monoidal
    _ = 𝟙 V := by
        rw [Iso.hom_inv_id]; monoidal

end Pivotal

variable [BraidedCategory C] [RibbonCategory C]

namespace RenormalizedInvariant

open SlicedTangle

/-- Each coupon stands for its colour. -/
abbrev couponColour : ∀ ⦃s t : List (TangleEnd C)⦄,
    CouponColour C s t → (endsObject id s ⟶ endsObject id t) :=
  fun _ _ f => f

variable {k : Type w} [CommRing k] [Preadditive C] [Linear k C] {I : ObjectProperty C}
  {t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)}

/-- `x` is the value of the closed graph `d` at some line that meets a colour in `I`. -/
def IsLevelValue (t : ∀ P : C, I P → ((P ⟶ P) →ₗ[k] k)) (d : ClosedRibbonGraphDiagram C) (x : k) :
    Prop :=
  ∃ (s : List (TangleEnd C)) (p q : List (Slice C (CouponColour C))) (hp : IsPath [] p s)
    (hq : IsPath s q []) (hS : I (endsObject id s)), d.slices = p ++ q ∧ (∃ a ∈ s, I a.1) ∧
      x = t _ hS (evalPath id couponColour q hq ≫ evalPath id couponColour p hp)

/-- Two lines give the same value: the graph between them goes round by cyclicity. -/
lemma levelValue_unique_of_prefix (ht : IsModifiedTrace k I t) {s s' : List (TangleEnd C)}
    {p q m q' : List (Slice C (CouponColour C))} (hp : IsPath [] p s) (hq : IsPath s q [])
    (hp' : IsPath [] (p ++ m) s') (hq' : IsPath s' q' []) (e : q = m ++ q')
    (hS : I (endsObject id s)) (hS' : I (endsObject id s')) :
    t _ hS (evalPath id couponColour q hq ≫ evalPath id couponColour p hp) =
      t _ hS' (evalPath id couponColour q' hq' ≫ evalPath id couponColour (p ++ m) hp') := by
  subst e
  obtain ⟨u, hpu, hm⟩ := isPath_append_iff.1 hp'
  obtain rfl := hpu.tgt_unique hp
  rw [evalPath_append id couponColour hm hq' hq, evalPath_append id couponColour hp hm hp',
    Category.assoc, ht.cyclic hS hS']
  simp only [Category.assoc]

/-- All lines with a colour in the class give the same value. -/
lemma isLevelValue_unique (ht : IsModifiedTrace k I t) {d : ClosedRibbonGraphDiagram C} {x y : k}
    (hx : IsLevelValue t d x) (hy : IsLevelValue t d y) : x = y := by
  obtain ⟨s, p, q, hp, hq, hS, e, -, rfl⟩ := hx
  obtain ⟨s', p', q', hp', hq', hS', e', -, rfl⟩ := hy
  rcases List.append_eq_append_iff.1 (e.symm.trans e') with ⟨m, rfl, em⟩ | ⟨m, rfl, em⟩
  · exact levelValue_unique_of_prefix ht hp hq hp' hq' em hS hS'
  · exact (levelValue_unique_of_prefix ht hp' hq' hp hq em hS' hS).symm

/-- A value around a middle whose colours lie on its two lines is on a line outside the middle. -/
lemma exists_line_outside_middle {d : ClosedRibbonGraphDiagram C}
    {b a w : List (Slice C (CouponColour C))} {l r s₀ t₀ : List (TangleEnd C)}
    (hc : ColoursFrom s₀ t₀ w) (hb : IsPath [] b (l ++ (s₀ ++ r)))
    (ha : IsPath (l ++ (t₀ ++ r)) a [])
    (hd : d.slices = b ++ (w.map (Slice.whisker · l r) ++ a))
    (hw : IsPath (l ++ (s₀ ++ r)) (w.map (Slice.whisker · l r)) (l ++ (t₀ ++ r))) {x : k}
    (hx : IsLevelValue t d x) :
    (∃ p b₂ s, b = p ++ b₂ ∧ IsPath [] p s ∧ ∃ e ∈ s, I e.1) ∨
      ∃ a₁ q s, a = a₁ ++ q ∧ IsPath s q [] ∧ IsPath (l ++ (t₀ ++ r)) a₁ s ∧ ∃ e ∈ s, I e.1 := by
  obtain ⟨s, p, q, hp, hq, -, e, hs, -⟩ := hx
  rcases List.append_eq_append_iff.1 (e.symm.trans hd) with ⟨b₂, eb, -⟩ | ⟨p₂, ep, e₂⟩
  · exact Or.inl ⟨_, _, _, eb, hp, hs⟩
  · subst ep
    obtain ⟨u, hbu, hp₂⟩ := isPath_append_iff.1 hp
    obtain rfl := hbu.tgt_unique hb
    rcases List.append_eq_append_iff.1 e₂.symm with ⟨m₂, em, -⟩ | ⟨a₁, rfl, ea⟩
    · -- a line inside the middle: its colours are on the boundary lines
      obtain ⟨c, hcs, hcI⟩ := hs
      have inBoundary : c.1 ∈ (l ++ (s₀ ++ r)).map Prod.fst ∨
          c.1 ∈ (l ++ (t₀ ++ r)).map Prod.fst := by
        rcases IsPath.eq_or_exists_tgt hp₂ with rfl | ⟨z, hz, rfl⟩
        · exact Or.inl (List.mem_map_of_mem hcs)
        · have hz' : z ∈ w.map (Slice.whisker · l r) := by
            rw [em]; exact List.mem_append_left _ hz
          obtain ⟨z', hz'', rfl⟩ := List.mem_map.1 hz'
          simp only [Slice.tgt_whisker, List.mem_append] at hcs
          simp only [List.map_append, List.mem_append]
          rcases hcs with h | h | h
          · exact Or.inl (Or.inl (List.mem_map_of_mem h))
          · have := hc z' hz'' c h
            simp only [List.map_append, List.mem_append] at this
            tauto
          · exact Or.inl (Or.inr (Or.inr (List.mem_map_of_mem h)))
      rcases inBoundary with h | h <;> obtain ⟨c', hc', e'⟩ := List.mem_map.1 h
      · exact Or.inl ⟨b, [], _, by simp, hb, ⟨c', hc', e' ▸ hcI⟩⟩
      · exact Or.inr ⟨[], a, _, rfl, ha, rfl, ⟨c', hc', e' ▸ hcI⟩⟩
    · obtain ⟨v, hwv, ha₁⟩ := isPath_append_iff.1 hp₂
      obtain rfl := hwv.tgt_unique hw
      exact Or.inr ⟨_, _, _, ea, hq, ha₁, hs⟩

/-- A word changed at its middle into one whose evaluation differs by a scalar has values on the
lines outside the middle that differ by that scalar. -/
lemma exists_isLevelValue_of_smul_step (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t)
    {d d' : ClosedRibbonGraphDiagram C} {b a w w' : List (Slice C (CouponColour C))}
    {l r s₀ t₀ : List (TangleEnd C)} {c₀ : k}
    {hw : IsPath (l ++ (s₀ ++ r)) (w.map (Slice.whisker · l r)) (l ++ (t₀ ++ r))}
    {hw' : IsPath (l ++ (s₀ ++ r)) (w'.map (Slice.whisker · l r)) (l ++ (t₀ ++ r))}
    (hmid : evalPath id couponColour _ hw = c₀ • evalPath id couponColour _ hw')
    (hc : ColoursFrom s₀ t₀ w) (hb : IsPath [] b (l ++ (s₀ ++ r)))
    (ha : IsPath (l ++ (t₀ ++ r)) a [])
    (hd : d.slices = b ++ (w.map (Slice.whisker · l r) ++ a))
    (hd' : d'.slices = b ++ (w'.map (Slice.whisker · l r) ++ a)) {x : k}
    (hx : IsLevelValue t d x) : ∃ y, IsLevelValue t d' y ∧ x = c₀ * y := by
  -- a line in the lower region
  have lower : ∀ {p b₂ : List (Slice C (CouponColour C))} {s : List (TangleEnd C)},
      b = p ++ b₂ → ∀ (hp : IsPath [] p s), (∃ a ∈ s, I a.1) →
        ∃ y, IsLevelValue t d (c₀ * y) ∧ IsLevelValue t d' y := by
    intro p b₂ s e hp hs
    subst e
    obtain ⟨s', hp₂, hb₂⟩ := isPath_append_iff.1 hb
    obtain rfl := hp₂.tgt_unique hp
    have hq := hb₂.append (hw.append ha)
    have hq' := hb₂.append (hw'.append ha)
    have hS := hI.endsObject_mem hs
    refine ⟨t _ hS (evalPath id couponColour _ hq' ≫ evalPath id couponColour _ hp),
      ⟨_, p, _, hp, hq, hS, by simp [hd], hs, ?_⟩,
      ⟨_, p, _, hp, hq', hS, by simp [hd'], hs, rfl⟩⟩
    rw [evalPath_append id couponColour hb₂ (hw.append ha) hq,
      evalPath_append id couponColour hb₂ (hw'.append ha) hq',
      evalPath_append id couponColour hw ha, evalPath_append id couponColour hw' ha, hmid]
    simp only [Linear.smul_comp, Linear.comp_smul, Category.assoc, map_smul, smul_eq_mul]
  -- a line in the upper region
  have upper : ∀ {a₁ q : List (Slice C (CouponColour C))} {s : List (TangleEnd C)},
      a = a₁ ++ q → ∀ (hq : IsPath s q []), IsPath (l ++ (t₀ ++ r)) a₁ s → (∃ a ∈ s, I a.1) →
        ∃ y, IsLevelValue t d (c₀ * y) ∧ IsLevelValue t d' y := by
    intro a₁ q s e hq ha₁ hs
    subst e
    have hp := hb.append (hw.append ha₁)
    have hp' := hb.append (hw'.append ha₁)
    have hS := hI.endsObject_mem hs
    refine ⟨t _ hS (evalPath id couponColour _ hq ≫ evalPath id couponColour _ hp'),
      ⟨_, _, q, hp, hq, hS, by simp [hd], hs, ?_⟩,
      ⟨_, _, q, hp', hq, hS, by simp [hd'], hs, rfl⟩⟩
    rw [evalPath_append id couponColour hb (hw.append ha₁) hp,
      evalPath_append id couponColour hb (hw'.append ha₁) hp',
      evalPath_append id couponColour hw ha₁, evalPath_append id couponColour hw' ha₁, hmid]
    simp only [Linear.smul_comp, Linear.comp_smul, map_smul, smul_eq_mul]
  suffices h : ∃ y, IsLevelValue t d (c₀ * y) ∧ IsLevelValue t d' y by
    obtain ⟨y, hy, hy'⟩ := h
    exact ⟨y, hy', isLevelValue_unique ht hx hy⟩
  rcases exists_line_outside_middle hc hb ha hd hw hx with
    ⟨p, b₂, s, e, hp, hs⟩ | ⟨a₁, q, s, e, hq, ha₁, hs⟩
  · exact lower e hp hs
  · exact upper e hq ha₁ hs

/-- A word with moves at its middle gives the same value on every line outside the middle. -/
lemma isLevelValue_of_step (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t)
    {d d' : ClosedRibbonGraphDiagram C} {b a w w' : List (Slice C (CouponColour C))}
    {l r s₀ t₀ : List (TangleEnd C)} {h₀ : IsPath s₀ w t₀} {h₀' : IsPath s₀ w' t₀}
    (he : evalPath id couponColour w h₀ = evalPath id couponColour w' h₀')
    (hc : ColoursFrom s₀ t₀ w) (hb : IsPath [] b (l ++ (s₀ ++ r)))
    (ha : IsPath (l ++ (t₀ ++ r)) a [])
    (hd : d.slices = b ++ (w.map (Slice.whisker · l r) ++ a))
    (hd' : d'.slices = b ++ (w'.map (Slice.whisker · l r) ++ a)) {x : k}
    (hx : IsLevelValue t d x) : IsLevelValue t d' x := by
  obtain ⟨y, hy, rfl⟩ := exists_isLevelValue_of_smul_step (c₀ := 1) (hw := h₀.whisker l r)
    (hw' := h₀'.whisker l r) hI ht
    (by rw [one_smul, evalPath_whisker id couponColour l r h₀,
      evalPath_whisker id couponColour l r h₀', he]) hc hb ha hd hd' hx
  rwa [one_mul]

omit [RightRigidCategory C] [BraidedCategory C] [RibbonCategory C] [Preadditive C] in
/-- The rebracketing of a form and a state round an endomorphism of a strand with the unit. -/
lemma openStrand_coherence {V W : C} (e : V ⊗ W ⟶ 𝟙_ C) (n : 𝟙_ C ⟶ V ⊗ W)
    (g : V ⊗ 𝟙_ C ⟶ V ⊗ 𝟙_ C) :
    V ◁ (ρ_ W).hom ≫ ((e ≫ n) ≫ ((ρ_ V).inv ≫ g ≫ (ρ_ V).hom) ▷ W) ≫ V ◁ (ρ_ W).inv =
      (V ◁ (ρ_ W).hom ≫ e) ≫ (n ≫ V ◁ (ρ_ W).inv) ≫
        (V ◁ (λ_ (W ⊗ 𝟙_ C)).inv ≫ (α_ V (𝟙_ C) (W ⊗ 𝟙_ C)).inv) ≫ g ▷ (W ⊗ 𝟙_ C) ≫
          ((α_ V (𝟙_ C) (W ⊗ 𝟙_ C)).hom ≫ V ◁ (λ_ (W ⊗ 𝟙_ C)).hom) := by
  monoidal

/-- The closure of a graph with one upward end has on its topmost line the value of its
evaluation. -/
lemma isLevelValue_closeUp (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t) {V : C}
    (hV : I V) (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]) :
    IsLevelValue t T.closeUp (t V hV (cutEndomorphism T)) := by
  let a : TangleEnd C := (V, true)
  let lower : SlicedTangle C (CouponColour C) [] [a, a.flip] :=
    (ofGenerator (.cup a)).comp (T.whiskerRight [a.flip])
  let upper : SlicedTangle C (CouponColour C) [a, a.flip] [] := ofGenerator (.cap a)
  have hs : ∃ b ∈ [a, a.flip], I b.1 := ⟨a, by simp, hV⟩
  have hS := hI.endsObject_mem hs
  refine ⟨_, _, _, lower.isPath, upper.isPath, hS, ?_, hs, ?_⟩
  · exact (List.append_assoc _ _ _).symm
  change _ = t _ hS (upper.eval id couponColour ≫ lower.eval id couponColour)
  simp only [lower, upper]
  erw [eval_comp, eval_ofGenerator, eval_ofGenerator, eval_whiskerRight]
  have hVV : I (V ⊗ Vᘁ) := hI.tensor_right _ hV
  have hf : cutEndomorphism T =
      rightPartialTrace Vᘁ (((pivotalEvaluation V ≫ η_ V Vᘁ) ≫ cutEndomorphism T ▷ (Vᘁ : C))) := by
    have := rightPartialTrace_naturality (W := (Vᘁ : C)) (𝟙 V)
      (pivotalEvaluation V ≫ η_ V Vᘁ) (cutEndomorphism T)
    rw [id_whiskerRight, Category.id_comp, rightPartialTrace_evaluation_coevaluation] at this
    rw [this]; simp
  refine (congrArg (t V hV) hf).trans ((ht.right_partial hV hVV _).symm.trans ?_)
  have hcyc : ∀ u : V ⊗ (Vᘁ : C) ⟶ V ⊗ Vᘁ,
      t _ hVV u = t _ hS
        ((V ◁ (ρ_ (Vᘁ : C)).hom : V ⊗ ((Vᘁ : C) ⊗ 𝟙_ C) ⟶ V ⊗ Vᘁ) ≫
          u ≫ V ◁ (ρ_ (Vᘁ : C)).inv) := fun u => by
    refine Eq.trans ?_ (ht.cyclic hVV hS (u ≫ V ◁ (ρ_ (Vᘁ : C)).inv) (V ◁ (ρ_ (Vᘁ : C)).hom))
    exact congrArg (fun g => t _ hVV g)
      (by erw [Category.assoc, whiskerLeft_inv_hom, Category.comp_id])
  rw [hcyc]
  refine congrArg (fun g => t _ hS g) ?_
  rw [pivotalEvaluation_eq_leftEvaluation]
  exact openStrand_coherence (RibbonCategory.leftEvaluation V) (η_ V Vᘁ)
    (T.eval id couponColour)

variable (hG : RespectsCouponMoves (C := C) id couponColour)
include hG

/-- A move somewhere in the graph keeps the values on lines. -/
lemma isLevelValue_iff_of_step (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t)
    {d d' : ClosedRibbonGraphDiagram C} (h : Step IsotopyMove d d') (x : k) :
    IsLevelValue t d x ↔ IsLevelValue t d' x := by
  obtain ⟨b, a, w, w', l, r, m, hd, hd'⟩ := h
  obtain ⟨s₀, t₀, h₀, h₀', he⟩ := m.elim (evalEq_of_move id couponColour) (hG w w')
  have hc := coloursFrom_of_isotopyMove m h₀
  have p : IsPath [] (b ++ (w.map (Slice.whisker · l r) ++ a)) [] := hd ▸ d.isPath
  have p' : IsPath [] (b ++ (w'.map (Slice.whisker · l r) ++ a)) [] := hd' ▸ d'.isPath
  obtain ⟨u, hb, hwa⟩ := isPath_append_iff.1 p
  obtain ⟨v, hwv, ha⟩ := isPath_append_iff.1 hwa
  obtain ⟨u', hb', hwa'⟩ := isPath_append_iff.1 p'
  obtain ⟨v', hwv', -⟩ := isPath_append_iff.1 hwa'
  obtain rfl := hb.tgt_unique hb'
  obtain rfl : u = l ++ (s₀ ++ r) := by
    refine IsPath.src_unique ?_ hwv (h₀.whisker l r)
    rcases m with m | m
    · cases m <;> simp
    · obtain ⟨_, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, rfl, rfl⟩ := m <;> simp
  obtain rfl := hwv.tgt_unique (h₀.whisker l r)
  exact ⟨isLevelValue_of_step hI ht he (fun z hz => hc z (List.mem_append_left _ hz)) hb ha hd hd',
    isLevelValue_of_step hI ht he.symm (fun z hz => hc z (List.mem_append_right _ hz)) hb ha hd'
      hd⟩

/-- Isotopic graphs have the same values on lines. -/
lemma isLevelValue_iff_of_equivalent (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t)
    {d d' : ClosedRibbonGraphDiagram C} (h : Equivalent d d') (x : k) :
    IsLevelValue t d x ↔ IsLevelValue t d' x := by
  induction h with
  | rel d d' h => exact isLevelValue_iff_of_step hG hI ht h x
  | refl d => rfl
  | symm d d' _ ih => exact ih.symm
  | trans d d' d'' _ _ ih ih' => exact ih.trans ih'

/-- A renormalised value is the value on any line with a colour in the ideal. -/
lemma isLevelValue_of_isRenormalizedValue (hI : IsObjectIdeal I) (ht : IsModifiedTrace k I t)
    {L : ClosedRibbonGraphDiagram C} {x : k} (hx : IsRenormalizedValue k I t L x) :
    IsLevelValue t L x := by
  obtain ⟨V, hV, T, hT, rfl⟩ := hx
  exact (isLevelValue_iff_of_equivalent hG hI ht hT _).1 (isLevelValue_closeUp hI ht hV T)

omit hG [BraidedCategory C] [RibbonCategory C] [Preadditive C] in
/-- A line with an upward strand coloured `V` gives a cutting presentation at `V`. -/
lemma exists_isCuttingPresentation_of_split (d : ClosedRibbonGraphDiagram C) {V : C}
    {l r : List (TangleEnd C)} {p q : List (Slice C (CouponColour C))}
    (hp : IsPath [] p (l ++ ([(V, true)] ++ r))) (hq : IsPath (l ++ ([(V, true)] ++ r)) q [])
    (e : d.slices = p ++ q) :
    ∃ T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)], IsCuttingPresentation d T := by
  let A : DiagramCategory C (CouponColour C) := ⟨[(V, true)]⟩
  let L : DiagramCategory C (CouponColour C) := ⟨l⟩
  let R : DiagramCategory C (CouponColour C) := ⟨r⟩
  let f : 𝟙_ (DiagramCategory C (CouponColour C)) ⟶ L ⊗ (A ⊗ R) := DiagramCategory.homMk ⟨p, hp⟩
  let g : L ⊗ (A ⊗ R) ⟶ 𝟙_ (DiagramCategory C (CouponColour C)) := DiagramCategory.homMk ⟨q, hq⟩
  have htr : DiagramCategory.homMk (X := 𝟙_ _) (Y := 𝟙_ _) d =
      catTrace (rightPartialTrace R (leftPartialTrace L (g ≫ f))) := by
    rw [← catTrace_tensor_eq, IsSpherical.trace_eq, ← rightCatTrace_tensor_eq,
      ← IsSpherical.trace_eq, catTrace_comp_comm]
    refine Eq.trans ?_ (catTrace_unit (f ≫ g)).symm
    exact DiagramCategory.homMk_eq_of_slices e
  generalize rightPartialTrace R (leftPartialTrace L (g ≫ f)) = h at htr
  induction h using DiagramCategory.hom_ind with | h T => ?_
  refine ⟨T, ?_⟩
  refine Quotient.exact (Eq.trans ?_ htr.symm)
  have hη := DiagramCategory.generatorHom_cup_up (Coupon := CouponColour C) V
  have hε := DiagramCategory.generatorHom_cap_up (Coupon := CouponColour C) V
  rw [catTrace, leftQuantumTrace, comp_whiskerRight, Category.assoc]
  change _ = η_ A Aᘁ ≫ DiagramCategory.homMk T ▷ Aᘁ ≫ pivotalEvaluation A
  rw [pivotalEvaluation_eq_leftEvaluation]
  erw [← hη, ← hε]
  rfl

omit hG [BraidedCategory C] [RibbonCategory C] [Preadditive C] in
/-- A graph with an edge coloured in the class has a cutting presentation at such a colour. -/
lemma exists_isCuttingPresentation (d : ClosedRibbonGraphDiagram C) (h : HasEdgeColouredIn d I) :
    ∃ (V : C) (_ : I V) (T : SlicedTangle C (CouponColour C) [(V, true)] [(V, true)]),
      IsCuttingPresentation d T := by
  obtain ⟨x, hx, a, ha, hIa⟩ := h
  obtain ⟨p, q, e⟩ := List.append_of_mem hx
  obtain ⟨u, hp, hxs, hq⟩ := isPath_append_iff.1 (e ▸ d.isPath : IsPath [] (p ++ x :: q) [])
  -- a line with the colour
  obtain ⟨p, q, l, r, hp, hq, e⟩ : ∃ (p q : List (Slice C (CouponColour C)))
      (l r : List (TangleEnd C)), IsPath [] p (l ++ ([a] ++ r)) ∧
        IsPath (l ++ ([a] ++ r)) q [] ∧ d.slices = p ++ q := by
    rcases List.mem_append.1 ha with ha | ha <;> obtain ⟨l, r, el⟩ := List.append_of_mem ha
    · exact ⟨p, x :: q, l, r, by rw [List.singleton_append, ← el, hxs]; exact hp,
        ⟨by simp [el], hq⟩, e⟩
    · exact ⟨p ++ [x], q, l, r, hp.append ⟨hxs, by simp [IsPath, el]⟩,
        by rw [List.singleton_append, ← el]; exact hq, by simp [e]⟩
  obtain ⟨V, o⟩ := a
  cases o
  · -- turn the direction by a zigzag
    let b : TangleEnd C := (V, false)
    let z : List (Slice C (CouponColour C)) := [⟨[b], .cup b.flip, []⟩, ⟨[], .cap b, [b]⟩]
    have hz := ((WordIsotopic.of_move (s := [b]) (t := [b]) (Or.inl (Move.zigzagLeft b))
      (by simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt])
      (rfl : IsPath [b] ([] : List (Slice C (CouponColour C))) [b])).whisker l r).appendLeft hp
        |>.appendRight hq
    let d' : ClosedRibbonGraphDiagram C := ⟨_, hz.isPath_left⟩
    obtain ⟨hd', hd, equiv⟩ := hz
    have hd_eq : d = ⟨_, hd⟩ := SlicedTangle.ext (by simpa using e)
    obtain ⟨T, hT⟩ := exists_isCuttingPresentation_of_split d' (V := V) (l := l ++ [b])
      (r := b :: r)
      (p := p ++ [(⟨[b], .cup b.flip, []⟩ : Slice C (CouponColour C)).whisker l r])
      (q := (⟨[], .cap b, [b]⟩ : Slice C (CouponColour C)).whisker l r :: q)
      (hp.append ⟨by simp [Slice.src, Slice.whisker, Generator.src, b],
        by simp [IsPath, Slice.tgt, Slice.whisker, Generator.tgt, TangleEnd.flip, b]⟩)
      ⟨by simp [Slice.src, Slice.whisker, Generator.src, TangleEnd.flip, b],
        by simpa [Slice.tgt, Slice.whisker, Generator.tgt, b] using hq⟩
      (by simp [d', b])
    exact ⟨V, hIa, T, hd_eq ▸ hT.trans _ _ _ equiv⟩
  · obtain ⟨T, hT⟩ := exists_isCuttingPresentation_of_split d hp hq e
    exact ⟨V, hIa, T, hT⟩

end RenormalizedInvariant

end Canon
