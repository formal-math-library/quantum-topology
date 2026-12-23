import Canon.Other.Proofs.Lemmas.QuantumInvariant.CodeValue.Simple
import Canon.Other.Proofs.Lemmas.QuantumInvariant.FusionCode.Term
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PairingValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Value.Exists
import Canon.Other.Proofs.Lemmas.QuantumInvariant.TuraevViro.PairingSymm
import Canon.Other.Proofs.Lemmas.StateSum.Resolution

/-!
# The value of a code with a handle or a circle without crossings added

A lower circle with reversed words on its two sides contracts by itself, and the dual bases on it
count the states of one side. So a handle keeps the value, the weighted sum of these counts being
the dimension of the unit, a lower circle without crossings keeps it, and an upper circle without
crossings multiplies it by the dimension of the category.

## Main results

* `Canon.CrossingCode.IsSimple.categoryValue_addHandle`;
* `Canon.CrossingCode.IsSimple.categoryValue_addEmptyLower`;
* `Canon.CrossingCode.IsSimple.categoryValue_addEmptyUpper`.
-/

open CategoryTheory MonoidalCategory

noncomputable section

namespace Canon

namespace CrossingCode

universe w v u t

open StringNet (renameEnd renameEnds endsObject_renameEnds)
open StringNet.Block

variable {g g' n g₁ n₁ : ℕ}

section Codes

variable {c : CrossingCode g g' n} (σ : Bool)

/-- A handle keeps the code simple. -/
theorem IsSimple.addHandle (h : c.IsSimple) : (c.addHandle σ).IsSimple := by
  have hlist : ∀ {m : ℕ} (f : Fin m → List (Fin n)), (∀ i, (f i).Nodup) →
      (∀ p, ∃! i, p ∈ f i) →
      (∀ i, ((Fin.cons [Fin.last n] fun i => (f i).map Fin.castSucc :
        Fin (m + 1) → _) i).Nodup) ∧
      ∀ p, ∃! i, p ∈ (Fin.cons [Fin.last n] fun i => (f i).map Fin.castSucc :
        Fin (m + 1) → _) i := by
    intro m f hn he
    refine ⟨fun i => ?_, fun p => ?_⟩
    · induction i using Fin.cases with
      | zero => simp
      | succ i => simpa using (hn i).map (Fin.castSucc_injective n)
    · induction p using Fin.lastCases with
      | last =>
        refine ⟨0, by simp, fun i hi => ?_⟩
        induction i using Fin.cases with
        | zero => rfl
        | succ i => simp [Fin.castSucc_ne_last] at hi
      | cast p =>
        obtain ⟨i, hi, hu⟩ := he p
        refine ⟨i.succ, by simpa using hi, fun j hj => ?_⟩
        induction j using Fin.cases with
        | zero => simp [Fin.castSucc_ne_last] at hj
        | succ j => rw [hu j (by simpa using hj)]
  obtain ⟨h₁, h₂⟩ := hlist c.upper h.nodup_upper h.existsUnique_upper
  obtain ⟨h₃, h₄⟩ := hlist c.lower h.nodup_lower h.existsUnique_lower
  exact ⟨h₁, h₃, h₂, h₄⟩

/-- The crossing of a handle is its own successor. -/
theorem IsSimple.nextUpper_addHandle_last (h : c.IsSimple) :
    (c.addHandle σ).nextUpper (Fin.last n) = Fin.last n := by
  rw [(h.addHandle σ).nextUpper_apply (i := 0) (by simp [CrossingCode.addHandle])]
  simp [CrossingCode.addHandle]

/-- A handle does not change the successors of the other crossings. -/
theorem IsSimple.nextUpper_addHandle_castSucc (h : c.IsSimple) (p : Fin n) :
    (c.addHandle σ).nextUpper p.castSucc = (c.nextUpper p).castSucc := by
  obtain ⟨i, hi, -⟩ := h.existsUnique_upper p
  rw [(h.addHandle σ).nextUpper_apply (i := i.succ) (by simp [CrossingCode.addHandle, hi]),
    h.nextUpper_apply hi]
  show ((Fin.cons [Fin.last n] fun i => (c.upper i).map Fin.castSucc : Fin (g + 1) → _)
    i.succ).formPerm _ = _
  rw [Fin.cons_succ]
  obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hi
  have hn := h.nodup_upper i
  rw [List.formPerm_apply_getElem _ hn m hm,
    show ((c.upper i)[m] : Fin n).castSucc = ((c.upper i).map Fin.castSucc)[m]'(by simpa using hm)
      from (List.getElem_map _).symm,
    List.formPerm_apply_getElem _ (hn.map (Fin.castSucc_injective n)) m (by simpa using hm)]
  simp

/-- The half-segments of a handle. -/
theorem IsSimple.sideWord_addHandle_zero (h : c.IsSimple) (left : Bool) :
    (c.addHandle σ).sideWord 0 left = [(Fin.last n, left == σ)] := by
  have hs : (c.addHandle σ).nextUpper.symm (Fin.last n) = Fin.last n :=
    (c.addHandle σ).nextUpper.symm_apply_eq.2 (h.nextUpper_addHandle_last σ).symm
  have hl : (c.addHandle σ).lower 0 = [Fin.last n] := rfl
  have hp : (c.addHandle σ).isPositive (Fin.last n) = σ := by simp [CrossingCode.addHandle]
  cases left <;> cases σ <;> simp_all [sideWord, sideEnd]

/-- A handle does not change the other side words. -/
theorem IsSimple.sideWord_addHandle_succ (h : c.IsSimple) (j : Fin g') (left : Bool) :
    (c.addHandle σ).sideWord j.succ left = renameEnds Fin.castSucc (c.sideWord j left) := by
  have hs : ∀ p, (c.addHandle σ).nextUpper.symm p.castSucc = (c.nextUpper.symm p).castSucc :=
    fun p => (c.addHandle σ).nextUpper.symm_apply_eq.2
      (by rw [h.nextUpper_addHandle_castSucc, Equiv.apply_symm_apply])
  have hl : (c.addHandle σ).lower j.succ = (c.lower j).map Fin.castSucc := by
    simp [CrossingCode.addHandle]
  have he : ∀ p, (c.addHandle σ).sideEnd left p.castSucc =
      renameEnd Fin.castSucc (c.sideEnd left p) :=
    fun p => by
      have hp : (c.addHandle σ).isPositive p.castSucc = c.isPositive p := by
        simp [CrossingCode.addHandle]
      cases hc : c.isPositive p <;> cases left <;> simp [sideEnd, hp, hc, hs, renameEnd]
  rw [sideWord, sideWord, hl, renameEnds]
  cases left <;> simp [← List.map_reverse, he, Function.comp_def, renameEnd]

/-- An upper circle without crossings does not change the successors. -/
theorem nextUpper_swap_addEmptyLower (c : CrossingCode g g' n) :
    c.swap.addEmptyLower.swap.nextUpper = c.nextUpper := by
  show (List.ofFn fun i : Fin (g + 1) =>
    ((Fin.cons [] c.upper : Fin (g + 1) → List (Fin n)) i).formPerm).prod = _
  rw [List.ofFn_succ, List.prod_cons]
  simp only [Fin.cons_zero, Fin.cons_succ, List.formPerm_nil, one_mul]
  rfl

end Codes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategory C] [Preadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C]

/-- A lower circle with reversed words that contracts by itself multiplies the term by the number
of states on one side. -/
theorem colouredTerm_cons {c : CrossingCode g g' n} {c₁ : CrossingCode g₁ (g' + 1) n₁}
    (h : c.IsSimple) (h₁ : c₁.IsSimple) (emb : Fin n → Fin n₁) {F : Fin n → C}
    {F₁ : Fin n₁ → C}
    (hFF : F₁ ∘ emb = F) (hF : ∀ p, F (c.nextUpper p) = F p)
    (hF₁ : ∀ p, F₁ (c₁.nextUpper p) = F₁ p)
    (h0 : c₁.sideWord 0 true = TuraevViro.reverseEnds (c₁.sideWord 0 false))
    (hs : ∀ j left, c₁.sideWord j.succ left = renameEnds emb (c.sideWord j left))
    (hback : ∀ (S : List (StringNet.Block F₁)) z, S.map word = c₁.sideWords →
      Evaluates S z → ∀ φ ψ, ∃ z', Evaluates (c.sideBlocks (F := F) φ ψ) z') :
    c₁.colouredTerm k hF₁ =
      (Module.finrank k (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord 0 false)) : k) *
        c.colouredTerm k hF := by
  subst hFF
  classical
  have hobj : ∀ j left, endsObject F₁ (c₁.sideWord j.succ left) =
      endsObject (F₁ ∘ emb) (c.sideWord j left) := fun j left => by
    rw [hs]
    exact endsObject_renameEnds F₁ emb _
  let E : ∀ j left, (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j.succ left)) ≃ₗ[k]
      (𝟙_ C ⟶ endsObject (F₁ ∘ emb) (c.sideWord j left)) := fun j left =>
    Linear.homCongr k (Iso.refl _) (eqToIso (hobj j left))
  have hE : ∀ j left f, HEq f (E j left f) := fun j left f => by
    simp only [E, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp, eqToIso.hom]
    exact (comp_eqToHom_heq f (hobj j left)).symm
  have hpair : ∀ j x y, c.sidePairing k hF j (E j false x) (E j true y) =
      c₁.sidePairing k hF₁ j.succ x y := fun j x y => by
    have key : ∀ {L : List (TangleEnd (Fin n₁))} (_ : renameEnds emb (c.sideWord j false) = L)
        (u : 𝟙_ C ⟶ endsObject F₁ L)
        (u' : 𝟙_ C ⟶ endsObject (F₁ ∘ emb) (c.sideWord j false))
        (v : 𝟙_ C ⟶ endsObject F₁ (TuraevViro.reverseEnds L))
        (v' : 𝟙_ C ⟶ endsObject (F₁ ∘ emb) (TuraevViro.reverseEnds (c.sideWord j false))),
        HEq u u' → HEq v v' → TuraevViro.statePairing F₁ k L u v =
          TuraevViro.statePairing (F₁ ∘ emb) k (c.sideWord j false) u' v' := by
      rintro _ rfl u u' v v' hu hv
      exact TuraevViro.statePairing_renameEnds F₁ emb k _ hu hv
    exact (key (hs j false).symm x (E j false x) _ _ (hE j false x)
      ((comp_eqToHom_heq y _).trans ((hE j true y).trans (comp_eqToHom_heq _ _).symm))).symm
  have hblocks : ∀ φ ψ, c₁.sideBlocks (F := F₁) φ ψ =
      [(⟨c₁.sideWord 0 true, ψ 0⟩ : StringNet.Block F₁),
        ⟨c₁.sideWord 0 false, φ 0⟩] ++
        (c.sideBlocks (fun j => E j false (φ j.succ)) fun j => E j true (ψ j.succ)).map
          (StringNet.Block.rename F₁ emb) := fun φ ψ => by
    simp only [sideBlocks, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
      List.map_flatMap, List.map_cons, List.map_nil]
    refine congrArg _ (List.flatMap_congr fun j _ => ?_)
    rw [rename_eq_mk _ (hs j true).symm (hE j true (ψ j.succ)),
      rename_eq_mk _ (hs j false).symm (hE j false (φ j.succ))]
  have hvalue : ∀ φ ψ, scalarValue k (c₁.sideBlocks (F := F₁) φ ψ) =
      c₁.sidePairing k hF₁ 0 (φ 0) (ψ 0) *
        scalarValue k
          (c.sideBlocks (fun j => E j false (φ j.succ)) fun j => E j true (ψ j.succ)) := by
    intro φ ψ
    set R := c.sideBlocks (fun j => E j false (φ j.succ)) fun j => E j true (ψ j.succ)
    by_cases hR : ∃ z, Evaluates R z
    · obtain ⟨z, hz⟩ := hR
      have h2 := evaluates_statePairing k (c₁.sideWord 0 false) (φ 0)
        (ψ 0 ≫ eqToHom (c₁.endsObject_sideWord_true hF₁ 0))
      rw [show (⟨TuraevViro.reverseEnds (c₁.sideWord 0 false),
          ψ 0 ≫ eqToHom (c₁.endsObject_sideWord_true hF₁ 0)⟩ : StringNet.Block F₁) =
          ⟨c₁.sideWord 0 true, ψ 0⟩ from ext' h0.symm (comp_eqToHom_heq _ _)] at h2
      have h3 := h2.append hz.rename
      rw [← hblocks] at h3
      rw [scalarValue_eq k (h₁.nodup_darts_sideBlocks φ ψ) h3,
        scalarValue_eq k (h.nodup_darts_sideBlocks _ _) hz, End.mul_def, endScalar_comp, mul_comm]
      simp [sidePairing]
    · rw [show scalarValue k R = 0 from dif_neg hR, mul_zero]
      exact dif_neg fun ⟨z, hz⟩ => hR (hback _ z (c₁.map_word_sideBlocks φ ψ) hz _ _)
  rw [colouredTerm_eq_sum k h hF fun j =>
    (Module.finBasis k (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j.succ false))).map (E j false)]
  unfold colouredTerm pairingContraction
  have hdual : ∀ (j : Fin g') (a : Fin (Module.finrank k
      (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j.succ false)))),
      E j true (pairingDualBasis (c₁.sidePairing k hF₁ j.succ)
          (c₁.sidePairing_flip_bijective hF₁ j.succ) (Module.finBasis k _) a) =
        pairingDualBasis (c.sidePairing k hF j) (c.sidePairing_flip_bijective hF j)
          ((Module.finBasis k (𝟙_ C ⟶ endsObject F₁ (c₁.sideWord j.succ false))).map
            (E j false)) a := fun j a =>
    eq_pairingDualBasis _ _ _ _ _ fun i => by
      rw [Module.Basis.map_apply, hpair, pairing_pairingDualBasis]
  have split : ∀ (α : Fin (g' + 1) → ℕ) (f : (∀ j, Fin (α j)) → k)
      (G : (∀ j : Fin g', Fin (α j.succ)) → k), (∀ i, f i = G fun j => i j.succ) →
      ∑ i, f i = (α 0 : k) * ∑ i, G i := fun α f G hf => by
    rw [← (Fin.consEquiv fun j => Fin (α j)).sum_comp f, Fintype.sum_prod_type]
    simp [hf, Fin.consEquiv_apply]
  refine ((Finset.sum_congr (by ext; simp) fun _ _ => rfl).trans (split _ _ _ fun i => ?_)).trans
    (congrArg _ (Finset.sum_congr (by ext; simp) fun _ _ => rfl))
  beta_reduce
  rw [hvalue, pairing_pairingDualBasis, if_pos rfl, one_mul]
  simp only [hdual, Module.Basis.map_apply]

/-- A lower circle without crossings keeps the value. -/
theorem IsSimple.categoryValue_addEmptyLower {ι : Type t} [Fintype ι] (J : ι → C)
    {c : CrossingCode g g' n} (h : c.IsSimple) :
    c.addEmptyLower.categoryValue k J = c.categoryValue k J := by
  rw [h.addEmptyLower.categoryValue_eq k J, h.categoryValue_eq k J]
  refine Finset.sum_congr rfl fun col _ => ?_
  refine congrArg₂ (· * ·) rfl ?_
  have hF : h.addEmptyLower.segmentColour J col = h.segmentColour J col := funext fun p =>
    congrArg (fun i => J (col i)) (h.addEmptyLower.upperCircle_eq_iff.2
      ((h.upperCircle_eq_iff (i := h.upperCircle p)).1 rfl))
  rw [colouredTerm_cons h h.addEmptyLower id (c₁ := c.addEmptyLower)
    (F₁ := h.addEmptyLower.segmentColour J col) hF (h.segmentColour_nextUpper J col)
    (h.addEmptyLower.segmentColour_nextUpper J col) rfl (fun j left => (List.map_id _).symm)]
  · have hfin : Module.finrank k (End (𝟙_ C)) = 1 := by
      rw [← (LinearEquiv.ofBijective (LinearMap.toSpanSingleton k (End (𝟙_ C)) (𝟙 _))
        (HasScalarEnd_o.bijective_smul_id (k := k) (X := 𝟙_ C))).finrank_eq, Module.finrank_self]
    rw [show Module.finrank k (𝟙_ C ⟶ endsObject (h.addEmptyLower.segmentColour J col)
      (c.addEmptyLower.sideWord 0 false)) = 1 from hfin, Nat.cast_one, one_mul]
  · intro S z hw hz φ ψ
    obtain ⟨B₁, S₁, rfl, hB₁, hS₁⟩ := List.map_eq_cons_iff.1 (hw.trans
      (show c.addEmptyLower.sideWords = [] :: [] :: c.sideWords by
        simp only [sideWords, List.finRange_succ, List.flatMap_cons, List.flatMap_map]
        rfl))
    obtain ⟨B₂, R, rfl, hB₂, hR⟩ := List.map_eq_cons_iff.1 hS₁
    obtain ⟨z', hz'⟩ := exists_evaluates_of_append (E := [B₁, B₂]) (R := R) hz
      (by simp [hB₁, hB₂]) (by
        rw [darts, List.flatMap_def, hR]
        exact h.nodup_flatten_sideWords)
    exact exists_evaluates_of_words hz' id _ (by
      rw [map_word_sideBlocks, ← hR]
      exact List.map_congr_left fun B _ => (List.map_id B.word).symm)

/-- A handle keeps the value. -/
theorem IsSimple.categoryValue_addHandle {ι : Type t} [Fintype ι] [DecidableEq ι] {J : ι → C}
    (hJ : IsCompleteSimpleFamily k J) {c : CrossingCode g g' n} (h : c.IsSimple) (σ : Bool) :
    (c.addHandle σ).categoryValue k J = c.categoryValue k J := by
  have h₁ := h.addHandle σ
  have hupper : ∀ (a : ι) (col : Fin g → ι),
      h₁.segmentColour J (Fin.cons a col) (Fin.last n) = J a ∧
        h₁.segmentColour J (Fin.cons a col) ∘ Fin.castSucc = h.segmentColour J col := by
    refine fun a col => ⟨?_, funext fun p => ?_⟩
    · show J ((Fin.cons a col : Fin (g + 1) → ι) (h₁.upperCircle (Fin.last n))) = J a
      rw [h₁.upperCircle_eq_iff (i := 0) |>.2 (by simp [CrossingCode.addHandle]), Fin.cons_zero]
    · show J ((Fin.cons a col : Fin (g + 1) → ι) (h₁.upperCircle p.castSucc)) = _
      rw [h₁.upperCircle_eq_iff (i := (h.upperCircle p).succ) |>.2 (by
        simpa [CrossingCode.addHandle] using (h.upperCircle_eq_iff (i := h.upperCircle p)).1 rfl),
        Fin.cons_succ]
      rfl
  have hone : ∑ a, qdim k (J a) *
      (Module.finrank k
        (𝟙_ C ⟶ endObject (fun _ : Unit => J a) ((), false == σ) ⊗ 𝟙_ C) : k) =
        1 := by
    have hq : qdim k (𝟙_ C) = 1 := by
      rw [qdim, catDim_unit]; simp
    refine Eq.trans (Finset.sum_congr rfl fun a _ => ?_) ((hJ.qdim_eq_sum_finrank _).symm.trans hq)
    refine congrArg (fun m : ℕ => qdim k (J a) * (m : k)) ?_
    cases false == σ
    · let _ := exactPairingDualSelf (J a)
      exact (HomFinrank.finrank_hom_unit_tensor ((J a)ᘁ : C) (J a) (𝟙_ C))
    · exact (HomFinrank.finrank_hom_congr (Iso.refl _) (ρ_ (J a))).trans
        (StateSum.finrank_hom_comm _ _)
  rw [h₁.categoryValue_eq k J, h.categoryValue_eq k J, ← (Fin.consEquiv fun _ => ι).sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun col _ => ?_
  have hw : ∀ a, (c.addHandle σ).colourWeight k J (Fin.cons a col) =
      qdim k (J a) * c.colourWeight k J col := fun a => by
    rw [colourWeight, colourWeight, Fin.prod_univ_succ]
    simp [CrossingCode.addHandle]
  have hterm : ∀ a, (c.addHandle σ).colouredTerm k
      (h₁.segmentColour_nextUpper J (Fin.cons a col)) =
      (Module.finrank k
        (𝟙_ C ⟶ endObject (fun _ : Unit => J a) ((), false == σ) ⊗ 𝟙_ C) : k) *
        c.colouredTerm k (h.segmentColour_nextUpper J col) := fun a => by
    rw [colouredTerm_cons h h₁ Fin.castSucc (hupper a col).2 (h.segmentColour_nextUpper J col)
      _ ?_ (h.sideWord_addHandle_succ σ)]
    · rw [h.sideWord_addHandle_zero]
      have : endsObject (h₁.segmentColour J (Fin.cons a col)) [(Fin.last n, false == σ)] =
          endObject (fun _ : Unit => J a) ((), false == σ) ⊗ 𝟙_ C := by
        cases false == σ <;>
          exact congrArg (· ⊗ 𝟙_ C) (by simp [endObject, (hupper a col).1])
      rw [this]
    · intro S z hS hz φ ψ
      have hsw : (c.addHandle σ).sideWords = [(Fin.last n, σ)] :: [(Fin.last n, !σ)] ::
          c.sideWords.map (renameEnds Fin.castSucc) := by
        simp only [sideWords, List.finRange_succ, List.flatMap_cons, List.flatMap_map,
          List.map_flatMap, h.sideWord_addHandle_zero, h.sideWord_addHandle_succ]
        cases σ <;> rfl
      obtain ⟨B₁, S₁, rfl, hB₁, hS₁⟩ := List.map_eq_cons_iff.1 (hS.trans hsw)
      obtain ⟨B₂, R, rfl, hB₂, hR⟩ := List.map_eq_cons_iff.1 hS₁
      obtain ⟨χ₁, rfl⟩ := exists_eq_mk B₁ (v := [] ++ ([(Fin.last n, σ)] ++ [])) hB₁
      obtain ⟨χ₂, rfl⟩ := exists_eq_mk B₂ (v := TangleEnd.flip (Fin.last n, σ) :: [])
        hB₂
      have hnd : (darts ((⟨_, χ₁⟩ : StringNet.Block
          (h₁.segmentColour J (Fin.cons a col))) ::
          ⟨_, χ₂⟩ :: R)).Nodup := by
        rw [darts, List.flatMap_def]
        rw [hS]
        exact h₁.nodup_flatten_sideWords
      obtain ⟨z', hz'⟩ := exists_evaluates_of_append (E := [_]) (R := R)
        (hz.of_step hnd (.join [] _ [] χ₁ χ₂ R)) (by simp [StringNet.Block.apply])
        ((hnd.sublist (by simp [darts])))
      rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨q⟩⟩
      · obtain ⟨zs, hzs⟩ := exists_eq_map_nil (c.sideBlocks (F := h.segmentColour J col) φ ψ)
          fun B _ => List.eq_nil_iff_forall_not_mem.2 fun b _ => hn.false b.1
        rw [hzs]
        exact ⟨_, Evaluates.scalar zs⟩
      · refine exists_evaluates_of_words hz' (Fin.lastCases q id) _ ?_
        rw [map_word_sideBlocks,
          show R.map (fun B => renameEnds (fun i =>
              Fin.lastCases (motive := fun _ => Fin n) q id i) B.word) =
            (R.map word).map (renameEnds fun i => Fin.lastCases (motive := fun _ => Fin n) q id i)
            from (List.map_map (l := R)).symm, hR]
        simp [renameEnds, renameEnd, Function.comp_def]
    · rw [h.sideWord_addHandle_zero, h.sideWord_addHandle_zero]
      cases σ <;> rfl
  show ∑ a, (c.addHandle σ).colourWeight k J (Fin.cons a col) *
    (c.addHandle σ).colouredTerm k (h₁.segmentColour_nextUpper J (Fin.cons a col)) = _
  simp only [hw, hterm]
  calc _ = ∑ a, qdim k (J a) * (Module.finrank k
          (𝟙_ C ⟶ endObject (fun _ : Unit => J a) ((), false == σ) ⊗ 𝟙_ C) : k) *
        (c.colourWeight k J col * c.colouredTerm k (h.segmentColour_nextUpper J col)) :=
      Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by rw [← Finset.sum_mul, hone, one_mul]

/-- An upper circle without crossings multiplies the value by the dimension of the category. -/
theorem IsSimple.categoryValue_addEmptyUpper {ι : Type t} [Fintype ι] (J : ι → C)
    {c : CrossingCode g g' n} (h : c.IsSimple) :
    c.swap.addEmptyLower.swap.categoryValue k J =
      StateSum.familyDimension k J * c.categoryValue k J := by
  have h₁ := h.swap.addEmptyLower.swap
  set c₁ := c.swap.addEmptyLower.swap with hc₁
  have hcol : ∀ (a : ι) col, h₁.segmentColour J (Fin.cons a col) = h.segmentColour J col :=
    fun a col => funext fun p => by
      show J ((Fin.cons a col : Fin (g + 1) → ι) (h₁.upperCircle p)) = _
      rw [h₁.upperCircle_eq_iff (i := (h.upperCircle p).succ) |>.2 (by
        simpa [hc₁, CrossingCode.swap, CrossingCode.addEmptyLower] using
          (h.upperCircle_eq_iff (i := h.upperCircle p)).1 rfl), Fin.cons_succ]
      rfl
  have key : ∀ {W W' : Fin g' → Bool → List (TangleEnd (Fin n))} (_ : W = W')
      (F : Fin n → C)
      (H : ∀ j, endsObject F (W j true) = endsObject F (TuraevViro.reverseEnds (W j false)))
      (H' : ∀ j, endsObject F (W' j true) = endsObject F (TuraevViro.reverseEnds (W' j false)))
      hB hB',
      pairingContraction (fun j => (TuraevViro.statePairing F k (W j false)).compl₂
          (Linear.rightComp k (𝟙_ C) (eqToHom (H j)))) hB (fun φ ψ => scalarValue k
          ((List.finRange g').flatMap fun j =>
            [(⟨W j true, ψ j⟩ : StringNet.Block F), ⟨W j false, φ j⟩])) =
        pairingContraction (fun j => (TuraevViro.statePairing F k (W' j false)).compl₂
          (Linear.rightComp k (𝟙_ C) (eqToHom (H' j)))) hB' (fun φ ψ => scalarValue k
          ((List.finRange g').flatMap fun j =>
            [(⟨W' j true, ψ j⟩ : StringNet.Block F), ⟨W' j false, φ j⟩])) := by
    rintro W _ rfl F H H' hB hB'; rfl
  have hside : c₁.sideWord = c.sideWord := funext fun j => funext fun left => by
    have hn : c₁.nextUpper = c.nextUpper := nextUpper_swap_addEmptyLower c
    unfold sideWord sideEnd
    rw [hn]
    rfl
  have hterm : ∀ {F F' : Fin n → C} (_ : F = F') (hF : ∀ p, F (c₁.nextUpper p) = F p)
      (hF' : ∀ p, F' (c.nextUpper p) = F' p), c₁.colouredTerm k hF = c.colouredTerm k hF' := by
    rintro F _ rfl hF hF'
    exact key hside F _ _ _ _
  rw [h₁.categoryValue_eq k J, h.categoryValue_eq k J, ← (Fin.consEquiv fun _ => ι).sum_comp,
    Fintype.sum_prod_type, StateSum.familyDimension, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun col _ => ?_
  show c₁.colourWeight k J (Fin.cons a col) *
    c₁.colouredTerm k (h₁.segmentColour_nextUpper J (Fin.cons a col)) = _
  rw [hterm (hcol a col) _ (h.segmentColour_nextUpper J col), colourWeight, colourWeight,
    Fin.prod_univ_succ]
  simp [hc₁, CrossingCode.swap, CrossingCode.addEmptyLower, pow_two, mul_assoc]

end CrossingCode

end Canon

end
