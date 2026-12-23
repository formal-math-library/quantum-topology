import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.TypicalDimension
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Abelian.Code
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.AddCircle
import Canon.Other.Proofs.Lemmas.Knot.CodeValue.Step

/-!
# A circle of the two-dimensional module beside a code

A free circle coloured by the two-dimensional module multiplies the normalised value of a code by
the value `-A² - A⁻²` of a circle, at `A = ω q^(1/2)`.

## Main result

* `Canon.UnrolledWeightModule.codeValue_addCircle`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon

namespace CodeValue

open SlicedTangle

variable {κ X : Type} {e : X → End κ} {G : Edges e}

/-- A vertex without slots beside a state stands first in a value of the whole. -/
theorem Value.closed_cons (v : Vertex e) (hv : v.slots = []) {S : State e} {w : Word κ}
    (h : Value G S w) : Value G (v.cls ::ₘ S) (v.word ++ w) := by
  induction h with
  | done l hl =>
    exact Value.done (G := G) (v :: l) (List.forall_mem_cons.2 ⟨hv, hl⟩)
  | step x hc _ ih => exact .step x (hc.cons _) ih

end CodeValue

namespace UnrolledWeightModule

open SlicedTangle RenormalizedInvariant CodeValue LinkDiagram

variable {r : ℕ} [r.AtLeastTwo] {ι : Type} [DecidableEq ι] {α : ι → ℂ} {ω : ℂˣ}

private lemma cupCap_carry {C : Type*} [Category C] [MonoidalCategory C] {A B A' B' : C}
    {e : A ≅ A'} {e' : B ≅ B'} {c : 𝟙_ C ⟶ A ⊗ B} {c' : 𝟙_ C ⟶ A' ⊗ B'}
    {p : A ⊗ B ⟶ 𝟙_ C} {p' : A' ⊗ B' ⟶ 𝟙_ C} (hc : c ≫ (e.hom ⊗ₘ e'.hom) = c')
    (hp : (e.inv ⊗ₘ e'.inv) ≫ p = p') : c' ≫ p' = c ≫ p := by
  rw [← hc, ← hp, Category.assoc, tensorHom_comp_tensorHom_assoc]
  simp

private lemma cupCap_padded {C : Type*} [Category C] [MonoidalCategory C] {A B : C}
    (c : 𝟙_ C ⟶ A ⊗ B) (p : A ⊗ B ⟶ 𝟙_ C) :
    ((λ_ (𝟙_ C)).inv ≫ c ▷ 𝟙_ C ≫ (α_ A B (𝟙_ C)).hom) ≫
      (α_ A B (𝟙_ C)).inv ≫ p ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom = c ≫ p := by
  simp [← unitors_equal, ← unitors_inv_equal]

/-- The circle of the two-dimensional module drawn alone. -/
private lemma evalPath_circle
    (h : IsPath [] ([⟨[], .cup (doublet r, true), []⟩, ⟨[], .cap (doublet r, true), []⟩] :
      List (Slice _ (CouponColour (UnrolledWeightModule r)))) [])
    (h' : IsPath [] ([] : List (Slice _ (CouponColour (UnrolledWeightModule r)))) []) :
    evalPath id couponColour _ h = (-(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2) •
      evalPath id couponColour _ h' := by
  have hcc : cupMap id (doublet r, true) ≫ capMap id (doublet r, true) =
      (-(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2) • 𝟙 (𝟙_ (UnrolledWeightModule r)) := by
    rw [← doubletCup_doubletCap]
    exact (cupCap_carry (cupMap_doubletEndIso true) (capMap_doubletEndIso true)).symm
  simp only [evalPath, Slice.eval]
  erw [padEnds_cup, padEnds_cap]
  simp only [eqToHom_refl]
  erw [Category.id_comp, Category.comp_id, Category.id_comp]
  exact (cupCap_padded _ _).trans hcc

/-- The circle coloured by the two-dimensional module, as a word. -/
private abbrev circleWord : Word (ι ⊕ Unit) :=
  [⟨[], .cup (Sum.inr (), true), []⟩, ⟨[], .cap (Sum.inr (), true), []⟩]

omit [DecidableEq ι] in
/-- A value beside the circle is on a line of the word. -/
private lemma exists_isLevelValue_of_circle (hr : 3 ≤ r) {w : Word (ι ⊕ Unit)}
    (hw : IsPath [] w []) (hfull : IsPath [] (circleWord ++ w) []) {x : ℂ}
    (hx : IsLevelValue (typicalTrace r)
      ((⟨circleWord ++ w, hfull⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) x) :
    ∃ y, IsLevelValue (typicalTrace r)
      ((⟨w, hw⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) y := by
  obtain ⟨s, p, q, hp, hq, hS, e, hmem, -⟩ := hx
  have hno : ∀ d : Bool, ¬ ((∃ a ∈ ([(doublet r, d), (doublet r, !d)] : List (TangleEnd _)),
      rightIdealGeneratedBy (idealGenerator r) a.1)) := fun d => by
    rintro ⟨a, ha, hI⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> exact not_generated_doublet hr hI
  rcases p with _ | ⟨c₁, _ | ⟨c₂, p'⟩⟩
  · obtain rfl : [] = s := hp
    obtain ⟨a, ha, -⟩ := hmem
    exact absurd ha List.not_mem_nil
  · simp [colourStrands, circleWord, Slice.colourStrands, Generator.colourStrands] at e
    obtain ⟨rfl, -⟩ := e
    obtain ⟨-, rfl⟩ := hp
    exact absurd (by simpa [abelianColour, Slice.tgt, Generator.tgt, TangleEnd.flip] using hmem)
        (hno true)
  · simp [colourStrands, circleWord, Slice.colourStrands, Generator.colourStrands] at e
    obtain ⟨rfl, rfl, e⟩ := e
    obtain ⟨-, -, hp'⟩ := hp
    exact ⟨_, s, p', q, by simpa [Slice.tgt, Generator.tgt] using hp', hq, hS, e, hmem, rfl⟩

/-- A circle coloured by the two-dimensional module multiplies the value of a word. -/
theorem wordValue_circle (hr : 3 ≤ r) (hω : (ω : ℂ) ^ 2 = -1) {w : Word (ι ⊕ Unit)}
    (hw : IsPath [] w []) :
    wordValue r α (circleWord ++ w) *
        ((selfWeight (framingUnit r ω) (circleWord ++ w) : ℂˣ) : ℂ) =
      (-((ω : ℂ) * qPow r (1 / 2)) ^ 2 - (((ω : ℂ) * qPow r (1 / 2))⁻¹) ^ 2) *
        (wordValue r α w * ((selfWeight (framingUnit r ω) w : ℂˣ) : ℂ)) := by
  have hc : IsPath [] (circleWord : Word (ι ⊕ Unit)) [] := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have hfull := hc.append hw
  by_cases hex : ∃ y, IsLevelValue (typicalTrace r)
      ((⟨w, hw⟩ : SlicedTangle _ _ [] []).colourStrands (abelianColour r α)) y
  · obtain ⟨x, hx⟩ := hex
    set δ : ℂ := -(qPow r (1 / 2)) ^ 2 - ((qPow r (1 / 2))⁻¹) ^ 2 with hδ
    have hδ0 : δ ≠ 0 := doublet_circle_ne_zero hr
    have hpath : IsPath [] ((circleWord : Word (ι ⊕ Unit)).map
        (Slice.colourStrands (abelianColour r α)) :
          List (Slice _ (CouponColour (UnrolledWeightModule r)))) [] :=
      hc.colourStrands (abelianColour r α)
    have hnil : IsPath [] ([] : List (Slice _ (CouponColour (UnrolledWeightModule r)))) [] := rfl
    obtain ⟨y, hy, hxy⟩ := exists_isLevelValue_of_smul_step
      (ModifiedTraceConstruction.isObjectIdeal_rightIdealGeneratedBy _)
      isModifiedTrace_typicalTrace (c₀ := δ⁻¹) (l := []) (r := []) (s₀ := []) (t₀ := [])
      (b := []) (a := w.map (Slice.colourStrands (abelianColour r α))) (w := [])
      (w' := (circleWord : Word (ι ⊕ Unit)).map (Slice.colourStrands (abelianColour r α)))
      (d' := (⟨circleWord ++ w, hfull⟩ : SlicedTangle _ _ [] []).colourStrands
        (abelianColour r α))
      (hw := hnil) (hw' := by simpa using hpath)
      (((congrArg (δ⁻¹ • ·) (evalPath_circle hpath hnil)).trans (by
        rw [smul_smul, inv_mul_cancel₀ hδ0, one_smul]; rfl)).symm)
      (fun z hz => absurd hz List.not_mem_nil) rfl (hw.colourStrands _) (by simp [colourStrands])
      (by simp [colourStrands]) hx
    rw [wordValue_mul_selfWeight hfull hy, wordValue_mul_selfWeight hw hx, framedWeight_append,
      hxy]
    have hfw : framedWeight (Sum.inr ()) (skeinWeight r α ω) (circleWord : Word (ι ⊕ Unit)) =
        -1 := by
      simp [framedWeight, turningParity, selfWeight, Slice.turningFactor, Slice.selfFactor]
    rw [hfw]
    push_cast
    have hq : qPow r (1 / 2) ≠ 0 := qPow_ne_zero _ _
    have hωω : ((ω : ℂ) * qPow r (1 / 2)) ^ 2 = -(qPow r (1 / 2)) ^ 2 := by
      rw [mul_pow, hω, neg_one_mul]
    rw [inv_pow, hωω, show -(-(qPow r (1 / 2)) ^ 2) - (-(qPow r (1 / 2)) ^ 2)⁻¹ = -δ by
      rw [hδ, inv_neg, inv_pow]; ring]
    field_simp
  · rw [wordValue_eq_zero fun h x hx => hex (exists_isLevelValue_of_circle hr hw h hx),
      wordValue_eq_zero fun _ x hx => hex ⟨x, hx⟩]
    simp

/-- A circle coloured by the two-dimensional module multiplies the value of a planar code. -/
theorem codeValue_addCircle (hr : 3 ≤ r) (hω : (ω : ℂ) ^ 2 = -1) {D : LinkDiagram}
    [inst : D.Colouring (ι ⊕ Unit)] [inst' : D.addCircle.Colouring (ι ⊕ Unit)] (hP : D.IsPlanar)
    (hcol : ∀ x, D.addCircle.colour x = D.colour x)
    (hcirc : D.addCircle.circleColours = Sum.inr () ::ₘ D.circleColours) :
    codeValue r α ω D.addCircle =
      (-((ω : ℂ) * qPow r (1 / 2)) ^ 2 - (((ω : ℂ) * qPow r (1 / 2))⁻¹) ^ 2) *
        codeValue r α ω D := by
  obtain ⟨col', ce', co', circ'⟩ := inst'
  obtain rfl : col' = D.colour := funext hcol
  let I : D.addCircle.Colouring (ι ⊕ Unit) := ⟨D.colour, ce', co', circ'⟩
  obtain ⟨w, hw⟩ := exists_hasValue (κ := ι ⊕ Unit) hP
  have hP' : D.addCircle.IsPlanar := hP
  have hv := Value.closed_cons (D.circleVertex (Sum.inr ())) rfl hw
  have hv' : D.addCircle.HasValue
      (circleWord ++ w) := by
    have hS : @codeState D.addCircle (ι ⊕ Unit) ⟨D.colour, ce', co', circ'⟩ =
        (D.circleVertex (Sum.inr ())).cls ::ₘ D.codeState := by
      rw [codeState, hcirc, Multiset.map_cons, Multiset.add_cons]
      rfl
    show Value D.codeEdges D.addCircle.codeState _
    rw [hS]
    exact hv
  rw [codeValue_eq hP' hv', codeValue_eq hP hw]
  have hwt : @codeWeight r ι ω D.addCircle ⟨D.colour, ce', co', circ'⟩ = codeWeight r ω D :=
    rfl
  rw [hwt]
  have h := wordValue_circle (r := r) (α := α) hr hω (Value.isPath hw)
  rw [selfWeight_append, show selfWeight (framingUnit r ω) (circleWord : Word (ι ⊕ Unit)) = 1 by
    simp [selfWeight, Slice.selfFactor], one_mul, ← mul_assoc] at h
  rw [mul_right_cancel₀ (Units.ne_zero _) h, mul_assoc]

end UnrolledWeightModule

end Canon
