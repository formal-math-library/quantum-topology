import Canon.Other.Proofs.Lemmas.Category.Ribbon.Spherical
import Canon.Other.Proofs.Lemmas.Knot.Tangle.CupsSlide
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ClosedWord

/-!
# A closed word and its mirror on the dual line

Carried round nested minima, a word on a line becomes the word with the places read from the other
side, in the opposite order, on the dual line. In a ribbon category the two closed words have one
trace.

## Main definitions

* `Canon.BraidLine.mirrorLetters`: the word read from the other side.

## Main results

* `Canon.BraidLine.catTrace_act_mirror`
-/

open CategoryTheory MonoidalCategory ExactPairing

namespace Canon.BraidLine

open SlicedTangle
open RibbonCategory (twistedPairing twistedPairing_naturality leftEvaluation leftCoevaluation
  leftExactPairing leftExactPairing_coevaluation leftExactPairing_evaluation leftCoevaluation_eq)

universe v u w

variable {α : Type w}

/-- The letters of a word on a line of the given length read from the other side: the places
mirrored, the order reversed. -/
def mirrorLetters (N : ℕ) (v : List (ℕ × Bool)) : List (ℕ × Bool) :=
  (v.map fun x => (N - 2 - x.1, x.2)).reverse

theorem mirrorLetters_cons (N : ℕ) (x : ℕ × Bool) (v : List (ℕ × Bool)) :
    mirrorLetters N (x :: v) = mirrorLetters N v ++ [(N - 2 - x.1, x.2)] := by
  simp [mirrorLetters]

section Slices

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}

/-- The slices of a list of letters on a line, the first lowest. -/
def lineSlices : List (TangleEnd κ) → List (ℕ × Bool) → List (Slice κ Coupon)
  | _, [] => []
  | L, x :: v => crossingAt L x.1 x.2 ++ lineSlices (swapAt L x.1) v

theorem isPath_lineSlices : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    IsPath L (lineSlices (Coupon := Coupon) L v) (top L v)
  | _, [] => rfl
  | L, x :: v => (isPath_crossingAt L x.1 x.2).append (isPath_lineSlices (swapAt L x.1) v)

theorem lineSlices_append : ∀ (L : List (TangleEnd κ)) (u v : List (ℕ × Bool)),
    lineSlices (Coupon := Coupon) L (u ++ v) = lineSlices L u ++ lineSlices (top L u) v
  | _, [], _ => rfl
  | L, x :: u, v => by
    rw [List.cons_append, lineSlices, lineSlices, lineSlices_append, top, List.append_assoc]

/-- One crossing carried round nested minima. -/
theorem wordIsotopic_cupsWord_crossingAt (L : List (TangleEnd κ)) (i : ℕ) (o : Bool)
    (h : i + 1 < L.length) :
    swapAt (dualEnds (swapAt L i)) (L.length - 2 - i) = dualEnds L ∧
      WordIsotopic (Coupon := Coupon) [] (dualEnds L ++ swapAt L i)
        (cupsWord (dualEnds (swapAt L i)) ++
          (crossingAt (dualEnds (swapAt L i)) (L.length - 2 - i) o).map
            (Slice.whisker · [] (swapAt L i)))
        (cupsWord (dualEnds L) ++
          (crossingAt L i o).map (Slice.whisker · (dualEnds L) [])) := by
  obtain ⟨l, a, b, r, rfl, hl⟩ : ∃ l a b r, L = l ++ ([a, b] ++ r) ∧ l.length = i :=
    ⟨L.take i, L[i], L[i + 1], L.drop (i + 2), by
      conv_lhs => rw [← List.take_append_drop i L, List.drop_eq_getElem_cons (by omega),
        List.drop_eq_getElem_cons (i := i + 1) h]
      rfl, by simp; omega⟩
  subst hl
  have e₁ : swapAt (l ++ ([a, b] ++ r)) l.length = l ++ ([b, a] ++ r) := by
    simpa [swapAt] using swapAt_append_left l ([a, b] ++ r) 0
  have e₂ : (l ++ ([a, b] ++ r)).length - 2 - l.length = (dualEnds r).length + 0 := by
    simp [dualEnds]; omega
  have e₃ : dualEnds (l ++ ([b, a] ++ r)) = dualEnds r ++ (a.flip :: b.flip :: dualEnds l) := by
    simp [dualEnds]
  have e₄ := crossingAt_append_left (Coupon := Coupon) l ([a, b] ++ r) 0 o
  rw [Nat.add_zero] at e₄
  rw [e₁, e₂, e₃, swapAt_append_left, crossingAt_append_left, e₄]
  refine ⟨by simp [swapAt, dualEnds], ?_⟩
  simpa [crossingAt, Slice.whisker, dualEnds] using
    wordIsotopic_cupsWord_crossing (Coupon := Coupon) a b o l r

theorem top_mirrorLetters : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (∀ x ∈ v, x.1 + 1 < L.length) →
      top (dualEnds (top L v)) (mirrorLetters L.length v) = dualEnds L
  | _, [], _ => rfl
  | L, x :: v, h => by
    have ih := top_mirrorLetters (swapAt L x.1) v
      fun y hy => by simpa using h y (List.mem_cons_of_mem _ hy)
    rw [length_swapAt] at ih
    rw [mirrorLetters_cons, top_append, show top L (x :: v) = top (swapAt L x.1) v from rfl, ih]
    exact (wordIsotopic_cupsWord_crossingAt (Coupon := NoCoupon κ) L x.1 x.2
      (h x List.mem_cons_self)).1

/-- **A word carried round nested minima** is its mirror on the dual line. -/
theorem wordIsotopic_cupsWord_lineSlices : ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
    (∀ x ∈ v, x.1 + 1 < L.length) →
      WordIsotopic (Coupon := Coupon) [] (dualEnds L ++ top L v)
        (cupsWord (dualEnds (top L v)) ++
          (lineSlices (dualEnds (top L v)) (mirrorLetters L.length v)).map
            (Slice.whisker · [] (top L v)))
        (cupsWord (dualEnds L) ++ (lineSlices L v).map (Slice.whisker · (dualEnds L) []))
  | L, [], _ => by
    refine WordIsotopic.of_eq ?_ rfl
    simpa [mirrorLetters, lineSlices, top] using isPath_cupsWord (Coupon := Coupon) (dualEnds L)
  | L, x :: v, h => by
    have hlt := h x List.mem_cons_self
    have hv : ∀ y ∈ v, y.1 + 1 < (swapAt L x.1).length :=
      fun y hy => by simpa using h y (List.mem_cons_of_mem _ hy)
    have ih := wordIsotopic_cupsWord_lineSlices (swapAt L x.1) v hv
    have htop := top_mirrorLetters (swapAt L x.1) v hv
    rw [length_swapAt] at ih htop
    obtain ⟨hswap, hone⟩ := wordIsotopic_cupsWord_crossingAt (Coupon := Coupon) L x.1 x.2 hlt
    set L' := swapAt L x.1
    set T := top L' v
    set y : ℕ := L.length - 2 - x.1
    have hleft : IsPath (dualEnds L') (crossingAt (Coupon := Coupon) (dualEnds L') y x.2)
        (dualEnds L) := hswap ▸ isPath_crossingAt _ _ _
    have hright : IsPath L' (lineSlices (Coupon := Coupon) L' v) T := isPath_lineSlices L' v
    have hT : IsPath (dualEnds L' ++ T)
        ((crossingAt (Coupon := Coupon) (dualEnds L') y x.2).map (Slice.whisker · [] T))
        (dualEnds L ++ T) := by simpa using hleft.whisker [] T
    have hR : IsPath (dualEnds L ++ L')
        ((lineSlices (Coupon := Coupon) L' v).map (Slice.whisker · (dualEnds L) []))
        (dualEnds L ++ T) := by simpa using hright.whisker (dualEnds L) []
    have s₁ := ih.appendRight hT
    have s₂ := ((wordIsotopic_comm hleft hright []).symm.cast (s' := dualEnds L' ++ L')
      (t' := dualEnds L ++ T) (by simp) (by simp)).appendLeft
        (show IsPath [] (cupsWord (dualEnds L')) (dualEnds L' ++ L') by
          simpa using isPath_cupsWord (Coupon := Coupon) (dualEnds L'))
    have s₃ := hone.appendRight hR
    simp only [List.nil_append, List.append_nil, List.append_assoc] at s₁ s₂ s₃
    rw [top, mirrorLetters_cons, lineSlices_append, htop, lineSlices, lineSlices, lineSlices,
      List.append_nil, List.map_append, List.map_append]
    exact s₁.trans (s₂.trans s₃)

end Slices

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- Closing up on the left with a pairing whose twisted partner has a zigzag is the trace. -/
theorem catTrace_of_swappedPairing {S S' : C} (f : S ⟶ S) (η : 𝟙_ C ⟶ S ⊗ S')
    (ε' : S' ⊗ S ⟶ 𝟙_ C) (η' : 𝟙_ C ⟶ S' ⊗ S)
    (zig : η ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ε' = (λ_ S).hom ≫ (ρ_ S).inv)
    (zag : η' ▷ S' ≫ (α_ _ _ _).hom ≫ S' ◁ twistedPairing ε' = (λ_ S').hom ≫ (ρ_ S').inv) :
    η' ≫ S' ◁ f ≫ ε' = catTrace f := by
  let e : (Sᘁ : C) ⟶ S' := 𝟙 _ ⊗≫ (Sᘁ : C) ◁ η ⊗≫ ε_ S Sᘁ ▷ S' ⊗≫ 𝟙 _
  have he : e ▷ S ≫ ε' = ε_ S Sᘁ := by
    calc
      _ = 𝟙 _ ⊗≫ (Sᘁ : C) ◁ η ▷ S ⊗≫ (ε_ S Sᘁ ▷ (S' ⊗ S) ≫ 𝟙_ C ◁ ε') ⊗≫ 𝟙 _ := by
        simp only [e]; monoidal
      _ = 𝟙 _ ⊗≫ (Sᘁ : C) ◁ (η ▷ S ≫ (α_ _ _ _).hom ≫ S ◁ ε') ⊗≫ ε_ S Sᘁ ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]; monoidal
      _ = _ := by rw [zig]; monoidal
  have hn : leftEvaluation S = S ◁ e ≫ twistedPairing ε' := by
    have h := twistedPairing_naturality (𝟙 S) e (e := ε') (e' := ε_ S Sᘁ) (by simp [he])
    rw [id_whiskerRight, Category.id_comp] at h
    exact h
  have hzag : (S ◁ leftCoevaluation S) ≫ (α_ _ _ _).inv ≫ leftEvaluation S ▷ S =
      (ρ_ S).hom ≫ (λ_ S).inv := by
    let := leftExactPairing S
    have h := ExactPairing.coevaluation_evaluation (C := C) (Sᘁ : C) S
    rwa [leftExactPairing_coevaluation, leftExactPairing_evaluation] at h
  have hη : leftCoevaluation S ≫ e ▷ S = η' := by
    generalize twistedPairing ε' = t at zag hn
    calc
      _ = 𝟙 _ ⊗≫ leftCoevaluation S ⊗≫
          (𝟙_ C ◁ e ≫ ((λ_ S').hom ≫ (ρ_ S').inv)) ▷ S ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ leftCoevaluation S ⊗≫
          ((𝟙_ C ◁ e ≫ η' ▷ S') ⊗≫ S' ◁ t) ▷ S ⊗≫ 𝟙 _ := by rw [← zag]; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ leftCoevaluation S ≫ η' ▷ ((Sᘁ : C) ⊗ S)) ⊗≫
          S' ◁ (S ◁ e ≫ t) ▷ S ⊗≫ 𝟙 _ := by rw [whisker_exchange]; monoidal
      _ = 𝟙 _ ⊗≫ η' ⊗≫ S' ◁ (S ◁ leftCoevaluation S ≫ (α_ _ _ _).inv ≫
          leftEvaluation S ▷ S) ⊗≫ 𝟙 _ := by rw [whisker_exchange, ← hn]; monoidal
      _ = _ := by rw [hzag]; monoidal
  rw [← hη, Category.assoc, ← whisker_exchange_assoc, he, IsSpherical.trace_eq,
    RibbonCategory.rightCatTrace_eq, leftCoevaluation_eq]
  simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc]
  rw [← BraidedCategory.braiding_inv_naturality_left_assoc]

/-- Twisting a pairing twice gives it back. -/
theorem _root_.Canon.RibbonCategory.twistedPairing_twistedPairing {A B : C} (e : B ⊗ A ⟶ 𝟙_ C) :
    twistedPairing (twistedPairing e) = e := by
  have h := RibbonCategory.twist_naturality e
  rw [RibbonCategory.twist_tensorUnit, Iso.refl_hom, Category.comp_id] at h
  conv_rhs => rw [h]
  rw [RibbonCategory.twist_tensor]
  simp only [twistedPairing, tensorHom_def, Category.assoc,
    BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right_assoc]

variable {κ : Type w} (F : κ → C)

/-- The slices of a list of letters evaluate to its action. -/
theorem evalPath_lineSlices {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type*}
    (G : ∀ ⦃s t : List (TangleEnd κ)⦄, Coupon s t → (endsObject F s ⟶ endsObject F t)) :
    ∀ (L : List (TangleEnd κ)) (v : List (ℕ × Bool)),
      evalPath F G (lineSlices L v) (isPath_lineSlices L v) = act (endObject F) L v
  | _, [] => rfl
  | L, x :: v => by
    refine (evalPath_append F G (isPath_crossingAt L x.1 x.2)
      (isPath_lineSlices (swapAt L x.1) v) _).trans ?_
    rw [evalPath_crossingAt, evalPath_lineSlices]
    rfl

/-- **A closed word and its mirror on the dual line** have one trace. -/
theorem catTrace_act_mirror (L : List (TangleEnd κ)) (v : List (ℕ × Bool))
    (hv : ∀ x ∈ v, x.1 + 1 < L.length) (h : top L v = L)
    (h' : top (dualEnds L) (mirrorLetters L.length v) = dualEnds L) :
    catTrace (act (endObject F) (dualEnds L) (mirrorLetters L.length v) ≫
        eqToHom (congrArg (endsObject F) h')) =
      catTrace (act (endObject F) L v ≫ eqToHom (congrArg (endsObject F) h)) := by
  let X : DiagramCategory κ (NoCoupon κ) := ⟨L⟩
  let u : SlicedTangle κ (NoCoupon κ) [] (dualEnds L ++ L) :=
    ⟨cupsWord (dualEnds L), by simpa using isPath_cupsWord (dualEnds L)⟩
  let dl : SlicedTangle κ (NoCoupon κ) (dualEnds L) (dualEnds L) :=
    (⟨_, isPath_lineSlices (dualEnds L) (mirrorLetters L.length v)⟩ :
      SlicedTangle κ (NoCoupon κ) _ _).copy rfl h'
  let dr : SlicedTangle κ (NoCoupon κ) L L :=
    (⟨_, isPath_lineSlices L v⟩ : SlicedTangle κ (NoCoupon κ) _ _).copy rfl h
  have hl : dl.eval F (noCouponMap F) =
      act (endObject F) (dualEnds L) (mirrorLetters L.length v) ≫
        eqToHom (congrArg (endsObject F) h') := by
    refine (eval_copy F (noCouponMap F) _ rfl h').trans ((Category.id_comp _).trans ?_)
    exact congrArg (· ≫ _) (evalPath_lineSlices F _ (dualEnds L) _)
  have hr : dr.eval F (noCouponMap F) =
      act (endObject F) L v ≫ eqToHom (congrArg (endsObject F) h) := by
    refine (eval_copy F (noCouponMap F) _ rfl h).trans ((Category.id_comp _).trans ?_)
    exact congrArg (· ≫ _) (evalPath_lineSlices F _ L v)
  have hiso : Equivalent (u.comp (dl.whiskerRight L)) (u.comp (dr.whiskerLeft (dualEnds L))) := by
    have e := wordIsotopic_cupsWord_lineSlices (Coupon := NoCoupon κ) L v hv
    rw [h] at e
    obtain ⟨_, _, e⟩ := e
    exact e
  have heq := congrArg (· ≫ (tensorListAppendIso (endObject F) (dualEnds L) L).hom)
    (eval_eq_of_equivalent (respectsCouponMoves_noCoupon F) hiso)
  simp only [eval_comp, eval_whiskerRight, eval_whiskerLeft, padRight, padLeft, Category.assoc,
    Iso.inv_hom_id, Category.comp_id] at heq
  rw [← Category.assoc, ← Category.assoc (u.eval _ _), hl, hr] at heq
  have hright := catTrace_of_swappedPairing (act (endObject F) L v ≫
      eqToHom (congrArg (endsObject F) h)) (lineCoevaluation F X) (lineEvaluation F X)
    (lineSwappedCoevaluation F X) (line_zigzag F X) (line_swapped_zigzag F X)
  have hleft := catTrace_of_pairing (act (endObject F) (dualEnds L) (mirrorLetters L.length v) ≫
      eqToHom (congrArg (endsObject F) h')) (lineSwappedCoevaluation F X)
    (twistedPairing (lineEvaluation F X)) (line_swapped_zigzag F X)
  rw [RibbonCategory.twistedPairing_twistedPairing] at hleft
  refine hleft.symm.trans (Eq.trans ?_ hright)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ lineEvaluation F X) heq).trans (Category.assoc _ _ _))

end Canon.BraidLine
