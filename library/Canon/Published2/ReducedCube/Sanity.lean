import Canon.Khovanov.Reduced
import Canon.Lemmas.Homfly.Examples
import Canon.Lemmas.Khovanov.EdgeMap
import Canon.Lemmas.Khovanov.Incidence
import Canon.Published2.ReducedCube

/-!
# Tests of the reduced cube of a link diagram

The reduced module of a vertex with `k` circles has the dimension `2 ^ (k - 1)`.  On the two
diagrams of the unknot with one crossing the edge map is the reduced multiplication and the reduced
comultiplication.  Over the field with two elements the differential of the reduced Khovanov complex
is the sum of the edge maps.  An edge map keeps the exterior degree when two circles merge and
raises it by one when a circle splits.
-/

namespace Published2.ReducedCubeTest

open Diagram KhovanovB ReducedCube LinkPoly.HomflyExample

/-- The reduced module of a vertex with `k` circles has the dimension `2 ^ (k - 1)`. -/
theorem finrank_vertexModule (D : PD) (p : D.Edge) (I : D.State) :
    Module.finrank (ZMod 2) (VertexModule (ZMod 2) D p I) =
      2 ^ (Fintype.card (D.Circle I) - 1) := by
  have e : {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false} ≃
      ({C : D.Circle I // C ≠ D.circleOf I p} → Bool) :=
    { toFun := fun ℓ C => ℓ.1 C.1
      invFun := fun g => ⟨fun C => if h : C ≠ D.circleOf I p then g ⟨C, h⟩ else false, by simp⟩
      left_inv := fun ℓ => by
        ext C
        by_cases h : C = D.circleOf I p
        · simp [h, ℓ.2]
        · simp [h]
      right_inv := fun g => by
        ext C
        simp [C.2] }
  change Module.finrank (ZMod 2)
    ({ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false} → ZMod 2) = _
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_congr e, Fintype.card_fun, Fintype.card_bool]
  simp

/-- The value of an edge map. -/
theorem edgeMap_apply (R : Type*) [CommRing R] (D : PD) (p : D.Edge) (I I' : D.State)
    (f : {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false} → R)
    (ℓ' : {ℓ : D.Circle I' → Bool // ℓ (D.circleOf I' p) = false}) :
    edgeMap R D p I I' f ℓ' =
      ∑ ℓ, f ℓ * ((∑ c, edgeIncidence mulCoeff comulCoeff D c ⟨I, ℓ.1⟩ ⟨I', ℓ'.1⟩ : ℤ) : R) :=
  rfl

/-- The coefficient of one labelling in the image of another. -/
theorem edgeMap_single (R : Type*) [CommRing R] (D : PD) (p : D.Edge) (I I' : D.State)
    (ℓ : {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false})
    (ℓ' : {ℓ : D.Circle I' → Bool // ℓ (D.circleOf I' p) = false}) :
    edgeMap R D p I I' (Pi.single ℓ 1 : _ → R) ℓ' =
      ((∑ c, edgeIncidence mulCoeff comulCoeff D c ⟨I, ℓ.1⟩ ⟨I', ℓ'.1⟩ : ℤ) : R) := by
  rw [edgeMap_apply, Finset.sum_eq_single ℓ (fun b _ hb => by rw [Pi.single_eq_of_ne hb, zero_mul])
    (fun h => absurd (Finset.mem_univ ℓ) h), Pi.single_eq_same, one_mul]

/-- In the positive kink two circles merge: with the label `1` on the marked circle, the label `1`
of the other circle goes to `1` and the label `x` to zero. -/
theorem edgeMap_kinkPos (p : kinkPos.Edge)
    (ℓ : {ℓ : kinkPos.Circle (fun _ => false) → Bool // ℓ (kinkPos.circleOf _ p) = false}) :
    edgeMap ℤ kinkPos p (fun _ => false) (fun _ => true) (Pi.single ℓ 1 : _ → ℤ) =
      fun _ => if exteriorDegree ℓ.1 = 0 then 1 else 0 := by
  funext ℓ'
  rw [edgeMap_single]
  revert p ℓ ℓ'
  decide +kernel

/-- In the negative kink the marked circle splits: its label `1` goes to the label `x` on the
unmarked one of the two new circles. -/
theorem edgeMap_kinkNeg (p : kinkNeg.Edge)
    (ℓ : {ℓ : kinkNeg.Circle (fun _ => false) → Bool // ℓ (kinkNeg.circleOf _ p) = false}) :
    edgeMap ℤ kinkNeg p (fun _ => false) (fun _ => true) (Pi.single ℓ 1 : _ → ℤ) =
      fun ℓ' => if exteriorDegree ℓ'.1 = 1 then 1 else 0 := by
  funext ℓ'
  rw [edgeMap_single]
  revert p ℓ ℓ'
  decide +kernel

/-- Over the field with two elements the differential of the reduced Khovanov complex is the sum of
the edge maps: at the vertex `I'` its value is the sum over the vertices `I` of the images of the
parts of the chain at `I`. -/
theorem reducedDifferential_eq_sum (D : PD) (p : D.Edge) (f : ReducedState D p → ZMod 2)
    (I' : D.State) (ℓ' : {ℓ : D.Circle I' → Bool // ℓ (D.circleOf I' p) = false}) :
    reducedDifferential (ZMod 2) D p f ⟨⟨I', ℓ'.1⟩, ℓ'.2⟩ =
      ∑ I, edgeMap (ZMod 2) D p I I' (fun ℓ => f ⟨⟨I, ℓ.1⟩, ℓ.2⟩) ℓ' := by
  have sign : ∀ (I : D.State) (c : D.Crossing), ((edgeSign I c : ℤ) : ZMod 2) = 1 := fun I c => by
    rcases edgeSign_eq_one_or I c with h | h <;> rw [h] <;> decide
  let e : {x : EnhancedState D // x.label (D.circleOf x.state p) = false} ≃
      Σ I : D.State, {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false} :=
    { toFun := fun x => ⟨x.1.state, x.1.label, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change ∑ x : {x : EnhancedState D // x.label (D.circleOf x.state p) = false},
    f x * ((differentialCoeff D ⟨I', ℓ'.1⟩ x.1 : ℤ) : ZMod 2) = _
  simp only [edgeMap_apply]
  rw [← Fintype.sum_sigma' fun I (ℓ : {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false}) =>
    f ⟨⟨I, ℓ.1⟩, ℓ.2⟩ *
      ((∑ c, edgeIncidence mulCoeff comulCoeff D c ⟨I, ℓ.1⟩ ⟨I', ℓ'.1⟩ : ℤ) : ZMod 2)]
  refine Fintype.sum_equiv e _ _ fun x => ?_
  simp [e, differentialCoeff, incidence, cubeIncidence, sign]

/-- The exterior degree determines the quantum degree of an enhanced state: the number of circles
minus twice the exterior degree, plus the height. -/
theorem qDegree_eq {D : PD} (I : D.State) (ℓ : D.Circle I → Bool) :
    (⟨I, ℓ⟩ : EnhancedState D).qDegree =
      Fintype.card (D.Circle I) - 2 * exteriorDegree ℓ + (⟨I, ℓ⟩ : EnhancedState D).height := by
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (D.Circle I)))
    (fun C => ℓ C = true)
  simp only [Bool.not_eq_true, Finset.card_univ] at h
  rw [EnhancedState.qDegree, exteriorDegree, ← h]
  push_cast
  ring

/-- Along an edge the exterior degree stays the same when two circles merge and grows by one when a
circle splits. -/
theorem exteriorDegree_of_edgeMap_ne_zero {R : Type*} [CommRing R] {D : PD} {p : D.Edge}
    {I I' : D.State}
    {ℓ : {ℓ : D.Circle I → Bool // ℓ (D.circleOf I p) = false}}
    {ℓ' : {ℓ : D.Circle I' → Bool // ℓ (D.circleOf I' p) = false}}
    (h : edgeMap R D p I I' (Pi.single ℓ 1 : _ → R) ℓ' ≠ 0) :
    2 * exteriorDegree ℓ'.1 + Fintype.card (D.Circle I) =
      2 * exteriorDegree ℓ.1 + Fintype.card (D.Circle I') + 1 := by
  rw [edgeMap_single] at h
  obtain ⟨c, -, hc⟩ := Finset.exists_ne_zero_of_sum_ne_zero fun h0 =>
    h (by rw [h0, Int.cast_zero])
  obtain ⟨h0, h1⟩ := edgeIncidence_ne_zero hc
  have hi : incidence D ⟨I, ℓ.1⟩ ⟨I', ℓ'.1⟩ ≠ 0 := by
    have := natAbs_incidence_eq c ⟨I, ℓ.1⟩ ⟨I', ℓ'.1⟩ h0 (by rw [h1, Function.update_self])
    exact fun h => hc (by rw [← this, h]; rfl)
  have hd := incidence_ne_zero D.isPlanar hi
  rw [qDegree_eq, qDegree_eq] at hd
  omega

end Published2.ReducedCubeTest
