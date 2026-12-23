import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.KeyPlus

/-!
# Colourings with labelled components

The colouring of a weighted multicurve has on its spots the label of the component they belong
to, constant along strands, and the segments of a label at a corner are the weight times those of
that component. Then the coordinates of the exponent add up, a flip of all strands of some closed
components is a signing without change of sign, and the lead of a component pairs to zero with
the crossings of a closed one.

## Main definitions

* `Canon.TriangleGluing.IsComponentLabelling`

## Main results

* `Canon.TriangleGluing.edgeCoordinate_sum`
* `Canon.TriangleGluing.IsComponentLabelling.eq_sum`
* `Canon.TriangleGluing.IsComponentLabelling.exists_isSigning_flip`
* `Canon.TriangleGluing.IsComponentLabelling.sum_edgeCoordinate_mul_eq_zero`
-/

noncomputable section

open Finset

namespace Canon.TriangleGluing

variable {E F : Type*} {G : TriangleGluing E F}

/-- The exponent of a combination of colourings is that of their exponents. -/
theorem edgeSum_sum {J : Type*} (s : Finset J) (a : J → ℤ) (t : J → F × Fin 3 → ℤ) :
    G.edgeSum (fun l => ∑ o ∈ s, a o * t o l) = fun e => ∑ o ∈ s, a o * G.edgeSum (t o) e :=
  funext fun e => by simp only [edgeSum, mul_add, sum_add_distrib]

/-- The coordinates of a combination of colourings are those of theirs. -/
theorem edgeCoordinate_sum [Fintype E] [Fintype F] {J : Type*} (s : Finset J) (a : J → ℤ)
    (t : J → F × Fin 3 → ℤ) (ht : ∀ o ∈ s, G.IsCornerData (t o)) :
    G.edgeCoordinate (G.edgeSum fun l => ∑ o ∈ s, a o * t o l) =
      ∑ o ∈ s, a o • G.edgeCoordinate (G.edgeSum (t o)) := by
  classical
  have hsum : G.IsCornerData fun l => ∑ o ∈ s, a o * t o l := fun h h' e => by
    simp only [← sum_add_distrib, ← mul_add]
    exact sum_congr rfl fun o ho => by rw [ht o ho h h' e]
  funext e
  refine mul_left_cancel₀ (two_ne_zero : (2 : ℤ) ≠ 0) ?_
  rw [G.two_mul_edgeCoordinate (isBalanced_edgeSum hsum), Finset.sum_apply, mul_sum, edgeSum_sum,
    sum_congr rfl fun o (ho : o ∈ s) => show 2 * ((a o • G.edgeCoordinate (G.edgeSum (t o))) e) =
      a o * ((G.skewAdjacency.mulVec (G.edgeSum (t o))) e) +
        a o * (if G.IsBoundaryEdge e then G.edgeSum (t o) e else 0) by
      rw [Pi.smul_apply, smul_eq_mul, mul_left_comm,
        G.two_mul_edgeCoordinate (isBalanced_edgeSum (ht o ho)), mul_add],
    sum_add_distrib]
  congr 1
  · simp only [Matrix.mulVec, dotProduct, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun o _ => sum_congr rfl fun i _ => by ring
  · split_ifs <;> simp

variable {cW : F × Fin 3 → ℕ} {J : Type*}

open scoped Classical in
/-- The spots of the colouring `cW` are labelled by the components, constantly along strands, and
at each corner the segments of the label `o` are `w o` times those of the component `o`. -/
structure IsComponentLabelling (hc : G.IsCornerData fun l => (cW l : ℤ)) (w : J → ℕ)
    (c : J → F × Fin 3 → ℕ) (lab : Spot cW → J) : Prop where
  glue : ∀ q, lab (glueSpot hc q) = lab q
  otherEnd : ∀ q, lab (otherEnd cW q) = lab q
  card_corner : ∀ o l, (univ.filter fun j : Fin (cW l) =>
    lab (strandEnd cW (⟨l, j⟩, true)) = o).card = w o * c o l

namespace IsComponentLabelling

variable {hc : G.IsCornerData fun l => (cW l : ℤ)} {w : J → ℕ} {c : J → F × Fin 3 → ℕ}
  {lab : Spot cW → J} (h : IsComponentLabelling hc w c lab)
include h

/-- The colouring is the weighted sum of those of the components. -/
theorem eq_sum [Fintype J] (l : F × Fin 3) : cW l = ∑ o, w o * c o l := by
  classical
  rw [← sum_congr rfl fun o _ => h.card_corner o l, ← card_eq_sum_card_fiberwise
    (f := fun j : Fin (cW l) => lab (strandEnd cW (⟨l, j⟩, true))) fun j _ => mem_univ _,
    card_univ, Fintype.card_fin]

variable [Fintype F]

open scoped Classical in
omit [Fintype F] in
/-- The corner colours of the indicator of a set of labels. -/
theorem weightCorner_indicator (A : Finset J) (l : F × Fin 3) :
    weightCorner (fun q => if lab q ∈ A then 1 else 0) l = ((∑ o ∈ A, w o * c o l : ℕ) : ℤ) := by
  rw [weightCorner, sum_boole, ← sum_congr rfl fun o _ => h.card_corner o l,
    card_eq_sum_card_fiberwise (t := A)
      (s := univ.filter fun j : Fin (cW l) => lab (strandEnd cW (⟨l, j⟩, true)) ∈ A)
      (f := fun j : Fin (cW l) => lab (strandEnd cW (⟨l, j⟩, true)))
      fun j hj => (mem_filter.1 hj).2]
  push_cast
  refine sum_congr rfl fun o ho => ?_
  congr 2
  ext j
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => h.2, fun h => ⟨h ▸ ho, h⟩⟩

open scoped Classical in
/-- The spots of a side with labels in a set, counted by the two corners. -/
theorem card_side (A : Finset J) (k : F × Fin 3) :
    ((univ.filter fun q : Spot cW => lab q ∈ A).filter fun q => q.1 = k).card =
      ∑ o ∈ A, w o * (c o k + c o (prevSide k)) := by
  have hk := h.weightCorner_indicator A k
  have hp := h.weightCorner_indicator A (prevSide k)
  have hs := sum_spot_side k (fun q : Spot cW => if lab q ∈ A then (1 : ℤ) else 0)
  have hend : ∀ q, (if lab (Canon.TriangleGluing.otherEnd cW q) ∈ A then (1 : ℤ) else 0) =
      if lab q ∈ A then 1 else 0 := fun q => by rw [h.otherEnd]
  simp only [weightCorner] at hk hp
  simp only [weight_false_eq (f := fun q : Spot cW => if lab q ∈ A then (1 : ℤ) else 0) hend,
    hk, hp] at hs
  rw [← Nat.cast_inj (R := ℤ), filter_filter, ← sum_boole]
  refine Eq.trans (sum_congr rfl fun q _ => ?_) (hs.trans ?_)
  · rw [ite_and]
    split_ifs <;> rfl
  · push_cast
    simp only [mul_add, sum_add_distrib]
    ring

/-- Each weighted component is a corner datum. -/
theorem isCornerData_component {o : J} (hw : 1 ≤ w o) : G.IsCornerData fun l => (c o l : ℤ) := by
  classical
  have hd := isCornerData_weightCorner hc
    (f := fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0)
    (fun q => by rw [h.glue]) (fun q => by rw [h.otherEnd])
  intro a b e
  have := hd a b e
  simp only [h.weightCorner_indicator, sum_singleton, Nat.cast_mul, ← mul_add] at this
  exact mul_left_cancel₀ (by exact_mod_cast (show w o ≠ 0 by omega)) this

open scoped Classical in
/-- **Flipping closed components.** The strands with labels in a set of closed components are the
negative set of a signing that changes no sign; on each side it counts their crossings. -/
theorem exists_isSigning_flip (A : Finset J)
    (hA : ∀ q, lab q ∈ A → ¬G.IsBoundarySide q.1) :
    ∃ M : F × Fin 3 → ℕ → Prop, G.IsSigning cW M ∧
      (∀ l, ∀ j < cW l, M l j → M (nextSide l) (sideCount cW (nextSide l) - 1 - j)) ∧
      (∀ q, IsNegativeSpot M q ↔ lab q ∈ A) ∧
      ∀ k, ((range (sideCount cW k)).filter (M k)).card =
        ∑ o ∈ A, w o * (c o k + c o (prevSide k)) := by
  obtain ⟨M, hM, hu, hMA⟩ := exists_isSigning_of_invariant hc (fun q => lab q ∈ A)
    (fun q => by rw [h.otherEnd]) (fun q => by rw [h.glue]) fun q hq hA' => hA q hA' hq
  refine ⟨M, hM, hu, hMA, fun k => ?_⟩
  rw [← h.card_side A k, filter_filter, ← card_filter_isNegativeSpot]
  simp only [hMA]

open scoped Classical in
/-- **Orthogonality.** The coordinates of a component pair to zero with the crossings of closed
components. -/
theorem sum_edgeCoordinate_mul_eq_zero [Fintype E] (o : J) (hw : 1 ≤ w o) (A : Finset J)
    (hA : ∀ q, lab q ∈ A → ¬G.IsBoundarySide q.1) (k : E → ℕ)
    (hk : ∀ l, k (G.side l.1 l.2) = ∑ o ∈ A, w o * (c o l + c o (prevSide l))) :
    ∑ e, G.edgeCoordinate (G.edgeSum fun l => (c o l : ℤ)) e * k e = 0 := by
  have hf₁ : ∀ q, (fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0) (glueSpot hc q) =
      (fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0) q := fun q => by
    simp only [h.glue]
  have hf₂ : ∀ q, (fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0)
      (Canon.TriangleGluing.otherEnd cW q) =
      (fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0) q := fun q => by
    simp only [h.otherEnd]
  have h2 := two_mul_sum_edgeCoordinate_mul_card hc
    (f := fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0) hf₁ hf₂
    (univ.filter fun q : Spot cW => lab q ∈ A)
    (fun q hq => by
      simp only [mem_filter, mem_univ, true_and] at hq ⊢
      rwa [h.glue])
    (fun q hq => hA q (mem_filter.1 hq).2) k (fun l => by rw [hk l, h.card_side A l])
  have hends : ∀ l : Strand cW, (lab (strandEnd cW (l, true)) ∈ A ↔
      lab (strandEnd cW (l, false)) ∈ A) := fun l => by
    conv_rhs => rw [← h.otherEnd, otherEnd_strandEnd]
    rfl
  replace h2 := h2.trans (sum_eq_zero fun l _ => by
    simp only [mem_filter, mem_univ, true_and, hends l, sub_self, mul_zero])
  have hfun : weightCorner (fun q => if lab q ∈ ({o} : Finset J) then (1 : ℤ) else 0) =
      fun l => ∑ i ∈ ({o} : Finset J), (w i : ℤ) * (c i l : ℤ) := funext fun l => by
    rw [h.weightCorner_indicator]
    push_cast
    rfl
  rw [hfun, edgeCoordinate_sum ({o} : Finset J) (fun i => (w i : ℤ)) (fun i l => (c i l : ℤ))
    fun i hi => by rw [mem_singleton.1 hi]; exact h.isCornerData_component hw] at h2
  simp only [sum_singleton, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum] at h2
  have hw' : (w o : ℤ) ≠ 0 := by exact_mod_cast (show w o ≠ 0 by omega)
  exact (mul_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left two_ne_zero)).resolve_left hw'

end IsComponentLabelling

end Canon.TriangleGluing
