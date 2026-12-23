import Canon.Other.Proofs.QuantumInvariant.KirbyColouredValue
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.ProjectiveTrace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationTurn
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LevelValueTurned
import Canon.Other.Proofs.Lemmas.QuantumInvariant.RenormalizedInvariant

/-!
# Renormalised values are linear in a middle

Closed coloured graphs that agree above and below a middle, one of whose boundary ends carries a
projective colour, have values that depend linearly on the evaluations of their middles.

## Main results

* `Canon.UnrolledWeightModule.sum_mul_eq_zero_of_middle`
* `Canon.UnrolledWeightModule.sum_mul_eq_zero_of_middle_of_id`
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace Canon.UnrolledWeightModule

open RenormalizedInvariant SlicedTangle ModifiedTraceConstruction

variable {r : ℕ} [r.AtLeastTwo]

/-- A value at a projective colour is the value on every line that meets the ideal. -/
lemma isLevelValue_of_isProjectiveRenormalizedValue
    {L : ClosedRibbonGraphDiagram (UnrolledWeightModule r)} {x : ℂ}
    (hx : IsProjectiveRenormalizedValue r L x) : IsLevelValue (typicalTrace r) L x := by
  obtain ⟨t, ht, hd, V, hV, T, hT, rfl⟩ := hx
  rw [eq_projectiveTrace ht hd]
  exact isLevelValue_of_isRenormalizedValue (SlicedTangle.respectsCouponMoves id couponColour)
    (isObjectIdeal_rightIdealGeneratedBy _) isModifiedTrace_typicalTrace
    ⟨V, generated_of_projective V, T, hT, rfl⟩

/-- If the graphs `D i` agree outside middles `d i` with a projective end and a combination of
the evaluations of the middles vanishes, so does that of their values. -/
theorem sum_mul_eq_zero_of_middle {ι : Type*} [Fintype ι]
    {l k s₀ t₀ : List (TangleEnd (UnrolledWeightModule r))}
    {b a : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
    (hb : IsPath [] b (l ++ (s₀ ++ k))) (ha : IsPath (l ++ (t₀ ++ k)) a [])
    (d : ι → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s₀ t₀)
    (D : ι → ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    (hD : ∀ i, (D i).slices = b ++ ((d i).slices.map (Slice.whisker · l k) ++ a))
    (hP : ∃ e ∈ s₀ ++ t₀, Projective e.1) {c : ι → ℂ}
    (h : ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0) {x : ι → ℂ}
    (hx : ∀ i, IsProjectiveRenormalizedValue r (D i) (x i)) : ∑ i, c i * x i = 0 := by
  have hI := isObjectIdeal_rightIdealGeneratedBy (C := UnrolledWeightModule r) (idealGenerator r)
  obtain ⟨e, he, heP⟩ := hP
  have heI : rightIdealGeneratedBy (idealGenerator r) e.1 := generated_of_projective e.1
  have hw := fun i => (d i).isPath.whisker l k
  let pad := padEndsLinear (k := ℂ) (F := (id : _ → UnrolledWeightModule r)) l k
    (s := s₀) (t := t₀)
  have hpad : ∀ i, evalPath id couponColour _ (hw i) = pad ((d i).eval id couponColour) :=
    fun i => evalPath_whisker id couponColour l k (d i).isPath (hw i)
  rcases List.mem_append.1 he with he | he
  · -- the line below the middle
    have hs : ∃ a ∈ l ++ (s₀ ++ k), rightIdealGeneratedBy (idealGenerator r) a.1 :=
      ⟨e, by simp [he], heI⟩
    have hS := hI.endsObject_mem hs
    let L := (typicalTrace r _ hS) ∘ₗ Linear.rightComp ℂ _ (evalPath id couponColour _ hb)
      ∘ₗ Linear.rightComp ℂ _ (evalPath id couponColour _ ha) ∘ₗ pad
    have key : ∀ i, x i = L ((d i).eval id couponColour) := fun i => by
      refine isLevelValue_unique isModifiedTrace_typicalTrace
        (isLevelValue_of_isProjectiveRenormalizedValue (hx i))
        ⟨_, b, _, hb, (hw i).append ha, hS, hD i, hs, ?_⟩
      rw [evalPath_append id couponColour (hw i) ha, hpad i]
      rfl
    simp only [key, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact (congrArg L h).trans (map_zero L)
  · -- the line above it
    have hs : ∃ a ∈ l ++ (t₀ ++ k), rightIdealGeneratedBy (idealGenerator r) a.1 :=
      ⟨e, by simp [he], heI⟩
    have hT := hI.endsObject_mem hs
    let L := (typicalTrace r _ hT) ∘ₗ Linear.leftComp ℂ _ (evalPath id couponColour _ ha)
      ∘ₗ Linear.leftComp ℂ _ (evalPath id couponColour _ hb) ∘ₗ pad
    have key : ∀ i, x i = L ((d i).eval id couponColour) := fun i => by
      refine isLevelValue_unique isModifiedTrace_typicalTrace
        (isLevelValue_of_isProjectiveRenormalizedValue (hx i))
        ⟨_, b ++ _, a, hb.append (hw i), ha, hT, by rw [hD i, List.append_assoc], hs, ?_⟩
      rw [evalPath_append id couponColour hb (hw i), hpad i]
      rfl
    simp only [key, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact (congrArg L h).trans (map_zero L)

/-- An end that shows on a slice of a path lies on a line that cuts the path in two. -/
lemma exists_isPath_split {s t : List (TangleEnd (UnrolledWeightModule r))}
    {p : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
    (hp : IsPath s p t)
    {y : Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))} (hy : y ∈ p)
    {e : TangleEnd (UnrolledWeightModule r)} (he : e ∈ y.src ++ y.tgt) :
    ∃ (p₁ p₂ : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r))))
      (u : List (TangleEnd (UnrolledWeightModule r))),
      p = p₁ ++ p₂ ∧ IsPath s p₁ u ∧ IsPath u p₂ t ∧ e ∈ u := by
  obtain ⟨p₁, p₂, rfl⟩ := List.append_of_mem hy
  obtain ⟨u, hu, hrest⟩ := isPath_append_iff.1 hp
  obtain ⟨rfl, hrest'⟩ := hrest
  rcases List.mem_append.1 he with he | he
  · exact ⟨p₁, _, _, rfl, hu, ⟨rfl, hrest'⟩, he⟩
  · exact ⟨p₁ ++ [y], p₂, y.tgt, by simp, hu.append ⟨rfl, rfl⟩, hrest', he⟩

/-- If the graphs `D i` agree outside middles `d i`, one of which is empty and leaves an edge of
projective colour, and a combination of the evaluations of the middles vanishes, so does that of
their values. -/
theorem sum_mul_eq_zero_of_middle_of_id {ι : Type*} [Fintype ι]
    {l k s₀ t₀ : List (TangleEnd (UnrolledWeightModule r))}
    {b a : List (Slice (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)))}
    (hb : IsPath [] b (l ++ (s₀ ++ k))) (ha : IsPath (l ++ (t₀ ++ k)) a [])
    (d : ι → SlicedTangle (UnrolledWeightModule r) (CouponColour (UnrolledWeightModule r)) s₀ t₀)
    (D : ι → ClosedRibbonGraphDiagram (UnrolledWeightModule r))
    (hD : ∀ i, (D i).slices = b ++ ((d i).slices.map (Slice.whisker · l k) ++ a))
    {i₀ : ι} (hid : (d i₀).slices = []) (hP : HasEdgeColouredIn (D i₀) fun P => Projective P)
    {c : ι → ℂ} (h : ∑ i, c i • (d i).eval id (fun _ _ f => f) = 0) {x : ι → ℂ}
    (hx : ∀ i, IsProjectiveRenormalizedValue r (D i) (x i)) : ∑ i, c i * x i = 0 := by
  have hI := isObjectIdeal_rightIdealGeneratedBy (C := UnrolledWeightModule r) (idealGenerator r)
  obtain ⟨y, hy, e, he, heP⟩ := hP
  rw [hD, hid, List.map_nil, List.nil_append] at hy
  have heI : rightIdealGeneratedBy (idealGenerator r) e.1 := generated_of_projective e.1
  have hw := fun i => (d i).isPath.whisker l k
  let pad := padEndsLinear (k := ℂ) (F := (id : _ → UnrolledWeightModule r)) l k
    (s := s₀) (t := t₀)
  have hpad : ∀ i, evalPath id couponColour _ (hw i) = pad ((d i).eval id couponColour) :=
    fun i => evalPath_whisker id couponColour l k (d i).isPath (hw i)
  rcases List.mem_append.1 hy with hy | hy
  · -- a line of the part below
    obtain ⟨p, q, u, rfl, hp, hq, heu⟩ := exists_isPath_split hb hy he
    have hu : ∃ a ∈ u, rightIdealGeneratedBy (idealGenerator r) a.1 := ⟨e, heu, heI⟩
    have hU := hI.endsObject_mem hu
    let L := (typicalTrace r _ hU) ∘ₗ Linear.rightComp ℂ _ (evalPath id couponColour _ hp)
      ∘ₗ Linear.leftComp ℂ _ (evalPath id couponColour _ hq)
      ∘ₗ Linear.rightComp ℂ _ (evalPath id couponColour _ ha) ∘ₗ pad
    have key : ∀ i, x i = L ((d i).eval id couponColour) := fun i => by
      refine isLevelValue_unique isModifiedTrace_typicalTrace
        (isLevelValue_of_isProjectiveRenormalizedValue (hx i))
        ⟨u, p, q ++ ((d i).slices.map (Slice.whisker · l k) ++ a), hp,
          hq.append ((hw i).append ha), hU, by rw [hD i, List.append_assoc], hu, ?_⟩
      rw [evalPath_append id couponColour hq ((hw i).append ha),
        evalPath_append id couponColour (hw i) ha, hpad i]
      rfl
    simp only [key, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact (congrArg L h).trans (map_zero L)
  · -- a line of the part above
    obtain ⟨p, q, u, rfl, hp, hq, heu⟩ := exists_isPath_split ha hy he
    have hu : ∃ a ∈ u, rightIdealGeneratedBy (idealGenerator r) a.1 := ⟨e, heu, heI⟩
    have hU := hI.endsObject_mem hu
    let L := (typicalTrace r _ hU) ∘ₗ Linear.leftComp ℂ _ (evalPath id couponColour _ hq)
      ∘ₗ Linear.leftComp ℂ _ (evalPath id couponColour _ hb)
      ∘ₗ Linear.rightComp ℂ _ (evalPath id couponColour _ hp) ∘ₗ pad
    have key : ∀ i, x i = L ((d i).eval id couponColour) := fun i => by
      refine isLevelValue_unique isModifiedTrace_typicalTrace
        (isLevelValue_of_isProjectiveRenormalizedValue (hx i))
        ⟨u, b ++ ((d i).slices.map (Slice.whisker · l k) ++ p), q, hb.append ((hw i).append hp),
          hq, hU, by simp [hD i], hu, ?_⟩
      rw [evalPath_append id couponColour hb ((hw i).append hp),
        evalPath_append id couponColour (hw i) hp, hpad i]
      rfl
    simp only [key, ← smul_eq_mul, ← map_smul, ← map_sum]
    exact (congrArg L h).trans (map_zero L)

end Canon.UnrolledWeightModule

end
