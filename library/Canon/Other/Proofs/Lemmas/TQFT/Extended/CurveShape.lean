import Canon.Other.Proofs.Lemmas.TQFT.Extended.BordismCurves

/-!
# The shape of a bordism

Every end point of a Moore bordism is joined by an arc to one other end point, and the components
which meet no end are circles, each with a pair of opposite signs.

## Main definitions

* `MooreBordism.EndsAt γ z`: the curve `γ` ends at the end `z` for large times.
* `MooreBordism.Linked M z z'`: an arc of `M` joins the ends `z` and `z'`.
* `MooreBordism.circles M`: the circles of `M`.
* `MooreBordism.HasCircleSign M C a`: some direction of the circle `C` has sign `a`.

## Main results

* `MooreBordism.exists_linked`, `MooreBordism.Linked.right_unique`: the pairing of the ends.
-/

open Set Filter Topology Function

noncomputable section

namespace Canon

variable {ε : Type*} [InvolutiveNeg ε] {X Y : BordismPoints ε}

namespace MooreBordism

/-- The ends of a bordism: the points of its source and of its target. -/
def IsEnd (_M : MooreBordism X Y) : BordismAmbient ⊕ BordismAmbient → Prop :=
  Sum.elim (· ∈ X.toSubmanifold.carrier) (· ∈ Y.toSubmanifold.carrier)

/-- For large times the curve runs out over the end. -/
def EndsAt (γ : ℝ → ℝ × BordismAmbient) : BordismAmbient ⊕ BordismAmbient → Prop :=
  Sum.elim (EndsAtSource γ) (EndsAtTarget γ)

/-- The point of the curve at the time of an end. -/
def endPoint (M : MooreBordism X Y) : BordismAmbient ⊕ BordismAmbient → ℝ × BordismAmbient :=
  Sum.elim (fun x ↦ (0, x)) (fun y ↦ (M.length, y))

/-- An arc of `M` runs from the end `z'` to the end `z`. -/
def Linked (M : MooreBordism X Y) (z z' : BordismAmbient ⊕ BordismAmbient) : Prop :=
  ∃ γ, M.IsCurve γ ∧ EndsAt γ z ∧ EndsAt (fun t ↦ γ (-t)) z'

/-- The circles of `M`: the images of its periodic curves. -/
def circles (M : MooreBordism X Y) : Set (Set (ℝ × BordismAmbient)) :=
  {C | ∃ γ T, M.IsCurve γ ∧ 0 < T ∧ Periodic γ T ∧ range γ = C}

/-- Some direction of the circle `C` has sign `a`. -/
def HasCircleSign (M : MooreBordism X Y) (C : Set (ℝ × BordismAmbient)) (a : ε) : Prop :=
  ∃ γ, M.IsCurve γ ∧ range γ = C ∧ M.toSubmanifold.HasSign (γ 0) (fun _ ↦ deriv γ 0) a

variable {M : MooreBordism X Y} {γ δ : ℝ → ℝ × BordismAmbient}
  {z z' w : BordismAmbient ⊕ BordismAmbient}

/-- A curve runs out over one end at most. -/
theorem EndsAt.unique (h : EndsAt γ z) (h' : EndsAt γ z') : z = z' := by
  rcases z with x | x <;> rcases z' with x' | x' <;> obtain ⟨c, hc⟩ := h <;>
    obtain ⟨c', hc'⟩ := h' <;> obtain ⟨t, ⟨h₁, h₂⟩, ht⟩ :=
      ((hc.and hc').and (eventually_gt_atTop ((c - c') / 2 + |c| + |c'|))).exists <;>
    rw [h₁, Prod.mk.injEq] at h₂
  · rw [h₂.2]
  · linarith [le_abs_self c, le_abs_self c', neg_abs_le c, neg_abs_le c', abs_nonneg c,
        abs_nonneg c']
  · linarith [le_abs_self c, le_abs_self c', neg_abs_le c, neg_abs_le c', abs_nonneg c,
        abs_nonneg c']
  · rw [h₂.2]

/-- A curve which runs out over an end is injective and its end is a point of the source or
target, on the component of the curve. -/
theorem EndsAt.isEnd (h : EndsAt γ z) (hγ : M.IsCurve γ) :
    Injective γ ∧ M.IsEnd z ∧ M.endPoint z ∈ range γ := by
  rcases z with x | x <;> obtain ⟨c, hc⟩ := h
  · obtain ⟨t, ht, ht'⟩ := (hc.and (eventually_ge_atTop c)).exists
    have h0 : (γ t).1 ≤ 0 := by rw [ht]; simp only; linarith
    have hx : x ∈ X.toSubmanifold.carrier := by
      simpa [ht] using ((M.mem_iff_of_neg h0).1.1 (hγ.mem t)).2
    have hb : ((0, x) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_neg le_rfl).1.2 ⟨trivial, hx⟩
    have hm : γ t ∈ connectedComponentIn M.toSubmanifold.carrier (0, x) :=
      (M.ray_subset_component hb).1 le_rfl ⟨h0, by simp [ht]⟩
    refine ⟨hγ.injective_of_fst_notMem_Ioo (t := t) (fun h' ↦ h'.1.not_ge h0), hx, ?_⟩
    rw [hγ.range_eq_connectedComponentIn t, ← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn hb
  · obtain ⟨t, ht, ht'⟩ := (hc.and (eventually_ge_atTop (M.length - c))).exists
    have h0 : M.length ≤ (γ t).1 := by rw [ht]; simp only; linarith
    have hx : x ∈ Y.toSubmanifold.carrier := by
      simpa [ht] using ((M.mem_iff_of_length_le h0).1.1 (hγ.mem t)).2
    have hb : ((M.length, x) : ℝ × BordismAmbient) ∈ M.toSubmanifold.carrier :=
      (M.mem_iff_of_length_le le_rfl).1.2 ⟨trivial, hx⟩
    have hm : γ t ∈ connectedComponentIn M.toSubmanifold.carrier (M.length, x) :=
      (M.ray_subset_component hb).2 le_rfl ⟨h0, by simp [ht]⟩
    refine ⟨hγ.injective_of_fst_notMem_Ioo (t := t) (fun h' ↦ h'.2.not_ge h0), hx, ?_⟩
    rw [hγ.range_eq_connectedComponentIn t, ← connectedComponentIn_eq hm]
    exact mem_connectedComponentIn hb

/-- An injective curve runs out over an end. -/
theorem IsCurve.exists_endsAt (hγ : M.IsCurve γ) (hi : Injective γ) : ∃ z, EndsAt γ z := by
  rcases hγ.endsAt hi with ⟨x, -, h⟩ | ⟨y, -, h⟩
  exacts [⟨.inl x, h⟩, ⟨.inr y, h⟩]

/-- A curve through the time of an end runs out over it in one of its directions. -/
theorem IsCurve.endsAt_or (hγ : M.IsCurve γ) (hw : M.endPoint w ∈ range γ) :
    EndsAt γ w ∨ EndsAt (fun t ↦ γ (-t)) w := by
  rcases w with x | y
  exacts [hγ.endsAtSource_or hw, hγ.endsAtTarget_or hw]

/-- The image of a reversed curve. -/
theorem range_comp_neg (γ : ℝ → ℝ × BordismAmbient) : range (fun t ↦ γ (-t)) = range γ :=
  neg_surjective.range_comp γ

/-- Reversing twice. -/
theorem comp_neg_neg (γ : ℝ → ℝ × BordismAmbient) :
    (fun t ↦ (fun s ↦ γ (-s)) (-t)) = γ := funext fun t ↦ congrArg γ (neg_neg t)

/-- The pairing of the ends is symmetric. -/
theorem Linked.symm (h : M.Linked z z') : M.Linked z' z := by
  obtain ⟨γ, hγ, h₁, h₂⟩ := h
  exact ⟨_, hγ.comp_neg, h₂, (comp_neg_neg γ).symm ▸ h₁⟩

/-- An arc has different ends. -/
theorem Linked.ne (h : M.Linked z z') : z ≠ z' := by
  rintro rfl
  obtain ⟨γ, hγ, h₁, h₂⟩ := h
  rcases z with x | y
  exacts [(endsAt_injective (h₁.isEnd hγ).1).1 ⟨h₁, h₂⟩,
      (endsAt_injective (h₁.isEnd hγ).1).2 ⟨h₁, h₂⟩]

/-- Every end is joined to some end. -/
theorem exists_linked (M : MooreBordism X Y) (hz : M.IsEnd z) : ∃ z', M.Linked z z' := by
  obtain ⟨γ, hγ, hi, h⟩ : ∃ γ, M.IsCurve γ ∧ Injective γ ∧ EndsAt γ z := by
    rcases z with x | y
    exacts [M.exists_endsAtSource hz, M.exists_endsAtTarget hz]
  obtain ⟨z', hz'⟩ := hγ.comp_neg.exists_endsAt (hi.comp neg_injective)
  exact ⟨z', γ, hγ, h, hz'⟩

/-- An end is joined to one end only. -/
theorem Linked.right_unique (h : M.Linked z z') (h' : M.Linked z w) : z' = w := by
  have hne := h'.ne
  obtain ⟨γ, hγ, h₁, h₂⟩ := h
  obtain ⟨δ, hδ, k₁, k₂⟩ := h'
  obtain ⟨t, ht⟩ := (h₁.isEnd hγ).2.2
  obtain ⟨s, hs⟩ := (k₁.isEnd hδ).2.2
  have hr : range γ = range δ := by
    rw [hγ.range_eq_connectedComponentIn t, hδ.range_eq_connectedComponentIn s, ht, hs]
  have hw := (k₂.isEnd hδ.comp_neg).2.2
  rw [range_comp_neg, ← hr] at hw
  rcases hγ.endsAt_or hw with e | e
  · exact absurd (h₁.unique e) hne
  · exact h₂.unique e

/-- The components of a bordism are its circles and its arcs. -/
theorem mem_circles_or_linked (M : MooreBordism X Y) {p : ℝ × BordismAmbient}
    (hp : p ∈ M.toSubmanifold.carrier) :
    connectedComponentIn M.toSubmanifold.carrier p ∈ M.circles ∨
      ∃ z z', M.Linked z z' ∧ M.endPoint z ∈ connectedComponentIn M.toSubmanifold.carrier p := by
  obtain ⟨γ, hγ, -, hr, h⟩ := exists_isCurve hp
  rcases h with ⟨T, hT, hper, -, -⟩ | ⟨hi, -⟩
  · exact Or.inl ⟨γ, T, hγ, hT, hper, hr⟩
  · obtain ⟨z, hz⟩ := hγ.exists_endsAt hi
    obtain ⟨z', hz'⟩ := hγ.comp_neg.exists_endsAt (hi.comp neg_injective)
    exact Or.inr ⟨z, z', ⟨γ, hγ, hz, hz'⟩, hr ▸ (hz.isEnd hγ).2.2⟩

end MooreBordism

end Canon
