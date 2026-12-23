import Canon.TangleGeneral.Higher.Proofs.Morse.BirthMarks

/-!
# The tangles of birth members with marks reading their axes

A mark reads a birth member when its covectors give the coordinates up to the axis on the plane.
With such a mark the critical points of the height in the tangle of the member are those of the
profile in the boxes, with the classes of the profile there.  So the tangle has all its data in
any class holding these: in the step above the index of the axis when the inflections of the
profile rise, in the middle of this step when there are none and in the step below where the
profile is convex at all of them.

## Main results

* `TangleGeneral.Higher.Member.hasFrameData_of_axis`: the data at a point.
* `TangleGeneral.Higher.Member.tangle_constMark_mem_of_axis`: the reduction to the profile.
* `TangleGeneral.Higher.Member.tangle_constMark_mem_filtration`: the steps of the filtration.
-/

open CategoryTheory Opposite Set Canon.Bordism HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Continuous
open TangleGeneral.Labels (baseMap)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Higher.Member

section Point

variable {k n l : ℕ} {M : Member k n l} {p : Fin (n + 1)}
  {μ : ℝ × (Fin (l + 1) → ℝ) → ℝ} {s : ExtSimplex l}
  {U : Set (Canon.Bordism.Ambient (k + (n + 1)))} {e : Canon.Bordism.Ambient (k + (n + 1))}

/-- **The data at a point of a birth member**: a class holds them as soon as it holds, at each
critical point of the profile over the point, the data with its classes. -/
theorem hasFrameData_of_axis (hμ : ContDiff ℝ ∞ μ) (hheight : M.height = birthHeight p μ)
    {v : Mark k n} (hv : ∀ a, a ≤ p → ∀ τ, v.1 a ⬝ᵥ horizontalIncl k n (M.dir s.1 τ) = τ a)
    (hU : ∀ q ∈ U, ∃ τ, q.2 = M.point (τ, s.1)) {Q : CriticalData (n + 1) → Prop}
    (h : ∀ X, deriv (fun t ↦ μ (t, s.1)) X = 0 → e.2 = M.point (Pi.single p X, s.1) →
      ∀ J : CriticalData (n + 1),
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 → J.IsMorse ((p : ℕ) + 1)) →
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X → J.IsMorse p) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 → 0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X →
          J.IsBirth p) → Q J) :
    HasFrameData Q U e v := by
  intro f hf c hc hcrit
  obtain ⟨X, hx, hd, hneg, hpos, hflat⟩ := classes_criticalData_birth hμ hheight s
    (by
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨τ, hτ⟩ := hU q hq
      exact ⟨τ, (congrArg Prod.snd ((prependTimesEquiv k (n + 1)).symm_apply_apply q)).trans hτ⟩)
    hv hf hc hcrit
  rw [coordVector, ContinuousLinearEquiv.symm_apply_apply] at hx
  exact h X hd hx _ hneg hpos hflat

end Point

variable {k n : ℕ} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  {M : Member k n L.unop.len} {p : Fin (n + 1)}
  {μ : ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {I : ∀ i, IntSimplex (d.unop i).len L.unop.len} (hI : M.sheet.IsPlaced I)
  (hμ : ContDiff ℝ ∞ μ) (hheight : M.height = birthHeight p μ) {v : Mark k n}
  (hv : ∀ (s : ExtSimplex L.unop.len) a, a ≤ p → ∀ τ,
    v.1 a ⬝ᵥ horizontalIncl k n (M.dir s.1 τ) = τ a)

include hμ hheight hv

/-- **The tangle of a birth member has the data of its profile**: it is in every class which
holds, at each critical point of the profile in the boxes, the data with its classes. -/
theorem tangle_constMark_mem_of_axis {Q : CriticalData (n + 1) → Prop} {hQ : IsScaleInvariant Q}
    (h : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      (M.point (Pi.single p X, s.1), s) ∈ boxFamily I → ∀ J : CriticalData (n + 1),
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 → J.IsMorse ((p : ℕ) + 1)) →
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X → J.IsMorse p) →
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 → 0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X →
          J.IsBirth p) → Q J) :
    (markedSub (classCondition k Q hQ) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)) := by
  intro s e z hz
  -- every value of a tangle with a constant mark is that mark
  have he := (isTangFamily_simplexMembers _).mem_union hz
  rw [label_simplexMembers_of_mem _ he] at hz
  have hval : z.1.1.2 = v := by
    rw [← Option.some_injective _ hz]
    rfl
  rw [hval]
  refine hasFrameData_of_axis hμ hheight (hv s)
    (fun q hq ↦ ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 hq).2).2)
    fun X hd hx J ↦ h s X hd ?_ J
  rw [← hx]
  exact ((Sheet.mem_carrier_iff _).1 (mem_union_stableTuple.1 he).2).1

/-- **The steps of the filtration at a birth member**: inflections rising, none, only minima, or
no critical value in the boxes. -/
theorem tangle_constMark_mem_filtration {i : ℕ}
    (h : ∀ (s : ExtSimplex L.unop.len) X, deriv (fun t ↦ μ (t, s.1)) X = 0 →
      (M.point (Pi.single p X, s.1), s) ∈ boxFamily I →
        (deriv (deriv fun t ↦ μ (t, s.1)) X < 0 ∧ (p : ℕ) + 2 ≤ i) ∨
        (0 < deriv (deriv fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 1 ≤ i) ∨
        (deriv (deriv fun t ↦ μ (t, s.1)) X = 0 ∧
          0 < iteratedDeriv 3 (fun t ↦ μ (t, s.1)) X ∧ (p : ℕ) + 2 ≤ i)) :
    (markedSub (filtrationCondition k n i) (baseMap 0 k (n + 1))).Mem
      (((constMark k (n + 1) v).app d).app L (M.sheet.tangle hI)) := by
  refine tangle_constMark_mem_of_axis hI hμ hheight hv fun s X hd hbox J hneg hpos hflat ↦ ?_
  rcases h s X hd hbox with ⟨hm, hi⟩ | ⟨hm, hi⟩ | ⟨hm, h3, hi⟩ <;>
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ i by omega)
  · exact J.isInFiltration_succ.2 (Or.inl ⟨_, by omega, hneg hm⟩)
  · exact J.isInFiltration_succ.2 (Or.inl ⟨_, by omega, hpos hm⟩)
  · exact J.isInFiltration_succ.2 (Or.inr ⟨_, by omega, hflat hm h3⟩)

end TangleGeneral.Higher.Member
