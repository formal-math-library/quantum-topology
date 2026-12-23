import Canon.Lemmas.Braid.SphereMotion.Follow
import Canon.Manifold.CompactIsotopy
import Canon.Published3.Topology.CompactIsotopy
import Canon.Surface.Intersection
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.UnitInterval

/-!
# Tests for `Published3.IsCompactlyIsotopicToOne`

* Examples: rotations of the circle, the homeomorphisms of the line that preserve the order and are
  the identity far out. Not so the translations of the line, and no rotation off a point of the
  circle, nor the flip of the unit interval.
* Properties: the homeomorphisms with this property form a group; they fix the points off `U`.
* Links: isotopy of subsets with compact support, and smooth isotopies with compact support.
-/

namespace Published3.CompactIsotopySanity

open Homeomorph Set
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X] {U : Set X} {f g : X ≃ₜ X}

/-- Property. The points outside `U` do not move. -/
theorem apply_eq_of_notMem (h : IsCompactlyIsotopicToOne U f) {x : X} (hx : x ∉ U) : f x = x := by
  obtain ⟨K, hKU, -, hK⟩ := h
  exact hK.mem_right x fun h => hx (hKU h)

/-- A homeomorphism that fixes the points of a set fixes those of a smaller one. -/
private theorem fixing_le {A B : Set X} (h : A ⊆ B) : fixing B ≤ fixing A :=
  fun _ hk x hx => hk x (h hx)

/-- Property. The homeomorphisms isotopic to the identity with compact support in `U` form a group.
-/
theorem exists_subgroup (U : Set X) :
    ∃ G : Subgroup (X ≃ₜ X), ∀ f, f ∈ G ↔ IsCompactlyIsotopicToOne U f :=
  ⟨{  carrier := {f | IsCompactlyIsotopicToOne U f}
      one_mem' := ⟨∅, empty_subset U, isCompact_empty, .refl (Subgroup.one_mem _)⟩
      mul_mem' := fun {f g} ⟨K, hKU, hK, hf⟩ ⟨L, hLU, hL, hg⟩ =>
        ⟨K ∪ L, union_subset hKU hLU, hK.union hL, by
          simpa using (hf.mono_group (fixing_le (compl_subset_compl.2 subset_union_left))).mul
            (hg.mono_group (fixing_le (compl_subset_compl.2 subset_union_right)))⟩
      inv_mem' := fun {f} ⟨K, hKU, hK, hf⟩ => ⟨K, hKU, hK, by simpa using hf.inv⟩ },
    fun _ => Iff.rfl⟩

/-- Link. Two subsets are isotopic with compact support exactly if a homeomorphism isotopic to the
identity with compact support carries one onto the other. -/
theorem isotopicWithCompactSupport_iff {A B : Set X} :
    Surface.IsotopicWithCompactSupport A B ↔
      ∃ f : X ≃ₜ X, IsCompactlyIsotopicToOne univ f ∧ f '' A = B := by
  constructor
  · rintro ⟨h, hc, h0, ⟨K, hK, hfix⟩, rfl⟩
    refine ⟨h 1, ⟨K, subset_univ K, hK, isotopicThrough_iff.2 ⟨⟨_, hc⟩, fun x => ?_, fun _ => rfl,
      fun t => ⟨h t, fun x hx => hfix t x hx, fun _ => rfl⟩⟩⟩, rfl⟩
    exact congrArg (fun k : X ≃ₜ X => k x) h0
  · rintro ⟨f, ⟨K, -, hK, hf⟩, rfl⟩
    obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 hf
    choose h hh hhF using hF
    have e : ∀ k k' : X ≃ₜ X, (∀ x, k x = k' x) → k = k' := fun _ _ => Homeomorph.ext
    refine ⟨h, F.continuous.congr fun p => (hhF p.1 p.2).symm,
      e _ _ fun x => (hhF 0 x).trans (h0 x), ⟨K, hK, fun t x hx => hh t x hx⟩, ?_⟩
    rw [e (h 1) f fun x => (hhF 1 x).trans (h1 x)]

/-- Link. The end of a smooth isotopy with compact support. -/
theorem isCompactlyIsotopicToOne_of_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {ψ : ℝ → M ≃ₘ⟮I, I⟯ M} (h : Manifold.IsCompactlySupportedIsotopy I ψ) :
    IsCompactlyIsotopicToOne univ (ψ 1).toHomeomorph := by
  obtain ⟨hψ, h0, K, hK, hfix⟩ := h
  refine ⟨K, subset_univ K, hK, isotopicThrough_iff.2 ⟨⟨fun p => ψ p.1 p.2, ?_⟩, fun x => ?_,
    fun _ => rfl, fun t => ⟨(ψ t).toHomeomorph, fun x hx => hfix t x hx, fun _ => rfl⟩⟩⟩
  · exact hψ.continuous.comp (continuous_subtype_val.prodMap continuous_id)
  · exact congrArg (fun k : M ≃ₘ⟮I, I⟯ M => k x) h0

/-- Example. A homeomorphism of the line that preserves the order and is the identity outside a
compact subset of `U`. -/
theorem isCompactlyIsotopicToOne_of_strictMono {f : ℝ ≃ₜ ℝ} (hf : StrictMono f) {U K : Set ℝ}
    (hKU : K ⊆ U) (hK : IsCompact K) (hfix : ∀ x ∉ K, f x = x) : IsCompactlyIsotopicToOne U f := by
  have hfar (t : unitInterval) {x : ℝ} (hx : x ∉ K) : (1 - t : ℝ) * x + t * f x = x := by
    rw [hfix x hx]
    ring
  have hmono (t : unitInterval) : StrictMono fun x : ℝ => (1 - t : ℝ) * x + t * f x := by
    intro x y hxy
    have h0 := t.2.1
    have h1 := t.2.2
    have := hf hxy
    rcases h0.eq_or_lt with h0 | h0
    · simpa [← h0] using hxy
    · beta_reduce
      nlinarith
  have hsurj (t : unitInterval) : Function.Surjective fun x : ℝ => (1 - t : ℝ) * x + t * f x := by
    obtain ⟨a, ha⟩ := hK.bddBelow
    obtain ⟨b, hb⟩ := hK.bddAbove
    refine Continuous.surjective (by fun_prop) ?_ ?_
    · refine Filter.tendsto_id.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop b] with x hx
      exact (hfar t fun h => hx.not_ge (hb h)).symm
    · refine Filter.tendsto_id.congr' ?_
      filter_upwards [Filter.eventually_lt_atBot a] with x hx
      exact (hfar t fun h => hx.not_ge (ha h)).symm
  exact ⟨K, hKU, hK, isotopicThrough_iff.2
    ⟨⟨fun p : unitInterval × ℝ => (1 - p.1 : ℝ) * p.2 + p.1 * f p.2, by fun_prop⟩, by simp, by simp,
      fun t => ⟨((hmono t).orderIsoOfSurjective _ (hsurj t)).toHomeomorph, fun _ hx => hfar t hx,
        fun _ => rfl⟩⟩⟩

/-- Example. No translation of the line has compact support. -/
theorem not_isCompactlyIsotopicToOne_addRight :
    ¬ IsCompactlyIsotopicToOne univ (Homeomorph.addRight (1 : ℝ)) := by
  rintro ⟨K, -, hK, h⟩
  refine hK.ne_univ (eq_univ_of_forall fun x => by_contra fun hx => ?_)
  simpa using h.mem_right x hx

/-- Example. The half turn of the circle is isotopic to the identity, but not with support in the
complement of a point. -/
theorem isCompactlyIsotopicToOne_circle :
    IsCompactlyIsotopicToOne univ (Homeomorph.mulLeft (Circle.exp Real.pi)) ∧
      ¬ IsCompactlyIsotopicToOne {1}ᶜ (Homeomorph.mulLeft (Circle.exp Real.pi)) := by
  refine ⟨⟨univ, Subset.rfl, isCompact_univ, isotopicThrough_iff.2
    ⟨⟨fun p : unitInterval × Circle => Circle.exp (p.1 * Real.pi) * p.2, by fun_prop⟩, by simp,
      by simp, fun t => ⟨Homeomorph.mulLeft (Circle.exp (t * Real.pi)), by simp [fixing],
        fun _ => rfl⟩⟩⟩, fun h => ?_⟩
  have h1 : Circle.exp Real.pi * 1 = 1 := apply_eq_of_notMem h (by simp)
  have h2 := congrArg ((↑) : Circle → ℂ) h1
  norm_num [Circle.coe_exp, Complex.exp_pi_mul_I] at h2

/-- Example. The exchange of the two points of a discrete space is not isotopic to the identity. -/
theorem not_isCompactlyIsotopicToOne_boolNot :
    ¬ IsCompactlyIsotopicToOne univ (Equiv.swap true false).toHomeomorphOfDiscrete := by
  rintro ⟨K, -, -, h⟩
  obtain ⟨F, h0, h1, -⟩ := isotopicThrough_iff.1 h
  have h2 := PreconnectedSpace.constant (α := unitInterval) inferInstance
    (f := fun t => F (t, true)) (by fun_prop) (x := 1) (y := 0)
  rw [h0, h1] at h2
  exact Bool.false_ne_true h2

/-- Example. The flip of the unit interval is not isotopic to the identity, although it is joined to
it by continuous maps. -/
theorem not_isCompactlyIsotopicToOne_flip :
    ¬ IsCompactlyIsotopicToOne univ unitInterval.symmHomeomorph := by
  rintro ⟨K, -, -, hK⟩
  obtain ⟨F, h0, h1, hF⟩ := isotopicThrough_iff.1 hK
  have hne (t : unitInterval) : F (t, 1) ≠ F (t, 0) := fun h => by
    obtain ⟨k, -, hk⟩ := hF t
    exact one_ne_zero (k.injective ((hk 1).trans (h.trans (hk 0).symm)))
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge (c := (0 : ℝ))
    (f := fun t : unitInterval => (F (t, 1) : ℝ) - F (t, 0)) (by fun_prop)
    ⟨1, by simp [h1]⟩ ⟨0, by simp [h0]⟩
  exact hne t (Subtype.ext (sub_eq_zero.1 ht))

end Published3.CompactIsotopySanity
