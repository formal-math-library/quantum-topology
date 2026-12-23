/-
Tests for cones in a space.
-/
import Canon.Lemmas.Topology.ConeQuotient
import Canon.Published3.Topology.ConeOn

/-!
# Tests for cones in a space

* For a compact set `R` in a Hausdorff space a cone on `R` is the image of a map of `R × [0, 1]`
  that is the identity on one end, collapses the other end and is injective otherwise.
* A closed ball is a cone on its boundary sphere.
* The segment `[0, 1]` is a cone on each of its ends, but not on its midpoint.
* Two points are not a cone on one of them.
-/

namespace Published3.ConeOnSanity

open Metric Set

variable {M : Type*} [TopologicalSpace M] {A R : Set M}

/-- **Cones as images.** The description of a cone on a compact set by a map. -/
theorem isConeOn_iff [T2Space M] (hR : IsCompact R) : IsConeOn A R ↔
    ∃ h : C(R × unitInterval, M), (∀ x, h (x, 1) = x) ∧
      (∀ p q, h p = h q ↔ p = q ∨ p.2 = 0 ∧ q.2 = 0) ∧ range h = A := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨⟨fun p => e (Quot.mk _ p), continuous_subtype_val.comp (e.continuous.comp
      continuous_quot_mk)⟩, he, fun p q => ?_, ?_⟩
    · exact Subtype.val_injective.eq_iff.trans (e.injective.eq_iff.trans ConeQuotient.mk_eq_mk_iff)
    · ext y
      constructor
      · rintro ⟨p, rfl⟩
        exact (e _).2
      · intro hy
        obtain ⟨p, hp⟩ := Quot.exists_rep (e.symm ⟨y, hy⟩)
        exact ⟨p, by simp [hp]⟩
  · rintro ⟨h, h1, hi, rfl⟩
    have := isCompact_iff_compactSpace.1 hR
    let f : ClosedCone R → range h := Quot.lift (fun p => ⟨h p, p, rfl⟩)
      fun p q hpq => Subtype.ext ((hi p q).2 (.inr hpq))
    have hf : Function.Bijective f := by
      refine ⟨fun p q => ?_, ?_⟩
      · induction p using Quot.ind
        induction q using Quot.ind
        exact fun hpq => ConeQuotient.mk_eq_mk_iff.2 ((hi _ _).1 (congrArg Subtype.val hpq))
      · rintro ⟨_, p, rfl⟩
        exact ⟨Quot.mk _ p, rfl⟩
    have hc : Continuous f := continuous_quot_lift _ (h.continuous.subtype_mk _)
    exact ⟨hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hf), h1⟩

/-- **Balls.** The closed unit ball is a cone on the unit sphere. -/
theorem isConeOn_closedBall {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
    [Nontrivial E] : IsConeOn (closedBall (0 : E) 1) (sphere 0 1) :=
  ⟨ConeQuotient.ballHomeo 0 one_pos, fun x => by
    simp [ConeQuotient.coe_ballHomeo, ConeQuotient.radial_mk]⟩

/-- **Segments.** The segment `[0, 1]` is a cone on the end `1`. -/
theorem isConeOn_Icc : IsConeOn (Icc (0 : ℝ) 1) {1} := by
  refine (isConeOn_iff isCompact_singleton).2 ⟨⟨fun p => p.2, by fun_prop⟩, fun x => x.2.symm,
    fun p q => ⟨fun h => .inl (Prod.ext (Subsingleton.elim _ _) (Subtype.ext h)), ?_⟩, ?_⟩
  · rintro (rfl | ⟨hp, hq⟩)
    · rfl
    · exact congrArg Subtype.val (hp.trans hq.symm)
  · ext y
    exact ⟨fun ⟨p, hp⟩ => hp ▸ p.2.2, fun hy => ⟨(⟨1, rfl⟩, ⟨y, hy⟩), rfl⟩⟩

/-- **The base.** The segment `[0, 1]` is not a cone on its midpoint, although it is homeomorphic to
the cone over a point: the base is an end of that cone. -/
theorem not_isConeOn_midpoint : ¬IsConeOn (Icc (0 : ℝ) 1) {1 / 2} := fun hc => by
  obtain ⟨h, h1, hi, hr⟩ := (isConeOn_iff isCompact_singleton).1 hc
  let x : ({1 / 2} : Set ℝ) := ⟨1 / 2, rfl⟩
  have hx : ∀ y ∈ Icc (0 : ℝ) 1, ∃ s, h (x, s) = y := fun y hy => by
    obtain ⟨⟨z, s⟩, hz⟩ := hr.symm ▸ hy
    exact ⟨s, Subsingleton.elim z x ▸ hz⟩
  obtain ⟨s, hs⟩ := hx 0 (by norm_num)
  obtain ⟨t, ht⟩ := hx 1 (by norm_num)
  have hlt : ∀ s, h (x, s) ≠ 1 / 2 → s < 1 := fun s hs =>
    lt_of_le_of_ne s.2.2 fun e => hs ((congrArg (fun r => h (x, r)) e).trans (h1 x))
  have hI : IsPreconnected ((fun r => h (x, r)) '' Iio 1) :=
    isPreconnected_Iio.image _ (by fun_prop)
  obtain ⟨r, hr1, hr2⟩ := hI.Icc_subset ⟨s, hlt s (by rw [hs]; norm_num), hs⟩
    ⟨t, hlt t (by rw [ht]; norm_num), ht⟩ (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  rcases (hi (x, r) (x, 1)).1 (hr2.trans (h1 x).symm) with h | h
  · exact (ne_of_lt hr1) (congrArg Prod.snd h)
  · exact one_ne_zero h.2

/-- **Connectedness.** Two points are not a cone on one of them. -/
theorem not_isConeOn_pair : ¬IsConeOn ({0, 1} : Set ℝ) {0} := fun hc => by
  obtain ⟨h, -, -, hr⟩ := (isConeOn_iff isCompact_singleton).1 hc
  have := (hr ▸ isPreconnected_range h.continuous).Icc_subset (mem_insert _ _)
    (mem_insert_of_mem _ rfl) (show (1 / 2 : ℝ) ∈ Icc 0 1 by norm_num)
  norm_num at this

/-- **The empty base.** Only the empty set is a cone on the empty set. -/
theorem isConeOn_empty : IsConeOn A ∅ ↔ A = ∅ := by
  have : IsEmpty (ClosedCone (∅ : Set M)) := ⟨Quot.ind fun p => p.1.2⟩
  refine ⟨fun ⟨e, _⟩ => isEmpty_coe_sort.1 e.symm.toEquiv.isEmpty, ?_⟩
  rintro rfl
  exact ⟨Homeomorph.empty, fun x => x.2.elim⟩

/-- **The base lies in the cone.** -/
theorem subset_of_isConeOn (h : IsConeOn A R) : R ⊆ A := fun x hx => by
  obtain ⟨e, he⟩ := h
  rw [← show _ = x from he ⟨x, hx⟩]
  exact (e _).2

end Published3.ConeOnSanity
