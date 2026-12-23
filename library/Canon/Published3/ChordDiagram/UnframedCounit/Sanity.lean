import Canon.Published3.ChordDiagram.UnframedCounit
import Canon.ChordDiagram.Primitive
import Canon.Lemmas.ChordDiagram.ReducedSmall

/-!
# Tests for the counit of unframed chord diagrams

The functional `Published3.unframedCounit` is `1` at the diagram without chords and `0` at a diagram
with a chord, also at a single chord that joins two circles.  It is the only functional with these
values.  It satisfies the counit law for the coproduct of unframed chord diagrams, on any number of
circles; on one circle it is multiplicative and is induced by the counit of framed chord diagrams.
-/

namespace Published3.UnframedCounitSanity

open ChordDiagram TensorProduct

variable (R : Type*) [CommRing R] {k : ℕ}

/-- Value. The counit is `1` at a diagram without chords and `0` at a diagram with a chord. -/
theorem unframedCounit_of (D : OnCircles k) :
    unframedCounit R k (ReducedSpace.of R D) = if D.order = 0 then 1 else 0 := by
  change Finsupp.linearCombination R (fun D : OnCircles k => if D.order = 0 then (1 : R) else 0)
    (Finsupp.single D 1) = _
  rw [Finsupp.linearCombination_single, one_smul]

/-- Value. The counit is `1` at the unit of the algebra of unframed chord diagrams on a circle. -/
theorem unframedCounit_one : unframedCounit R 1 1 = 1 := by
  rw [ReducedSpace.one_eq_of, unframedCounit_of, if_pos OnCircles.order_mk_empty]

/-- Value. The counit is `0` at the diagram of two crossing chords on a circle, whose class is not
zero. -/
theorem unframedCounit_cross :
    unframedCounit ℤ 1 (ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 0 ∧
      ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide)) ≠ 0 :=
  ⟨by rw [unframedCounit_of, if_neg (by decide)], ReducedSpace.of_cross_ne_zero ℤ (by decide)⟩

/-- Value. On two circles the counit is `0` at the diagram of one chord that joins the circles. -/
theorem unframedCounit_joining_chord :
    unframedCounit ℤ 2 (ReducedSpace.of ℤ (OnCircles.mk ![[0], [0]] (by decide))) = 0 := by
  rw [unframedCounit_of, if_neg (by decide)]

/-- Value. The counit takes the coefficient of the diagram without chords: it is `3` at three times
this diagram plus seven times the diagram of two crossing chords. -/
theorem unframedCounit_combination :
    unframedCounit ℤ 1 ((3 : ℤ) • 1 +
      (7 : ℤ) • ReducedSpace.of ℤ (OnCircles.mk ![[0, 1, 0, 1]] (by decide))) = 3 := by
  rw [map_add, map_smul, map_smul, unframedCounit_one, unframedCounit_cross.1]
  rfl

/-- Property. The counit vanishes on the part of degree `n` for every `n ≠ 0`. -/
theorem unframedCounit_eq_zero_of_mem_degree {n : ℕ} (hn : n ≠ 0) {x : ReducedSpace R k}
    (hx : x ∈ ReducedSpace.degree R k n) : unframedCounit R k x = 0 := by
  have h : ReducedSpace.degree R k n ≤ LinearMap.ker (unframedCounit R k) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨D, hD, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, unframedCounit_of, if_neg (hD.symm ▸ hn)]
  exact h hx

/-- Link. The counit of framed chord diagrams on a circle is the projection to unframed chord
diagrams followed by the counit. -/
theorem unframedCounit_toReduced (x : Space R 1) :
    unframedCounit R 1 (Space.toReduced R 1 x) = (Space.unitCounit R).2 x :=
  LinearMap.congr_fun (f := unframedCounit R 1 ∘ₗ Space.toReduced R 1) (Space.hom_ext fun D => by
    rw [LinearMap.comp_apply, Space.toReduced_of, unframedCounit_of, Space.unitCounit_snd_of]) x

/-- Property. On one circle the counit is multiplicative for the connected sum. -/
theorem unframedCounit_mul (x y : ReducedSpace R 1) :
    unframedCounit R 1 (x * y) = unframedCounit R 1 x * unframedCounit R 1 y := by
  obtain ⟨x, rfl⟩ := Space.toReduced_surjective R x
  obtain ⟨y, rfl⟩ := Space.toReduced_surjective R y
  rw [ReducedSpace.mul_eq_connectedSum, ← Space.toReduced_connectedSum, unframedCounit_toReduced,
    unframedCounit_toReduced, unframedCounit_toReduced]
  exact Space.unitCounit_snd_mul R x y

/-- Property. The counit law: the counit applied to the first factor of the coproduct gives the
element back. -/
theorem rTensor_unframedCounit_comul (x : ReducedSpace R k) :
    LinearMap.rTensor (ReducedSpace R k) (unframedCounit R k) (ReducedSpace.comul R k x) =
      1 ⊗ₜ[R] x := by
  have h : LinearMap.rTensor (ReducedSpace R k) (unframedCounit R k) ∘ₗ ReducedSpace.comul R k =
      TensorProduct.mk R R (ReducedSpace R k) 1 := by
    refine ReducedSpace.hom_ext fun D => ?_
    obtain ⟨w, hw, rfl⟩ := D.exists_mk
    have hc : ReducedSpace.comul R k (ReducedSpace.of R (OnCircles.mk w hw)) =
        TensorProduct.map (Space.toReduced R k) (Space.toReduced R k)
          (comul R k (Space.of R (OnCircles.mk w hw))) := by
      change Finsupp.linearCombination R (fun D : OnCircles k =>
        TensorProduct.map (Space.toReduced R k) (Space.toReduced R k) (comul R k (Space.of R D)))
        (Finsupp.single _ 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    rw [LinearMap.comp_apply, hc, comul_of_mk R hw, map_sum, map_sum, Finset.sum_eq_single ∅]
    · rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, Space.toReduced_of, Space.toReduced_of,
        unframedCounit_of, OnCircles.order_mk_restrict hw (Finset.empty_subset _),
        Finset.card_empty, if_pos rfl, TensorProduct.mk_apply]
      simp only [Finset.sdiff_empty, restrict_toFinset_flat]
    · intro J hJ hne
      rw [TensorProduct.map_tmul, LinearMap.rTensor_tmul, Space.toReduced_of, unframedCounit_of,
        OnCircles.order_mk_restrict hw (Finset.mem_powerset.mp hJ),
        if_neg (Finset.card_ne_zero.mpr (Finset.nonempty_iff_ne_empty.mpr hne)),
        TensorProduct.zero_tmul]
    · intro h
      exact absurd (Finset.empty_mem_powerset _) h
  exact LinearMap.congr_fun h x

/-- Property. The counit is the only functional that is `1` at the diagram without chords and `0` at
the diagrams with a chord. -/
theorem eq_unframedCounit {φ : ReducedSpace R k →ₗ[R] R}
    (h0 : ∀ D : OnCircles k, D.order = 0 → φ (ReducedSpace.of R D) = 1)
    (h1 : ∀ D : OnCircles k, D.order ≠ 0 → φ (ReducedSpace.of R D) = 0) :
    φ = unframedCounit R k :=
  ReducedSpace.hom_ext fun D => by
    rw [unframedCounit_of]
    split_ifs with h
    · exact h0 D h
    · exact h1 D h

end Published3.UnframedCounitSanity
