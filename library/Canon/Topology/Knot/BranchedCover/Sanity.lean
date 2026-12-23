/-
Tests for the cyclic branched coverings of the 3-sphere over a knot.
-/
import Canon.Topology.Knot.BranchedCover
import Canon.Lemmas.BranchedCover.GreatCircleCover
import Canon.Lemmas.BranchedCover.GreatCircleTame
import Canon.Lemmas.Covering.FibreIndex

/-!
# Tests for `IsCyclicBranchedCoveringOverKnot`

The 3-sphere is the unit sphere of `ℝ⁴ = ℂ²` with the complex coordinates `z = x 0 + i x 1` and
`w = x 2 + i x 3`; the great circle `w = 0` is an unknot.

* The subgroup `Abelianization.kerModPow G n`: it contains the `n`-th powers and the
  commutators; it is the commutator subgroup for `n = 0` and the whole group for `n = 1`; when
  the abelianisation of `G` is identified with the integers it is the kernel of
  `G → ℤ → ℤ / n`, whichever identification is taken, and it has index `n`.
* The example of the source: `(z, w) ↦ (z, w² / |w|)` is a 2-fold cyclic covering of the
  3-sphere branched over the great circle, and an `n`-fold one for no other `n`; the loops that
  lift form a subgroup of index two; two points lie over each point off the circle and one
  point over each point of the circle.
* The identity is the 1-fold cyclic branched covering over the great circle, and an `n`-fold one
  for no other `n`.
* Maps that fail the definition: two disjoint copies of the 3-sphere over the 3-sphere, a
  covering space that is not connected; the identity over the empty link, which is no knot.
* Properties of every `n`-fold cyclic branched covering: the branch set is connected; the `n`-th
  powers and the commutators of the loops off the knot lift to loops; when the first homology of the knot complement is
  identified with the integers, the loops that lift form the kernel of
  `π₁(S³ − K) → H₁(S³ − K) = ℤ → ℤ / n`, a subgroup of index `n`, exactly `n` points lie
  over each point off the knot, and `n ≥ 1`.
-/

namespace Abelianization

variable {G : Type*} [Group G]

/-- The `n`-th powers lie in the subgroup `kerModPow G n`. -/
theorem pow_mem_kerModPow (n : ℕ) (g : G) : g ^ n ∈ kerModPow G n :=
  ⟨Abelianization.of g, (map_pow Abelianization.of g n).symm⟩

/-- The commutators lie in the subgroup `kerModPow G n`. -/
theorem commutator_le_kerModPow (n : ℕ) : commutator G ≤ kerModPow G n := fun g hg =>
  ⟨1, by
    rw [powMonoidHom_apply, one_pow]
    exact ((QuotientGroup.eq_one_iff g).2 hg).symm⟩

/-- For `n = 0` the subgroup `kerModPow G n` is the commutator subgroup: nothing is reduced. -/
theorem kerModPow_zero : kerModPow G 0 = commutator G := by
  ext g
  constructor
  · rintro ⟨a, ha⟩
    rw [powMonoidHom_apply, pow_zero] at ha
    exact (QuotientGroup.eq_one_iff g).1 ha.symm
  · exact fun hg => commutator_le_kerModPow 0 hg

/-- For `n = 1` the subgroup `kerModPow G n` is the whole group. -/
theorem kerModPow_one : kerModPow G 1 = ⊤ :=
  Subgroup.ext fun g => ⟨fun _ => trivial, fun _ => ⟨Abelianization.of g, pow_one _⟩⟩

/-- When the abelianisation of `G` is identified with the integers, `kerModPow G n` is the kernel
of the homomorphism `G → ℤ → ℤ / n`, whichever identification is taken. -/
theorem kerModPow_eq_ker_of_equiv_int (φ : Abelianization G ≃* Multiplicative ℤ) (n : ℕ) :
    kerModPow G n = ((Int.castAddHom (ZMod n)).toMultiplicative.comp
      (φ.toMonoidHom.comp Abelianization.of)).ker := by
  ext g
  rw [MonoidHom.mem_ker]
  show (∃ a : Abelianization G, a ^ n = Abelianization.of g) ↔
    Multiplicative.ofAdd ((Multiplicative.toAdd (φ (Abelianization.of g)) : ℤ) : ZMod n) = 1
  rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff,
    ZMod.intCast_zmod_eq_zero_iff_dvd]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨Multiplicative.toAdd (φ a), ?_⟩
    rw [← ha, map_pow, toAdd_pow, nsmul_eq_mul]
  · rintro ⟨m, hm⟩
    refine ⟨φ.symm (Multiplicative.ofAdd m), φ.injective ?_⟩
    rw [map_pow, MulEquiv.apply_symm_apply, ← ofAdd_nsmul, nsmul_eq_mul, ← hm, ofAdd_toAdd]

/-- When the abelianisation of `G` is identified with the integers, `kerModPow G n` has index
`n`. -/
theorem index_kerModPow_of_equiv_int (φ : Abelianization G ≃* Multiplicative ℤ) (n : ℕ) :
    (kerModPow G n).index = n := by
  have hs : Function.Surjective ((Int.castAddHom (ZMod n)).toMultiplicative.comp
      (φ.toMonoidHom.comp Abelianization.of)) :=
    (ZMod.intCast_surjective (n := n)).comp
      (φ.surjective.comp (QuotientGroup.mk_surjective (s := commutator G)))
  rw [kerModPow_eq_ker_of_equiv_int φ n, Subgroup.index_ker, MonoidHom.range_eq_top.2 hs,
    Subgroup.card_top, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod]

end Abelianization

namespace IsCyclicBranchedCoveringOverKnot

open Set Topology Metric Sphere3 BranchedCover

/-- The source's example: `(z, w) ↦ (z, w² / |w|)` is a 2-fold cyclic covering of the 3-sphere
branched over the great circle `w = 0`, an unknot. -/
theorem two_polarCover : IsCyclicBranchedCoveringOverKnot greatCircle 2 polarCover where
  toIsBranchedCoveringOverLink := isBranchedCoveringOverLink_polarCover
  isTame := isTame_greatCircle
  isConnected_preimage_compl := by
    rw [preimage_polarCover_compl_greatCircle]
    exact isConnected_compl_greatCircle
  range_map := fun x => (range_map_restrictPreimage_polarCover_eq_iff x 2).2 rfl

/-- The number of sheets is part of the notion: `(z, w) ↦ (z, w² / |w|)` is an `n`-fold cyclic
branched covering over the great circle only for `n = 2`. -/
theorem polarCover_iff (n : ℕ) :
    IsCyclicBranchedCoveringOverKnot greatCircle n polarCover ↔ n = 2 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.isConnected_preimage_compl.nonempty
    exact (range_map_restrictPreimage_polarCover_eq_iff ⟨x, hx⟩ n).1 (h.range_map ⟨x, hx⟩)
  · rintro rfl
    exact two_polarCover

/-- It is not a 1-fold covering: some loops off the circle do not lift to loops. -/
theorem not_one_polarCover : ¬ IsCyclicBranchedCoveringOverKnot greatCircle 1 polarCover :=
  fun h => absurd ((polarCover_iff 1).1 h) (by decide)

/-- It is not a 3-fold covering: the square of a meridian lifts to a loop. -/
theorem not_three_polarCover : ¬ IsCyclicBranchedCoveringOverKnot greatCircle 3 polarCover :=
  fun h => absurd ((polarCover_iff 3).1 h) (by decide)

/-- The identity of the 3-sphere is the 1-fold cyclic branched covering over the great
circle. -/
theorem one_id : IsCyclicBranchedCoveringOverKnot greatCircle 1
    (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) where
  toIsBranchedCoveringOverLink := isBranchedCoveringOverLink_id
  isTame := isTame_greatCircle
  isConnected_preimage_compl := isConnected_compl_greatCircle
  range_map := fun x => (range_map_restrictPreimage_id_eq_iff x 1).2 rfl

/-- The identity is an `n`-fold cyclic branched covering over the great circle only for
`n = 1`. -/
theorem id_iff (n : ℕ) : IsCyclicBranchedCoveringOverKnot greatCircle n
    (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔
    n = 1 := by
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.isConnected_preimage_compl.nonempty
    exact (range_map_restrictPreimage_id_eq_iff ⟨x, hx⟩ n).1 (h.range_map ⟨x, hx⟩)
  · rintro rfl
    exact one_id

/-- The identity is not a 2-fold covering: every loop lifts, not only the squares. -/
theorem not_two_id : ¬ IsCyclicBranchedCoveringOverKnot greatCircle 2
    (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  fun h => absurd ((id_iff 2).1 h) (by decide)

/-- The covering space is connected off the knot: two disjoint copies of the 3-sphere form a
covering of the 3-sphere branched over the great circle under which every loop off the circle
lifts to a loop, but not a cyclic branched covering. -/
theorem not_fst_bool :
    IsBranchedCoveringOverLink greatCircle
      (Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    (∀ x : ↥((Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ⁻¹' greatCircleᶜ),
      (FundamentalGroup.map ⟨greatCircleᶜ.restrictPreimage Prod.fst,
        continuous_fst.restrictPreimage⟩ x).range = ⊤) ∧
    ∀ n : ℕ, ¬ IsCyclicBranchedCoveringOverKnot greatCircle n
      (Prod.fst : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 × Bool →
        sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨isBranchedCoveringOverLink_fst_bool, fun x => range_map_restrictPreimage_fst greatCircleᶜ x,
    fun _ h => not_isConnected_preimage_fst_bool h.isConnected_preimage_compl⟩

/-- The branch set is a knot: the identity is a covering of the 3-sphere, which is connected,
over the empty link, but not a cyclic branched covering. -/
theorem not_id_empty :
    IsBranchedCoveringOverLink (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
      (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ∧
    IsConnected (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) ∧
    ∀ n : ℕ, ¬ IsCyclicBranchedCoveringOverKnot
      (∅ : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) n
      (id : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
  ⟨isBranchedCoveringOverLink_id_empty, isConnected_univ_sphere, fun _ h => by
    obtain ⟨ν, -, hν, -⟩ := h.isTame
    have hmem : ν (1, ⟨0, by simp⟩) ∈
        ν '' {q : Circle × closedBall (0 : ℂ) 1 | (q.2 : ℂ) = 0} := mem_image_of_mem ν rfl
    rw [hν] at hmem
    exact hmem⟩

section General

variable {M : Type*} [TopologicalSpace M] {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  {n : ℕ} {p : M → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}

/-- The branch set is a single closed curve: a link with several components carries no cyclic
branched covering in this sense. -/
theorem isConnected_branchSet (h : IsCyclicBranchedCoveringOverKnot K n p) : IsConnected K := by
  obtain ⟨ν, hν, rfl, -⟩ := h.isTame
  have h0 : {q : Circle × closedBall (0 : ℂ) 1 | (q.2 : ℂ) = 0} =
      univ ×ˢ {⟨0, mem_closedBall_self zero_le_one⟩} :=
    Set.ext fun _ => ⟨fun h => ⟨trivial, Subtype.ext h⟩, fun h => congrArg Subtype.val h.2⟩
  rw [h0]
  exact (isConnected_univ.prod isConnected_singleton).image ν hν.continuous.continuousOn

/-- The `n`-th power of every loop off the knot lifts to a loop of an `n`-fold cyclic branched
covering. -/
theorem pow_mem_range (h : IsCyclicBranchedCoveringOverKnot K n p) (x : ↥(p ⁻¹' Kᶜ))
    (g : FundamentalGroup ↥Kᶜ (Kᶜ.restrictPreimage p x)) :
    g ^ n ∈ (FundamentalGroup.map
      ⟨Kᶜ.restrictPreimage p, h.continuous.restrictPreimage⟩ x).range := by
  rw [h.range_map x]
  exact Abelianization.pow_mem_kerModPow n g

/-- Every commutator of loops off the knot lifts to a loop of a cyclic branched covering. -/
theorem commutator_le_range (h : IsCyclicBranchedCoveringOverKnot K n p) (x : ↥(p ⁻¹' Kᶜ)) :
    commutator (FundamentalGroup ↥Kᶜ (Kᶜ.restrictPreimage p x)) ≤ (FundamentalGroup.map
      ⟨Kᶜ.restrictPreimage p, h.continuous.restrictPreimage⟩ x).range := by
  rw [h.range_map x]
  exact Abelianization.commutator_le_kerModPow n

/-- The source's description: when the first homology of the knot complement is identified with
the integers, the loops that lift to loops of an `n`-fold cyclic branched covering form the
kernel of `π₁(S³ − K) → H₁(S³ − K) = ℤ → ℤ / n`. -/
theorem range_eq_ker_of_equiv_int (h : IsCyclicBranchedCoveringOverKnot K n p) (x : ↥(p ⁻¹' Kᶜ))
    (φ : Abelianization (FundamentalGroup ↥Kᶜ (Kᶜ.restrictPreimage p x)) ≃* Multiplicative ℤ) :
    (FundamentalGroup.map ⟨Kᶜ.restrictPreimage p, h.continuous.restrictPreimage⟩ x).range =
      ((Int.castAddHom (ZMod n)).toMultiplicative.comp
        (φ.toMonoidHom.comp Abelianization.of)).ker := by
  rw [h.range_map x]
  exact Abelianization.kerModPow_eq_ker_of_equiv_int φ n

/-- The covering has `n` sheets: when the first homology of the knot complement is identified
with the integers, the loops that lift form a subgroup of index `n`. -/
theorem index_range_of_equiv_int (h : IsCyclicBranchedCoveringOverKnot K n p) (x : ↥(p ⁻¹' Kᶜ))
    (φ : Abelianization (FundamentalGroup ↥Kᶜ (Kᶜ.restrictPreimage p x)) ≃* Multiplicative ℤ) :
    (FundamentalGroup.map
      ⟨Kᶜ.restrictPreimage p, h.continuous.restrictPreimage⟩ x).range.index = n := by
  rw [h.range_map x]
  exact Abelianization.index_kerModPow_of_equiv_int φ n

/-- The covering has `n` sheets: when the first homology of the knot complement is identified
with the integers, exactly `n` points of an `n`-fold cyclic branched covering lie over each
point off the knot. -/
theorem ncard_fibre_of_equiv_int (h : IsCyclicBranchedCoveringOverKnot K n p) (x : ↥(p ⁻¹' Kᶜ))
    (φ : Abelianization (FundamentalGroup ↥Kᶜ (Kᶜ.restrictPreimage p x)) ≃* Multiplicative ℤ) :
    (p ⁻¹' {p x.1}).ncard = n := by
  obtain ⟨ν, hν, hνK, -⟩ := h.isTame
  have hcl : IsClosed {q : Circle × closedBall (0 : ℂ) 1 | (q.2 : ℂ) = 0} :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd) continuous_const
  have hK : IsOpen Kᶜ := by
    rw [← hνK]
    exact (hcl.isCompact.image hν.continuous).isClosed.isOpen_compl
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  have : LocallyPathConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    ChartedSpace.locallyPathConnectedSpace (EuclideanSpace ℝ (Fin 3)) _
  rw [h.isCoveringMapOn.ncard_preimage_eq_index_range_map hK h.continuous
    h.isConnected_preimage_compl x]
  exact index_range_of_equiv_int h x φ

/-- Compactness forces the standing assumption `n ≥ 1` of the source: when the first homology
of the knot complement is identified with the integers, there is no `0`-fold cyclic branched
covering, since the points over a point off the knot form a discrete closed subset of a compact
space. -/
theorem pos_of_equiv_int (h : IsCyclicBranchedCoveringOverKnot K n p) (x : ↥(p ⁻¹' Kᶜ))
    (φ : Abelianization (FundamentalGroup ↥Kᶜ (Kᶜ.restrictPreimage p x)) ≃* Multiplicative ℤ) :
    0 < n := by
  rw [← ncard_fibre_of_equiv_int h x φ]
  have hM := h.compactSpace
  have hd : DiscreteTopology ↥(p ⁻¹' {p x.1}) :=
    (h.isCoveringMapOn (p x.1) x.2).discreteTopology_fiber
  have hc : CompactSpace ↥(p ⁻¹' {p x.1}) :=
    isCompact_iff_compactSpace.1 (isClosed_singleton.preimage h.continuous).isCompact
  have hfin : (p ⁻¹' {p x.1}).Finite := finite_of_compact_of_discrete
  exact (ncard_pos hfin).2 ⟨x.1, rfl⟩

end General

/-- The example has two sheets: it is a 2-fold cyclic branched covering in which the loops that
lift form a subgroup of index two, two points lie over each point off the great circle, and one
point lies over each point of the circle. -/
theorem two_polarCover_sheets :
    IsCyclicBranchedCoveringOverKnot greatCircle 2 polarCover ∧
    (∀ x : ↥(polarCover ⁻¹' greatCircleᶜ), (FundamentalGroup.map
      ⟨greatCircleᶜ.restrictPreimage polarCover, continuous_polarCover.restrictPreimage⟩
      x).range.index = 2) ∧
    (∀ y ∉ greatCircle, (polarCover ⁻¹' {y}).ncard = 2) ∧
    ∀ y ∈ greatCircle, polarCover ⁻¹' {y} = {y} :=
  ⟨two_polarCover, fun x => index_range_of_equiv_int two_polarCover x
      ((fundamentalGroupGreatCircleCompl _).abelianizationCongr.trans
        Abelianization.equivOfComm.symm),
    fun _ hy => ncard_preimage_polarCover hy, fun _ hy => preimage_polarCover_singleton_of_mem hy⟩

end IsCyclicBranchedCoveringOverKnot
