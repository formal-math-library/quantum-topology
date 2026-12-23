/-
Tests for motions of points that extend to a continuous family of homeomorphisms.
-/
import Canon.Lemmas.Links3.Braid.HalfTwistMotion
import Canon.Lemmas.Links3.Topology.OnePointFamily
import Canon.Published3.Braid.MotionExtension
import Canon.Published3.Surface.MarkedHomeomorphisms

/-!
# Tests for `Published3.ExtendsMotion`

The half twist of two neighbouring points among `1, …, n` extends to the twist of the plane about
their midpoint.  A family of homeomorphisms extends at most one motion with given starting
positions, and on a compact surface two families that extend the same motion end in the same mapping
class. The end of a family that extends a braid preserves the set of its end points.  A motion of
points of the plane extends over the plane exactly when it extends over the sphere with `∞` at rest.
No family over the line ends with the reflection.
-/

namespace Published3.MotionExtensionTest

open unitInterval OnePoint Topology

/-- Example: the half twist of the points `j + 1` and `j + 2` among `1, …, n` extends to the twists
of the plane about their midpoint, with the points at distance at least `1` from the midpoint at
rest. -/
theorem extendsMotion_halfTwist {n : ℕ} (j : Fin (n - 1)) :
    ExtendsMotion {z : ℂ | 1 ≤ ‖z - (Braid.slot j + 1 / 2)‖} (halfTwistMotion j)
      fun t => discTwistHomeo (Braid.slot j + 1 / 2) (Real.pi * t) := by
  refine ⟨?_, Homeomorph.ext fun z => ?_, fun _ _ ha => DiscTwist.rotate_of_le one_pos _ ha,
    fun t k => discTwistHomeo_halfTwistPoints j t k⟩
  · exact DiscTwist.continuous_rotate_comp (r := fun _ => 1) _ continuous_const (by fun_prop)
      continuous_snd fun _ => one_ne_zero
  · change DiscTwist.rotate _ 1 (Real.pi * ((0 : I) : ℝ)) z = z
    rw [Set.Icc.coe_zero, mul_zero, DiscTwist.rotate_zero]

/-- Non-example: these twists, which turn counterclockwise, do not extend the half twist run
backwards, in which the two points change places clockwise. -/
theorem not_extendsMotion_reverse {n : ℕ} (j : Fin (n - 1)) :
    ¬ ExtendsMotion ∅ ((halfTwistMotion j).comp ⟨σ, continuous_symm⟩)
      fun t => discTwistHomeo (Braid.slot j + 1 / 2) (Real.pi * t) := fun h => by
  have h1 := h.apply_zero ⟨1 / 2, by norm_num, by norm_num⟩ ⟨j, by omega⟩
  change discTwistHomeo _ (Real.pi * (1 / 2)) (Braid.halfTwistPoints j (1 - 0) _) =
    Braid.halfTwistPoints j (1 - 1 / 2) _ at h1
  rw [sub_zero, ← discTwistHomeo_halfTwistPoints j 1,
    ← discTwistHomeo_halfTwistPoints j (1 - 1 / 2)] at h1
  change DiscTwist.rotate _ 1 _ (DiscTwist.rotate _ 1 _ _) = DiscTwist.rotate _ 1 _ _ at h1
  have h2 : Braid.halfTwistPoints j 0 ⟨j, by omega⟩ - (Braid.slot j + 1 / 2) = -(1 / 2) := by
    simp [Braid.halfTwistPoints]
  have h3 : ‖Braid.halfTwistPoints j 0 ⟨j, by omega⟩ - (Braid.slot j + 1 / 2)‖ ≤ 1 / 2 := by
    rw [h2]
    norm_num
  rw [DiscTwist.rotate_rotate, DiscTwist.rotate_of_le_half one_pos _ h3,
    DiscTwist.rotate_of_le_half one_pos _ h3, h2, add_right_inj, Complex.ofReal_add, add_mul,
    Complex.exp_add, mul_one, Complex.exp_pi_mul_I, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at h1
  exact Complex.exp_ne_zero ((Real.pi * (1 / 2) : ℝ) * Complex.I) (by linear_combination h1)

variable {ι X : Type*} [TopologicalSpace X] {A : Set X} {b b' : C(I, TopCat.configurationSpace ι X)}
  {φ φ' : I → X ≃ₜ X}

/-- Property: the family and the starting positions determine the motion. -/
theorem motion_unique (h : ExtendsMotion A b φ) (h' : ExtendsMotion A b' φ) (h0 : b 0 = b' 0) :
    b = b' :=
  ContinuousMap.ext fun t => Subtype.ext <| funext fun k => by
    rw [← h.apply_zero, ← h'.apply_zero, h0]

/-- Property: a moving point never meets a point at rest. -/
theorem notMem_of_notMem (h : ExtendsMotion A b φ) {k : ι} (h0 : (b 0).1 k ∉ A) (t : I) :
    (b t).1 k ∉ A := fun ht => h0 <| by
  have h1 : φ t ((b 0).1 k) = φ t ((b t).1 k) := by rw [h.apply_zero, h.apply_of_mem t _ ht]
  rwa [(φ t).injective h1]

/-- Property: if the points end at their starting places, possibly permuted, the last homeomorphism
preserves the set of these places. -/
theorem end_mem_markedHomeo (h : ExtendsMotion A b φ) (h1 : Set.range (b 1).1 = Set.range (b 0).1) :
    φ 1 ∈ Surface.markedHomeo (Set.range (b 0).1) := by
  change _ '' _ = _
  rw [← Set.range_comp, ← h1]
  exact congrArg Set.range (funext fun k => h.apply_zero 1 k)

/-- Property: on a compact Hausdorff surface the inverses of the homeomorphisms depend continuously
on the time too. -/
theorem continuous_symm [CompactSpace X] [T2Space X] (h : ExtendsMotion A b φ) :
    Continuous fun p : I × X => (φ p.1).symm p.2 := by
  let e : I × X ≃ I × X :=
    { toFun := fun p => (p.1, φ p.1 p.2)
      invFun := fun p => (p.1, (φ p.1).symm p.2)
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have he : Continuous e := continuous_fst.prodMk h.continuous
  exact continuous_snd.comp (he.homeoOfEquivCompactToT2 (f := e)).symm.continuous

/-- Property: on a compact Hausdorff surface the motion determines the mapping class.  If two
families extend the same motion, their last homeomorphisms differ by one which is isotopic to the
identity with the starting places and the points of `A` at rest. -/
theorem end_isotopic [CompactSpace X] [T2Space X] (h : ExtendsMotion A b φ)
    (h' : ExtendsMotion A b φ') :
    Homeomorph.IsotopicThrough (Homeomorph.fixing (A ∪ Set.range (b 0).1)) ((φ 1)⁻¹ * φ' 1) 1 := by
  refine Homeomorph.IsotopicThrough.symm (Homeomorph.isotopicThrough_iff.2
    ⟨⟨fun p => (φ p.1).symm (φ' p.1 p.2), ?_⟩, fun x => ?_, fun x => rfl, fun t => ?_⟩)
  · exact (continuous_symm h).comp (continuous_fst.prodMk h'.continuous)
  · change (φ 0).symm (φ' 0 x) = x
    rw [h.zero, h'.zero]
    rfl
  · refine ⟨(φ t)⁻¹ * φ' t, ?_, fun x => rfl⟩
    rintro x (hx | ⟨k, rfl⟩)
    · change (φ t).symm (φ' t x) = x
      rw [h'.apply_of_mem t x hx, Homeomorph.symm_apply_eq, h.apply_of_mem t x hx]
    · change (φ t).symm (φ' t _) = _
      rw [h'.apply_zero, Homeomorph.symm_apply_eq, h.apply_zero]

/-- Property: a family of homeomorphisms of the plane, continuous together with the inverses,
extends a motion of points of the plane exactly when its extension to the sphere `ℂ ∪ {∞}` extends
the motion of these points of the sphere with `∞` at rest. -/
theorem sphere_iff {b : C(I, TopCat.configurationSpace ι ℂ)}
    {b' : C(I, TopCat.configurationSpace ι (OnePoint ℂ))} (hb : ∀ t k, (b' t).1 k = ((b t).1 k : ℂ))
    {φ : I → ℂ ≃ₜ ℂ} (hφ : Continuous fun p : I × ℂ => (φ p.1).symm p.2) :
    ExtendsMotion {∞} b' (fun t => (φ t).onePointCongr) ↔ ExtendsMotion ∅ b φ := by
  have hc : ∀ t (z : ℂ), (φ t).onePointCongr (z : OnePoint ℂ) = (φ t z : ℂ) := fun _ _ => rfl
  constructor
  · intro h
    refine ⟨?_, Homeomorph.ext fun z => ?_, fun _ _ ha => ha.elim, fun t k => ?_⟩
    · exact isOpenEmbedding_coe.isInducing.continuous_iff.2
        (h.continuous.comp (continuous_fst.prodMk (continuous_coe.comp continuous_snd)))
    · exact coe_injective ((hc 0 z).symm.trans (DFunLike.congr_fun h.zero (z : OnePoint ℂ)))
    · exact coe_injective (by rw [← hc, ← hb, ← hb, h.apply_zero])
  · intro h
    refine ⟨continuous_onePointCongr_family h.continuous hφ, Homeomorph.ext fun x => ?_,
      fun t a ha => ?_, fun t k => ?_⟩
    · induction x using OnePoint.rec with
      | infty => rfl
      | coe z => rw [hc, h.zero]; rfl
    · rw [Set.mem_singleton_iff.1 ha]; rfl
    · rw [hb, hb, hc, h.apply_zero]

/-- Non-example: no family over the line ends with the reflection in `0`, whatever the motion of a
point of the line. -/
theorem not_exists_end_neg (b : C(I, TopCat.configurationSpace (Fin 1) ℝ)) :
    ¬ ∃ φ : I → ℝ ≃ₜ ℝ, ExtendsMotion ∅ b φ ∧ φ 1 = Homeomorph.neg ℝ := by
  rintro ⟨φ, h, h1⟩
  have hc : Continuous fun t : I => φ t 1 - φ t 0 :=
    (h.continuous.comp (by fun_prop : Continuous fun t : I => (t, (1 : ℝ)))).sub
      (h.continuous.comp (by fun_prop : Continuous fun t : I => (t, (0 : ℝ))))
  obtain ⟨t, ht⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 0)
    ⟨1, by rw [h1]; norm_num⟩ ⟨0, by rw [h.zero]; norm_num⟩
  exact one_ne_zero ((φ t).injective (sub_eq_zero.1 ht))

end Published3.MotionExtensionTest
