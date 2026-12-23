import Canon.Lemmas.TopManifold.Boundary
import Canon.Published2.OpenCollar.Basic
import Canon.Topology.DeformationRetract

/-!
# Tests for external open collars

The closed unit ball with an external open collar is the open ball of radius two. The collar of a
manifold without boundary is empty. The manifold `M` and its collar `∂M × [0, 1)` cover the new
space, meet only in the boundary of `M` and give it its topology, so that the space is the union of
the two glued along `∂M`. It deformation retracts onto `M`, and the homotopy equivalence with `M`
is the projection, with the inclusion as inverse.
-/

namespace Published2.OpenCollarTests

open OpenCollar TopManifold Metric Set Topology

variable {n : ℕ} [NeZero n] {M : Type*} [TopologicalSpace M]

/-- The closed unit ball with an external open collar is homeomorphic to the open ball of radius
two, by `(x, t) ↦ (1 + t) x`. -/
theorem exists_homeomorph_ball :
    ∃ e : withOpenCollar n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) ≃ₜ
        ball (0 : EuclideanSpace ℝ (Fin n)) 2,
      ∀ p, (e p : EuclideanSpace ℝ (Fin n)) = (1 + p.1.2) • (p.1.1 : EuclideanSpace ℝ (Fin n)) := by
  have hpos (y : EuclideanSpace ℝ (Fin n)) : 0 < max 1 ‖y‖ := lt_max_of_lt_left one_pos
  have key (p : withOpenCollar n (closedBall (0 : EuclideanSpace ℝ (Fin n)) 1)) :
      0 ≤ p.1.2 ∧ p.1.2 < 1 ∧
        max 1 ‖(1 + p.1.2) • (p.1.1 : EuclideanSpace ℝ (Fin n))‖ = 1 + p.1.2 := by
    rcases p.2 with h | h
    · rw [show p.1.2 = 0 from h, add_zero, one_smul]
      exact ⟨le_rfl, one_pos, max_eq_left (mem_closedBall_zero_iff.1 p.1.1.2)⟩
    · refine ⟨h.2.1, h.2.2, ?_⟩
      rw [norm_smul, boundary_closedBall.le h.1, mul_one,
        Real.norm_of_nonneg (add_nonneg zero_le_one h.2.1)]
      exact max_eq_right (le_add_of_nonneg_right h.2.1)
  refine ⟨{
    toFun p := ⟨(1 + p.1.2) • (p.1.1 : EuclideanSpace ℝ (Fin n)), mem_ball_zero_iff.2 ?_⟩
    invFun y := ⟨(⟨(max 1 ‖y.1‖)⁻¹ • y.1, mem_closedBall_zero_iff.2 ?_⟩, max 1 ‖y.1‖ - 1), ?_⟩
    left_inv p := Subtype.ext (Prod.ext (Subtype.ext ?_) ?_)
    right_inv y := Subtype.ext ?_
    continuous_toFun := by fun_prop
    continuous_invFun := ?_ }, fun p => rfl⟩
  · linarith [key p, le_max_right 1 ‖(1 + p.1.2) • (p.1.1 : EuclideanSpace ℝ (Fin n))‖]
  · rw [norm_smul, norm_inv, Real.norm_of_nonneg (hpos _).le]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (hpos _).le
  · rcases le_or_gt ‖y.1‖ 1 with h | h
    · exact Or.inl (by simp [max_eq_left h])
    · refine Or.inr ⟨boundary_closedBall.ge ?_, ?_⟩
      · change ‖(max 1 ‖y.1‖)⁻¹ • y.1‖ = 1
        rw [max_eq_right h.le, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ (one_pos.trans h).ne']
      · change max 1 ‖y.1‖ - 1 ∈ Ico 0 1
        rw [max_eq_right h.le]
        constructor <;> linarith [mem_ball_zero_iff.1 y.2]
  · change (max 1 ‖(1 + p.1.2) • p.1.1.1‖)⁻¹ • (1 + p.1.2) • p.1.1.1 = p.1.1.1
    rw [(key p).2.2, inv_smul_smul₀ (by linarith [key p])]
  · change max 1 ‖(1 + p.1.2) • p.1.1.1‖ - 1 = p.1.2
    rw [(key p).2.2, add_sub_cancel_left]
  · change (1 + (max 1 ‖y.1‖ - 1)) • (max 1 ‖y.1‖)⁻¹ • y.1 = y.1
    rw [add_sub_cancel, smul_inv_smul₀ (hpos _).ne']
  · have hc : Continuous fun y : ball (0 : EuclideanSpace ℝ (Fin n)) 2 => max 1 ‖y.1‖ := by
      fun_prop
    exact ((((hc.inv₀ fun y => (hpos _).ne').smul continuous_subtype_val).subtype_mk _).prodMk
      (hc.sub continuous_const)).subtype_mk _

/-- The collar of a manifold without boundary is empty. -/
theorem withOpenCollar_of_boundary_eq_empty (h : boundary n M = ∅) :
    withOpenCollar n M = {p | p.2 = 0} := by
  simp [withOpenCollar, h]

/-- The projection on `M` and its homotopy inverse, the inclusion of `M`. -/
theorem homotopyEquiv_apply (p : withOpenCollar n M) (x : M) :
    homotopyEquiv n M p = p.1.1 ∧ ((homotopyEquiv n M).symm x).1 = (x, 0) :=
  ⟨rfl, rfl⟩

/-- The manifold `M` is a closed subspace of `M` with an external open collar. -/
theorem isClosedEmbedding_inclusion : IsClosedEmbedding (homotopyEquiv n M).symm := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (homotopyEquiv n M).symm.continuous
    (Function.LeftInverse.injective (g := homotopyEquiv n M) fun _ => rfl) fun C hC => ?_
  convert (hC.preimage (homotopyEquiv n M).continuous).inter
    (isClosed_singleton (x := (0 : ℝ)).preimage (continuous_snd.comp continuous_subtype_val))
    using 1
  ext p
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨hx, rfl⟩
  · rintro ⟨hx, h0⟩
    exact ⟨p.1.1, hx, Subtype.ext (Prod.ext rfl (Eq.symm h0))⟩

/-- The manifold `M` with an external open collar deformation retracts onto `M`. -/
theorem isDeformationRetract_range : IsDeformationRetract (range (homotopyEquiv n M).symm) := by
  refine ⟨(homotopyEquiv n M).symm.toFun.comp (homotopyEquiv n M).toFun, fun p => ⟨p.1.1, rfl⟩, ⟨{
    toFun p := ⟨(p.2.1.1, (1 - p.1) * p.2.1.2), p.2.2.elim
      (fun h => Or.inl (mul_eq_zero_of_right _ h))
      fun h => Or.inr ⟨h.1, mul_nonneg (sub_nonneg.2 p.1.2.2) h.2.1,
        (mul_le_of_le_one_left h.2.1 (sub_le_self 1 p.1.2.1)).trans_lt h.2.2⟩⟩
    continuous_toFun := by fun_prop
    map_zero_left p := by simp
    map_one_left p := Subtype.ext (Prod.ext rfl (by simp; rfl))
    prop' s := ?_ }⟩⟩
  rintro _ ⟨x, rfl⟩
  exact Subtype.ext (Prod.ext rfl (mul_zero _))

/-- **Gluing.** If the boundary of `M` is closed, a subset of `M` with an external open collar is
closed as soon as its parts in `M` and in the collar `∂M × [0, 1)` are. -/
theorem isClosed_iff (hM : IsClosed (boundary n M)) (A : Set (withOpenCollar n M)) :
    IsClosed A ↔ IsClosed {x : M | (homotopyEquiv n M).symm x ∈ A} ∧
      IsClosed {p : boundary n M × Ico (0 : ℝ) 1 |
        (⟨(p.1, p.2), Or.inr ⟨p.1.2, p.2.2⟩⟩ : withOpenCollar n M) ∈ A} := by
  have hc : IsClosedEmbedding fun p : boundary n M × Ico (0 : ℝ) 1 =>
      (⟨(p.1, p.2), Or.inr ⟨p.1.2, p.2.2⟩⟩ : withOpenCollar n M) := by
    refine ⟨IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
      (IsEmbedding.subtypeVal.prodMap IsEmbedding.subtypeVal), ?_⟩
    convert hM.preimage (continuous_fst.comp continuous_subtype_val :
      Continuous fun p : withOpenCollar n M => p.1.1) using 1
    ext p
    constructor
    · rintro ⟨q, rfl⟩
      exact q.1.2
    · intro hp
      exact ⟨(⟨p.1.1, hp⟩, ⟨p.1.2, p.2.elim (fun h => by rw [h]; simp) fun h => h.2⟩), rfl⟩
  refine ⟨fun hA => ⟨hA.preimage (homotopyEquiv n M).symm.continuous,
    hA.preimage hc.continuous⟩, fun ⟨h₁, h₂⟩ => ?_⟩
  convert (isClosedEmbedding_inclusion.isClosedMap _ h₁).union (hc.isClosedMap _ h₂) using 1
  ext p
  constructor
  · intro hp
    rcases p.2 with h | h
    · have : (homotopyEquiv n M).symm p.1.1 = p := Subtype.ext (Prod.ext rfl (Eq.symm h))
      exact Or.inl ⟨p.1.1, (congrArg (· ∈ A) this).mpr hp, this⟩
    · exact Or.inr ⟨(⟨p.1.1, h.1⟩, ⟨p.1.2, h.2⟩), hp, rfl⟩
  · rintro (⟨x, hx, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hx
    · exact hq

end Published2.OpenCollarTests
