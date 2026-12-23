import Canon.TangleGeneral.Higher.Proofs.Birth.Restart
import Canon.TangleGeneral.Higher.Proofs.Cap.RoundFrame
import Canon.TangleGeneral.Higher.Proofs.Pairs.Parameters
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Every component of frames has a round start

An injective starting frame is joined among injective ones to one onto the coordinates of the
sphere by a small change, then to one into these coordinates by shrinking the others, and then, by
the Gram–Schmidt process, whose triangular changes with positive diagonals join to the identity,
to an isometry into them.  A path of frames follows such a path of starts by running back along it
first.  So every component of the families of frames with smooth starts has a round start.

## Main results

* `TangleGeneral.Higher.exists_joined_startDir`: paths of frames follow paths of starts.
* `TangleGeneral.Values.exists_isRoundStart_mk_eq`: **every component has a round start.**
-/

open CategoryTheory Opposite Simplicial HigherBord HigherCat Module Set
open scoped unitInterval ContDiff Topology RealInnerProductSpace

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **Paths of frames follow paths of their starts.** -/
theorem exists_joined_startDir (f : CapFrames k n)
    (γ : C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) (h₀ : γ 0 = startDir f)
    (hγ : ∀ u, Function.Injective (γ u)) :
    ∃ g : CapFrames k n, Joined f g ∧ startDir g = γ 1 := by
  let vec : I × I → (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ) := fun p ↦
    f.1 (StartChange.onwardTime p.1 p.2) +
      (horizontalIncl k n).comp (γ (StartChange.backTime p.1 p.2) - startDir f)
  have hon : Continuous fun p : I × I ↦ StartChange.onwardTime p.1 p.2 := by
    refine continuous_projIcc.comp (Continuous.div (by fun_prop) (by fun_prop) fun p ↦ ?_)
    exact ne_of_gt (by linarith [p.1.2.2])
  have hback : Continuous fun p : I × I ↦ StartChange.backTime p.1 p.2 :=
    continuous_projIcc.comp (by fun_prop)
  have hc : Continuous vec := (f.1.continuous.comp hon).add
    (continuous_const.clm_comp ((γ.continuous.comp hback).sub continuous_const))
  have hvec : ∀ u t : I, vec (u, t) = if 2 * (t : ℝ) ≤ u then
      (horizontalIncl k n).comp (γ (StartChange.backTime u t))
      else f.1 (StartChange.onwardTime u t) := fun u t ↦ by
    have hu := u.2
    split_ifs with h
    · have e : StartChange.onwardTime u t = 0 := projIcc_of_le_left _
        (div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith [hu.2]))
      simp [vec, e, ContinuousLinearMap.comp_sub, horizontalIncl_comp_startDir]
    · have e : StartChange.backTime u t = 0 := projIcc_of_le_left _ (by linarith [not_le.1 h])
      simp [vec, e, h₀]
  let P : C(I, C(I, (Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + (n + 1)) → ℝ))) :=
    (⟨vec, hc⟩ : C(I × I, _)).curry
  have hzero : ∀ u, P u 0 = (horizontalIncl k n).comp (γ u) := fun u ↦ by
    show vec (u, 0) = _
    rw [hvec, if_pos (by simpa using u.2.1),
      show StartChange.backTime u 0 = u by simp [StartChange.backTime, projIcc_val]]
  have hspec : ∀ u, (∀ t, Function.Injective (P u t)) ∧
      (∀ v, P u 0 v (Fin.last (k + n)) = 0) ∧ P u 1 = lastFrame k n := fun u ↦ by
    refine ⟨fun t ↦ ?_, fun v ↦ by rw [hzero u]; exact horizontalIncl_last _, ?_⟩
    · show Function.Injective (vec (u, t))
      rw [hvec]
      split_ifs
      · exact fun v w h ↦ hγ _ (funext fun i ↦ by
          simpa [horizontalIncl] using congrFun h i.castSucc)
      · exact f.2.1 _
    · show vec (u, 1) = _
      rw [hvec, if_neg (by simp; linarith [u.2.2]),
        show StartChange.onwardTime u 1 = 1 from projIcc_of_right_le _
          ((one_le_div (by linarith [u.2.2])).2 le_rfl), f.2.2.2]
  let Q : C(I, CapFrames k n) := ⟨fun u ↦ ⟨P u, hspec u⟩, P.continuous.subtype_mk _⟩
  refine ⟨Q 1, ⟨⟨Q, Subtype.ext (ContinuousMap.ext fun t ↦ ?_), rfl⟩⟩, ?_⟩
  · show vec (0, t) = f.1 t
    rw [hvec]
    split_ifs with h
    · have h0 : t = 0 := Subtype.ext (le_antisymm (by simp at h; simp; linarith) t.2.1)
      rw [show StartChange.backTime 0 t = 0 from projIcc_of_le_left _ (by simp [t.2.1]), h₀,
        horizontalIncl_comp_startDir, h0]
    · simp [StartChange.onwardTime]
  · refine ContinuousLinearMap.ext fun v ↦ funext fun i ↦ ?_
    show horizontal k n (P 1 0 v) i = _
    simp [hzero, horizontal, horizontalIncl]

end TangleGeneral.Higher

namespace TangleGeneral.Values

open TangleGeneral.Higher

variable {c m : ℕ}

/-- The injective maps. -/
abbrev injectiveFrames (a b : ℕ) : Set ((Fin a → ℝ) →L[ℝ] (Fin b → ℝ)) :=
  {L | Function.Injective L}

/-- The frames into the coordinates of the sphere. -/
private def radiusFrame (c m : ℕ) : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (c + 1 + m) → ℝ) :=
  ContinuousLinearMap.pi fun j ↦ if h : c ≤ (j : ℕ) then
    ContinuousLinearMap.proj ⟨(j : ℕ) - c, by omega⟩ else 0

/-- The coordinates of the sphere. -/
private def radiusRead (c m : ℕ) : (Fin (c + 1 + m) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
  ContinuousLinearMap.pi fun i ↦ ContinuousLinearMap.proj ⟨c + (i : ℕ), by omega⟩

private theorem radiusRead_radiusFrame (v : Fin (m + 1) → ℝ) :
    radiusRead c m (radiusFrame c m v) = v := by
  funext i
  simp [radiusRead, radiusFrame]

private theorem euclidVectorL_radiusFrame (v : Fin (m + 1) → ℝ) :
    euclidVectorL (c + 1 + m) (radiusFrame c m v) = radiusEmbed c m (WithLp.toLp 2 v) := by
  ext (i | j)
  · exact i.elim0
  rcases lt_or_ge (j : ℕ) c with h | h
  · rw [radiusEmbed_of_lt c m _ j h]
    simp [euclidVectorL, radiusFrame, not_le.2 h]
  · have e : radiusIndex c m ⟨j - c, by omega⟩ = Sum.inr j :=
      congrArg Sum.inr (Fin.ext (show c + ((j : ℕ) - c) = j by omega))
    rw [← e, radiusEmbed_radiusIndex]
    simp [euclidVectorL, radiusFrame, radiusIndex, h]

/-- An injective endomorphism is joined among injective ones to an isometry. -/
private theorem exists_joinedIn_isometry {A : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ)}
    (hA : Function.Injective A) :
    ∃ (C : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ))
      (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))),
      (∀ τ, WithLp.toLp 2 (C τ) = e (WithLp.toLp 2 τ)) ∧
        segment ℝ A C ⊆
          (injectiveFrames (m + 1) (m + 1)) := by
  let v : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) :=
    fun i ↦ WithLp.toLp 2 (A (Pi.single i 1))
  have hfin : finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = Fintype.card (Fin (m + 1)) := by simp
  let A' : (Fin (m + 1) → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
    (WithLp.linearEquiv 2 ℝ (Fin (m + 1) → ℝ)).symm.toLinearMap ∘ₗ A.toLinearMap
  have hv : LinearIndependent ℝ v := by
    have h := (Pi.basisFun ℝ (Fin (m + 1))).linearIndependent.map' A'
      (LinearMap.ker_eq_bot.2 fun x y h ↦ hA ((WithLp.linearEquiv 2 ℝ _).symm.injective h))
    have e : v = A' ∘ Pi.basisFun ℝ (Fin (m + 1)) := funext fun i ↦ by simp [v, A']
    rw [e]
    exact h
  let b := InnerProductSpace.gramSchmidtOrthonormalBasis hfin v
  have hdiag : ∀ i, 0 < ⟪b i, v i⟫ := fun i ↦ by
    have hne := InnerProductSpace.gramSchmidt_ne_zero (𝕜 := ℝ) i hv
    have hnn : InnerProductSpace.gramSchmidtNormed ℝ v i ≠ 0 := by
      simp [InnerProductSpace.gramSchmidtNormed, hne]
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_apply hfin hnn,
      InnerProductSpace.gramSchmidtNormed, inner_smul_left,
      InnerProductSpace.gramSchmidt_def'' ℝ v i, inner_add_right, inner_sum,
      Finset.sum_eq_zero fun j hj ↦ ?_, add_zero]
    · simpa [real_inner_self_eq_norm_sq] using
        mul_pos (inv_pos.2 (norm_pos_iff.2 hne)) (pow_pos (norm_pos_iff.2 hne) 2)
    · rw [inner_smul_right, InnerProductSpace.gramSchmidt_orthogonal ℝ v (Finset.mem_Iio.1 hj).ne',
        mul_zero]
  let e := b.repr.symm
  let C : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ) :=
    ((EuclideanSpace.equiv (Fin (m + 1)) ℝ).toContinuousLinearMap.comp
      (e.toContinuousLinearEquiv.toContinuousLinearMap)).comp
        (EuclideanSpace.equiv (Fin (m + 1)) ℝ).symm.toContinuousLinearMap
  refine ⟨C, e, fun τ ↦ rfl, ?_⟩
  rintro L ⟨s, t, hs, ht, hst, rfl⟩
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ by_contra fun hne ↦ ?_
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hne
  obtain ⟨i, hi, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun a ↦ x a ≠ 0) id
    ⟨j, Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩⟩
  have hsum : ∀ M : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (m + 1) → ℝ),
      ⟪b i, WithLp.toLp 2 (M x)⟫ = ∑ a, x a * ⟪b i, WithLp.toLp 2 (M (Pi.single a 1))⟫ :=
    fun M ↦ by
      conv_lhs => rw [pi_eq_sum_univ' x]
      simp [map_sum, inner_sum, inner_smul_right]
  have h := congrArg (fun y ↦ ⟪b i, (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (m + 1)))⟫) hx
  simp only [hsum, add_apply, smul_apply, WithLp.toLp_add, WithLp.toLp_smul, inner_add_right,
    inner_smul_right, WithLp.toLp_zero, inner_zero_right] at h
  have hC : ∀ a, WithLp.toLp 2 (C (Pi.single a 1)) = b a := fun a ↦ by
    exact b.repr_symm_single a
  have hxi := (Finset.mem_filter.1 hi).2
  have hzero : ∀ a, a ≠ i → x a * ⟪b i, v a⟫ = 0 := fun a ha ↦ by
    by_cases hx0 : x a = 0
    · simp [hx0]
    have hlt : a < i := lt_of_le_of_ne (hmax a (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx0⟩)) ha
    rw [InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hfin v hlt, mul_zero]
  simp only [hC] at h
  rw [Finset.sum_eq_single i (fun a _ ha ↦ hzero a ha) (by simp),
    Finset.sum_eq_single i (fun a _ ha ↦ by rw [b.inner_eq_zero ha.symm, mul_zero]) (by simp),
    b.inner_eq_one i] at h
  have hpos : 0 < s * ⟪b i, v i⟫ + t := by
    rcases hs.eq_or_lt with hs' | hs'
    · rw [← hs', zero_mul, zero_add]
      linarith
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' (hdiag i)) ht
  exact hxi ((mul_eq_zero.1 (show x i * (s * ⟪b i, v i⟫ + t) = 0 by linear_combination h)
    ).resolve_right hpos.ne')

/-- **An injective starting frame is joined among injective ones to a round one.** -/
theorem exists_joinedIn_round {L : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (c + 1 + m) → ℝ)}
    (hL : Function.Injective L) :
    ∃ (R : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (c + 1 + m) → ℝ))
      (e : EuclideanSpace ℝ (Fin (m + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1))),
      (∀ τ, euclidVectorL (c + 1 + m) (R τ) = radiusEmbed c m (e (WithLp.toLp 2 τ))) ∧
        JoinedIn (injectiveFrames (m + 1) (c + 1 + m))
          L R := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 ContinuousLinearMap.isOpen_injective L hL
  let T : Module.End ℝ (Fin (m + 1) → ℝ) := ((radiusRead c m).comp L).toLinearMap
  obtain ⟨s, ⟨hs₀, hs₁⟩, hs⟩ :=
    ((Set.Ioo_infinite (show 0 < ε / (‖radiusFrame c m‖ + 1) by positivity)).sdiff
      (T.finite_hasEigenvalue.preimage neg_injective.injOn)).nonempty
  let L₁ := L + s • radiusFrame c m
  have h₁ : segment ℝ L L₁ ⊆
      (injectiveFrames (m + 1) (c + 1 + m)) := by
    refine ((convex_ball L ε).segment_subset (Metric.mem_ball_self hε) ?_).trans hball
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg hs₀.le]
    have := (lt_div_iff₀ (by positivity)).1 hs₁
    nlinarith [norm_nonneg (radiusFrame c m)]
  have hA : Function.Injective ((radiusRead c m).comp L₁) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ by_contra fun hne ↦ hs ?_
    show T.HasEigenvalue (-s)
    refine Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 ?_, hne⟩
    simp [L₁, radiusRead_radiusFrame] at hv
    show radiusRead c m (L v) = -s • v
    rw [neg_smul]
    exact eq_neg_of_add_eq_zero_left hv
  obtain ⟨C, e, hC, hseg⟩ := exists_joinedIn_isometry hA
  refine ⟨(radiusFrame c m).comp C, e, fun τ ↦ ?_, ((JoinedIn.of_segment_subset h₁).trans
    (JoinedIn.of_segment_subset (y := (radiusFrame c m).comp ((radiusRead c m).comp L₁)) ?_)).trans
      (JoinedIn.of_segment_subset ?_)⟩
  · rw [ContinuousLinearMap.comp_apply, euclidVectorL_radiusFrame, hC]
  · rintro M ⟨a, b, -, -, hab, rfl⟩ v w h
    refine hA (Eq.trans ?_ ((congrArg (radiusRead c m) h).trans ?_))
    all_goals simp [radiusRead_radiusFrame, ← add_smul, hab]
  · rintro M ⟨a, b, ha, hb, hab, rfl⟩ v w h
    refine hseg ⟨a, b, ha, hb, hab, rfl⟩ (Eq.trans ?_ ((congrArg (radiusRead c m) h).trans ?_))
    all_goals simp [radiusRead_radiusFrame]

/-- **Every component of the families of frames has a round start.** -/
theorem exists_isRoundStart_mk_eq (t : (smoothFrameSet (c + 1) m : SSet.{0}) _⦋0⦌) :
    ∃ t₀ : (smoothFrameSet (c + 1) m : SSet.{0}) _⦋0⦌, SSet.π₀.mk t₀ = SSet.π₀.mk t ∧
      ∃ e, IsRoundStart (smoothPoint t₀ ⟨Pi.single 0 1, by simp⟩) e := by
  let f : CapFrames (c + 1) m := smoothPoint t ⟨Pi.single 0 1, by simp⟩
  obtain ⟨R, e, hR, hjoin⟩ := exists_joinedIn_round (c := c) (injective_startDir f)
  obtain ⟨g, hg, hgR⟩ := Higher.exists_joined_startDir f hjoin.somePath.toContinuousMap
    hjoin.somePath.source hjoin.somePath_mem
  let t₀ : (smoothFrameSet (c + 1) m : SSet.{0}) _⦋0⦌ :=
    ⟨(ContinuousMap.const (ExtSimplex 0) g : C(ExtSimplex 0, CapFrames (c + 1) m)),
      ⟨fun _ ↦ startDir g, contDiff_const, fun _ ↦ rfl⟩⟩
  refine ⟨t₀, isWeakEquivalence_smoothFrameSet_ι.bijective_mapπ₀.1 ?_, e, fun τ ↦ ?_⟩
  · rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine (π₀_mk_vertex_eq_of_joined hg).symm.trans (congrArg SSet.π₀.mk
      (ContinuousMap.ext fun s ↦ ?_))
    exact congrArg (smoothPoint t) (Subsingleton.elim _ _)
  · show euclidVectorL (c + 1 + m) (startDir g τ) = _
    rw [hgR]
    exact (congrArg (fun L : (Fin (m + 1) → ℝ) →L[ℝ] (Fin (c + 1 + m) → ℝ) ↦
      euclidVectorL (c + 1 + m) (L τ)) hjoin.somePath.target).trans (hR τ)

end TangleGeneral.Values

end
