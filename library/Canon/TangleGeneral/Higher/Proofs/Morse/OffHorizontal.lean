import Canon.Lemmas.Bordism.Higher.StrBox
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred

/-!
# Classes of data ask nothing away from the horizontal points

A critical chart at a point of a marked tangle, in an orthonormal frame, has its differential in
the vertical space and is stationary for the last time, so the point is horizontal.  So a class of
data is good at every value away from the horizontal points, and in particular each step of the
filtration by the index is.

## Main results

* `TangleGeneral.Higher.isGoodOffHorizontal_classCondition`
* `TangleGeneral.Higher.unmarked_newMarking_filtrationCondition`: the tangles without new points
  over a step of the filtration are those of the step.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open scoped Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}

/-- The velocity of a chart of a member along a frame vector is vertical. -/
theorem mem_verticalSpace_of_isFrameChart {K : Fin (k + (n + 1)) → ℕ} {l : ℕ} {V : Type}
    [TopologicalSpace V] (σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) K l)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex l}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
    (hc : IsFrameChart (prependTimesEquiv k (n + 1) '' (simplexMembers σ s).base.union)
      (prependTimesEquiv k (n + 1) (0, y)) f c) (i : Fin (n + 1)) :
    ((0 : Fin 0 → ℝ), coordVector (k := k) (f i)) ∈
      verticalSpace σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s) := by
  let E := prependTimesEquiv k (n + 1)
  let γ : ℝ → Fin (k + (n + 1)) → ℝ := fun t ↦ coordVector (c (t • Pi.single i 1))
  have hd : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
      (φ : (Fin (n + 1) → ℝ) → F), DifferentiableAt ℝ φ 0 →
      HasDerivAt (fun t : ℝ ↦ φ (t • Pi.single i 1)) (fderiv ℝ φ 0 (Pi.single i 1)) 0 :=
    fun φ hφ ↦ by
      have h := hφ.hasFDerivAt.hasLineDerivAt (Pi.single i 1)
      simpa [HasLineDerivAt] using h
  have hγ : HasDerivAt γ (coordVector (f i)) 0 := hasDerivAt_pi.2 fun j ↦ by
    induction j using Fin.addCases with
    | left j =>
      simpa [γ, coordVector_eq_append, hc.fderiv_fst, Pi.single_apply] using
        hd (fun ξ ↦ (c ξ).1 j) ((hc.contDiffAt_fst j).differentiableAt (by simp))
    | right j =>
      simpa [γ, coordVector_eq_append, hc.fderiv_snd, Pi.single_apply, Finset.sum_apply,
        ite_apply] using
        hasDerivAt_pi.1 (hd (fun ξ ↦ (c ξ).2) (hc.contDiffAt_snd.differentiableAt (by simp))) j
  have hγ0 : γ 0 = y := by
    show coordVector (c ((0 : ℝ) • Pi.single i 1)) = y
    rw [zero_smul, hc.apply_zero, coordVector, ContinuousLinearEquiv.symm_apply_apply]
  show (((0 : Fin 0 → ℝ), coordVector (k := k) (f i), (0 : Fin (l + 1) → ℝ)) :
    HigherBord.Ambient 0 (k + (n + 1)) l) ∈ tangentSpace _ _
  refine mem_tangentSpace_of_hasDerivAt
    ((hasDerivAt_const 0 (0 : Fin 0 → ℝ)).prodMk (hγ.prodMk (hasDerivAt_const 0 s.1)))
    (by simp [hγ0, Total.toAmbient]) ?_
  have ht : Tendsto (fun t : ℝ ↦ t • (Pi.single i 1 : Fin (n + 1) → ℝ)) (𝓝 0) (𝓝 0) :=
    (continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _)
  filter_upwards [ht.eventually hc.eventually_mem] with t ht
  obtain ⟨z, hz, hzE⟩ := ht
  obtain ⟨hz0, hzM⟩ := mem_union_stableTuple.1 hz
  obtain ⟨z₁, z₂⟩ := z
  obtain rfl : z₁ = 0 := hz0
  refine ⟨((0 : Fin 0 → ℝ), γ t, s), ?_, rfl⟩
  have hγt : γ t = z₂ := by
    show coordVector (c (t • Pi.single i 1)) = z₂
    rw [← hzE, coordVector, ContinuousLinearEquiv.symm_apply_apply]
  rw [hγt]
  revert hzM
  show _ ∈ fibre σ.M s → _
  intro hzM
  convert hzM using 0
  exact Iff.rfl

/-- **A class of data is good away from the horizontal points.** -/
theorem isGoodOffHorizontal_classCondition (Q : CriticalData (n + 1) → Prop)
    (hQ : IsScaleInvariant Q) :
    IsGoodOffHorizontal π (classCondition k Q hQ) := by
  intro K L z y s hh lab hlab f hf c hc hcrit
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (K.unop i).len) _ :=
    z
  let v : Fin (n + 1) → (Fin 0 → ℝ) × (Fin (k + (n + 1)) → ℝ) :=
    fun i ↦ (0, coordVector (k := k) (f i))
  have hM : ((0 : Fin 0 → ℝ), y, s) ∈ σ.toPBordSimplex.M := by
    have h := (mem_union_stableTuple.1 ((isTangFamily_simplexMembers σ).mem_union hlab)).2
    convert h using 0
    show _ ↔ _ ∈ fibre σ.M s
    exact Iff.rfl
  have hv : ∀ i, v i ∈ verticalSpace σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s) :=
    mem_verticalSpace_of_isFrameChart σ hc
  have hlin : LinearIndependent ℝ v := by
    refine LinearIndependent.of_comp ((LinearMap.snd ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ))) ?_
    refine Fintype.linearIndependent_iff.2 fun a ha j ↦ ?_
    have h0 : weightedDot lab.1.1.2.2.1 (∑ i, a i • coordVector (k := k) (f i))
        (coordVector (f j)) = 0 := by
      rw [show (∑ i, a i • coordVector (k := k) (f i)) = 0 from ha]
      simp [weightedDot]
    simpa [weightedDot_sum_left, hf.weightedDot_eq] using h0
  have hspan : Submodule.span ℝ (range v) =
      verticalSpace σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s) := by
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hv)) ?_
    rw [finrank_span_eq_card hlin, Fintype.card_fin]
    exact (σ.toPBordSimplex.finrank_verticalSpace hM).symm
  refine absurd ⟨hM, fun w hw ↦ ?_⟩ hh
  change w ∈ verticalSpace σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), y, s) at hw
  rw [← hspan] at hw
  have hlast : ∀ i, (v i).2 (Fin.last (k + n)) = 0 := fun i ↦ by
    have h1 := congrFun (hc.fderiv_snd (Pi.single i 1)) (Fin.last n)
    have h2 : fderiv ℝ (fun ξ ↦ (c ξ).2) 0 (Pi.single i 1) (Fin.last n) = 0 := by
      have h := DFunLike.congr_fun hcrit (Pi.single i 1)
      rw [fderiv_pi fun j ↦ differentiableAt_pi.1
        (hc.contDiffAt_snd.differentiableAt (by simp)) j] at h1 ⊢
      exact h
    rw [h2] at h1
    have hidx : Fin.last (k + n) = Fin.natAdd k (Fin.last n) := Fin.ext rfl
    rw [show (v i).2 (Fin.last (k + n)) = (f i).2 (Fin.last n) by
      show coordVector (f i) (Fin.last (k + n)) = _
      rw [hidx, coordVector_eq_append, Fin.append_right]]
    simpa [Pi.single_apply, Finset.sum_apply, ite_apply] using h1.symm
  induction hw using Submodule.span_induction with
  | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hlast i
  | zero => rfl
  | add a b _ _ ha hb => simp [ha, hb]
  | smul a w _ hw => simp [hw]

/-- The tangles without new points over a step of the filtration are those of the step. -/
theorem unmarked_newMarking_filtrationCondition (i : ℕ) :
    (newMarking π (filtrationCondition k n i)).unmarked =
      markedSub (filtrationCondition k n i) π :=
  unmarked_newMarking (isGoodOffHorizontal_classCondition _ _)

end TangleGeneral.Higher
