import Canon.CobordismGeneral.FramedFunctions.Proofs.Straight.FrameChange
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked
import Canon.TangleGeneral.Higher.Proofs.Models.Forget

/-!
# The first step does not see the marks

At a critical point of index zero the Hessian is positive definite, which does not depend on the
frame in which it is read, and no covector enters.  So whether a family of marked tangles lies in
the first step of the filtration by the index depends only on the tangles without their marks.

## Main results

* `TangleGeneral.Higher.isMorse_zero_iff`: index zero is a positive definite Hessian.
* `TangleGeneral.Higher.hasFrameData_filtration_one_congr`: any two marks give the same condition.
* `TangleGeneral.Higher.mem_markedSub_one_congr`: the first step sees only the tangles.
-/

open CategoryTheory Opposite Canon.Bordism CobordismGeneral HigherBord HigherTangle
open CobordismGeneral.FramedFunctions (CoordEnd mixFrame)
open TangleGeneral.Continuous (markedTangles markedSub markProj simplexMembers forgetValue
  label_simplexMembers_of_mem label_simplexMembers_of_notMem)
open TangleGeneral.Labels (LabelledSimplex pathStart)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ}

/-- **A critical point has index zero exactly when its Hessian is positive definite.** -/
theorem isMorse_zero_iff (J : CriticalData (n + 1)) (h₀ : ∀ w, J.hessian 0 w = 0)
    (h₁ : ∀ u, J.hessian u 0 = 0) : J.IsMorse 0 ↔ ∀ u, u ≠ 0 → 0 < J.hessian u u := by
  refine ⟨fun ⟨_, P, hP, hpos, _⟩ u hu ↦ hpos u ?_ hu, fun h ↦ ⟨Nat.zero_le _, 0,
    ⟨fun _ ↦ rfl, fun u v ↦ by simp, by simp, fun u w ↦ by simp [h₀, h₁],
      fun u hu ↦ absurd (by simp) hu⟩, fun u _ hu ↦ h u hu, linearIndependent_empty_type⟩⟩
  have := Submodule.finrank_eq_zero.1 hP.finrank_range
  exact (Submodule.eq_bot_iff _).1 this _ ⟨u, rfl⟩

/-- The Hessian of a chart vanishes at zero on either side. -/
theorem hessian_criticalData_zero {L : Type} (c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1))
    (a : L) (v : Fin (n + 1) → ℝ) :
    (criticalData c a).hessian 0 v = 0 ∧ (criticalData c a).hessian v 0 = 0 := by
  simp [criticalData]

/-- Positions of combinations are the combinations of the positions. -/
theorem sum_smul_framePoint (c : Fin (n + 1) → ℝ)
    (u : Fin (n + 1) → Fin (k + (n + 1)) → ℝ) :
    ∑ j, c j • framePoint k n (0, u j) = framePoint k n (0, ∑ j, c j • u j) := by
  rw [show ((0 : Fin 0 → ℝ), ∑ j, c j • u j) = ∑ j, c j • ((0 : Fin 0 → ℝ), u j) from
    Prod.ext (Subsingleton.elim _ _) (by simp [Prod.snd_sum]), map_sum]
  simp only [map_smul]

/-- **In any two marks the same points have allowed data of the first step.** -/
theorem hasFrameData_filtration_one_congr {U : Set (Canon.Bordism.Ambient (k + (n + 1)))}
    {e : Canon.Bordism.Ambient (k + (n + 1))} {w w' : Mark k n}
    (h : HasFrameData (CriticalData.IsInFiltration 1) U e w) :
    HasFrameData (CriticalData.IsInFiltration 1) U e w' := by
  intro f' hf' c hc hcrit
  have hli : LinearIndependent ℝ fun i ↦ coordVector (k := k) (f' i) := by
    refine LinearIndependent.of_comp ((framePoint k n).toLinearMap.comp
      (LinearMap.inr ℝ (Fin 0 → ℝ) (Fin (k + (n + 1)) → ℝ))) ?_
    convert hf'.linearIndependent using 1
    exact funext fun i ↦ framePoint_coordVector (hf'.eq_zero i)
  obtain ⟨f, hf, -, hfW⟩ := exists_isOrthoFrame w.2.1
    (W := Submodule.span ℝ (Set.range fun i ↦ coordVector (k := k) (f' i)))
    (by rw [finrank_span_eq_card hli, Fintype.card_fin])
  choose a ha using fun i ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (hfW i)
  let M : CoordEnd n := ∑ i, (ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin (n + 1) ↦ ℝ) i).smulRight (a i)
  have hM : ∀ i, M (Pi.single i 1) = a i := fun i ↦ by
    simp [M, Pi.single_apply]
  have hmix : mixFrame f' M = f := funext fun i ↦ by
    simp only [mixFrame, hM]
    rw [← framePoint_coordVector (hf.eq_zero i), ← ha i, ← sum_smul_framePoint]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [framePoint_coordVector (hf'.eq_zero j)]
  have hinj : Function.Injective M := by
    refine (injective_iff_map_eq_zero _).2 fun v hv ↦ funext ?_
    refine Fintype.linearIndependent_iff.1 hf.linearIndependent v ?_
    rw [← hmix, FramedFunctions.sum_smul_mixFrame, hv]
    simp
  obtain ⟨hd, hdata⟩ := FramedFunctions.criticalData_comp_linear hc.contDiffAt_snd M
    (readLabels w f)
  have h' := h f hf (fun ξ ↦ c (M ξ)) (hmix ▸ hc.comp_linear M) (by rw [hd, hcrit]; simp)
  rw [hdata] at h'
  rw [CriticalData.isInFiltration_succ] at h' ⊢
  refine Or.inl ⟨0, le_rfl, (isMorse_zero_iff _ (fun v ↦ (hessian_criticalData_zero c _ v).1)
    fun v ↦ (hessian_criticalData_zero c _ v).2).2 fun v hv ↦ ?_⟩
  obtain ⟨v, rfl⟩ := (LinearMap.injective_iff_surjective (f := M.toLinearMap)).1 hinj v
  rcases h' with ⟨i, hi, hJ⟩ | ⟨i, hi, -⟩
  · obtain rfl : i = 0 := Nat.le_zero.1 hi
    have := (isMorse_zero_iff _
      (fun u ↦ by simpa [CriticalData.comap] using (hessian_criticalData_zero c
        (readLabels w f) (M u)).1)
      fun u ↦ by simpa [CriticalData.comap] using (hessian_criticalData_zero c
        (readLabels w f) (M u)).2).1 hJ v fun e ↦ hv (by simp [e])
    exact this
  · exact absurd hi (Nat.not_lt_zero i)

variable {X : Type} [TopologicalSpace X] {π : C(X, Continuous.Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- **The first step sees only the tangles.** -/
theorem mem_markedSub_one_congr {z z' : ((markedTangles π (Mark k n)).obj d).obj L}
    (h : ((forgetValue π (Mark k n)).app d).app L z =
      ((forgetValue π (Mark k n)).app d).app L z')
    (hz : (markedSub (filtrationCondition k n 1) π).Mem z) :
    (markedSub (filtrationCondition k n 1) π).Mem z' := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z
  let σ' : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z'
  have hP : σ.toPBordSimplex = σ'.toPBordSimplex :=
    congrArg (fun q : ((Labels.Labelled (r := 0) (pathStart π)).obj d).obj L ↦
      (q : LabelledSimplex (r := 0) (pathStart π) (fun i ↦ (d.unop i).len)
        L.unop.len).toPBordSimplex) h
  intro s e v hv
  have hU : (simplexMembers σ s).base.union = (simplexMembers σ' s).base.union := by
    show ((Continuous.stableTuple σ.toPBordSimplex).toFamily.member s).union =
      ((Continuous.stableTuple σ'.toPBordSimplex).toFamily.member s).union
    rw [hP]
  have he : e ∈ (simplexMembers σ' s).base.union :=
    by_contra fun he ↦ Option.some_ne_none v
      (hv.symm.trans (label_simplexMembers_of_notMem σ' he))
  have he' : e ∈ (simplexMembers σ s).base.union := hU ▸ he
  have := hz s e _ (label_simplexMembers_of_mem σ he')
  rw [hU] at this
  exact hasFrameData_filtration_one_congr this

end TangleGeneral.Higher
