import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Strands
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The strands of a curve diagram and of a union of two diagrams

The curves of a diagram, each read on the unit interval, are strands; so are those of two diagrams
with transverse union. Hence the state sum is invariant under homotopy and multiplicative on
transverse unions.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable (D : CurveDiagram S)

lemma Icc_subset_paramDomain (i : Fin D.numCurves) : Icc (0 : ℝ) 1 ⊆ paramDomain (D.isArc i) := by
  cases D.isArc i <;> simp [paramDomain]

/-- On the unit interval the velocity of any curve is its one-sided velocity there. -/
lemma curveVelocityWithin_true (i : Fin D.numCurves) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    curveVelocityWithin S true (D.curve i) t =
      curveVelocityWithin S (D.isArc i) (D.curve i) t := by
  rcases hi : D.isArc i with _ | _
  · have hd := (D.isTransverse.contMDiffOn i t (D.Icc_subset_paramDomain i
        ht)).mdifferentiableWithinAt
      (by simp)
    rw [hi] at hd
    exact DFunLike.congr_fun (mfderivWithin_subset (subset_univ (Icc (0 : ℝ) 1))
      (uniqueDiffOn_Icc zero_lt_one t ht).uniqueMDiffWithinAt hd) (1 : ℝ)
  · rfl

/-- The velocity of a loop has period one. -/
lemma curveVelocityWithin_add_int {i : Fin D.numCurves} (hi : D.isArc i = false) (t : ℝ) (k : ℤ) :
    curveVelocityWithin S false (D.curve i) (t + k) =
      curveVelocityWithin S false (D.curve i) t := by
  set c := D.curve i with hc
  have hd : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) c (t + k) := by
    have := (D.isTransverse.contMDiffOn i (t + k) (by simp
        [hi, paramDomain])).mdifferentiableWithinAt
      (by simp)
    rw [hi] at this
    exact mdifferentiableWithinAt_univ.1 this
  have hs : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ => u + k) t (ContinuousLinearMap.id ℝ ℝ) :=
    hasMFDerivAt_iff_hasFDerivAt.2 ((hasFDerivAt_id t).add_const (k : ℝ))
  have he : c ∘ (fun u : ℝ => u + k) = c := funext fun u => by
    simpa using (D.isTransverse.periodic hi).int_mul k u
  have h := (hd.hasMFDerivAt.comp t hs).mfderiv
  rw [he] at h
  simp only [curveVelocityWithin, paramDomain, Bool.cond_false, mfderivWithin_univ]
  rw [h]
  rfl

lemma isRegularPath (i : Fin D.numCurves) : IsRegularPath S (D.curve i) :=
  ⟨(D.isTransverse.contMDiffOn i).mono (D.Icc_subset_paramDomain i), fun t ht => by
    rw [D.curveVelocityWithin_true i ht]
    exact D.isTransverse.2.2.1 i t (D.Icc_subset_paramDomain i ht)⟩

/-- The curves of a diagram as strands. -/
def toStrands : Strands S (Fin D.numCurves) where
  isArc := D.isArc
  curve := D.curve
  isRegularPath := D.isRegularPath
  mem_marked_iff i t ht := D.isTransverse.mem_marked_iff (D.Icc_subset_paramDomain i ht)
  isSeparatedAt x hx i j s hs t ht r hsx htx hv := by
    rw [D.curveVelocityWithin_true i hs, D.curveVelocityWithin_true j ht] at hv
    have hs' := (mem_innerDomain_or_eq_endParam (D.Icc_subset_paramDomain i hs)).resolve_right
      fun ⟨hi, b, hb⟩ => hx (hsx ▸ hb ▸ D.isTransverse.end_mem_marked hi b)
    have ht' := (mem_innerDomain_or_eq_endParam (D.Icc_subset_paramDomain j ht)).resolve_right
      fun ⟨hj, b, hb⟩ => hx (htx ▸ hb ▸ D.isTransverse.end_mem_marked hj b)
    by_cases hne : i = j ∧ ∃ k : ℤ, t = s + k
    · obtain ⟨rfl, k, rfl⟩ := hne
      refine ⟨rfl, ?_⟩
      have hv0 : curveVelocityWithin S (D.isArc i) (D.curve i) s ≠ 0 :=
        D.isTransverse.2.2.1 i s (D.Icc_subset_paramDomain i hs)
      have he : curveVelocityWithin S (D.isArc i) (D.curve i) (s + k) =
          curveVelocityWithin S (D.isArc i) (D.curve i) s := by
        rcases hi : D.isArc i with _ | _
        · exact D.curveVelocityWithin_add_int hi s k
        · rw [hi] at hs' ht'
          have h0 : k = 0 := by
            have h1 : (k : ℝ) < 1 := by linarith [ht'.2, hs'.1]
            have h2 : (-1 : ℝ) < k := by linarith [ht'.1, hs'.2]
            have : k < 1 ∧ -1 < k := ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
            omega
          simp [h0]
      rw [he] at hv
      have : r = 1 := smul_left_injective ℝ hv0 (hv.symm.trans (one_smul ℝ _).symm)
      linarith
    · have hli := D.isTransverse.2.2.2.2.2.1 i j s hs' t ht' (hsx.trans htx.symm) hne
      refine absurd ((LinearIndependent.pair_iff.1 hli) 1 (-r) ?_).1 one_ne_zero
      rw [one_smul, hv, neg_smul, add_neg_cancel]
  end_unique i j a b r hi hj he hr hv := by
    by_contra hne
    exact D.isTransverse.2.2.2.2.2.2.2 i j hi hj a b he hne r hr hv

@[simp] lemma toStrands_curve : D.toStrands.curve = D.curve := rfl

@[simp] lemma toStrands_isArc : D.toStrands.isArc = D.isArc := rfl

lemma image_toStrands : D.toStrands.image = D.image := by
  refine iUnion_congr fun i => ?_
  rcases hi : D.isArc i with _ | _
  · have hp := D.isTransverse.periodic hi
    show D.curve i '' Icc 0 1 = D.curve i '' paramDomain (D.isArc i)
    simpa [hi, paramDomain] using hp.image_Icc one_pos 0
  · show D.curve i '' Icc 0 1 = D.curve i '' paramDomain (D.isArc i)
    simp [hi, paramDomain]

lemma exists_mem_directions (i : Fin D.numCurves) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {r : ℝ}
    (hr : r ≠ 0) (h : D.isArc i = true → (t = 0 → 0 < r) ∧ (t = 1 → r < 0)) :
    r • curveVelocityWithin S true (D.curve i) t ∈ D.directions (D.curve i t) :=
  ⟨i, t, D.Icc_subset_paramDomain i ht, rfl, r, hr, h, by rw [D.curveVelocityWithin_true i ht]⟩

lemma endVelocity_mem_directions {i : Fin D.numCurves} (hi : D.isArc i = true) (b : Bool) {r : ℝ}
    (hr : 0 < r) :
    r • endVelocity S (D.curve i) b ∈ D.directions (D.curve i (endParam b)) := by
  rw [endVelocity, smul_smul]
  refine D.exists_mem_directions i (endParam_mem_paramDomain b) ?_ fun _ => ?_
  · cases b <;> simp [hr.ne']
  · cases b <;> simp [endParam, hr]

variable {D} {D₁ D₂ : CurveDiagram S}

/-- The curves of two diagrams with disjoint directions as strands. -/
def sumStrands (D₁ D₂ : CurveDiagram S) (h : ∀ x, Disjoint (D₁.directions x) (D₂.directions x)) :
    Strands S (Fin D₁.numCurves ⊕ Fin D₂.numCurves) where
  isArc := Sum.elim D₁.isArc D₂.isArc
  curve := Sum.elim D₁.curve D₂.curve
  isRegularPath := Sum.rec D₁.isRegularPath D₂.isRegularPath
  mem_marked_iff := Sum.rec D₁.toStrands.mem_marked_iff D₂.toStrands.mem_marked_iff
  isSeparatedAt x hx := by
    have key : ∀ (A B : CurveDiagram S), Disjoint (A.directions x) (B.directions x) → ∀ i j,
        ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, A.curve i s = x → B.curve j t = x →
        curveVelocityWithin S true (A.curve i) s ≠ r • curveVelocityWithin S true
          (B.curve j) t := by
      intro A B hd i j s hs t ht r hsx htx hv
      have end_absurd : ∀ (C : CurveDiagram S) k u, C.curve k u = x →
          C.isArc k = true → u ≠ 0 ∧ u ≠ 1 := by
        intro C k u hux hk
        constructor <;> intro e
        · exact hx (hux ▸ e ▸ C.isTransverse.end_mem_marked hk false)
        · exact hx (hux ▸ e ▸ C.isTransverse.end_mem_marked hk true)
      have hr : r ≠ 0 := by
        rintro rfl; exact (A.isRegularPath i).velocity_ne_zero s hs (by rw [hv, zero_smul])
      refine hd.notMem_of_mem_left ?_ (htx ▸ B.exists_mem_directions j ht hr fun hk =>
        ⟨fun e => absurd e (end_absurd B j t htx hk).1, fun e =>
          absurd e (end_absurd B j t htx hk).2⟩)
      rw [← hv, ← one_smul ℝ (curveVelocityWithin S true (A.curve i) s), ← hsx]
      exact A.exists_mem_directions i hs one_ne_zero fun hk =>
        ⟨fun _ => one_pos, fun e => absurd e (end_absurd A i s hsx hk).2⟩
    rintro (i | i) (j | j) s hs t ht r hsx htx hv
    · simpa using D₁.toStrands.isSeparatedAt x hx i j s hs t ht r hsx htx hv
    · exact absurd hv (key D₁ D₂ (h x) i j s hs t ht r hsx htx)
    · exact absurd hv (key D₂ D₁ (h x).symm i j s hs t ht r hsx htx)
    · simpa using D₂.toStrands.isSeparatedAt x hx i j s hs t ht r hsx htx hv
  end_unique := by
    have key : ∀ (A B : CurveDiagram S) (i : Fin A.numCurves) (j : Fin B.numCurves) a b (r : ℝ),
        (∀ x, Disjoint (A.directions x) (B.directions x)) → A.isArc i = true → B.isArc j = true →
        A.curve i (endParam a) = B.curve j (endParam b) → 0 < r →
        endVelocity S (A.curve i) a ≠ r • endVelocity S (B.curve j) b := by
      intro A B i j a b r hd hi hj he hr hv
      refine (hd _).notMem_of_mem_left ?_ (he ▸ B.endVelocity_mem_directions hj b hr)
      rw [← hv]
      simpa using A.endVelocity_mem_directions hi a one_pos
    rintro (i | i) (j | j) a b r hi hj he hr hv
    · simpa using D₁.toStrands.end_unique i j a b r hi hj he hr hv
    · exact absurd hv (key D₁ D₂ i j a b r h hi hj he hr)
    · exact absurd hv (key D₂ D₁ i j a b r (fun x => (h x).symm) hi hj he hr)
    · simpa using D₂.toStrands.end_unique i j a b r hi hj he hr hv

variable {K : Type*} [CommRing K] (z : Bool → S.carrier → K)

/-- The state sum of a diagram. -/
def stateSum (D : CurveDiagram S) : K := Strands.stateSum z D.toStrands

lemma stateSum_eq_of_image_eq {D' : CurveDiagram S} (h : D.image = D'.image) :
    stateSum z D = stateSum z D' :=
  Strands.stateSum_eq_of_image_eq z (by rw [image_toStrands, image_toStrands, h])

/-- The state sum is a product over the curves. -/
lemma stateSum_eq_prod (D : CurveDiagram S) : stateSum z D = ∏ i,
    if D.isArc i then z true (D.curve i 0) * z false (D.curve i 1) +
      z false (D.curve i 0) * z true (D.curve i 1) else (2 : K) := by
  calc stateSum z D = ∑ ε : Fin D.numCurves → Bool, ∏ i,
        (if D.isArc i then z (ε i) (D.curve i 0) * z (!ε i) (D.curve i 1) else 1) := by
        unfold stateSum Strands.stateSum
        exact Fintype.sum_congr _ _ fun ε => rfl
    _ = ∏ i, ∑ b : Bool,
        (if D.isArc i then z b (D.curve i 0) * z (!b) (D.curve i 1) else 1) :=
        (Fintype.prod_sum fun i b =>
          if D.isArc i then z b (D.curve i 0) * z (!b) (D.curve i 1) else (1 : K)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => by
        rw [Fintype.sum_bool]; cases D.isArc i <;> simp [one_add_one_eq_two]

/-- The state sum is multiplicative on transverse unions. -/
theorem IsUnion.stateSum (h : CurveDiagram.IsUnion D₁ D₂ D) :
    stateSum z D = stateSum z D₁ * stateSum z D₂ := by
  have himg : (sumStrands D₁ D₂ h.2).image = D.toStrands.image := by
    refine Eq.trans ?_ (D.image_toStrands.trans h.1).symm
    refine Eq.trans ?_ (congrArg₂ (· ∪ ·) D₁.image_toStrands D₂.image_toStrands)
    simp [Strands.image, sumStrands, toStrands, iUnion_sum]
  refine (Strands.stateSum_eq_of_image_eq z himg).symm.trans ?_
  unfold CurveDiagram.stateSum Strands.stateSum
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type', ← (Equiv.sumArrowEquivProdArrow _ _
      _).sum_comp]
  refine Fintype.sum_congr _ _ fun ε => ?_
  simp [Strands.weight, Fintype.prod_sum_type, sumStrands, toStrands]
  rfl

end CurveDiagram

end Canon.MarkedSurface
