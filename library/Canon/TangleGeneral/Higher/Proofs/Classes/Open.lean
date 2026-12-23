import Canon.CobordismGeneral.Generation.Proofs.Classes.OpenClasses
import Canon.TangleGeneral.Higher.Proofs.Classes.Basic
import Canon.TangleGeneral.Higher.Proofs.Classes.OpenData

/-!
# The classes of marked points are open

In a fibrewise submanifold over any space of parameters, with continuous marks, the points with
allowed data in every frame orthonormal for the inner product form an open set when the data allowed
form an open condition: near a point these frames stay in one compact set of lists.  So every step
of the filtration by the index is open.

## Main results

* `TangleGeneral.Higher.isOpen_setOf_forall_hasDataAt`: openness for labels depending continuously
  on mark and frame.
* `TangleGeneral.Higher.isOpen_setOf_hasFrameData`: openness for open conditions on data.
* `TangleGeneral.Higher.isOpen_setOf_filtrationCondition`: for the steps of the filtration.
-/

open Set Filter Canon.Bordism CobordismGeneral
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped ContDiff Topology Matrix
open Matrix (mulVec mulVec_sum mulVec_smul)

noncomputable section

namespace TangleGeneral.Higher

variable {k n N : ℕ}

/-- The vector with given coordinates, read with `k` coordinates of space. -/
private def coordPoint (x : Fin (k + (n + 1)) → ℝ) : Canon.Bordism.Ambient (n + 1) :=
  prependTimesEquiv k (n + 1) (0, x)

/-- The coordinates of the point with given coordinates are these. -/
private theorem coordVector_coordPoint (x : Fin (k + (n + 1)) → ℝ) :
    coordVector (coordPoint x) = x := by
  simp [coordPoint, coordVector]

/-- A vector without coordinates beyond `k` is the point with its coordinates. -/
private theorem coordPoint_coordVector {v : Canon.Bordism.Ambient (n + 1)}
    (hv : ∀ j, k ≤ j → v.1 j = 0) : coordPoint (coordVector (k := k) v) = v := by
  obtain ⟨p, rfl⟩ := (prependTimesEquiv k (n + 1)).surjective v
  have hp : p.1 = 0 := funext fun j ↦ by
    simpa [prependTimesEquiv_fst] using hv (j + k) (Nat.le_add_left k j)
  simp only [coordPoint, coordVector, ContinuousLinearEquiv.symm_apply_apply, ← hp]

/-- The coordinates of a vector vary continuously. -/
private theorem continuous_coordVector : Continuous (coordVector (k := k) (n := n)) :=
  continuous_snd.comp (prependTimesEquiv k (n + 1)).symm.continuous

/-- Tuples of points depend continuously on their coordinates. -/
private theorem continuous_coordPoint :
    Continuous fun h : Fin (n + 1) → Fin (k + (n + 1)) → ℝ ↦ fun i ↦ coordPoint (h i) :=
  continuous_pi fun i ↦ (prependTimesEquiv k (n + 1)).continuous.comp
    (continuous_const.prodMk (continuous_apply i))

/-- The values of an inner product vary continuously. -/
theorem continuous_weightedDot {m : ℕ} {X : Type*} [TopologicalSpace X] {g : X → InnerProduct m}
    {u v : X → Fin m → ℝ} (hg : Continuous g) (hu : Continuous u) (hv : Continuous v) :
    Continuous fun x ↦ weightedDot (g x) (u x) (v x) :=
  hu.dotProduct ((continuous_subtype_val.comp hg).matrix_mulVec hv)

/-- The vectors orthonormal for inner products near a given one are bounded. -/
private theorem exists_bound {m : ℕ} {X : Type*} [TopologicalSpace X] {g : X → InnerProduct m}
    (hg : Continuous g) (x₀ : X) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ᶠ x in 𝓝 x₀, ∀ v : Fin m → ℝ, weightedDot (g x) v v = 1 → ‖v‖ ≤ R := by
  obtain ⟨c, hc, hmin⟩ : ∃ c > 0,
      ∀ v ∈ Metric.sphere (0 : Fin m → ℝ) 1, c < weightedDot (g x₀) v v := by
    obtain ⟨c, hc, h⟩ := (isCompact_sphere (0 : Fin m → ℝ) 1).exists_forall_le'
      (continuous_weightedDot (continuous_const (y := g x₀)) continuous_id
        continuous_id).continuousOn (a := 0) fun v hv ↦ by
      simpa [weightedDot] using (g x₀).2.dotProduct_mulVec_pos (x := v)
        (ne_zero_of_mem_unit_sphere ⟨v, hv⟩)
    exact ⟨c / 2, half_pos hc, fun v hv ↦ (half_lt_self hc).trans_le (h v hv)⟩
  refine ⟨Real.sqrt (1 / c), Real.sqrt_nonneg _, ?_⟩
  filter_upwards [(isCompact_sphere (0 : Fin m → ℝ) 1).eventually_forall_of_forall_eventually
    (P := fun x v ↦ c < weightedDot (g x) v v) (x₀ := x₀) fun v hv ↦
      ((isOpen_lt continuous_const (continuous_weightedDot (hg.comp continuous_fst)
        continuous_snd continuous_snd)).mem_nhds (hmin v hv))] with x hx v hv
  rcases eq_or_ne v 0 with rfl | hv0
  · simp
  have hn : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have h := hx (‖v‖⁻¹ • v) (by simp [norm_smul, hn.ne'])
  simp only [weightedDot, mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul] at h hv
  rw [hv, mul_one] at h
  refine Real.le_sqrt_of_sq_le ((le_div_iff₀ hc).2 ?_)
  calc ‖v‖ ^ 2 * c ≤ ‖v‖ ^ 2 * (‖v‖⁻¹ * ‖v‖⁻¹) := by gcongr
    _ = 1 := by field_simp

/-- Orthonormal frames consist of independent vectors. -/
theorem IsOrthoFrame.linearIndependent {g : InnerProduct (k + (n + 1))}
    {f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hf : IsOrthoFrame g f) :
    LinearIndependent ℝ f := by
  refine LinearIndependent.of_comp ((ContinuousLinearMap.snd ℝ (ℕ → ℝ) _).comp
    (prependTimesEquiv k (n + 1)).symm.toContinuousLinearMap).toLinearMap
    (Fintype.linearIndependent_iff.2 fun c hc i ↦ ?_)
  have h₀ : weightedDot g (coordVector (f i)) (∑ j, c j • coordVector (f j)) = 0 := by
    rw [show (∑ j, c j • coordVector (k := k) (f j)) = 0 from hc]
    simp [weightedDot]
  have h₁ : weightedDot g (coordVector (f i)) (∑ j, c j • coordVector (f j)) =
      ∑ j, c j * weightedDot g (coordVector (f i)) (coordVector (f j)) := by
    simp [weightedDot, mulVec_sum, mulVec_smul, dotProduct_sum, dotProduct_smul]
  simpa [hf.weightedDot_eq] using h₁.symm.trans h₀

variable {P : Type*} [TopologicalSpace P] {Q : CriticalData (n + 1) → Prop}

/-- For lists of independent vectors given by their coordinates an open condition on data gives
an open set of points and lists. -/
private theorem isOpen_setOf_hasDataAt_coordPoint {L : Type} [TopologicalSpace L]
    {Q : CriticalData (n + 1) L → Prop} (hQ : IsOpenCondition Q)
    {S : Set (((Fin N → ℝ) × (Fin (k + (n + 1)) → ℝ)) × P)}
    (hS : IsFibrewiseSubmanifold (n + 1) S)
    {l : S → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) → L}
    (hl : Continuous fun p : S × (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) ↦ l p.1 p.2) :
    IsOpen {z : S × {h : Fin (n + 1) → Fin (k + (n + 1)) → ℝ | LinearIndependent ℝ h} |
      HasDataAt Q
        (prependTimesEquiv k (n + 1) '' (inclLinear (k + (n + 1)) N '' {e | (e, z.1.1.2) ∈ S}))
        (prependTimesEquiv k (n + 1) (inclLinear (k + (n + 1)) N z.1.1.1))
        ((fun i ↦ coordPoint (z.2.1 i)), l z.1 fun i ↦ coordPoint (z.2.1 i))} := by
  let T := (prependTimesEquiv k (n + 1)).toLinearMap.comp
    (LinearMap.inr ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ))
  have hT : LinearMap.ker T = ⊥ := LinearMap.ker_eq_bot.2
    ((prependTimesEquiv k (n + 1)).injective.comp LinearMap.inr_injective)
  let indep : Set (Fin (n + 1) → Fin (k + (n + 1)) → ℝ) := {h | LinearIndependent ℝ h}
  let S' : Set (((Fin N → ℝ) × (Fin (k + (n + 1)) → ℝ)) × (P × indep)) :=
    {q | (q.1, q.2.1) ∈ S}
  have hS' : IsFibrewiseSubmanifold (n + 1) S' := hS.preimage continuous_fst
  let pr : S' → S := fun q ↦ ⟨(q.1.1, q.1.2.1), q.2⟩
  have hpr : Continuous pr :=
    ((continuous_fst.comp continuous_subtype_val).prodMk (continuous_fst.comp
      (continuous_snd.comp continuous_subtype_val))).subtype_mk _
  let f : S' → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L :=
    fun q ↦ (fun i ↦ coordPoint (q.1.2.2.1 i),
      l (pr q) fun i ↦ coordPoint (q.1.2.2.1 i))
  have hfr : Continuous fun q : S' ↦ fun i ↦ coordPoint (q.1.2.2.1 i) :=
    continuous_coordPoint.comp (continuous_subtype_val.comp (continuous_subtype_val.snd.snd))
  have hf : Continuous f := hfr.prodMk (hl.comp (hpr.prodMk hfr))
  have hG := FramedFunctions.isOpen_setOf_hasDataAt_prependTimes hQ hS' hf fun q ↦
    q.1.2.2.2.map' T hT
  let ι : S × indep → S' := fun z ↦ ⟨(z.1.1.1, z.1.1.2, z.2), z.1.2⟩
  have hι : Continuous ι :=
    ((continuous_fst.comp (continuous_subtype_val.comp continuous_fst)).prodMk
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)).subtype_mk _
  exact hG.preimage hι

/-- **Open conditions on data in all orthonormal frames give open sets of points** in every
continuous family, when the labels depend continuously on mark and frame. -/
theorem isOpen_setOf_forall_hasDataAt {L : Type} [TopologicalSpace L]
    {Q : CriticalData (n + 1) L → Prop} (hQ : IsOpenCondition Q)
    {S : Set (((Fin N → ℝ) × (Fin (k + (n + 1)) → ℝ)) × P)}
    (hS : IsFibrewiseSubmanifold (n + 1) S) {u : S → Mark k n} (hu : Continuous u)
    {l : S → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) → L}
    (hl : Continuous fun p : S × (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) ↦ l p.1 p.2) :
    IsOpen {p : S | ∀ f, IsOrthoFrame (u p).2.1 f → HasDataAt Q
      (prependTimesEquiv k (n + 1) '' (inclLinear (k + (n + 1)) N '' {e | (e, p.1.2) ∈ S}))
      (prependTimesEquiv k (n + 1) (inclLinear (k + (n + 1)) N p.1.1)) (f, l p f)} := by
  let indep : Set (Fin (n + 1) → Fin (k + (n + 1)) → ℝ) :=
    {h | LinearIndependent ℝ h}
  have hindep : IsOpen indep := isOpen_setOfPred_linearIndependent
  have hgood := isOpen_setOf_hasDataAt_coordPoint hQ hS hl
  let T := (prependTimesEquiv k (n + 1)).toLinearMap.comp
    (LinearMap.inr ℝ (ℕ → ℝ) (Fin (k + (n + 1)) → ℝ))
  refine isOpen_iff_mem_nhds.2 fun p hp ↦ ?_
  obtain ⟨R, hR, hbd⟩ := exists_bound hu.snd.fst p
  let orth : Set (S × (Fin (n + 1) → Fin (k + (n + 1)) → ℝ)) :=
    {z | ∀ i j, weightedDot (u z.1).2.1 (z.2 i) (z.2 j) = if i = j then 1 else 0}
  have horth : IsClosed orth := by
    simp only [orth, Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦ isClosed_eq
      (continuous_weightedDot (hu.comp continuous_fst).snd.fst
        ((continuous_apply i).comp continuous_snd) ((continuous_apply j).comp continuous_snd))
      continuous_const
  have hsat : ∀ {q : S} {h}, (q, h) ∈ orth →
      IsOrthoFrame (u q).2.1 fun i ↦ coordPoint (h i) := fun {q h} hh ↦
    ⟨fun i j hj ↦ by simp [coordPoint, prependTimesEquiv_fst, not_lt.2 hj],
      fun i j ↦ by simpa only [coordVector_coordPoint] using hh i j⟩
  have hev := (isCompact_closedBall (0 : Fin (n + 1) → Fin (k + (n + 1)) → ℝ)
    R).eventually_forall_of_forall_eventually (x₀ := p)
    (P := fun q h ↦ (q, h) ∈ orth → ∃ hh : h ∈ indep, HasDataAt Q
      (prependTimesEquiv k (n + 1) '' (inclLinear (k + (n + 1)) N '' {e | (e, q.1.2) ∈ S}))
      (prependTimesEquiv k (n + 1) (inclLinear (k + (n + 1)) N q.1.1))
      ((fun i ↦ coordPoint (h i)), l q fun i ↦ coordPoint (h i))) fun h _ ↦ by
      by_cases ho : (p, h) ∈ orth
      · have hh : h ∈ indep := LinearIndependent.of_comp T (hsat ho).linearIndependent
        have hi := (Topology.IsOpenEmbedding.id (X := S)).prodMap
          hindep.isOpenEmbedding_subtypeVal
        filter_upwards [(hi.isOpenMap _ hgood).mem_nhds
          ⟨(p, ⟨h, hh⟩), hp _ (hsat ho), rfl⟩] with z hz _
        obtain ⟨z', hz', rfl⟩ := hz
        exact ⟨z'.2.2, hz'⟩
      · filter_upwards [horth.isOpen_compl.mem_nhds ho] with z hz hzo
        exact absurd hzo hz
  filter_upwards [hev, hbd] with q hq hqR g hg
  have hfg : (fun i ↦ coordPoint (coordVector (k := k) (g i))) = g :=
    funext fun i ↦ coordPoint_coordVector (hg.eq_zero i)
  obtain ⟨hh, h⟩ := hq (fun i ↦ coordVector (g i)) (mem_closedBall_zero_iff.2
    ((pi_norm_le_iff_of_nonneg hR).2 fun i ↦ hqR _ ((hg.weightedDot_eq i i).trans (if_pos rfl))))
    hg.weightedDot_eq
  rw [← hfg]
  exact h

/-- **Open conditions on data give open classes of marked points** in every continuous family. -/
theorem isOpen_setOf_hasFrameData (hQ : IsOpenCondition Q)
    {S : Set (((Fin N → ℝ) × (Fin (k + (n + 1)) → ℝ)) × P)}
    (hS : IsFibrewiseSubmanifold (n + 1) S) {u : S → Mark k n} (hu : Continuous u) :
    IsOpen {p : S | HasFrameData Q (inclLinear (k + (n + 1)) N '' {e | (e, p.1.2) ∈ S})
      (inclLinear (k + (n + 1)) N p.1.1) (u p)} :=
  isOpen_setOf_forall_hasDataAt hQ hS hu (l := fun p ↦ readLabels (u p))
    (continuous_pi fun a ↦ continuous_pi fun i ↦
      (((continuous_apply a).comp (hu.comp continuous_fst).fst)).dotProduct
        (continuous_coordVector.comp ((continuous_apply i).comp continuous_snd)))

/-- **Every step of the filtration by the index is open** in every continuous family. -/
theorem isOpen_setOf_filtrationCondition (i : ℕ) (P : Type) [TopologicalSpace P]
    (S : Set (((Fin N → ℝ) × (Fin (k + (n + 1)) → ℝ)) × P))
    (hS : IsFibrewiseSubmanifold (n + 1) S) (u : S → Mark k n) (hu : Continuous u) :
    IsOpen {p : S | (filtrationCondition k n i).Good
      (inclLinear (k + (n + 1)) N '' {e | (e, p.1.2) ∈ S})
      (inclLinear (k + (n + 1)) N p.1.1) (u p)} :=
  isOpen_setOf_hasFrameData (Generation.isOpenCondition_isInFiltration i) hS hu

end TangleGeneral.Higher
