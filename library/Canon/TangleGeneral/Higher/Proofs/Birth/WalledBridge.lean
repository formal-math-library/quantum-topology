import Canon.TangleGeneral.FramedFunctions.Proofs.Family
import Canon.TangleGeneral.Higher.Proofs.Charts.Marked

/-!
# Marked families of tangles as families of bordisms with frames and labels

Gram–Schmidt for the inner products of the marks turns continuous frames of the tangent spaces
into continuous orthonormal ones.  With the values of the covectors on these as labels, a marked
family of tangles over a simplex is a walled family of bordisms with frames and labels, at the same
positions.  So the existence of forms of critical points proved for families of bordisms applies
to tangles.

## Main definitions

* `TangleGeneral.Higher.orthonormalise g v`: Gram–Schmidt for an inner product.

## Main results

* `TangleGeneral.Higher.weightedDot_orthonormalise`, `continuous_orthonormalise`
* `TangleGeneral.Higher.exists_markedStructured`: the family of bordisms of a marked family.
-/

open CategoryTheory Set Canon Canon.Bordism HigherBord CobordismGeneral
open CobordismLow (totalSet)
open CobordismLow.Opens (value)
open TangleGeneral.Continuous
open TangleGeneral.FramedFunctions (IsFrameIn HasDataAt frameSpan)
open scoped Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n M : ℕ}

/-- **Gram–Schmidt for an inner product**: each vector made orthogonal to the earlier ones and of
length one. -/
def orthonormalise (g : InnerProduct M) : {m : ℕ} → (Fin m → Fin M → ℝ) → Fin m → Fin M → ℝ
  | 0, v => v
  | _ + 1, v =>
    let q := orthonormalise g (Fin.init v)
    let r := v (Fin.last _) - ∑ i, weightedDot g (v (Fin.last _)) (q i) • q i
    Fin.snoc q ((Real.sqrt (weightedDot g r r))⁻¹ • r)

/-- The orthonormalised vectors lie in the span of the vectors. -/
theorem orthonormalise_mem_span (g : InnerProduct M) {m : ℕ} (v : Fin m → Fin M → ℝ) (i : Fin m) :
    orthonormalise g v i ∈ Submodule.span ℝ (range v) := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    have hle : Submodule.span ℝ (range (Fin.init v)) ≤ Submodule.span ℝ (range v) :=
      Submodule.span_mono (range_comp_subset_range Fin.castSucc v)
    induction i using Fin.lastCases with
    | last =>
      simp only [orthonormalise, Fin.snoc_last]
      exact Submodule.smul_mem _ _ (Submodule.sub_mem _ (Submodule.subset_span (mem_range_self _))
        (Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hle (ih _ j))))
    | cast i =>
      simp only [orthonormalise, Fin.snoc_castSucc]
      exact hle (ih _ i)

/-- The remainder in a step of Gram–Schmidt does not vanish. -/
theorem sub_sum_ne_zero (g : InnerProduct M) {m : ℕ} {v : Fin (m + 1) → Fin M → ℝ}
    (hv : LinearIndependent ℝ v) :
    v (Fin.last m) - ∑ i, weightedDot g (v (Fin.last m)) (orthonormalise g (Fin.init v) i) •
      orthonormalise g (Fin.init v) i ≠ 0 := by
  intro h
  have hnot : v (Fin.last m) ∉ Submodule.span ℝ (range (Fin.init v)) := by
    have h' := (linearIndependent_finSucc'.1 hv).2
    exact h'
  refine hnot ?_
  rw [sub_eq_zero.1 h]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (orthonormalise_mem_span g _ j)

/-- **The orthonormalised vectors are orthonormal.** -/
theorem weightedDot_orthonormalise (g : InnerProduct M) {m : ℕ} {v : Fin m → Fin M → ℝ}
    (hv : LinearIndependent ℝ v) (i j : Fin m) :
    weightedDot g (orthonormalise g v i) (orthonormalise g v j) = if i = j then 1 else 0 := by
  induction m with
  | zero => exact i.elim0
  | succ m ih =>
    set q := orthonormalise g (Fin.init v)
    set r := v (Fin.last m) - ∑ i, weightedDot g (v (Fin.last m)) (q i) • q i with hr
    have hq : ∀ a b, weightedDot g (q a) (q b) = if a = b then 1 else 0 :=
      ih (linearIndependent_finSucc'.1 hv).1
    have hperp : ∀ a, weightedDot g r (q a) = 0 := fun a ↦ by
      have h : weightedDot g (∑ i, weightedDot g (v (Fin.last m)) (q i) • q i) (q a) =
          weightedDot g (v (Fin.last m)) (q a) := by
        simp only [weightedDot, sum_dotProduct, smul_dotProduct, smul_eq_mul]
        refine (Finset.sum_congr rfl fun i _ ↦ congrArg _ (hq i a)).trans ?_
        simp
      simp only [hr, weightedDot, sub_dotProduct] at h ⊢
      exact sub_eq_zero.2 h.symm
    have hpos : 0 < weightedDot g r r := g.2.dotProduct_mulVec_pos (sub_sum_ne_zero g hv)
    have hmix : ∀ a, weightedDot g ((Real.sqrt (weightedDot g r r))⁻¹ • r) (q a) = 0 := fun a ↦ by
      have := hperp a
      simp only [weightedDot, smul_dotProduct, smul_eq_mul] at this ⊢
      rw [this, mul_zero]
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last =>
        simp only [orthonormalise, Fin.snoc_last, if_true]
        show weightedDot g ((Real.sqrt (weightedDot g r r))⁻¹ • r) _ = 1
        have h : weightedDot g ((Real.sqrt (weightedDot g r r))⁻¹ • r)
            ((Real.sqrt (weightedDot g r r))⁻¹ • r) =
            ((Real.sqrt (weightedDot g r r))⁻¹ * (Real.sqrt (weightedDot g r r))⁻¹) *
              weightedDot g r r := by
          simp only [weightedDot, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
          ring
        rw [h, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      | cast b =>
        simp only [orthonormalise, Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_lt_last b).ne']
        exact hmix b
    | cast a =>
      induction j using Fin.lastCases with
      | last =>
        simp only [orthonormalise, Fin.snoc_last, Fin.snoc_castSucc]
        rw [if_neg (Fin.castSucc_lt_last a).ne, weightedDot_comm]
        exact hmix a
      | cast b =>
        simp only [orthonormalise, Fin.snoc_castSucc, Fin.castSucc_inj]
        exact hq a b

/-- **Gram–Schmidt is continuous** in the inner product and in independent vectors. -/
theorem continuous_orthonormalise {X : Type*} [TopologicalSpace X] {g : X → InnerProduct M}
    (hg : Continuous g) {m : ℕ} {v : X → Fin m → Fin M → ℝ} (hv : Continuous v)
    (hli : ∀ x, LinearIndependent ℝ (v x)) :
    Continuous fun x ↦ orthonormalise (g x) (v x) := by
  induction m with
  | zero => exact hv
  | succ m ih =>
    have hinit : Continuous fun x ↦ Fin.init (v x) :=
      continuous_pi fun i ↦ (continuous_apply i.castSucc).comp hv
    have hq := ih hinit fun x ↦ (linearIndependent_finSucc'.1 (hli x)).1
    have hG : Continuous fun x ↦ (g x).1 := continuous_subtype_val.comp hg
    have hdot : ∀ {u y : X → Fin M → ℝ}, Continuous u → Continuous y →
        Continuous fun x ↦ weightedDot (g x) (u x) (y x) := fun {u y} hu hy ↦ by
      simp only [weightedDot, dotProduct]
      exact continuous_finsetSum _ fun i _ ↦ ((continuous_apply i).comp hu).mul
        ((continuous_apply i).comp (hG.matrix_mulVec hy))
    have hlast : Continuous fun x ↦ v x (Fin.last m) := (continuous_apply _).comp hv
    have hr : Continuous fun x ↦ v x (Fin.last m) -
        ∑ i, weightedDot (g x) (v x (Fin.last m)) (orthonormalise (g x) (Fin.init (v x)) i) •
          orthonormalise (g x) (Fin.init (v x)) i :=
      hlast.sub (continuous_finsetSum _ fun i _ ↦ (hdot hlast ((continuous_apply i).comp hq)).smul
        ((continuous_apply i).comp hq))
    refine continuous_pi fun i ↦ ?_
    induction i using Fin.lastCases with
    | last =>
      simp only [orthonormalise, Fin.snoc_last]
      refine Continuous.smul (Continuous.inv₀ (hdot hr hr).sqrt fun x ↦ ?_) hr
      refine Real.sqrt_ne_zero'.2 ?_
      simpa [weightedDot] using (g x).2.dotProduct_mulVec_pos (sub_sum_ne_zero (g x) (hli x))
    | cast i =>
      simp only [orthonormalise, Fin.snoc_castSucc]
      exact (continuous_apply i).comp hq

/-- A frame made orthonormal for an inner product of the coordinates. -/
def orthoFrame (g : InnerProduct (k + (n + 1))) (v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
  fun i ↦ framePoint k n (0, orthonormalise g (fun a ↦ coordVector (k := k) (v a)) i)

/-- The coordinates of the vectors of a frame are independent. -/
theorem linearIndependent_coordVector {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
    (hv : IsFrameIn k v) : LinearIndependent ℝ fun a ↦ coordVector (k := k) (v a) :=
  Fintype.linearIndependent_iff.2 fun c hc ↦ Fintype.linearIndependent_iff.1 hv.1 c <| by
    rw [← coordVector_sum] at hc
    refine (prependTimesEquiv k (n + 1)).symm.injective (Prod.ext (funext fun j ↦ ?_) ?_)
    · rw [map_zero]
      show (∑ a, c a • v a).1 (j + k) = 0
      simp [Prod.fst_sum, Finset.sum_apply, hv.2 _ (j + k) (Nat.le_add_left k j)]
    · rw [map_zero]
      exact hc

/-- It is orthonormal. -/
theorem isOrthoFrame_orthoFrame (g : InnerProduct (k + (n + 1)))
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hv : IsFrameIn k v) :
    IsOrthoFrame g (orthoFrame g v) :=
  ⟨fun i j hj ↦ framePoint_fst_eq_zero _ hj, fun i j ↦ by
    simp only [orthoFrame, coordVector_framePoint]
    exact weightedDot_orthonormalise g (linearIndependent_coordVector hv) i j⟩

/-- It spans no more than the frame. -/
theorem orthoFrame_mem_span (g : InnerProduct (k + (n + 1)))
    {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hv : IsFrameIn k v) (i : Fin (n + 1)) :
    orthoFrame g v i ∈ Submodule.span ℝ (range v) := by
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1
    (orthonormalise_mem_span g (fun a ↦ coordVector (k := k) (v a)) i)
  refine (Submodule.mem_span_range_iff_exists_fun ℝ).2 ⟨c, ?_⟩
  refine (prependTimesEquiv k (n + 1)).symm.injective (Prod.ext (funext fun j ↦ ?_) ?_)
  · show (∑ a, c a • v a).1 (j + k) = (orthoFrame g v i).1 (j + k)
    rw [orthoFrame, framePoint_fst_eq_zero _ (Nat.le_add_left k j)]
    simp [Prod.fst_sum, Finset.sum_apply, hv.2 _ (j + k) (Nat.le_add_left k j)]
  · show coordVector (k := k) _ = coordVector (k := k) (orthoFrame g v i)
    rw [coordVector_sum, orthoFrame, coordVector_framePoint]
    exact hc

variable {K : Fin (k + (n + 1)) → ℕ} {b : SimplexCategory}

/-- **The family of bordisms of a marked family**, for continuous frames of its tangent spaces:
the walled family of the members, with orthonormal frames and the values of the covectors as
labels. -/
theorem exists_markedStructured
    (F : ParamFamily (n + 1) (k + (n + 1)) 1 K (TopologicalSimplex b.len))
    {w : totalSet F.member → Mark k n} (hw : Continuous w)
    {v : totalSet F.member → Fin (n + 1) → Canon.Bordism.Ambient (n + 1)} (hv : Continuous v)
    (hvF : ∀ p, IsFrameIn k (v p))
    (hspan : ∀ p : totalSet F.member,
      frameSpan k (v p) = Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1)) :
    ∃ σ : StructuredFamily (fieldStructure (labelType (n + 1))) 1
        (fun i ↦ K (Fin.natAdd k i)) b, σ.family = walledOf F ∧
      ∀ (q : σ.family.total) (p : totalSet F.member),
        q.1 = (prependTimesEquiv k (n + 1) p.1.1, p.1.2) →
          IsOrthoFrame (w p).2.1 (value σ q).1 ∧
            (value σ q).2 = readLabels (w p) (value σ q).1 := by
  let T := prependTimesEquiv k (n + 1)
  have hF := fibre_total_walledOf F
  have hmem : ∀ q : (walledOf F).total, (T.symm q.1.1, q.1.2) ∈ totalSet F.member := fun q ↦ by
    obtain ⟨p, hp, hpq⟩ := ((hF q.1.2).le q.2 :)
    show T.symm q.1.1 ∈ (F.member q.1.2).union
    rwa [← hpq, T.symm_apply_apply]
  let old : (walledOf F).total → totalSet F.member := fun q ↦ ⟨_, hmem q⟩
  have hold : Continuous old := by fun_prop
  let f : totalSet F.member → Fin (n + 1) → Canon.Bordism.Ambient (n + 1) :=
    fun p ↦ orthoFrame (w p).2.1 (v p)
  have hcoord : ∀ a, Continuous fun p ↦ coordVector (k := k) (v p a) := fun a ↦
    continuous_snd.comp ((prependTimesEquiv k (n + 1)).symm.continuous.comp
      ((continuous_apply a).comp hv))
  have hf : Continuous f := continuous_pi fun i ↦ (framePoint k n).continuous.comp
    (continuous_const.prodMk ((continuous_apply i).comp (continuous_orthonormalise
      hw.snd.fst (continuous_pi hcoord) fun p ↦
        linearIndependent_coordVector (hvF p))))
  have hl : Continuous fun p ↦ readLabels (w p) (f p) := by
    refine continuous_pi fun a ↦ continuous_pi fun i ↦ ?_
    simp only [readLabels, dotProduct]
    exact continuous_finsetSum _ fun j _ ↦ ((continuous_apply j).comp
      ((continuous_apply a).comp (continuous_fst.comp hw))).mul ((continuous_apply j).comp
        (continuous_snd.comp ((prependTimesEquiv k (n + 1)).symm.continuous.comp
          ((continuous_apply i).comp hf))))
  refine ⟨⟨walledOf F, ({
    value := fun q ↦ (f (old q), readLabels (w (old q)) (f (old q)))
    continuous_value := (hf.comp hold).prodMk (hl.comp hold)
    isAdmissible := fun q ↦ by
      refine ⟨(isOrthoFrame_orthoFrame (w (old q)).2.1 (hvF _)).linearIndependent, fun i ↦ ?_⟩
      have h := orthoFrame_mem_span (w (old q)).2.1 (hvF (old q)) i
      have he : Submodule.span ℝ (range (v (old q))) =
          verticalTangent (walledOf F).total (T (T.symm q.1.1), q.1.2) := by
        rw [verticalTangent_walledOf, ← hspan (old q), frameSpan, ← Submodule.map_comp]
        refine Eq.trans (Submodule.map_id _).symm (congrArg (Submodule.map · _) ?_)
        exact LinearMap.ext fun y ↦ (T.apply_symm_apply y).symm
      rw [T.apply_symm_apply] at he
      exact he ▸ h } : TangentField (labelType (n + 1)) _)⟩, rfl, fun q p hqp ↦ ?_⟩
  have hp : old q = p := by
    refine Subtype.ext (Prod.ext ?_ (congrArg Prod.snd hqp :))
    show T.symm q.1.1 = p.1.1
    rw [hqp, T.symm_apply_apply]
  subst hp
  exact ⟨isOrthoFrame_orthoFrame _ (hvF _), rfl⟩

end TangleGeneral.Higher
