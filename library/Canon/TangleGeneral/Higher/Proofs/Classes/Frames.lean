import Canon.TangleGeneral.FramedFunctions.Proofs.OrthogonalFrames
import Canon.TangleGeneral.Higher.Proofs.Classes.Open

/-!
# The frames of a marked point form one orbit

Two frames orthonormal for the inner product of a mark which span the same plane differ by an
orthogonal matrix, which the filtration by the index does not see.  The vectors of a chart are
tangent, so where such a frame spans the tangent space it alone decides the class of the point.

## Main results

* `TangleGeneral.Higher.mem_tangentConeAt_of_isFrameChart`: the vectors of a chart are tangent.
* `TangleGeneral.Higher.IsOrthoFrame.exists_orthogonal`: the frames of one plane form one orbit.
-/

open Set Filter Canon.Bordism CobordismGeneral
open TangleGeneral.FramedFunctions (HasDataAt)
open scoped Topology Matrix

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {S : Set (Canon.Bordism.Ambient (n + 1))} {x : Canon.Bordism.Ambient (n + 1)}
  {v : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}
  {c : (Fin (n + 1) → ℝ) → Canon.Bordism.Ambient (n + 1)}
  {g : InnerProduct (k + (n + 1))} {f f' : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)}

/-- The coordinates of a vector are its coordinates of space, then its times. -/
theorem coordVector_eq_append (z : Canon.Bordism.Ambient (n + 1)) :
    coordVector (k := k) z = Fin.append (fun i : Fin k ↦ z.1 i) z.2 :=
  rfl

/-- The vectors of a chart are tangent. -/
theorem mem_tangentConeAt_of_isFrameChart (hc : IsFrameChart S x v c) (i : Fin (n + 1)) :
    v i ∈ tangentConeAt ℝ S x := by
  have ht : Tendsto (fun r : ℝ ↦ r • (Pi.single i 1 : Fin (n + 1) → ℝ)) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℝ _)).mono_left
      nhdsWithin_le_nhds
  refine mem_tangentConeAt_of_seq (𝓝[≠] (0 : ℝ)) (fun r ↦ r⁻¹)
    (fun r ↦ c (r • Pi.single i 1) - x) ?_ ?_ ?_
  · simpa [Function.comp_def, hc.apply_zero] using (hc.continuousAt.tendsto.comp ht).sub_const x
  · filter_upwards [ht.eventually hc.eventually_mem] with r hr
    simpa using hr
  · have key : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
        (φ : (Fin (n + 1) → ℝ) → F), DifferentiableAt ℝ φ 0 →
        Tendsto (fun r : ℝ ↦ r⁻¹ • (φ (r • Pi.single i 1) - φ 0)) (𝓝[≠] 0)
          (𝓝 (fderiv ℝ φ 0 (Pi.single i 1))) := fun φ hφ ↦ by
      simpa using (hφ.hasFDerivAt.hasLineDerivAt (Pi.single i 1)).tendsto_slope_zero
    refine Tendsto.prodMk_nhds (tendsto_pi_nhds.2 fun j ↦ ?_) ?_
    · simpa [hc.fderiv_fst, Pi.single_apply, hc.apply_zero] using
        key (fun ξ ↦ (c ξ).1 j) ((hc.contDiffAt_fst j).differentiableAt (by simp))
    · simpa [hc.fderiv_snd, Pi.single_apply, hc.apply_zero] using
        key (fun ξ ↦ (c ξ).2) (hc.contDiffAt_snd.differentiableAt (by simp))

/-- The product with a combination is the combination of the products. -/
theorem weightedDot_sum_left (c : Fin (n + 1) → ℝ) (u : Fin (n + 1) → Fin (k + (n + 1)) → ℝ)
    (y : Fin (k + (n + 1)) → ℝ) :
    weightedDot g (∑ j, c j • u j) y = ∑ j, c j * weightedDot g (u j) y := by
  simp [weightedDot, sum_dotProduct, smul_dotProduct]

/-- The inner products on any coordinates are symmetric. -/
theorem weightedDot_comm {m : ℕ} {g : InnerProduct m} (u y : Fin m → ℝ) :
    weightedDot g u y = weightedDot g y u := by
  have h : g.1ᵀ = g.1 := g.2.isHermitian.eq
  rw [weightedDot, weightedDot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, h,
    dotProduct_comm]

/-- The coordinates of a combination are the combination of the coordinates. -/
theorem coordVector_sum (c : Fin (n + 1) → ℝ) (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    coordVector (k := k) (∑ j, c j • f j) = ∑ j, c j • coordVector (k := k) (f j) := by
  simp [coordVector, map_sum, Prod.snd_sum]

/-- **Orthonormal frames of one plane differ by an orthogonal matrix.** -/
theorem IsOrthoFrame.exists_orthogonal (hf : IsOrthoFrame g f) (hf' : IsOrthoFrame g f')
    (h : ∀ i, f' i ∈ Submodule.span ℝ (range f)) :
    ∃ M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ, M * Mᵀ = 1 ∧ f' = fun a ↦ ∑ b, M a b • f b := by
  choose M hM using fun a ↦ (Submodule.mem_span_range_iff_exists_fun ℝ).1 (h a)
  refine ⟨Matrix.of M, Matrix.ext fun a d ↦ ?_, funext fun a ↦ (hM a).symm⟩
  have had : weightedDot g (coordVector (f' a)) (coordVector (f' d)) = ∑ b, M a b * M d b := by
    rw [← hM a, coordVector_sum, weightedDot_sum_left]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [← hM d, coordVector_sum, weightedDot_comm, weightedDot_sum_left]
    simp [hf.weightedDot_eq]
  rw [hf'.weightedDot_eq] at had
  simp [Matrix.mul_apply, Matrix.one_apply, had]

/-- The labels read in a combined frame are combined by the same matrix. -/
theorem readLabels_combination (w : Mark k n) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (f : Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) :
    readLabels w (fun a ↦ ∑ b, M a b • f b) = fun a ↦ M *ᵥ readLabels w f a := by
  funext a i
  simp [readLabels, coordVector_sum, Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

end TangleGeneral.Higher
