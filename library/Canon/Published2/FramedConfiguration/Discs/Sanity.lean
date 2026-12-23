/-
Tests for the framed points of embedded discs.
-/
import Canon.Published2.EmbeddingSpace.Sanity
import Canon.Published2.FramedConfiguration.Discs

/-!
# Tests for the framed points of embedded discs

The points are the centres of the discs, and the framings are limits of the chords that leave the
centres.  For round discs of radius `r` around the points `c k` they are the points `c k` with `r`
times the chosen vector.  An embedding of the manifold in another one carries the framed points
along, and they depend continuously on the parameter of a continuously differentiable family of
embeddings.
-/

namespace Published2.FramedConfiguration.Discs.Sanity

open Filter Topology
open scoped Manifold
open Manifold (Orientation)
open EmbeddingSpace.Sanity (unitBall)

section General

variable {n : ℕ} {H₁ H₂ H₃ : Type*}
  [TopologicalSpace H₁] [TopologicalSpace H₂] [TopologicalSpace H₃]
  {I₁ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₁}
  {I₂ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₂}
  {I₃ : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) H₃} {N M M' : Type*}
  [TopologicalSpace N] [ChartedSpace H₁ N] [IsManifold I₁ 1 N]
  [TopologicalSpace M] [ChartedSpace H₂ M] [IsManifold I₂ 1 M]
  [TopologicalSpace M'] [ChartedSpace H₃ M'] [IsManifold I₃ 1 M'] {K : Type*} [TopologicalSpace K]
  {oN : Orientation I₁ N} {oM : Orientation I₂ M} {oM' : Orientation I₃ M'}

/-- The points are the images of the centre. -/
theorem ofEmbedding_proj {x : TangentBundle I₁ N} (hx : x.snd ≠ 0) (e : EmbeddingSpace K oN oM)
    (he : ∀ k, Function.Injective (mfderiv I₁ I₂ (fun p => e.1 (k, p)) x.proj)) (k : K) :
    ((ofEmbedding x hx e he).1 k).proj = e.1 (k, x.proj) :=
  rfl

/-- An embedding `g` of the manifold carries the framed points along. -/
theorem ofEmbedding_pushforward {x : TangentBundle I₁ N} (hx : x.snd ≠ 0)
    (e : EmbeddingSpace K oN oM)
    (he : ∀ k, Function.Injective (mfderiv I₁ I₂ (fun p => e.1 (k, p)) x.proj))
    (hd : ∀ k, MDifferentiableAt I₁ I₂ (fun p => e.1 (k, p)) x.proj)
    (g : EmbeddingSpace Unit oM oM') (hg : MDifferentiable I₂ I₃ fun p => g.1 ((), p))
    (h : ∀ k, Function.Injective (mfderiv I₁ I₃ (fun p => (g.pushforward e).1 (k, p)) x.proj))
    (k : K) :
    (ofEmbedding x hx (g.pushforward e) h).1 k =
      tangentMap I₂ I₃ (fun p => g.1 ((), p)) ((ofEmbedding x hx e he).1 k) :=
  tangentMap_comp_at x (hg _) (hd k)

/-- The framed points vary continuously in a continuously differentiable family of embeddings. -/
theorem continuous_ofEmbedding {x : TangentBundle I₁ N} (hx : x.snd ≠ 0)
    (F : ℝ → EmbeddingSpace K oN oM)
    (hF : ∀ k, ContMDiff (𝓘(ℝ).prod I₁) I₂ 1 fun p : ℝ × N => (F p.1).1 (k, p.2))
    (h : ∀ t k, Function.Injective (mfderiv I₁ I₂ (fun p => (F t).1 (k, p)) x.proj)) :
    Continuous fun t => ofEmbedding x hx (F t) (h t) := by
  refine Continuous.subtype_mk (continuous_pi fun k => ?_) _
  have h1 : Continuous fun t : ℝ =>
      (equivTangentBundleProd 𝓘(ℝ) ℝ I₁ N).symm ((⟨t, 0⟩ : TangentBundle 𝓘(ℝ) ℝ), x) :=
    (contMDiff_equivTangentBundleProd_symm (n := 0)).continuous.comp
      (((tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)).prodMk continuous_const)
  refine (((hF k).continuous_tangentMap le_rfl).comp h1).congr fun t => ?_
  have h2 := tangentMap_comp_at (I := I₁) (f := fun p : N => (t, p)) x
    ((hF k).mdifferentiableAt one_ne_zero)
    (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
  rw [tangentMap_prod_right] at h2
  exact h2.symm

end General

section Euclidean

variable {n : ℕ} {K : Type*} [TopologicalSpace K]

/-- The framings are the limits of the chords that leave the centres in the direction `v`. -/
theorem tendsto_chord {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0)
    (e : EmbeddingSpace K (Orientation.euclidean n) (Orientation.euclidean n))
    (he : ∀ k, Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun p => e.1 (k, p)) 0))
    (hd : ∀ k, DifferentiableAt ℝ (fun p => e.1 (k, p)) 0) (k : K) :
    Tendsto (fun t : ℝ => t⁻¹ • (e.1 (k, t • v) - e.1 (k, 0))) (𝓝[≠] 0)
      (𝓝 ((ofEmbedding ⟨0, v⟩ hv e he).1 k).snd) := by
  have h := ((hd k).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero
  simp only [zero_add] at h
  rw [← mfderiv_eq_fderiv] at h
  exact h

/-- Round discs of the radius `r` around the points `c k` give the points `c k` with the vector
`r • v`. -/
theorem exists_roundDiscs [DiscreteTopology K] {r : ℝ} (hr : 0 < r)
    {c : K → EuclideanSpace ℝ (Fin n)} (hc : ∀ k l, k ≠ l → 2 * r ≤ dist (c k) (c l))
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ≠ 0) :
    ∃ (e : EmbeddingSpace K ((Orientation.euclidean n).restrictOpens (unitBall n))
      (Orientation.euclidean n)) (he : _), (∀ p, e.1 p = c p.1 + r • p.2.1) ∧ ∀ k,
        ((ofEmbedding ⟨⟨0, Metric.mem_ball_self one_pos⟩, v⟩ hv e he).1 k).proj = c k ∧
          ((ofEmbedding ⟨⟨0, Metric.mem_ball_self one_pos⟩, v⟩ hv e he).1 k).snd = r • v := by
  have ho := EmbeddingSpace.Sanity.isOrientedEmbedding_roundDiscs hr hc
  have hd : ∀ k (p : unitBall n), mfderiv (𝓡 n) (𝓡 n) (fun p : unitBall n => c k + r • p.1) p =
      r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n)) := fun k p => by
    have h1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin n) => c k + r • z)
        (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) p.1 :=
      ((hasFDerivAt_id _).const_smul r).const_add _
    have h2 := mfderiv_comp (I := 𝓡 n) p h1.hasMFDerivAt.mdifferentiableAt
      ((contMDiff_subtype_val (n := 1) (x := p)).mdifferentiableAt one_ne_zero)
    rw [Manifold.mfderiv_opens_subtype_val, h1.hasMFDerivAt.mfderiv] at h2
    exact h2.trans (ContinuousLinearMap.comp_id _)
  refine ⟨⟨⟨_, ho.1.continuous⟩, ho⟩, fun k => ?_, fun _ => rfl, fun k => ⟨?_, ?_⟩⟩
  · show Function.Injective (mfderiv (𝓡 n) (𝓡 n) (fun p : unitBall n => c k + r • p.1) _)
    rw [hd]
    exact smul_right_injective _ hr.ne'
  · exact (congrArg (c k + ·) (smul_zero r)).trans (add_zero _)
  · exact DFunLike.congr_fun (hd k _) v

/-- The dilation of the line by the factor two doubles the vector. -/
theorem exists_dilation :
    ∃ (e : EmbeddingSpace Unit (Orientation.euclidean 1) (Orientation.euclidean 1))
      (he : ∀ k, Function.Injective (mfderiv (𝓡 1) (𝓡 1) (fun p => e.1 (k, p)) 0)),
        (∀ p, e.1 p = (2 : ℝ) • p.2) ∧ ∀ (v : EuclideanSpace ℝ (Fin 1)) (hv : v ≠ 0),
          ((ofEmbedding ⟨0, v⟩ hv e he).1 ()).snd = (2 : ℝ) • v := by
  let L : EuclideanSpace ℝ (Fin 1) ≃L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    ContinuousLinearEquiv.smulLeft (Units.mk0 (2 : ℝ) two_ne_zero)
  have hL : L.toLinearEquiv.toLinearMap = (2 : ℝ) • LinearMap.id := rfl
  have ho := (EmbeddingSpace.Sanity.linear_isOrientedEmbedding_iff L).2 (by
    rw [hL, LinearMap.det_smul, LinearMap.det_id]
    norm_num)
  have hd : mfderiv (𝓡 1) (𝓡 1) L 0 =
      (L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) := by
    rw [mfderiv_eq_fderiv, L.fderiv]
  refine ⟨⟨⟨_, ho.1.continuous⟩, ho⟩, fun _ => ?_, fun _ => rfl, fun v _ => DFunLike.congr_fun hd v⟩
  show Function.Injective (mfderiv (𝓡 1) (𝓡 1) L 0)
  rw [hd]
  exact L.injective

end Euclidean

end Published2.FramedConfiguration.Discs.Sanity
