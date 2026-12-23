import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Interpolation
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.Strand
import Canon.Other.Proofs.Lemmas.Skein.Chebyshev.Plumbing.TrimmedChart

/-!
# The two strands of a crossing of two components

At a crossing of two components of a link each strand comes with a tube and with a parameter of
its component by an angle, which near the crossing is a quarter of the coordinate of the chart.
-/

noncomputable section

open Bundle Function Module Real Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.Skein.Plumbing

open Torus

/-- The upper strand of the crossing model. -/
def overLine (x : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  x • EuclideanSpace.single 0 1 + bend (x ^ 2) • vertical

/-- The lower strand of the crossing model. -/
def underLine (x : ℝ) : EuclideanSpace ℝ (Fin 3) := x • EuclideanSpace.single 1 1

lemma overLine_apply (x : ℝ) :
    overLine x 0 = x ∧ overLine x 1 = 0 ∧ overLine x 2 = bend (x ^ 2) := by
  simp [overLine, vertical]

lemma underLine_apply (x : ℝ) :
    underLine x 0 = 0 ∧ underLine x 1 = x ∧ underLine x 2 = 0 := by
  simp [underLine]

lemma contDiff_overLine : ContDiff ℝ ∞ overLine :=
  (contDiff_id.smul contDiff_const).add
    ((contDiff_bend.comp (contDiff_id.pow 2)).smul contDiff_const)

lemma contDiff_underLine : ContDiff ℝ ∞ underLine := contDiff_id.smul contDiff_const

lemma mem_crossingModel_iff {p : EuclideanSpace ℝ (Fin 3)} :
    p ∈ crossingModel ↔ p = overLine (p 0) ∨ p = underLine (p 1) := by
  simp only [crossingModel, mem_union, mem_ofPred_eq]
  refine or_congr ⟨fun ⟨h1, h2⟩ => ?_, fun h => ?_⟩ ⟨fun ⟨h0, h2⟩ => ?_, fun h => ?_⟩
  · obtain ⟨a, b, c⟩ := overLine_apply (p 0)
    ext k
    fin_cases k <;> simp [a, b, c, h1, h2]
  · rw [h]
    obtain ⟨a, b, c⟩ := overLine_apply (p 0)
    exact ⟨b, by rw [c, a]⟩
  · obtain ⟨a, b, c⟩ := underLine_apply (p 1)
    ext k
    fin_cases k <;> simp [a, b, c, h0, h2]
  · rw [h]
    exact ⟨(underLine_apply _).1, (underLine_apply _).2.2⟩

lemma overLine_mem_crossingModel (x : ℝ) : overLine x ∈ crossingModel :=
  mem_crossingModel_iff.2 (.inl (by rw [(overLine_apply x).1]))

lemma underLine_mem_crossingModel (x : ℝ) : underLine x ∈ crossingModel :=
  mem_crossingModel_iff.2 (.inr (by rw [(underLine_apply x).2.1]))

lemma overLine_injective : Injective overLine := fun x y h => by
  simpa [(overLine_apply _).1] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 0) h

lemma underLine_injective : Injective underLine := fun x y h => by
  simpa [(underLine_apply _).2.1] using congrArg (fun p : EuclideanSpace ℝ (Fin 3) => p 1) h

/-- An angle parameter of a closed curve that near `± 1/4` follows a given parameter at four times
the speed. -/
structure IsCircuit (u τ : ℝ → ℝ) (δ : ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ τ
  deriv_pos : ∀ θ, 0 < deriv τ θ
  eq_start : ∀ θ, |θ - 1 / 4| ≤ δ → τ θ = u (4 * θ)
  eq_end : ∀ θ, |θ - (2 * π - 1 / 4)| ≤ δ → τ θ = u (4 * (θ - 2 * π)) + 1

lemma exists_isCircuit {u : ℝ → ℝ} (hu : ContDiff ℝ ∞ u) (hu' : ∀ x, 0 < deriv u x)
    (hlt : u 1 < u (-1) + 1) : ∃ τ, ∃ e > 0, ∀ δ ≤ e, IsCircuit u τ δ := by
  have hf' : ∀ θ, 0 < deriv (fun θ => u (4 * θ)) θ := fun θ => by
    rw [deriv_comp_mul_left]
    exact smul_pos (by norm_num) (hu' _)
  have hg' : ∀ θ, 0 < deriv (fun θ => u (4 * (θ - 2 * π)) + 1) θ := fun θ => by
    rw [deriv_add_const, deriv_comp_sub_const (f := fun s => u (4 * s)), deriv_comp_mul_left]
    exact smul_pos (by norm_num) (hu' _)
  obtain ⟨τ, hτ, hτ', e, he, he1, he2⟩ := exists_increasing_interpolation
    (show (1 / 4 : ℝ) < 2 * π - 1 / 4 by linarith [two_le_pi])
    (hu.comp (contDiff_const.mul contDiff_id))
    ((hu.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))).add contDiff_const) hf' hg'
    (by norm_num; exact hlt)
  exact ⟨τ, e, he, fun δ hδ =>
    ⟨hτ, hτ', fun θ h => he1 θ (h.trans hδ), fun θ h => he2 θ (h.trans hδ)⟩⟩

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {o : ManifoldOrientation I M} {hE : finrank ℝ E = 3} {L : FramedLink I M}
  {F : EuclideanSpace ℝ (Fin 3) → M}

namespace Strand

variable {P P' : ℝ → EuclideanSpace ℝ (Fin 3)} {d d' : EuclideanSpace ℝ (Fin 3)}
  (S : Strand hE o L F P d)

lemma band_mem_support (t : ℝ) : S.band t ∈ L.support :=
  mem_iUnion.2 ⟨S.index, S.range_band ▸ mem_range_self t⟩

lemma band_proj_ne (S' : Strand hE o L F P' d') (h : S.index ≠ S'.index) (s t : ℝ) :
    (S.band s).proj ≠ (S'.band t).proj := fun e => by
  obtain ⟨a, ha⟩ : S.band s ∈ range (L.band S.index) := S.range_band ▸ mem_range_self s
  obtain ⟨b, hb⟩ : S'.band t ∈ range (L.band S'.index) := S'.range_band ▸ mem_range_self t
  exact h (L.isFramedLinkBand.injective _ _ a b (by rw [ha, hb, e])).1

/-- The velocity of the component. -/
def velocity (t : ℝ) : E := curveVelocity I (fun u => (S.band u).proj) t

/-- The derivative of the tube at the middle. -/
lemma differential_tube_apply (t s : ℝ) (w : Fin 2 → ℝ) :
    differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I S.tube (t, 0) (s, w) =
      s • S.velocity t +
        differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => S.tube (t, w)) 0 w := by
  set A := differential 𝓘(ℝ, ℝ × (Fin 2 → ℝ)) I S.tube (t, 0)
  have hd := S.contMDiff_tube.mdifferentiableAt (x := (t, (0 : Fin 2 → ℝ))) (by simp)
  have h1 : HasFDerivAt (fun u : ℝ => (u, (0 : Fin 2 → ℝ)))
      ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const _ _)
  have h2 : HasFDerivAt (fun w : Fin 2 → ℝ => (t, w))
      ((0 : (Fin 2 → ℝ) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)) 0 :=
    (hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)
  have e1 : S.velocity t = A (1, 0) := by
    rw [velocity, show (fun u => (S.band u).proj) = S.tube ∘ fun u : ℝ => (u, (0 : Fin 2 → ℝ)) from
      funext fun u => (S.tube_zero u).symm, curveVelocity,
      (hd.hasMFDerivAt.comp t h1.hasMFDerivAt).mfderiv]
    rfl
  have e2 : differential 𝓘(ℝ, Fin 2 → ℝ) I (fun w => S.tube (t, w)) 0 w = A (0, w) := by
    rw [differential, show (fun w => S.tube (t, w)) = S.tube ∘ fun w : Fin 2 → ℝ => (t, w) from
      rfl, (hd.hasMFDerivAt.comp (0 : Fin 2 → ℝ) h2.hasMFDerivAt).mfderiv]
    rfl
  rw [e2, e1, ← map_smul, ← map_add]
  simp

end Strand

/-- Strands, angle parameters and a margin for a crossing of two components. -/
structure CrossingData (hE : finrank ℝ E = 3) (o : ManifoldOrientation I M) (L : FramedLink I M)
    (F : EuclideanSpace ℝ (Fin 3) → M) where
  /-- The upper strand. -/
  over : Strand hE o L F overLine (-EuclideanSpace.single 1 1)
  /-- The lower strand. -/
  under : Strand hE o L F underLine (EuclideanSpace.single 0 1)
  index_ne : over.index ≠ under.index
  /-- The angle parameter of the upper component. -/
  overParam : ℝ → ℝ
  /-- The angle parameter of the lower component. -/
  underParam : ℝ → ℝ
  /-- The margin round the square of angles `[-1/4, 1/4]²`. -/
  margin : ℝ
  margin_pos : 0 < margin
  margin_le : margin ≤ 1 / 16
  margin_le_over : 4 * margin ≤ over.radius
  margin_le_under : 4 * margin ≤ under.radius
  isCircuit_over : IsCircuit over.param overParam margin
  isCircuit_under : IsCircuit under.param underParam margin

variable [I.Boundaryless] [T2Space M]

/-- A crossing of two components has such data in the trimmed chart. -/
theorem nonempty_crossingData {φ : EuclideanSpace ℝ (Fin 3) → M} (hφ : IsPositiveEmbedding o φ)
    {K : Set (TangentBundle I M)} (hL : AgreesWith φ K crossingModel L)
    (hne : ∀ i, φ (overLine 0) ∈ range (L.curve i) → φ 0 ∉ range (L.curve i)) :
    Nonempty (CrossingData hφ.2.2.1 o L (φ ∘ trimMap)) := by
  set hE := hφ.2.2.1
  have hF := isPositiveEmbedding_trimmed hφ
  obtain ⟨SO⟩ := nonempty_strand hE o L hF.2.1 hF.1.injective contDiff_overLine overLine_injective
    (d := -EuclideanSpace.single 1 1)
    (fun x => mem_support_trimmed hφ hL (overLine_mem_crossingModel x))
    fun x => by
      have hd : HasDerivAt overLine
          (EuclideanSpace.single 0 1 + deriv (fun x => bend (x ^ 2)) x • vertical) x := by
        have h1 := (hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        have h2 := (((contDiff_bend.comp (contDiff_id.pow 2)).differentiable (by simp) x).hasDerivAt
            |>.smul_const vertical)
        rw [one_smul] at h1
        exact h1.fun_add h2
      rw [hd.deriv, map_add, map_smul, map_neg]
      exact isPositiveFrame_triple_add_first _ (by
        simpa [vertical] using isPositiveFrame_triple_swap_last (isPositiveFrame_triple_swap_last
          (isPositiveFrame_triple_swap_last (hF.isPositiveFrame_triple hE (overLine x)))))
  obtain ⟨SU⟩ := nonempty_strand hE o L hF.2.1 hF.1.injective contDiff_underLine
    underLine_injective (d := EuclideanSpace.single 0 1)
    (fun x => mem_support_trimmed hφ hL (underLine_mem_crossingModel x))
    fun x => by
      have hd : HasDerivAt underLine (EuclideanSpace.single 1 1) x := by
        have h1 := (hasDerivAt_id x).smul_const (EuclideanSpace.single (1 : Fin 3) (1 : ℝ))
        rw [one_smul] at h1
        exact h1
      rw [hd.deriv]
      simpa [vertical] using isPositiveFrame_triple_swap_last (isPositiveFrame_triple_swap_last
        (isPositiveFrame_triple_swap_last (isPositiveFrame_triple_swap_first
          (isPositiveFrame_triple_swap_first (isPositiveFrame_triple_swap_first
            (hF.isPositiveFrame_triple hE (underLine x)))))))
  have hindex : SO.index ≠ SU.index := fun h => by
    have hb := bend_le (0 : ℝ)
    have ht : trimMap (overLine 0) = overLine 0 := trimMap_eq_self fun k => by
      obtain ⟨a, b, c⟩ := overLine_apply 0
      fin_cases k <;> simp [a, b, c, abs_of_nonneg (bend_nonneg _)] <;> linarith
    have ht' : trimMap (underLine 0) = 0 := by
      rw [show underLine 0 = 0 by simp [underLine]]
      exact trimMap_eq_self fun k => by norm_num
    obtain ⟨s, hs⟩ : SO.band (SO.param 0) ∈ range (L.band SO.index) :=
      SO.range_band ▸ mem_range_self _
    obtain ⟨t, hts⟩ : SU.band (SU.param 0) ∈ range (L.band SU.index) :=
      SU.range_band ▸ mem_range_self _
    refine hne SO.index ⟨s, ?_⟩ (h ▸ ⟨t, ?_⟩)
    · rw [FramedLink.curve, hs, SO.band_param]
      exact congrArg φ ht
    · rw [FramedLink.curve, hts, SU.band_param]
      exact congrArg φ ht'
  obtain ⟨τ, e, he, hτ⟩ := exists_isCircuit SO.contDiff_param SO.deriv_param_pos (SO.param_lt _ _)
  obtain ⟨τ', e', he', hτ'⟩ :=
    exists_isCircuit SU.contDiff_param SU.deriv_param_pos (SU.param_lt _ _)
  set δ := min (min e e') (min (1 / 16) (min (SO.radius / 4) (SU.radius / 4)))
  have h1 : δ ≤ e := (min_le_left _ _).trans (min_le_left _ _)
  have h2 : δ ≤ e' := (min_le_left _ _).trans (min_le_right _ _)
  have h3 : δ ≤ 1 / 16 := (min_le_right _ _).trans (min_le_left _ _)
  have h4 : δ ≤ SO.radius / 4 := (min_le_right _ _).trans
      ((min_le_right _ _).trans (min_le_left _ _))
  have h5 : δ ≤ SU.radius / 4 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  exact ⟨⟨SO, SU, hindex, τ, τ', δ,
    lt_min (lt_min he he') (lt_min (by norm_num)
      (lt_min (by linarith [SO.radius_pos]) (by linarith [SU.radius_pos]))),
    h3, by linarith, by linarith, hτ δ h1, hτ' δ h2⟩⟩

end Canon.Skein.Plumbing

end
