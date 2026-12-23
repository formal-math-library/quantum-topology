/-
Tests for orthonormal parallel frames of the adjoint bundle.
-/
import Canon.Gauge.ReidemeisterTorsion
import Canon.Lemmas.Gauge.ReidemeisterTorsion.SuTwoFrame
import Canon.Lemmas.Gauge.SU2
import Canon.Lemmas.Links2.Gauge.Conjugation
import Canon.Published2.GaugeTheory.ParallelFrame
import Canon.Published2.GaugeTheory.PureGauge.Sanity

/-!
# Tests for parallel frames of the adjoint bundle

The members of a parallel frame are parallel sections, independent at each point, and their number
is the dimension of the group.  Where the connection is `g⁻¹ dg`, the conjugates of an orthonormal
basis of the Lie algebra by `g` are such a frame, so that a flat unitary connection on a vector
space has one near each point.  A connection with curvature has none.
-/

namespace Published2.GaugeTheory.ParallelFrameSanity

open Gauge Set
open scoped Manifold ContDiff Matrix.Norms.L2Operator

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸}
  {A : Connection I M G} {B : LinearMap.BilinForm ℝ 𝔸} {U : Set M} {ι : Type*}

/-- Property. The members of a parallel frame, extended by zero, are parallel sections over the set
in the sense used for the Reidemeister torsion. -/
theorem indicator_mem_parallelSections {e : ι → M → 𝔸} (h : IsParallelFrameOn A B U e) (i : ι) :
    U.indicator (e i) ∈ IsReidemeisterTorsion.parallelSections A U := by
  intro x
  refine ⟨fun hx => indicator_of_notMem hx _, fun hx => ?_⟩
  have hev : U.indicator (e i) =ᶠ[nhds x] e i := by
    filter_upwards [h.isOpen.mem_nhds hx] with y hy using indicator_of_mem hy _
  have hd : MDifferentiableAt I 𝓘(ℝ, 𝔸) (e i) x :=
    ((h.contMDiffOn i).contMDiffAt (h.isOpen.mem_nhds hx)).mdifferentiableAt (by simp)
  refine ⟨?_, hd.congr_of_eventuallyEq hev, fun v => ?_⟩
  · rw [indicator_of_mem hx, ← h.span_eq x hx]
    exact Submodule.subset_span (mem_range_self i)
  · have h1 : mvfderiv I (e i) x v = e i x * A x ![v] - A x ![v] * e i x :=
      (eq_neg_of_add_eq_zero_left (h.parallel i x hx v)).trans (neg_sub _ _)
    rw [indicator_of_mem hx, hev.mfderiv_eq]
    exact h1

/-- Property. The values of an orthonormal frame at a point are linearly independent. -/
theorem linearIndependent {e : ι → M → 𝔸} (h : IsParallelFrameOn A B U e) {x : M} (hx : x ∈ U) :
    LinearIndependent ℝ fun i => e i x := by
  classical
  rw [linearIndependent_iff']
  intro s c hc i hi
  have h1 := congrArg (fun Y => B Y (e i x)) hc
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, map_zero,
    LinearMap.zero_apply, smul_eq_mul] at h1
  rw [Finset.sum_eq_single i (fun j _ hj => by rw [h.apply_ne x hx j i hj, mul_zero])
    (fun h0 => absurd hi h0), h.apply_self x hx, mul_one] at h1
  exact h1

/-- Property. The number of members of a parallel frame is the dimension of the group. -/
theorem card_eq_finrank [Fintype ι] {e : ι → M → 𝔸} (h : IsParallelFrameOn A B U e)
    (hU : U.Nonempty) :
    Fintype.card ι = Module.finrank ℝ (Submodule.span ℝ (lieAlgebra G)) := by
  obtain ⟨x, hx⟩ := hU
  rw [← h.span_eq x hx, finrank_span_eq_card (linearIndependent h hx)]

/-- Property. **A local gauge gives a parallel frame.**  If the connection is `g⁻¹ dg` on an open
set, the form `B` is invariant under conjugation by `G`, and `X` is an orthonormal basis of the Lie
algebra, then the maps `g⁻¹ X g` are an orthonormal parallel frame. -/
theorem isParallelFrameOn_of_isPureGaugeOn [CompleteSpace 𝔸]
    (hB : ∀ a ∈ G, ∀ b ∈ G, a * b = 1 → b * a = 1 → ∀ X ∈ Submodule.span ℝ (lieAlgebra G),
      ∀ Y ∈ Submodule.span ℝ (lieAlgebra G), B (b * X * a) (b * Y * a) = B X Y)
    {g : M → 𝔸} (hg : IsPureGaugeOn I G A.toFun U g) {X : ι → 𝔸}
    (hX : Submodule.span ℝ (range X) = Submodule.span ℝ (lieAlgebra G))
    (hX1 : ∀ i, B (X i) (X i) = 1) (hX0 : ∀ i j, i ≠ j → B (X i) (X j) = 0) :
    IsParallelFrameOn A B U fun i x => Ring.inverse (g x) * X i * g x := by
  have hXm : ∀ i, X i ∈ Submodule.span ℝ (lieAlgebra G) := fun i =>
    hX ▸ Submodule.subset_span (mem_range_self i)
  have hgu : ∀ x ∈ U, g x * Ring.inverse (g x) = 1 := fun x hx =>
    Ring.mul_inverse_cancel _ (hg.isUnit x hx)
  have hug : ∀ x ∈ U, Ring.inverse (g x) * g x = 1 := fun x hx =>
    Ring.inverse_mul_cancel _ (hg.isUnit x hx)
  have hgs : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ g x := fun x hx =>
    hg.contMDiffOn.contMDiffAt (hg.isOpen.mem_nhds hx)
  have hus : ∀ x ∈ U, ContMDiffAt I 𝓘(ℝ, 𝔸) ∞ (fun y => Ring.inverse (g y)) x := fun x hx => by
    obtain ⟨u, hu⟩ := hg.isUnit x hx
    have h : ContDiffAt ℝ ∞ Ring.inverse (g x) := hu ▸ contDiffAt_ringInverse ℝ u
    exact h.comp_contMDiffAt (hgs x hx)
  refine ⟨hg.isOpen, fun i x hx => ?_, fun i x hx v => ?_, fun x hx => ?_, fun x hx i => ?_,
    fun x hx i j hij => ?_⟩
  · exact (contDiff_mul.comp_contMDiffAt ((contDiff_mul.comp_contMDiffAt
      ((hus x hx).prodMk_space contMDiffAt_const)).prodMk_space (hgs x hx))).contMDiffWithinAt
  · have ha : g x * A x ![v] = 0 * g x + mvfderiv I g x v := by
      rw [hg.eq_pureGauge x hx, PureGaugeSanity.mul_pureGauge_apply (hg.isUnit x hx), zero_mul,
        zero_add]
    rw [mvfderiv_conj_apply (f := fun _ => X i) mdifferentiableAt_const
      ((hgs x hx).mdifferentiableAt (by simp)) ((hus x hx).mdifferentiableAt (by simp))
      (by filter_upwards [hg.isOpen.mem_nhds hx] with y hy using hug y hy) (hgu x hx) ha
      (by rw [mvfderiv_const, mul_zero, zero_mul, sub_zero]; rfl)]
    abel
  · have h1 : (range fun i => Ring.inverse (g x) * X i * g x) =
        LinearMap.mulLeftRight ℝ (Ring.inverse (g x), g x) '' range X := by
      rw [← range_comp]
      rfl
    rw [h1, ← Submodule.map_span, hX]
    refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun Y hY => ?_) fun Y hY => ?_
    · exact inverse_mul_mul_mem_span (hg.mem x hx) (hg.inverse_mem x hx) (hgu x hx) (hug x hx) hY
    · refine ⟨g x * Y * Ring.inverse (g x),
        inverse_mul_mul_mem_span (hg.inverse_mem x hx) (hg.mem x hx) (hug x hx) (hgu x hx) hY, ?_⟩
      show Ring.inverse (g x) * (g x * Y * Ring.inverse (g x)) * g x = Y
      rw [← mul_assoc, Ring.inverse_mul_cancel_right _ _ (hg.isUnit x hx),
        Ring.inverse_mul_cancel_left _ _ (hg.isUnit x hx)]
  · rw [hB _ (hg.mem x hx) _ (hg.inverse_mem x hx) (hgu x hx) (hug x hx) _ (hXm i) _ (hXm i), hX1]
  · rw [hB _ (hg.mem x hx) _ (hg.inverse_mem x hx) (hgu x hx) (hug x hx) _ (hXm i) _ (hXm j),
      hX0 i j hij]

/-- Property. **A flat connection has parallel frames.**  On a vector space a flat `U(n)`-connection
has an orthonormal parallel frame near each point, for every invariant inner product. -/
theorem exists_isParallelFrameOn_of_isFlat [FiniteDimensional ℝ E] {n : ℕ}
    {A : Connection 𝓘(ℝ, E) E (Matrix.unitaryGroup (Fin n) ℂ)} (hA : A.IsFlat)
    {B : LinearMap.BilinForm ℝ (Matrix (Fin n) (Fin n) ℂ)}
    (hB : IsReidemeisterTorsion.IsInvariantInnerProduct (Matrix.unitaryGroup (Fin n) ℂ) B)
    (x : E) : ∃ (r : ℕ) (U : Set E) (e : Fin r → E → Matrix (Fin n) (Fin n) ℂ),
      x ∈ U ∧ IsParallelFrameOn A B U e := by
  obtain ⟨U, g, hx, hg⟩ := PureGaugeSanity.exists_isPureGaugeOn_of_isFlat hA x
  obtain ⟨hsymm, hpos, hinv⟩ := hB
  let W := Submodule.span ℝ (lieAlgebra (Matrix.unitaryGroup (Fin n) ℂ))
  obtain ⟨v, hv⟩ := LinearMap.BilinForm.exists_orthogonal_basis (B := B.restrict W)
    ⟨fun X Y => hsymm X X.2 Y Y.2⟩
  have hlen : ∀ i, 0 < B (v i) (v i) := fun i =>
    hpos _ (v i).2 fun h0 => v.ne_zero i (Subtype.ext h0)
  let c : Fin (Module.finrank ℝ W) → ℝ := fun i => (√(B (v i) (v i)))⁻¹
  have hc : ∀ i, c i ≠ 0 := fun i => inv_ne_zero (Real.sqrt_pos.2 (hlen i)).ne'
  refine ⟨_, U, _, hx, isParallelFrameOn_of_isPureGaugeOn (X := fun i => c i • (v i : Matrix _ _ ℂ))
    (fun a ha b hb hab hba X hX Y hY => ?_) hg ?_ (fun i => ?_) fun i j hij => ?_⟩
  · have h1 : star b = a := by
      rw [← one_mul (star b), ← hab, mul_assoc, Matrix.mem_unitaryGroup_iff.1 hb, mul_one]
    rw [← h1, hinv b hb X hX Y hY]
  · have h1 : (range fun i => c i • (v i : Matrix (Fin n) (Fin n) ℂ)) =
        W.subtype '' range (v.isUnitSMul fun i => (hc i).isUnit) := by
      rw [← range_comp]
      exact congrArg range (funext fun i =>
        congrArg W.subtype (v.isUnitSMul_apply (fun i => (hc i).isUnit) i).symm)
    rw [h1, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_subtype_top]
  · rw [map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt (hlen i).le, inv_mul_cancel₀ (hlen i).ne']
  · have h1 : B (v i) (v j) = 0 := LinearMap.isOrthoᵢ_def.1 hv i j hij
    rw [map_smul, map_smul, LinearMap.smul_apply, h1, smul_zero, smul_zero]

/-- Example. For the trivial `SU(2)`-connection and the inner product `-Re tr (X Y)` the constant
maps to the matrices `i σ₃ / √2`, `i σ₂ / √2` and `i σ₁ / √2`, where `σ₁`, `σ₂`, `σ₃` are the Pauli
matrices, are an orthonormal parallel frame over every open set. -/
theorem isParallelFrameOn_trivial (hU : IsOpen U) :
    IsParallelFrameOn (Connection.trivial I M (Matrix.specialUnitaryGroup (Fin 2) ℂ))
      (IsReidemeisterTorsion.traceForm 2) U fun i _ => suTwoFrame i := by
  have h1 : ∀ i j, IsReidemeisterTorsion.traceForm 2 (suTwoFrame i) (suTwoFrame j) =
      if i = j then 1 else 0 := fun i j => by
    have h2 := congrArg Complex.re (suTwoFrame_orthonormal i j)
    refine Eq.trans ?_ (h2.trans (by split_ifs <;> simp))
    rfl
  refine ⟨hU, fun i => contMDiffOn_const, fun i x _ v => ?_, fun x _ => ?_, fun x _ i => ?_,
    fun x _ i j hij => ?_⟩
  · rw [mvfderiv_const]
    show (0 : Matrix (Fin 2) (Fin 2) ℂ) + (0 * suTwoFrame i - suTwoFrame i * 0) = 0
    rw [zero_mul, mul_zero, sub_zero, add_zero]
  · refine Submodule.span_eq_span ?_ ?_
    · rintro _ ⟨i, rfl⟩
      exact Submodule.subset_span (suTwoFrame_mem_lieAlgebra i)
    · intro Y hY
      obtain ⟨h2, h3⟩ := (mem_lieAlgebra_specialUnitaryGroup_iff Y).1 hY
      obtain ⟨a, rfl⟩ := exists_coordinates_suTwoFrame h2 h3
      exact Submodule.sum_mem _ fun i _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · rw [h1, if_pos rfl]
  · rw [h1, if_neg hij]

/-- Non-example. On the plane the `SU(2)`-connection `x X dy`, with curvature `X dx ∧ dy`, has a
parallel frame over no non-empty open set, for any matrix `X` other than zero. -/
theorem not_isParallelFrameOn_fst_smul_dy {X : Matrix (Fin 2) (Fin 2) ℂ} (hX : X ≠ 0)
    (A : Connection 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) (Matrix.specialUnitaryGroup (Fin 2) ℂ))
    (hA : ∀ p v : ℝ × ℝ, A p ![v] = (p.1 * v.2) • X)
    (B : LinearMap.BilinForm ℝ (Matrix (Fin 2) (Fin 2) ℂ)) {U : Set (ℝ × ℝ)} (hU : U.Nonempty)
    (e : ι → ℝ × ℝ → Matrix (Fin 2) (Fin 2) ℂ) : ¬ IsParallelFrameOn A B U e := by
  intro h
  obtain ⟨p, hp⟩ := hU
  have hcomm : ∀ i, e i p * X = X * e i p := fun i => by
    let C : Matrix (Fin 2) (Fin 2) ℂ →L[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
      (ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ)).flip X -
        ContinuousLinearMap.mul ℝ (Matrix (Fin 2) (Fin 2) ℂ) X
    let L := ContinuousLinearMap.smulRightL ℝ (ℝ × ℝ) (Matrix (Fin 2) (Fin 2) ℂ)
      (ContinuousLinearMap.snd ℝ ℝ ℝ)
    -- the derivative of the member `e i` of the frame
    have hf : ∀ z ∈ U, HasFDerivAt (e i) (z.1 • L (C (e i z))) z := fun z hz => by
      have h1 := (((contMDiffOn_iff_contDiffOn.1 (h.contMDiffOn i)).contDiffAt
        (h.isOpen.mem_nhds hz)).differentiableAt (by simp)).hasFDerivAt
      refine h1.congr_fderiv (ContinuousLinearMap.ext fun v => ?_)
      have h2 := h.parallel i z hz v
      rw [hA z v] at h2
      have h3 : fderiv ℝ (e i) z v = -((z.1 * v.2) • X * e i z - e i z * (z.1 * v.2) • X) :=
        eq_neg_of_add_eq_zero_left ((congrArg (· + _)
          (PureGaugeSanity.mvfderiv_vectorSpace_apply (e i) z v)).symm.trans h2)
      rw [h3]
      show _ = z.1 • v.2 • (e i z * X - X * e i z)
      rw [smul_smul, smul_sub, smul_mul_assoc, mul_smul_comm, neg_sub]
    -- its second derivative is symmetric
    have hf' : HasFDerivAt (fun z : ℝ × ℝ => z.1 • L (C (e i z))) _ p :=
      (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).smul
        ((L ∘L C).hasFDerivAt.comp p (hf p hp))
    have h1 := second_derivative_symmetric_of_eventually_of_real
      (by filter_upwards [h.isOpen.mem_nhds hp] with z hz using hf z hz) hf' (1, 0) (0, 1)
    have h2 : p.1 • (1 : ℝ) • C (p.1 • (0 : ℝ) • C (e i p)) + (1 : ℝ) • (1 : ℝ) • C (e i p) =
      p.1 • (0 : ℝ) • C (p.1 • (1 : ℝ) • C (e i p)) + (0 : ℝ) • (0 : ℝ) • C (e i p) := h1
    have h3 : C (e i p) = 0 := by simpa using h2
    exact sub_eq_zero.1 h3
  have hspan : ∀ Y ∈ lieAlgebra (Matrix.specialUnitaryGroup (Fin 2) ℂ), X * Y = Y * X := by
    intro Y hY
    have h1 : Y ∈ Submodule.span ℝ (range fun i => e i p) := by
      rw [h.span_eq p hp]
      exact Submodule.subset_span hY
    clear hY
    induction h1 using Submodule.span_induction with
    | mem Z hZ =>
      obtain ⟨i, rfl⟩ := hZ
      exact (hcomm i).symm
    | zero => rw [mul_zero, zero_mul]
    | add Z W _ _ hZ hW => rw [mul_add, add_mul, hZ, hW]
    | smul c Z _ hZ => rw [mul_smul_comm, smul_mul_assoc, hZ]
  have hmem : X ∈ SU2Rep.su2 := by
    have h1 := A.mem_lieAlgebra' (1, 0) ![(0, 1)]
    rw [show A.toFun (1, 0) ![(0, 1)] = X from (hA (1, 0) (0, 1)).trans (by simp),
      lieAlgebra_specialUnitaryGroup_two] at h1
    exact h1
  exact hX (eq_zero_of_mem_su2_of_commute hmem (hspan _ (su2Mat_mem_lieAlgebra 1 0 0))
    (hspan _ (su2Mat_mem_lieAlgebra 0 1 0)))

end Published2.GaugeTheory.ParallelFrameSanity
