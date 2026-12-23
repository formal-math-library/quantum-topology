/-
Rounding off the corner of two edges at a vertex by a small isotopy.
-/
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Linearisation
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.RoundingField
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Corner
import Canon.QuantumHyperbolic.StateSum.Proofs.Pair.Displace
import Canon.Topology.ThreeManifold.Moise.Proofs.Smoothing.SmoothTriangulation
import Canon.Lemmas.Manifold.ChartLinearChange

/-!
# Rounding off a corner

At a vertex with a regular chart two edges become, by an isotopy supported near the vertex, a set
straight at the moved points. The isotopy carries a complex of class `C¹` to one, provided on its
faces near the vertex the linearisation is affine and one linear form of it keeps a weak sign.

## Main results

* `SpineCalculus.exists_rounding`
-/

noncomputable section

open Set Filter Topology Metric Manifold3 Manifold3.Weights
open scoped Manifold ContDiff NNReal

namespace SpineCalculus

/-- Euclidean 3-space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {V : Type*} [DecidableEq V] {W : Weights M V}

/-- Two edges with a common end at which a chart is regular become straight at the moved points by
an isotopy supported near that end. It keeps complexes of class `C¹` on whose faces there the
linearisation is affine and a certain linear form of it has a weak sign. -/
theorem exists_rounding [T2Space M] [CompactSpace M] (P : VertexMaps W)
    {φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    (hφ : φ ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M) {p₀ : M} {u w₁ w₂ : V}
    (hu : W.carrier p₀ = {u}) (hp : p₀ ∈ φ.source) (hreg : W.IsRegularAt φ p₀)
    {d : V → EuclideanSpace ℝ (Fin 3)} (hdu : d u = 0) (hd₁ : d w₁ ≠ 0) (hd₂ : d w₂ ≠ 0)
    (hlin : ∀ η : ℝ, 0 < η → ∀ᶠ r in 𝓝[>] (0 : ℝ), closedBall (φ p₀) r ⊆ φ.target ∧
      φ.symm '' closedBall (φ p₀) r ⊆ W.openStar {u} ∧
      ∀ y ∈ closedBall (φ p₀) r, ∀ z ∈ closedBall (φ p₀) r,
        ‖(φ p₀ + W.linearMapAt d u (φ.symm y) - y) -
          (φ p₀ + W.linearMapAt d u (φ.symm z) - z)‖ ≤ η * ‖y - z‖)
    (hw₁ : w₁ ≠ u) (hw₂ : w₂ ≠ u) (hw : w₁ ≠ w₂) (hf₁ : ({u, w₁} : Finset V) ∈ W.faces)
    (hf₂ : ({u, w₂} : Finset V) ∈ W.faces) {O : Set M} (hO : O ∈ 𝓝 p₀)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    ∃ (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) (S : Set M) (Ψ : M ≃ₜ M),
      IsCompact S ∧ S ∈ 𝓝 p₀ ∧ S ⊆ O ∩ W.openStar {u} ∧ (∀ p ∉ S, Ψ p = p) ∧
      Canon.IsIsotopicToIdRel Sᶜ Ψ ∧
      (∀ p ∈ S, p ∈ W.closedFace ({u, w₁} : Finset V) ∪ W.closedFace ({u, w₂} : Finset V) →
        IsStraightAt (Ψ '' (W.closedFace ({u, w₁} : Finset V) ∪
          W.closedFace ({u, w₂} : Finset V))) (Ψ p)) ∧
      ∀ (R : Geometry.SimplicialComplex ℝ E) (h : E → M),
        Canon.IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R h →
        (∀ s ∈ R.faces, ∀ x ∈ convexHull ℝ (s : Set E), h x ∈ S →
          ∃ a : E →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3),
            (∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x, W.linearMapAt d u (h y) = a y) ∧
            ((∀ y ∈ convexHull ℝ (s : Set E), 0 ≤ ℓ (a y)) ∨
              ∀ y ∈ convexHull ℝ (s : Set E), ℓ (a y) ≤ 0)) →
        Canon.IsC1Complex (IsManifold.maximalAtlas (𝓡 3) ∞ M) R (Ψ ∘ h) := by
  classical
  set lin : M → R3 := W.linearMapAt d u
  set X : Set M := W.closedFace ({u, w₁} : Finset V) ∪ W.closedFace ({u, w₂} : Finset V)
  have hp₁ : ∀ w : V, p₀ ∈ W.closedFace ({u, w} : Finset V) := fun w =>
    show W.carrier p₀ ⊆ ({u, w} : Finset V) from hu ▸ Finset.singleton_subset_iff.2 (by simp)
  have hz : ∀ w : V, w ≠ u → W.weight w p₀ = 0 := fun w hw =>
    weight_eq_zero (by simp [hu, hw])
  -- the second direction is no positive multiple of the first
  have hnot : ∀ c : ℝ, 0 < c → d w₂ ≠ c • d w₁ := by
    intro c hc heq
    obtain ⟨r, ⟨-, -, hlip⟩, hr : 0 < r⟩ :=
      ((hlin (1 / 2) (by norm_num)).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    obtain ⟨c₁, hc₁, hc₁τ, hc₁inv⟩ := exists_edgePoint hw₁ hf₁
    obtain ⟨c₂, hc₂, hc₂τ, hc₂inv⟩ := exists_edgePoint hw₂ hf₂
    have hN : φ.source ∩ φ ⁻¹' closedBall (φ p₀) r ∈ 𝓝 p₀ := inter_mem (φ.open_source.mem_nhds hp)
      ((φ.continuousAt hp).preimage_mem_nhds (closedBall_mem_nhds _ hr))
    have h₁ := hc₁ 0 (left_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, show c₁ 0 = p₀ from hz w₁ hw₁ ▸ hc₁inv p₀ (hp₁ w₁)] at h₁
    have h₂ := hc₂ 0 (left_mem_Icc.2 zero_le_one)
    rw [ContinuousWithinAt, show c₂ 0 = p₀ from hz w₂ hw₂ ▸ hc₂inv p₀ (hp₁ w₂)] at h₂
    have hmul : Tendsto (fun τ : ℝ => c * τ) (𝓝[>] 0) (𝓝[Icc (0 : ℝ) 1] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · simpa using ((continuous_const_mul c).tendsto 0).mono_left nhdsWithin_le_nhds
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / c by positivity)] with τ hτ
        exact ⟨mul_nonneg hc.le hτ.1.le, by
          have := mul_lt_mul_of_pos_left hτ.2 hc
          rw [mul_one_div_cancel hc.ne'] at this
          exact this.le⟩
    have hev : ∀ᶠ τ in 𝓝[>] (0 : ℝ), c * τ ∈ Icc (0 : ℝ) 1 ∧
        c₁ (c * τ) ∈ φ.source ∩ φ ⁻¹' closedBall (φ p₀) r ∧ τ ∈ Icc (0 : ℝ) 1 ∧
        c₂ τ ∈ φ.source ∩ φ ⁻¹' closedBall (φ p₀) r ∧ 0 < τ := by
      filter_upwards [hmul.eventually self_mem_nhdsWithin, (h₁.comp hmul).eventually hN,
        Icc_mem_nhdsGT (zero_lt_one' ℝ),
        (h₂.mono_left (nhdsWithin_le_iff.2 (Icc_mem_nhdsGT (zero_lt_one' ℝ)))).eventually hN,
        self_mem_nhdsWithin] with τ h1 h2 h3 h4 h5
      exact ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨τ, hτ₁, hy, hτ₂, hy', hτ⟩ := hev.exists
    simp only [mem_inter_iff, mem_preimage] at hy hy'
    have hlin' : lin (c₁ (c * τ)) = lin (c₂ τ) := by
      simp only [lin]
      rw [linearMapAt_edge hdu hw₁ hf₁ (hc₁τ _ hτ₁).1, linearMapAt_edge hdu hw₂ hf₂ (hc₂τ _ hτ₂).1,
        (hc₁τ _ hτ₁).2, (hc₂τ _ hτ₂).2, heq, smul_smul, mul_comm]
    have h := hlip _ hy.2 _ hy'.2
    rw [φ.left_inv hy.1, φ.left_inv hy'.1] at h
    change ‖φ p₀ + lin (c₁ (c * τ)) - _ - (φ p₀ + lin (c₂ τ) - _)‖ ≤ _ at h
    rw [hlin', sub_sub_sub_cancel_left, norm_sub_rev] at h
    have h0 : ‖φ (c₁ (c * τ)) - φ (c₂ τ)‖ = 0 := by
      nlinarith [norm_nonneg (φ (c₁ (c * τ)) - φ (c₂ τ))]
    have hpt := φ.injOn hy.1 hy'.1 (sub_eq_zero.1 (norm_eq_zero.1 h0))
    have hw0 : W.weight w₂ (c₁ (c * τ)) = 0 :=
      weight_eq_zero fun h => by simpa [hw₂, hw.symm] using (hc₁τ _ hτ₁).1 h
    rw [hpt, (hc₂τ _ hτ₂).2] at hw0
    exact hτ.ne' hw0
  obtain ⟨δ₀, η₀, hδ₀, hη₀, hfield⟩ := exists_roundingField
  obtain ⟨A, δ', c, hδ', hc, hA₁, hA₂⟩ := exists_normalForm hd₁ hd₂ hnot hδ₀
  obtain ⟨ε₁, Q₁, hε₁, hε₁', hQ₁, hQ₁φ⟩ := exists_edgeCurve P hu hreg hw₁ hf₁
  obtain ⟨ε₂, Q₂, hε₂, hε₂', hQ₂, hQ₂φ⟩ := exists_edgeCurve P hu hreg hw₂ hf₂
  set φ' := φ.trans A.toHomeomorph.toOpenPartialHomeomorph
  have hφ' : φ' ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M :=
    Manifold.trans_continuousLinearEquiv_mem_maximalAtlas hφ A
  have hsrc : φ'.source = φ.source := by simp [φ']
  have happ : ∀ z, φ' z = A (φ z) := fun z => rfl
  have hsymm : ∀ y, φ'.symm y = φ.symm (A.symm y) := fun y => rfl
  set q₀ := A (φ p₀)
  set K : ℝ := 3 * (‖(A.symm : R3 →L[ℝ] R3)‖ + 1)
  set N : Set M := O ∩ {q | W.weight w₁ q < ε₁} ∩ {q | W.weight w₂ q < ε₂}
  have hN : N ∈ 𝓝 p₀ := inter_mem (inter_mem hO
      ((isOpen_lt (W.continuous_weight w₁) continuous_const).mem_nhds
        (show W.weight w₁ p₀ < ε₁ by rwa [hz w₁ hw₁])))
    ((isOpen_lt (W.continuous_weight w₂) continuous_const).mem_nhds
      (show W.weight w₂ p₀ < ε₂ by rwa [hz w₂ hw₂]))
  obtain ⟨ρ₁, hρ₁, hρ₁ball⟩ : ∃ ρ > 0, closedBall q₀ ρ ⊆ φ'.target ∩ φ'.symm ⁻¹' N :=
    nhds_basis_closedBall.mem_iff.1 (inter_mem
      (φ'.open_target.mem_nhds (φ'.map_source (hsrc.symm ▸ hp)))
      ((φ'.continuousAt_symm (φ'.map_source (hsrc.symm ▸ hp))).preimage_mem_nhds
        ((φ'.left_inv (hsrc.symm ▸ hp)).symm ▸ hN)))
  set η := η₀ / (‖(A : R3 →L[ℝ] R3)‖ * ‖(A.symm : R3 →L[ℝ] R3)‖ + 1)
  obtain ⟨ρ₀, hρ₀, hball⟩ := (nhdsGT_basis (0 : ℝ)).eventually_iff.1
    (hlin η (by positivity))
  set r := min (ρ₁ / 3) (ρ₀ / (2 * K))
  have hK : 0 < K := by positivity
  have hr : 0 < r := by positivity
  obtain ⟨hρt, hρstar, hρlip⟩ := hball (show K * r ∈ Ioo (0 : ℝ) ρ₀ from ⟨by positivity, by
    calc K * r ≤ K * (ρ₀ / (2 * K)) := by gcongr; exact min_le_right _ _
      _ = ρ₀ / 2 := by field_simp
      _ < ρ₀ := half_lt_self hρ₀⟩)
  have hr3 : 3 * r ≤ ρ₁ := by linarith [min_le_left (ρ₁ / 3) (ρ₀ / (2 * K))]
  have hsub : ∀ y ∈ closedBall q₀ (3 * r), y ∈ φ'.target ∧ φ'.symm y ∈ N ∧
      A.symm y ∈ closedBall (φ p₀) (K * r) := fun y hy => by
    have h := hρ₁ball (closedBall_subset_closedBall hr3 hy)
    refine ⟨h.1, h.2, mem_closedBall.2 ?_⟩
    rw [mem_closedBall, dist_eq_norm] at hy
    calc dist (A.symm y) (φ p₀) = ‖A.symm (y - q₀)‖ := by
          rw [dist_eq_norm, map_sub, A.symm_apply_apply]
      _ ≤ ‖(A.symm : R3 →L[ℝ] R3)‖ * (3 * r) :=
          ((A.symm : R3 →L[ℝ] R3).le_opNorm _).trans (by gcongr)
      _ ≤ K * r := by
          rw [show ‖(A.symm : R3 →L[ℝ] R3)‖ * (3 * r) = 3 * ‖(A.symm : R3 →L[ℝ] R3)‖ * r by ring]
          exact mul_le_mul_of_nonneg_right (by simp [K]) hr.le
  set e : R3 → R3 := fun q => q₀ + A (lin (φ'.symm q)) - q
  have he : ∀ z ∈ φ.source, e (φ' z) = q₀ + A (lin z) - φ' z := fun z hz => by
    simp only [e, φ'.left_inv (hsrc.symm ▸ hz)]
  have he₀ : e q₀ = 0 := by
    rw [show q₀ = φ' p₀ from rfl, he p₀ hp, show lin p₀ = 0 from ?_, map_zero, add_zero]
    · exact sub_self _
    · rw [show lin p₀ = W.linearMapAt d u p₀ from rfl,
        linearMapAt_edge hdu hw₁ hf₁ (hp₁ w₁), hz w₁ hw₁, zero_smul]
  have helip : ∀ y ∈ closedBall q₀ (3 * r), ∀ z ∈ closedBall q₀ (3 * r),
      ‖e y - e z‖ ≤ η₀ * ‖y - z‖ := by
    intro y hy z hz
    have herr : e y - e z = A ((φ p₀ + lin (φ.symm (A.symm y)) - A.symm y) -
        (φ p₀ + lin (φ.symm (A.symm z)) - A.symm z)) := by
      simp only [e, q₀, hsymm, map_sub, map_add, A.apply_symm_apply]
    rw [herr]
    calc ‖A ((φ p₀ + lin (φ.symm (A.symm y)) - A.symm y) -
          (φ p₀ + lin (φ.symm (A.symm z)) - A.symm z))‖
        ≤ ‖(A : R3 →L[ℝ] R3)‖ * (η * ‖A.symm y - A.symm z‖) :=
          ((A : R3 →L[ℝ] R3).le_opNorm _).trans (mul_le_mul_of_nonneg_left
            (hρlip _ (hsub y hy).2.2 _ (hsub z hz).2.2) (norm_nonneg _))
      _ ≤ ‖(A : R3 →L[ℝ] R3)‖ * (η * (‖(A.symm : R3 →L[ℝ] R3)‖ * ‖y - z‖)) := by
          gcongr
          rw [← map_sub]
          exact (A.symm : R3 →L[ℝ] R3).le_opNorm _
      _ = η * (‖(A : R3 →L[ℝ] R3)‖ * ‖(A.symm : R3 →L[ℝ] R3)‖) * ‖y - z‖ := by ring
      _ ≤ η₀ * ‖y - z‖ := by
          gcongr
          calc η * (‖(A : R3 →L[ℝ] R3)‖ * ‖(A.symm : R3 →L[ℝ] R3)‖)
              ≤ η * (‖(A : R3 →L[ℝ] R3)‖ * ‖(A.symm : R3 →L[ℝ] R3)‖ + 1) :=
                mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)
            _ = η₀ := div_mul_cancel₀ _ (by positivity)
  obtain ⟨β, g, hβ, hg, hβ1, hβ0, hDlip⟩ := hfield q₀ r hr
  set ex : R3 := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set ey : R3 := EuclideanSpace.single (1 : Fin 3) (1 : ℝ)
  set D : R3 → R3 := fun q => β q •
    (e q + (δ' * (g ((q + e q - q₀) 0) - |(q + e q - q₀) 0|)) • ey)
  have hD : LipschitzWith (1 / 2 : ℝ≥0) D := hDlip e δ' hδ' he₀ helip
  have hzero : ∀ q ∉ closedBall q₀ (2 * r), D q = 0 := fun q hq => by simp [D, hβ0 q hq]
  have hAt : closedBall q₀ (2 * r) ⊆ φ'.target := fun y hy =>
    (hsub y (closedBall_subset_closedBall (by linarith) hy)).1
  obtain ⟨Ψ, hΨid, hΨ, hiso, -⟩ := exists_homeomorph_isotopic_displacement φ'
    (isCompact_closedBall _ _) hAt hD (by norm_num) hzero (X := (∅ : Set M))
    (Or.inl (disjoint_empty _))
  set S := φ'.symm '' closedBall q₀ (2 * r)
  have hS : ∀ p ∈ S, p ∈ φ.source ∧ φ' p ∈ closedBall q₀ (2 * r) ∧ p ∈ N ∧
      p ∈ W.openStar {u} := by
    rintro _ ⟨y, hy, rfl⟩
    have h := hsub y (closedBall_subset_closedBall (by linarith) hy)
    refine ⟨hsrc ▸ φ'.map_target h.1, by rwa [φ'.right_inv h.1], h.2.1, ?_⟩
    rw [hsymm]
    exact hρstar (mem_image_of_mem _ h.2.2)
  -- the moved points in the chart
  have hform : ∀ z ∈ φ.source, φ' (Ψ z) = φ' z + β (φ' z) •
      ((q₀ + A (lin z) - φ' z) + (δ' * (g (A (lin z) 0) - |A (lin z) 0|)) • ey) := fun z hz => by
    rw [(hΨ z (hsrc.symm ▸ hz)).2]
    simp only [D, he z hz, add_sub_cancel, add_sub_cancel_left]
  -- straightness on the open edges
  have hint : ∀ w, w ≠ u → ({u, w} : Finset V) ∈ W.faces → d w ≠ 0 → ∀ (ε : ℝ) (Q : ℝ → R3),
      ε ≤ 1 → ContDiffOn ℝ ∞ Q (Ioo (-ε) ε) →
      (∀ q ∈ W.closedFace ({u, w} : Finset V), W.weight w q < ε → φ q = Q (W.weight w q)) →
      W.closedFace ({u, w} : Finset V) ⊆ X → ∀ p ∈ S, p ∈ W.closedFace ({u, w} : Finset V) →
      0 < W.weight w p → W.weight w p < ε →
      (∀ᶠ z in 𝓝 p, z ∈ X → z ∈ W.closedFace ({u, w} : Finset V)) →
      IsStraightAt (Ψ '' X) (Ψ p) := by
    intro w hwu hf hdw ε Q hε hQ hQφ hwX p hpS hpe hpos hlt hloc
    set a := A (d w)
    set τ₀ := W.weight w p
    set γ : ℝ → R3 := fun τ => A (Q τ) + β (A (Q τ)) •
      ((q₀ + τ • a - A (Q τ)) + (δ' * (g (τ * a 0) - τ * |a 0|)) • ey)
    have hAQ : ContDiffOn ℝ ∞ (fun τ => A (Q τ)) (Ioo (-ε) ε) := A.contDiff.comp_contDiffOn hQ
    have hγ : ContDiffOn ℝ ∞ γ (Ioo (-ε) ε) :=
      hAQ.add ((hβ.comp_contDiffOn hAQ).smul (((contDiffOn_const.add
        (contDiffOn_id.smul contDiffOn_const)).sub hAQ).add (((contDiff_const.mul
          ((hg.comp (contDiff_id.mul contDiff_const)).sub
            (contDiff_id.mul contDiff_const))).contDiffOn).smul contDiffOn_const)))
    have hpt : ∀ z ∈ W.closedFace ({u, w} : Finset V), z ∈ φ.source → W.weight w z < ε →
        φ' z = A (Q (W.weight w z)) ∧ φ' (Ψ z) = γ (W.weight w z) := fun z hzf hzs hzε => by
      have h1 : φ' z = A (Q (W.weight w z)) := by rw [happ, hQφ z hzf hzε]
      refine ⟨h1, ?_⟩
      rw [hform z hzs, show A (lin z) = W.weight w z • a by
          rw [show lin z = W.weight w z • d w from linearMapAt_edge hdu hwu hf hzf, map_smul],
        h1, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (W.weight_nonneg w z)]
    have hτI : τ₀ ∈ Ioo (-ε) ε := ⟨by linarith, hlt⟩
    have h1 : τ₀ < 1 := by linarith
    obtain ⟨cw, hcw, hcwτ, hcwinv⟩ := exists_edgePoint hwu hf
    have hct : ContinuousAt cw τ₀ := hcw.continuousAt (Icc_mem_nhds hpos h1)
    rw [ContinuousAt, hcwinv p hpe] at hct
    obtain ⟨hps, hpb, -, -⟩ := hS p hpS
    refine isStraightAt_image_edge hφ' hwu hf hwX hpe ⟨hpos, h1⟩ hloc Ψ
      (hΨ p (hsrc.symm ▸ hps)).1 isOpen_Ioo hτI hγ ?_ ?_
    · intro h0
      have hd := ((hγ.contDiffAt (isOpen_Ioo.mem_nhds hτI)).differentiableAt (by simp)).hasDerivAt
      rw [h0] at hd
      have ha : a ≠ 0 := fun h => hdw (A.map_eq_zero_iff.1 h)
      have hpo : ∀ᶠ z in 𝓝 p, z ∈ φ.source ∧ φ' z ∈ closedBall q₀ (3 * r) ∧ W.weight w z < ε := by
        filter_upwards [φ.open_source.mem_nhds hps,
          (φ'.continuousAt (hsrc.symm ▸ hps)).preimage_mem_nhds
            (isOpen_ball.mem_nhds (show φ' p ∈ ball q₀ (3 * r) from
              closedBall_subset_ball (by linarith) hpb)),
          (W.continuous_weight w).continuousAt.eventually_lt continuousAt_const hlt]
          with z h1 h2 h3
        exact ⟨h1, ball_subset_closedBall h2, h3⟩
      have hsmall := (hasDerivAt_iff_isLittleO.1 hd).def
        (show 0 < ‖a‖ / (4 * (1 + η₀)) by positivity)
      obtain ⟨τ, ⟨⟨⟨hz₁, hz₂, hz₃⟩, hτ01⟩, hsm⟩, hne⟩ :=
        ((((hct.eventually hpo).and (Icc_mem_nhds hpos h1)).and hsmall).filter_mono
          nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin (a := τ₀) (s := {τ₀}ᶜ))).exists
      obtain ⟨hcf, hcτ⟩ := hcwτ τ hτ01
      have hp3 : φ' p ∈ closedBall q₀ (3 * r) :=
        closedBall_subset_closedBall (by linarith) hpb
      obtain ⟨hQz, hγz⟩ := hpt _ hcf hz₁ hz₃
      obtain ⟨hQp, hγp⟩ := hpt p hpe hps hlt
      rw [hcτ] at hQz hγz
      have hez := he _ hz₁
      have hep := he p hps
      rw [show lin (cw τ) = W.weight w (cw τ) • d w from linearMapAt_edge hdu hwu hf hcf, hcτ,
        map_smul] at hez
      rw [show lin p = τ₀ • d w from linearMapAt_edge hdu hwu hf hpe, map_smul] at hep
      set X₁ := φ' (cw τ)
      set X₀ := φ' p
      have hlow : |τ - τ₀| * ‖a‖ ≤ (1 + η₀) * ‖X₁ - X₀‖ := by
        rw [← Real.norm_eq_abs, ← norm_smul,
          show (τ - τ₀) • a = (X₁ - X₀) + (e X₁ - e X₀) by rw [hez, hep]; module]
        refine (norm_add_le _ _).trans ?_
        linarith [helip _ hz₂ _ hp3]
      have hup : ‖X₁ - X₀‖ / 2 ≤ ‖γ τ - γ τ₀‖ := by
        rw [← hγz, ← hγp, (hΨ _ (hsrc.symm ▸ hz₁)).2, (hΨ p (hsrc.symm ▸ hps)).2]
        have h2 := hD.norm_sub_le X₁ X₀
        have h3 : ‖X₁ - X₀‖ ≤ ‖X₁ + D X₁ - (X₀ + D X₀)‖ + ‖D X₁ - D X₀‖ := by
          refine le_trans (le_of_eq ?_) (norm_sub_le _ _)
          congr 1
          abel
        push_cast at h2
        linarith
      simp only [smul_zero, sub_zero, Real.norm_eq_abs] at hsm
      have hpos' : 0 < |τ - τ₀| * ‖a‖ :=
        mul_pos (abs_pos.2 (sub_ne_zero.2 hne)) (norm_pos_iff.2 ha)
      have h := mul_le_mul_of_nonneg_left (hup.trans hsm) (show 0 ≤ 2 * (1 + η₀) by positivity)
      have h' : 2 * (1 + η₀) * (‖a‖ / (4 * (1 + η₀)) * |τ - τ₀|) = |τ - τ₀| * ‖a‖ / 2 := by
        field_simp
        ring
      linarith
    · filter_upwards [φ.open_source.mem_nhds hps,
        (W.continuous_weight w).continuousAt.eventually_lt continuousAt_const hlt]
        with z h1 h2 hzf
      exact (hpt z hzf h1 h2).2
  have hS₀ : S ∈ 𝓝 p₀ := by
    refine mem_of_superset (inter_mem (φ'.open_source.mem_nhds (hsrc.symm ▸ hp))
      ((φ'.continuousAt (hsrc.symm ▸ hp)).preimage_mem_nhds
        (closedBall_mem_nhds (φ' p₀) (show 0 < 2 * r by positivity)))) fun z hz =>
      ⟨φ' z, hz.2, φ'.left_inv hz.1⟩
  refine ⟨(EuclideanSpace.proj (0 : Fin 3)).comp (A : R3 →L[ℝ] R3), S, Ψ,
    (isCompact_closedBall _ _).image_of_continuousOn (φ'.continuousOn_symm.mono hAt), hS₀,
    fun p hp => ⟨(hS p hp).2.2.1.1.1, (hS p hp).2.2.2⟩, hΨid, hiso, fun p hpS hpX => ?_,
    fun R h hh hR => ?_⟩
  · obtain ⟨-, -, ⟨⟨-, hp1 : W.weight w₁ p < ε₁⟩, hp2 : W.weight w₂ p < ε₂⟩, -⟩ := hS p hpS
    by_cases hpp : p = p₀
    · subst hpp
      set γ : ℝ → R3 := fun σ => q₀ + σ • ex + (δ' * g σ) • ey
      have hγ : ContDiff ℝ ∞ γ := (contDiff_const.add (contDiff_id.smul contDiff_const)).add
        ((contDiff_const.mul hg).smul contDiff_const)
      refine isStraightAt_image_corner hφ' hw₁ hw₂ hw hf₁ hf₂ subset_rfl hu
        (Eventually.of_forall fun _ h => h) Ψ (hΨ p (hsrc.symm ▸ hp)).1 hγ ?_ hc ?_ ?_
      · intro h0
        have hd := (hγ.differentiable (by simp)).differentiableAt.hasDerivAt (x := (0 : ℝ))
        rw [h0] at hd
        have h1 := (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
          (0 : ℝ) hd
        have h2 : HasDerivAt (fun σ : ℝ => q₀ 0 + σ) 1 0 := (hasDerivAt_id (0 : ℝ)).const_add _
        have h3 : ((EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ) ∘ γ) = fun σ => q₀ 0 + σ := by
          funext σ
          simp [γ, ex, ey]
        rw [h3, map_zero] at h1
        exact one_ne_zero (h2.unique h1)
      all_goals
        filter_upwards [φ.open_source.mem_nhds hp,
          (φ'.continuousAt (hsrc.symm ▸ hp)).preimage_mem_nhds (closedBall_mem_nhds (φ' p) hr)]
          with z hzs hzb hzf
        rw [hform z hzs, hβ1 (φ' z) hzb, one_smul]
      · rw [show lin z = W.weight w₁ z • d w₁ from linearMapAt_edge hdu hw₁ hf₁ hzf, map_smul,
          hA₁]
        simp only [γ, PiLp.smul_apply, PiLp.add_apply, PiLp.neg_apply, PiLp.single_apply,
          ex, ey, smul_eq_mul]
        simp [abs_of_nonneg (W.weight_nonneg w₁ z)]
        module
      · rw [show lin z = W.weight w₂ z • d w₂ from linearMapAt_edge hdu hw₂ hf₂ hzf, map_smul,
          hA₂]
        simp only [γ, PiLp.smul_apply, PiLp.add_apply, PiLp.single_apply, ex, ey, smul_eq_mul]
        simp [abs_of_nonneg (mul_nonneg (W.weight_nonneg w₂ z) hc.le), mul_comm c]
        module
    · have hposi : ∀ w, w ≠ u → ({u, w} : Finset V) ∈ W.faces →
          p ∈ W.closedFace ({u, w} : Finset V) → 0 < W.weight w p := fun w hwu hf hpe => by
        refine (W.weight_nonneg w p).lt_of_ne' fun h0 => hpp ?_
        obtain ⟨cw, -, -, hinv⟩ := exists_edgePoint hwu hf
        rw [← hinv p hpe, h0, ← hz w hwu, hinv p₀ (hp₁ w)]
      have hone : ∀ w w', w ≠ u → w ≠ w' → 0 < W.weight w p →
          ∀ᶠ z in 𝓝 p, z ∉ W.closedFace ({u, w'} : Finset V) := fun w w' hwu hww hwp => by
        refine (isClosed_closedFace _).isOpen_compl.mem_nhds fun h => ?_
        simpa [hwu, hww] using h (W.mem_carrier.2 hwp)
      rcases hpX with hpe | hpe
      · refine hint w₁ hw₁ hf₁ hd₁ ε₁ Q₁ hε₁' hQ₁ hQ₁φ subset_union_left p hpS hpe
          (hposi w₁ hw₁ hf₁ hpe) hp1 ?_
        filter_upwards [hone w₁ w₂ hw₁ hw (hposi w₁ hw₁ hf₁ hpe)] with z h1 h2
        exact h2.resolve_right h1
      · refine hint w₂ hw₂ hf₂ hd₂ ε₂ Q₂ hε₂' hQ₂ hQ₂φ subset_union_right p hpS hpe
          (hposi w₂ hw₂ hf₂ hpe) hp2 ?_
        filter_upwards [hone w₂ w₁ hw₂ hw.symm (hposi w₂ hw₂ hf₂ hpe)] with z h1 h2
        exact h2.resolve_left h1
  · refine hh.displace isC1Atlas_maximalAtlas hφ' (isCompact_closedBall _ _) hAt hD (by norm_num)
      hzero hΨid hΨ fun s hs x hx hxs hxA => ?_
    obtain ⟨a, ha, hsign⟩ := hR s hs x hx ⟨φ' (h x), hxA, φ'.left_inv hxs⟩
    obtain ⟨A', hA', -⟩ := hh.strict φ' hφ' s hs x hx hxs
    set a' : E →ᴬ[ℝ] R3 := (A : R3 →L[ℝ] R3).toContinuousAffineMap.comp a
    set x' : E →ᴬ[ℝ] ℝ :=
      (EuclideanSpace.proj (0 : Fin 3) : R3 →L[ℝ] ℝ).toContinuousAffineMap.comp a'
    obtain ⟨m, hm, hmx⟩ : ∃ m : ℝ → ℝ, ContDiff ℝ ∞ m ∧
        ∀ y ∈ convexHull ℝ (s : Set E), m (x' y) = δ' * (g (x' y) - |x' y|) := by
      rcases hsign with h' | h'
      · exact ⟨fun t => δ' * (g t - t), contDiff_const.mul (hg.sub contDiff_id),
          fun y hy => by rw [abs_of_nonneg (show 0 ≤ x' y from h' y hy)]⟩
      · exact ⟨fun t => δ' * (g t + t), contDiff_const.mul (hg.add contDiff_id),
          fun y hy => by rw [abs_of_nonpos (show x' y ≤ 0 from h' y hy), sub_neg_eq_add]⟩
    have h1 := (((Canon.StrictWithin.const q₀ _ x).add
      (Canon.StrictWithin.of_affine a' _ x)).sub hA').add
        (((Canon.StrictWithin.of_affine x' (convexHull ℝ (s : Set E)) x).comp_strict hx
          (g := fun t : ℝ => m t • ey) ((hm.smul contDiff_const).contDiffAt.hasStrictFDerivAt
            (by simp))))
    have h2 := hA'.comp_strict hx (g := β) (hβ.contDiffAt.hasStrictFDerivAt (by simp))
    obtain ⟨B, hB⟩ := h2.smul h1 hx
    have hsrc' : ∀ᶠ y in 𝓝[convexHull ℝ (s : Set E)] x, h y ∈ φ'.source :=
      ((hh.continuousOn.mono (R.convexHull_subset_space hs)) x hx).eventually
        (φ'.open_source.mem_nhds hxs)
    refine ⟨B, hB.congr_of_eqOn (inter_mem (inter_mem ha hsrc') self_mem_nhdsWithin)
      fun y hy => ?_⟩
    obtain ⟨⟨hya : lin (h y) = a y, hys : h y ∈ φ'.source⟩, hyh⟩ := hy
    show D (φ' (h y)) = _
    simp only [D, he _ (hsrc ▸ hys), hya, add_sub_cancel, add_sub_cancel_left, hmx y hyh]
    rfl

end SpineCalculus

end
