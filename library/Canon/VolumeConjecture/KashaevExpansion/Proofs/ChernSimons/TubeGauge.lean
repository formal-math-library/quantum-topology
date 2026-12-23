/-
A gauge with values in one coset near a closed geodesic or a filling torus.
-/
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.GaugeExistence
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.TubeScalar

/-!
# Gauges around a compact set

On a compact manifold with a lift of its group, a compact set `C` met only by the powers of one
element `A` among its translates has a neighbourhood, invariant under `A`, on which some gauge
takes its values in one coset `h B`; there the diagonal entry of `h⁻¹ g` has a logarithm that `A`
moves by a constant.  The first column is a multiple of an eigenvector of `A` near `C`, with the
scalar `exp (κ ℓ)`, `ℓ` the mean exponent of the translates, and is made nowhere zero by generic
bumps away from the translates of `C`.

## Main results

* `VolumeConjecture.Expansion.exists_tubeColumn`
* `VolumeConjecture.Expansion.exists_tubeGauge`
-/

noncomputable section

open Matrix Set Filter Topology Metric MeasureTheory
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace SpineCalculus.InfinitesimalRigidity

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {L : S.Γ →* SL(2, ℂ)}

/-- **The first column**: an equivariant nowhere vanishing field that near `C` is the exponential
of a function moved by a constant times an eigenvector of `A`. -/
theorem exists_tubeColumn [CompactSpace X] (hL : ∀ γ, moebius (L γ) = γ) {C : Set UpperHalfSpace}
    (hC : IsCompact C) (hne : C.Nonempty) {A : S.Γ}
    (hsep : ∀ δ : S.Γ, ∀ q ∈ C, δ • q ∈ C → δ ∈ Subgroup.zpowers A) {h : SL(2, ℂ)} {a : ℂ}
    (ha : a ≠ 0)
    (heig : (L A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(h 0 0 : ℂ), h 1 0] =
      a • ![(h 0 0 : ℂ), h 1 0]) :
    ∃ (v : ℂ × ℝ → Fin 2 → ℂ) (W : Set UpperHalfSpace) (κ : ℂ) (l : ℂ × ℝ → ℂ),
      (∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ v y) ∧ (∀ p, v (coords p) ≠ 0) ∧
      (∀ (γ : S.Γ) p,
        v (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (coords p)) ∧
      IsOpen W ∧ C ⊆ W ∧ (∀ δ ∈ Subgroup.zpowers A, ∀ q ∈ W, δ • q ∈ W) ∧
      (∀ δ : S.Γ, ∀ q ∈ W, δ • q ∈ W → δ ∈ Subgroup.zpowers A) ∧
      (∀ q ∈ W, ContDiffAt ℝ ∞ l (coords q)) ∧
      ∀ q ∈ W, v (coords q) = Complex.exp (l (coords q)) • ![(h 0 0 : ℂ), h 1 0] ∧
        l (coords (A • q)) = l (coords q) + κ := by
  classical
  have hor : ∀ γ ∈ S.Γ, ∃ a, moebius a = γ := fun γ hγ => ⟨L ⟨γ, hγ⟩, hL _⟩
  set ξ : Fin 2 → ℂ := ![(h 0 0 : ℂ), h 1 0] with hξ
  set κ := Complex.log a with hκ
  obtain ⟨n, hn, hadd⟩ := exists_exponent S hor A
  obtain ⟨ε, hε, hεsep⟩ := exists_separated_nhd hC hsep
  -- the weights
  have hweight : ∀ r : ℝ, ∃ χ : ℂ × ℝ → ℝ,
      Function.support χ = coords '' thickening r C ∧ ContDiff ℝ ∞ χ ∧ ∀ y, 0 ≤ χ y := fun r => by
    obtain ⟨χ, h1, h2, h3⟩ := (isOpenEmbedding_coords.isOpenMap _
      (isOpen_thickening (δ := r) (E := C))).exists_contDiff_support_eq (n := ⊤)
    exact ⟨χ, h1, h2, fun y => (h3 (mem_range_self y)).1⟩
  choose χ hχs hχd hχnn using hweight
  have hmemr : ∀ {r : ℝ} {p}, χ r (coords p) ≠ 0 → p ∈ thickening r C := fun {r p} hp => by
    have : coords p ∈ Function.support (χ r) := hp
    rw [hχs] at this
    exact coords_injective.mem_set_image.1 this
  have hposr : ∀ {r : ℝ} {p}, p ∈ thickening r C → χ r (coords p) ≠ 0 := fun {r p} hp => by
    show coords p ∈ Function.support (χ r)
    rw [hχs]
    exact mem_image_of_mem _ hp
  have hzero : ∀ {r : ℝ}, r ≤ ε → ∀ p ∉ cthickening ε C, χ r (coords p) = 0 := fun hr p hp => by
    by_contra h0
    exact hp (thickening_subset_cthickening ε C (thickening_mono hr C (hmemr h0)))
  have hCε : IsCompact (cthickening ε C) := hC.cthickening
  set num := weightSum S.Γ (fun γ => (n γ : ℂ)) (χ ε) with hnum
  set den := weightSum S.Γ (fun _ => (1 : ℂ)) (χ ε) with hden
  set den₀ := weightSum S.Γ (fun _ => (1 : ℂ)) (χ (ε / 3)) with hden₀
  have hε3 : ε / 3 ≤ ε := by linarith
  have hdpos : ∀ (r : ℝ), r ≤ ε → ∀ (γ : S.Γ) q, γ • q ∈ thickening r C →
      ∃ s : ℝ, weightSum S.Γ (fun _ => (1 : ℂ)) (χ r) (coords q) = s ∧ 0 < s :=
    fun r hr γ q hq =>
      let ⟨s, hs, hs'⟩ := weightSum_one hCε (hzero hr) (hχnn r) q
      ⟨s, hs, hs' ⟨γ, hposr hq⟩⟩
  have hshift : ∀ η ∈ Subgroup.zpowers A, ∀ δ ∈ Subgroup.zpowers A, ∀ q,
      δ⁻¹ • q ∈ cthickening ε C →
        num (coords (η • q)) = n η * den (coords q) + num (coords q) ∧
          den (coords (η • q)) = den (coords q) := by
    intro η hη δ hδ q hq
    obtain ⟨s, hs⟩ := exists_weightSum_finset (S := S) hCε (hzero le_rfl) q
    have hsum : ∀ w : S.Γ → ℂ, Summable fun γ : S.Γ => w γ * χ ε (coords (γ⁻¹ • q)) := fun w =>
      summable_of_ne_finset_zero (s := s) fun γ hγ => by simp [hs.self_of_nhds γ hγ]
    refine ⟨?_, by rw [hden, weightSum_smul]⟩
    rw [hnum, hden, weightSum_smul, weightSum_coords, weightSum_coords, weightSum_coords,
      ← tsum_mul_left, ← Summable.tsum_add ((hsum _).mul_left _) (hsum _)]
    refine tsum_congr fun γ => ?_
    rcases eq_or_ne (χ ε (coords (γ⁻¹ • q))) 0 with h0 | h0
    · simp [h0]
    have h1 : γ⁻¹ * δ ∈ Subgroup.zpowers A := hεsep (γ⁻¹ * δ) (δ⁻¹ • q) hq (by
      rw [mul_smul, smul_inv_smul]
      exact thickening_subset_cthickening ε C (hmemr h0))
    have hγ : γ ∈ Subgroup.zpowers A := by
      simpa using mul_mem hδ ((Subgroup.zpowers A).inv_mem h1)
    rw [hadd η hη γ hγ]
    push_cast
    ring
  -- the field
  set m : ℂ × ℝ → Fin 2 → ℂ := fun y =>
    ((χ (ε / 3) y : ℂ) * Complex.exp (κ * (num y / den y))) • ξ with hm
  have hm0 : ∀ p ∉ cthickening ε C, m (coords p) = 0 := fun p hp => by simp [hm, hzero hε3 p hp]
  have hmd : ContDiffOn ℝ ∞ m {y | 0 < y.2} := by
    intro y hy
    refine ContDiffAt.contDiffWithinAt ?_
    obtain ⟨p, rfl⟩ : y ∈ range coords := by rwa [range_coords]
    by_cases hp : p ∈ thickening ε C
    · obtain ⟨s, hs, hspos⟩ := hdpos ε le_rfl 1 p (by rwa [one_smul])
      have hd0 : den (coords p) ≠ 0 := by
        rw [hden, hs]
        exact Complex.ofReal_ne_zero.2 hspos.ne'
      exact ((Complex.ofRealCLM.contDiff.contDiffAt.comp _ (hχd _).contDiffAt).mul
        ((contDiffAt_const.mul ((contDiffAt_weightSum (hχd _) hCε (hzero le_rfl) hy).mul
          ((contDiffAt_weightSum (hχd _) hCε (hzero le_rfl) hy).inv hd0))).cexp)).smul
        contDiffAt_const
    · refine contDiffAt_const (c := (0 : Fin 2 → ℂ)) |>.congr_of_eventuallyEq ?_
      have hout : p ∉ cthickening (ε / 3) C := fun h' =>
        hp (cthickening_subset_thickening' hε (by linarith) C h')
      rw [EventuallyEq, ← map_coords_nhds p, eventually_map]
      filter_upwards [isClosed_cthickening.isOpen_compl.mem_nhds hout] with q hq
      have : χ (ε / 3) (coords q) = 0 := by
        by_contra h0
        exact hq (thickening_subset_cthickening _ C (hmemr h0))
      simp [hm, this]
  have hmfin := hasFiniteTranslates_of_isCompact S hCε hm0
  set v₀ := vectorTranslateSum L m with hv₀def
  have hv₀d : ∀ y : ℂ × ℝ, 0 < y.2 → ContDiffAt ℝ ∞ v₀ y := fun y hy =>
    contDiffAt_vectorTranslateSum hmd hmfin hy
  have hexp : ∀ k : ℤ, a ^ k = Complex.exp (k * κ) := fun k => by
    rw [Complex.exp_int_mul, hκ, Complex.exp_log ha]
  -- the values of the field near the translates of `C` by the powers of `A`
  have hval : ∀ δ ∈ Subgroup.zpowers A, ∀ q, δ⁻¹ • q ∈ thickening (ε / 3) C →
      v₀ (coords q) = (Complex.exp (κ * (num (coords q) / den (coords q))) * den₀ (coords q)) • ξ :=
      by
    intro δ hδ q hq
    have hqε : δ⁻¹ • q ∈ cthickening ε C :=
      thickening_subset_cthickening ε C (thickening_mono hε3 C hq)
    obtain ⟨s, hs, hspos⟩ := hdpos ε le_rfl δ⁻¹ q (thickening_mono hε3 C hq)
    have hden0 : den (coords q) ≠ 0 := by
      rw [hden, hs]
      exact Complex.ofReal_ne_zero.2 hspos.ne'
    obtain ⟨t, ht⟩ := exists_weightSum_finset (S := S) hCε (hzero hε3) q
    have hsum : Summable fun γ : S.Γ =>
        Complex.exp (κ * (num (coords q) / den (coords q))) *
          (1 * (χ (ε / 3) (coords (γ⁻¹ • q)) : ℂ)) :=
      summable_of_ne_finset_zero (s := t) fun γ hγ => by simp [ht.self_of_nhds γ hγ]
    rw [hv₀def, vectorTranslateSum_coords, hden₀, weightSum_coords, ← tsum_mul_left,
      ← hsum.tsum_smul_const]
    refine tsum_congr fun γ => ?_
    rcases eq_or_ne (χ (ε / 3) (coords (γ⁻¹ • q))) 0 with h0 | h0
    · simp [hm, h0]
    have hq' : γ⁻¹ • q ∈ cthickening ε C :=
      thickening_subset_cthickening ε C (thickening_mono hε3 C (hmemr h0))
    have hγ : γ ∈ Subgroup.zpowers A := by
      have h1 := hεsep (γ⁻¹ * δ) (δ⁻¹ • q) hqε (by rwa [mul_smul, smul_inv_smul])
      simpa using mul_mem hδ ((Subgroup.zpowers A).inv_mem h1)
    obtain ⟨e1, e2⟩ := hshift γ hγ 1 (Subgroup.one_mem _) (γ⁻¹ • q) (by rwa [inv_one, one_smul])
    rw [smul_inv_smul] at e1 e2
    have e3 : κ * (num (coords q) / den (coords q)) =
        (n γ : ℂ) * κ + κ * (num (coords (γ⁻¹ • q)) / den (coords (γ⁻¹ • q))) := by
      rw [e1, ← e2]
      field_simp
    have hLξ : (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ξ = Complex.exp (n γ * κ) • ξ := by
      rw [← hexp]
      conv_lhs => rw [← hn γ hγ]
      exact zpow_mulVec_eq L ha heig _
    simp only [hm, one_mul, mulVec_smul, hLξ, smul_smul, e3, Complex.exp_add]
    congr 1
    ring
  -- generic bumps away from the translates of `C`
  set G : Set UpperHalfSpace := ⋃ γ : S.Γ, (fun q => γ • q) '' C with hG
  set d : UpperHalfSpace → ℝ := fun p => infDist p G with hd
  have hGne : G.Nonempty :=
    ⟨(1 : S.Γ) • hne.some, mem_iUnion.2 ⟨1, hne.some, hne.some_mem, rfl⟩⟩
  have hdlt : ∀ {q : UpperHalfSpace} {r : ℝ},
      d q < r ↔ ∃ γ : S.Γ, γ • q ∈ thickening r C := by
    intro q r
    rw [show d q = infDist q G from rfl, infDist_lt_iff hGne]
    simp only [hG, mem_iUnion, mem_image, mem_thickening_iff]
    constructor
    · rintro ⟨_, ⟨γ, c, hc, rfl⟩, hlt⟩
      refine ⟨γ⁻¹, c, hc, ?_⟩
      calc dist (γ⁻¹ • q) c = dist (γ • γ⁻¹ • q) (γ • c) := (γ.1.dist_eq _ _).symm
        _ < r := by rwa [smul_inv_smul]
    · rintro ⟨γ, c, hc, hlt⟩
      refine ⟨γ⁻¹ • c, ⟨γ⁻¹, c, hc, rfl⟩, ?_⟩
      calc dist q (γ⁻¹ • c) = dist (γ • q) (γ • γ⁻¹ • c) := (γ.1.dist_eq _ _).symm
        _ < r := by rwa [smul_inv_smul]
  have hdc : Continuous d := continuous_infDist_pt G
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  have hK' : IsCompact (K ∩ {p | ε / 4 ≤ d p}) :=
    hK.inter_right (isClosed_le continuous_const hdc)
  have hfar : IsOpen {p | ε / 5 < d p} := isOpen_lt continuous_const hdc
  obtain ⟨θ, hθs, hθd, -⟩ := (isOpenEmbedding_coords.isOpenMap _ hfar).exists_contDiff_support_eq
    (n := ⊤)
  have hθ : ∀ p, θ (coords p) ≠ 0 ↔ ε / 5 < d p := fun p => by
    show coords p ∈ Function.support θ ↔ _
    rw [hθs, coords_injective.mem_set_image]
    rfl
  have hv₀e : ∀ (γ : S.Γ) p,
      v₀ (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v₀ (coords p) :=
    vectorTranslateSum_smul hmfin
  obtain ⟨mb, Cb, hCb, hmbd, hmbC, hmbθ, hmb0⟩ := exists_genericBumps (L := L) hv₀d hv₀e hK' hθd
    fun p hp => (hθ p).2 (lt_of_lt_of_le (by linarith) hp.2)
  have hmbfin := hasFiniteTranslates_of_isCompact S hCb hmbC
  set w := vectorTranslateSum L mb with hwdef
  have hwnear : ∀ q, d q < ε / 5 → w (coords q) = 0 := fun q hq =>
    vectorTranslateSum_eq_zero fun γ => hmbθ _ <| by
      by_contra h0
      obtain ⟨δ, hδ⟩ := hdlt.1 hq
      have h2 : d (γ • q) < ε / 5 := hdlt.2 ⟨δ * γ⁻¹, by rwa [mul_smul, inv_smul_smul]⟩
      linarith [(hθ _).1 h0]
  set v : ℂ × ℝ → Fin 2 → ℂ := fun y => v₀ y + w y with hv
  have hve : ∀ (γ : S.Γ) p,
      v (coords (γ • p)) = (L γ : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v (coords p) := fun γ p => by
    simp only [hv, hv₀e, hwdef, vectorTranslateSum_smul hmbfin, mulVec_add]
  have hε5 : ε / 5 ≤ ε / 3 := by linarith
  have hsub := (thickening_mono (hε5.trans hε3) C).trans (thickening_subset_cthickening ε C)
  obtain ⟨W, hW, hOW, hAW, hWsep, hWmem⟩ :=
    exists_invariant_separated (A := A) (isOpen_thickening (δ := ε / 5) (E := C))
      fun δ q hq hq' => hεsep δ q (hsub hq) (hsub hq')
  set l : ℂ × ℝ → ℂ := fun y => κ * (num y / den y) + Complex.log (den₀ y) with hl
  have hd₀ : ∀ (δ : S.Γ) q, δ • q ∈ thickening (ε / 3) C →
      ∃ s : ℝ, den₀ (coords q) = s ∧ 0 < s := fun δ q hq => hdpos (ε / 3) hε3 δ q hq
  refine ⟨v, W, (n A : ℂ) * κ, l, fun y hy => (hv₀d y hy).add
    (contDiffAt_vectorTranslateSum hmbd.contDiffOn hmbfin hy), ?_, hve,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p h0
    obtain ⟨hpK, hmp⟩ := hmb0 p h0
    have hwp : w (coords p) = 0 := vectorTranslateSum_eq_zero hmp
    obtain ⟨γ, hγ, hγK⟩ := hcov p
    rcases lt_or_ge (d (γ p)) (ε / 4) with hlt | hge
    · obtain ⟨δ, hδ⟩ := hdlt.1 (show d ((⟨γ, hγ⟩ : S.Γ) • p) < ε / 4 from hlt)
      rw [← mul_smul] at hδ
      set η := δ * ⟨γ, hγ⟩
      have h2 : v₀ (coords (η • p)) = 0 := by
        rw [hv₀e, show v₀ (coords p) = 0 by simpa [hv, hwp] using h0, mulVec_zero]
      have h3 : η • p ∈ thickening (ε / 3) C := thickening_mono (by linarith) C hδ
      obtain ⟨s, hs, hspos⟩ := hd₀ 1 (η • p) (by rwa [one_smul])
      rw [hval 1 (Subgroup.one_mem _) _ (by rwa [inv_one, one_smul]), hs] at h2
      exact smul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.2 hspos.ne'))
        (cuspColumn_ne_zero h) h2
    · exact hpK ⟨γ, hγ⟩ ⟨hγK, hge⟩
  · exact hW
  · exact (self_subset_thickening (by positivity) C).trans hOW
  · exact hAW
  · exact hWsep
  · intro q hqW
    obtain ⟨δ, -, hq⟩ := hWmem q hqW
    have hq3 : δ⁻¹ • q ∈ thickening (ε / 3) C := thickening_mono hε5 C hq
    obtain ⟨s, hs, hspos⟩ := hdpos ε le_rfl δ⁻¹ q (thickening_mono hε3 C hq3)
    obtain ⟨s₀, hs₀, hs₀pos⟩ := hd₀ δ⁻¹ q hq3
    have hd0 : den (coords q) ≠ 0 := by
      rw [hden, hs]
      exact Complex.ofReal_ne_zero.2 hspos.ne'
    refine (contDiffAt_const.mul ((contDiffAt_weightSum (hχd _) hCε (hzero le_rfl) q.t_pos).mul
      ((contDiffAt_weightSum (hχd _) hCε (hzero le_rfl) q.t_pos).inv hd0))).add ?_
    refine (Complex.contDiffAt_log ?_).restrict_scalars ℝ |>.comp _
      (contDiffAt_weightSum (hχd _) hCε (hzero hε3) q.t_pos)
    show den₀ (coords q) ∈ _
    rw [hs₀]
    exact Or.inl (by simpa using hs₀pos)
  · intro q hqW
    obtain ⟨δ, hδ, hq⟩ := hWmem q hqW
    have hq3 : δ⁻¹ • q ∈ thickening (ε / 3) C := thickening_mono hε5 C hq
    obtain ⟨s₀, hs₀, hs₀pos⟩ := hd₀ δ⁻¹ q hq3
    obtain ⟨s, hs, hspos⟩ := hdpos ε le_rfl δ⁻¹ q (thickening_mono hε3 C hq3)
    have hd0 : den (coords q) ≠ 0 := by
      rw [hden, hs]
      exact Complex.ofReal_ne_zero.2 hspos.ne'
    have hz : w (coords q) = 0 := hwnear q (hdlt.2 ⟨δ⁻¹, hq⟩)
    obtain ⟨e1, e2⟩ := hshift A (Subgroup.mem_zpowers A) δ hδ q
      (thickening_subset_cthickening ε C (thickening_mono hε3 C hq3))
    have e3 : den₀ (coords (A • q)) = den₀ (coords q) := by rw [hden₀, weightSum_smul]
    refine ⟨?_, ?_⟩
    · simp only [hv, hz, add_zero]
      rw [hval δ hδ q hq3]
      simp only [hl, Complex.exp_add]
      rw [Complex.exp_log (by rw [hs₀]; exact Complex.ofReal_ne_zero.2 hs₀pos.ne')]
    · simp only [hl, e1, e2, e3]
      field_simp
      ring

/-- **The tube gauge**: on a compact manifold with a lift of its group, near a compact set met
only by the powers of `A` among its translates a gauge takes its values in one coset, and there
its diagonal entry has a logarithm that `A` moves by a constant. -/
theorem exists_tubeGauge [CompactSpace X] (hL : ∀ γ, moebius (L γ) = γ) {C : Set UpperHalfSpace}
    (hC : IsCompact C) (hne : C.Nonempty) {A : S.Γ}
    (hsep : ∀ δ : S.Γ, ∀ q ∈ C, δ • q ∈ C → δ ∈ Subgroup.zpowers A) {h : SL(2, ℂ)} {a : ℂ}
    (ha : a ≠ 0)
    (heig : (L A : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ ![(h 0 0 : ℂ), h 1 0] =
      a • ![(h 0 0 : ℂ), h 1 0]) :
    ∃ (g : UpperHalfSpace → SL(2, ℂ)) (W : Set UpperHalfSpace) (κ : ℂ) (l : ℂ × ℝ → ℂ),
      S.IsGauge g ∧ (∀ (γ : S.Γ) p, g (γ • p) = L γ * g p) ∧
      IsOpen W ∧ C ⊆ W ∧ (∀ δ ∈ Subgroup.zpowers A, ∀ q ∈ W, δ • q ∈ W) ∧
      (∀ δ : S.Γ, ∀ q ∈ W, δ • q ∈ W → δ ∈ Subgroup.zpowers A) ∧
      (∀ q ∈ W, ContDiffAt ℝ ∞ l (coords q)) ∧
      (∀ q ∈ W, l (coords (A • q)) = l (coords q) + κ) ∧
      ∀ q ∈ W, ((h⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
        ((h⁻¹ * g q : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = Complex.exp (l (coords q)) := by
  obtain ⟨v, W, κ, l, hv, hv0, hve, hW, hCW, hAW, hWsep, hl, hlW⟩ :=
    exists_tubeColumn hL hC hne hsep ha heig
  obtain ⟨g, hg, hge, hg0⟩ := exists_gauge_of_column hL hv hv0 hve
  obtain ⟨K, hK, hcov⟩ := S.exists_isCompact_forall_exists_mem
  refine ⟨g, W, κ, l, ⟨hg, fun γ hγ p => ?_, K, hK, fun p hp => ?_⟩, hge, hW, hCW, hAW, hWsep,
    hl, fun q hq => (hlW q hq).2, fun q hq => ?_⟩
  · rw [show g (γ p) = L ⟨γ, hγ⟩ * g p from hge ⟨γ, hγ⟩ p, map_mul, hL]
  · obtain ⟨γ, hγ, hγK⟩ := hcov p
    exact absurd hγK (hp γ hγ)
  · have hd : (h 0 0 : ℂ) * h 1 1 - h 0 1 * h 1 0 = 1 := (det_fin_two _).symm.trans h.det_coe
    have key : ∀ i, (g q : Matrix (Fin 2) (Fin 2) ℂ) i 0 =
        Complex.exp (l (coords q)) * ![(h 0 0 : ℂ), h 1 0] i := fun i => by
      rw [hg0, (hlW q hq).1]
      rfl
    show ((h : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (g q : Matrix (Fin 2) (Fin 2) ℂ)) 1 0 = 0 ∧
      ((h : Matrix (Fin 2) (Fin 2) ℂ).adjugate * (g q : Matrix (Fin 2) (Fin 2) ℂ)) 0 0 = _
    simp only [adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, key]
    constructor <;> simp
    · ring
    · linear_combination Complex.exp (l (coords q)) * hd

end VolumeConjecture.Expansion
