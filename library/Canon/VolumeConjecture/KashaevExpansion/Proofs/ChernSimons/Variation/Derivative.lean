/-
Families of gauges triangular at the cusps, and the derivative of the integral of their densities.
-/
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Cutoff
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.Variation.Density

/-!
# Triangular gauges

A triangular gauge of a group with cusps is equivariant by constant matrices on the left and
above some height in each cusp it is a constant matrix times upper triangular ones with the
diagonal `exp (±L)`, `L` linear in the horizontal coordinate.  In a family of such gauges the
derivative of the integral of the density is the integral of the differential of the 2-form of
the variation.

## Main definitions

* `VolumeConjecture.Expansion.IsTriangularGauge Γ H T g L`.

## Main results

* `VolumeConjecture.Expansion.variationForm_moebius`
* `VolumeConjecture.Expansion.hasDerivAt_setIntegral_density`
-/

noncomputable section

open MeasureTheory Set Filter Topology Matrix ContinuousAlternatingMap
open scoped MatrixGroups ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace
open SpineCalculus.InfinitesimalRigidity (IsUnfolding IsCuspSystem cuspTranslation tangentBasis
  contDiffAt_coordinateMap coordinateMap_pos isCompact_slab)

variable {ι : Type*}

/-- The map `g` is a gauge of the group `Γ` that is triangular in the cusps with coordinates `H`
above the heights `T`: it is equivariant by constant matrices on the left and above the height a
constant matrix times it is upper triangular with first entry `exp (L z)`. -/
structure IsTriangularGauge (Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace))
    (H : ι → SL(2, ℂ)) (T : ι → ℝ) (g : UpperHalfSpace → SL(2, ℂ))
    (L : ι → ℂ →L[ℝ] ℂ) : Prop where
  /-- The gauge is smooth. -/
  smooth : ContDiffOn ℝ 3 (gaugeEntries g) {y | 0 < y.2}
  /-- The gauge is equivariant by constants on the left. -/
  equivariant : ∀ γ : Γ, ∃ c : SL(2, ℂ), ∀ p, g (γ • p) = c * g p
  /-- The gauge is triangular above the heights. -/
  triangular : ∀ i, ∃ c : SL(2, ℂ), ∀ q : UpperHalfSpace, T i < q.t →
    ((c * g (moebius (H i) q) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 ∧
      ((c * g (moebius (H i) q) : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 =
        Complex.exp (L i q.z)

/-- Where the values of a map are upper triangular with first entry `exp (l z)` the form
`g⁻¹ dg` is upper triangular with the diagonal `l` and `-l`. -/
theorem leftForm_of_upper {g : UpperHalfSpace → SL(2, ℂ)} {x : ℂ × ℝ}
    (hg : DifferentiableAt ℝ (gaugeEntries g) x) (l : ℂ →L[ℝ] ℂ)
    (h : ∀ᶠ y in 𝓝 x, gaugeEntries g y 1 0 = 0 ∧ gaugeEntries g y 0 0 = Complex.exp (l y.1) ∧
      gaugeEntries g y 1 1 = Complex.exp (-l y.1))
    (v : ℂ × ℝ) :
    leftForm g x v 1 0 = 0 ∧ leftForm g x v 0 0 = l v.1 ∧ leftForm g x v 1 1 = -l v.1 := by
  have hl := fun i j => hasDerivAt_pi.1 (hasDerivAt_pi.1 (hasDerivAt_line hg v) i) j
  have hc : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    simpa using (Continuous.tendsto (f := fun s : ℝ => x + s • v) (by fun_prop) 0)
  have hexp : HasDerivAt (fun s : ℝ => l (x + s • v).1) (l v.1) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
    exact (l.comp (ContinuousLinearMap.fst ℝ ℂ ℝ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h1
  have e10 := (hl 1 0).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
    ((hc.eventually h).mono fun s hs => hs.1))
  have e00 := (hl 0 0).unique (hexp.cexp.congr_of_eventuallyEq
    ((hc.eventually h).mono fun s hs => hs.2.1))
  have e11 := (hl 1 1).unique (hexp.neg.cexp.congr_of_eventuallyEq
    ((hc.eventually h).mono fun s hs => hs.2.2))
  obtain ⟨h10, h00, h11⟩ := h.self_of_nhds
  simp only [zero_smul, add_zero, Pi.neg_apply] at e00 e11
  have hprod : Complex.exp (-l x.1) * Complex.exp (l x.1) = 1 := by
    rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [leftForm, mul_apply, Fin.sum_univ_two, adjugate_fin_two, of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      h10, h00, h11, e10, e00, e11, neg_zero, zero_mul, mul_zero, add_zero, zero_add]
  · linear_combination l v.1 * hprod
  · linear_combination (-l v.1) * hprod

variable {Γ : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace)} {H : ι → SL(2, ℂ)} {ht T : ι → ℝ}
  {w : ι → Fin 2 → ℂ} {g : UpperHalfSpace → SL(2, ℂ)} {l : ι → ℂ →L[ℝ] ℂ}

/-- A triangular gauge is differentiable at every point. -/
theorem IsTriangularGauge.differentiableAt (hg : IsTriangularGauge Γ H T g l)
    (p : UpperHalfSpace) : DifferentiableAt ℝ (gaugeEntries g) (coords p) :=
  (hg.smooth.contDiffAt (isOpen_upperHalf.mem_nhds p.t_pos)).differentiableAt (by norm_num)

/-- The entries of a triangular gauge in the coordinate of a cusp. -/
theorem IsTriangularGauge.exists_upper (hg : IsTriangularGauge Γ H T g l) (i : ι)
    {q : UpperHalfSpace} (hq : T i < q.t) :
    ∃ c : SL(2, ℂ), DifferentiableAt ℝ (gaugeEntries fun x => c * g (moebius (H i) x)) (coords q) ∧
      ∀ᶠ y in 𝓝 (coords q),
        gaugeEntries (fun x => c * g (moebius (H i) x)) y 1 0 = 0 ∧
        gaugeEntries (fun x => c * g (moebius (H i) x)) y 0 0 = Complex.exp (l i y.1) ∧
        gaugeEntries (fun x => c * g (moebius (H i) x)) y 1 1 = Complex.exp (-l i y.1) := by
  obtain ⟨c, hc⟩ := hg.triangular i
  refine ⟨c, ?_, ?_⟩
  · have hd := hg.differentiableAt (moebius (H i) q)
    rw [← coordinateMap_coords] at hd
    refine (((mulEntries (of.symm (c : Matrix (Fin 2) (Fin 2) ℂ))).differentiableAt).comp
      (coords q) (hd.comp (coords q) ((contDiffAt_coordinateMap _ q.t_pos).differentiableAt
        (by simp)))).congr_of_eventuallyEq ?_
    rw [EventuallyEq, ← map_coords_nhds, eventually_map]
    refine Eventually.of_forall fun x => ?_
    funext a b
    have hx : 0 < (coords x).2 := x.t_pos
    simp only [Function.comp_apply, coordinateMap_coords, mulEntries_apply, gaugeEntries, hx,
      dif_pos]
    have hx' : 0 < (coords (moebius (H i) x)).2 := (moebius (H i) x).t_pos
    simp only [hx', dif_pos]
    rfl
  · rw [← map_coords_nhds, eventually_map]
    filter_upwards [(continuous_snd.comp continuous_coords).continuousAt.eventually_mem
      (Ioi_mem_nhds (show T i < (coords q).2 from hq))] with x hx
    have hx' : 0 < (coords x).2 := x.t_pos
    simp only [gaugeEntries, hx', dif_pos]
    rw [show UpperHalfSpace.mk (coords x).1 (coords x).2 hx' = x from rfl]
    obtain ⟨h10, h00⟩ := hc x hx
    refine ⟨h10, h00, ?_⟩
    have hdet := (c * g (moebius (H i) x)).2
    rw [det_fin_two, h10, h00, mul_zero, sub_zero] at hdet
    rw [Complex.exp_neg]
    exact eq_inv_of_mul_eq_one_right hdet

/-- The form of a triangular gauge in a cusp. -/
theorem IsTriangularGauge.leftForm_moebius (hg : IsTriangularGauge Γ H T g l) (i : ι)
    {q : UpperHalfSpace} (hq : T i < q.t) (v : ℂ × ℝ) :
    leftForm g (coords (moebius (H i) q))
        (fderiv ℝ (coordinateMap (moebius (H i))) (coords q) v) 1 0 = 0 ∧
      leftForm g (coords (moebius (H i) q))
        (fderiv ℝ (coordinateMap (moebius (H i))) (coords q) v) 0 0 = l i v.1 ∧
      leftForm g (coords (moebius (H i) q))
        (fderiv ℝ (coordinateMap (moebius (H i))) (coords q) v) 1 1 = -l i v.1 := by
  obtain ⟨c, hd, hev⟩ := hg.exists_upper i hq
  rw [← leftForm_comp (moebius (H i)) c (hg.differentiableAt _)
    (g' := fun x => c * g (moebius (H i) x)) (Eventually.of_forall fun _ => rfl) v]
  exact leftForm_of_upper hd (l i) hev v

/-- The density of a triangular gauge vanishes above the heights. -/
theorem IsTriangularGauge.density_eq_zero (hg : IsTriangularGauge Γ H T g l) (i : ι)
    {q : UpperHalfSpace} (hq : T i < q.t) :
    hyperbolicDensity (chernSimonsDensity g) (moebius (H i) q) = 0 := by
  obtain ⟨c, hd, hev⟩ := hg.exists_upper i hq
  rw [← hyperbolicDensity_chernSimonsDensity_moebius (H i) c (hg.differentiableAt _)
    (h := fun x => c * g (moebius (H i) x)) (Eventually.of_forall fun _ => rfl)]
  refine smul_eq_zero_of_right _ (chernSimonsDensity_eq_zero_of_coset q.t_pos hd 1 (by simp) ?_)
  filter_upwards [hev] with y hy
  simpa using hy.1

/-- The density of a triangular gauge is invariant. -/
theorem IsTriangularGauge.density_smul (hg : IsTriangularGauge Γ H T g l)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (γ : Γ) (p : UpperHalfSpace) :
    hyperbolicDensity (chernSimonsDensity g) (γ • p) =
      hyperbolicDensity (chernSimonsDensity g) p := by
  obtain ⟨a, ha⟩ := hor γ γ.2
  obtain ⟨c, hc⟩ := hg.equivariant γ
  have hsm : ∀ q, γ • q = moebius a q := fun q => by rw [ha]; rfl
  rw [hsm]
  refine (hyperbolicDensity_chernSimonsDensity_moebius a c⁻¹ (hg.differentiableAt _)
    (Eventually.of_forall fun q => ?_)).symm
  rw [← hsm, hc, inv_mul_cancel_left]

/-- The density of a triangular gauge is continuous. -/
theorem IsTriangularGauge.continuous_density (hg : IsTriangularGauge Γ H T g l) :
    Continuous (hyperbolicDensity (chernSimonsDensity g)) := by
  refine ((continuous_snd.comp continuous_coords).pow 3).smul ?_
  set A : ℂ × ℝ → ℂ × ℝ → Fin 2 → Fin 2 → ℂ := fun v y =>
    mulEntries (adjugateEntries (gaugeEntries g y)) (fderiv ℝ (gaugeEntries g) y v) with hA
  have hAc : ∀ v, ContinuousOn (A v) {y : ℂ × ℝ | 0 < y.2} := fun v =>
    ((mulEntries.comp adjugateEntries).continuous.comp_continuousOn
      hg.smooth.continuousOn).clm_apply
      ((hg.smooth.continuousOn_fderiv_of_isOpen isOpen_upperHalf (by norm_num)).clm_apply
        continuousOn_const)
  have hd : ContinuousOn (fun y => -(1 / 2) * traceMulEntries (A (1, 0) y)
      (mulEntries (A (Complex.I, 0) y) (A (0, 1) y) -
        mulEntries (A (0, 1) y) (A (Complex.I, 0) y))) {y : ℂ × ℝ | 0 < y.2} :=
    continuousOn_const.mul (((traceMulEntries.continuous.comp_continuousOn (hAc _)).clm_apply
      (((mulEntries.continuous.comp_continuousOn (hAc _)).clm_apply (hAc _)).sub
        ((mulEntries.continuous.comp_continuousOn (hAc _)).clm_apply (hAc _)))))
  have hc : ContinuousOn (chernSimonsDensity g) {y : ℂ × ℝ | 0 < y.2} := hd.congr fun y hy => by
    rw [chernSimonsDensity_eq_tripleTrace g hy]
    rfl
  exact hc.comp_continuous continuous_coords fun p => p.t_pos

variable {G : ℝ → UpperHalfSpace → SL(2, ℂ)} {J : Set ℝ} {L : ℝ → ι → ℂ →L[ℝ] ℂ}
  {L' : ι → ℂ →L[ℝ] ℂ} {s : ℝ}

/-- The function of the differential of the 2-form of a family. -/
def variationDensity (G : ℝ → UpperHalfSpace → SL(2, ℂ)) (r : ℝ) (p : UpperHalfSpace) : ℂ :=
  hyperbolicDensity (fun y => extDeriv (variationForm G r) y tangentBasis) p

/-- The derivative of the density in the parameter is the variation density. -/
theorem hasDerivAt_hyperbolicDensity_family (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 3 (familyEntries G) (J ×ˢ {y | 0 < y.2})) (hs : s ∈ J)
    (p : UpperHalfSpace) :
    HasDerivAt (fun r => hyperbolicDensity (chernSimonsDensity (G r)) p)
      (variationDensity G s p) s := by
  have h := hasDerivAt_chernSimonsDensity_family (s := s) (y := coords p)
    (hJ.prod isOpen_upperHalf) (fun x hx => hx.2) hG ⟨hs, p.t_pos⟩
  exact h.const_smul (p.t ^ 3)

/-- The 2-form of a family is of class one on the half-space. -/
theorem contDiffOn_variationForm (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 3 (familyEntries G) (J ×ˢ {y | 0 < y.2})) (hs : s ∈ J) :
    ContDiffOn ℝ 1 (variationForm G s) {y | 0 < y.2} := by
  have h : ContDiffOn ℝ 1 (variationBilin G) (J ×ˢ {y | 0 < y.2}) :=
    contDiffOn_variationBilin (n := 1) (hJ.prod isOpen_upperHalf) hG
  exact (ContinuousLinearMap.contDiff pairForm).comp_contDiffOn
    (h.comp (contDiff_prodMk_right s).contDiffOn fun y hy => ⟨hs, hy⟩)

/-- The variation density is continuous in the parameter and the point. -/
theorem continuousOn_variationDensity (hJ : IsOpen J)
    (hG : ContDiffOn ℝ 3 (familyEntries G) (J ×ˢ {y | 0 < y.2})) :
    ContinuousOn (fun x : ℝ × UpperHalfSpace => variationDensity G x.1 x.2) (J ×ˢ univ) := by
  have hU : IsOpen (J ×ˢ {y : ℂ × ℝ | 0 < y.2}) := hJ.prod isOpen_upperHalf
  set Φ : ℝ × ℂ × ℝ → (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ := fun x => pairForm (variationBilin G x) with hΦ
  have h1 : ContDiffOn ℝ 1 Φ (J ×ˢ {y | 0 < y.2}) := by
    have h : ContDiffOn ℝ 1 (variationBilin G) (J ×ˢ {y | 0 < y.2}) :=
      contDiffOn_variationBilin (n := 1) hU hG
    exact (ContinuousLinearMap.contDiff pairForm).comp_contDiffOn h
  have h2 : ContinuousOn (fun x : ℝ × ℂ × ℝ => (alternatizeUncurryFin
      ((fderiv ℝ Φ x).comp (ContinuousLinearMap.inr ℝ ℝ (ℂ × ℝ)))) tangentBasis)
      (J ×ˢ {y | 0 < y.2}) :=
    ((apply ℝ (ℂ × ℝ) ℂ tangentBasis).continuous.comp
      (alternatizeUncurryFinCLM ℝ _ _).continuous).comp_continuousOn
        ((h1.continuousOn_fderiv_of_isOpen hU le_rfl).clm_comp continuousOn_const)
  refine (ContinuousOn.smul ((continuous_snd.comp
    (continuous_coords.comp continuous_snd)).pow 3).continuousOn
    (h2.comp (continuous_fst.prodMk (continuous_coords.comp continuous_snd)).continuousOn
      fun x hx => ⟨hx.1, x.2.t_pos⟩)).congr fun x hx => ?_
  have hd := (h1.contDiffAt (hU.mem_nhds (show (x.1, coords x.2) ∈ _ from ⟨hx.1, x.2.t_pos⟩))
    ).differentiableAt one_ne_zero
  simp only [variationDensity, hyperbolicDensity, extDeriv, Function.comp_apply, Pi.smul_apply']
  rw [show variationForm G x.1 = Φ ∘ Prod.mk x.1 from rfl,
    (hd.hasFDerivAt.comp (coords x.2) (hasFDerivAt_prodMk_right x.1 _)).fderiv]
  rfl

variable (hJ : IsOpen J) (hG : ContDiffOn ℝ 3 (familyEntries G) (J ×ˢ {y | 0 < y.2}))
  (hg : ∀ r ∈ J, IsTriangularGauge Γ H T (G r) (L r)) (hs : s ∈ J)
include hJ hG hg hs

/-- The 2-form of a family of triangular gauges is invariant. -/
theorem isInvariantForm_variationForm_family : IsInvariantForm Γ (variationForm G s) :=
  isInvariantForm_variationForm hJ (hG.of_le (by norm_num)) (fun r hr => (hg r hr).equivariant) hs

/-- The variation density of triangular gauges is invariant. -/
theorem variationDensity_smul (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (γ : Γ) (p : UpperHalfSpace) :
    variationDensity G s (γ • p) = variationDensity G s p :=
  ((isInvariantForm_variationForm_family hJ hG hg hs).extDeriv
    (contDiffOn_variationForm hJ hG hs)).hyperbolicDensity_smul hor γ p

/-- The variation density of triangular gauges vanishes above the heights. -/
theorem variationDensity_eq_zero (i : ι) {q : UpperHalfSpace} (hq : T i < q.t) :
    variationDensity G s (moebius (H i) q) = 0 :=
  (hasDerivAt_hyperbolicDensity_family hJ hG hs _).unique
    ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hJ.mem_nhds hs) fun r hr => (hg r hr).density_eq_zero i hq))

/-- The 2-form of a family in a cusp. -/
theorem variationForm_moebius (i : ι) (hL : HasDerivAt (fun r => L r i) (L' i) s)
    {q : UpperHalfSpace} (hq : T i < q.t) (v : Fin 2 → ℂ × ℝ) :
    (variationForm G s (coords (moebius (H i) q))).compContinuousLinearMap
        (fderiv ℝ (coordinateMap (moebius (H i))) (coords q)) v =
      -(L s i (v 0).1 * L' i (v 1).1 - L s i (v 1).1 * L' i (v 0).1) := by
  set D := fderiv ℝ (coordinateMap (moebius (H i))) (coords q) with hD
  set y := coords (moebius (H i) q) with hy
  have hU : IsOpen (J ×ˢ {y : ℂ × ℝ | 0 < y.2}) := hJ.prod isOpen_upperHalf
  have hmem : ∀ r ∈ J, (r, y) ∈ J ×ˢ {y : ℂ × ℝ | 0 < y.2} := fun r hr =>
    ⟨hr, (moebius (H i) q).t_pos⟩
  have hA : ∀ r ∈ J, ∀ u, familyForm G (r, y) (D u) 1 0 = 0 ∧
      familyForm G (r, y) (D u) 0 0 = L r i u.1 ∧
      familyForm G (r, y) (D u) 1 1 = -L r i u.1 := fun r hr u => by
    have h := (hg r hr).leftForm_moebius i hq u
    rw [← hy, ← hD, ← of_familyForm
      ((hG.contDiffAt (hU.mem_nhds (hmem r hr))).differentiableAt (by norm_num))] at h
    exact h
  have hA' : ∀ u, familyFormDeriv G (s, y) (D u) 1 0 = 0 ∧
      familyFormDeriv G (s, y) (D u) 0 0 = L' i u.1 ∧
      familyFormDeriv G (s, y) (D u) 1 1 = -L' i u.1 := by
    intro u
    have hd := ((contDiffOn_familyForm (n := 1) hU (hG.of_le (by norm_num))).contDiffAt
      (hU.mem_nhds (hmem s hs))).differentiableAt (by norm_num)
    have hf : HasDerivAt (fun r => familyForm G (r, y) (D u))
        (familyFormDeriv G (s, y) (D u)) s := hasDerivAt_familyForm hd (D u)
    have he := fun a b => hasDerivAt_pi.1 (hasDerivAt_pi.1 hf a) b
    have hu : HasDerivAt (fun r => L r i u.1) (L' i u.1) s := by
      simpa using hL.clm_apply (hasDerivAt_const s u.1)
    exact ⟨(he 1 0).unique ((hasDerivAt_const s (0 : ℂ)).congr_of_eventuallyEq
        (eventuallyEq_of_mem (hJ.mem_nhds hs) fun r hr => (hA r hr u).1)),
      (he 0 0).unique (hu.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hJ.mem_nhds hs) fun r hr => (hA r hr u).2.1)),
      (he 1 1).unique (hu.neg.congr_of_eventuallyEq
        (eventuallyEq_of_mem (hJ.mem_nhds hs) fun r hr => (hA r hr u).2.2))⟩
  obtain ⟨a0, b0, c0⟩ := hA s hs (v 0)
  obtain ⟨a1, b1, c1⟩ := hA s hs (v 1)
  obtain ⟨a0', b0', c0'⟩ := hA' (v 0)
  obtain ⟨a1', b1', c1'⟩ := hA' (v 1)
  simp only [compContinuousLinearMap_apply, variationForm, pairForm_apply, Function.comp_apply,
    variationBilin_apply, trace_fin_two, mul_apply, Fin.sum_univ_two, of_apply,
    a0, b0, c0, a1, b1, c1, a0', b0', c0', a1', b1', c1']
  ring

omit hJ hG hg hs

/-- The exterior product of a covector and a horizontal 2-form on the coordinate basis. -/
theorem wedgeValue_horizontal (m : ℂ × ℝ →L[ℝ] ℝ) (B : (ℂ × ℝ) [⋀^Fin 2]→L[ℝ] ℂ) (c : ℂ)
    (hB : ∀ v, B v = c * (((v 0).1.re * (v 1).1.im - (v 0).1.im * (v 1).1.re : ℝ) : ℂ)) :
    wedgeValue m B tangentBasis = m (0, 1) • c := by
  simp only [wedgeValue, alternatizeUncurryFin_apply]
  erw [Fin.sum_univ_three]
  simp [tangentBasis, hB, Fin.removeNth, Fin.succAbove]

variable [Fintype ι] {U F : Set UpperHalfSpace}

omit [Fintype ι] in
/-- Off the translates of a compact set every point has a translate above twice a height. -/
theorem exists_high_of_notMem {K : Set UpperHalfSpace}
    (hcov : ∀ p, ∃ g ∈ Γ, g p ∈ K ∨ ∃ i, 2 * T i < ((moebius (H i))⁻¹ (g p)).t)
    {p : UpperHalfSpace} (hp : ∀ γ : Γ, γ • p ∉ K) :
    ∃ (γ : Γ) (i : ι) (q : UpperHalfSpace), 2 * T i < q.t ∧ moebius (H i) q = γ • p := by
  obtain ⟨γ, hγ, hγK | ⟨i, hi⟩⟩ := hcov p
  · exact absurd hγK (hp ⟨γ, hγ⟩)
  · exact ⟨⟨γ, hγ⟩, i, _, hi, (moebius (H i)).apply_symm_apply _⟩

/-- Where the cut-off is not zero the point has a translate above the height. -/
theorem exists_high_of_cuspCutoff_ne_zero (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, 0 < T i)
    {p : UpperHalfSpace} (hp : cuspCutoff Γ H w T (coords p) ≠ 0) :
    ∃ (γ : Γ) (i : ι) (q : UpperHalfSpace), T i < q.t ∧ moebius (H i) q = γ • p := by
  by_contra hne
  exact hp (cuspCutoff_eq_zero hw hT fun γ i => le_of_not_gt fun hlt => hne
    ⟨γ, i, _, hlt, (moebius (H i)).apply_symm_apply _⟩)

/-- Off the translates of a compact set covering the space below twice the heights the cut-off
is one. -/
theorem cuspCutoff_eq_one (hsys : IsCuspSystem Γ H ht)
    (hlat : ∀ i l, cuspTranslation (H i) l ∈ Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)
    (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, ht i ≤ T i) {K : Set UpperHalfSpace}
    (hcov : ∀ p, ∃ g ∈ Γ, g p ∈ K ∨ ∃ i, 2 * T i < ((moebius (H i))⁻¹ (g p)).t)
    {p : UpperHalfSpace} (hp : ∀ γ : Γ, γ • p ∉ K) : cuspCutoff Γ H w T (coords p) = 1 := by
  obtain ⟨γ, i, q, hq, he⟩ := exists_high_of_notMem hcov hp
  have hTi : 0 < T i := (hsys.pos i).trans_le (hT i)
  rw [← cuspCutoff_smul γ p, ← he, cuspCutoff_moebius hsys hlat hw hT i (by linarith),
    Real.smoothTransition.one_of_one_le]
  rw [le_sub_iff_add_le, le_div_iff₀ hTi]
  linarith

include hJ hG hg hs in
/-- The variation density vanishes where the cut-off function is not zero. -/
theorem variationDensity_eq_zero_of_cutoff (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ)
    (hw : ∀ i, pairDet (w i) ≠ 0) (hT : ∀ i, 0 < T i) {p : UpperHalfSpace}
    (hp : cuspCutoff Γ H w T (coords p) ≠ 0) : variationDensity G s p = 0 := by
  obtain ⟨γ, i, q, hq, he⟩ := exists_high_of_cuspCutoff_ne_zero hw hT hp
  rw [← variationDensity_smul hJ hG hg hs hor γ p, ← he]
  exact variationDensity_eq_zero hJ hG hg hs i hq

include hJ hG hs in
/-- The variation density at a parameter is continuous. -/
theorem continuous_variationDensity : Continuous (variationDensity G s) :=
  (continuousOn_variationDensity hJ hG).comp_continuous (f := fun p => (s, p))
    (continuous_const.prodMk continuous_id) fun _ => ⟨hs, mem_univ _⟩

include hJ hG hg hs in
/-- The integral of the density is differentiated under the integral sign. -/
theorem hasDerivAt_setIntegral_density (hu : IsUnfolding Γ U)
    (hor : ∀ γ ∈ Γ, ∃ a, moebius a = γ) (hF : IsFundamentalDomain Γ F volume)
    (hsys : IsCuspSystem Γ H ht) (hT : ∀ i, ht i ≤ T i)
    (hlat : ∀ i l, cuspTranslation (H i) l ∈ Γ ↔ ∃ m n : ℤ, l = m * w i 0 + n * w i 1)
    (hw : ∀ i, pairDet (w i) ≠ 0) :
    HasDerivAt (fun r => ∫ p in F, hyperbolicDensity (chernSimonsDensity (G r)) p)
      (∫ p in F, variationDensity G s p) s := by
  have := hu.countable
  have hTpos : ∀ i, 0 < T i := fun i => (hsys.pos i).trans_le (hT i)
  obtain ⟨K, hK, hcov⟩ := hsys.exists_isCompact_above fun i => 2 * T i
  set χ := cuspCutoff Γ H w T with hχ
  have hone : ∀ p, (∀ γ : Γ, γ • p ∉ K) → χ (coords p) = 1 := fun p hp =>
    cuspCutoff_eq_one hsys hlat hw hT hcov hp
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hJ.mem_nhds hs)
  obtain ⟨M, hM⟩ := ((isCompact_closedBall s δ).prod hK).exists_bound_of_continuousOn
    ((continuousOn_variationDensity hJ hG).mono fun x hx => ⟨hball hx.1, mem_univ _⟩)
  have hχc : Continuous fun p : UpperHalfSpace => χ (coords p) :=
    continuous_iff_continuousAt.2 fun p =>
      (contDiffAt_cuspCutoff hu hsys hw hTpos p).continuousAt.comp continuous_coords.continuousAt
  have hbound : ∀ r ∈ Metric.closedBall s δ, ∀ p,
      ‖variationDensity G r p‖ ≤ max M 0 * (1 - χ (coords p)) := fun r hr p => by
    by_cases hp : χ (coords p) = 0
    · rw [hp, sub_zero, mul_one]
      by_cases hex : ∃ γ : Γ, γ • p ∈ K
      · obtain ⟨γ, hγ⟩ := hex
        rw [← variationDensity_smul hJ hG hg (hball hr) hor γ p]
        exact (hM (r, γ • p) ⟨hr, hγ⟩).trans (le_max_left _ _)
      · exact absurd hp (by rw [hone p (not_exists.1 hex)]; exact one_ne_zero)
    · rw [variationDensity_eq_zero_of_cutoff hJ hG hg (hball hr) hor hw hTpos hp, norm_zero]
      obtain ⟨γ, i, q, hq, he⟩ := exists_high_of_cuspCutoff_ne_zero hw hTpos hp
      rw [hχ, ← cuspCutoff_smul γ p, ← he, cuspCutoff_moebius hsys hlat hw hT i hq]
      exact mul_nonneg (le_max_right _ _) (sub_nonneg.2 (Real.smoothTransition.le_one _))
  have hdensK : ∀ p, (∀ γ : Γ, γ • p ∉ K) →
      hyperbolicDensity (chernSimonsDensity (G s)) p = 0 := fun p hp => by
    obtain ⟨γ, i, q, hq, he⟩ := exists_high_of_notMem hcov hp
    rw [← (hg s hs).density_smul hor γ p, ← he]
    exact (hg s hs).density_eq_zero i (by linarith [hTpos i])
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict F)
    (F := fun r p => hyperbolicDensity (chernSimonsDensity (G r)) p)
    (F' := fun r p => variationDensity G r p) (Metric.closedBall_mem_nhds s hδ)
    (eventually_of_mem (hJ.mem_nhds hs) fun r hr =>
      (hg r hr).continuous_density.aestronglyMeasurable)
    (integrableOn_of_invariant hF (hg s hs).continuous_density ((hg s hs).density_smul hor) hK
      hdensK)
    (continuous_variationDensity hJ hG hs).aestronglyMeasurable
    (Eventually.of_forall fun p r hr => hbound r hr p)
    (integrableOn_of_invariant hF (continuous_const.mul (continuous_const.sub hχc))
      (fun γ p => by simp only [hχ, cuspCutoff_smul]) hK fun p hp => by simp [hone p hp])
    (Eventually.of_forall fun p r hr =>
      hasDerivAt_hyperbolicDensity_family hJ hG (hball hr) p)).2

end VolumeConjecture.Expansion

end
