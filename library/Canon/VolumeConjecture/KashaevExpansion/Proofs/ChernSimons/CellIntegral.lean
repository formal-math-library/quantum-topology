/-
The integral of a density over an ideal tetrahedron in the barycentric coordinates.
-/
import Canon.Geometry.Manifold.DifferentialCharacter
import Canon.Lemmas.Analysis.AffineSimplex
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CellSign
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.CuspedIntegrals
import Canon.VolumeConjecture.KashaevExpansion.Proofs.ChernSimons.TilingIntegral

/-!
# Integrals over ideal tetrahedra in barycentric coordinates

The parametrisation of an open ideal tetrahedron by its weights is one to one, so the integral of a
density over it is the integral over the simplex of weights of the pulled back density, times the
sign of the ordered tetrahedron.  Summed over an ideal gluing this gives the integral of an
invariant density over a fundamental domain.

## Main results

* `VolumeConjecture.Expansion.setIntegral_image_coords_cell`
* `VolumeConjecture.Expansion.setIntegral_image_coords_eq_sum_cellJacobian`
* `VolumeConjecture.Expansion.setIntegral_image_coords_eq_sum_simplexIntegral`
-/

noncomputable section

open MeasureTheory Set Filter Topology
open scoped ContDiff

namespace VolumeConjecture.Expansion

open Hyperbolic Hyperbolic.UpperHalfSpace Canon.IdealTetrahedron
open Canon (IdealGluing)
open Manifold (affineSimplex)

/-- The weights `(1 - ∑ x, x₀, x₁, x₂)` fill the open simplex up to a null set. -/
theorem openSimplex_ae_eq_affineSimplex :
    {x : Fin 3 → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} =ᵐ[volume] affineSimplex 3 := by
  have hconv : Convex ℝ (affineSimplex 3) := AffineSimplex.convex 3
  rw [ae_eq_set]
  refine ⟨measure_mono_null ?_ measure_empty, measure_mono_null ?_
    (hconv.addHaar_frontier volume)⟩
  · rintro x ⟨⟨hx, hs⟩, hn⟩
    exact hn ⟨fun j => (hx j).le, hs.le⟩
  rintro x ⟨hx, hn⟩
  refine ⟨subset_closure hx, fun hi => hn ?_⟩
  have hev : ∀ d : Fin 3 → ℝ, ∀ᶠ t : ℝ in 𝓝 0, x + t • d ∈ affineSimplex 3 := fun d =>
    (continuous_const.add (continuous_id.smul continuous_const)).continuousAt.preimage_mem_nhds
      (by simpa using mem_interior_iff_mem_nhds.1 hi)
  refine ⟨fun j => ?_, ?_⟩
  · obtain ⟨t, ht, ht0⟩ := (((hev (Pi.single j 1)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Iio (0 : ℝ)))).exists
    have := ht.1 j
    simp at this
    linarith [show t < 0 from ht0]
  · obtain ⟨t, ht, ht0⟩ := (((hev (Pi.single 0 1)).filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    have := ht.2
    simp [Finset.sum_add_distrib, ← Finset.mul_sum] at this
    linarith [show 0 < t from ht0]

/-- The interior points of the simplex of weights form an open set. -/
theorem isOpen_openSimplex : IsOpen {x : Fin 3 → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} := by
  rw [ofPred_and, ofPred_forall]
  exact (isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)).inter
    (isOpen_lt (continuous_finsetSum _ fun j _ => continuous_apply j) continuous_const)

variable {v : Fin 4 → Fin 2 → ℂ}

/-- The weights of an interior point of the simplex are positive. -/
theorem cons_one_sub_sum_pos {x : Fin 3 → ℝ} (hx : ∀ j, 0 < x j) (hs : ∑ j, x j < 1) (k : Fin 4) :
    0 < (Fin.cons (1 - ∑ j, x j) x : Fin 4 → ℝ) k := by
  induction k using Fin.cases with
  | zero => simpa using hs
  | succ j => simpa using hx j

/-- The weights of an interior point lie in the simplex without its vertices. -/
theorem cons_one_sub_sum_mem_weightSimplex {x : Fin 3 → ℝ} (hx : ∀ j, 0 < x j)
    (hs : ∑ j, x j < 1) : (Fin.cons (1 - ∑ j, x j) x : Fin 4 → ℝ) ∈ weightSimplex := by
  have hsum : ∑ k, (Fin.cons (1 - ∑ j, x j) x : Fin 4 → ℝ) k = 1 := by simp [Fin.sum_univ_succ]
  refine ⟨⟨fun k => (cons_one_sub_sum_pos hx hs k).le, hsum⟩, fun k =>
    ne_of_lt (lt_of_lt_of_eq ?_ hsum)⟩
  obtain ⟨l, hl⟩ := exists_ne k
  exact Finset.single_lt_sum hl (Finset.mem_univ k) (Finset.mem_univ l)
    (cons_one_sub_sum_pos hx hs l) fun m _ _ => (cons_one_sub_sum_pos hx hs m).le

/-- The coordinates of an open tetrahedron are the values of its parametrisation at interior
points of the simplex. -/
theorem image_coords_cell (hv : IsIndependent v) :
    coords '' (toOther ⁻¹' cell v) =
      (fun x => cellCoords v (Fin.cons (1 - ∑ j, x j) x)) ''
        {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} := by
  ext y
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_preimage, cell_eq hv] at hp
    have hp' : toOther p ∈ closedCell v := fun k => (hp k).le
    set u := cellWeight v (toOther p) with hu
    have hupos : ∀ k, 0 < u k := fun k =>
      mul_pos (inv_pos.2 (sum_pointCoord_pos hv hp')) (hp k)
    have hmem := cellWeight_mem hv hp'
    have hone : u 0 + ∑ j, Fin.tail u j = 1 := by
      simpa [Fin.sum_univ_succ, Fin.tail, hu] using hmem.1.2
    refine ⟨Fin.tail u, ⟨fun j => hupos _, by linarith [hupos 0]⟩, ?_⟩
    show cellCoords v (Fin.cons (1 - ∑ j, Fin.tail u j) (Fin.tail u)) = _
    rw [← eq_sub_of_add_eq hone, Fin.cons_self_tail,
      cellCoords_eq_coords (weightSimplex_subset_cellDomain hv hmem),
      cellPoint_cellWeight hv hp', toOther_base, toOther_height]
    rfl
  · rintro ⟨x, ⟨hx, hs⟩, rfl⟩
    have hmem := cons_one_sub_sum_mem_weightSimplex hx hs
    refine ⟨toOther.symm (cellPoint v (Fin.cons (1 - ∑ j, x j) x)), ?_, ?_⟩
    · rw [mem_preimage, IsometryEquiv.apply_symm_apply, cell_eq hv]
      intro k
      rw [pointCoord_cellPoint hv hmem]
      exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (nullSum_pos_of_mem hv hmem).2))
        (cons_one_sub_sum_pos hx hs k)
    · show _ = cellCoords v (Fin.cons (1 - ∑ j, x j) x)
      rw [cellCoords_eq_coords (weightSimplex_subset_cellDomain hv hmem)]
      conv_rhs => rw [← toOther.apply_symm_apply (cellPoint v (Fin.cons (1 - ∑ j, x j) x)),
        toOther_base, toOther_height]
      rfl

/-- The parametrisation is one to one on interior points. -/
theorem injOn_cellChart (hv : IsIndependent v) :
    InjOn (cellChart v) {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} := by
  rintro x ⟨hx, hs⟩ x' ⟨hx', hs'⟩ he
  have hm := cons_one_sub_sum_mem_weightSimplex hx hs
  have hm' := cons_one_sub_sum_mem_weightSimplex hx' hs'
  have h : ∀ k, cellChart v x k = cellChart v x' k := congrFun he
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  simp only [cellChart, cellCoords_eq_coords (weightSimplex_subset_cellDomain hv hm),
    cellCoords_eq_coords (weightSimplex_subset_cellDomain hv hm'), Matrix.cons_val] at h0 h1 h2
  have := cellWeight_cellPoint hv hm
  rw [Canon.UpperHalfSpace3.ext (Complex.ext h0 h1) h2, cellWeight_cellPoint hv hm'] at this
  simpa using (congrArg Fin.tail this).symm

/-- The parametrisation is differentiable where the weighted sum is positive definite. -/
theorem differentiableAt_cellChart {x : Fin 3 → ℝ}
    (hx : Fin.cons (1 - ∑ j, x j) x ∈ cellDomain v) : DifferentiableAt ℝ (cellChart v) x := by
  have hw : DifferentiableAt ℝ
      (fun y : Fin 3 → ℝ => (Fin.cons (1 - ∑ j, y j) y : Fin 4 → ℝ)) x := by
    refine differentiableAt_pi.2 fun k => ?_
    induction k using Fin.cases with
    | zero => simp only [Fin.cons_zero]; fun_prop
    | succ j => simp only [Fin.cons_succ]; fun_prop
  have hc : DifferentiableAt ℝ (fun y : Fin 3 → ℝ => cellCoords v (Fin.cons (1 - ∑ j, y j) y)) x :=
    DifferentiableAt.comp (g := cellCoords v) x (((contDiffOn_cellCoords v).contDiffAt
      ((isOpen_cellDomain v).mem_nhds hx)).differentiableAt (by simp)) hw
  have h1 : DifferentiableAt ℝ _ x := hc.fst
  refine differentiableAt_pi.2 fun i => ?_
  fin_cases i
  · exact Complex.reCLM.differentiableAt.comp x h1
  · exact Complex.imCLM.differentiableAt.comp x h1
  · exact hc.snd

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The integral over an open tetrahedron as an integral over the simplex of weights.** -/
theorem setIntegral_image_coords_cell (hv : IsIndependent v) (φ : ℂ × ℝ → E) :
    ∫ y in coords '' (toOther ⁻¹' cell v), φ y =
      (cellSign v : ℝ) • ∫ x in affineSimplex 3,
        cellJacobian v x • φ (cellCoords v (Fin.cons (1 - ∑ j, x j) x)) := by
  set O : Set (Fin 3 → ℝ) := {x | (∀ j, 0 < x j) ∧ ∑ j, x j < 1}
  have hO : MeasurableSet O := isOpen_openSimplex.measurableSet
  have hdom : ∀ x ∈ O, Fin.cons (1 - ∑ j, x j) x ∈ cellDomain v := fun x hx =>
    weightSimplex_subset_cellDomain hv (cons_one_sub_sum_mem_weightSimplex hx.1 hx.2)
  obtain ⟨ψ, hψ, hψe⟩ := exists_measurePreserving_euclidean
  set r : (ℂ × ℝ) ≃ᵐ (Fin 3 → ℝ) := ψ.trans (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm
  have hr : MeasurePreserving r volume volume :=
    (PiLp.volume_preserving_ofLp (Fin 3)).comp hψ
  have hchart : ∀ x, r (cellCoords v (Fin.cons (1 - ∑ j, x j) x)) = cellChart v x := fun x => by
    simp [r, hψe, cellChart]
  rw [← setIntegral_congr_set openSimplex_ae_eq_affineSimplex, image_coords_cell hv,
    ← integral_smul]
  have h := hr.setIntegral_image_emb r.measurableEmbedding (fun a => φ (r.symm a))
    ((fun x => cellCoords v (Fin.cons (1 - ∑ j, x j) x)) '' O)
  simp only [MeasurableEquiv.symm_apply_apply, image_image, hchart] at h
  rw [← h, integral_image_eq_integral_abs_det_fderiv_smul volume hO
    (fun x hx => (differentiableAt_cellChart (hdom x hx)).hasFDerivAt.hasFDerivWithinAt)
    (injOn_cellChart hv) fun a => φ (r.symm a)]
  refine setIntegral_congr_fun hO fun x hx => ?_
  rw [show cellChart v x = r (cellCoords v (Fin.cons (1 - ∑ j, x j) x)) from (hchart x).symm,
    MeasurableEquiv.symm_apply_apply, smul_smul]
  congr 1
  have hp := cellSign_mul_cellJacobian_pos (hdom x hx) (cellDet_ne_zero hv)
  have habs : |(cellSign v : ℝ)| = 1 := by
    unfold cellSign
    split_ifs <;> simp
  rw [show (fderiv ℝ (cellChart v) x).det = cellJacobian v x from rfl, ← abs_of_pos hp, abs_mul,
    habs, one_mul]

variable {X : Type*} [TopologicalSpace X] {S : CompleteStructure X} {ι : Type*}
  {D : IdealGluing ι}

/-- **The integral of an invariant density over a fundamental domain, in the weights of the
ordered tetrahedra.** -/
theorem setIntegral_image_coords_eq_sum_cellJacobian [Fintype ι] [Nonempty ι] (hD : D.IsMatched)
    (hp : D.IsGauge D.pairingIsometry) (hS : otherGroup S.Γ = D.group) {φ : ℂ × ℝ → E}
    (hinv : ∀ γ ∈ S.Γ, ∀ p, hyperbolicDensity φ (γ p) = hyperbolicDensity φ p)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F)
    (hint : IntegrableOn (hyperbolicDensity φ) F) (ord : ι → Equiv.Perm (Fin 4)) :
    ∫ y in coords '' F, φ y = ∑ i, (cellSign (D.vertex i ∘ ord i) : ℝ) •
      ∫ x in affineSimplex 3, cellJacobian (D.vertex i ∘ ord i) x •
        φ (cellCoords (D.vertex i ∘ ord i) (Fin.cons (1 - ∑ j, x j) x)) := by
  rw [setIntegral_image_coords_eq_sum_cells hD hp hS hinv hF hint]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← cell_comp_perm (D.vertex i) (ord i),
    setIntegral_image_coords_cell (v := D.vertex i ∘ ord i)
      ((hD.independent i).comp _ (ord i).injective)]

/-- Interior points of the simplex of weights are points of the affine simplex. -/
theorem openSimplex_subset_affineSimplex :
    {x : Fin 3 → ℝ | (∀ j, 0 < x j) ∧ ∑ j, x j < 1} ⊆ affineSimplex 3 :=
  fun _ hx => ⟨fun j => (hx.1 j).le, hx.2.le⟩

/-- **A simplex that gives the points of the ordered tetrahedron by their weights has the integral
of the pulled back density.** -/
theorem simplexIntegral_eq_setIntegral_cellJacobian (f : ℂ × ℝ → ℂ)
    {τ : stdSimplex ℝ (Fin 4) → ℂ × ℝ}
    (hτ : ∀ u : stdSimplex ℝ (Fin 4), u.1 ∈ weightSimplex → τ u = cellCoords v u.1) :
    simplexIntegral f τ = ∫ x in affineSimplex 3,
      cellJacobian v x • f (cellCoords v (Fin.cons (1 - ∑ j, x j) x)) := by
  refine integral_congr_ae ?_
  rw [← Measure.restrict_congr_set openSimplex_ae_eq_affineSimplex]
  have hO := isOpen_openSimplex
  refine ae_restrict_of_forall_mem hO.measurableSet fun x hx => ?_
  have hnhds : affineSimplex 3 ∈ 𝓝 x :=
    mem_of_superset (hO.mem_nhds hx) openSimplex_subset_affineSimplex
  have hev : simplexCoords τ =ᶠ[𝓝 x] fun y => cellCoords v (Fin.cons (1 - ∑ j, y j) y) := by
    filter_upwards [hO.mem_nhds hx] with y hy
    rw [simplexCoords, dif_pos (openSimplex_subset_affineSimplex hy)]
    exact hτ _ (cons_one_sub_sum_mem_weightSimplex hy.1 hy.2)
  have hfd : fderiv ℝ (cellChart v) x = coordinateBasis.equivFunL.toContinuousLinearMap.comp
      (fderiv ℝ (simplexCoords τ) x) := by
    rw [hev.fderiv_eq, ← ContinuousLinearEquiv.comp_fderiv]
    congr 1
  rw [simplexPullback, fderivWithin_of_mem_nhds hnhds, hev.eq_of_nhds]
  congr 1
  rw [cellJacobian, ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Module.Basis.det_apply]
  refine congrArg Matrix.det (Matrix.ext fun i j => ?_)
  rw [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe, hfd]
  rfl

/-- **The integral of an invariant density over a fundamental domain as the signed sum of its
integrals over simplices that parametrise the ordered tetrahedra.** -/
theorem setIntegral_image_coords_eq_sum_simplexIntegral [Fintype ι] [Nonempty ι]
    (hD : D.IsMatched) (hp : D.IsGauge D.pairingIsometry) (hS : otherGroup S.Γ = D.group)
    {f : ℂ × ℝ → ℂ}
    (hinv : ∀ γ ∈ S.Γ, ∀ p, hyperbolicDensity f (γ p) = hyperbolicDensity f p)
    {F : Set UpperHalfSpace} (hF : IsFundamentalDomain S.Γ F)
    (hint : IntegrableOn (hyperbolicDensity f) F) (ord : ι → Equiv.Perm (Fin 4))
    {τ : ι → stdSimplex ℝ (Fin 4) → ℂ × ℝ}
    (hτ : ∀ i (u : stdSimplex ℝ (Fin 4)), u.1 ∈ weightSimplex →
      τ i u = cellCoords (D.vertex i ∘ ord i) u.1) :
    ∫ y in coords '' F, f y =
      ∑ i, (cellSign (D.vertex i ∘ ord i) : ℂ) * simplexIntegral f (τ i) := by
  rw [setIntegral_image_coords_eq_sum_cellJacobian hD hp hS hinv hF hint ord]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [simplexIntegral_eq_setIntegral_cellJacobian (v := D.vertex i ∘ ord i) f (hτ i),
    Complex.real_smul, Complex.ofReal_intCast]

end VolumeConjecture.Expansion

end
