import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandTools
import Canon.Other.Proofs.Lemmas.Skein.QuantumCommutation.PlanePush

/-!
# Coordinates from a map given near the grid

A map of the plane which near the grid `v.1 ∈ 2πℤ`, `v.2 ∈ 2πℤ` is a positive local
diffeomorphism into a surface and identifies the points of the grid exactly by a group of
symmetries gives, after pushing the plane into a neighbourhood of the grid, coordinates that
identify all points exactly by these symmetries.
-/

noncomputable section

open Real Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.QuantumCommutation

open Skein Skein.Torus Skein.Plumbing

/-- The lines `v.1 ∈ 2πℤ` and `v.2 ∈ 2πℤ`. -/
def grid : Set (ℝ × ℝ) := {v | cos v.1 = 1 ∨ cos v.2 = 1}

lemma isClosed_grid : IsClosed grid :=
  (isClosed_eq (continuous_cos.comp continuous_fst) continuous_const).union
    (isClosed_eq (continuous_cos.comp continuous_snd) continuous_const)

lemma notMem_range_squareChart_of_mem_grid {v : ℝ × ℝ} (hv : v ∈ grid) :
    angleMap 1 v ∉ range squareChart := by
  rw [mem_range_squareChart, not_and_or]
  rcases hv with h | h <;> [left; right] <;>
    · obtain ⟨k, hk⟩ := (cos_eq_one_iff _).1 h
      simp [angleMap, ← hk]

lemma grid_subset_pillowDomain : grid ⊆ pillowDomain := fun _ hv =>
  mem_pillowDomain_angleMap.2 fun e => notMem_range_squareChart_of_mem_grid hv
    (e ▸ ⟨0, squareChart_eq_puncture.2 rfl⟩)

/-- The push does not move the grid. -/
lemma planePush_of_mem_grid (P : Push) {v : ℝ × ℝ} (hv : v ∈ grid) : planePush P v = v := by
  simp only [planePush, pushShift,
    P.onTorus_of_notMem (notMem_range_squareChart_of_mem_grid hv) 1, div_self', angle_one]
  exact add_zero v

/-- A symmetry of the grid: a sign and a translation by multiples of `2π`. -/
def gridSymm (σ : ℝ) (m n : ℤ) (u : ℝ × ℝ) : ℝ × ℝ := σ • u + (m * (2 * π), n * (2 * π))

lemma cos_gridSymm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) (u : ℝ × ℝ) :
    cos (gridSymm σ m n u).1 = cos u.1 ∧ cos (gridSymm σ m n u).2 = cos u.2 := by
  rcases hσ with rfl | rfl <;> simp [gridSymm, cos_add_int_mul_two_pi]

lemma mapsTo_gridSymm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) :
    MapsTo (gridSymm σ m n) pillowDomain pillowDomain := by
  intro u hu
  rw [mem_pillowDomain_iff] at hu ⊢
  rintro a b ⟨h₁, h₂⟩
  rcases hσ with rfl | rfl <;> simp only [gridSymm, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h₁ h₂
  · exact hu (a - m) (b - n) ⟨by push_cast; linarith, by push_cast; linarith⟩
  · exact hu (m - a - 1) (n - b - 1) ⟨by push_cast; linarith, by push_cast; linarith⟩

lemma contDiff_gridSymm (σ : ℝ) (m n : ℤ) : ContDiff ℝ ∞ (gridSymm σ m n) := by
  unfold gridSymm; fun_prop

lemma preservesOrientationAt_gridSymm {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) (m n : ℤ) (u : ℝ × ℝ) :
    PreservesOrientationAt planeManifoldOrientation planeManifoldOrientation
      (gridSymm σ m n) u := by
  have hd : HasFDerivAt (gridSymm σ m n) (σ • ContinuousLinearMap.id ℝ (ℝ × ℝ)) u :=
    ((hasFDerivAt_id u).const_smul σ).add_const _
  unfold PreservesOrientationAt differential
  rw [mfderiv_eq_fderiv, hd.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ planeOrientation).2 ?_
  show 0 < LinearMap.det (σ • (LinearMap.id : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ))
  rw [LinearMap.det_smul, LinearMap.det_id]
  rcases hσ with rfl | rfl <;> norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  {o : ManifoldOrientation 𝓘(ℝ, E) M}

/-- A positive local diffeomorphism near the grid which identifies grid points by the relation
`R` of a group of symmetries becomes, after a push, coordinates identifying exactly by `R`. -/
theorem exists_planeMap {R : ℝ × ℝ → ℝ × ℝ → Prop} (hR : Equivalence R)
    (hsymm : ∀ a b, R a b → ∃ (σ : ℝ) (m n : ℤ), (σ = 1 ∨ σ = -1) ∧ a = gridSymm σ m n b ∧
      ∀ u, R (gridSymm σ m n u) u)
    (hsquare : ∀ v, ∃ w ∈ Icc (0 : ℝ) (4 * π) ×ˢ Icc (0 : ℝ) (4 * π), R w v)
    {Ψ : ℝ × ℝ → M} (hinv : ∀ v ∈ pillowDomain, ∀ w ∈ pillowDomain, R v w → Ψ v = Ψ w)
    (hloc : ∀ v ∈ grid, ∀ᶠ u in 𝓝 v, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Ψ u ∧
      PreservesOrientationAt planeManifoldOrientation o Ψ u)
    (hgrid : ∀ v ∈ grid, ∀ w ∈ grid, Ψ v = Ψ w → R v w) :
    ∃ Q : ℝ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Q pillowDomain ∧
      (∀ v ∈ pillowDomain, PreservesOrientationAt planeManifoldOrientation o Q v) ∧
      (∀ v ∈ pillowDomain, ∀ w ∈ pillowDomain, Q v = Q w ↔ R v w) ∧ EqOn Q Ψ grid := by
  set B := Icc (0 : ℝ) (4 * π) ×ˢ Icc (0 : ℝ) (4 * π)
  have hB : IsCompact B := isCompact_Icc.prod isCompact_Icc
  set K := B ∩ grid
  have hK : IsCompact K := hB.inter_right isClosed_grid
  set G := interior {u | ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Ψ u ∧
    PreservesOrientationAt planeManifoldOrientation o Ψ u} with hG
  have hgG : grid ⊆ G := fun v hv => mem_interior_iff_mem_nhds.2 (hloc v hv)
  -- near the grid only related points have the same image
  have hpair : K ×ˢ K ⊆ interior {p : (ℝ × ℝ) × (ℝ × ℝ) | Ψ p.1 = Ψ p.2 → R p.1 p.2} := by
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    rw [mem_interior_iff_mem_nhds]
    by_cases hab : Ψ a = Ψ b
    · obtain ⟨σ, m, n, hσ, rfl, hg⟩ := hsymm a b (hgrid a ha.2 b hb.2 hab)
      obtain ⟨U, hU, haU, -, hinj, -⟩ := exists_isOpen_injOn_bijective isOpen_interior
        (fun y hy => (interior_subset (show y ∈ G from hy)).1) (hgG ha.2)
        (interior_subset (hgG ha.2)).2.bijective
      have h₁ : ∀ᶠ p in 𝓝 (gridSymm σ m n b, b), p.1 ∈ U :=
        continuous_fst.continuousAt.eventually (hU.mem_nhds haU)
      have h₂ : ∀ᶠ p in 𝓝 (gridSymm σ m n b, b), gridSymm σ m n p.2 ∈ U :=
        ((contDiff_gridSymm σ m n).continuous.comp continuous_snd).continuousAt.eventually
          (hU.mem_nhds haU)
      have h₃ : ∀ᶠ p in 𝓝 (gridSymm σ m n b, b), p.2 ∈ pillowDomain :=
        continuous_snd.continuousAt.eventually
          (isOpen_pillowDomain.mem_nhds (grid_subset_pillowDomain hb.2))
      filter_upwards [h₁, h₂, h₃] with p hp₁ hp₂ hp₃ hp
      rw [hinj hp₁ hp₂ (hp.trans (hinv _ (mapsTo_gridSymm hσ m n hp₃) _ hp₃ (hg _)).symm)]
      exact hg _
    · have hc : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (Ψ p.1, Ψ p.2)) (a, b) := by
        have hd : ∀ v ∈ grid, ContinuousAt Ψ v := fun v hv =>
          (interior_subset (hgG hv)).1.continuousAt
        exact (ContinuousAt.comp (x := (a, b)) (hd a ha.2) continuousAt_fst).prodMk
          (ContinuousAt.comp (x := (a, b)) (hd b hb.2) continuousAt_snd)
      exact Filter.mem_of_superset (hc (isClosed_diagonal.isOpen_compl.mem_nhds hab))
        fun p hp h => absurd h hp
  obtain ⟨V₁, V₂, hV₁, hV₂, hKV₁, hKV₂, hV⟩ :=
    generalized_tube_lemma hK hK isOpen_interior hpair
  set V := V₁ ∩ V₂ ∩ G
  have hKV : K ⊆ V := fun v hv => ⟨⟨hKV₁ hv, hKV₂ hv⟩, hgG hv.2⟩
  obtain ⟨δ, hδ, hδV⟩ : ∃ δ > 0, ∀ w ∈ B, 1 - δ < cos w.1 ∨ 1 - δ < cos w.2 → w ∈ V := by
    have hC : IsCompact (B \ V) := hB.diff ((hV₁.inter hV₂).inter isOpen_interior)
    rcases (B \ V).eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun w hw _ =>
        by_contra fun hn => (h ▸ (⟨hw, hn⟩ : w ∈ B \ V) : w ∈ (∅ : Set (ℝ × ℝ)))⟩
    obtain ⟨c, hc, hmax⟩ := hC.exists_isMaxOn h
      ((continuous_cos.comp continuous_fst).max (continuous_cos.comp continuous_snd)).continuousOn
    have hc1 : max (cos c.1) (cos c.2) < 1 := by
      rcases (max_le (cos_le_one c.1) (cos_le_one c.2)).lt_or_eq with h' | h'
      · exact h'
      refine absurd (hKV ⟨hc.1, ?_⟩) hc.2
      exact (max_choice (cos c.1) (cos c.2)).imp (fun e => e.symm.trans h') fun e => e.symm.trans h'
    refine ⟨1 - max (cos c.1) (cos c.2), by linarith, fun w hw hn => by_contra fun hwV => ?_⟩
    have := hmax (show w ∈ B \ V from ⟨hw, hwV⟩)
    simp only [comp_apply, mem_ofPred_eq] at this
    rcases hn with hn | hn <;>
      linarith [le_max_left (cos w.1) (cos w.2), le_max_right (cos w.1) (cos w.2)]
  obtain ⟨P, hP⟩ := exists_planePush_mem hδ
  -- every pushed point is related to one near the grid
  have hnear : ∀ v ∈ pillowDomain, ∃ (σ : ℝ) (m n : ℤ), (σ = 1 ∨ σ = -1) ∧
      gridSymm σ m n (planePush P v) ∈ V ∧ ∀ u, R (gridSymm σ m n u) u := fun v hv => by
    obtain ⟨w, hw, hwv⟩ := hsquare (planePush P v)
    obtain ⟨σ, m, n, hσ, rfl, hg⟩ := hsymm _ _ hwv
    obtain ⟨c₁, c₂⟩ := cos_gridSymm hσ m n (planePush P v)
    exact ⟨σ, m, n, hσ, hδV _ hw (by rw [c₁, c₂]; exact hP v hv), hg⟩
  have hdiff : ∀ v ∈ pillowDomain, ContMDiffAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, E) ∞ Ψ (planePush P v) ∧
      PreservesOrientationAt planeManifoldOrientation o Ψ (planePush P v) := fun v hv => by
    obtain ⟨σ, m, n, hσ, hV', hg⟩ := hnear v hv
    have hev : Ψ =ᶠ[𝓝 (planePush P v)] Ψ ∘ gridSymm σ m n := by
      filter_upwards [isOpen_pillowDomain.mem_nhds (mapsTo_planePush P hv)] with u hu
      exact (hinv _ (mapsTo_gridSymm hσ m n hu) _ hu (hg u)).symm
    obtain ⟨h₁, h₂⟩ := interior_subset hV'.2
    exact ⟨(h₁.comp _ (contDiff_gridSymm σ m n).contMDiff.contMDiffAt).congr_of_eventuallyEq hev,
      (h₂.comp (preservesOrientationAt_gridSymm hσ m n _) (h₁.mdifferentiableAt (by simp))
        ((contDiff_gridSymm σ m n).differentiable (by simp) _).mdifferentiableAt).congr hev⟩
  refine ⟨Ψ ∘ planePush P, fun v hv => ((hdiff v hv).1.comp v
      (contDiffAt_planePush P hv).contMDiffAt).contMDiffWithinAt,
    fun v hv => (hdiff v hv).2.comp (preservesOrientationAt_planePush P hv)
      ((hdiff v hv).1.mdifferentiableAt (by simp))
      ((contDiffAt_planePush P hv).differentiableAt (by simp)).mdifferentiableAt,
    fun v hv w hw => ⟨fun e => ?_, fun e => ?_⟩,
    fun v hv => by simp [planePush_of_mem_grid P hv]⟩
  · obtain ⟨σ, m, n, hσ, hv', hg⟩ := hnear v hv
    obtain ⟨σ', m', n', hσ', hw', hg'⟩ := hnear w hw
    have hvw : R (planePush P v) (planePush P w) := by
      refine hR.trans (hR.symm (hg _)) (hR.trans ?_ (hg' _))
      refine interior_subset (hV (Set.mk_mem_prod hv'.1.1 hw'.1.2)) ?_
      exact (hinv _ (mapsTo_gridSymm hσ m n (mapsTo_planePush P hv)) _ (mapsTo_planePush P hv)
        (hg _)).trans (e.trans (hinv _ (mapsTo_gridSymm hσ' m' n' (mapsTo_planePush P hw)) _
          (mapsTo_planePush P hw) (hg' _)).symm)
    obtain ⟨τ, a, b, hτ, he, hh⟩ := hsymm _ _ hvw
    rw [gridSymm, ← planePush_symm P hτ] at he
    rw [injOn_planePush P hv (mapsTo_gridSymm hτ a b hw) he]
    exact hh w
  · obtain ⟨σ, m, n, hσ, rfl, hg⟩ := hsymm v w e
    refine hinv _ (mapsTo_planePush P hv) _ (mapsTo_planePush P hw) ?_
    rw [show planePush P (gridSymm σ m n w) = gridSymm σ m n (planePush P w) from
      planePush_symm P hσ m n w]
    exact hg _

end Canon.QuantumCommutation

end
