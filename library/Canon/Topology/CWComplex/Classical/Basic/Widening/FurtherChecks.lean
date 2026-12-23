import Canon.Lemmas.Topology.RealInfinityStages
import Canon.Topology.CWComplex.Classical.Basic

namespace RealInfinity.FurtherChecks

open Set Topology

/-- The stages increase: `ℝᵏ ⊆ ℝˡ` for `k ≤ l`. Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-con-r-direct-limit-of-euclidean-spaces. -/
theorem monotone_stage : Monotone stage := fun _ _ hkl _ hx i hi ↦ hx i (hkl.trans hi)

/-- The stages exhaust `ℝ^∞`: every finitely supported sequence vanishes beyond some index.
Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-con-r-direct-limit-of-euclidean-spaces. -/
theorem iUnion_stage : ⋃ k, stage k = univ := by
  refine eq_univ_of_forall fun x ↦ mem_iUnion.2 ⟨(x : ℕ →₀ ℝ).support.sup id + 1, fun i hi ↦ ?_⟩
  show (x : ℕ →₀ ℝ) i = 0
  by_contra h
  have hle : id i ≤ (x : ℕ →₀ ℝ).support.sup id :=
    Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
  simp only [id] at hle
  omega

/-- A set `U ⊆ ℝ^∞` is open iff, for every `k`, its trace `U ∩ ℝᵏ` is open in `ℝᵏ` under
`stageTopology k`. Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-con-r-direct-limit-of-euclidean-spaces. -/
theorem isOpen_iff_forall_isOpen_stage (U : Set RealInfinity) :
    IsOpen U ↔ ∀ k, IsOpen[stageTopology k] ((↑) ⁻¹' U : Set (stage k)) := by
  exact isOpen_iff_stageTopology U

/-- A set `U ⊆ ℝ^∞` is open iff, for every `k`, its trace `U ∩ ℝᵏ` is open in `ℝᵏ` with the
subspace topology from `ℝ^∞` (the form in which Lean reads `IsOpen` on `Set (stage k)` with no
topology named). Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-con-r-direct-limit-of-euclidean-spaces. -/
theorem isOpen_iff_forall_isOpen_preimage_coe (U : Set RealInfinity) :
    IsOpen U ↔ ∀ k, IsOpen ((↑) ⁻¹' U : Set (stage k)) := by
  refine ⟨fun hU k ↦ hU.preimage continuous_subtype_val, fun h ↦ ?_⟩
  rw [isOpen_iff_forall_isOpen_stage]
  intro k
  obtain ⟨t, ht, hts⟩ := isOpen_induced_iff.1 (h k)
  rw [← hts]
  exact (isOpen_iff_forall_isOpen_stage t).1 ht k

/-- For every `k`, the coordinate map `x ↦ (i ↦ x i)` (`i < k`) is a homeomorphism from the
stage `ℝᵏ` under `stageTopology k` onto `Fin k → ℝ`. Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-con-r-direct-limit-of-euclidean-spaces. -/
theorem isHomeomorph_stage_coords (k : ℕ) :
    @IsHomeomorph (stage k) (Fin k → ℝ) (stageTopology k) _
      (fun x i ↦ (x : RealInfinity) (i : ℕ)) := by
  let _ := stageTopology k
  let g : (Fin k → ℝ) → ℕ →₀ ℝ := fun y ↦
    Finsupp.onFinset (Finset.range k) (fun n ↦ if h : n < k then y ⟨n, h⟩ else 0)
      (fun n hn ↦ by
        rw [Finset.mem_range]
        by_contra h
        exact hn (dif_neg h))
  have hg : ∀ y n, g y n = if h : n < k then y ⟨n, h⟩ else 0 := fun _ _ ↦
    Finsupp.onFinset_apply
  have hgs : ∀ y, (show RealInfinity from g y) ∈ stage k := fun y i hi ↦ by
    show g y i = 0
    rw [hg, dif_neg (by omega)]
  let e : stage k ≃ (Fin k → ℝ) :=
    { toFun := fun x i ↦ (x : RealInfinity) (i : ℕ)
      invFun := fun y ↦ ⟨show RealInfinity from g y, hgs y⟩
      left_inv := fun x ↦ by
        refine Subtype.ext (Finsupp.ext fun n ↦ ?_)
        show g (fun i ↦ (x : RealInfinity) (i : ℕ)) n = _
        have hx := hg (fun i ↦ (x : RealInfinity) (i : ℕ)) n
        by_cases h : n < k
        · exact hx.trans (dif_pos h)
        · exact hx.trans ((dif_neg h).trans (x.2 n (not_lt.1 h)).symm)
      right_inv := fun y ↦ funext fun i ↦ by
        show g y (i : ℕ) = y i
        rw [hg, dif_pos i.2] }
  have hcont : Continuous e := continuous_pi fun i ↦
    (continuous_apply (i : ℕ)).comp continuous_induced_dom
  have hcont_symm : Continuous e.symm := by
    refine continuous_induced_rng.2 (continuous_pi fun n ↦ ?_)
    show Continuous fun y ↦ g y n
    simp only [hg]
    split_ifs with h
    · exact continuous_apply _
    · exact continuous_const
  exact (Homeomorph.mk e hcont hcont_symm).isHomeomorph

end RealInfinity.FurtherChecks
