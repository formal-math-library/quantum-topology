import Canon.TangleGeneral.Excision.Proofs.Margins.Base
import Canon.TangleGeneral.Excision.Proofs.Margins.TrimOpen
import Mathlib.Topology.Connected.LocallyPathConnected

/-!
# Margins along families over locally path connected spaces

A set of parameters is open in a first countable locally path connected space as soon as it is
open along every path.  So a property with box margins, which speak of families over simplices,
is open after slight trimmings in the families over all such spaces.

## Main results

* `TangleGeneral.Excision.isOpen_of_forall_preimage_path`: openness along paths.
* `TangleGeneral.Excision.CutModel.HasBoxMargin.isOpen_exists_trimMember`: the openness.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon.Bordism
open scoped Topology unitInterval

noncomputable section

namespace TangleGeneral.Excision

/-- **Paths through converging points**: points joined to a point by paths in smaller and smaller
neighbourhoods lie on one path from it, at the inverses of the half integers. -/
theorem exists_path_through {P : Type*} [TopologicalSpace P] {x : P} {U : ℕ → Set P}
    (hU : (𝓝 x).HasAntitoneBasis U) {q : ℕ → P} (p : ∀ m, Path x (q m))
    (hp : ∀ m t, p m t ∈ U m) :
    ∃ γ : C(ℝ, P), γ 0 = x ∧ ∀ m : ℕ, γ (((m + 1 : ℕ) : ℝ) + 1 / 2)⁻¹ = q (m + 1) := by
  -- the loops through the points, one after the other
  let g : ℝ → P := fun u ↦ (p ⌊u⌋₊).extend (1 - |2 * (u - ⌊u⌋₊) - 1|)
  have hg : ∀ M : ℕ, ContinuousOn g (Iic (M : ℝ)) := by
    intro M
    induction M with
    | zero =>
      refine continuousOn_const.congr (f := fun _ ↦ x) fun u hu ↦ ?_
      simp only [Nat.cast_zero, mem_Iic] at hu
      simp only [g, Nat.floor_of_nonpos hu]
      rw [Path.extend_of_le_zero]
      rw [abs_of_nonpos] <;> push_cast <;> linarith
    | succ M ih =>
      rw [show Iic ((M + 1 : ℕ) : ℝ) = Iic (M : ℝ) ∪ Icc (M : ℝ) (M + 1) by
        rw [Iic_union_Icc_eq_Iic (by linarith)]
        push_cast
        rfl]
      refine ih.union_of_isClosed ?_ isClosed_Iic isClosed_Icc
      refine ((p M).continuous_extend.comp (f := fun u : ℝ ↦ 1 - |2 * (u - M) - 1|)
        (by fun_prop)).continuousOn.congr fun u hu ↦ ?_
      rcases hu.2.lt_or_eq with h | h
      · rw [Function.comp_apply, ← (Nat.floor_eq_iff ((Nat.cast_nonneg M).trans hu.1)).2 ⟨hu.1, h⟩]
      · simp [g, h, Nat.floor_add_one (Nat.cast_nonneg (α := ℝ) M)]
        norm_num
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun u ↦
    (hg (⌊u⌋₊ + 2)).continuousAt (Iic_mem_nhds (by
      have := Nat.lt_floor_add_one u
      push_cast
      linarith))
  classical
  let γ : ℝ → P := fun t ↦ if t ≤ 0 then x else g t⁻¹
  have hγ : Continuous γ := by
    refine continuous_iff_continuousAt.2 fun t ↦ ?_
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact continuousAt_const.congr (eventually_of_mem (Iio_mem_nhds ht) fun s hs ↦
        (if_pos (mem_Iio.1 hs).le).symm)
    · change Tendsto γ (𝓝 0) (𝓝 (γ 0))
      rw [show γ 0 = x from if_pos le_rfl, hU.tendsto_right_iff]
      intro M _
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < ((M : ℝ) + 1)⁻¹ by positivity)] with s hs
      by_cases h0 : s ≤ 0
      · rw [show γ s = x from if_pos h0]
        exact mem_of_mem_nhds (hU.mem M)
      · have hs' : (M : ℝ) + 1 < s⁻¹ := (lt_inv_comm₀ (not_le.1 h0) (by positivity)).1 hs
        have hM : M ≤ ⌊s⁻¹⌋₊ := Nat.le_floor (by linarith)
        refine hU.antitone hM ?_
        rw [show γ s = g s⁻¹ from if_neg h0]
        obtain ⟨t, ht⟩ : g s⁻¹ ∈ range (p ⌊s⁻¹⌋₊) := (p _).extend_range ▸ mem_range_self _
        exact ht ▸ hp _ t
    · exact (hgc.continuousAt.comp (continuousAt_inv₀ ht.ne')).congr
        (eventually_of_mem (Ioi_mem_nhds ht) fun s hs ↦ (if_neg (not_le.2 hs)).symm)
  refine ⟨⟨γ, hγ⟩, if_pos le_rfl, fun m ↦ ?_⟩
  change γ _ = _
  rw [show γ _ = g ((((m + 1 : ℕ) : ℝ) + 1 / 2)⁻¹)⁻¹ from if_neg (not_le.2 (by positivity))]
  simp only [inv_inv, g]
  rw [show ⌊((m + 1 : ℕ) : ℝ) + 1 / 2⌋₊ = m + 1 from
    (Nat.floor_eq_iff (by positivity)).2 ⟨by linarith, by linarith⟩]
  simp

/-- **Openness is tested on paths**: a set in a first countable locally path connected space is
open when its preimages under paths are. -/
theorem isOpen_of_forall_preimage_path {P : Type*} [TopologicalSpace P]
    [FirstCountableTopology P] [LocallyPathConnectedSpace P] {S : Set P}
    (h : ∀ γ : C(I, P), IsOpen (γ ⁻¹' S)) : IsOpen S := by
  refine isOpen_iff_mem_nhds.2 fun x hx ↦ by_contra fun hS ↦ ?_
  obtain ⟨U, hU⟩ := (𝓝 x).exists_antitone_basis
  have hp : ∀ m, ∃ q, q ∉ S ∧ ∃ p : Path x q, ∀ t, p t ∈ U m := fun m ↦ by
    obtain ⟨V, ⟨hV, hVc⟩, hVU⟩ := (path_connected_basis x).mem_iff.1 (hU.mem m)
    obtain ⟨q, hqV, hqS⟩ := not_subset.1 fun hsub : V ⊆ S ↦ hS (mem_of_superset hV hsub)
    exact ⟨q, hqS, (hVc.joinedIn x (mem_of_mem_nhds hV) q hqV).somePath,
      fun t ↦ hVU ((hVc.joinedIn x (mem_of_mem_nhds hV) q hqV).somePath_mem t)⟩
  choose q hq p hp using hp
  obtain ⟨γ, hγ₀, hγq⟩ := exists_path_through hU p hp
  have hopen := h ⟨fun t : I ↦ γ t, γ.continuous.comp continuous_subtype_val⟩
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen 0 (by
    change γ ((0 : I) : ℝ) ∈ S
    rwa [Set.Icc.coe_zero, hγ₀])
  obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
  have hm1 : (1 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) + 1 / 2 := by push_cast; linarith [m.cast_nonneg (α := ℝ)]
  let t : I := ⟨(((m + 1 : ℕ) : ℝ) + 1 / 2)⁻¹, by positivity, inv_le_one_of_one_le₀ hm1⟩
  have ht : γ t = q (m + 1) := hγq m
  refine hq (m + 1) (ht ▸ hball (show dist t 0 < ε from ?_))
  rw [Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_pos (by positivity)]
  exact (inv_lt_comm₀ (by positivity) hε).2 (by push_cast; linarith)

namespace CutModel

variable {n N : ℕ} {M : CutModel n N} {Pr : ∀ {K : Fin N → ℕ}, M.Member K → Prop}

/-- **Having a property after some smaller trimming is open** along the families over first
countable locally path connected spaces, when the property has box margins. -/
theorem HasBoxMargin.isOpen_exists_trimMember (hPr : M.HasBoxMargin Pr) {P : Type}
    [TopologicalSpace P] [FirstCountableTopology P] [LocallyPathConnectedSpace P]
    {K : Fin N → ℕ} {v : P → M.Member K} (hv : M.IsFamily v) {r : ℝ} (hr : 0 ≤ r) :
    IsOpen {q | ∃ r' ∈ Ioo r 1, Pr (M.trimMember r' (v q))} := by
  refine isOpen_of_forall_preimage_path fun γ ↦ ?_
  let e : Canon.TopologicalSimplex 1 ≃ₜ I := stdSimplexHomeomorphUnitInterval
  let u : C(Canon.TopologicalSimplex 1, P) := γ.comp ⟨e, e.continuous⟩
  let w : (M.level K) _⦋1⦌ := ⟨v ∘ u, M.isFamily_comp hv u⟩
  exact e.isOpen_preimage.1 (CutModel.isOpen_exists_trimMember (P := Canon.TopologicalSimplex 1)
    (v := w.1) (fun {K'} ↦ hPr w (K' := K')) w.2 hr)

end CutModel

end TangleGeneral.Excision
