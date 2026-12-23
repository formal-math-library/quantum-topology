import Canon.TangleGeneral.Generation.Proofs.CentredStep.Class
import Canon.TangleGeneral.Generation.Proofs.Classes.Open
import Mathlib.Topology.Maps.Proper.Basic

/-!
# One new point in each member moves continuously

For an open old condition the new horizontal points of a family of marked curves form a closed set,
compact over compact sets of parameters.  So a family with exactly one new point in each member
has a continuous centre.

## Main results

* `TangleGeneral.Generation.exists_centre_of_existsUnique`: one new point moves continuously.
-/

open Set Filter HigherBord HigherTangle
open scoped Topology

noncomputable section

namespace TangleGeneral.Generation

variable {k l : ℕ} {kk : Fin (k + 1) → ℕ} {P₀ : PointCondition k}

/-- For an open old condition the new points of a family form a closed set among its points. -/
theorem isClosed_newPoints (hopen : IsOpenCondition P₀) (σ : MarkedSimplex kk l) :
    IsClosed {y : σ.M | IsNewPoint P₀ σ y.1} := by
  refine ⟨isOpen_iff_mem_nhds.2 fun y hy ↦ ?_⟩
  have h : IsHorizontal σ.M y.1 → P₀ σ.M y.1 (σ.markAt y.2) := fun hh ↦
    not_not.1 fun hn ↦ hy ⟨y.2, hh, hn⟩
  filter_upwards [hopen σ y.1 y.2 h] with z hz
  exact fun ⟨_, hh, hn⟩ ↦ hn (hz hh)

/-- **One new point in each member moves continuously.** -/
theorem exists_centre_of_existsUnique (hopen : IsOpenCondition P₀) (σ : MarkedSimplex kk l)
    (h : ∀ s : ExtSimplex l, ∃! y : Fin (k + 1) → ℝ, IsNewPoint P₀ σ ((0 : Fin 0 → ℝ), y, s)) :
    HasCentre P₀ σ := by
  choose c hc huniq using h
  refine ⟨c, continuous_iff_continuousAt.2 fun s₀ ↦ ?_,
    fun x ↦ ⟨fun hx ↦ huniq _ _ ?_, fun e ↦ ?_⟩⟩
  · have : LocallyCompactSpace (ExtSimplex l) := ExtSimplex.isLocallyCompactSpace l
    obtain ⟨S, hS, hSn⟩ := exists_compact_mem_nhds s₀
    let C := σ.M ∩ Prod.snd ⁻¹' {p | p.2 ∈ S ∧ ∀ i,
      p.1 i ∈ Icc ((σ.I i).b 0 p.2) ((σ.I i).a (Fin.last (kk i)) p.2)}
    have hC : IsCompact C := isCompact_middle σ.toPBordSimplex hS
    have hN : IsCompact {y : Total 0 (k + 1) l | y ∈ C ∧ IsNewPoint P₀ σ y} := by
      obtain ⟨F, hF, hFeq⟩ := isClosed_induced_iff.1 (isClosed_newPoints hopen σ)
      convert hC.inter_right hF using 1
      ext y
      refine ⟨fun hy ↦ ⟨hy.1, ?_⟩, fun hy ↦ ⟨hy.1, ?_⟩⟩
      · exact (Set.ext_iff.1 hFeq ⟨y, hy.1.1⟩).2 hy.2
      · exact (Set.ext_iff.1 hFeq ⟨y, hy.1.1⟩).1 hy.2
    rw [ContinuousAt, tendsto_def]
    intro U hU
    have hbad : IsClosed ((fun y : Total 0 (k + 1) l ↦ y.2.2) ''
        ({y | y ∈ C ∧ IsNewPoint P₀ σ y} ∩ (fun y ↦ y.2.1) ⁻¹' (interior U)ᶜ)) :=
      ((hN.inter_right (isOpen_interior.isClosed_compl.preimage (by fun_prop))).image
        (continuous_snd.comp continuous_snd)).isClosed
    have hs₀ : s₀ ∈ ((fun y : Total 0 (k + 1) l ↦ y.2.2) ''
        ({y | y ∈ C ∧ IsNewPoint P₀ σ y} ∩ (fun y ↦ y.2.1) ⁻¹' (interior U)ᶜ))ᶜ := by
      rintro ⟨y, ⟨⟨-, hy⟩, hyU⟩, rfl⟩
      refine hyU ?_
      change y.2.1 ∈ interior U
      rw [show y.2.1 = c y.2.2 from huniq _ _ (by rwa [Subsingleton.elim (0 : Fin 0 → ℝ) y.1])]
      exact mem_interior_iff_mem_nhds.2 hU
    filter_upwards [hSn, hbad.isOpen_compl.mem_nhds hs₀] with s hs hns
    refine (interior_subset (s := U)) (not_not.1 fun hcU ↦
      hns ⟨(0, c s, s), ⟨⟨⟨(hc s).1, hs, fun i ↦ ?_⟩, hc s⟩, hcU⟩, rfl⟩)
    exact Ioo_subset_Icc_self (mem_Ioo_of_isHorizontal σ.toPBordSimplex (hc s).1 (hc s).2.1 i)
  · rwa [Subsingleton.elim (0 : Fin 0 → ℝ) x.1]
  · obtain ⟨x₁, x₂, x₃⟩ := x
    obtain rfl : x₁ = 0 := Subsingleton.elim _ _
    change x₂ = c x₃ at e
    exact e ▸ hc x₃

end TangleGeneral.Generation
