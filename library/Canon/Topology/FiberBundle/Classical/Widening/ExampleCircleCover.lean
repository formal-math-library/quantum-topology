import Canon.Topology.FiberBundle.Classical
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.FiberBundle.Constructions
import Mathlib.Topology.Instances.ZMultiples


open Bundle Set

noncomputable section

namespace CircleCoverExample

def fiberHomeomorphInt (r : ℝ) :
    ℤ ≃ₜ ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {(r : AddCircle (1 : ℝ))} :=
  have : DiscreteTopology (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {(r : AddCircle (1 : ℝ))}) :=
    (AddCircle.isCoveringMap_coe (1 : ℝ) (r : AddCircle (1 : ℝ))).1
  Equiv.toHomeomorphOfDiscrete <| Equiv.ofBijective
    (fun n ↦ ⟨r + n, by
      show ((r + n : ℝ) : AddCircle (1 : ℝ)) = r
      rw [AddCircle.coe_add,
        (AddCircle.coe_eq_zero_iff (1 : ℝ) (x := (n : ℝ))).mpr ⟨n, by simp⟩, add_zero]⟩)
    ⟨fun m n h ↦ by simpa using congrArg Subtype.val h, fun y ↦ by
      have hy : ((y : ℝ) : AddCircle (1 : ℝ)) = r := y.2
      have h0 : ((y - r : ℝ) : AddCircle (1 : ℝ)) = 0 := by
        rw [AddCircle.coe_sub, hy, sub_self]
      obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp h0
      refine ⟨k, Subtype.ext ?_⟩
      simp only [zsmul_eq_mul, mul_one] at hk
      show r + (k : ℝ) = y
      linarith⟩

theorem isFiberBundle_coe : IsFiberBundle ℤ ((↑) : ℝ → AddCircle (1 : ℝ)) := by
  intro x
  obtain ⟨r, rfl⟩ := QuotientAddGroup.mk_surjective x
  have h := AddCircle.isCoveringMap_coe (1 : ℝ) (r : AddCircle (1 : ℝ))
  have : Nonempty (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' {(r : AddCircle (1 : ℝ))}) :=
    ⟨⟨r, rfl⟩⟩
  exact ⟨h.toTrivialization.transFiberHomeomorph (fiberHomeomorphInt r).symm,
    h.mem_toTrivialization_baseSet⟩

theorem not_exists_trivialization_univ :
    ¬ ∃ e : Trivialization ℤ ((↑) : ℝ → AddCircle (1 : ℝ)), e.baseSet = univ := by
  rintro ⟨e, he⟩
  have hs : e.source = univ := by rw [e.source_eq, he, preimage_univ]
  have ht : ∀ q : AddCircle (1 : ℝ) × ℤ, q ∈ e.target := fun q ↦ by
    rw [e.mem_target, he]
    exact mem_univ _
  have hc : Continuous fun t : ℝ ↦ (e t).2 := by
    have h := e.toOpenPartialHomeomorph.continuousOn
    rw [show e.toOpenPartialHomeomorph.source = univ from hs, continuousOn_univ] at h
    exact continuous_snd.comp h
  have hpre : IsPreconnected (range fun t : ℝ ↦ (e t).2) := isPreconnected_range hc
  have hmem : ∀ n : ℤ, n ∈ range fun t : ℝ ↦ (e t).2 := fun n ↦
    ⟨e.toOpenPartialHomeomorph.symm (0, n), by
      simp only
      rw [e.apply_symm_apply (ht _)]⟩
  exact absurd (hpre.subsingleton (hmem 0) (hmem 1)) (by norm_num)

theorem exists_trivialization_univ_product :
    ∃ e : Trivialization ℤ
      (TotalSpace.proj : TotalSpace ℤ (Trivial (AddCircle (1 : ℝ)) ℤ) → AddCircle (1 : ℝ)),
      e.baseSet = univ :=
  ⟨Trivial.trivialization _ _, rfl⟩

theorem not_isFiberBundle_unit : ¬ IsFiberBundle Unit ((↑) : ℝ → AddCircle (1 : ℝ)) := by
  intro h
  obtain ⟨e, he⟩ := h ((0 : ℝ) : AddCircle (1 : ℝ))
  have h01 : ((1 : ℝ) : AddCircle (1 : ℝ)) = ((0 : ℝ) : AddCircle (1 : ℝ)) := by
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  have hs0 : (0 : ℝ) ∈ e.source := e.mem_source.mpr he
  have hs1 : (1 : ℝ) ∈ e.source := e.mem_source.mpr (h01 ▸ he)
  have key : e (1 : ℝ) = e (0 : ℝ) :=
    Prod.ext (by rw [e.coe_fst hs1, e.coe_fst hs0, h01]) (Subsingleton.elim _ _)
  exact one_ne_zero (e.toOpenPartialHomeomorph.injOn hs1 hs0 key)

end CircleCoverExample
