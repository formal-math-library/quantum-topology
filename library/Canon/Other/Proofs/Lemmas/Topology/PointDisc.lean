import Canon.Other.Proofs.Lemmas.Topology.TwoOpenSets
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Filling a puncture

A set is simply connected if near one of its points it is simply connected and stays path
connected without the point, and if the loops avoiding the point are null homotopic in the set.
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X]

/-- Filling a puncture of a set by a simply connected neighbourhood. -/
theorem isSimplyConnected_of_puncture [T1Space X] {s D : Set X} {p : X} (hD : IsOpen D)
    (hpD : p ∈ D) (hc : IsPathConnected (s \ {p}))
    (hdisc : IsSimplyConnected (s ∩ D)) (hpunct : IsPathConnected ((s ∩ D) \ {p}))
    {x₀ : s} (hx₀ : (x₀ : X) ∈ D ∧ (x₀ : X) ≠ p)
    (hloop : ∀ γ : Path x₀ x₀, (∀ t, (γ t : X) ≠ p) → γ.Homotopic (Path.refl x₀)) :
    IsSimplyConnected s := by
  have hpc : IsPathConnected s := by
    have h := hc.union hdisc.isPathConnected ⟨x₀, ⟨x₀.2, hx₀.2⟩, x₀.2, hx₀.1⟩
    convert h using 1
    refine Subset.antisymm (fun x hx => ?_) (union_subset sdiff_subset inter_subset_left)
    by_cases hxp : x = p
    · exact Or.inr ⟨hx, hxp ▸ hpD⟩
    · exact Or.inl ⟨hx, hxp⟩
  have hsub : Subsingleton (FundamentalGroup s x₀) := by
    refine subsingleton_of_forall_eq 1 fun γ => Subgroup.mem_bot.1 <|
      mem_subgroup_of_two_open (A := {x : s | (x : X) ≠ p}) (B := Subtype.val ⁻¹' D)
      (isOpen_compl_singleton.preimage continuous_subtype_val)
      (hD.preimage continuous_subtype_val) (fun x => ?_) ?_ ?_ ?_ ⟨hx₀.2, hx₀.1⟩ ⊥
      (fun q hq => ?_) γ
    · by_cases hxp : (x : X) = p
      · exact Or.inr (show (x : X) ∈ D from hxp ▸ hpD)
      · exact Or.inl hxp
    · rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
      convert hc using 1
      ext x
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨y.2, hy⟩, fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩⟩
    · rw [Topology.IsInducing.subtypeVal.isPathConnected_iff, Subtype.image_preimage_coe]
      exact hdisc.isPathConnected
    · rw [Topology.IsInducing.subtypeVal.isPathConnected_iff]
      convert hpunct using 1
      ext x
      exact ⟨fun ⟨y, hy, e⟩ => e ▸ ⟨⟨y.2, hy.2⟩, hy.1⟩,
        fun hx => ⟨⟨x, hx.1.1⟩, ⟨hx.2, hx.1.2⟩, rfl⟩⟩
    · rw [Subgroup.mem_bot]
      rcases hq with hq | hq
      · exact Path.Homotopic.Quotient.eq.2 (hloop q fun t => hq (mem_range_self t))
      · have := hdisc.simplyConnectedSpace
        let y₀ : ↥(s ∩ D) := ⟨x₀, x₀.2, hx₀.1⟩
        let q' : Path y₀ y₀ :=
          { toFun := fun t => ⟨(q t : X), (q t).2, hq (mem_range_self t)⟩
            source' := Subtype.ext (congrArg (fun z : s => (z : X)) q.source)
            target' := Subtype.ext (congrArg (fun z : s => (z : X)) q.target) }
        exact Path.Homotopic.Quotient.eq.2
          ((SimplyConnectedSpace.paths_homotopic q' (Path.refl _)).map
            ⟨fun z : ↥(s ∩ D) => (⟨z.1, z.2.1⟩ : s), by fun_prop⟩)
  have := isPathConnected_iff_pathConnectedSpace.1 hpc
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨inferInstance, fun x γ => ?_⟩
  have : Subsingleton (FundamentalGroup s x) :=
    (FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀).toEquiv.subsingleton
  exact Path.Homotopic.Quotient.eq.1
    (Subsingleton.elim (α := FundamentalGroup s x) _ _)

end Canon

end
