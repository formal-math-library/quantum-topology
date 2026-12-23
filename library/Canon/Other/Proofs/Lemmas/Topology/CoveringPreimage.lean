import Canon.Other.Proofs.Lemmas.Topology.UniversalCoverMonodromy

/-!
# Subsets with simply connected preimage

When the preimage of a subset in a universal cover is simply connected, the subset carries the
fundamental group.

## Main results

* `Canon.IsUniversalCover.bijective_map_of_simplyConnectedSpace_preimage`
-/

noncomputable section

open Set Topology

namespace Canon

variable {E X : Type*} [TopologicalSpace E] [TopologicalSpace X] {p : E → X}

/-- A subset whose preimage in a universal cover is simply connected has the fundamental group of
the space. -/
theorem IsUniversalCover.bijective_map_of_simplyConnectedSpace_preimage (hp : IsUniversalCover p)
    {A : Set X} [SimplyConnectedSpace (p ⁻¹' A)] (a : A) :
    Function.Bijective
      (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(A, X)) a) := by
  have hq : IsUniversalCover (A.restrictPreimage p) :=
    ⟨hp.isCoveringMap.restrictPreimage A, restrictPreimage_surjective A hp.surjective, ‹_›⟩
  obtain ⟨e, he⟩ := hq.surjective a
  let i : C(A, X) := ⟨Subtype.val, continuous_subtype_val⟩
  -- monodromy at one point identifies both groups with the fibre
  let e' : p ⁻¹' {(a : X)} := ⟨e.1, congrArg Subtype.val he⟩
  have key : ∀ γ : Path.Homotopic.Quotient a a,
      (hp.isCoveringMap.monodromy (γ.map i) e' : E) =
        (hq.isCoveringMap.monodromy γ ⟨e, he⟩ : p ⁻¹' A).1 := fun γ =>
    coe_monodromy_map hq.isCoveringMap hp.isCoveringMap (F := Subtype.val) continuous_subtype_val i
      (fun _ => rfl) γ ⟨e, he⟩
  refine ⟨fun γ γ' h => hq.eq_of_monodromy_eq ⟨e, he⟩ (Subtype.ext (Subtype.ext ?_)), fun δ => ?_⟩
  · exact ((key γ).symm.trans (congrArg (fun d => (hp.isCoveringMap.monodromy d e' : E)) h)).trans
      (key γ')
  · obtain ⟨γ, hγ⟩ := hq.exists_monodromy_eq (y := a) ⟨e, he⟩
      ⟨⟨(hp.isCoveringMap.monodromy δ e' : E), show p _ ∈ A by
        rw [(hp.isCoveringMap.monodromy δ e').2]; exact a.2⟩,
        Subtype.ext (hp.isCoveringMap.monodromy δ e').2⟩
    exact ⟨γ, hp.eq_of_monodromy_eq e' (Subtype.ext ((key γ).trans
      (congrArg (fun d : A.restrictPreimage p ⁻¹' {a} => d.1.1) hγ)))⟩

end Canon

end
