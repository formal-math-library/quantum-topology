import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.RelativeVanishing

/-!
# Cocycles on small simplices

A cochain that is closed on each set of an open family agrees, on the simplices lying in one of
the sets, with a cochain closed on their union: a small chain that bounds in the union bounds a
small chain.

## Main results

* `Canon.exists_isClosedOn_eq_on_small`
-/

noncomputable section

open Set

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ} {ι : Type*} {U : ι → Set X} {O : Set X}

/-- A cochain closed on each set of an open family covering `O` is, on the simplices in one of
them, a cochain closed on `O`. -/
theorem exists_isClosedOn_eq_on_small (hU : ∀ i, IsOpen (U i)) (hO : ∀ x ∈ O, ∃ i, x ∈ U i)
    {a : SingularSimplex X (n + 1) → ℝ} (ha : ∀ i, IsClosedOn a (U i)) :
    ∃ a' : SingularSimplex X (n + 1) → ℝ, IsClosedOn a' O ∧
      ∀ i (σ : SingularSimplex X (n + 1)), range σ ⊆ U i → a' σ = a σ := by
  have hclosed : smallChains U (n + 2) ≤
      ((evalChain a).comp (singularBoundary X (n + 1))).ker :=
    chainsOf_le fun σ ⟨i, hσ⟩ ↦ ha i _ (toChain_mem_chainsOf hσ)
  let ψ : smallChains U (n + 1) × chainsWithin O (n + 2) →+ singularChains X (n + 1) :=
    (smallChains U (n + 1)).subtype.coprod
      ((singularBoundary X (n + 1)).comp (chainsWithin O (n + 2)).subtype)
  let φ : smallChains U (n + 1) × chainsWithin O (n + 2) →+ ℝ :=
    ((evalChain a).comp (smallChains U (n + 1)).subtype).comp (AddMonoidHom.fst _ _)
  have hker : ψ.rangeRestrict.ker ≤ φ.ker := by
    rintro ⟨⟨s, hs⟩, ⟨c, hc⟩⟩ hsc
    replace hsc : s + singularBoundary X (n + 1) c = 0 := congrArg Subtype.val hsc
    obtain ⟨b, hb⟩ := exists_sub_boundary_mem_smallChains hU hO hc (n := n + 2)
      (by
        show singularBoundary X (n + 1) c ∈ smallChains U (n + 1)
        rw [eq_neg_of_add_eq_zero_right hsc]
        exact neg_mem hs)
    have h := hclosed hb
    rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, map_sub, singularBoundary_boundary,
      sub_zero, eq_neg_of_add_eq_zero_right hsc, map_neg, neg_eq_zero] at h
    exact h
  obtain ⟨G, hG⟩ := (Module.Baer.of_divisible (A := ℝ)).extension_property_addMonoidHom
    ψ.range.subtype Subtype.val_injective
    (ψ.rangeRestrict.liftOfSurjective ψ.rangeRestrict_surjective ⟨φ, hker⟩)
  have key : ∀ x, G (ψ x) = φ x := fun x ↦
    (DFunLike.congr_fun hG (ψ.rangeRestrict x)).trans
      (AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ ⟨φ, hker⟩ x)
  have hev : evalChain (fun σ : SingularSimplex X (n + 1) ↦ G σ.toChain) = G :=
    singularChains_addHom_ext fun σ ↦ evalChain_toChain _ σ
  refine ⟨fun σ ↦ G σ.toChain, fun c hc ↦ ?_, fun i σ hσ ↦ ?_⟩
  · rw [hev]
    simpa [ψ, φ] using key (0, ⟨c, hc⟩)
  · simpa [ψ, φ] using key (⟨_, toChain_mem_chainsOf ⟨i, hσ⟩⟩, 0)

end Canon

end
