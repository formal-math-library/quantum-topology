import Canon.Other.Proofs.Lemmas.Topology.Plane.RiemannMap
import Canon.Other.Proofs.Lemmas.Topology.Plane.SimplyConnected
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# A plane less a connected set that leaves it

What is left of an open plane in a space after a compact connected set reaching out of it is
removed has simply connected components: such a component has no hole, as the hole would be a
compact open part of the plane or of the removed set.

## Main results

* `Canon.isSimplyConnected_of_isPreconnected_compl`
* `Canon.isSimplyConnected_component_diff`
-/

noncomputable section

open Set Metric Bornology Function Topology

namespace Canon

/-- A bounded plane domain with connected complement is simply connected. -/
theorem isSimplyConnected_of_isPreconnected_compl {Ω : Set ℂ} (hΩ : IsOpen Ω) (hc : IsConnected Ω)
    (hb : IsBounded Ω) (hcompl : IsPreconnected Ωᶜ) : IsSimplyConnected Ω := by
  obtain ⟨f, g, hf, hfm, hg, hgm, hinv⟩ := exists_invOn_ball_of_hasLogOn hΩ hc hb
    fun φ hφ h0 => hasLogOn_of_isPreconnected_compl hΩ hb hcompl hφ.continuousOn h0
  let Θ : Ω ≃ₜ ball (0 : ℂ) 1 :=
    { toFun := fun z => ⟨g z, hgm z.2⟩
      invFun := fun w => ⟨f w, hfm w.2⟩
      left_inv := fun z => Subtype.ext (hinv.2 z.2)
      right_inv := fun w => Subtype.ext (hinv.1 w.2)
      continuous_toFun := (hg.continuousOn.comp_continuous continuous_subtype_val
        fun z => z.2).subtype_mk _
      continuous_invFun := (hf.continuousOn.comp_continuous continuous_subtype_val
        fun w => w.2).subtype_mk _ }
  have := (convex_ball (0 : ℂ) 1).contractibleSpace ⟨0, mem_ball_self one_pos⟩
  exact Θ.toHomotopyEquiv.simplyConnectedSpace

variable {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyConnectedSpace X]

/-- The components of an open plane less a compact connected set that leaves it are simply
connected. -/
theorem isSimplyConnected_component_diff {C : Set X} (hC : IsOpen C) (hC' : Nonempty (C ≃ₜ ℝ × ℝ))
    {M : Set X} (hM : IsCompact M) (hMc : IsPreconnected M) (hMC : ¬ M ⊆ C) {x : X}
    (hx : x ∈ C \ M) : IsSimplyConnected (connectedComponentIn (C \ M) x) := by
  classical
  obtain ⟨φ⟩ := hC'
  let ψ : C ≃ₜ ball (0 : ℂ) 1 :=
    (φ.trans Complex.equivRealProdCLM.toHomeomorph.symm).trans Homeomorph.unitBall
  let g : C → ℂ := fun y => ψ y
  have hg : IsOpenEmbedding g := isOpen_ball.isOpenEmbedding_subtypeVal.comp ψ.isOpenEmbedding
  set W := connectedComponentIn (C \ M) x
  have hopen : IsOpen (C \ M) := hC.sdiff hM.isClosed
  have hWo : IsOpen W := hopen.connectedComponentIn
  have hWC : W ⊆ C \ M := connectedComponentIn_subset _ _
  set Ω := g '' (Subtype.val ⁻¹' W) with hΩ
  have hsub : Ω ⊆ ball (0 : ℂ) 1 := image_subset_iff.2 fun y _ => (ψ y).2
  have hWimage : Subtype.val '' (Subtype.val ⁻¹' W : Set C) = W := by
    rw [Subtype.image_preimage_coe, inter_eq_right.2 fun y hy => (hWC hy).1]
  have hWconn : IsPreconnected (Subtype.val ⁻¹' W : Set C) := by
    rw [← IsInducing.subtypeVal.isPreconnected_image, hWimage]
    exact isPreconnected_connectedComponentIn
  have hcompl : IsPreconnected Ωᶜ := by
    set out := (ball (0 : ℂ) 1)ᶜ
    have hout : IsPreconnected out := by
      have hsc : IsPreconnected (sphere (0 : ℂ) 1) :=
        isPreconnected_sphere (by simp [← Module.finrank_eq_rank]) 0 1
      have heq : out = (fun p : ℝ × ℂ => p.1 • p.2) '' (Ici 1 ×ˢ sphere (0 : ℂ) 1) := by
        ext z
        simp only [out, mem_compl_iff, mem_ball_zero_iff, not_lt]
        constructor
        · intro hz
          have h0 : 0 < ‖z‖ := zero_lt_one.trans_le hz
          exact ⟨(‖z‖, ‖z‖⁻¹ • z), ⟨hz, mem_sphere_zero_iff_norm.2 (by simp [h0.ne'])⟩,
            smul_inv_smul₀ h0.ne' z⟩
        · rintro ⟨⟨t, u⟩, ⟨ht, hu⟩, rfl⟩
          have ht' : (1 : ℝ) ≤ t := ht
          simp [mem_sphere_zero_iff_norm.1 hu, abs_of_pos (zero_lt_one.trans_le ht'), ht']
      rw [heq]
      exact (isPreconnected_Ici.prod hsc).image _ (by fun_prop)
    have hoΩ : out ⊆ Ωᶜ := compl_subset_compl.2 hsub
    have hΩo : IsOpen Ω := hg.isOpenMap _ (hWo.preimage continuous_subtype_val)
    -- a closed part of the complement inside the disc is empty
    have key : ∀ A B : Set ℂ, IsClosed A → IsClosed B → Disjoint A B → Ωᶜ ⊆ A ∪ B → out ⊆ A →
        Ωᶜ ∩ B = ∅ := by
      intro A B hA hB hAB hcov houtA
      set B' := Ωᶜ ∩ B
      have hB'b : B' ⊆ ball (0 : ℂ) 1 := fun z hz =>
        by_contra fun h => disjoint_left.1 hAB (houtA h) hz.2
      have hB'c : IsCompact B' := (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset
        (hΩo.isClosed_compl.inter hB) (hB'b.trans ball_subset_closedBall)
      set O := Subtype.val '' (g ⁻¹' Aᶜ)
      have hO : IsOpen O := hC.isOpenMap_subtype_val _ (hA.isOpen_compl.preimage hg.continuous)
      set BX := Subtype.val '' (g ⁻¹' B')
      have hBXc : IsClosed BX := (IsCompact.image (hg.isInducing.isCompact_preimage' hB'c
        fun z hz => ⟨ψ.symm ⟨z, hB'b hz⟩, by simp [g]⟩) continuous_subtype_val).isClosed
      have hBXO : BX ⊆ O := image_mono fun y hy => fun h => disjoint_left.1 hAB h hy.2
      have hcase : ∀ y ∈ O, y ∈ W ∨ y ∈ BX := by
        rintro _ ⟨y, hy, rfl⟩
        by_cases hyW : (y : X) ∈ W
        · exact .inl hyW
        · have hyΩ : g y ∈ Ωᶜ := fun ⟨z, hz, hzy⟩ => hyW (hg.injective hzy ▸ hz)
          exact .inr ⟨y, ⟨hyΩ, (hcov hyΩ).resolve_left hy⟩, rfl⟩
      -- it misses the removed set
      have hBM : Disjoint BX M := disjoint_left.2 fun y hyB hyM => hMC fun z hz => by
        by_contra hzC
        obtain ⟨v, hv, hvO, hvB⟩ := hMc O BXᶜ hO hBXc.isOpen_compl
          (fun u hu => (em (u ∈ BX)).imp (fun h => hBXO h) id) ⟨y, hyM, hBXO hyB⟩
          ⟨z, hz, fun ⟨w, _, hw⟩ => hzC (hw ▸ w.2)⟩
        exact (hWC ((hcase v hvO).resolve_right hvB)).2 hv
      -- so it is open
      have hBXo : IsOpen BX := by
        refine isOpen_iff_forall_mem_open.2 fun y hy => ?_
        have hyC : y ∈ C \ M := by
          refine ⟨?_, disjoint_left.1 hBM hy⟩
          obtain ⟨w, -, rfl⟩ := hy
          exact w.2
        refine ⟨connectedComponentIn (C \ M) y ∩ O, fun z hz => ?_,
          hopen.connectedComponentIn.inter hO, mem_connectedComponentIn hyC, hBXO hy⟩
        refine (hcase z hz.2).resolve_left fun hzW => ?_
        have hyW : y ∈ W := by
          rw [show W = _ from connectedComponentIn_eq hzW, ← connectedComponentIn_eq hz.1]
          exact mem_connectedComponentIn hyC
        obtain ⟨w, hw, rfl⟩ := hy
        exact hw.1 (mem_image_of_mem g hyW)
      have hB'o : IsOpen B' := by
        have hB'g : g '' (g ⁻¹' B') = B' := image_preimage_eq_of_subset fun z hz =>
          ⟨ψ.symm ⟨z, hB'b hz⟩, by simp [g]⟩
        rw [← hB'g]
        refine hg.isOpenMap _ ?_
        rw [← preimage_image_eq (g ⁻¹' B') Subtype.val_injective]
        exact hBXo.preimage continuous_subtype_val
      rcases isClopen_iff.1 ⟨hB'c.isClosed, hB'o⟩ with h | h
      · exact h
      · exact absurd (h ▸ hB'c) (noncompact_univ ℂ)
    refine isPreconnected_closed_iff.2 fun A B hA hB hcov ⟨a, haΩ, haA⟩ ⟨b, hbΩ, hbB⟩ => ?_
    by_contra hempty
    have hne : ∀ z ∈ Ωᶜ, z ∈ A → z ∉ B := fun z hz hzA hzB => hempty ⟨z, hz, hzA, hzB⟩
    have hdisj : Disjoint (A ∩ Ωᶜ) (B ∩ Ωᶜ) :=
      disjoint_left.2 fun z hz hz' => hne z hz.2 hz.1 hz'.1
    have hΩc : IsClosed Ωᶜ := hΩo.isClosed_compl
    have hcov' : Ωᶜ ⊆ A ∩ Ωᶜ ∪ B ∩ Ωᶜ := fun z hz => (hcov hz).imp (⟨·, hz⟩) (⟨·, hz⟩)
    rcases isPreconnected_iff_subset_of_disjoint_closed.1 hout _ _ (hA.inter hΩc) (hB.inter hΩc)
      (hoΩ.trans hcov') (by rw [hdisj.inter_eq, inter_empty]) with h | h
    · exact (key _ _ (hA.inter hΩc) (hB.inter hΩc) hdisj hcov' h).subset ⟨hbΩ, hbB, hbΩ⟩
    · exact (key _ _ (hB.inter hΩc) (hA.inter hΩc) hdisj.symm
        (hcov'.trans (union_comm _ _).le) h).subset
        ⟨haΩ, haA, haΩ⟩
  have hsc : IsSimplyConnected Ω := isSimplyConnected_of_isPreconnected_compl
    (hg.isOpenMap _ (hWo.preimage continuous_subtype_val))
    ⟨⟨_, mem_image_of_mem g (show (⟨x, hx.1⟩ : C) ∈ Subtype.val ⁻¹' W from
      mem_connectedComponentIn hx)⟩, hWconn.image g hg.continuous.continuousOn⟩
    (isBounded_ball.subset hsub) hcompl
  rw [hΩ, hg.isEmbedding.isSimplyConnected_image] at hsc
  rw [← hWimage]
  exact IsEmbedding.subtypeVal.isSimplyConnected_image.2 hsc

end Canon

end
