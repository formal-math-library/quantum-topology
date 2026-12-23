/-
The common cells of neighbouring blocks as three-dimensional complexes.
-/
import Canon.Bridge.Proofs.PiecewiseLinear.ShadowBlocks.EdgeProduct
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Setting.FacetConnected

/-!
# Common cells of neighbouring blocks

In a triangulated 4-manifold the cell common to the blocks of a face and of a proper face of it
is the space of a complex with faces of at most four vertices, one of which has four: nested
faces of the derived complex up to a top one give it.

## Main results

* `HandleCalculus.exists_junctionComplex`: the complex.
-/

noncomputable section

open Set Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet space_restrict)

namespace HandleCalculus

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [DecidableEq E] {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c}
  {σ e : Finset E}

/-- **The complex of a common cell.** -/
theorem exists_junctionComplex (hK : K.IsCombinatorialManifoldWithBoundary 4)
    (hc₁ : IsCentreMap (derived K c hc) c₁) (hσ : σ ∈ K.faces) (he : e ∈ K.faces)
    (heσ' : e ⊂ σ) :
    ∃ C : SimplicialComplex ℝ E, C.faces.Finite ∧
      C.space = dualCell (derived K c hc) c₁ {c σ, c e} ∧
      (∀ s ∈ C.faces, s.card ≤ 4) ∧ ∃ s ∈ C.faces, s.card = 4 := by
  classical
  set T := derived K c hc
  have hT : T.faces.Finite := finite_derived hK.1
  set P : Finset E := {c σ, c e}
  have heσ : e ⊆ σ := heσ'.subset
  have hne : c σ ≠ c e := fun h ↦ heσ'.ne (hc.injOn he hσ h.symm)
  set A := c₁ '' {r ∈ T.faces | r ∈ {r : Finset E | P ⊆ r}}
  refine ⟨restrict (derived T c₁ hc₁) A, (finite_derived hT).subset fun _ hs ↦ hs.1,
    space_restrict.trans ((chainSet_eq_fullSet_derived hc₁).symm.trans dualCell_eq_chainSet.symm),
    fun s hs ↦ ?_, ?_⟩
  · obtain ⟨hsT, hsA⟩ := hs
    obtain ⟨C, hC, -, rfl⟩ := mem_derived.1 hsT
    have hP : ∀ r ∈ C, P ⊆ r := fun r hr ↦ by
      obtain ⟨q, hq, hqr⟩ := hsA (Finset.mem_coe.2 (Finset.mem_image_of_mem c₁ hr))
      exact hc₁.injOn hq.1 (hC.1 r hr) hqr ▸ hq.2
    refine Finset.card_image_le.trans ?_
    have hKc : ∀ r ∈ C, r.card ∈ Finset.Icc 2 5 := fun r hr ↦ by
      refine Finset.mem_Icc.2
        ⟨(Finset.card_pair hne).symm.trans_le (Finset.card_le_card (hP r hr)), ?_⟩
      obtain ⟨F, hF, -, hFr⟩ := mem_derived.1 (hC.1 r hr)
      rw [← hFr]
      refine Finset.card_image_le.trans ?_
      have hinj : InjOn Finset.card (F : Set (Finset E)) := fun a ha b hb h ↦
        (hF.2 a ha b hb).elim (fun hle ↦ Finset.eq_of_subset_of_card_le hle h.ge)
          fun hle ↦ (Finset.eq_of_subset_of_card_le hle h.le).symm
      calc F.card = (F.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
        _ ≤ (Finset.Icc 1 5).card := Finset.card_le_card fun n hn ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
          exact Finset.mem_Icc.2 ⟨Finset.card_pos.2 (K.nonempty_of_mem_faces (hF.1 a ha)),
            card_le_of_isCombinatorialManifoldWithBoundary hK (hF.1 a ha)⟩
        _ = 5 := by simp
    have hinj : InjOn Finset.card (C : Set (Finset E)) := fun a ha b hb h ↦
      (hC.2 a ha b hb).elim (fun hle ↦ Finset.eq_of_subset_of_card_le hle h.ge)
        fun hle ↦ (Finset.eq_of_subset_of_card_le hle h.le).symm
    calc C.card = (C.image Finset.card).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.Icc 2 5).card := Finset.card_le_card fun n hn ↦ by
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hn
        exact hKc a ha
      _ = 4 := by simp
  · -- nested faces up to a top one
    have hTm : T.IsCombinatorialManifoldWithBoundary 4 :=
      isCombinatorialManifoldWithBoundary_of_bijOn (m := 3) hK hT (f := id)
        ⟨isPiecewiseAffineOn_continuousAffineMap (ContinuousAffineMap.id ℝ E) _,
          (isSubdivision_derived hc).space_eq ▸ bijOn_id _⟩
    have hPT : P ∈ T.faces := mem_derived.2 ⟨{σ, e}, ⟨by simp [hσ, he],
      by simp [heσ]⟩, by simp, by simp [P]⟩
    obtain ⟨U, hU, hPU, hUc⟩ := exists_topFace (m := 3) hTm hPT
    have hPc : P.card = 2 := Finset.card_pair hne
    obtain ⟨Q, hPQ, hQU, hQc⟩ := Finset.exists_subsuperset_card_eq hPU
      (show P.card ≤ 4 by omega) (show 4 ≤ U.card by omega)
    obtain ⟨Q', hPQ', hQ'Q, hQ'c⟩ := Finset.exists_subsuperset_card_eq hPQ
      (show P.card ≤ 3 by omega) (show 3 ≤ Q.card by omega)
    set C : Finset (Finset E) := {P, Q', Q, U}
    have hall : ∀ r ∈ C, P ⊆ r ∧ r ⊆ U := fun r hr ↦ by
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl | rfl | rfl
      exacts [⟨subset_rfl, hPU⟩, ⟨hPQ', hQ'Q.trans hQU⟩, ⟨hPQ, hQU⟩, ⟨hPU, subset_rfl⟩]
    have hC : IsFaceChain T C := by
      refine ⟨fun r hr ↦ T.down_closed hU (hall r hr).2
        ((Finset.card_pos.1 (by omega : 0 < P.card)).mono (hall r hr).1), fun a ha b hb ↦ ?_⟩
      have h₁ := hall a ha
      have h₂ := hall b hb
      simp only [C, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl | rfl <;>
        first
        | exact .inl subset_rfl | exact .inl h₂.1 | exact .inr h₁.1 | exact .inl h₁.2
        | exact .inr h₂.2 | exact .inl hQ'Q | exact .inr hQ'Q
    have hcardC : C.card = 4 := by
      have hne' : ∀ a b : Finset E, a.card ≠ b.card → a ≠ b := fun a b h he ↦ h (he ▸ rfl)
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
        Finset.card_pair (hne' Q U (by omega))]
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne' _ _ (by omega), hne' _ _ (by omega)⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨hne' _ _ (by omega), hne' _ _ (by omega), hne' _ _ (by omega)⟩
    refine ⟨C.image c₁, ⟨mem_derived.2 ⟨C, hC, Finset.card_pos.1 (by omega), rfl⟩, ?_⟩, ?_⟩
    · rw [Finset.coe_image]
      exact image_mono fun r hr ↦ ⟨hC.1 r hr, (hall r hr).1⟩
    · rw [Finset.card_image_of_injOn (hc₁.injOn.mono fun r hr ↦ hC.1 r hr), hcardC]

end HandleCalculus

end
