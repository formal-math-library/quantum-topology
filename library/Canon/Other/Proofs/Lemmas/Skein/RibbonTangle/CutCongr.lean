import Canon.Other.Proofs.Lemmas.Analysis.MonotoneExtension
import Canon.Other.Proofs.Lemmas.Analysis.SmoothExtension
import Canon.Other.Proofs.Lemmas.Skein.RibbonGraph.PictureParameter
import Canon.Other.Proofs.Lemmas.Skein.RibbonTangle.CollaredPicture

/-!
# A tangle cut out of graphs with one picture in the cube

Collared graphs that show the same in a closed cube have one tangle cut out of them, as their own
cut out tangles differ by numbering and increasing changes of parameter.

## Main results

* `Canon.Skein.RibbonTangle.IsCutOut.of_restrict_eq`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Skein.RibbonTangle

universe u v w

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- A change of parameter of the unit interval with positive derivative extends to the line. -/
lemma exists_extension_unit {ψ : ℝ → ℝ} (hψ : ContDiffOn ℝ ∞ ψ (Icc 0 1))
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, 0 < derivWithin ψ (Icc 0 1) t) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ x, 0 < deriv θ x) ∧ EqOn θ ψ (Icc 0 1) := by
  obtain ⟨g, hg, hgψ⟩ := exists_contDiff_eqOn_Icc zero_lt_one hψ
  obtain ⟨θ, hθ, hθ', -, heq⟩ := exists_extension_deriv_pos isOpen_univ zero_le_one
    (subset_univ _) hg.contDiffOn fun t ht => by
      rw [← (hg.differentiable (by simp) t).derivWithin (uniqueDiffOn_Icc zero_lt_one t ht),
        derivWithin_congr hgψ (hgψ ht)]
      exact hd t ht
  exact ⟨θ, hθ, hθ', heq.trans hgψ⟩

/-- The closed strands of a boxed tangle do not pass the initial ends of the arcs of one with the
same picture. -/
lemma IsBoxed.loop_ne_edge_zero {G G' : Tangle κ Coupon} {δ δ' : ℝ} (hG : IsBoxed G δ)
    (hG' : IsBoxed G' δ') (h : RibbonPicture.ofGraph G = RibbonPicture.ofGraph G')
    (i : Fin G.numEdges) (k : Fin G'.numLoops) (s : ℝ) :
    (G'.loop k s).proj ≠ (G.edge i 0).proj := by
  intro e
  rcases hx : G.endpoint (i, 0) with ⟨c, p⟩ | j
  · have hc : ((fun q : Icc (0 : ℝ × ℝ) 1 => G.coupon c q), G.label c) ∈
        (RibbonPicture.ofGraph G').coupons := h ▸ mem_range_self c
    obtain ⟨c', hc'⟩ := hc
    refine G'.loop_notMem_coupon k s c' ⟨(G.label c).portPoint p,
      (G.label c).portPoint_mem p, ?_⟩
    have he := congrFun (congrArg Prod.fst hc') ⟨_, (G.label c).portPoint_mem p⟩
    refine he.trans (((G.attached i 0 c p hx).2.2.1).symm.trans ?_)
    simpa using e.symm
  · have hf := (hG.free_mem i 0 ⟨j, hx⟩).2.1
    have hl := (hG'.loop_mem k s).2
    have := hG'.pos
    simp only [Fin.val_zero, Nat.cast_zero] at hf
    rw [e, hf] at hl
    linarith

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type w} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {o : ManifoldOrientation I M}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M] in
/-- An injective immersion tells pictures apart. -/
lemma picture_map_injective {φ : Space → M} (hφ : Injective φ)
    (himm : ∀ x, Injective (mfderiv (𝓡 3) I φ x)) :
    Injective (RibbonPicture.map φ : SpacePicture κ Coupon → RibbonPicture κ Coupon I M) := by
  have ht : Injective (tangentMap (𝓡 3) I φ) := by
    rintro ⟨x, v⟩ ⟨y, w⟩ e
    obtain rfl : x = y := hφ (congrArg Bundle.TotalSpace.proj e)
    exact congrArg _ (himm x (eq_of_heq (Bundle.TotalSpace.mk.inj e).2))
  intro P Q e
  refine Prod.ext (Set.image_injective.2 (fun a b hab => ?_) (congrArg Prod.fst e))
    (Set.image_injective.2 (fun a b hab => ?_) (congrArg Prod.snd e))
  · simp only [Prod.mk.injEq] at hab
    exact Prod.ext (ht hab.1) (Prod.ext (ht hab.2.1) hab.2.2)
  · simp only [Prod.mk.injEq] at hab
    exact Prod.ext (funext fun p => hφ (congrFun hab.1 p)) hab.2

/-- A tangle cut out of a collared graph is cut out of every collared graph with the same picture
in the closed cube. -/
theorem IsCutOut.of_restrict_eq {φ : Space → M} {T T' : ClosedEmbeddedRibbonGraph κ Coupon I M}
    {G : Tangle κ Coupon} {δ δ' δ₁ : ℝ} (h : IsCutOut φ T G) (hφ : IsPositiveEmbedding o φ)
    (hT : IsCollared φ T δ) (hT' : IsCollared φ T' δ') (hG : IsBoxed G δ₁)
    (heq : (RibbonPicture.ofGraph T'.1).restrict (φ '' closedBox) =
      (RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)) : IsCutOut φ T' G := by
  obtain ⟨G', δ₂, hG', h'⟩ := hT'.exists_isCutOut hφ
  have hpic : RibbonPicture.ofGraph G = RibbonPicture.ofGraph G' :=
    picture_map_injective h.injective h.immersive
      ((h.restrict_closedBox_eq hφ hT hG).symm.trans (heq.symm.trans
        (h'.restrict_closedBox_eq hφ hT' hG')))
  obtain ⟨eL, eE, eC, ρ, ψ, hcl, hce, hlab, hρ, hψ, hloop, hedge, hcoupon⟩ :=
    EmbeddedRibbonGraph.exists_parameters_of_ofGraph_eq hpic (hG.loop_ne_edge_zero hG' hpic)
      (hG'.loop_ne_edge_zero hG hpic.symm)
  refine ⟨h.smooth, h.injective, h.immersive, h.mem_or_free, h.free_notMem, h.coupon_mem,
    fun σ => ?_, fun c => ?_, fun e t ht hm => ?_, fun c p hp hm => ?_⟩
  · obtain ⟨σ', ρ', hρ', hρd, hcol, hband⟩ : ∃ (σ' : G'.Strand) (ρ' : ℝ → ℝ),
        ContDiff ℝ ∞ ρ' ∧ (∀ x, 0 < deriv ρ' x) ∧ G'.strandColour σ' = G.strandColour σ ∧
          ∀ u ∈ G.domain σ, ρ' u ∈ G'.domain σ' ∧ G'.band σ' (ρ' u) = G.band σ u := by
      rcases σ with i | i
      · exact ⟨Sum.inl (eL i), ρ i, (hρ i).1, (hρ i).2.2, hcl i,
          fun u _ => ⟨mem_univ _, hloop i u⟩⟩
      obtain ⟨θ, hθ, hθ', hEq⟩ := exists_extension_unit (hψ i).1 (hψ i).2.2
      refine ⟨Sum.inr (eE i), θ, hθ, hθ', hce i, fun u hu => ?_⟩
      have hmono : Monotone θ := (strictMono_of_deriv_pos hθ').monotone
      rw [hEq hu]
      refine ⟨⟨?_, ?_⟩, hedge i u hu⟩
      · rw [← (hψ i).2.1.1, ← hEq ⟨le_rfl, zero_le_one⟩, ← hEq hu]
        exact hmono hu.1
      · rw [← (hψ i).2.1.2, ← hEq ⟨zero_le_one, le_rfl⟩, ← hEq hu]
        exact hmono hu.2
    obtain ⟨e, θ, hθ, hθ', hcol', hall⟩ := h'.band_eq σ'
    refine ⟨e, θ ∘ ρ', hθ.comp hρ', fun x => ?_, hcol'.trans hcol, fun u hu => ?_⟩
    · rw [deriv_comp x (hθ.differentiable (by simp) _) (hρ'.differentiable (by simp) _)]
      exact mul_pos (hθ' _) (hρd x)
    · obtain ⟨hu', hb⟩ := hband u hu
      obtain ⟨hu'', hb'⟩ := hall _ hu'
      exact ⟨hu'', hb'.trans (congrArg _ hb)⟩
  · obtain ⟨c', hl, hc'⟩ := h'.coupon_eq (eC c)
    exact ⟨c', hl.trans (hlab c), fun p hp => (hc' p hp).trans (congrArg φ (hcoupon c p hp))⟩
  · have hmem : T'.1.curve e t ∈ ((RibbonPicture.ofGraph T.1).restrict (φ '' closedBox)).ribbonSet
        :=
      heq ▸ ⟨(T'.1.band e t, ⟨T'.1.curve e t, (1 : ℝ) • T'.1.velocity e t⟩, T'.1.strandColour e),
        ⟨⟨e, t, ht, 1, one_pos, rfl⟩, image_mono modelBox_subset_closedBox hm⟩, rfl⟩
    obtain ⟨_, ⟨⟨e₀, t₀, ht₀, r, -, rfl⟩, -⟩, hpt⟩ := hmem
    change T.1.curve e₀ t₀ = T'.1.curve e t at hpt
    obtain ⟨σ, u, hu, hg⟩ := h.covered e₀ t₀ ht₀ (hpt ▸ hm)
    exact ⟨σ, u, hu, hg.trans hpt⟩
  · obtain ⟨c₀, p₀, hp₀, hg⟩ := h'.coupon_covered c p hp hm
    obtain ⟨c₁, rfl⟩ := eC.surjective c₀
    exact ⟨c₁, p₀, hp₀, (congrArg φ (hcoupon c₁ p₀ hp₀)).symm.trans hg⟩

end Canon.Skein.RibbonTangle

end
