/-
The compact manifold of a cusped hyperbolic structure on its interior is the truncation.
-/
import Canon.Bridge.Proofs.Hyperbolic.Filling
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.CoreHomeomorph
import Canon.ThreeDIndex.Invariance.Proofs.CoreUniqueness.CoreLift

/-!
# Compact manifolds with hyperbolic interior

A compact manifold with boundary tori whose interior has a complete hyperbolic structure is
homeomorphic to every horoball truncation of the structure, by a map that is the inclusion below
given heights and whose lift to the part of hyperbolic space over the open core commutes with the
group, is fixed below the heights and carries the band of each horoball into the horoball, to
above any given height near its top.

## Main results

* `SpineCalculus.exists_coreHomeomorph`
-/

noncomputable section

open Set Function Topology
open scoped MatrixGroups Manifold

namespace SpineCalculus

open Canon (IsHoroballTruncationBy IsCuspEnds)
open Canon.IsHoroballTruncationBy (openCore)
open Hyperbolic

/-- **The compact manifold is the truncation.** A compact manifold with boundary tori whose interior
carries a complete structure is homeomorphic to a truncation of the structure by a map that is the
inclusion below the heights `c`, sends the tori to the tori, and has on the part of hyperbolic
space over the open core a lift that commutes with the group, is fixed below the heights and keeps
each horoball of height `c i`, near the top of its band above any given height. -/
theorem exists_coreHomeomorph {M : Type*} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] {r : ℕ} (T : Manifold3.BoundaryTori M r)
    (S : CompleteStructure ↥((𝓡∂ 3).interior M)) {k : ℕ} {g : Fin k → SL(2, ℂ)} {h : Fin k → ℝ}
    {a b : Fin k → ℂ} {M₀ : Type*} [TopologicalSpace M₀]
    {j : M₀ → MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
    {e : Fin k → Canon.Torus → M₀} (H : IsHoroballTruncationBy (otherGroup S.Γ) g h a b j e)
    {η : Fin k → ℝ}
    {E : Fin k → Canon.Torus × ℝ →
      MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3}
    (hE : IsCuspEnds g h a b j e η E) {c : Fin k → ℝ} (hc : ∀ i, η i < c i)
    (hch : ∀ i, c i < h i) :
    ∃ (Φ : M₀ ≃ₜ M) (σ : Fin r ≃ Fin k)
      (G : C({q : UpperHalfSpace // S.otherHomeomorph (S.proj q) ∈ openCore h E}, UpperHalfSpace)),
      (∀ x, j x ∉ ⋃ i, E i '' {p | c i < p.2} → Φ x = (S.otherHomeomorph.symm (j x) : M)) ∧
      (∀ l z, Φ (e (σ l) z) ∈ range (T.torus l)) ∧
      (∀ q x, j x = S.otherHomeomorph (S.proj q.1) → Φ x = (S.proj (G q) : M)) ∧
      (∀ q, S.otherHomeomorph (S.proj q.1) ∉ ⋃ i, E i '' {p | c i < p.2} → G q = q.1) ∧
      (∀ γ ∈ S.Γ, ∀ q q', q'.1 = γ q.1 → G q' = γ (G q)) ∧
      ∀ i, (∀ q, c i ≤ ((g i)⁻¹ • q.1).t → c i ≤ ((g i)⁻¹ • G q).t) ∧
        ∀ R, ∃ δ < h i, ∀ q, δ < ((g i)⁻¹ • q.1).t → R < ((g i)⁻¹ • G q).t := by
  have := H.compactSpace
  have hU := H.isUniformizingGroup
  have := hU.properlyDiscontinuous
  have : T2Space (MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  have := H.isEmbedding.t2Space
  have : SecondCountableTopology (EuclideanHalfSpace 3) :=
    TopologicalSpace.Subtype.secondCountableTopology _
  have : SecondCountableTopology M :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanHalfSpace 3) M
  have hM : Canon.IsTopologicalManifoldWithBoundary 3 M :=
    Canon.isTopologicalManifoldWithBoundary_of_chartedSpace
  -- the collars
  obtain ⟨col₀, hcol₀, hcol₀0, -⟩ := hM.exists_boundaryCollar
  have hbd : Canon.manifoldBoundary 3 M = ⋃ l, range (T.torus l) := by
    rw [Canon.manifoldBoundary_eq_boundary, ← T.iUnion_range]
  have hmem : ∀ l z, T.torus l z ∈ Canon.manifoldBoundary 3 M := fun l z =>
    hbd ▸ mem_iUnion.2 ⟨l, z, rfl⟩
  let col : Fin r → Canon.Torus × Ico (0 : ℝ) 1 → M := fun l x =>
    col₀ (⟨T.torus l x.1, hmem l x.1⟩, x.2)
  have hcol : ∀ l, IsOpenEmbedding (col l) := fun l =>
    hcol₀.comp ((CompleteStructure.isOpenEmbedding_torus T hbd l (hmem l)).prodMap
      IsOpenEmbedding.id)
  have hcol0 : ∀ l z, col l (z, ⟨0, left_mem_Ico.2 one_pos⟩) = T.torus l z := fun l z => hcol₀0 _
  have hdisj : Pairwise fun l l' => Disjoint (range (col l)) (range (col l')) := fun l l' hll' =>
    Set.disjoint_left.2 fun _ ⟨x, hx⟩ ⟨x', hx'⟩ => by
      have h1 := congrArg (fun y => (y.1 : M)) (hcol₀.injective (hx.trans hx'.symm))
      exact Set.disjoint_left.1 (T.disjoint hll') (mem_range_self x.1) ⟨x'.1, h1.symm⟩
  have hint : (𝓡∂ 3).interior M = (⋃ l, range (T.torus l))ᶜ := by
    rw [T.iUnion_range, ModelWithCorners.compl_boundary]
  have hopen : IsOpen ((𝓡∂ 3).interior M) := by
    rw [hint]
    exact (isClosed_iUnion_of_finite fun l =>
      (isCompact_range (T.isEmbedding l).continuous).isClosed).isOpen_compl
  let f : MulAction.orbitRel.Quotient (otherGroup S.Γ) Canon.UpperHalfSpace3 → M :=
    fun x => (S.otherHomeomorph.symm x : M)
  have hf : IsOpenEmbedding f :=
    hopen.isOpenEmbedding_subtypeVal.comp S.otherHomeomorph.symm.isOpenEmbedding
  have hrange : range f = (⋃ l, range fun z => col l (z, ⟨0, left_mem_Ico.2 one_pos⟩))ᶜ := by
    simp only [hcol0]
    rw [← hint]
    exact (S.otherHomeomorph.symm.surjective.range_comp _).trans Subtype.range_coe
  obtain ⟨Φ, σ, hlow, htor, hband, hnear⟩ :=
    exists_homeomorph_truncation hf hcol hdisj hrange hE H.isEmbedding hc hch
  obtain ⟨G, hG, hGfix, hGeq, hGh⟩ := exists_coreLift hf.isEmbedding hE hc hch
    (Φ := (Φ : C(M₀, M))) hlow hband H hnear
  -- the lift in this model of hyperbolic space
  have hproj : ∀ q : UpperHalfSpace, S.otherHomeomorph (S.proj q) =
      H.proj (UpperHalfSpace.toOther q) := fun q => S.otherHomeomorph_proj q
  let inc : {q : UpperHalfSpace // S.otherHomeomorph (S.proj q) ∈ openCore h E} →
      {q : Canon.UpperHalfSpace3 // H.proj q ∈ openCore h E} := fun q =>
    ⟨UpperHalfSpace.toOther q.1, hproj q.1 ▸ q.2⟩
  have hinc : Continuous inc :=
    (UpperHalfSpace.toOther.continuous.comp continuous_subtype_val).subtype_mk _
  have ht : ∀ i (q : UpperHalfSpace),
      ((g i)⁻¹ • UpperHalfSpace.toOther q).height = ((g i)⁻¹ • q).t := fun i q => by
    rw [← UpperHalfSpace.toOther_smul, UpperHalfSpace.toOther_height]
  have hsymm : ∀ q, UpperHalfSpace.toOther (UpperHalfSpace.toOther.symm q) = q :=
    UpperHalfSpace.toOther.apply_symm_apply
  refine ⟨Φ, σ, ⟨fun q => UpperHalfSpace.toOther.symm (G (inc q)),
    UpperHalfSpace.toOther.symm.continuous.comp (G.continuous.comp hinc)⟩, hlow,
    fun l z => ?_, fun q x hx => ?_, fun q hq => ?_, fun γ hγ q q' hqq' => ?_,
    fun i => ⟨fun q hq => ?_, fun R => ?_⟩⟩
  · obtain ⟨w, hw⟩ := htor l z
    exact ⟨w, (hcol0 l w).symm.trans hw⟩
  · refine (hG (inc q) x (hx.trans (hproj q.1))).symm.trans (congrArg Subtype.val ?_)
    apply S.otherHomeomorph.symm_apply_eq.2
    rw [hproj]
    exact congrArg H.proj (hsymm _).symm
  · show UpperHalfSpace.toOther.symm (G (inc q)) = q.1
    rw [hGfix (inc q) (hproj q.1 ▸ hq)]
    exact UpperHalfSpace.toOther.symm_apply_apply _
  · show UpperHalfSpace.toOther.symm (G (inc q')) = γ (UpperHalfSpace.toOther.symm (G (inc q)))
    rw [hGeq (otherGroupEquiv S.Γ ⟨γ, hγ⟩) (inc q) (inc q') (by
      show UpperHalfSpace.toOther q'.1 = _ • UpperHalfSpace.toOther q.1
      rw [otherGroupEquiv_smul, hqq'])]
    refine UpperHalfSpace.toOther.injective ?_
    rw [hsymm, ← otherGroupEquiv_smul (Γ := S.Γ) ⟨γ, hγ⟩, hsymm]
  · show c i ≤ ((g i)⁻¹ • UpperHalfSpace.toOther.symm (G (inc q))).t
    rw [← ht, hsymm]
    exact (hGh i).1 _ (le_of_le_of_eq hq (ht i q.1).symm)
  · obtain ⟨δ, hδ, hδR⟩ := (hGh i).2 R
    refine ⟨δ, hδ, fun q hq => ?_⟩
    show R < ((g i)⁻¹ • UpperHalfSpace.toOther.symm (G (inc q))).t
    rw [← ht, hsymm]
    exact hδR _ (lt_of_lt_of_eq hq (ht i q.1).symm)

end SpineCalculus

end
