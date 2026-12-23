/-
The simplicial volumes of the components of a manifold.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.CutCycle
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Duality
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Norm
import Canon.TuraevViro.GromovNorm.Proofs.Assembly.Toral

/-!
# The components

A real chain restricts to each component, and a fundamental chain to fundamental chains of the
components. So the simplicial volumes of the components add up to at most that of the manifold.

## Main results

* `TuraevViro.Assembly.sum_simplicialVolume_components_le`: the inequality.
-/

noncomputable section

open Set Function Topology TopManifold AlgebraicTopology SingularSubdivision Finsupp
open CategoryTheory Opposite Simplicial
open Manifold3.Straighten Manifold3.GromovThurston Manifold3.Additivity

namespace TuraevViro.Assembly

variable {M : Type} [TopologicalSpace M]

/-- The restriction of a chain to a subset: the simplices elsewhere are dropped. -/
def restrictChain (P : Set M) (k : ℕ) : SChain M k →ₗ[ℤ] SChain ↥P k :=
  open Classical in
  Finsupp.linearCombination ℤ fun σ : C(Splx k, M) =>
    if h : range σ ⊆ P then
      single (⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ : C(Splx k, ↥P)) 1
    else 0

variable {P : Set M}

/-- The restriction of a simplex of the subset. -/
theorem restrictChain_single_of_subset {k : ℕ} {σ : C(Splx k, M)} (h : range σ ⊆ P) :
    restrictChain P k (single σ 1) =
      single (⟨fun t => ⟨σ t, h ⟨t, rfl⟩⟩, σ.continuous.subtype_mk _⟩ : C(Splx k, ↥P)) 1 := by
  rw [restrictChain, linearCombination_single, one_smul, dif_pos h]

/-- The restriction of a simplex elsewhere. -/
theorem restrictChain_single_of_not_subset {k : ℕ} {σ : C(Splx k, M)} (h : ¬ range σ ⊆ P) :
    restrictChain P k (single σ 1) = 0 := by
  rw [restrictChain, linearCombination_single, one_smul, dif_neg h]

/-- A simplex that meets a clopen set lies in it. -/
theorem range_subset_of_mem (hP : IsClopen P) {k : ℕ} {σ : C(Splx k, M)} {t : Splx k}
    (ht : σ t ∈ P) : range σ ⊆ P := by
  have : PreconnectedSpace (Splx k) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin (k + 1))).isPreconnected
  exact (isPreconnected_range σ.continuous).subset_isClopen hP ⟨σ t, ⟨t, rfl⟩, ht⟩

/-- On a clopen set the restriction commutes with the boundary. -/
theorem sbdry_restrictChain (hP : IsClopen P) {k : ℕ} (c : SChain M (k + 1)) :
    sbdry ↥P k (restrictChain P (k + 1) c) = restrictChain P k (sbdry M k c) := by
  suffices h : sbdry ↥P k ∘ₗ restrictChain P (k + 1) = restrictChain P k ∘ₗ sbdry M k from
    LinearMap.congr_fun h c
  refine schain_hom_ext fun σ => ?_
  rw [LinearMap.comp_apply, LinearMap.comp_apply, sbdry_single, map_sum]
  by_cases h : range σ ⊆ P
  · rw [restrictChain_single_of_subset h, sbdry_single]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_zsmul, restrictChain_single_of_subset
      (show range (σ.comp (face k i)) ⊆ P from fun _ ⟨t, ht⟩ => h ⟨_, ht⟩)]
    rfl
  · rw [restrictChain_single_of_not_subset h, map_zero]
    refine (Finset.sum_eq_zero fun i _ => ?_).symm
    rw [map_zsmul, restrictChain_single_of_not_subset (fun h' => h ?_), smul_zero]
    exact range_subset_of_mem hP (h' ⟨stdSimplex.vertex 0, rfl⟩)

/-- The restriction as a map of real chains. -/
theorem exists_realRestrict (P : Set M) (k : ℕ) :
    ∃ r : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ]
        (singularChainComplexB ℝ (univ : Set ↥P)).X k,
      ∀ c, r (realChain M k c) = realChain ↥P k (restrictChain P k c) := by
  obtain ⟨r, hr⟩ := exists_linearMap_ofSimplex ℝ k (X := (univ : Set M))
    (N := (singularChainComplexB ℝ (univ : Set ↥P)).X k) fun s => realChain ↥P k
      (restrictChain P k (single ((⟨Subtype.val, continuous_subtype_val⟩ :
        C((univ : Set M), M)).comp s) 1))
  refine ⟨r, fun c => ?_⟩
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [← smul_single_one, map_zsmul, map_zsmul, map_zsmul, map_zsmul, realChain_single, hr]
    rfl

/-- On a clopen set the restriction keeps the negligible chains. -/
theorem realRestrict_mem_negligible (hP : IsClopen P) {B : Set M} {B' : Set ↥P} {k : ℕ}
    (hB : ∀ y : ↥P, (y : M) ∈ B → y ∈ B')
    {r : (singularChainComplexB ℝ (univ : Set M)).X k →ₗ[ℝ]
        (singularChainComplexB ℝ (univ : Set ↥P)).X k}
    (hr : ∀ c, r (realChain M k c) = realChain ↥P k (restrictChain P k c))
    {w : (singularChainComplexB ℝ (univ : Set M)).X k} (hw : w ∈ negligibleChains B k) :
    r w ∈ negligibleChains B' k := by
  obtain ⟨_, ⟨e, rfl⟩, _, ⟨b, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hw
  rw [map_add]
  refine Submodule.add_mem _ (Submodule.mem_sup_left ?_) (Submodule.mem_sup_right ?_)
  · obtain ⟨r', hr'⟩ := exists_realRestrict P (k + 1)
    refine ⟨r' e, ?_⟩
    have h : ((singularChainComplexB ℝ (univ : Set ↥P)).d (k + 1) k).hom ∘ₗ r' =
        r ∘ₗ ((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom := by
      refine realChain_hom_ext fun σ => ?_
      simp only [LinearMap.comp_apply, hr', d_realChain, hr, sbdry_restrictChain hP]
    exact LinearMap.congr_fun h e
  · rw [← LinearMap.comp_apply (f := r), linearMap_singularChain_eq_sum ℝ k _ b]
    refine Submodule.sum_mem _ fun τ _ => Submodule.smul_mem _ _ ?_
    let s := TopCat.toSSetObjEquiv (TopCat.of B) (op ⦋k⦌) τ
    let σ : C(Splx k, M) := (⟨Subtype.val, continuous_subtype_val⟩ : C(B, M)).comp s
    have hσ : ((inclusionChainMap ℝ univ B (subset_univ B)).f k).hom
        (singularChainComplexB.ofSimplex ℝ k s) = realChain M k (single σ 1) := by
      rw [realChain_single]
      exact singularChainComplexB.map_ofSimplex ℝ _ _
    rw [LinearMap.comp_apply, hσ, hr]
    by_cases h : range σ ⊆ P
    · rw [restrictChain_single_of_subset h]
      refine realChain_mem_range (single_mem_chainsIn ?_ 1)
      rintro _ ⟨t, rfl⟩
      exact hB _ (s t).2
    · rw [restrictChain_single_of_not_subset h, map_zero]
      exact Submodule.zero_mem _

/-- The restriction of the image of a chain of a clopen set. -/
theorem restrictChain_push {Q : Set M} (hPQ : P = Q ∨ Disjoint P Q) {k : ℕ} (w : SChain ↥Q k) :
    (∀ h : P = Q, restrictChain P k (push ⟨Subtype.val, continuous_subtype_val⟩ k w) = h ▸ w) ∧
      (Disjoint P Q →
        restrictChain P k (push ⟨Subtype.val, continuous_subtype_val⟩ k w) = 0) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · subst h
    suffices h : restrictChain P k ∘ₗ push ⟨Subtype.val, continuous_subtype_val⟩ k =
        LinearMap.id from LinearMap.congr_fun h w
    refine schain_hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, push_single, restrictChain_single_of_subset
      (by rintro _ ⟨t, rfl⟩; exact (σ t).2)]
    rfl
  · suffices h : restrictChain P k ∘ₗ push ⟨Subtype.val, continuous_subtype_val⟩ k = 0 from
      LinearMap.congr_fun h w
    refine schain_hom_ext fun σ => ?_
    rw [LinearMap.comp_apply, push_single, restrictChain_single_of_not_subset fun hs =>
      disjoint_left.1 h (hs ⟨stdSimplex.vertex 0, rfl⟩) (σ (stdSimplex.vertex 0)).2]
    rfl

/-- The components, as the pieces of cutting along nothing. -/
abbrev componentSets (M : Type) [TopologicalSpace M] : Set (Set M) :=
  {P | ∃ x ∈ (univ : Set M), P = connectedComponentIn univ x}

/-- **The simplicial volumes of the components add up to at most that of the manifold.** -/
theorem sum_simplicialVolume_components_le (h : IsToralManifold M)
    (μ : ROrientation ℤ 3 ↥(TopManifold.boundary 3 M)ᶜ)
    [Fintype ↥(componentSets M)]
    (ν : ∀ P : ↥(componentSets M),
      ROrientation ℤ 3 ↥(TopManifold.boundary 3 ↥(P : Set M))ᶜ) :
    ∑ P, simplicialVolume (ν P) ≤ simplicialVolume μ := by
  classical
  have := h.compactSpace
  have := h.t2Space
  have := h.manifold.locallyPathConnectedSpace
  let Ps : Set (Set M) := componentSets M
  have hclopen : ∀ P : Ps, IsClopen (P : Set M) := by
    rintro ⟨_, x, -, rfl⟩
    show IsClopen (connectedComponentIn univ x)
    rw [connectedComponentIn_univ]
    exact ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  have hdisj : ∀ P Q : Ps, P ≠ Q → Disjoint (P : Set M) (Q : Set M) := by
    intro P Q hPQ
    obtain ⟨a, -, hP⟩ := P.2
    obtain ⟨b, -, hQ⟩ := Q.2
    refine disjoint_left.2 fun z hza hzb => hPQ (Subtype.ext ?_)
    rw [hP] at hza ⊢
    rw [hQ] at hzb ⊢
    exact (connectedComponentIn_eq hza).trans (connectedComponentIn_eq hzb).symm
  have hcomp : ∀ P : Ps, IsToralManifold ↥(P : Set M) := by
    rintro ⟨_, x, -, rfl⟩
    show IsToralManifold ↥(connectedComponentIn univ x)
    rw [connectedComponentIn_univ]
    exact h.component x
  have hconn : ∀ P : Ps, ConnectedSpace ↥(P : Set M) := by
    rintro ⟨_, x, hx, rfl⟩
    exact isConnected_iff_connectedSpace.1 (isConnected_connectedComponentIn_iff.2 hx)
  let A := manifoldBoundary (2 + 1) M
  have hbd : ∀ (P : Ps) (y : ↥(P : Set M)),
      y ∈ manifoldBoundary (2 + 1) ↥(P : Set M) ↔ (y : M) ∈ A := fun P y =>
    (mem_boundary_iff_of_isOpenEmbedding (hclopen P).isOpen.isOpenEmbedding_subtypeVal y).symm
  let c₀' : ↥(∅ : Set M) × ℝ → M := fun p => p.1.1
  have hc0 : IsOpenEmbedding c₀' := IsOpenEmbedding.of_isEmpty _
  have himg : ∀ s : Set (↥(∅ : Set M) × ℝ), c₀' '' s = ∅ := fun s => by
    simp [eq_empty_of_isEmpty s]
  refine le_csInf ?_ ?_
  · obtain ⟨z, hz, hzμ⟩ := exists_fundamental_chain (n := 2) h.manifold μ
    exact ⟨_, univChain M (2 + 1) z, isCycle_univChain z hz, hzμ, rfl⟩
  rintro _ ⟨c₀, hc₀, hfund, rfl⟩
  refine le_csInf ⟨_, _, isCycleModulo_changeCoeff _ hc₀, rfl, rfl⟩ ?_
  rintro _ ⟨c, hc, hcls, rfl⟩
  -- the chain of the integral class, cut into the components
  set z := ofSubspaceChain 3 c₀ with hzdef
  have hu : univChain M 3 z = c₀ := Manifold3.SmallBoundary.univChain_ofSubspaceChain c₀
  have hz : ∀ τ ∈ (sbdry M 2 z).support, range τ ⊆ A := fun τ hτ =>
    Manifold3.SmallBoundary.range_subset_of_mem_support_sbdry hc₀ hτ
  have hzμ : IsRelativeFundamentalClass μ (relativeClass A z) := by
    rw [relativeClass, hu]
    exact hfund
  obtain ⟨w, v, b, heq, hv, hw⟩ := exists_cut_chain (S := (∅ : Set M)) (c := c₀')
    (N := univ) h.manifold h.tori (k := 0) Homeomorph.empty hc0 (fun x => rfl)
    (by rw [himg]; exact isClosed_empty) (by rw [himg, compl_empty]) Ps rfl μ z hz hzμ
  choose hwb ν' hν' using hw
  have hvA : ∀ τ ∈ v.support, range τ ⊆ A := fun τ hτ => (hv τ hτ).resolve_right fun h' => by
    rw [himg] at h'
    exact h' ⟨stdSimplex.vertex 0, rfl⟩
  choose r hr using fun P : Ps => exists_realRestrict (P : Set M) 3
  -- on each component
  have hpiece : ∀ P : Ps, simplicialVolume (ν P) ≤
      relativeChainNorm univ (manifoldBoundary (2 + 1) ↥(P : Set M)) 3 (r P c) := by
    intro P
    have := (hcomp P).compactSpace
    have := hconn P
    rw [simplicialVolume_eq_of_connectedSpace (hcomp P).manifold (ν' P) (ν P)]
    let B := manifoldBoundary (2 + 1) ↥(P : Set M)
    have hd : r P c - realChain ↥(P : Set M) 3 (w P) ∈ negligibleChains B 3 := by
      have h1 : c - realChain M 3 z ∈ negligibleChains A 3 :=
        sub_mem_negligible hc (isCycleModulo_changeCoeff _ (isCycle_univChain z hz))
          (hcls.trans (by rw [← hu]; rfl))
      have h2 : realChain M 3 z - ∑ Q : Ps, realChain M 3
          (push ⟨Subtype.val, continuous_subtype_val⟩ 3 (w Q)) ∈ negligibleChains A 3 := by
        rw [heq, map_add, map_add, map_sum, add_assoc, add_sub_cancel_left]
        refine Submodule.add_mem _ (Submodule.mem_sup_right (realChain_mem_range ?_))
          (Submodule.mem_sup_left ⟨realChain M 4 b, d_realChain b⟩)
        exact fun τ hτ => hvA τ hτ
      have h3 := realRestrict_mem_negligible (hclopen P) (B' := B)
        (fun y hy => (hbd P y).2 hy) (hr P) (Submodule.add_mem _ h1 h2)
      rw [sub_add_sub_cancel, map_sub, map_sum, Finset.sum_eq_single P (fun Q _ hQ => ?_)
        (by simp), hr, (restrictChain_push (Or.inl rfl) (w P)).1 rfl] at h3
      · exact h3
      · rw [hr, (restrictChain_push (Or.inr (hdisj P Q hQ.symm)) (w Q)).2 (hdisj P Q hQ.symm),
          map_zero]
    have hwc : IsCycleModulo ℝ univ B (subset_univ _) 3 (realChain ↥(P : Set M) 3 (w P)) :=
      isCycleModulo_realChain (n := 2) (hwb P)
    obtain ⟨hcyc, hcl⟩ := isCycle_and_cycleClass_add_of_mem_negligible hd hwc
    rw [add_sub_cancel] at hcyc hcl
    unfold simplicialVolume
    refine le_trans (csInf_le ?_ ⟨univChain _ 3 (w P), isCycle_univChain (w P) (hwb P), hν' P,
      rfl⟩) ?_
    · exact ⟨0, fun r ⟨_, _, _, hr⟩ => hr ▸ (Real.sInf_nonneg
          fun _ ⟨a, _, _, ha⟩ => ha ▸ SingularSubdivision.relativeChainNorm_nonneg a)⟩
    exact (le_of_eq (congrArg _ hcl.symm)).trans (gromovNorm_ofChain_le hcyc)
  refine (Finset.sum_le_sum fun P _ => hpiece P).trans ?_
  -- the norms of the restrictions add up
  set e := singularChainLinearEquivFinsupp ℝ (univ : Set M) 3
  let val : C((univ : Set M), M) := ⟨Subtype.val, continuous_subtype_val⟩
  let s := fun τ => val.comp (TopCat.toSSetObjEquiv (TopCat.of (univ : Set M)) (op ⦋3⦌) τ)
  have hle : ∀ P : Ps, relativeChainNorm univ (manifoldBoundary (2 + 1) ↥(P : Set M)) 3 (r P c) ≤
      ∑ τ ∈ (e c).support,
        if range (s τ) ⊆ (P : Set M) ∧ ¬ range (s τ) ⊆ A then |e c τ| else 0 := by
    intro P
    rw [linearMap_singularChain_eq_sum ℝ 3 (r P) c, Finsupp.sum]
    refine (Finset.le_sum_of_subadditive _ (le_of_eq (by simp [relativeChainNorm]))
      relativeChainNorm_add_le _ _).trans (Finset.sum_le_sum fun τ _ => ?_)
    have hval : singularChainComplexB.ofSimplex ℝ 3
        (TopCat.toSSetObjEquiv (TopCat.of (univ : Set M)) (op ⦋3⦌) τ) =
          realChain M 3 (single (s τ) 1) := (realChain_single (s τ)).symm
    rw [hval, SingularSubdivision.relativeChainNorm_smul, hr]
    by_cases hτ : range (s τ) ⊆ (P : Set M)
    · rw [restrictChain_single_of_subset hτ, relativeChainNorm_realChain_single]
      split_ifs with hB hPA hPA
      · rw [mul_zero]
        exact abs_nonneg _
      · rw [mul_zero]
      · rw [mul_one]
      · refine absurd ?_ hB
        have hA : range (s τ) ⊆ A := not_not.1 fun h' => hPA ⟨hτ, h'⟩
        rintro _ ⟨t, rfl⟩
        exact (hbd P _).2 (hA ⟨t, rfl⟩)
    · rw [restrictChain_single_of_not_subset hτ, map_zero, if_neg (fun h => hτ h.1)]
      simp [relativeChainNorm]
  refine (Finset.sum_le_sum fun P _ => hle P).trans ?_
  rw [Finset.sum_comm]
  unfold relativeChainNorm
  refine Finset.sum_le_sum fun τ _ => ?_
  dsimp only
  by_cases hA : range (s τ) ⊆ A
  · rw [Finset.sum_eq_zero fun P _ => if_neg fun h => h.2 hA]
    split_ifs
    · exact le_rfl
    · exact abs_nonneg _
  split_ifs with h'
  · exact absurd (range_subset_iff.2 h') hA
  let x := s τ (stdSimplex.vertex 0)
  let P₀ : Ps := ⟨connectedComponentIn univ x, x, mem_univ _, rfl⟩
  refine (Finset.sum_eq_single P₀ (fun P _ hP => if_neg fun h => ?_) (by simp)).trans_le ?_
  · exact disjoint_left.1 (hdisj P P₀ hP) (h.1 ⟨_, rfl⟩)
      (mem_connectedComponentIn (mem_univ x))
  · split_ifs
    · exact le_rfl
    · exact abs_nonneg _

end TuraevViro.Assembly
