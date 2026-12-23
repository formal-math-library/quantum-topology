import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.ModTwo
import Mathlib.Topology.Connected.Clopen

/-!
# Singular chains of a space split into open pieces

For a space that is the disjoint union of open subspaces, given by open embeddings, every chain is
a finite sum of chains of the pieces and the pieces contribute independently to homology.
-/

noncomputable section

open Set Topology

namespace Canon

variable {A B W : Type} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W] {n : ℕ}

open scoped Classical in
/-- The part of a chain of `W` that comes from `A` through the map `f`: simplices that do not
factor through `f` are forgotten. -/
def pullChain (f : C(A, W)) (n : ℕ) : singularChains W n →+ singularChains A n :=
  evalChain fun σ ↦ if h : ∃ τ : SingularSimplex A n, f.comp τ = σ then h.choose.toChain else 0

/-- The part over an injective map of a chain pushed forward by it is the chain. -/
lemma pullChain_pushChain {f : C(A, W)} (hf : Function.Injective f) (c : singularChains A n) :
    pullChain f n (pushChain f n c) = c :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (g := AddMonoidHom.id _)
      (f := (pullChain f n).comp (pushChain f n)) fun σ ↦ by
      have h : ∃ τ : SingularSimplex A n, f.comp τ = f.comp σ := ⟨σ, rfl⟩
      simp only [AddMonoidHom.comp_apply, pushChain_toChain, pullChain, evalChain_toChain,
        AddMonoidHom.id_apply, dif_pos h]
      exact congrArg SingularSimplex.toChain
        (ContinuousMap.ext fun t ↦ hf (ContinuousMap.congr_fun h.choose_spec t))) c

/-- Chains pushed forward by a map with disjoint image have no part over `f`. -/
lemma pullChain_pushChain_of_disjoint {f : C(A, W)} {g : C(B, W)}
    (h : Disjoint (range f) (range g)) (c : singularChains B n) :
    pullChain f n (pushChain g n c) = 0 :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (g := 0) (f := (pullChain f n).comp (pushChain g n)) fun σ ↦ by
      have hn : ¬∃ τ : SingularSimplex A n, f.comp τ = g.comp σ := fun ⟨τ, hτ⟩ ↦
        Set.disjoint_left.1 h ⟨τ (stdSimplex.vertex 0), ContinuousMap.congr_fun hτ _⟩
          ⟨σ (stdSimplex.vertex 0), rfl⟩
      simp only [AddMonoidHom.comp_apply, pushChain_toChain, pullChain, evalChain_toChain,
        dif_neg hn, AddMonoidHom.zero_apply]) c

/-- A simplex meeting the image of an embedding with clopen image factors through it. -/
lemma exists_comp_eq_of_mem_range {f : C(A, W)} (hf : IsEmbedding f) (hcl : IsClopen (range f))
    (σ : SingularSimplex W n) {t : stdSimplex ℝ (Fin (n + 1))} (ht : σ t ∈ range f) :
    ∃ τ : SingularSimplex A n, f.comp τ = σ := by
  have : PreconnectedSpace (stdSimplex ℝ (Fin (n + 1))) :=
    Subtype.preconnectedSpace (convex_stdSimplex ℝ _).isPreconnected
  have hσ : ∀ s, ∃ a, f a = σ s := fun s ↦
    show s ∈ σ ⁻¹' range f from
      ((hcl.preimage σ.continuous).eq_univ ⟨t, ht⟩).symm ▸ mem_univ s
  choose g hg using hσ
  refine ⟨⟨g, hf.isInducing.continuous_iff.2 ?_⟩, ContinuousMap.ext hg⟩
  simpa only [Function.comp_def, hg] using σ.continuous

/-- The part over an embedding with clopen image commutes with the boundary. -/
lemma pullChain_singularBoundary {f : C(A, W)} (hf : IsEmbedding f) (hcl : IsClopen (range f))
    (c : singularChains W (n + 1)) :
    pullChain f n (singularBoundary W n c) = singularBoundary A n (pullChain f (n + 1) c) :=
  DFunLike.congr_fun
    (singularChains_addHom_ext (f := (pullChain f n).comp (singularBoundary W n))
      (g := (singularBoundary A n).comp (pullChain f (n + 1))) fun σ ↦ by
      simp only [AddMonoidHom.comp_apply, singularBoundary_toChain, map_sum, map_zsmul]
      by_cases h : ∃ τ : SingularSimplex A (n + 1), f.comp τ = σ
      · simp only [pullChain, evalChain_toChain, dif_pos h, singularBoundary_toChain]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : ∃ τ : SingularSimplex A n, f.comp τ = σ.face i :=
          ⟨h.choose.face i, by rw [SingularSimplex.face, SingularSimplex.face,
            ← ContinuousMap.comp_assoc, h.choose_spec]⟩
        rw [dif_pos hi]
        congr 1
        refine congrArg SingularSimplex.toChain (ContinuousMap.ext fun t ↦ hf.injective ?_)
        exact (ContinuousMap.congr_fun hi.choose_spec t).trans
          (ContinuousMap.congr_fun h.choose_spec _).symm
      · simp only [pullChain, evalChain_toChain, dif_neg h, map_zero]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [dif_neg, zsmul_zero]
        rintro ⟨τ, hτ⟩
        exact h (exists_comp_eq_of_mem_range hf hcl σ
          (t := stdSimplex.map i.succAbove (stdSimplex.vertex 0))
          ⟨τ (stdSimplex.vertex 0), ContinuousMap.congr_fun hτ _⟩)) c

section Partition

variable {ι : Type} {P : ι → Type} [∀ i, TopologicalSpace (P i)] {f : ∀ i, C(P i, W)}
  (hf : ∀ i, IsOpenEmbedding (f i))
  (hdisj : Pairwise fun i j ↦ Disjoint (range (f i)) (range (f j)))
  (hcov : ∀ w, ∃ i, w ∈ range (f i))

include hf hdisj hcov

/-- Each piece is clopen. -/
lemma isClopen_range_piece (i : ι) : IsClopen (range (f i)) := by
  refine ⟨⟨isOpen_iff_forall_mem_open.2 fun w hw ↦ ?_⟩, (hf i).isOpen_range⟩
  obtain ⟨j, hj⟩ := hcov w
  exact ⟨range (f j),
    fun v hv ↦ Set.disjoint_right.1 (hdisj fun hij : i = j ↦ hw (by rw [hij]; exact hj)) hv,
    (hf j).isOpen_range, hj⟩

/-- Every chain is the sum of its parts in the pieces, finitely many of which are nonzero. -/
theorem exists_eq_sum_pullChain (c : singularChains W n) :
    ∃ s : Finset ι, (∀ i ∉ s, pullChain (f i) n c = 0) ∧
      ∑ i ∈ s, pushChain (f i) n (pullChain (f i) n c) = c := by
  classical
  have hext : ∀ {c : singularChains W n} {s t : Finset ι}, s ⊆ t →
      (∀ i ∉ s, pullChain (f i) n c = 0) →
      ∑ i ∈ t, pushChain (f i) n (pullChain (f i) n c) =
        ∑ i ∈ s, pushChain (f i) n (pullChain (f i) n c) := fun hst h ↦
    (Finset.sum_subset hst fun i _ hi ↦ by rw [h i hi, map_zero]).symm
  let H : AddSubgroup (singularChains W n) :=
    { carrier := {c | ∃ s : Finset ι, (∀ i ∉ s, pullChain (f i) n c = 0) ∧
        ∑ i ∈ s, pushChain (f i) n (pullChain (f i) n c) = c}
      zero_mem' := ⟨∅, fun i _ ↦ map_zero _, by simp⟩
      add_mem' := by
        rintro a b ⟨s, hs, hsum⟩ ⟨t, ht, htsum⟩
        refine ⟨s ∪ t, fun i hi ↦ ?_, ?_⟩
        · simp only [Finset.mem_union, not_or] at hi
          rw [map_add, hs i hi.1, ht i hi.2, add_zero]
        · simp only [map_add, Finset.sum_add_distrib]
          rw [hext Finset.subset_union_left hs, hext Finset.subset_union_right ht, hsum, htsum]
      neg_mem' := by
        rintro a ⟨s, hs, hsum⟩
        exact ⟨s, fun i hi ↦ by rw [map_neg, hs i hi, neg_zero],
          by simp only [map_neg, Finset.sum_neg_distrib, hsum]⟩ }
  refine chainsOf_le (H := H) (fun σ _ ↦ ?_) (by rw [chainsOf_true]; exact AddSubgroup.mem_top c)
  obtain ⟨i, hi⟩ := hcov (σ (stdSimplex.vertex 0))
  obtain ⟨τ, rfl⟩ := exists_comp_eq_of_mem_range (hf i).isEmbedding
    (isClopen_range_piece hf hdisj hcov i) σ hi
  rw [← pushChain_toChain]
  refine ⟨{i}, fun j hj ↦ pullChain_pushChain_of_disjoint (hdisj ?_) _, ?_⟩
  · simpa using hj
  · rw [Finset.sum_singleton, pullChain_pushChain (hf i).injective]

/-- A class of positive degree is a finite sum of classes of the pieces. -/
theorem exists_eq_sum_reducedMap (x : ReducedHomology W (n + 1)) :
    ∃ (s : Finset ι) (a : ∀ i, ReducedHomology (P i) (n + 1)),
      ∑ i ∈ s, reducedMap (f i) (n + 1) (a i) = x := by
  obtain ⟨z, rfl⟩ := reducedClass_surjective x
  obtain ⟨s, -, hs⟩ := exists_eq_sum_pullChain hf hdisj hcov z.1
  have hz : ∀ i, pullChain (f i) (n + 1) z.1 ∈ reducedCycles (P i) (n + 1) := fun i ↦ by
    show singularBoundary (P i) n _ = 0
    rw [← pullChain_singularBoundary (hf i).isEmbedding (isClopen_range_piece hf hdisj hcov i),
      show singularBoundary W n z.1 = 0 from z.2, map_zero]
  refine ⟨s, fun i ↦ reducedClass ⟨_, hz i⟩, ?_⟩
  simp only [reducedMap_reducedClass, ← map_sum]
  refine congrArg reducedClass (Subtype.ext ?_)
  rw [AddSubgroup.val_finsetSum]
  exact hs

/-- Classes of different pieces are independent. -/
theorem eq_zero_of_sum_reducedMap_eq_zero {s : Finset ι} {a : ∀ i, ReducedHomology (P i) n}
    (h : ∑ i ∈ s, reducedMap (f i) n (a i) = 0) {i : ι} (hi : i ∈ s) : a i = 0 := by
  classical
  choose z hz using fun i ↦ reducedClass_surjective (a i)
  simp only [← hz, reducedMap_reducedClass, ← map_sum] at h
  obtain ⟨w, hw⟩ := reducedClass_eq_zero.1 h
  rw [AddSubgroup.val_finsetSum] at hw
  rw [← hz i]
  refine reducedClass_eq_zero.2 ⟨pullChain (f i) (n + 1) w, ?_⟩
  rw [← pullChain_singularBoundary (hf i).isEmbedding (isClopen_range_piece hf hdisj hcov i), hw,
    map_sum, Finset.sum_eq_single i]
  · exact pullChain_pushChain (hf i).injective _
  · exact fun j _ hj ↦ pullChain_pushChain_of_disjoint (hdisj hj.symm) _
  · exact fun hn ↦ absurd hi hn

/-- With path-connected pieces, a chain of points whose coefficients add up to zero in every
piece bounds. -/
theorem exists_boundary_eq_of_pullChain [∀ i, PathConnectedSpace (P i)] {z : singularChains W 0}
    (hz : ∀ i, chainAugmentation (P i) (pullChain (f i) 0 z) = 0) :
    ∃ w, singularBoundary W 0 w = z := by
  obtain ⟨s, -, hs⟩ := exists_eq_sum_pullChain hf hdisj hcov z
  choose w hw using fun i ↦ exists_boundary_eq_of_chainAugmentation_eq_zero (hz i)
  refine ⟨∑ i ∈ s, pushChain (f i) 1 (w i), ?_⟩
  rw [map_sum]
  simp only [← pushChain_singularBoundary, hw]
  exact hs

end Partition

end Canon
