import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.LocalChains
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.MayerVietoris
import Mathlib.Algebra.Group.Subgroup.Finsupp

/-!
# Bounding chains along deformations and embeddings

A cycle that bounds in a set bounds in each part into which the set deforms keeping that part, and
bounding passes back along embeddings.

## Main results

* `Canon.exists_boundary_eq_deformation_sub`;
* `Canon.exists_boundary_eq_of_deformation`;
* `Canon.exists_boundary_eq_preimage`, `Canon.exists_boundary_eq_sub_sum_preimage`;
-/

noncomputable section

open Set
open scoped unitInterval

namespace Canon

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {V V' W : Set X}

/-- Along a deformation of a set that keeps a part, a cycle of the part is homologous there to
its image at the end. -/
theorem exists_boundary_eq_deformation_sub (H : C(I × ↥V, ↥V)) (h0 : ∀ p, H (0, p) = p)
    (hW : ∀ (s : I) (p : ↥V), (p : X) ∈ W → (H (s, p) : X) ∈ W) {n : ℕ}
    {v : singularChains ↥V (n + 1)} (hv : v ∈ chainsWithin (Subtype.val ⁻¹' W) (n + 1))
    (hv0 : singularBoundary _ n v = 0) :
    ∃ d ∈ chainsWithin W (n + 2), singularBoundary X (n + 1) d =
      pushChain ((subtypeInclusion V).comp (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1)
        (ContinuousMap.id _)))) (n + 1) v - pushChain (subtypeInclusion V) (n + 1) v := by
  obtain ⟨v', rfl⟩ := exists_pushChain_eq hv
  have hv'0 : singularBoundary _ n v' = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, hv0, map_zero])
  let G : C(I × ↥(Subtype.val ⁻¹' W : Set ↥V), ↥W) :=
    ⟨fun q => ⟨H (q.1, q.2.1), hW q.1 q.2.1 q.2.2⟩, by fun_prop⟩
  let g : I → C(↥(Subtype.val ⁻¹' W : Set ↥V), ↥W) := fun t => G.comp
    (ContinuousMap.prodMk (ContinuousMap.const _ t) (ContinuousMap.id _))
  have hg : (g 0).Homotopic (g 1) :=
    ⟨{ toContinuousMap := G, map_zero_left := fun _ => rfl, map_one_left := fun _ => rfl }⟩
  obtain ⟨d, hd⟩ := exists_boundary_eq_sub_of_homotopic hg.symm hv'0
  refine ⟨pushChain (subtypeInclusion W) (n + 2) d, pushChain_mem _ (fun x => x.2) _, ?_⟩
  rw [← pushChain_singularBoundary, hd, map_sub, ← pushChain_comp, ← pushChain_comp,
    ← pushChain_comp, ← pushChain_comp]
  congr 2
  exact congrArg (fun f => pushChain f (n + 1)) (ContinuousMap.ext fun p =>
    congrArg Subtype.val (h0 p.1))

/-- A cycle of a part into which a set deforms, keeping the part, bounds there if it bounds in the
set. -/
theorem exists_boundary_eq_of_deformation (hH : ∃ H : C(I × ↥V, ↥V), (∀ p, H (0, p) = p) ∧
      (∀ p, (H (1, p) : X) ∈ V') ∧
        ∀ (s : I) (p : ↥V), (p : X) ∈ V' → (H (s, p) : X) ∈ V')
    {n : ℕ} {q : singularChains X (n + 2)} (hq : q ∈ chainsWithin V (n + 2))
    (hqb : singularBoundary X (n + 1) q ∈ chainsWithin V' (n + 1)) :
    ∃ r ∈ chainsWithin V' (n + 2),
      singularBoundary X (n + 1) r = singularBoundary X (n + 1) q := by
  obtain ⟨H, h0, h1, h2⟩ := hH
  obtain ⟨q', rfl⟩ := exists_pushChain_eq hq
  have hb : singularBoundary _ (n + 1) q' ∈
      chainsWithin (Subtype.val ⁻¹' V' : Set ↥V) (n + 1) := by
    rw [← pushChain_singularBoundary] at hqb
    have := chainRestriction_mem_preimage (U := V) hqb
    rwa [chainRestriction_pushChain] at this
  obtain ⟨e, he, hev⟩ := exists_boundary_eq_deformation_sub H h0 h2 hb
    (singularBoundary_boundary q')
  let h := (subtypeInclusion V).comp (H.comp (ContinuousMap.prodMk (ContinuousMap.const _ 1)
    (ContinuousMap.id _)))
  refine ⟨pushChain h (n + 2) q' - e, sub_mem (pushChain_mem h h1 q') he, ?_⟩
  rw [map_sub, hev, ← pushChain_singularBoundary, ← pushChain_singularBoundary]
  abel

/-- A chain whose image under an embedding bounds in a part of the range bounds over that part. -/
theorem exists_boundary_eq_preimage {g : C(Y, X)} (hg : Topology.IsEmbedding g)
    (hV : V ⊆ range g) {n : ℕ} {y : singularChains Y n} {q : singularChains X (n + 1)}
    (hq : q ∈ chainsWithin V (n + 1)) (hqy : singularBoundary X n q = pushChain g n y) :
    ∃ r ∈ chainsWithin (g ⁻¹' V) (n + 1), singularBoundary Y n r = y := by
  let e : Y ≃ₜ range g := hg.toHomeomorph
  let ge : C(Y, range g) := ⟨e, e.continuous⟩
  let es : C(range g, Y) := ⟨e.symm, e.symm.continuous⟩
  let back : C(↥V, Y) := es.comp ⟨inclusion hV, continuous_inclusion hV⟩
  have hback : g.comp back = subtypeInclusion V := ContinuousMap.ext fun p =>
    congrArg Subtype.val (e.apply_symm_apply (inclusion hV p))
  have hinj : Function.Injective (pushChain g n) := by
    intro p p' hp
    have key : ∀ p, pushChain es n (pushChain ge n p) = p := fun p => by
      rw [← pushChain_comp, show es.comp ge = ContinuousMap.id Y from
        ContinuousMap.ext fun y => e.symm_apply_apply y, pushChain_id]
    rw [← key p, ← key p']
    refine congrArg _ (pushChain_subtypeInclusion_injective (range g) ?_)
    rw [← pushChain_comp, ← pushChain_comp]
    exact hp
  obtain ⟨q', rfl⟩ := exists_pushChain_eq hq
  refine ⟨pushChain back (n + 1) q', pushChain_mem back (fun p => ?_) q', hinj ?_⟩
  · show g (back p) ∈ V
    rw [show g (back p) = (p : X) from DFunLike.congr_fun hback p]
    exact p.2
  · rw [pushChain_singularBoundary, ← pushChain_comp, hback, hqy]

/-- Generators of the cycles of a part of the range of an embedding generate over that part. -/
theorem exists_boundary_eq_sub_sum_preimage {κ : Type*} [Fintype κ] {g : C(Y, X)}
    (hg : Topology.IsEmbedding g) (hV : V ⊆ range g) {z : κ → singularChains Y 1}
    (hgen : ∀ c ∈ chainsWithin V 1, singularBoundary X 0 c = 0 →
      ∃ a : κ → ℤ, ∃ d ∈ chainsWithin V 2,
        singularBoundary X 1 d = c - ∑ k, a k • pushChain g 1 (z k))
    {c : singularChains Y 1} (hc : c ∈ chainsWithin (g ⁻¹' V) 1)
    (hc0 : singularBoundary Y 0 c = 0) :
    ∃ a : κ → ℤ, ∃ d ∈ chainsWithin (g ⁻¹' V) 2,
      singularBoundary Y 1 d = c - ∑ k, a k • z k := by
  obtain ⟨a, d, hd, hdc⟩ := hgen _ (pushChain_mem_chainsWithin g (fun _ h => h) hc)
    (by rw [← pushChain_singularBoundary, hc0, map_zero])
  exact ⟨a, exists_boundary_eq_preimage hg hV hd
    (by simpa only [map_sub, map_sum, map_zsmul] using hdc)⟩

end Canon

end
