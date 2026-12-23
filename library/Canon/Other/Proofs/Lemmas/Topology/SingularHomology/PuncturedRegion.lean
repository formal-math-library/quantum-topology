import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CyclesOffSubset
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.EuclideanPair
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# Cycles of a punctured contractible region

In a contractible open set a cycle missing a point that has a coordinate ball inside the set bounds
off that point, unless its degree is that of the sphere about it. The same holds off a subset whose
complement in the set is homeomorphic to the punctured set.

## Main results

* `Canon.exists_boundary_eq_punctured_contractible`;
* `Canon.exists_boundary_eq_of_homeomorph_punctured`;
* `Canon.exists_boundary_eq_off_regions`, `Canon.exists_boundary_eq_off_finite`.
-/

noncomputable section

open Set Topology Module

namespace Canon

variable {X : Type} [TopologicalSpace X] {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {U A : Set X} {c : E → X} {n : ℕ}

/-- Below the sphere's degree a cycle of a punctured contractible open set bounds there. -/
theorem exists_boundary_eq_punctured_contractible (hU : IsOpen U) [ContractibleSpace U]
    [T1Space X] (hc : IsOpenEmbedding c) (hcU : range c ⊆ U) (hn : n + 2 < finrank ℝ E)
    {y : singularChains X (n + 1)} (hy : y ∈ chainsWithin (U \ {c 0}) (n + 1))
    (hy0 : singularBoundary X n y = 0) :
    ∃ v ∈ chainsWithin (U \ {c 0}) (n + 2), singularBoundary X (n + 1) v = y := by
  obtain ⟨y', rfl⟩ := exists_pushChain_eq (chainsWithin_mono sdiff_subset hy)
  have hy' : singularBoundary _ n y' = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, hy0, map_zero])
  have := subsingleton_reducedHomology_of_contractible (X := U) (n := n + 1)
  obtain ⟨a, ha⟩ := reducedClass_eq_zero.1
    (Subsingleton.elim (reducedClass (⟨y', hy'⟩ : reducedCycles U _)) 0)
  have hcov : U ⊆ U \ {c 0} ∪ range c := fun x hx => by
    by_cases h : x = c 0
    exacts [Or.inr ⟨0, h.symm⟩, Or.inl ⟨hx, h⟩]
  refine exists_boundary_eq_left (hU.sdiff isClosed_singleton) hc.isOpen_range
    (fun z hz q hq hqz => ?_)
    hy (c := pushChain (subtypeInclusion U) (n + 2) a) (chainsWithin_mono hcov
      (pushChain_mem _ (fun x => x.2) a)) (by rw [← pushChain_singularBoundary, ha])
  let cm : C(E, X) := ⟨c, hc.continuous⟩
  let r : C(range c, E) := hc.toIsEmbedding.toHomeomorph.symm
  have hcr : cm.comp r = subtypeInclusion (range c) := by
    ext x
    exact congrArg Subtype.val (hc.toIsEmbedding.toHomeomorph.apply_symm_apply x)
  obtain ⟨q', rfl⟩ := exists_pushChain_eq hq
  set q₁ := pushChain r (n + 2) q'
  have hq₁ : pushChain cm (n + 2) q₁ = pushChain (subtypeInclusion _) (n + 2) q' := by
    rw [← pushChain_comp, hcr]
  have hz₁ : singularBoundary E (n + 1) q₁ ∈ chainsWithin ({0}ᶜ : Set E) (n + 1) := by
    rw [← pushChain_singularBoundary]
    refine pushChain_mem_chainsWithin r (A := Subtype.val ⁻¹' ({c 0}ᶜ : Set X)) ?_ ?_
    · intro x hx h0
      refine hx ?_
      have := congrArg (fun f : C(range c, X) => f x) hcr
      simp only [ContinuousMap.comp_apply] at this
      exact this.symm.trans (congrArg c h0)
    · have := chainRestriction_mem_preimage (U := range c) (A := ({c 0}ᶜ : Set X))
        (chainsWithin_mono (fun x (hx : x ∈ (U \ {c 0}) ∩ range c) => hx.1.2) hz)
      rwa [← hqz, ← pushChain_singularBoundary, chainRestriction_pushChain] at this
  obtain ⟨v, hv, hvq⟩ := exists_boundary_eq_of_punctured (by omega) (by omega) hz₁
    (singularBoundary_mem_reducedCycles q₁)
  have hmaps : MapsTo cm ({0}ᶜ : Set E) (U \ {c 0}) := fun x hx =>
    ⟨hcU ⟨x, rfl⟩, fun h => hx (hc.injective h)⟩
  refine ⟨pushChain cm (n + 2) v, pushChain_mem_chainsWithin cm hmaps hv, ?_⟩
  rw [← pushChain_singularBoundary, hvq, pushChain_singularBoundary, hq₁, hqz]

/-- Below the sphere's degree a cycle of a contractible open set off a subset whose complement
there is a punctured copy of the set bounds there. -/
theorem exists_boundary_eq_of_homeomorph_punctured (hU : IsOpen U) [ContractibleSpace U]
    [T1Space X] (hc : IsOpenEmbedding c) (hcU : range c ⊆ U) (hn : n + 2 < finrank ℝ E)
    (g : ↥(U \ A) ≃ₜ ↥(U \ {c 0})) {y : singularChains X (n + 1)}
    (hy : y ∈ chainsWithin (U \ A) (n + 1)) (hy0 : singularBoundary X n y = 0) :
    ∃ v ∈ chainsWithin (U \ A) (n + 2), singularBoundary X (n + 1) v = y := by
  obtain ⟨y', rfl⟩ := exists_pushChain_eq hy
  have hy' : singularBoundary _ n y' = 0 := pushChain_subtypeInclusion_injective _ (by
    rw [pushChain_singularBoundary, hy0, map_zero])
  let g₁ : C(↥(U \ A), ↥(U \ {c 0})) := ⟨g, g.continuous⟩
  let g₂ : C(↥(U \ {c 0}), ↥(U \ A)) := ⟨g.symm, g.symm.continuous⟩
  obtain ⟨v, hv, hvy⟩ := exists_boundary_eq_punctured_contractible (n := n) hU hc hcU hn
    (y := pushChain (subtypeInclusion _) (n + 1) (pushChain g₁ (n + 1) y'))
    (pushChain_mem _ (fun x => x.2) _)
    (by rw [← pushChain_singularBoundary, ← pushChain_singularBoundary, hy', map_zero, map_zero])
  obtain ⟨v', rfl⟩ := exists_pushChain_eq hv
  rw [← pushChain_singularBoundary] at hvy
  refine ⟨pushChain (subtypeInclusion _) (n + 2) (pushChain g₂ (n + 2) v'),
    pushChain_mem _ (fun x => x.2) _, ?_⟩
  rw [← pushChain_singularBoundary, ← pushChain_singularBoundary,
    pushChain_subtypeInclusion_injective _ hvy]
  refine congrArg _ ((pushChain_comp g₂ g₁ y').symm.trans ?_)
  have e : g₂.comp g₁ = ContinuousMap.id ↥(U \ A) := by ext x; simp [g₁, g₂]
  rw [e, pushChain_id]

/-- A cycle that bounds in an open set of a vector space bounds there off compact parts of finitely
many disjoint contractible regions, the complement of each part in its region a punctured copy of
it. -/
theorem exists_boundary_eq_off_regions {ι : Type*} (I : Finset ι) {W : Set E} (hW : IsOpen W)
    {R K : ι → Set E} (hR : ∀ s ∈ I, IsOpen (R s) ∧ ContractibleSpace (R s) ∧ R s ⊆ W ∧
      IsCompact (K s) ∧ K s ⊆ R s ∧ ∃ p ∈ R s, Nonempty (↥(R s \ K s) ≃ₜ ↥(R s \ {p})))
    (hdis : (I : Set ι).PairwiseDisjoint R) (hn : n + 2 < finrank ℝ E)
    {z : singularChains E (n + 1)} (hz : z ∈ chainsWithin (W \ ⋃ s ∈ I, K s) (n + 1))
    {S : singularChains E (n + 2)} (hS : S ∈ chainsWithin W (n + 2))
    (hSz : singularBoundary E (n + 1) S = z) :
    ∃ S' ∈ chainsWithin (W \ ⋃ s ∈ I, K s) (n + 2), singularBoundary E (n + 1) S' = z := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨S, by simpa using hS, hSz⟩
  | @insert a I ha ih =>
    obtain ⟨hRo, hRc, hRW, hKc, hKR, p, hp, ⟨g⟩⟩ := hR a (Finset.mem_insert_self a I)
    have hsub : W \ ⋃ s ∈ insert a I, K s = (W \ ⋃ s ∈ I, K s) \ K a := by
      rw [Finset.set_biUnion_insert, union_comm, sdiff_sdiff]
    obtain ⟨S₁, hS₁, hS₁z⟩ := ih (fun s hs => hR s (Finset.mem_insert_of_mem hs))
      (hdis.subset (Finset.coe_subset.2 (Finset.subset_insert a I)))
      (chainsWithin_mono (sdiff_subset_sdiff_right (biUnion_subset_biUnion_left fun s hs =>
        Finset.mem_insert_of_mem hs)) hz)
    rw [hsub] at hz ⊢
    have hWI : IsOpen (W \ ⋃ s ∈ I, K s) := hW.sdiff (isClosed_biUnion_finset fun s hs =>
      (hR s (Finset.mem_insert_of_mem hs)).2.2.2.1.isClosed)
    have hRI : R a ⊆ W \ ⋃ s ∈ I, K s := fun x hx => ⟨hRW hx, fun h => by
      obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 h
      exact Set.disjoint_left.1 (hdis (Finset.mem_insert_self a I)
        (Finset.mem_insert_of_mem hs) fun e => ha (e ▸ hs)) hx
        ((hR s (Finset.mem_insert_of_mem hs)).2.2.2.2.1 hxs)⟩
    have hover : ∀ y ∈ chainsWithin (((W \ ⋃ s ∈ I, K s) \ K a) ∩ R a) (n + 1),
        ∀ q ∈ chainsWithin (R a) (n + 2), singularBoundary E (n + 1) q = y →
          ∃ r ∈ chainsWithin ((W \ ⋃ s ∈ I, K s) \ K a) (n + 2),
            singularBoundary E (n + 1) r = y := fun y hy q _ hqy => by
      obtain ⟨ρ, hρ, hball⟩ := Metric.isOpen_iff.1 hRo p hp
      set c := OpenPartialHomeomorph.univBall p ρ
      have hcs : c.source = univ := OpenPartialHomeomorph.univBall_source _ _
      have hcU : range c ⊆ R a := range_subset_iff.2 fun x => hball (by
        rw [← OpenPartialHomeomorph.univBall_target p hρ]
        exact c.map_source (by simp [hcs]))
      have hc0 : c (0 : E) = p := OpenPartialHomeomorph.univBall_apply_zero _ _
      obtain ⟨v, hv, hvy⟩ := exists_boundary_eq_of_homeomorph_punctured (c := c) hRo
        (c.isOpenEmbedding hcs) hcU hn (A := K a) (g.trans (Homeomorph.setCongr (by rw [hc0])))
        (chainsWithin_mono (fun x hx => (⟨hx.2, hx.1.2⟩ : x ∈ R a \ K a)) hy)
        (by rw [← hqy, singularBoundary_boundary])
      exact ⟨v, chainsWithin_mono (fun x hx => (⟨hRI hx.1, hx.2⟩ : x ∈ _ \ K a)) hv, hvy⟩
    refine exists_boundary_eq_left (hWI.sdiff hKc.isClosed) hRo hover hz (c := S₁) ?_ hS₁z
    refine chainsWithin_mono (fun x hx => ?_) hS₁
    by_cases h : x ∈ K a
    exacts [Or.inr (hKR h), Or.inl ⟨hx, h⟩]

/-- A cycle that bounds in an open set of a vector space bounds there off finitely many
points. -/
theorem exists_boundary_eq_off_finite {W P : Set E} (hW : IsOpen W) (hP : P.Finite)
    (hn : n + 2 < finrank ℝ E) {z : singularChains E (n + 1)}
    (hz : z ∈ chainsWithin (W \ P) (n + 1)) {S : singularChains E (n + 2)}
    (hS : S ∈ chainsWithin W (n + 2)) (hSz : singularBoundary E (n + 1) S = z) :
    ∃ S' ∈ chainsWithin (W \ P) (n + 2), singularBoundary E (n + 1) S' = z := by
  have hfin := hP.subset (inter_subset_right (s := W))
  obtain ⟨U, hU, hdis⟩ := hfin.t2_separation
  choose! ε hε hεU using fun p (hp : p ∈ W ∩ P) =>
    Metric.isOpen_iff.1 (hW.inter (hU p).2) p ⟨hp.1, (hU p).1⟩
  have hWP : W \ ⋃ p ∈ hfin.toFinset, {p} = W \ P := by
    ext x
    simp +contextual
  rw [← hWP] at hz ⊢
  refine exists_boundary_eq_off_regions hfin.toFinset hW (R := fun p => Metric.ball p (ε p))
    (fun p hp => ?_) (fun p hp q hq hpq => (hdis (hfin.mem_toFinset.1 hp) (hfin.mem_toFinset.1 hq)
      hpq).mono (fun x hx => (hεU p (hfin.mem_toFinset.1 hp) hx).2)
      fun x hx => (hεU q (hfin.mem_toFinset.1 hq) hx).2) hn hz hS hSz
  have hmem := hfin.mem_toFinset.1 hp
  have hpp : p ∈ Metric.ball p (ε p) := Metric.mem_ball_self (hε p hmem)
  exact ⟨Metric.isOpen_ball, (convex_ball p _).contractibleSpace ⟨p, hpp⟩,
    fun x hx => (hεU p hmem hx).1, isCompact_singleton, singleton_subset_iff.2 hpp, p, hpp,
    ⟨Homeomorph.refl _⟩⟩

end Canon
