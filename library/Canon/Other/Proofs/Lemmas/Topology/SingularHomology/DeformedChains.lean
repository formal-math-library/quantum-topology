import Canon.Other.Proofs.Lemmas.Topology.PiTwo.Deformation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CubeChain
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.PairClasses
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.TrivialTwist

/-!
# Chains under homotopies of their simplices

A homotopy of the boundary of a singular simplex extends to the simplex. Homotopies of all
simplices of two consecutive dimensions that agree on faces carry a cycle to a homologous one,
with any coefficients, and likewise a cycle relative to a set that they keep.

## Main results

* `Canon.exists_simplexHomotopy`
* `Canon.exists_boundary_eq_deformed_sub`
-/

noncomputable section

open Finsupp Set
open scoped Topology

namespace Canon

variable {X : Type} [TopologicalSpace X] {n : ℕ}

/-- The inclusion of a facet of the standard simplex. -/
abbrev facetInclusion (i : Fin (n + 2)) : C(ClosedSimplex n, ClosedSimplex (n + 1)) :=
  ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

lemma facetInclusion_apply_succAbove (i : Fin (n + 2)) (s : ClosedSimplex n) (j : Fin (n + 1)) :
    facetInclusion i s (i.succAbove j) = s j := by
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply,
    Finset.filter_eq']

lemma facetInclusion_apply_self (i : Fin (n + 2)) (s : ClosedSimplex n) :
    facetInclusion i s i = 0 := by
  simp [stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply, Fin.succAbove_ne]

lemma injective_facetInclusion (i : Fin (n + 2)) : Function.Injective (facetInclusion i) :=
  fun s t h ↦ stdSimplex.ext (funext fun j ↦ by
    rw [← facetInclusion_apply_succAbove i, h, facetInclusion_apply_succAbove])

/-- A point with a weight zero lies on the facet opposite that vertex. -/
lemma exists_facetInclusion_eq {t : ClosedSimplex (n + 1)} {i : Fin (n + 2)} (h : t i = 0) :
    ∃ s, facetInclusion i s = t := by
  refine ⟨⟨fun j ↦ t (i.succAbove j), fun j ↦ t.2.1 _, by
    rw [← stdSimplex.sum_eq_one t, Fin.sum_univ_succAbove _ i, h, zero_add]⟩,
    stdSimplex.ext (funext fun k ↦ ?_)⟩
  rcases Fin.eq_self_or_eq_succAbove i k with rfl | ⟨j, rfl⟩
  · exact (facetInclusion_apply_self k _).trans h.symm
  · exact facetInclusion_apply_succAbove i _ j

/-- A homotopy of the facets of a singular simplex that agrees, where they meet, with a given map
extends to the simplex. -/
theorem exists_simplexHomotopy (σ : SingularSimplex X (n + 1))
    (F : Fin (n + 2) → C(ClosedSimplex n × unitInterval, X))
      (B : ClosedSimplex (n + 1) → unitInterval → X)
    (h₀ : ∀ i s, F i (s, 0) = σ.face i s)
    (hB : ∀ i s, (∃ k, s k = 0) → ∀ u, F i (s, u) = B (facetInclusion i s) u) :
    ∃ G : C(ClosedSimplex (n + 1) × unitInterval, X),
      (∀ t, G (t, 0) = σ t) ∧ ∀ i s u, G (facetInclusion i s, u) = F i (s, u) := by
  classical
  have hcoh : ∀ i j s s', facetInclusion i s = facetInclusion j s' →
      ∀ u, F i (s, u) = F j (s', u) := fun i j s s' h u ↦ by
    rcases eq_or_ne i j with rfl | hij
    · rw [injective_facetInclusion i h]
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hij.symm
    obtain ⟨l, hl⟩ := Fin.exists_succAbove_eq hij
    rw [hB i s ⟨k, by rw [← facetInclusion_apply_succAbove i, hk, h, facetInclusion_apply_self]⟩,
      hB j s' ⟨l, by rw [← facetInclusion_apply_succAbove j, hl, ← h, facetInclusion_apply_self]⟩,
        h]
  let x₀ := σ (simplexVertex 0)
  let f : (Fin (n + 2) → ℝ) → X := fun w ↦
    if h : w ∈ stdSimplex ℝ (Fin (n + 2)) then σ ⟨w, h⟩ else x₀
  let b : (Fin (n + 2) → ℝ) × unitInterval → X := fun p ↦
    if h : ∃ q : Fin (n + 2) × ClosedSimplex n, (facetInclusion q.1 q.2).1 = p.1 then
      F h.choose.1 (h.choose.2, p.2) else x₀
  let Ψ : Fin (n + 2) → ClosedSimplex n × unitInterval → (Fin (n + 2) → ℝ) × unitInterval :=
    fun i p ↦
    ((facetInclusion i p.1).1, p.2)
  have hbΨ : ∀ i p, b (Ψ i p) = F i p := fun i p ↦ by
    have h : ∃ q : Fin (n + 2) × ClosedSimplex n, (facetInclusion q.1 q.2).1 = (Ψ i p).1 :=
      ⟨(i, p.1), rfl⟩
    simp only [b, dif_pos h]
    exact hcoh _ _ _ _ (stdSimplex.ext h.choose_spec) p.2
  have hcell : PiTwo.cell (Finset.univ : Finset (Fin (n + 2))) = stdSimplex ℝ (Fin (n + 2)) :=
    Set.ext fun w ↦ ⟨fun h ↦ ⟨h.1, h.2.2⟩,
      fun h ↦ ⟨h.1, fun v hv ↦ absurd (Finset.mem_univ v) hv, h.2⟩⟩
  have hΨ : ∀ i, Continuous (Ψ i) := fun i ↦ by fun_prop
  have hsub : PiTwo.cellBoundary (Finset.univ : Finset (Fin (n + 2))) ×ˢ (univ : Set unitInterval) ⊆
      ⋃ i, range (Ψ i) := by
    rintro ⟨w, u⟩ ⟨⟨hw, v, -, hv⟩, -⟩
    rw [hcell] at hw
    obtain ⟨s, hs⟩ := exists_facetInclusion_eq (t := ⟨w, hw⟩) hv
    exact mem_iUnion.2 ⟨v, (s, u), Prod.ext (congrArg Subtype.val hs) rfl⟩
  have hbc : ContinuousOn b
      (PiTwo.cellBoundary (Finset.univ : Finset (Fin (n + 2))) ×ˢ univ) := by
    refine ((locallyFinite_of_finite fun i ↦ range (Ψ i)).continuousOn_iUnion
      (fun i ↦ (isCompact_range (hΨ i)).isClosed) fun i ↦ ?_).mono hsub
    have hi : Function.Injective (Ψ i) := fun p q h ↦ by
      simp only [Ψ, Prod.mk.injEq] at h
      exact Prod.ext (injective_facetInclusion i (stdSimplex.ext h.1)) h.2
    rw [← image_univ, ((hΨ i).isClosedEmbedding hi).isInducing.continuousOn_image_iff,
      continuousOn_univ]
    exact (F i).continuous.congr fun p ↦ (hbΨ i p).symm
  have hfc : ContinuousOn f (PiTwo.cell Finset.univ) := by
    rw [hcell, continuousOn_iff_continuous_domRestrict]
    refine σ.continuous.congr fun t ↦ ?_
    simp only [Set.domRestrict_apply, f]
    rw [dif_pos t.2]
  obtain ⟨G, hG, hG₀, hGb⟩ := PiTwo.exists_extension Finset.univ_nonempty hfc hbc fun w hw ↦ by
    obtain ⟨i, p, hp⟩ := mem_iUnion.1 (hsub (show (w, (0 : unitInterval)) ∈
      PiTwo.cellBoundary Finset.univ ×ˢ univ from ⟨hw, trivial⟩))
    have hp2 : p.2 = 0 := congrArg Prod.snd hp
    rw [← hp, hbΨ, show p = (p.1, (0 : unitInterval)) from Prod.ext rfl hp2, h₀]
    have hw' : (facetInclusion i p.1).1 = w := congrArg Prod.fst hp
    simp only [f, dif_pos ((hcell ▸ hw.1 : w ∈ stdSimplex ℝ (Fin (n + 2))))]
    exact congrArg σ (stdSimplex.ext hw')
  refine ⟨⟨fun p ↦ G (p.1.1, p.2), ?_⟩, fun t ↦ ?_, fun i s u ↦ ?_⟩
  · exact hG.comp_continuous (by fun_prop) fun p ↦ ⟨hcell.symm ▸ p.1.2, mem_univ _⟩
  · show G (t.1, 0) = σ t
    rw [hG₀ t.1 (hcell.symm ▸ t.2)]
    exact dif_pos t.2
  · show G ((facetInclusion i s).1, u) = _
    exact (hGb _ ⟨hcell.symm ▸ (facetInclusion i s).2, i, Finset.mem_univ _,
      facetInclusion_apply_self i s⟩ u).trans (hbΨ i (s, u))

/-- The end of a homotopy of a simplex. -/
def endSimplex (G : C(ClosedSimplex n × unitInterval, X)) : SingularSimplex X n :=
  G.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ 1))

@[simp]
lemma endSimplex_apply (G : C(ClosedSimplex n × unitInterval, X)) (t : ClosedSimplex n) :
    endSimplex G t = G (t, 1) :=
  rfl

variable {R : Type} [CommRing R]

/-- The chain swept out by a homotopy of a simplex. -/
def sweptChain (R : Type) [CommRing R] (G : C(ClosedSimplex n × unitInterval, X)) :
    TwistedChains X R (n + 1) :=
  scalarChain R (n + 1) (pushChain
    (G.comp (ContinuousMap.fst.prodMk
      ((⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩ : C(ℝ,
        unitInterval)).comp ContinuousMap.snd)))
    (n + 1) (prismChain (ClosedSimplex n) 1 n
      (SingularSimplex.toChain (ContinuousMap.id (ClosedSimplex n)))))

/-- A homotopy with values in a set sweeps out a chain in it. -/
lemma sweptChain_mem_within (G : C(ClosedSimplex n × unitInterval, X)) {B : Set X}
    (h : ∀ q, G q ∈ B) : sweptChain R G ∈ twistedWithin R B (n + 1) :=
  scalarChain_mem_within (pushChain_mem _ (fun _ ↦ by exact h _) _)

/-- Homotopies of the simplices of two consecutive dimensions that agree on faces, and keep those
of the lower one in a set in it, carry a chain with boundary in the set to one that differs from
it by a boundary and a chain in the set. -/
theorem exists_boundary_eq_deformed_sub
    (G : SingularSimplex X (n + 1) → C(ClosedSimplex (n + 1) × unitInterval, X))
    (F : SingularSimplex X n → C(ClosedSimplex n × unitInterval, X))
    (h₀ : ∀ σ t, G σ (t, 0) = σ t)
    (hnat : ∀ σ i s u, G σ (facetInclusion i s, u) = F (σ.face i) (s, u))
    {B : Set X} (hF : ∀ p : SingularSimplex X n, range p ⊆ B → ∀ q, F p q ∈ B)
    {c : TwistedChains X R (n + 1)} (hc : chainBoundary X R n c ∈ twistedWithin R B n) :
    ∃ w, chainBoundary X R (n + 1) w -
      (linearCombination R (fun σ ↦ single (endSimplex (G σ)) (1 : R)) c - c) ∈
        twistedWithin R B (n + 1) := by
  suffices key : ∀ d, chainBoundary X R (n + 1)
      (linearCombination R (fun σ ↦ sweptChain R (G σ)) d) =
      linearCombination R (fun σ ↦ single (endSimplex (G σ)) (1 : R)) d - d -
        linearCombination R (fun σ ↦ sweptChain R (F σ)) (chainBoundary X R n d) by
    refine ⟨linearCombination R (fun σ ↦ sweptChain R (G σ)) c, ?_⟩
    rw [key c, sub_sub_cancel_left, linearCombination_apply]
    exact neg_mem (Submodule.sum_mem _ fun p hp ↦
      Submodule.smul_mem _ _ (sweptChain_mem_within _ (hF p (hc hp))))
  intro d
  induction d using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb =>
    simp only [map_add, ha, hb]
    abel
  | single σ r =>
    have hsingle : chainBoundary X R (n + 1) (sweptChain R (G σ)) =
        single (endSimplex (G σ)) (1 : R) - single σ 1 -
          linearCombination R (fun σ ↦ sweptChain R (F σ))
            (chainBoundary X R n (single σ 1)) := by
      set H := (G σ).comp (ContinuousMap.fst.prodMk
        ((⟨projIcc 0 1 zero_le_one, continuous_projIcc⟩ : C(ℝ,
          unitInterval)).comp ContinuousMap.snd)) with hH
      have hend : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : ℝ))) =
          endSimplex (G σ) := ContinuousMap.ext fun t ↦ by
        show G σ (t, projIcc 0 1 zero_le_one 1) = _
        rw [projIcc_right]; rfl
      have hstart : H.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : ℝ))) = σ :=
        ContinuousMap.ext fun t ↦ by
          show G σ (t, projIcc 0 1 zero_le_one 0) = _
          rw [projIcc_left]; exact h₀ σ t
      rw [sweptChain, boundary_scalarChain, ← hH, ← pushChain_singularBoundary,
        singularBoundary_prismChain, singularBoundary_toChain]
      simp only [map_sub, map_sum, map_zsmul, pushChain_toChain,
        ContinuousMap.comp_id, hend, hstart, scalarChain_toChain]
      congr 1
      have e : chainBoundary X R n (single σ 1) =
          ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • single (σ.face i) (1 : R) := by
        have := boundary_scalarChain (R := R) σ.toChain
        rw [scalarChain_toChain, singularBoundary_toChain, map_sum] at this
        simpa only [map_zsmul, scalarChain_toChain] using this
      rw [e, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_zsmul, linearCombination_single, one_smul, sweptChain]
      congr 1
      rw [show SingularSimplex.face (ContinuousMap.id (ClosedSimplex (n + 1))) i =
        (facetInclusion i).comp (ContinuousMap.id _) from rfl, ← pushChain_toChain,
        ← pushChain_prismChain, ← pushChain_comp]
      refine congrArg (fun H ↦ scalarChain R (n + 1) (pushChain H (n + 1) _))
        (ContinuousMap.ext fun p ↦ ?_)
      exact hnat σ i p.1 _
    rw [linearCombination_single, linearCombination_single, map_smul, hsingle, smul_sub, smul_sub,
      smul_single_one, smul_single_one, ← map_smul, ← map_smul, smul_single_one]

end Canon
