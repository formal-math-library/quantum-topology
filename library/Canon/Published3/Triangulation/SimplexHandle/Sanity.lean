/-
Tests for the handles of a triangulation.
-/
import Canon.Lemmas.Links3.Triangulation.SimplexHandle
import Canon.Lemmas.NormalSurfaces.Closing.ColumnCharts
import Canon.Lemmas.Topology.TetrahedralGluing.Hausdorff
import Canon.Published3.Triangulation.SimplexHandle

/-!
# Tests for the handles of a triangulation

* `Published3.SimplexHandle.exists_mem`: the handles cover the space.
* `Published3.SimplexHandle.simplexSet_eq_of_mem`: different simplices of one dimension have
  disjoint handles.
* `Published3.SimplexHandle.vertex_mem_iff`: a vertex lies in its own handle only.
* `Published3.SimplexHandle.mem_of_partner`: the handle of a triangle has a half on each side.
* `Published3.SimplexHandle.exists_cylinder`: the handle of an edge is a solid cylinder that meets
  the handles of the two ends in its two end discs.
-/

namespace Published3.SimplexHandle

open Set Metric Topology TetrahedralGluing NormalSurfaces

universe u

section General

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- **The handles cover the space.** -/
theorem exists_mem (p : g.space) : ∃ t F, F.Nonempty ∧ p ∈ simplexHandle g t F := by
  obtain ⟨⟨t, y⟩, rfl⟩ := Quot.exists_rep p
  obtain ⟨F, ⟨hF, hy⟩, hmin⟩ := Set.Finite.exists_minimal (Set.toFinite {F : Finset (Fin 4) |
    F.Nonempty ∧ ∑ i ∈ Fᶜ, (y : Fin 4 → ℝ) i ≤ (1 / 4) ^ F.card})
    ⟨Finset.univ, Finset.univ_nonempty, by simp⟩
  refine ⟨t, F, hF, t, F, rfl, y, ⟨hy, fun E hE => ?_⟩, rfl⟩
  rcases E.eq_empty_or_nonempty with rfl | hE0
  · simp
  · by_contra h
    exact hE.2 (hmin ⟨hE0, (not_le.1 h).le⟩ hE.1)

/-- **Handles of different simplices of one dimension are disjoint.** -/
theorem simplexSet_eq_of_mem {s t : τ} {E F : Finset (Fin 4)} (hcard : E.card = F.card)
    {p : g.space} (hE : p ∈ simplexHandle g s E) (hF : p ∈ simplexHandle g t F) :
    g.simplexSet s E = g.simplexSet t F := by
  obtain ⟨⟨r, y⟩, rfl⟩ := Quot.exists_rep p
  obtain ⟨A, hA, hyA⟩ := mk_mem_simplexHandle_iff.1 hE
  obtain ⟨B, hB, hyB⟩ := mk_mem_simplexHandle_iff.1 hF
  suffices A = B by rw [← hA, ← hB, this]
  by_contra hAB
  have hcA : A.card = F.card := (card_eq_of_simplexSet_eq hA).trans hcard
  have hcB : B.card = F.card := card_eq_of_simplexSet_eq hB
  have hss : A ∩ B ⊂ A := by
    refine Finset.inter_subset_left.ssubset_of_ne fun h => hAB ?_
    exact Finset.eq_of_subset_of_card_le (Finset.inter_eq_left.1 h) (hcA.trans hcB.symm).ge
  have h1 := hyA.2 _ hss
  have hlt : (A ∩ B).card + 1 ≤ F.card := hcA ▸ Finset.card_lt_card hss
  have h2 : ∑ i ∈ (A ∩ B)ᶜ, (y : Fin 4 → ℝ) i ≤
      ∑ i ∈ Aᶜ, (y : Fin 4 → ℝ) i + ∑ i ∈ Bᶜ, (y : Fin 4 → ℝ) i := by
    rw [Finset.compl_inter, ← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => y.2.1 i)
  have h3 := hyA.1
  have h4 := hyB.1
  rw [hcA] at h3
  rw [hcB] at h4
  have h5 : ((1 : ℝ) / 4) ^ F.card ≤ (1 / 4) ^ ((A ∩ B).card + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hlt
  rw [pow_succ] at h5
  have : (0 : ℝ) < (1 / 4) ^ (A ∩ B).card := by positivity
  linarith

/-- **A vertex lies in its own handle only.** -/
theorem vertex_mem_iff {s t : τ} {a : Fin 4} {F : Finset (Fin 4)} (hF : F.Nonempty) :
    g.vertex s a ∈ simplexHandle g t F ↔ g.simplexSet t F = {g.vertex s a} := by
  refine mk_mem_simplexHandle_iff.trans ⟨?_, fun h => ?_⟩
  · rintro ⟨E, hE, hy⟩
    have hsub : E ⊆ {a} := fun i hi => by
      by_contra h
      refine (pos_of_mem_handlePart hy hi).ne' ?_
      simp [Finset.mem_singleton.not.1 h]
    have hE0 : E.Nonempty := Finset.card_pos.1 ((card_eq_of_simplexSet_eq hE).symm ▸ hF.card_pos)
    rw [← hE, hE0.subset_singleton_iff.1 hsub, simplexSet_singleton]
  · refine ⟨{a}, (simplexSet_singleton s a).trans h.symm, mem_handlePart_singleton_iff.2 ?_⟩
    norm_num

/-- **The handle of a triangle has a half on each side of it.** -/
theorem mem_of_partner {t : τ} {a : Fin 4} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ handlePart {(g.partner (t, a)).2}ᶜ) :
    Quot.mk g.Glued ⟨(g.partner (t, a)).1, y⟩ ∈ simplexHandle g t {a}ᶜ := by
  refine mk_mem_simplexHandle_iff.2 ⟨_, ?_, hy⟩
  rw [← simplexSet_map g (t := t) (a := a) (E := {a}ᶜ) (by simp), ← g.vertexMap_self (t, a)]
  congr 1
  ext c
  simp [Equiv.symm_apply_eq]

end General

section Cylinder

/-- Maps of a compact space with the same fibres have homeomorphic images. -/
private theorem exists_homeomorph_range {P X Y : Type*} [TopologicalSpace P] [CompactSpace P]
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] {G : P → X} {S : P → Y}
    (hG : Continuous G) (hS : Continuous S) (hfib : ∀ p q, G p = G q ↔ S p = S q) :
    ∃ e : range S ≃ₜ range G, ∀ p, e ⟨S p, mem_range_self p⟩ = ⟨G p, mem_range_self p⟩ := by
  choose u hu using fun z : range S => z.2
  let ψ : range S → range G := fun z => ⟨G (u z), mem_range_self _⟩
  have hψ : ∀ p, ψ ⟨S p, mem_range_self p⟩ = ⟨G p, mem_range_self p⟩ := fun p =>
    Subtype.ext ((hfib _ _).2 (hu _))
  have hq : IsQuotientMap (rangeFactorization S) :=
    hS.rangeFactorization.isClosedMap.isQuotientMap hS.rangeFactorization
      rangeFactorization_surjective
  have hψc : Continuous ψ := hq.continuous_iff.2 (hG.rangeFactorization.congr fun p => (hψ p).symm)
  have hbij : Function.Bijective ψ := by
    refine ⟨fun z z' e => Subtype.ext ?_, fun ⟨_, p, rfl⟩ => ⟨_, hψ p⟩⟩
    rw [← hu z, ← hu z']
    exact (hfib _ _).1 (congrArg Subtype.val e)
  have : CompactSpace (range S) := isCompact_iff_compactSpace.1 (isCompact_range hS)
  exact ⟨hψc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective ψ hbij), hψ⟩

variable {τ : Type} {g : TetrahedralGluing τ}

/-- Where the column along an edge meets the balls around its ends. -/
private theorem mem_ends_iff {t : τ} {i j : Fin 4} (hij : i ≠ j) {p : g.space}
    (hp : p ∈ simplexHandle g t {i, j}) :
    p ∈ simplexHandle g t {i} ∪ simplexHandle g t {j} ↔
      p ∈ columnEnd g (g.endPair (t, i, j)) ∪ columnEnd g (g.reverse (g.endPair (t, i, j))) := by
  obtain ⟨⟨s, y⟩, rfl⟩ := Quot.exists_rep p
  rw [simplexHandle_pair t hij, edgeColumn, mk_mem_glueImage_iff g (glued_mem_columnPart g)] at hp
  obtain ⟨k, l, hkl, hC, hk, hl, hs⟩ := hp
  have htail : ∀ {u v a b : Fin 4}, g.endPair (s, u, v) = g.endPair (t, a, b) →
      g.vertex s u = g.vertex t a := fun {u v a b} h =>
    (g.vertex_eq_vertex_iff (s, u) (t, a)).2 (congrArg g.tail h)
  simp only [simplexHandle_singleton, mem_union, vertexBall, columnEnd,
    mk_mem_glueImage_iff g (glued_mem_vertexPart g),
    mk_mem_glueImage_iff g (glued_mem_columnEndPart g)]
  constructor
  · intro h
    obtain ⟨a, ha⟩ : ∃ a, 3 / 4 ≤ (y : Fin 4 → ℝ) a := by
      rcases h with ⟨a, -, ha⟩ | ⟨a, -, ha⟩ <;> exact ⟨a, ha⟩
    obtain ⟨c, d, hkc, hkd, hlc, hld, hcd, he⟩ := exists_others k l hkl
    have hsum := add_four_eq_one y hkl hkc hkd hlc hld hcd
    have hc : 0 ≤ (y : Fin 4 → ℝ) c := y.2.1 c
    have hd : 0 ≤ (y : Fin 4 → ℝ) d := y.2.1 d
    rcases he a with rfl | rfl | rfl | rfl
    · exact .inl ⟨a, l, hkl, hC, le_antisymm hk ha, hs⟩
    · exact .inr ⟨a, k, hkl.symm, congrArg g.reverse hC, le_antisymm hl ha, by rwa [add_comm]⟩
    · linarith
    · linarith
  · rintro (⟨u, v, -, h, hu, -⟩ | ⟨u, v, -, h, hu, -⟩)
    · exact .inl ⟨u, htail h, hu.ge⟩
    · exact .inr ⟨u, htail h, hu.ge⟩

/-- **The handle of an edge is a solid cylinder** that meets the handles of the two ends of the edge
in its two end discs. -/
theorem exists_cylinder [Finite τ] (hrev : g.HasNoReversedEdge) (t : τ) {i j : Fin 4}
    (hij : i ≠ j) :
    ∃ e : (closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 : Set (ℂ × ℝ)) ≃ₜ simplexHandle g t {i, j},
      ∀ p, (e p : g.space) ∈ simplexHandle g t {i} ∪ simplexHandle g t {j} ↔
        |(p : ℂ × ℝ).2| = 1 := by
  have := g.t2Space_space
  obtain ⟨k, G, l₀, hk, -, hG, hr, hfib, -, -, hends⟩ := exists_columnChart hrev t hij
  let S : Fin k × Wedge → ℂ × ℝ := fun p => sectorPoint k p.1 p.2
  have hS : Continuous S := continuous_prod_of_discrete_left.2 fun m => continuous_sectorPoint k m
  have hrS : range S = closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := by
    refine Subset.antisymm ?_ fun z hz => ?_
    · rintro _ ⟨p, rfl⟩
      refine ⟨mem_closedBall_zero_iff.2 ?_, p.2.2.2.2⟩
      simp only [S, sectorPoint, norm_smul, Circle.norm_coe, mul_one,
        Real.norm_of_nonneg p.2.1.2.1]
      exact p.2.1.2.2
    · obtain ⟨m, hm, q, hq⟩ := exists_sectorPoint_eq hk (mem_closedBall_zero_iff.1 hz.1) hz.2
      exact ⟨(⟨m, hm⟩, q), hq⟩
  obtain ⟨e, he⟩ := exists_homeomorph_range hG hS hfib
  rw [← hrS, simplexHandle_pair t hij, ← hr]
  refine ⟨e, ?_⟩
  rintro ⟨_, p, rfl⟩
  rw [he, mem_ends_iff hij (by rw [simplexHandle_pair t hij, ← hr]; exact mem_range_self p), hends,
    abs_eq zero_le_one, or_comm]
  rfl

end Cylinder

end Published3.SimplexHandle
