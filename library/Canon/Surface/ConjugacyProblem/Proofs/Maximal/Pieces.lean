/-
The fundamental group of a surface with a pants decomposition, from the charts of its regions.
-/
import Canon.Lemmas.Covering.UniversalCoverPaths
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.RegionLine
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Algebra
import Canon.Surface.ConjugacyProblem.Proofs.Maximal.Chart

/-!
# The group of a surface off a pants decomposition

The regions with their charts and the bands about the curves cover the surface.  The transport of
paths has potentials on halves of the regions and on the planes over the bands; they give each
side an element, conjugate to a power `±1` of its curve, and the comparisons on the overlaps show
that these elements and the quotients of opposite sides generate the fundamental group and satisfy
the relations of pairs of pants.

## Main results

* `NormalSurfaces.Conjugacy.eq_top_of_potentials`: generation from potentials on an open cover.
* `NormalSurfaces.Conjugacy.Pants.mem_of_closed`: the regions hang together.

This file contains lemmas and auxiliary definitions only.
-/

noncomputable section

open Set Function Filter Topology
open scoped Manifold ContDiff unitInterval

namespace NormalSurfaces.Conjugacy

section Transport

open PathTransport

variable {X : Type*} [TopologicalSpace X] {G : Type*} [Group G]

/-- Potentials on the members of an open cover whose quotients on the overlaps lie in a subgroup
which is then everything, when every element is the transport of a loop at one point. -/
theorem eq_top_of_potentials (τ : PathTransport X G) {ι : Type*} {W : ι → Set X}
    (hW : ∀ a, IsOpen (W a)) (hcov : ∀ x, ∃ a, x ∈ W a) {p : ι → X → G}
    (hp : ∀ a, τ.IsPotentialOn (W a) (p a)) (T : Subgroup G)
    (hT : ∀ a c x, x ∈ W a → x ∈ W c → p a x * (p c x)⁻¹ ∈ T) (x₀ : X)
    (hsur : ∀ g, ∃ γ : Path x₀ x₀, τ.toFun γ = g) : T = ⊤ := by
  obtain ⟨a₀, ha₀⟩ := hcov x₀
  suffices h : ∀ γ : Path x₀ x₀, p a₀ x₀ * τ.toFun γ * (p a₀ x₀)⁻¹ ∈ T by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨γ, hγ⟩ := hsur ((p a₀ x₀)⁻¹ * g * p a₀ x₀)
    have := h γ
    rwa [hγ, show p a₀ x₀ * ((p a₀ x₀)⁻¹ * g * p a₀ x₀) * (p a₀ x₀)⁻¹ = g by group] at this
  intro γ
  obtain ⟨t, ht0, htm, ⟨n, hn⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (fun a => (hW a).preimage γ.continuous) fun s _ => mem_iUnion.2 (hcov (γ s))
  have key : ∀ k a, γ (t k) ∈ W a →
      p a₀ x₀ * τ.toFun (γ.subpath 0 (t k)) * (p a (γ (t k)))⁻¹ ∈ T := by
    intro k
    induction k with
    | zero =>
      intro a ha
      have he : γ (t 0) = x₀ := by rw [ht0, γ.source]
      rw [show τ.toFun (γ.subpath 0 (t 0)) = 1 by rw [ht0, Path.subpath_self, τ.map_refl], mul_one,
        he]
      exact hT a₀ a x₀ ha₀ (he ▸ ha)
    | succ k ih =>
      intro c hc
      obtain ⟨a, ha⟩ := ht k
      have hl : γ (t k) ∈ W a := ha (left_mem_Icc.2 (htm (Nat.le_succ k)))
      have hr : γ (t (k + 1)) ∈ W a := ha (right_mem_Icc.2 (htm (Nat.le_succ k)))
      have hseg : τ.toFun (γ.subpath (t k) (t (k + 1))) =
          (p a (γ (t k)))⁻¹ * p a (γ (t (k + 1))) := hp a _ fun s => by
        have hmem : γ.subpath (t k) (t (k + 1)) s ∈ range (γ.subpath (t k) (t (k + 1))) := ⟨s, rfl⟩
        rw [Path.range_subpath_of_le γ _ _ (htm (Nat.le_succ k))] at hmem
        obtain ⟨r, hr', hrs⟩ := hmem
        exact hrs ▸ ha hr'
      have := T.mul_mem (ih a hl) (hT a c _ hr hc)
      rw [← τ.map_subpath_mul γ 0 (t k) (t (k + 1)), hseg]
      convert this using 1
      group
  have he : γ (t n) = x₀ := by rw [hn n le_rfl, γ.target]
  have h1 := key n a₀ (he.symm ▸ ha₀)
  rw [congrArg (p a₀) he, show τ.toFun (γ.subpath 0 (t n)) = τ.toFun γ by
    rw [hn n le_rfl, Path.subpath_zero_one, τ.map_cast]] at h1
  exact h1

end Transport

section Loops

open UniversalCover

variable {X : Type*} [TopologicalSpace X] [PathConnectedSpace X] {x₀ : X}

/-- Every element is the transport of a loop at the base point. -/
theorem exists_pathTransport_eq (g : FundamentalGroup.Concat X x₀) :
    ∃ γ : Path x₀ x₀, (pathTransport x₀).toFun γ = g := by
  obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
    (((anchor x₀ x₀).symm.trans (FundamentalGroup.toPath g.unop)).trans (anchor x₀ x₀))
  refine ⟨γ, ?_⟩
  rw [pathTransport_apply, hγ, Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
    Path.Homotopic.Quotient.trans_refl, ← Path.Homotopic.Quotient.trans_assoc,
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rfl

end Loops

namespace Pants

open Canon Canon.PantsChart

variable {F : Type} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {P : SimpleDiagram (𝓡 2) F} {b : Fin P.numComponents → ℝ × ℝ → F}

/-- The points of the plane without the punctures are neither of them. -/
theorem puncturedPlane_ne (z : PuncturedPlane) : z.1 ≠ -1 ∧ z.1 ≠ 1 :=
  ⟨fun h => z.2 (.inl h), fun h => z.2 (.inr h)⟩

/-- The chart on the plane without the two punctures. -/
def chartMap (C : PantsChart P b) : C(PuncturedPlane, F) :=
  ⟨fun z => C.toFun z.1, continuous_iff_continuousAt.2 fun z =>
    ((C.isLocalDiffeomorphAt z.1 (puncturedPlane_ne z).1
      (puncturedPlane_ne z).2).contMDiffAt.continuousAt).comp continuous_subtype_val.continuousAt⟩

theorem injective_chartMap (C : PantsChart P b) : Injective (chartMap C) :=
  fun z w h => Subtype.ext (C.injOn z.2 w.2 h)

theorem range_chartMap (C : PantsChart P b) :
    range (chartMap C) = P.sideRegion b (C.side 0) := by
  rw [← C.image_eq]
  exact (range_comp C.toFun Subtype.val).trans (by rw [Subtype.range_coe])

theorem isOpenEmbedding_chartMap (C : PantsChart P b) : IsOpenEmbedding (chartMap C) := by
  refine .of_continuous_injective_isOpenMap (chartMap C).continuous (injective_chartMap C) ?_
  refine isOpenMap_iff_nhds_le.2 fun z => ?_
  obtain ⟨Φ, hz, hΦ⟩ := C.isLocalDiffeomorphAt z.1 (puncturedPlane_ne z).1 (puncturedPlane_ne z).2
  have h1 : map C.toFun (𝓝 z.1) = 𝓝 (C.toFun z.1) := by
    rw [map_congr (eventually_of_mem (Φ.open_source.mem_nhds hz) hΦ), hΦ hz]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hz
  show 𝓝 (C.toFun z.1) ≤ map (C.toFun ∘ Subtype.val) (𝓝 z)
  rw [← map_map, map_nhds_subtype_val,
    (((Set.finite_singleton (1 : ℂ)).insert (-1)).isClosed.isOpen_compl).nhdsWithin_eq z.2, h1]

variable {m : ℕ} {C : Fin m → PantsChart P b}
  (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧ ∀ t, b i (t, 0) = P.component i t)
  (hbd : Pairwise (Disjoint on fun i => Set.range (b i)))
  (hC : ∀ x ∉ P.support, ∃! j, P.sideRegion b ((C j).side 0) = connectedComponentIn P.supportᶜ x)

include hb hbd hC in
/-- Each side is at one end of one chart. -/
theorem bijective_side : Bijective fun k : Fin m × Fin 3 => (C k.1).side k.2 := by
  have hpt : ∀ p : Fin P.numComponents × Bool,
      b p.1 (0, bif p.2 then 1 else -1) ∉ P.support := fun p =>
    SimpleDiagram.band_notMem_support hb hbd p.1 (by cases p.2 <;> simp)
  refine ⟨fun ⟨j, l⟩ ⟨j', l'⟩ h => ?_, fun p => ?_⟩
  · simp only at h
    obtain rfl : j = j' := by
      refine (hC _ (hpt ((C j).side l))).unique
        ((C j).range_side.le (mem_range_self l)).symm ?_
      rw [h]
      exact ((C j').range_side.le (mem_range_self l')).symm
    exact Prod.ext rfl ((C j).injective_side h)
  · obtain ⟨j, hj, -⟩ := hC _ (hpt p)
    obtain ⟨l, hl⟩ := (C j).range_side.ge (show p ∈ {q | _} from hj.symm)
    exact ⟨(j, l), hl⟩

include hb hbd hC in
/-- The charts are twice as many as a third of the sides. -/
theorem card_charts : 3 * m = 2 * P.numComponents := by
  have := Fintype.card_congr (Equiv.ofBijective _ (bijective_side hb hbd hC))
  simpa [mul_comm] using this

include hb hbd in
/-- A point of a band in a region is off the core, and the region is at that side. -/
theorem side_of_mem_region {i : Fin P.numComponents} {q : ℝ × ℝ} {j : Fin m}
    (h : b i q ∈ range (chartMap (C j))) :
    q.2 ≠ 0 ∧ ∃ l, (C j).side l = (i, decide (0 < q.2)) := by
  rw [range_chartMap] at h
  have hoff : b i q ∉ P.support := fun hs => connectedComponentIn_subset _ _ h hs
  have hq : q.2 ≠ 0 := fun h0 => hoff (by
    obtain ⟨t, s⟩ := q
    obtain rfl : s = 0 := h0
    rw [(hb i).2]
    exact mem_iUnion.2 ⟨i, mem_range_self t⟩)
  refine ⟨hq, (C j).range_side.ge (show (i, decide (0 < q.2)) ∈ {p | _} from ?_)⟩
  have hmem : b i q ∈ P.sideRegion b (i, decide (0 < q.2)) := by
    refine SimpleDiagram.band_mem_sideRegion hb hbd i _ ?_
    rcases hq.lt_or_gt with h' | h' <;> simp [h', h'.not_gt]
  exact (connectedComponentIn_eq hmem).trans (connectedComponentIn_eq h).symm

include hC in
/-- A point off the curves is in a region. -/
theorem exists_mem_region {x : F} (hx : x ∉ P.support) : ∃ j, x ∈ range (chartMap (C j)) := by
  obtain ⟨j, hj, -⟩ := hC x hx
  exact ⟨j, by rw [range_chartMap, hj]; exact mem_connectedComponentIn hx⟩

include hC in
/-- Regions of distinct charts are disjoint. -/
theorem eq_of_mem_region {x : F} {j j' : Fin m} (h : x ∈ range (chartMap (C j)))
    (h' : x ∈ range (chartMap (C j'))) : j = j' := by
  rw [range_chartMap] at h h'
  exact (hC x fun hs => connectedComponentIn_subset _ _ h hs).unique (connectedComponentIn_eq h)
    (connectedComponentIn_eq h')

theorem mem_band_of_support (hb : ∀ i, IsAnnularBand (𝓡 2) (b i) ∧
    ∀ t, b i (t, 0) = P.component i t) {x : F} (hx : x ∈ P.support) :
    ∃ i t, b i (t, 0) = x := by
  obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hx
  exact ⟨i, t, (hb i).2 t⟩

include hb hbd hC in
/-- **The regions hang together**: charts closed under crossing the curves are all of them. -/
theorem mem_of_closed [PreconnectedSpace F] {S : Set (Fin m)} {j₀ : Fin m} (hj₀ : j₀ ∈ S)
    (hS : ∀ i s j l j' l', (C j).side l = (i, s) → (C j').side l' = (i, !s) → j ∈ S → j' ∈ S)
    (j : Fin m) : j ∈ S := by
  have hbo : ∀ i, IsOpen (range (b i)) := fun i => (hb i).1.isLocalDiffeomorph.isOpen_range
  let U : Set (Fin m) → Set F := fun A => {x | ∃ j ∈ A, x ∈ range (chartMap (C j))} ∪
    {x | ∃ i, x ∈ range (b i) ∧ ∀ j l, (C j).side l = (i, true) → j ∈ A}
  have hU : ∀ A, IsOpen (U A) := fun A => by
    refine IsOpen.union ?_ ?_
    · rw [show {x | ∃ j ∈ A, x ∈ range (chartMap (C j))} = ⋃ j ∈ A, range (chartMap (C j)) by
        ext; simp]
      exact isOpen_biUnion fun j _ => (isOpenEmbedding_chartMap (C j)).isOpen_range
    · rw [show {x | ∃ i, x ∈ range (b i) ∧ ∀ j l, (C j).side l = (i, true) → j ∈ A} =
        ⋃ i ∈ {i | ∀ j l, (C j).side l = (i, true) → j ∈ A}, range (b i) by
          ext x; simp [and_comm]]
      exact isOpen_biUnion fun i _ => hbo i
  have hup : ∀ i, ∃ j l, (C j).side l = (i, true) := fun i => by
    obtain ⟨⟨j, l⟩, h⟩ := (bijective_side hb hbd hC).2 (i, true)
    exact ⟨j, l, h⟩
  have huniq : ∀ {p : Fin P.numComponents × Bool} {j l j' l'}, (C j).side l = p →
      (C j').side l' = p → j = j' := fun {p j l j' l'} h h' => congrArg Prod.fst
    ((bijective_side hb hbd hC).1 (a₁ := (j, l)) (a₂ := (j', l')) (h.trans h'.symm))
  by_contra hj
  have hcover : univ ⊆ U S ∪ U Sᶜ := fun x _ => by
    by_cases hx : x ∈ P.support
    · obtain ⟨i, t, rfl⟩ := mem_band_of_support hb hx
      obtain ⟨j', l', hj'⟩ := hup i
      by_cases hj'S : j' ∈ S
      · exact .inl (.inr ⟨i, mem_range_self _, fun k l hk => huniq hj' hk ▸ hj'S⟩)
      · exact .inr (.inr ⟨i, mem_range_self _, fun k l hk => huniq hj' hk ▸ hj'S⟩)
    · obtain ⟨k, hk⟩ := exists_mem_region hC hx
      by_cases hkS : k ∈ S
      exacts [.inl (.inl ⟨k, hkS, hk⟩), .inr (.inl ⟨k, hkS, hk⟩)]
  obtain ⟨x, -, hx, hx'⟩ := isPreconnected_univ (U S) (U Sᶜ) (hU S) (hU Sᶜ) hcover
    ⟨(chartMap (C j₀)) PuncturedPlane.origin, trivial, .inl ⟨j₀, hj₀, mem_range_self _⟩⟩
    ⟨(chartMap (C j)) PuncturedPlane.origin, trivial, .inl ⟨j, hj, mem_range_self _⟩⟩
  have hband : ∀ {A : Set (Fin m)} {i : Fin P.numComponents},
      x ∈ range (b i) → (∀ j l, (C j).side l = (i, true) → j ∈ A) →
      (∀ i s j l j' l', (C j).side l = (i, s) → (C j').side l' = (i, !s) → j ∈ A → j' ∈ A) →
      ∀ k, x ∈ range (chartMap (C k)) → k ∈ A := by
    rintro A i ⟨q, rfl⟩ hA hcl k hk
    obtain ⟨-, l, hl⟩ := side_of_mem_region hb hbd hk
    obtain ⟨j', l', hj'⟩ := hup i
    cases hd : decide (0 < q.2) <;> rw [hd] at hl
    · exact hcl i true j' l' k l hj' hl (hA j' l' hj')
    · exact huniq hj' hl ▸ hA j' l' hj'
  have hSc : ∀ i s j l j' l', (C j).side l = (i, s) → (C j').side l' = (i, !s) → j ∈ Sᶜ →
      j' ∈ Sᶜ := fun i s j l j' l' h h' hjA hj'S =>
    hjA (hS i (!s) j' l' j l h' (by rw [Bool.not_not]; exact h) hj'S)
  rcases hx with ⟨k, hk, hxk⟩ | ⟨i, hxi, hi⟩ <;> rcases hx' with ⟨k', hk', hxk'⟩ | ⟨i', hxi', hi'⟩
  · exact hk' (eq_of_mem_region hC hxk hxk' ▸ hk)
  · exact hband hxi' hi' hSc k hxk hk
  · exact hk' (hband hxi hi hS k' hxk')
  · obtain rfl : i = i' := by_contra fun hne => disjoint_left.1 (hbd hne) hxi hxi'
    obtain ⟨j', l', hj'⟩ := hup i
    exact hi' j' l' hj' (hi j' l' hj')

end Pants

end NormalSurfaces.Conjugacy
