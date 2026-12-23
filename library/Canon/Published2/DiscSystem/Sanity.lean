/-
Tests for systems of discs.
-/
import Canon.Lemmas.Links2.DiscSystem.LevelDisc
import Canon.Lemmas.TopManifold.Corner
import Canon.Published2.DiscSlabs.Sanity
import Canon.Published2.DiscSystem
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Tests for systems of discs

* Properties: the systems of discs are the unions of the locally finite families of disjoint discs
  with product neighbourhoods, and they are closed.  In a compact space there are finitely many
  discs, and their product neighbourhoods can be taken disjoint.
* Links: in a compact 3-manifold the systems consist of the middle discs of the slab systems of the
  library, and the manifold can be cut along them.
* Example: horizontal discs of the solid cylinder `D² × ℝ` form a system exactly when their heights
  do not accumulate.  So there is a system with one disc at each integral height, but none with
  discs at all rational heights or at the heights `0` and `1 / n`.
* Non-examples: any disc in a manifold without boundary; a disc that misses the boundary, one that
  lies in it, an annulus, a point; a disc without product neighbourhood.
-/

namespace Published2.DiscSystem.Sanity

open Set Topology Metric

/-! ### Properties -/

theorem isCompact_level {X : Type*} [TopologicalSpace X] {h : closedBall (0 : ℂ) 1 × ℝ → X}
    (hh : Continuous h) : IsCompact (range fun z => h (z, 0)) :=
  isCompact_range (by fun_prop)

theorem isConnected_level {X : Type*} [TopologicalSpace X] {h : closedBall (0 : ℂ) 1 × ℝ → X}
    (hh : Continuous h) : IsConnected (range fun z => h (z, 0)) := by
  have : ConnectedSpace (closedBall (0 : ℂ) 1) :=
    isConnected_iff_connectedSpace.1 ((convex_closedBall (0 : ℂ) 1).isConnected ⟨0, by simp⟩)
  exact isConnected_range (by fun_prop)

/-- A locally finite family of disjoint closed connected sets consists of the components of its
union. -/
theorem connectedComponentIn_iUnion {X ι : Type*} [TopologicalSpace X] {D : ι → Set X}
    (hcl : ∀ i, IsClosed (D i)) (hc : ∀ i, IsConnected (D i))
    (hd : Pairwise fun i j => Disjoint (D i) (D j)) (hf : LocallyFinite D) {i : ι} {x : X}
    (hx : x ∈ D i) : connectedComponentIn (⋃ i, D i) x = D i := by
  refine Subset.antisymm ?_ ((hc i).isPreconnected.subset_connectedComponentIn hx
    (subset_iUnion D i))
  have hsplit : connectedComponentIn (⋃ i, D i) x ⊆ D i ∪ ⋃ j : {j // j ≠ i}, D j := fun y hy => by
    obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hy)
    by_cases h : j = i
    · exact Or.inl (h ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, h⟩, hj⟩)
  have hdisj : Disjoint (D i) (⋃ j : {j // j ≠ i}, D j) :=
    disjoint_iUnion_right.2 fun j => hd j.2.symm
  have hcl' : IsClosed (⋃ j : {j // j ≠ i}, D j) :=
    (hf.comp_injective Subtype.val_injective).isClosed_iUnion fun j => hcl j.1
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _ _
    (hcl i) hcl' hsplit (by rw [hdisj.inter_eq, inter_empty]) with h | h
  · exact h
  · exact absurd (h (mem_connectedComponentIn (mem_iUnion.2 ⟨i, hx⟩))) (disjoint_left.1 hdisj hx)

/-- Property.  A locally finite family of disjoint discs with product neighbourhoods is a system. -/
theorem isDiscSystem_iUnion {X ι : Type*} [TopologicalSpace X] [T2Space X]
    {h : ι → closedBall (0 : ℂ) 1 × ℝ → X} (hh : ∀ i, IsOpenEmbedding (h i))
    (hd : Pairwise fun i j => Disjoint (range fun z => h i (z, 0)) (range fun z => h j (z, 0)))
    (hf : LocallyFinite fun i => range fun z => h i (z, 0)) :
    IsDiscSystem (⋃ i, range fun z => h i (z, 0)) := by
  have key := fun i x => connectedComponentIn_iUnion (i := i) (x := x)
    (fun i => (isCompact_level (hh i).continuous).isClosed)
    (fun i => isConnected_level (hh i).continuous) hd hf
  refine ⟨fun x hx => ?_, fun x hx => ?_, fun x => ?_⟩
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact key i x hi ▸ isProperDisc_range (hh i)
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hx
    exact exists_neighbourhood_of_isOpenEmbedding (hh i) (key i x hi).symm
  · obtain ⟨U, hU, hfin⟩ := hf x
    refine ⟨U, hU, ((hfin.image fun i => range fun z => h i (z, 0)).preimage
      Subtype.val_injective.injOn).subset ?_⟩
    rintro ⟨_, y, hy, rfl⟩ ⟨z, hz, hzU⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hy
    exact ⟨i, ⟨z, (key i y hi).subset hz, hzU⟩, (key i y hi).symm⟩

/-- Property.  The discs of a system form a locally finite family of disjoint discs with product
neighbourhoods. -/
theorem exists_family {X : Type*} [TopologicalSpace X] {A : Set X} (h : IsDiscSystem A) :
    ∃ g : connectedComponentIn A '' A → closedBall (0 : ℂ) 1 × ℝ → X, (∀ i, IsOpenEmbedding (g i)) ∧
      (∀ i, (range fun z => g i (z, 0)) = i) ∧
      (Pairwise fun i j => Disjoint (range fun z => g i (z, 0)) (range fun z => g j (z, 0))) ∧
      (LocallyFinite fun i => range fun z => g i (z, 0)) ∧ A = ⋃ i, range fun z => g i (z, 0) := by
  have key : ∀ i : connectedComponentIn A '' A, ∃ g : closedBall (0 : ℂ) 1 × ℝ → X,
      IsOpenEmbedding g ∧ (range fun z => g (z, 0)) = i := by
    rintro ⟨_, x, hx, rfl⟩
    obtain ⟨f, hf, hr, -⟩ := h.isProperDisc x hx
    obtain ⟨g, hg, h0⟩ := h.exists_neighbourhood x hx
    let e : closedBall (0 : ℂ) 1 ≃ₜ connectedComponentIn A x := hf.toHomeomorph.trans (.setCongr hr)
    refine ⟨fun p => g (e p.1, p.2), hg.comp (e.prodCongr (.refl ℝ)).isOpenEmbedding, ?_⟩
    simp only [h0]
    exact (e.surjective.range_comp Subtype.val).trans Subtype.range_coe
  choose g hg hr using key
  refine ⟨g, hg, hr, fun i j hij => disjoint_left.2 fun y hyi hyj => hij (Subtype.ext ?_), ?_, ?_⟩
  · rw [hr] at hyi hyj
    obtain ⟨_, x, hx, rfl⟩ := i
    obtain ⟨_, x', hx', rfl⟩ := j
    exact (connectedComponentIn_eq hyi).trans (connectedComponentIn_eq hyj).symm
  · simpa only [hr] using h.locallyFinite
  · simp only [hr]
    refine Subset.antisymm (fun y hy => mem_iUnion.2
      ⟨⟨_, mem_image_of_mem _ hy⟩, mem_connectedComponentIn hy⟩) (iUnion_subset ?_)
    rintro ⟨_, x, hx, rfl⟩
    exact connectedComponentIn_subset _ _

/-- Property.  The union of the discs is closed. -/
theorem isClosed_of_isDiscSystem {X : Type*} [TopologicalSpace X] [T2Space X] {A : Set X}
    (h : IsDiscSystem A) : IsClosed A := by
  obtain ⟨g, hg, -, -, hf, hA⟩ := exists_family h
  rw [hA]
  exact hf.isClosed_iUnion fun i => (isCompact_level (hg i).continuous).isClosed

theorem orderIsoIooNegOneOne_zero : (orderIsoIooNegOneOne ℝ 0 : ℝ) = 0 := by
  simp [orderIsoIooNegOneOne, codRestrict]

/-- The solid cylinder `D² × ℝ`, mapped to its part `D² × (-ε, ε)`. -/
noncomputable def thinner (ε : ℝ) (p : closedBall (0 : ℂ) 1 × ℝ) : closedBall (0 : ℂ) 1 × ℝ :=
  (p.1, ε * orderIsoIooNegOneOne ℝ p.2)

theorem thinner_zero (ε : ℝ) (z : closedBall (0 : ℂ) 1) : thinner ε (z, 0) = (z, 0) := by
  rw [thinner, orderIsoIooNegOneOne_zero, mul_zero]

theorem isOpenEmbedding_thinner {ε : ℝ} (hε : 0 < ε) : IsOpenEmbedding (thinner ε) :=
  IsOpenEmbedding.id.prodMap ((Homeomorph.mulLeft₀ ε hε.ne').isOpenEmbedding.comp
    (isOpen_Ioo.isOpenEmbedding_subtypeVal.comp
      (orderIsoIooNegOneOne ℝ).toHomeomorph.isOpenEmbedding))

/-- Finitely many disjoint discs with product neighbourhoods have disjoint ones. -/
theorem exists_disjoint_range {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {g : ι → closedBall (0 : ℂ) 1 × ℝ → X} (hg : ∀ i, Continuous (g i))
    (hd : Pairwise fun i j => Disjoint (range fun z => g i (z, 0)) (range fun z => g j (z, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ Pairwise fun i j =>
      Disjoint (range (g i ∘ thinner ε)) (range (g j ∘ thinner ε)) := by
  have key : ∀ i, ∀ U : Set X, IsOpen U → (range fun z => g i (z, 0)) ⊆ U →
      ∀ᶠ ε in 𝓝 (0 : ℝ), range (g i ∘ thinner ε) ⊆ U := fun i U hU hi => by
    have hc : Continuous fun q : ℝ × closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 =>
        g i (q.2.1, q.1 * q.2.2) := by fun_prop
    have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
      (P := fun ε (p : closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1) => g i (p.1, ε * p.2) ∈ U) fun p _ =>
        hc.continuousAt.eventually (hU.mem_nhds (hi ⟨p.1, by simp⟩))
    exact this.mono fun ε h => range_subset_iff.2 fun p =>
      h (p.1, ⟨_, Ioo_subset_Icc_self (orderIsoIooNegOneOne ℝ p.2).2⟩) (mem_univ _)
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ i j, i ≠ j →
      Disjoint (range (g i ∘ thinner ε)) (range (g j ∘ thinner ε)) := by
    simp only [Filter.eventually_all]
    intro i j hij
    obtain ⟨U, V, hU, hV, hi, hj, hUV⟩ := SeparatedNhds.of_isCompact_isCompact
      (isCompact_level (hg i)) (isCompact_level (hg j)) (hd hij)
    filter_upwards [key i U hU hi, key j V hV hj] with ε h1 h2
    exact hUV.mono h1 h2
  obtain ⟨ε, h, hε⟩ := ((hall.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  exact ⟨ε, hε, fun i j hij => h i j hij⟩

/-- Property.  In a compact space a set is a system of discs exactly when it is the union of
finitely many discs with disjoint product neighbourhoods. -/
theorem isDiscSystem_iff_of_compactSpace {X : Type*} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] {A : Set X} :
    IsDiscSystem A ↔ ∃ (n : ℕ) (h : Fin n → closedBall (0 : ℂ) 1 × ℝ → X),
      (∀ i, IsOpenEmbedding (h i)) ∧ (Pairwise fun i j => Disjoint (range (h i)) (range (h j))) ∧
        A = ⋃ i, range fun z => h i (z, 0) := by
  constructor
  · intro h
    obtain ⟨g, hg, -, hd, hf, hA⟩ := exists_family h
    have hfin : Finite (connectedComponentIn A '' A) := finite_univ_iff.1
      (hf.finite_nonempty_of_compact.subset fun i _ =>
        (isConnected_level (hg i).continuous).nonempty)
    obtain ⟨ε, hε, hd'⟩ := exists_disjoint_range (fun i => (hg i).continuous) hd
    obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (connectedComponentIn A '' A)
    refine ⟨n, fun i => g (e.symm i) ∘ thinner ε, fun i => (hg _).comp (isOpenEmbedding_thinner hε),
      fun i j hij => hd' (e.symm.injective.ne hij), hA.trans ?_⟩
    simp only [Function.comp_apply, thinner_zero]
    exact (e.symm.surjective.iUnion_comp fun i => range fun z => g i (z, 0)).symm
  · rintro ⟨n, h, hh, hd, rfl⟩
    exact isDiscSystem_iUnion hh (fun i j hij => (hd hij).mono
      (range_subset_iff.2 fun _ => mem_range_self _) (range_subset_iff.2 fun _ => mem_range_self _))
      (locallyFinite_of_finite _)

/-! ### Links -/

/-- Link.  In a compact 3-manifold the systems consist of the middle discs of the slab systems of
the library. -/
theorem isDiscSystem_iff_isSlabSystem {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (hX : TopManifold.IsTopologicalManifold 3 X) {A : Set X} :
    IsDiscSystem A ↔ ∃ (n : ℕ) (h : Fin n → closedBall (0 : ℂ) 1 × Icc (-1 : ℝ) 1 → X),
      DiscSlabs.IsSlabSystem h ∧ A = ⋃ i, DiscSlabsTests.core h i := by
  have := hX.t2Space
  rw [isDiscSystem_iff_of_compactSpace]
  refine exists_congr fun n => ⟨fun ⟨h, hh, hd, hA⟩ => ⟨fun i p => h i (p.1, p.2), ⟨inferInstance,
    fun i => (hh i).isEmbedding.comp (IsEmbedding.id.prodMap .subtypeVal), fun i j hij =>
      (hd hij).mono (range_subset_iff.2 fun _ => mem_range_self _)
        (range_subset_iff.2 fun _ => mem_range_self _), fun i => ext fun p => ?_⟩, hA⟩,
    fun ⟨h, hs, hA⟩ => ?_⟩
  · refine (TopManifold.mem_boundary_iff_of_isOpenEmbedding (hh i) (p.1, (p.2 : ℝ))).trans ?_
    rw [boundary_cylinder]
    rfl
  · let u := orderIsoIooNegOneOne ℝ
    let v : ℝ → Icc (-1 : ℝ) 1 := fun t => ⟨u t, Ioo_subset_Icc_self (u t).2⟩
    have hv : IsEmbedding v :=
      (IsEmbedding.inclusion Ioo_subset_Icc_self).comp u.toHomeomorph.isEmbedding
    have hv0 : v 0 = DiscSlabsTests.middle := Subtype.ext orderIsoIooNegOneOne_zero
    refine ⟨fun i p => h i (p.1, v p.2), fun i =>
      ⟨(hs.isEmbedding i).comp (IsEmbedding.id.prodMap hv), ?_⟩, fun i j hij =>
        (hs.disjoint hij).mono (range_subset_iff.2 fun _ => mem_range_self _)
          (range_subset_iff.2 fun _ => mem_range_self _), by simp only [hv0]; exact hA⟩
    convert DiscSlabsTests.isOpen_openSlab hX hs i
    ext x
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨_, abs_lt.2 (u p.2).2, rfl⟩
    · rintro ⟨⟨z, t⟩, ht, rfl⟩
      exact ⟨(z, u.symm ⟨t, abs_lt.1 ht⟩), by simp [v]⟩

/-- Link.  A compact 3-manifold can be cut along a system of discs. -/
theorem exists_isCutAlong {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    {A : Set X} (hA : IsDiscSystem A) : ∃ Y, Manifold3.IsCutAlong A Y := by
  obtain ⟨n, h, hh, hd, rfl⟩ := isDiscSystem_iff_of_compactSpace.1 hA
  exact ⟨_, DiscSlabsTests.isCutAlong_cut (h := fun i p => h i (p.1, p.2)) hh hd fun _ _ => rfl⟩

/-! ### Horizontal discs of the cylinder -/

/-- Example.  The horizontal discs of the solid cylinder at the heights of `V` form a system exactly
when the heights do not accumulate. -/
theorem isDiscSystem_levels_iff {V : Set ℝ} (hV : IsTotallyDisconnected V) :
    IsDiscSystem (Prod.snd ⁻¹' V : Set (closedBall (0 : ℂ) 1 × ℝ)) ↔
      ∀ t, ∃ U ∈ 𝓝 t, (V ∩ U).Finite := by
  constructor
  · intro h t
    let o : closedBall (0 : ℂ) 1 := ⟨0, by simp⟩
    obtain ⟨W, hW, hfin⟩ := h.locallyFinite (o, t)
    refine ⟨(o, ·) ⁻¹' W, (Continuous.prodMk_right o).continuousAt.preimage_mem_nhds hW,
      Finite.of_finite_image ((hfin.image Subtype.val).subset ?_)
        (f := fun s => (Prod.snd ⁻¹' {s} : Set (closedBall (0 : ℂ) 1 × ℝ))) fun s _ s' _ hs =>
          hs.subset (show (o, s) ∈ Prod.snd ⁻¹' {s} from rfl)⟩
    rintro _ ⟨s, ⟨hs, hsW⟩, rfl⟩
    exact ⟨⟨_, _, hs, connectedComponentIn_levels hV (x := (o, s)) hs⟩, ⟨_, rfl, hsW⟩, rfl⟩
  · intro h
    have hd : ⋃ t : V, (range fun z : closedBall (0 : ℂ) 1 => (z, (0 : ℝ) + t)) =
        Prod.snd ⁻¹' V := by
      simp only [range_moveUp]
      ext x
      simp
    rw [← hd]
    refine isDiscSystem_iUnion (h := fun (t : V) p => (p.1, p.2 + (t : ℝ)))
      (fun t => isOpenEmbedding_moveUp _) (fun s t hst => ?_) fun x => ?_
    · simp only [range_moveUp]
      exact (disjoint_singleton.2 (Subtype.coe_ne_coe.2 hst)).preimage _
    · obtain ⟨U, hU, hfin⟩ := h x.2
      refine ⟨Prod.snd ⁻¹' U, continuous_snd.continuousAt.preimage_mem_nhds hU,
        (hfin.preimage Subtype.val_injective.injOn).subset ?_⟩
      rintro t ⟨y, hy, hyU⟩
      have hyt : y.2 = t := (range_moveUp (t : ℝ)).subset hy
      exact ⟨t.2, hyt ▸ hyU⟩

/-- Example.  One disc at each integral height. -/
theorem isDiscSystem_int :
    IsDiscSystem (Prod.snd ⁻¹' range ((↑) : ℤ → ℝ) : Set (closedBall (0 : ℂ) 1 × ℝ)) := by
  refine (isDiscSystem_levels_iff (countable_range _).isTotallyDisconnected).2 fun t =>
    ⟨closedBall t 1, closedBall_mem_nhds t one_pos, ?_⟩
  rw [inter_comm, ← image_preimage_eq_inter_range]
  exact ((Int.isClosedEmbedding_coe_real.isCompact_preimage
    (isCompact_closedBall t 1)).finite_of_discrete).image _

/-- Non-example.  Discs at the heights `1 / (n + 1)` accumulate, whatever the other heights are. -/
theorem not_isDiscSystem_of_accumulating {V : Set ℝ} (hV : IsTotallyDisconnected V)
    (h : ∀ n : ℕ, 1 / ((n : ℝ) + 1) ∈ V) :
    ¬ IsDiscSystem (Prod.snd ⁻¹' V : Set (closedBall (0 : ℂ) 1 × ℝ)) := fun hs => by
  obtain ⟨U, hU, hfin⟩ := (isDiscSystem_levels_iff hV).1 hs 0
  have hev : ∀ᶠ n : ℕ in Filter.atTop, 1 / ((n : ℝ) + 1) ∈ U :=
    tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) hU
  refine Nat.frequently_atTop_iff_infinite.1 hev.frequently ((hfin.preimage ?_).subset fun n hn =>
    ⟨h n, hn⟩)
  exact fun m _ n _ hmn => by simpa using hmn

/-- Non-example.  The discs at the heights `0` and `1 / (n + 1)`, whose union is closed. -/
theorem not_isDiscSystem_harmonic : ¬ IsDiscSystem
    (Prod.snd ⁻¹' insert 0 (range fun n : ℕ => 1 / ((n : ℝ) + 1)) :
      Set (closedBall (0 : ℂ) 1 × ℝ)) :=
  not_isDiscSystem_of_accumulating ((countable_range _).insert _).isTotallyDisconnected
    fun n => Or.inr ⟨n, rfl⟩

/-- Non-example.  The discs at all rational heights, whose union is not closed. -/
theorem not_isDiscSystem_rat :
    ¬ IsDiscSystem (Prod.snd ⁻¹' range ((↑) : ℚ → ℝ) : Set (closedBall (0 : ℂ) 1 × ℝ)) :=
  not_isDiscSystem_of_accumulating (countable_range _).isTotallyDisconnected
    fun n => ⟨1 / (n + 1), by simp⟩

/-! ### Non-examples -/

/-- Non-example.  A manifold without boundary contains no properly embedded disc. -/
theorem isDiscSystem_iff_of_boundary_eq_empty {X : Type*} [TopologicalSpace X]
    (hX : TopManifold.boundary 3 X = ∅) {A : Set X} : IsDiscSystem A ↔ A = ∅ := by
  constructor
  · refine fun h => eq_empty_of_forall_notMem fun x hx => ?_
    obtain ⟨f, -, -, hb⟩ := h.isProperDisc x hx
    rw [hX, preimage_empty] at hb
    exact (hb.symm.subset (show ⟨1, by simp⟩ ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} by simp))
  · rintro rfl
    exact ⟨fun _ h => h.elim, fun _ h => h.elim, fun x => ⟨univ, Filter.univ_mem,
      Set.toFinite _⟩⟩

/-- Non-example.  A horizontal disc of radius `1 / 2` misses the side of the solid cylinder. -/
theorem not_isDiscSystem_small :
    ¬ IsDiscSystem {p : closedBall (0 : ℂ) 1 × ℝ | ‖(p.1 : ℂ)‖ ≤ 1 / 2 ∧ p.2 = 0} := fun hs => by
  obtain ⟨f, -, hr, hb⟩ := hs.isProperDisc (⟨0, by simp⟩, 0) (by simp)
  rw [boundary_cylinder] at hb
  have h1 : ‖((f ⟨1, by simp⟩).1 : ℂ)‖ = 1 :=
    hb.symm.subset (show ⟨1, by simp⟩ ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} by simp)
  have h2 := (connectedComponentIn_subset _ _ (hr.subset ⟨⟨1, by simp⟩, rfl⟩)).1
  norm_num [h1] at h2

/-- Non-example.  The bottom of the cylinder `D² × [0, 1]` lies in the boundary. -/
theorem not_isDiscSystem_bottom :
    ¬ IsDiscSystem {p : closedBall (0 : ℂ) 1 × unitInterval | p.2 = 0} := fun hs => by
  obtain ⟨f, -, hr, hb⟩ := hs.isProperDisc (⟨0, by simp⟩, 0) rfl
  have h0 : f ⟨0, by simp⟩ ∈ {p : closedBall (0 : ℂ) 1 × unitInterval | p.2 = 0} :=
    connectedComponentIn_subset _ _ (hr.subset ⟨_, rfl⟩)
  have h1 : f ⟨0, by simp⟩ ∈ TopManifold.boundary 3 (closedBall (0 : ℂ) 1 × unitInterval) := by
    rw [TopManifold.boundary_closedBall_prod_unitInterval]
    exact Or.inr (Or.inl h0)
  simpa using hb.subset h1

/-- Non-example.  A horizontal annulus in the thickened annulus `(S¹ × [0, 1]) × ℝ`. -/
theorem not_isDiscSystem_annulus :
    ¬ IsDiscSystem {p : (Circle × unitInterval) × ℝ | p.2 = 0} := fun hs => by
  have hB : TopManifold.boundary 3 ((Circle × unitInterval) × ℝ) = {p | p.1.2 = 0 ∨ p.1.2 = 1} := by
    ext ⟨⟨u, s⟩, t⟩
    have h := TopManifold.mem_boundary_prod_iff (k := 2) (m := 1) (y := (u, s)) (x := t)
      (TopManifold.exists_halfSpaceChart_prod' (k := 1) (m := 1) (TopManifold.exists_chart_circle u)
        (TopManifold.exists_halfSpaceChart_unitInterval s)) (DiscSlabs.exists_chart_real t)
    change ((u, s), t) ∈ TopManifold.boundary 3 ((Circle × unitInterval) × ℝ) ↔ _ at h
    rw [h, TopManifold.boundary_circle_prod_unitInterval]
    rfl
  have hA : IsPreconnected {p : (Circle × unitInterval) × ℝ | p.2 = 0} := by
    have h : (range fun x : Circle × unitInterval => (x, (0 : ℝ))) = {p | p.2 = 0} := by
      ext ⟨x, t⟩
      simp [eq_comm]
    exact h ▸ isPreconnected_range (by fun_prop)
  obtain ⟨f, hf, hr, hb⟩ := hs.isProperDisc ((1, 0), 0) rfl
  rw [hA.connectedComponentIn rfl] at hr
  rw [hB] at hb
  -- the boundary circle of the disc would join the two boundary circles of the annulus
  have : PreconnectedSpace (sphere (0 : ℂ) 1) :=
    isPreconnected_iff_preconnectedSpace.1 (isPreconnected_sphere
      (Complex.rank_real_complex ▸ Nat.one_lt_ofNat) 0 1)
  have hmem : ∀ s : unitInterval, s = 0 ∨ s = 1 → ∃ w : sphere (0 : ℂ) 1,
      (f ⟨w, sphere_subset_closedBall w.2⟩).1.2 = s := fun s hs => by
    obtain ⟨w, hw⟩ := hr.symm.subset (show ((1, s), (0 : ℝ)) ∈ _ from rfl)
    have h1 : w ∈ {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} := hb.subset (by simp [hw, hs])
    exact ⟨⟨w, mem_sphere_zero_iff_norm.2 h1⟩, by simp [hw]⟩
  obtain ⟨w₀, h₀⟩ := hmem 0 (.inl rfl)
  obtain ⟨w₁, h₁⟩ := hmem 1 (.inr rfl)
  have hc : Continuous fun w : sphere (0 : ℂ) 1 =>
      ((f ⟨w, sphere_subset_closedBall w.2⟩).1.2 : ℝ) := by
    have := hf.continuous
    fun_prop
  obtain ⟨w, hw⟩ := mem_range_of_exists_le_of_exists_ge hc (c := 1 / 2)
    ⟨w₀, by simp [h₀]⟩ ⟨w₁, by norm_num [h₁]⟩
  have hw' : (f ⟨w, sphere_subset_closedBall w.2⟩).1.2 = 0 ∨
      (f ⟨w, sphere_subset_closedBall w.2⟩).1.2 = 1 := hb.symm.subset
    (show (⟨w, sphere_subset_closedBall w.2⟩ : closedBall (0 : ℂ) 1) ∈
      {z : closedBall (0 : ℂ) 1 | ‖(z : ℂ)‖ = 1} from mem_sphere_zero_iff_norm.1 w.2)
  rcases hw' with h | h <;> norm_num [h] at hw

/-- Non-example.  A point is no disc. -/
theorem not_isDiscSystem_point : ¬ IsDiscSystem ({0} : Set ℝ) := fun hs => by
  obtain ⟨f, hf, hr, -⟩ := hs.isProperDisc 0 rfl
  have h : ∀ z, f z = 0 := fun z =>
    (connectedComponentIn_subset _ _ (hr.subset ⟨z, rfl⟩) : f z ∈ ({0} : Set ℝ))
  simpa using hf.injective ((h ⟨0, by simp⟩).trans (h ⟨1, by simp⟩).symm)

/-- Non-example.  A disc without product neighbourhood, in a space that is not locally compact at
the centre of the disc. -/
theorem not_isDiscSystem_punctured : ¬ IsDiscSystem {x : punctured | x.1.2 = 0} := fun hs => by
  have h := hs.exists_neighbourhood centre rfl
  rw [isPreconnected_punctured.connectedComponentIn
    (show centre ∈ {x : punctured | x.1.2 = 0} from rfl)] at h
  obtain ⟨h, hh, h0⟩ := h
  exact not_isOpenEmbedding_punctured h h0 hh

end Published2.DiscSystem.Sanity
