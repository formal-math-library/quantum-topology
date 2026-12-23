import Canon.Topology.CWComplex.Classical.Basic

open Set Metric Filter

universe u

namespace Topology.CWSpace

/-- For a map continuous on the closed ball `Dⁿ` into a Hausdorff space, the closure of the image of
the open ball is the image of the closed ball. Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-def-cw-complex. -/
theorem closure_image_ball_eq {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {f : (Fin n → ℝ) → X} (hf : ContinuousOn f (closedBall 0 1)) :
    closure (f '' ball 0 1) = f '' closedBall 0 1 := by
  apply subset_antisymm
  · exact ((isCompact_closedBall 0 1).image_of_continuousOn hf).isClosed.closure_subset_iff.2
      (image_mono ball_subset_closedBall)
  · rw [← closure_ball (0 : Fin n → ℝ) one_ne_zero]
    apply ContinuousOn.image_closure
    rwa [closure_ball 0 one_ne_zero]

/-- A characteristic map that carries the open ball homeomorphically onto its image sends no point
of the sphere into that image. Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-def-cw-complex. -/
theorem apply_sphere_not_mem_image_ball {X : Type*} [TopologicalSpace X] {n : ℕ}
    (e : PartialEquiv (Fin n → ℝ) X) (hs : e.source = ball 0 1)
    (hc : ContinuousOn e (closedBall 0 1)) (hsymm : ContinuousOn e.symm e.target)
    {x : Fin n → ℝ} (hx : x ∈ sphere (0 : Fin n → ℝ) 1) : e x ∉ e '' ball 0 1 := by
  rintro ⟨y, hy, hyx⟩
  have hy' : y ∈ e.source := hs ▸ hy
  have hxcl : x ∈ closure (ball (0 : Fin n → ℝ) 1) := by
    rw [closure_ball _ one_ne_zero]
    exact sphere_subset_closedBall hx
  have : (𝓝[ball (0 : Fin n → ℝ) 1] x).NeBot := mem_closure_iff_nhdsWithin_neBot.1 hxcl
  have hto : Tendsto e (𝓝[ball 0 1] x) (𝓝[e.target] (e x)) :=
    tendsto_nhdsWithin_iff.2
      ⟨(hc x (sphere_subset_closedBall hx)).tendsto.mono_left
          (nhdsWithin_mono _ ball_subset_closedBall),
        eventually_nhdsWithin_of_forall fun z hz ↦ e.map_source (hs ▸ hz)⟩
  have hxt : e x ∈ e.target := hyx ▸ e.map_source hy'
  have h1 : Tendsto (fun z ↦ e.symm (e z)) (𝓝[ball 0 1] x) (𝓝 y) := by
    have := (hsymm (e x) hxt).tendsto.comp hto
    rwa [← hyx, e.left_inv hy'] at this
  have h2 : Tendsto (fun z ↦ e.symm (e z)) (𝓝[ball 0 1] x) (𝓝 x) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).congr'
      (eventually_nhdsWithin_of_forall fun z hz ↦ (e.left_inv (hs ▸ hz)).symm)
  have hxy : y = x := tendsto_nhds_unique h1 h2
  subst hxy
  exact (ne_of_lt (mem_ball_zero_iff.1 hy)) (mem_sphere_zero_iff_norm.1 hx)

/-- Milnor–Stasheff, Definition 6.1, conditions (2), (3) and (4), against Mathlib's fields. Let `X`
be Hausdorff with characteristic maps `map n i` from the closed sup-norm ball `Dⁿ` (continuous on
`Dⁿ`, carrying the open ball homeomorphically onto the open cell `map n i '' ball 0 1`), the open
cells being disjoint with union `X` (condition (1) and the partition). Then
(2) every point of the closure of a cell that is not in the cell lies in a cell of lower
dimension, (3) the finiteness condition on the closures of cells, and (4) the condition that a
set is closed when its intersections with the closed cells are closed, hold together iff
Mathlib's `mapsTo'` (the image of the boundary sphere of each cell lies in finitely many cells of
lower dimension) and `closed'` (a set is closed once it meets every closed cell in a closed set)
hold.
Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-def-cw-complex. -/
theorem milnorStasheff_iff_mapsTo_closed {X : Type u} [TopologicalSpace X] [T2Space X]
    (cell : ℕ → Type u) (map : ∀ n, cell n → PartialEquiv (Fin n → ℝ) X)
    (source_eq : ∀ n i, (map n i).source = ball 0 1)
    (continuousOn : ∀ n i, ContinuousOn (map n i) (closedBall 0 1))
    (continuousOn_symm : ∀ n i, ContinuousOn (map n i).symm (map n i).target)
    (pairwiseDisjoint : (univ : Set (Σ n, cell n)).PairwiseDisjoint
      (fun ni ↦ map ni.1 ni.2 '' ball 0 1))
    (iUnion_eq : ⋃ (n : ℕ) (i : cell n), map n i '' ball 0 1 = univ) :
    ((∀ n i, ∀ x ∈ closure (map n i '' ball 0 1), x ∉ map n i '' ball 0 1 →
        ∃ m < n, ∃ j : cell m, x ∈ map m j '' ball 0 1) ∧
      (∀ n i, {mj : Σ m, cell m |
        (closure (map n i '' ball 0 1) ∩ map mj.1 mj.2 '' ball 0 1).Nonempty}.Finite) ∧
      (∀ A : Set X, (∀ n i, IsClosed (A ∩ closure (map n i '' ball 0 1))) → IsClosed A)) ↔
    ((∀ n i, ∃ I : ∀ m, Finset (cell m),
        MapsTo (map n i) (sphere 0 1) (⋃ (m < n) (j ∈ I m), map m j '' closedBall 0 1)) ∧
      (∀ A : Set X, (∀ n j, IsClosed (A ∩ map n j '' closedBall 0 1)) → IsClosed A)) := by
  have hcl : ∀ n i, closure (map n i '' ball 0 1) = map n i '' closedBall 0 1 :=
    fun n i ↦ closure_image_ball_eq (continuousOn n i)
  have hdis : ∀ a b : Σ n, cell n, ∀ y, y ∈ map a.1 a.2 '' ball 0 1 →
      y ∈ map b.1 b.2 '' ball 0 1 → a = b := by
    intro a b y ha hb
    by_contra h
    exact Set.disjoint_left.1 (pairwiseDisjoint (mem_univ a) (mem_univ b) h) ha hb
  simp_rw [hcl]
  constructor
  · rintro ⟨h2, h3, h4⟩
    refine ⟨fun n i ↦ ?_, h4⟩
    have hS := h3 n i
    refine ⟨fun m ↦ (hS.preimage (sigma_mk_injective.injOn)).toFinset, ?_⟩
    intro x hx
    have hmem : map n i x ∈ map n i '' closedBall 0 1 :=
      mem_image_of_mem _ (sphere_subset_closedBall hx)
    have hnot := apply_sphere_not_mem_image_ball (map n i) (source_eq n i) (continuousOn n i)
      (continuousOn_symm n i) hx
    obtain ⟨m, hm, j, hj⟩ := h2 n i _ hmem hnot
    simp only [mem_iUnion]
    refine ⟨m, hm, j, ?_, image_mono ball_subset_closedBall hj⟩
    rw [Finite.mem_toFinset, mem_preimage]
    exact ⟨_, hmem, hj⟩
  · rintro ⟨hmaps, hclosed⟩
    let _ : CWComplex (univ : Set X) :=
      { cell := cell
        map := map
        source_eq := source_eq
        continuousOn := continuousOn
        continuousOn_symm := continuousOn_symm
        pairwiseDisjoint' := pairwiseDisjoint
        mapsTo' := hmaps
        closed' := fun A _ ↦ hclosed A
        union' := eq_univ_of_univ_subset (iUnion_eq ▸
          iUnion₂_mono fun n i ↦ image_mono ball_subset_closedBall) }
    have hfr : ∀ n (i : cell n), ∀ x ∈ map n i '' closedBall 0 1, x ∉ map n i '' ball 0 1 →
        x ∈ RelCWComplex.cellFrontier (C := (univ : Set X)) n i := by
      rintro n i _ ⟨z, hz, rfl⟩ hnot
      refine ⟨z, ?_, rfl⟩
      rw [← ball_union_sphere] at hz
      rcases hz with h | h
      · exact absurd (mem_image_of_mem _ h) hnot
      · exact h
    refine ⟨fun n i x hx hnot ↦ ?_, fun n i ↦ ?_, hclosed⟩
    · obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n i
      have := hI (hfr n i x hx hnot)
      simp only [mem_iUnion] at this
      obtain ⟨m, hm, j, -, hj⟩ := this
      exact ⟨m, hm, j, hj⟩
    · obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n i
      refine (((finite_lt_nat n).biUnion fun m _ ↦
        ((I m).finite_toSet.image (Sigma.mk m))).insert ⟨n, i⟩).subset ?_
      rintro ⟨m', j'⟩ ⟨y, hy, hy'⟩
      by_cases hin : y ∈ map n i '' ball 0 1
      · exact Or.inl (hdis _ _ y hy' hin)
      · have := hI (hfr n i y hy hin)
        simp only [mem_iUnion] at this
        obtain ⟨m, hm, j, hjI, hj⟩ := this
        have heq : (⟨m', j'⟩ : Σ m, cell m) = ⟨m, j⟩ := hdis _ _ y hy' hj
        refine Or.inr (mem_iUnion₂.2 ⟨m, hm, heq ▸ mem_image_of_mem _ hjI⟩)

/-- A map `f` continuous on the closed ball `Dⁿ` into a Hausdorff space, injective on the open ball
and sending the sphere outside the image of the open ball, carries the open ball homeomorphically
onto its image: the inverse is continuous there. Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-def-cw-complex. -/
theorem continuousOn_symm_toPartialEquiv {X : Type*} [TopologicalSpace X] [T2Space X] {n : ℕ}
    {f : (Fin n → ℝ) → X} (hf : ContinuousOn f (closedBall 0 1)) (hinj : InjOn f (ball 0 1))
    (hs : Disjoint (f '' sphere 0 1) (f '' ball 0 1)) :
    ContinuousOn (hinj.toPartialEquiv f (ball 0 1)).symm (f '' ball 0 1) := by
  set e := hinj.toPartialEquiv f (ball 0 1)
  rw [continuousOn_iff_isClosed]
  intro t ht
  refine ⟨f '' (t ∩ closedBall 0 1),
    (((isCompact_closedBall 0 1).inter_left ht).image_of_continuousOn
      (hf.mono inter_subset_right)).isClosed, ?_⟩
  ext y
  constructor
  · rintro ⟨hyt, hy⟩
    have hyt' : y ∈ e.target := hy
    refine ⟨⟨e.symm y, ⟨hyt, ball_subset_closedBall (e.map_target hyt')⟩, e.right_inv hyt'⟩, hy⟩
  · rintro ⟨⟨z, ⟨hzt, hzc⟩, rfl⟩, hy⟩
    have hzb : z ∈ ball (0 : Fin n → ℝ) 1 := by
      by_contra hzb
      have hzs : z ∈ sphere (0 : Fin n → ℝ) 1 := by
        rw [← closedBall_sdiff_ball]
        exact ⟨hzc, hzb⟩
      exact Set.disjoint_left.1 hs (mem_image_of_mem f hzs) hy
    refine ⟨?_, hy⟩
    show e.symm (e z) ∈ t
    rwa [e.left_inv (show z ∈ e.source from hzb)]

/-- Hatcher, Algebraic Topology, Proposition A.2, against `CWSpace`. Let `X` be Hausdorff and let
`Φ n i` (`i : cell n`) be maps from the Euclidean disks `Dⁿ` to `X`, continuous on `Dⁿ`. Fix any
homeomorphisms `Ψ n` of `Fin n → ℝ` (Mathlib's model, with the sup norm) onto the Euclidean space
`ℝⁿ` carrying open ball to open ball and closed ball to closed ball (one exists for each `n`:
`exists_homeomorph_supBall_euclideanBall`). Then the `Φ n i` are the characteristic maps of a
`CWSpace` structure on `X` (its cells in bijection `σ` with the `cell n`, each characteristic
map equal on `Dⁿ` to `Φ n i ∘ Ψ n`) iff
(i) each `Φ n i` is injective on the interior of `Dⁿ`, these open cells are disjoint and their union
is `X`; (ii) `Φ n i` maps the boundary sphere into finitely many cells of lower dimension; and
(iii) a set is closed once it meets the image of each closed disk in a closed set.
Module: `Topology.CWComplex.Classical.Basic`.
Catalogue: ht-def-cw-complex. -/
theorem hatcher_A2_iff {X : Type u} [TopologicalSpace X] [T2Space X] (cell : ℕ → Type u)
    (Φ : ∀ n, cell n → EuclideanSpace ℝ (Fin n) → X)
    (hΦ : ∀ n i, ContinuousOn (Φ n i) (closedBall 0 1))
    (Ψ : ∀ n, (Fin n → ℝ) ≃ₜ EuclideanSpace ℝ (Fin n))
    (hΨb : ∀ n, Ψ n '' ball 0 1 = ball 0 1)
    (hΨc : ∀ n, Ψ n '' closedBall 0 1 = closedBall 0 1) :
    (∃ c : CWSpace X, ∃ σ : ∀ n, cell n → c.cell n, (∀ n, Function.Bijective (σ n)) ∧
        ∀ n i, EqOn (c.map n (σ n i)) (Φ n i ∘ Ψ n) (closedBall 0 1)) ↔
      ((∀ n i, InjOn (Φ n i) (ball 0 1)) ∧
          (univ : Set (Σ n, cell n)).PairwiseDisjoint (fun ni ↦ Φ ni.1 ni.2 '' ball 0 1) ∧
          ⋃ (n : ℕ) (i : cell n), Φ n i '' ball 0 1 = univ) ∧
        (∀ n i, ∃ I : ∀ m, Finset (cell m),
          Φ n i '' sphere 0 1 ⊆ ⋃ (m < n) (j ∈ I m), Φ m j '' ball 0 1) ∧
        (∀ A : Set X, IsClosed A ↔ ∀ n i, IsClosed (A ∩ closure (Φ n i '' ball 0 1))) := by
  have hΨs : ∀ n, Ψ n '' sphere 0 1 = sphere 0 1 := fun n ↦ by
    rw [← closedBall_sdiff_ball, image_sdiff (Ψ n).injective, hΨb, hΨc, closedBall_sdiff_ball]
  have hcomp : ∀ n (i : cell n) (s : Set (EuclideanSpace ℝ (Fin n))) (s' : Set (Fin n → ℝ)),
      Ψ n '' s' = s → (Φ n i ∘ Ψ n) '' s' = Φ n i '' s := fun n i s s' h ↦ by
    rw [image_comp, h]
  constructor
  · rintro ⟨c, σ, hσ, hEq⟩
    have himg : ∀ n (i : cell n) (s' : Set (Fin n → ℝ)), s' ⊆ closedBall 0 1 →
        c.map n (σ n i) '' s' = Φ n i '' (Ψ n '' s') := fun n i s' hs' ↦ by
      rw [((hEq n i).mono hs').image_eq, image_comp]
    have hB : ∀ n (i : cell n), Φ n i '' ball 0 1 = RelCWComplex.openCell (C := (univ : Set X)) n
        (σ n i) :=
      fun n i ↦ by rw [← hΨb, ← himg n i _ ball_subset_closedBall]; rfl
    have hS : ∀ n (i : cell n), Φ n i '' sphere 0 1 =
        RelCWComplex.cellFrontier (C := (univ : Set X)) n (σ n i) :=
      fun n i ↦ by rw [← hΨs, ← himg n i _ sphere_subset_closedBall]; rfl
    have hsig : ∀ a b : Σ n, cell n, a ≠ b →
        (⟨a.1, σ a.1 a.2⟩ : Σ n, c.cell n) ≠ ⟨b.1, σ b.1 b.2⟩ := by
      rintro ⟨n, i⟩ ⟨m, j⟩ hab h
      apply hab
      obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
      dsimp only at h ⊢
      rw [(hσ n).1 (eq_of_heq h)]
    refine ⟨⟨fun n i ↦ ?_, ?_, ?_⟩, fun n i ↦ ?_, fun A ↦ ?_⟩
    · rintro y₁ hy₁ y₂ hy₂ hy
      rw [← hΨb] at hy₁ hy₂
      obtain ⟨x₁, hx₁, rfl⟩ := hy₁
      obtain ⟨x₂, hx₂, rfl⟩ := hy₂
      have hs : ∀ x ∈ ball (0 : Fin n → ℝ) 1, x ∈ (c.map n (σ n i)).source := fun x hx ↦ by
        rw [c.source_eq]; exact hx
      have : c.map n (σ n i) x₁ = c.map n (σ n i) x₂ := by
        rw [hEq n i (ball_subset_closedBall hx₁), hEq n i (ball_subset_closedBall hx₂)]
        exact hy
      rw [(c.map n (σ n i)).injOn (hs x₁ hx₁) (hs x₂ hx₂) this]
    · intro a _ b _ hab
      simp only [Function.onFun, hB]
      exact RelCWComplex.disjoint_openCell_of_ne (hsig a b hab)
    · refine eq_univ_of_forall fun x ↦ ?_
      have hx := eq_univ_iff_forall.1 (CWComplex.iUnion_openCell_eq_complex (C := (univ : Set X))) x
      simp only [mem_iUnion] at hx ⊢
      obtain ⟨n, k, hk⟩ := hx
      obtain ⟨i, rfl⟩ := (hσ n).2 k
      exact ⟨n, i, (hB n i).symm ▸ hk⟩
    · obtain ⟨I, hI⟩ := CWComplex.cellFrontier_subset_finite_openCell (C := (univ : Set X)) n (σ n
        i)
      refine ⟨fun m ↦ (I m).preimage (σ m) (hσ m).1.injOn, ?_⟩
      rw [hS]
      intro y hy
      have := hI hy
      simp only [mem_iUnion] at this ⊢
      obtain ⟨m, hm, k, hkI, hk⟩ := this
      obtain ⟨j, rfl⟩ := (hσ m).2 k
      exact ⟨m, hm, j, by rwa [Finset.mem_preimage], (hB m j).symm ▸ hk⟩
    · rw [CWComplex.closed (univ : Set X) A (subset_univ A)]
      simp only [hB, RelCWComplex.closure_openCell_eq_closedCell]
      constructor
      · exact fun h n i ↦ h n (σ n i)
      · intro h n k
        obtain ⟨i, rfl⟩ := (hσ n).2 k
        exact h n i
  · rintro ⟨⟨hinj, hdisj, hunion⟩, hfin, hclosed⟩
    have hdis : ∀ a b : Σ n, cell n, ∀ y, y ∈ Φ a.1 a.2 '' ball 0 1 →
        y ∈ Φ b.1 b.2 '' ball 0 1 → a = b := by
      intro a b y ha hb
      by_contra h
      exact Set.disjoint_left.1 (hdisj (mem_univ a) (mem_univ b) h) ha hb
    have hfinj : ∀ n (i : cell n), InjOn (Φ n i ∘ Ψ n) (ball 0 1) := fun n i ↦
      (hinj n i).comp (Ψ n).injective.injOn fun x hx ↦ hΨb n ▸ mem_image_of_mem _ hx
    have hfcont : ∀ n (i : cell n), ContinuousOn (Φ n i ∘ Ψ n) (closedBall 0 1) := fun n i ↦
      (hΦ n i).comp (Ψ n).continuous.continuousOn fun x hx ↦ hΨc n ▸ mem_image_of_mem _ hx
    have hfs : ∀ n (i : cell n), Disjoint ((Φ n i ∘ Ψ n) '' sphere 0 1) ((Φ n i ∘ Ψ n) '' ball 0
        1) :=
      fun n i ↦ by
        rw [hcomp n i _ _ (hΨs n), hcomp n i _ _ (hΨb n)]
        rw [Set.disjoint_left]
        intro y hys hyb
        obtain ⟨I, hI⟩ := hfin n i
        have := hI hys
        simp only [mem_iUnion] at this
        obtain ⟨m, hm, j, -, hj⟩ := this
        have := hdis ⟨m, j⟩ ⟨n, i⟩ y hj hyb
        exact (Nat.ne_of_lt hm) (congrArg Sigma.fst this)
    have hcl : ∀ n (i : cell n), closure (Φ n i '' ball 0 1) = Φ n i '' closedBall 0 1 :=
      fun n i ↦ by
        rw [← hcomp n i _ _ (hΨb n), ← hcomp n i _ _ (hΨc n)]
        exact closure_image_ball_eq (hfcont n i)
    let cw : CWComplex (univ : Set X) :=
      { cell := cell
        map := fun n i ↦ (hfinj n i).toPartialEquiv (Φ n i ∘ Ψ n) (ball 0 1)
        source_eq := fun _ _ ↦ rfl
        continuousOn := hfcont
        continuousOn_symm := fun n i ↦
          continuousOn_symm_toPartialEquiv (hfcont n i) (hfinj n i) (hfs n i)
        pairwiseDisjoint' := by
          intro a _ b _ hab
          simp only [Function.onFun]
          change Disjoint ((Φ a.1 a.2 ∘ Ψ a.1) '' ball 0 1) ((Φ b.1 b.2 ∘ Ψ b.1) '' ball 0 1)
          rw [hcomp _ _ _ _ (hΨb _), hcomp _ _ _ _ (hΨb _)]
          exact hdisj (mem_univ a) (mem_univ b) hab
        mapsTo' := fun n i ↦ by
          obtain ⟨I, hI⟩ := hfin n i
          refine ⟨I, fun x hx ↦ ?_⟩
          have hx' : (Φ n i ∘ Ψ n) x ∈ Φ n i '' sphere 0 1 :=
            hcomp n i _ _ (hΨs n) ▸ mem_image_of_mem _ hx
          have := hI hx'
          simp only [mem_iUnion] at this ⊢
          obtain ⟨m, hm, j, hjI, hj⟩ := this
          refine ⟨m, hm, j, hjI, ?_⟩
          change _ ∈ (Φ m j ∘ Ψ m) '' closedBall 0 1
          rw [hcomp _ _ _ _ (hΨc m)]
          exact image_mono ball_subset_closedBall hj
        closed' := fun A _ hA ↦ by
          rw [hclosed A]
          intro n i
          rw [hcl, ← hcomp n i _ _ (hΨc n)]
          exact hA n i
        union' := by
          refine eq_univ_of_univ_subset (hunion ▸ iUnion₂_mono fun n i ↦ ?_)
          change _ ⊆ (Φ n i ∘ Ψ n) '' closedBall 0 1
          rw [hcomp _ _ _ _ (hΨc n)]
          exact image_mono ball_subset_closedBall }
    refine ⟨{ toT2Space := ‹_›, toCWComplex := cw }, fun _ ↦ id, fun _ ↦ Function.bijective_id,
      fun n i ↦ ?_⟩
    intro x _
    rfl

end Topology.CWSpace
