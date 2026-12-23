import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Transport
import Mathlib.Geometry.Manifold.IsManifold.ExtChartAt
import Mathlib.GroupTheory.Finiteness
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.Separation.Regular

/-!
# Finite generation of fundamental groups

In a locally compact Hausdorff space in which every point has arbitrarily small path connected
open neighbourhoods whose paths are determined up to homotopy in the space by their ends (for
example simply connected ones), a compact set is covered by finitely many of them, each containing
a compact piece of the cover.
On the compact overlap of two pieces the change from one chart of paths to the other takes only
finitely many values, and these generate the transports of the loops in the compact set. If the
space is homotopy equivalent into the compact set, in particular if it is compact, they generate
the fundamental group together with one conjugating element.
-/

noncomputable section

open Set Filter
open scoped unitInterval Topology Manifold

namespace Canon

open Skein

variable {M : Type*} [TopologicalSpace M] [PathConnectedSpace M] {x₀ : M}

local instance simplyConnectedSpaceParameterInterval : SimplyConnectedSpace I :=
  have := (convex_Icc (0 : ℝ) 1).contractibleSpace ⟨0, unitInterval.zero_mem⟩
  inferInstance

/-- In a simply connected subset the value of a path depends on its ends only. -/
theorem pathValue_eq_transport {U : Set M} [SimplyConnectedSpace U] {a b : U}
    (p : Path (a : M) b) (hp : ∀ t, p t ∈ U) :
    pathValue (MonoidHom.id (FundamentalGroup M x₀)) (.mk p) =
      transport (MonoidHom.id _) ⟨((↑) : U → M), continuous_subtype_val⟩ a b := by
  rw [transport_eq _ ⟨⟨fun t => ⟨p t, hp t⟩, p.continuous.subtype_mk _⟩,
    Subtype.ext p.source, Subtype.ext p.target⟩]
  exact pathValue_congr _ _ _ fun _ => rfl

/-- In a locally compact Hausdorff space with arbitrarily small path connected open neighbourhoods
in which paths with the same ends are homotopic in the space, the transports once round the loops
at `y` inside a compact set lie in a finitely generated subgroup. -/
theorem exists_fg_subgroup_transport_mem [T2Space M] [LocallyCompactSpace M]
    (h : ∀ (x : M), ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
      ∀ {a b : M} (p q : Path a b), range p ⊆ U → range q ⊆ U → p.Homotopic q) {C : Set M}
    (hC : IsCompact C) (y : M) :
    ∃ G : Subgroup (FundamentalGroup M x₀), G.FG ∧
      ∀ f : C(I, M), f 0 = y → f 1 = y → range f ⊆ C →
        transport (MonoidHom.id (FundamentalGroup M x₀)) f 0 1 ∈ G := by
  classical
  choose U _ hU hxU hpc hU1 using fun x => h x univ univ_mem
  choose K hKc hK hKU using fun x => exists_compact_subset (hU x) (hxU x)
  obtain ⟨s, -, hs⟩ := hC.elim_nhds_subcover (fun x => interior (K x))
    fun x _ => isOpen_interior.mem_nhds (hK x)
  let ρ := MonoidHom.id (FundamentalGroup M x₀)
  let τ : ∀ i, U i → U i → FundamentalGroup M x₀ := fun i a b =>
    pathValue ρ (.mk ((hpc i).joinedIn a a.2 b b.2).somePath)
  have hτ : ∀ i (a b : U i) (p : Path (a : M) b), (∀ t, p t ∈ U i) →
      pathValue ρ (.mk p) = τ i a b := fun i a b p hp => congrArg (pathValue ρ)
    (Path.Homotopic.Quotient.eq.2 (hU1 i p _ (range_subset_iff.2 hp)
      (range_subset_iff.2 (JoinedIn.somePath_mem _))))
  have τ_mul : ∀ i (a b c : U i), τ i a b * τ i b c = τ i a c := fun i a b c => by
    rw [← hτ i a c (((hpc i).joinedIn a a.2 b b.2).somePath.trans
      ((hpc i).joinedIn b b.2 c c.2).somePath) fun t => range_subset_iff.1 (by
        rw [Path.trans_range]
        exact union_subset (range_subset_iff.2 (JoinedIn.somePath_mem _))
          (range_subset_iff.2 (JoinedIn.somePath_mem _))) t,
      Path.Homotopic.Quotient.mk_trans, pathValue_trans]
  have τ_self : ∀ i (a : U i), τ i a a = 1 := fun i a => mul_eq_right.1 (τ_mul i a a a)
  let c : ∀ i, U i := fun i => ⟨i, hxU i⟩
  let φ : ∀ i j, ↥(K i ∩ K j) → FundamentalGroup M x₀ := fun i j x =>
    τ i (c i) ⟨x, hKU i x.2.1⟩ * τ j ⟨x, hKU j x.2.2⟩ (c j)
  have hφ : ∀ i j, (range (φ i j)).Finite := fun i j => by
    have : CompactSpace ↥(K i ∩ K j) := isCompact_iff_compactSpace.1 ((hKc i).inter (hKc j))
    refine IsLocallyConstant.range_finite ?_
    rw [IsLocallyConstant.iff_eventually_eq]
    intro x
    obtain ⟨V, hVO, hV, hxV, hVpc, -⟩ := h x (U i ∩ U j)
      (((hU i).inter (hU j)).mem_nhds ⟨hKU i x.2.1, hKU j x.2.2⟩)
    filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds (hV.mem_nhds hxV)]
      with y hy
    obtain ⟨p, hp⟩ := (hVpc.joinedIn (x : M) hxV (y : M) hy)
    have e : τ i ⟨x, hKU i x.2.1⟩ ⟨y, hKU i y.2.1⟩ = τ j ⟨x, hKU j x.2.2⟩ ⟨y, hKU j y.2.2⟩ :=
      (hτ i ⟨x, hKU i x.2.1⟩ ⟨y, hKU i y.2.1⟩ p fun t => (hVO (hp t)).1).symm.trans
      (hτ j ⟨x, hKU j x.2.2⟩ ⟨y, hKU j y.2.2⟩ p fun t => (hVO (hp t)).2)
    simp only [φ]
    rw [← τ_mul i (c i) ⟨x, hKU i x.2.1⟩ ⟨y, hKU i y.2.1⟩, e, mul_assoc, τ_mul]
  let start : M → FundamentalGroup M x₀ := fun i =>
    if hi : y ∈ U i then τ i ⟨y, hi⟩ (c i) else 1
  let gens : Set (FundamentalGroup M x₀) :=
    (start '' (s : Set M)) ∪ ⋃ i ∈ s, ⋃ j ∈ s, range (φ i j)
  have hgens : gens.Finite := (s.finite_toSet.image _).union
    (s.finite_toSet.biUnion fun i _ => s.finite_toSet.biUnion fun j _ => hφ i j)
  refine ⟨Subgroup.closure gens, Subgroup.fg_iff _ |>.2 ⟨gens, rfl, hgens⟩,
    fun f hf₀ hf₁ hfC => ?_⟩
  obtain ⟨t, ht₀, htm, ⟨N, hN⟩, ht⟩ := exists_monotone_Icc_subset_open_cover_unitInterval
    (c := fun i : s => f ⁻¹' interior (K i)) (fun i => isOpen_interior.preimage f.continuous)
    fun u _ => by
      obtain ⟨i, hi, hu⟩ := mem_iUnion₂.1 (hs (hfC (mem_range_self u)))
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hu⟩
  have key : ∀ k, ∀ i ∈ s, ∀ hi : f (t k) ∈ K i,
      transport ρ f 0 (t k) * τ i ⟨f (t k), hKU i hi⟩ (c i) ∈ Subgroup.closure gens := by
    intro k
    induction k with
    | zero =>
      intro i hi hki
      refine Subgroup.subset_closure (.inl ⟨i, hi, ?_⟩)
      have e : f (t 0) = y := by rw [ht₀]; exact hf₀
      simp only [start, dif_pos (e ▸ hKU i hki)]
      simp only [ht₀, transport_self, one_mul]
      congr 1
      exact Subtype.ext hf₀.symm
    | succ k ih =>
      intro i hi hki
      obtain ⟨⟨j, hj⟩, hjsub⟩ := ht k
      have hmem : ∀ u ∈ Icc (t k) (t (k + 1)), f u ∈ K j := fun u hu =>
        interior_subset (hjsub hu)
      have hle := htm (Nat.le_succ k)
      have hmem' : ∀ u : I, (t k : ℝ) + u * (t (k + 1) - t k) ∈ Icc (t k : ℝ) (t (k + 1)) := by
        intro u
        have h₀ : (t k : ℝ) ≤ t (k + 1) := hle
        constructor <;> nlinarith [u.2.1, u.2.2]
      let ξ : Path (t k) (t (k + 1)) :=
        ⟨⟨fun u => ⟨t k + u * (t (k + 1) - t k), (t k).2.1.trans (hmem' u).1,
          (hmem' u).2.trans (t (k + 1)).2.2⟩, by fun_prop⟩, Subtype.ext (by simp),
          Subtype.ext (by simp)⟩
      have hξ : ∀ u, ξ u ∈ Icc (t k) (t (k + 1)) := hmem'
      have hstep : transport ρ f (t k) (t (k + 1)) =
          τ j ⟨f (t k), hKU j (hmem _ (left_mem_Icc.2 hle))⟩
            ⟨f (t (k + 1)), hKU j (hmem _ (right_mem_Icc.2 hle))⟩ :=
        (transport_eq f ξ).trans (hτ j ⟨f (t k), _⟩ ⟨f (t (k + 1)), _⟩ (ξ.map f.continuous)
          fun u => hKU j (hmem _ (hξ u)))
      have h₁ : transport ρ f 0 (t (k + 1)) *
          τ j ⟨f (t (k + 1)), hKU j (hmem _ (right_mem_Icc.2 hle))⟩ (c j) ∈
            Subgroup.closure gens := by
        rw [← transport_mul f 0 (t k) (t (k + 1)), hstep, mul_assoc]
        rw [τ_mul]
        exact ih j hj (hmem _ (left_mem_Icc.2 hle))
      have h₂ : φ j i ⟨f (t (k + 1)), hmem _ (right_mem_Icc.2 hle), hki⟩ ∈
          Subgroup.closure gens :=
        Subgroup.subset_closure (.inr (mem_iUnion₂.2 ⟨j, hj, mem_iUnion₂.2 ⟨i, hi, _, rfl⟩⟩))
      convert Subgroup.mul_mem _ h₁ h₂ using 1
      simp only [φ]
      rw [mul_assoc, ← mul_assoc (τ j _ _), τ_mul, τ_self, one_mul]
  obtain ⟨i, hi, hi'⟩ := mem_iUnion₂.1 (hs (hfC (mem_range_self (t N))))
  have hiK : f (t N) ∈ K i := interior_subset hi'
  have e : f (t N) = y := by rw [hN N le_rfl]; exact hf₁
  have hs' : τ i ⟨f (t N), hKU i hiK⟩ (c i) ∈ Subgroup.closure gens := by
    refine Subgroup.subset_closure (.inl ⟨i, hi, ?_⟩)
    simp only [start, dif_pos (e ▸ hKU i hiK)]
    congr 1
    exact Subtype.ext e.symm
  have hfin := Subgroup.mul_mem _ (key N i hi hiK) (Subgroup.inv_mem _ hs')
  rwa [mul_inv_cancel_right, hN N le_rfl] at hfin

/-- If the identity of a locally compact Hausdorff space is homotopic to a map with values in a
compact set, and arbitrarily small path connected open neighbourhoods determine their paths up to
homotopy in the space by the ends, then the fundamental group is finitely generated. -/
theorem fundamentalGroup_fg_of_forall_homotopic [T2Space M] [LocallyCompactSpace M]
    (h : ∀ (x : M), ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsPathConnected U ∧
      ∀ {a b : M} (p q : Path a b), range p ⊆ U → range q ⊆ U → p.Homotopic q) {C : Set M}
    (hC : IsCompact C) (r : C(M, M)) (hrC : range r ⊆ C)
    (hr : (ContinuousMap.id M).Homotopic r) : Group.FG (FundamentalGroup M x₀) := by
  obtain ⟨H⟩ := hr
  obtain ⟨G, hG, hmem⟩ := exists_fg_subgroup_transport_mem (x₀ := x₀) h hC (r x₀)
  let ρ := MonoidHom.id (FundamentalGroup M x₀)
  let track : C(I, M) := ⟨fun s => H (s, x₀), by fun_prop⟩
  let a := transport ρ track 0 1
  obtain ⟨T, rfl⟩ := hG
  refine Group.fg_iff.2 ⟨insert a T, top_le_iff.1 fun g _ => ?_, T.finite_toSet.insert a⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : Path x₀ x₀, basedLoop (.mk γ) = g⁻¹ := by
    let q := Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x₀)
    obtain ⟨γ, hγ⟩ := Path.Homotopic.Quotient.mk_surjective
      ((q.symm.trans (FundamentalGroup.toPath g⁻¹)).trans q)
    refine ⟨γ, ?_⟩
    rw [hγ, basedLoop]
    simp only [q, Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_symm,
      Path.Homotopic.Quotient.trans_refl]
    rw [← Path.Homotopic.Quotient.trans_assoc]
    simp
  have hg : transport ρ γ.toContinuousMap 0 1 = g := by
    rw [transport_eq γ.toContinuousMap (⟨⟨id, continuous_id⟩, rfl, rfl⟩ : Path (0 : I) 1)]
    refine Eq.trans (b := pathValue ρ (.mk γ)) ?_ ?_
    · exact pathValue_congr ρ _ γ fun _ => rfl
    rw [pathValue, hγ]
    simp [ρ]
  have : SimplyConnectedSpace (I × I) :=
    have := ((convex_Icc (0 : ℝ) 1).prod (convex_Icc (0 : ℝ) 1)).contractibleSpace
      ⟨(0, 0), ⟨le_rfl, zero_le_one⟩, le_rfl, zero_le_one⟩
    have e : I × I ≃ₜ ↥(Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := (Homeomorph.Set.prod _ _).symm
    e.toHomotopyEquiv.simplyConnectedSpace
  let F : C(I × I, M) := ⟨fun p => H (p.1, γ p.2), by fun_prop⟩
  have h0 : F.comp ⟨fun t => (0, t), by fun_prop⟩ = γ.toContinuousMap :=
    ContinuousMap.ext fun t => by simp [F]
  have h1 : F.comp ⟨fun t => (1, t), by fun_prop⟩ = r.comp γ.toContinuousMap :=
    ContinuousMap.ext fun t => by simp [F]
  have hl : F.comp ⟨fun s => (s, 0), by fun_prop⟩ = track :=
    ContinuousMap.ext fun s => by simp [F, track]
  have hr' : F.comp ⟨fun s => (s, 1), by fun_prop⟩ = track :=
    ContinuousMap.ext fun s => by simp [F, track]
  have hsq : g * a = a * transport ρ (r.comp γ.toContinuousMap) 0 1 := by
    rw [← hg, ← h1, ← h0]
    conv_lhs => arg 2; rw [show a = transport ρ track 0 1 from rfl, ← hr']
    conv_rhs => arg 1; rw [show a = transport ρ track 0 1 from rfl, ← hl]
    simp only [transport_comp, ContinuousMap.coe_mk, transport_mul]
  rw [eq_mul_inv_of_mul_eq hsq]
  have ha : a ∈ Subgroup.closure (insert a (T : Set (FundamentalGroup M x₀))) :=
    Subgroup.subset_closure (mem_insert _ _)
  refine Subgroup.mul_mem _ (Subgroup.mul_mem _ ha ?_) (Subgroup.inv_mem _ ha)
  refine Subgroup.closure_mono (subset_insert _ _) (hmem _ (by simp) (by simp) ?_)
  exact (range_comp_subset_range γ r).trans hrC

/-- If the identity of a locally compact Hausdorff space with arbitrarily small simply connected
open neighbourhoods is homotopic to a map with values in a compact set, then the fundamental group
is finitely generated. -/
theorem fundamentalGroup_fg_of_homotopic [T2Space M] [LocallyCompactSpace M]
    (h : ∀ (x : M), ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U) {C : Set M}
    (hC : IsCompact C) (r : C(M, M)) (hrC : range r ⊆ C)
    (hr : (ContinuousMap.id M).Homotopic r) : Group.FG (FundamentalGroup M x₀) :=
  fundamentalGroup_fg_of_forall_homotopic (fun x O hO => by
    obtain ⟨U, hUO, hU, hxU, hsc⟩ := h x O hO
    refine ⟨U, hUO, hU, hxU, hsc.isPathConnected, fun {a b} p q hp hq => ?_⟩
    have := hsc.simplyConnectedSpace
    have ha : a ∈ U := p.source ▸ hp (mem_range_self 0)
    have hb : b ∈ U := p.target ▸ hp (mem_range_self 1)
    let p' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := ⟨⟨fun t => ⟨p t, hp (mem_range_self t)⟩,
      p.continuous.subtype_mk _⟩, Subtype.ext p.source, Subtype.ext p.target⟩
    let q' : Path (⟨a, ha⟩ : U) ⟨b, hb⟩ := ⟨⟨fun t => ⟨q t, hq (mem_range_self t)⟩,
      q.continuous.subtype_mk _⟩, Subtype.ext q.source, Subtype.ext q.target⟩
    exact (SimplyConnectedSpace.paths_homotopic p' q').map ⟨_, continuous_subtype_val⟩)
    hC r hrC hr

/-- The fundamental group of a compact Hausdorff space with arbitrarily small simply connected
open neighbourhoods is finitely generated. -/
theorem fundamentalGroup_fg_of_compactSpace [T2Space M] [CompactSpace M]
    (h : ∀ (x : M), ∀ O ∈ 𝓝 x, ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U) :
    Group.FG (FundamentalGroup M x₀) :=
  fundamentalGroup_fg_of_homotopic h isCompact_univ (ContinuousMap.id M) (subset_univ _)
    (.refl _)

/-- Every point of a manifold, possibly with boundary or corners, has arbitrarily small simply
connected open neighbourhoods. -/
theorem exists_isOpen_isSimplyConnected_subset {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] (x : N) (O : Set N) (hO : O ∈ 𝓝 x) :
    ∃ U ⊆ O, IsOpen U ∧ x ∈ U ∧ IsSimplyConnected U := by
  set e := extChartAt J x with he
  have h₁ : e.symm ⁻¹' O ∩ e.target ∈ 𝓝[range J] (e x) := by
    refine inter_mem ?_ (extChartAt_target_mem_nhdsWithin x)
    exact nhdsWithin_le_nhds ((continuousAt_extChartAt_symm x).preimage_mem_nhds
      (by rwa [extChartAt_to_inv x]))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhdsWithin_iff.1 h₁
  set S := Metric.ball (e x) r ∩ range J with hS
  have hS' : ∀ y ∈ S, y ∈ e.target ∧ e.symm y ∈ O := fun y hy => ⟨(hball hy).2, (hball hy).1⟩
  have : ContractibleSpace S := ((convex_ball _ _).inter J.convex_range).contractibleSpace
    ⟨e x, Metric.mem_ball_self hr, extChartAt_target_subset_range x (mem_extChartAt_target x)⟩
  set U := e.source ∩ e ⁻¹' Metric.ball (e x) r with hUdef
  have hmem : ∀ y ∈ U, e y ∈ S := fun y hy =>
    ⟨hy.2, extChartAt_target_subset_range x (e.map_source hy.1)⟩
  have hinv : ∀ y ∈ S, e.symm y ∈ U := fun y hy =>
    ⟨e.map_target (hS' y hy).1, by rw [mem_preimage, e.right_inv (hS' y hy).1]; exact hy.1⟩
  let ψ : U ≃ₜ S :=
    { toFun := fun y => ⟨e y, hmem y y.2⟩
      invFun := fun y => ⟨e.symm y, hinv y y.2⟩
      left_inv := fun y => Subtype.ext (e.left_inv y.2.1)
      right_inv := fun y => Subtype.ext (e.right_inv (hS' y y.2).1)
      continuous_toFun := ((continuousOn_extChartAt x).comp_continuous continuous_subtype_val
        fun y => y.2.1).subtype_mk _
      continuous_invFun := ((continuousOn_extChartAt_symm x).comp_continuous continuous_subtype_val
        fun y => (hS' y y.2).1).subtype_mk _ }
  refine ⟨U, fun y hy => ?_, hUdef ▸ isOpen_extChartAt_preimage' x Metric.isOpen_ball,
    ⟨mem_extChartAt_source x, Metric.mem_ball_self hr⟩, ψ.toHomotopyEquiv.simplyConnectedSpace⟩
  have := (hS' _ (hmem y hy)).2
  rwa [e.left_inv hy.1] at this

/-- A manifold, possibly with boundary or corners, is locally path connected. -/
theorem locallyPathConnectedSpace_of_modelWithCorners {E H : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {N : Type*}
    [TopologicalSpace N] [ChartedSpace H N] : LocallyPathConnectedSpace N :=
  ⟨fun x => Filter.hasBasis_self.2 fun O hO =>
    let ⟨U, hUO, hU, hx, hsc⟩ := exists_isOpen_isSimplyConnected_subset J x O hO
    ⟨U, hU.mem_nhds hx, hsc.isPathConnected, hUO⟩⟩

/-- The fundamental group of a compact connected manifold, possibly with boundary or corners, is
finitely generated. -/
theorem fundamentalGroup_fg {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) [ChartedSpace H M] [T2Space M]
    [CompactSpace M] : Group.FG (FundamentalGroup M x₀) :=
  fundamentalGroup_fg_of_compactSpace (exists_isOpen_isSimplyConnected_subset J)

/-- Classes of paths in a clopen part are those of the whole space between its points. -/
theorem bijective_quotient_map_of_isClopen_range {U M : Type*} [TopologicalSpace U]
    [TopologicalSpace M] {j : C(U, M)} (hj : Topology.IsEmbedding j) (hr : IsClopen (range j))
      (x y : U) :
    Function.Bijective fun γ : Path.Homotopic.Quotient x y => γ.map j := by
  have hin : ∀ {Z : Type} [TopologicalSpace Z] [PreconnectedSpace Z] (F : C(Z, M)) {z₀ : Z}
      {u : U}, F z₀ = j u → ∀ z, F z ∈ range j := fun {Z} _ _ F z₀ u h z =>
    (isPreconnected_range F.continuous).subset_isClopen hr
      ⟨_, mem_range_self z₀, h ▸ mem_range_self u⟩ (mem_range_self z)
  constructor
  · intro γ δ h
    induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    induction δ using Path.Homotopic.Quotient.ind with | mk c => ?_
    obtain ⟨F⟩ := Path.Homotopic.Quotient.eq.1 h
    choose G hG using hin F.toContinuousMap (z₀ := (0, 0)) (u := x)
      ((F.apply_zero 0).trans (by simp))
    have hGc : Continuous G := hj.isInducing.continuous_iff.2
      ((funext hG : j ∘ G = F) ▸ F.continuous)
    refine Path.Homotopic.Quotient.eq.2 ⟨
      { toFun := G
        continuous_toFun := hGc
        map_zero_left := fun t => hj.injective ((hG _).trans (F.apply_zero t))
        map_one_left := fun t => hj.injective ((hG _).trans (F.apply_one t))
        prop' := fun s t ht => hj.injective ((hG _).trans ((F.prop s t ht))) }⟩
  · intro γ
    induction γ using Path.Homotopic.Quotient.ind with | mk a => ?_
    choose G hG using hin a.toContinuousMap (z₀ := (0 : I)) (u := x) a.source
    have hGc : Continuous G := hj.isInducing.continuous_iff.2
      ((funext hG : j ∘ G = a) ▸ a.continuous)
    exact ⟨.mk ⟨⟨G, hGc⟩, hj.injective ((hG _).trans a.source),
      hj.injective ((hG _).trans a.target)⟩,
      congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hG))⟩

/-- The fundamental group of a clopen piece is that of the whole space at a point of the piece. -/
theorem exists_fundamentalGroup_mulEquiv_of_isClopen {M : Type*} [TopologicalSpace M]
    {U : Set M} (hU : IsClopen U) (x : U) :
    Nonempty (FundamentalGroup U x ≃* FundamentalGroup M x) :=
  ⟨MulEquiv.ofBijective
    (FundamentalGroup.map (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M)) x)
    (bijective_quotient_map_of_isClopen_range
      (j := (⟨Subtype.val, continuous_subtype_val⟩ : C(U, M))) Topology.IsEmbedding.subtypeVal
      ((Subtype.range_coe (s := U)).symm ▸ hU) x x)⟩

/-- The fundamental group of a compact manifold, connected or not, is finitely generated at every
base point. -/
theorem fundamentalGroup_fg_of_isCompact {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (J : ModelWithCorners ℝ E H) {N : Type*} [TopologicalSpace N]
    [ChartedSpace H N] [T2Space N] [CompactSpace N] (x : N) :
    Group.FG (FundamentalGroup N x) := by
  have : LocallyPathConnectedSpace N := locallyPathConnectedSpace_of_modelWithCorners J
  have hC : IsClopen (connectedComponent x) :=
    ⟨isClosed_connectedComponent, isOpen_connectedComponent⟩
  let U : TopologicalSpace.Opens N := ⟨connectedComponent x, hC.isOpen⟩
  have : ConnectedSpace U := isConnected_iff_connectedSpace.1 isConnected_connectedComponent
  have : CompactSpace U := isCompact_iff_compactSpace.1 hC.isClosed.isCompact
  have : LocallyPathConnectedSpace U := locallyPathConnectedSpace_of_modelWithCorners J
  have : PathConnectedSpace U := pathConnectedSpace_iff_connectedSpace.2 inferInstance
  let x₁ : U := ⟨x, mem_connectedComponent⟩
  have : Group.FG (FundamentalGroup U x₁) := fundamentalGroup_fg J
  obtain ⟨e⟩ := exists_fundamentalGroup_mulEquiv_of_isClopen (U := (U : Set N)) hC x₁
  exact Group.fg_of_surjective (f := e.toMonoidHom) e.surjective

end Canon
