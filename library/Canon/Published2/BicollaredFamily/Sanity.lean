import Canon.Lemmas.Manifold3.Moebius
import Canon.Published2.BicollaredFamily
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Tests for families of bicollared walls

The parallel slices `{k} × E` of `ℝ × E`, one for each integer `k`, form a family of walls. The
points `1, 1/2, 1/3, …` of the line do not, for they accumulate, and neither does the Möbius band
in the open solid torus, which has one side only. The walls of a family are the components of
their union, which is closed, and every wall has a neighbourhood that misses all the others.
-/

namespace Published2.BicollaredFamilyTests

open BicollaredFamily Function Set Topology

variable {X Y ι κ : Type*} [TopologicalSpace X] [TopologicalSpace Y] {W : ι → Set X}

/-- The slices of `ℝ × E` over the integers, for a connected space `E`. -/
theorem isBicollaredFamily_slices (E : Type*) [TopologicalSpace E] [ConnectedSpace E] :
    IsBicollaredFamily fun k : ℤ => {p : ℝ × E | p.1 = k} where
  locallyFinite p := by
    refine ⟨{q | dist q.1 p.1 < 1}, (isOpen_lt (by fun_prop) (by fun_prop)).mem_nhds (by simp), ?_⟩
    refine (finite_Icc (⌊p.1⌋ - 1) (⌈p.1⌉ + 1)).subset ?_
    rintro k ⟨q, hq, hd⟩
    change dist q.1 p.1 < 1 at hd
    rw [(hq : q.1 = k), Real.dist_eq, abs_lt] at hd
    constructor
    · have := Int.floor_le p.1
      have h : ((⌊p.1⌋ : ℤ) : ℝ) - 1 < k := by linarith
      exact_mod_cast h.le
    · have := Int.le_ceil p.1
      have h : (k : ℝ) < ((⌈p.1⌉ : ℤ) : ℝ) + 1 := by linarith
      exact_mod_cast h.le
  pairwise_disjoint k l hkl := disjoint_left.2 fun p hk hl =>
    hkl (Int.cast_injective (α := ℝ) (hk.symm.trans hl))
  isConnected k := by
    convert isConnected_range (Continuous.prodMk_right (Y := E) (k : ℝ)) using 1
    ext p
    exact ⟨fun h => ⟨p.2, Prod.ext h.symm rfl⟩, fun ⟨y, hy⟩ => hy ▸ rfl⟩
  isTwoSided k := by
    refine ⟨(isClosed_eq continuous_fst continuous_const).isClosedEmbedding_subtypeVal, ⟨{
      toFun := ⟨fun q => (k + q.2, q.1.1.2), by fun_prop⟩
      isOpenEmbedding := ?_
      zero p := Prod.ext ((add_zero _).trans (Eq.symm p.2)) rfl }⟩⟩
    let e : {p : ℝ × E | p.1 = k} × ℝ ≃ₜ ℝ × E :=
      { toFun q := (k + q.2, q.1.1.2)
        invFun p := (⟨(k, p.2), rfl⟩, p.1 - k)
        left_inv q := Prod.ext (Subtype.ext (Prod.ext (Eq.symm q.1.2) rfl)) (by simp)
        right_inv p := by simp
        continuous_toFun := by fun_prop
        continuous_invFun := by fun_prop }
    exact e.isOpenEmbedding

/-- The points `1 / (k + 1)` of the line are no family of walls: they accumulate at the origin. -/
theorem not_isBicollaredFamily_points :
    ¬ IsBicollaredFamily fun k : ℕ => ({1 / ((k : ℝ) + 1)} : Set ℝ) := by
  intro h
  obtain ⟨U, hU, hf⟩ := h.locallyFinite 0
  obtain ⟨N, hN⟩ := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_mem hU
    |>.exists_forall_of_atTop
  refine Infinite.mono (fun k hk => ?_) (Ici_infinite N) hf
  exact ⟨_, rfl, hN k hk⟩

/-- The Möbius band in the open solid torus is no wall: it has no bicollar. -/
theorem not_isBicollaredFamily_moebiusBand :
    ¬ IsBicollaredFamily fun _ : Unit => Manifold3.moebiusBand := by
  intro h
  obtain ⟨c⟩ := (h.isTwoSided ()).2
  refine Manifold3.moebiusBand_not_bicollared ⟨fun p => c.toFun (p.1, p.2),
    c.isOpenEmbedding.isEmbedding.comp (IsEmbedding.id.prodMap IsEmbedding.subtypeVal),
    fun x t ht => ?_⟩
  exact (congrArg (fun r => c.toFun (x, r)) ht).trans (c.zero x)

/-- The union of the walls is closed. -/
theorem isClosed_iUnion (h : IsBicollaredFamily W) : IsClosed (⋃ i, W i) :=
  h.locallyFinite.isClosed_iUnion fun i => by
    simpa using (h.isTwoSided i).1.isClosed_range

/-- Every wall has an open neighbourhood that misses all the other walls. -/
theorem exists_isOpen_disjoint (h : IsBicollaredFamily W) (i : ι) :
    ∃ U, IsOpen U ∧ W i ⊆ U ∧ ∀ j, j ≠ i → Disjoint U (W j) := by
  have hc : IsClosed (⋃ j : {j // j ≠ i}, W j) :=
    (h.locallyFinite.comp_injective Subtype.val_injective).isClosed_iUnion fun j => by
      simpa using (h.isTwoSided j).1.isClosed_range
  refine ⟨_, hc.isOpen_compl, fun x hx hx' => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj⟩ := mem_iUnion.1 hx'
    exact disjoint_left.1 (h.pairwise_disjoint j.2) hj hx
  · exact disjoint_left.2 fun x hx hx' => hx (mem_iUnion.2 ⟨⟨j, hj⟩, hx'⟩)

/-- The walls are the connected components of their union. -/
theorem connectedComponentIn_iUnion (h : IsBicollaredFamily W) {i : ι} {x : X} (hx : x ∈ W i) :
    connectedComponentIn (⋃ j, W j) x = W i := by
  refine Subset.antisymm ?_ ((h.isConnected i).isPreconnected.subset_connectedComponentIn hx
    (subset_iUnion W i))
  obtain ⟨U, hU, hiU, hUj⟩ := exists_isOpen_disjoint h i
  have hi : IsClosed (W i) := by simpa using (h.isTwoSided i).1.isClosed_range
  have hx' : x ∈ ⋃ j, W j := mem_iUnion.2 ⟨i, hx⟩
  intro y hy
  by_contra hyi
  obtain ⟨z, hz, hzU, hzi⟩ := isPreconnected_connectedComponentIn U (W i)ᶜ hU hi.isOpen_compl
    (fun z _ => (em (z ∈ W i)).imp_left fun hz => hiU hz)
    ⟨x, mem_connectedComponentIn hx', hiU hx⟩ ⟨y, hy, hyi⟩
  obtain ⟨j, hj⟩ := mem_iUnion.1 (connectedComponentIn_subset _ _ hz)
  rcases eq_or_ne j i with rfl | hji
  · exact hzi hj
  · exact disjoint_left.1 (hUj j hji) hzU hj

end Published2.BicollaredFamilyTests
