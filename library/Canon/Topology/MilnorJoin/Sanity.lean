import Canon.Topology.MilnorJoin
import Canon.Topology.UniversalPrincipalBundle
import Canon.Lemmas.MilnorJoin.Cohomology
import Canon.Lemmas.MilnorJoin.HigherHomotopy
import Canon.Lemmas.MilnorJoin.HomotopyGroup
import Canon.Lemmas.MilnorJoin.Principal
import Canon.Lemmas.Topology.NumerableBundle
import Canon.Models.CircleOneType
import Canon.Lemmas.Topology.CountablePartition
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Homotopy.Lifting

/-!
# Tests for Milnor's universal bundle

Values of the vertices and of the action, freeness, the orbit space, functoriality,
contractibility, the topology that the join carries as a space, the local charts that make
`E G → B G` locally trivial, and a locally finite partition of unity subordinate to them.
`E G → B G` is a universal principal bundle; `B G` is contractible for the trivial group, an
Eilenberg–MacLane space `K(G, 1)` for a discrete group, and has infinite `π₂` for the circle.
-/

namespace MilnorJoinSanity

open Function Set Topology MilnorJoin

section Values

variable {G : Type*}

/-- The vertex `1 · g` has weight one at the coordinate `0`. -/
theorem vertex_weight_zero [One G] (g : G) : (vertex g).weight 0 = 1 := by
  simp [vertex]

/-- The vertex `1 · g` has weight zero at the other coordinates. -/
theorem vertex_weight_succ [One G] (g : G) (k : ℕ) : (vertex g).weight (k + 1) = 0 := by
  simp [vertex]

/-- The vertex `1 · g` has the group coordinate `g` at the coordinate `0`. -/
theorem vertex_coord_zero [One G] (g : G) : (vertex g).coord 0 = g := by
  simp [vertex]

/-- The group coordinates of a vertex are normalised to `1` off the coordinate `0`. -/
theorem vertex_coord_succ [One G] (g : G) (k : ℕ) : (vertex g).coord (k + 1) = 1 := by
  simp [vertex]

/-- The vertices of different group elements are different points. -/
theorem vertex_injective [One G] : Injective (vertex : G → Point G) := fun g h hgh => by
  have := congrArg (fun x : Point G => x.coord 0) hgh
  simpa [vertex] using this

/-- The join of the group `{±1}` has more than one point. -/
theorem vertex_one_ne_vertex_neg_one : vertex (1 : ℤˣ) ≠ vertex (-1) := fun h =>
  absurd (vertex_injective h) (by decide)

/-- The group acts on vertices by left translation: `g • (1 · h) = 1 · (g h)`. -/
theorem smul_vertex [Group G] (g h : G) : g • vertex h = vertex (g * h) := by
  ext i
  · rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · rw [smul_coord_of_ne (by simp [vertex])]
      simp [vertex]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      rw [smul_coord, if_pos (vertex_weight_succ h k), vertex_coord_succ]

/-- The action translates on the left and not on the right: in the symmetric group on three
letters, `g • (1 · h)` is the vertex of `g h`, which differs from the vertex of `h g`. -/
theorem smul_vertex_ne :
    (Equiv.swap (0 : Fin 3) 1) • vertex (Equiv.swap (1 : Fin 3) 2) ≠
      vertex (Equiv.swap (1 : Fin 3) 2 * Equiv.swap (0 : Fin 3) 1) := by
  rw [smul_vertex]
  exact fun h => absurd (vertex_injective h) (by decide)

/-- The weights of a point are at most one. -/
theorem weight_le_one [One G] (x : Point G) (i : ℕ) : x.weight i ≤ 1 := by
  obtain ⟨N, hN⟩ := exists_bound x
  by_cases hi : i < N
  · rw [← sum_range_weight x hN]
    exact Finset.single_le_sum (fun j _ => x.weight_nonneg j) (Finset.mem_range.2 hi)
  · rw [hN i (not_lt.1 hi)]
    exact zero_le_one

/-- No point of the join has all its weights equal to zero: the weights `0, 0, …` do not occur. -/
theorem not_forall_weight_eq_zero [Group G] (x : Point G) : ¬ ∀ i, x.weight i = 0 :=
  fun h => (exists_weight_ne_zero x).elim fun i hi => hi (h i)

/-- The weights of a point sum to one, so that the weights `1, 1, 0, 0, …` do not occur. -/
theorem not_weight_one_one [One G] (x : Point G) : ¬ (x.weight 0 = 1 ∧ x.weight 1 = 1) := by
  rintro ⟨h0, h1⟩
  obtain ⟨N, hN⟩ := exists_bound x
  have hN2 : 2 ≤ N := by
    by_contra h
    have := hN 1 (by omega)
    rw [h1] at this
    exact one_ne_zero this
  have hsum := sum_range_weight x hN
  have hle : x.weight 0 + x.weight 1 ≤ ∑ i ∈ Finset.range N, x.weight i := by
    have h2 : ∑ i ∈ Finset.range 2, x.weight i ≤ ∑ i ∈ Finset.range N, x.weight i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN2)
        fun j _ _ => x.weight_nonneg j
    simpa [Finset.sum_range_succ] using h2
  rw [hsum, h0, h1] at hle
  norm_num at hle

/-- The group coordinate `gᵢ` is disregarded where `tᵢ = 0`: points with the same weights are
equal when their group coordinates agree wherever the weight does not vanish. -/
theorem eq_of_weight_eq_of_coord_eq [One G] {x y : Point G} (hw : x.weight = y.weight)
    (hc : ∀ i, x.weight i ≠ 0 → x.coord i = y.coord i) : x = y := by
  refine Point.ext hw (funext fun i => ?_)
  by_cases h : x.weight i = 0
  · rw [x.coord_eq_one i h, y.coord_eq_one i (hw ▸ h)]
  · exact hc i h

end Values

section Properties

variable {G : Type*} [Group G]

/-- The action of the group on its join is free. -/
theorem free (g : G) (x : Point G) (h : g • x = x) : g = 1 :=
  eq_one_of_smul_eq h

variable [TopologicalSpace G]

/-- Two points of the join have the same image in `B G` exactly when they lie in one orbit. -/
theorem proj_eq_proj_iff (x y : Point G) : proj G x = proj G y ↔ ∃ g : G, g • y = x := by
  constructor
  · intro h
    exact MulAction.orbitRel_apply.1 (Quotient.exact h)
  · rintro ⟨g, rfl⟩
    exact Quotient.sound (MulAction.orbitRel_apply.2 ⟨g, rfl⟩)

/-- Every point of `B G` is the image of a point of `E G`. -/
theorem surjective_proj : Surjective (proj G) :=
  Quotient.mk_surjective

/-- All vertices of the join lie over one point of `B G`. -/
theorem proj_vertex (g : G) : proj G (vertex g) = proj G (vertex 1) :=
  (proj_eq_proj_iff _ _).2 ⟨g, by rw [smul_vertex, mul_one]⟩

/-- The map of joins induced by a homomorphism takes vertices to vertices. -/
theorem mapFun_vertex {H : Type*} [Group H] (φ : G →* H) (g : G) :
    mapFun φ (vertex g) = vertex (φ g) := by
  ext i
  · rfl
  · rcases Nat.eq_zero_or_pos i with rfl | hi
    · simp [vertex]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      simp [vertex]

/-- The map of joins induced by a homomorphism `φ` is equivariant along `φ`. -/
theorem mapFun_equivariant {H : Type*} [Group H] (φ : G →* H) (g : G) (x : Point G) :
    mapFun φ (g • x) = φ g • mapFun φ x :=
  mapFun_smul φ g x

/-- The points of the space `MilnorJoin G` are the normalised formal convex combinations. -/
theorem coe_milnorJoin : (MilnorJoin G : Type _) = Point G :=
  rfl

/-- The topology of the join is determined by its maps from other spaces: a map into the join is
continuous exactly when its weights are continuous and each of its group coordinates is
continuous where the corresponding weight does not vanish. -/
theorem continuous_iff_weight_coord {Y : Type*} [TopologicalSpace Y] {f : Y → MilnorJoin G} :
    Continuous f ↔ ∀ i, Continuous (fun y => (f y).weight i) ∧
      ContinuousOn (fun y => (f y).coord i) {y | (f y).weight i ≠ 0} :=
  continuous_iff

/-- The join of a group with a topology is contractible. -/
theorem contractible : ContractibleSpace (MilnorJoin G) :=
  inferInstance

/-- The topology that the space `MilnorJoin G` carries as an object of the category of
topological spaces is Milnor's: for this topology a map into the join is continuous exactly when
its weights are continuous and each of its group coordinates is continuous where the
corresponding weight does not vanish. -/
theorem continuous_str_iff {Y : Type*} [TopologicalSpace Y] {f : Y → MilnorJoin G} :
    @Continuous Y (MilnorJoin G) _ (MilnorJoin G).str f ↔
      ∀ i, Continuous (fun y => (f y).weight i) ∧
        ContinuousOn (fun y => (f y).coord i) {y | (f y).weight i ≠ 0} :=
  continuous_iff

/-- The space `MilnorJoin G`, with the topology that it carries as an object of the category of
topological spaces, is contractible. -/
theorem contractibleSpace_str : @ContractibleSpace (MilnorJoin G) (MilnorJoin G).str :=
  inferInstanceAs (ContractibleSpace (Point G))

/-- The join of a Hausdorff group is Hausdorff. -/
theorem t2Space_str [T2Space G] : @T2Space (MilnorJoin G) (MilnorJoin G).str := by
  refine ⟨fun x y hxy => ?_⟩
  by_cases hw : x.weight = y.weight
  · obtain ⟨i, hi, hc⟩ : ∃ i, x.weight i ≠ 0 ∧ x.coord i ≠ y.coord i := by
      by_contra! h
      exact hxy (eq_of_weight_eq_of_coord_eq hw h)
    obtain ⟨U, V, hU, hV, hxU, hyV, hUV⟩ := t2_separation hc
    exact ⟨_, _, isOpen_coord_mem i hU, isOpen_coord_mem i hV, ⟨hi, hxU⟩, ⟨hw ▸ hi, hyV⟩,
      disjoint_left.2 fun z hz hz' => disjoint_left.1 hUV hz.2 hz'.2⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.1 hw
    exact separated_by_continuous (continuous_weight i) hi

/-- The group, included as the vertices `1 · g` of its join, carries the subspace topology: the
topology of the join restricts on each copy of `G` to the topology of `G`. -/
theorem isInducing_vertex :
    @Topology.IsInducing G (MilnorJoin G) _ (MilnorJoin G).str vertex := by
  refine ⟨le_antisymm ?_ ?_⟩
  · refine continuous_iff_le_induced.1 (continuous_iff.2 fun i => ⟨continuous_const, ?_⟩)
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · refine continuous_id.continuousOn.congr fun g _ => ?_
      simp [vertex]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
      refine (continuousOn_const (c := (1 : G))).congr fun g _ => ?_
      exact vertex_coord_succ g k
  · intro U hU
    refine isOpen_induced_iff.2 ⟨{x : Point G | x.weight 0 ≠ 0 ∧ x.coord 0 ∈ U},
      isOpen_coord_mem 0 hU, ?_⟩
    ext g
    simp [vertex]

/-- The action of a topological group on its join is continuous. -/
theorem continuousSMul [IsTopologicalGroup G] : ContinuousSMul G (MilnorJoin G) :=
  inferInstance

/-- The inclusion of the group as the vertices of its join is continuous. -/
theorem continuous_vertex : Continuous (vertex : G → MilnorJoin G) := by
  refine continuous_iff.2 fun i => ⟨continuous_const, ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · refine continuous_id.continuousOn.congr fun g _ => ?_
    simp [vertex]
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    refine (continuousOn_const (c := (1 : G))).congr fun g _ => ?_
    exact vertex_coord_succ g k

/-- The bundle `E G → B G` is locally trivial: every point of the join lies in an open invariant
set that carries a continuous map to `G`, equivariant for the left translations. Such a map `c`
trivialises the projection by `x ↦ (proj x, c x)`. -/
theorem exists_equivariant_chart (x : MilnorJoin G) :
    ∃ U : Set (MilnorJoin G), IsOpen U ∧ x ∈ U ∧ (∀ g : G, ∀ y ∈ U, g • y ∈ U) ∧
      ∃ c : MilnorJoin G → G, ContinuousOn c U ∧ ∀ g : G, ∀ y ∈ U, c (g • y) = g * c y := by
  obtain ⟨i, hi⟩ := exists_weight_ne_zero x
  exact ⟨{y | y.weight i ≠ 0}, isOpen_weight_ne_zero i, hi, fun g y hy => hy,
    fun y => y.coord i, continuousOn_coord i, fun g y hy => smul_coord_of_ne hy g⟩

/-- Milnor's bundle is numerable: the base `B G` has a locally finite partition of unity
subordinate to its cover by the images of the open invariant sets `tᵢ ≠ 0`, over which the
bundle is trivial. The weights `tᵢ` themselves are a partition of unity on the base that need
not be locally finite. -/
theorem exists_partitionOfUnity_isSubordinate :
    ∃ ρ : PartitionOfUnity ℕ (Base G) univ,
      ρ.IsSubordinate fun i => proj G '' {x : MilnorJoin G | x.weight i ≠ 0} := by
  let t : ℕ → Base G → ℝ := fun i =>
    Quotient.lift (fun x : Point G => x.weight i) (by rintro x y ⟨g, rfl⟩; rfl)
  have ht : ∀ i, Continuous (t i) := fun i => (continuous_weight i).quotient_lift _
  obtain ⟨ρ, hρ⟩ := CountablePartition.exists_partitionOfUnity_isSubordinate (t := t) ht
    (fun i b => Quotient.inductionOn b fun x => x.weight_nonneg i)
    (fun b => Quotient.inductionOn b fun x => x.finite_support)
    (fun b => Quotient.inductionOn b fun x => x.sum_weight)
  refine ⟨ρ, fun i => (hρ i).trans ?_⟩
  intro b
  induction b using Quotient.inductionOn with
  | _ x => exact fun hb => ⟨x, hb, rfl⟩

/-- The projection `E G → B G` is continuous and open. -/
theorem continuous_isOpenMap_proj [IsTopologicalGroup G] :
    Continuous (proj G) ∧ IsOpenMap (proj G) :=
  ⟨continuous_quotient_mk', isOpenMap_quotient_mk'_mul⟩

/-- The space `B G` is the open quotient of the space `E G` by the projection, for the topologies
that the two carry as objects of the category of topological spaces. -/
theorem isOpenQuotientMap_proj_base [IsTopologicalGroup G] :
    @IsOpenQuotientMap (MilnorJoin G) (Base G) (MilnorJoin G).str (Base G).str
      (proj G) :=
  ⟨surjective_proj, continuous_isOpenMap_proj.1, continuous_isOpenMap_proj.2⟩

/-- The fundamental group of the space `B G` of a discrete group is `G`: the projection from the
contractible join is a covering map with group `G`. For `G = {±1}` this is `π₁ (B ℤ/2) = ℤ/2`. -/
theorem nonempty_mulEquiv_fundamentalGroup_base [DiscreteTopology G] (b : Base G) :
    Nonempty (FundamentalGroup (Base G) b ≃* G) := by
  have hp : IsQuotientCoveringMap (proj G) G :=
    { toIsQuotientMap := isQuotientMap_quotient_mk'
      continuous_const_smul := fun g => continuous_const_smul g
      apply_eq_iff_mem_orbit := fun {_ _} =>
        (proj_eq_proj_iff _ _).trans MulAction.mem_orbit_iff.symm
      disjoint := fun e => by
        obtain ⟨i, hi⟩ := exists_weight_ne_zero e
        refine ⟨{x | x.weight i ≠ 0 ∧ x.coord i ∈ ({e.coord i} : Set G)},
          (isOpen_coord_mem i (isOpen_discrete _)).mem_nhds ⟨hi, rfl⟩, fun g hg => ?_⟩
        obtain ⟨_, ⟨x, hx, rfl⟩, hgx⟩ := hg
        have h1 : (g • x).coord i = g * x.coord i := smul_coord_of_ne hx.1 g
        have h2 : (g • x).coord i = e.coord i := hgx.2
        have h3 : x.coord i = e.coord i := hx.2
        rw [h1, h3] at h2
        exact mul_eq_right.1 h2 }
  obtain ⟨e, he⟩ := surjective_proj b
  exact ⟨(hp.fundamentalGroupEquiv ⟨e, he⟩).trans (MulEquiv.inv' G).symm⟩

end Properties

section Classifying

universe u

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- The bundle `E G → B G` of a topological group is a universal principal bundle: a numerable
principal bundle with contractible total space, so `B G` is a classifying space of `G`. -/
theorem isUniversalPrincipalBundle_proj [IsTopologicalGroup G] :
    IsUniversalPrincipalBundle G (proj G) := by
  obtain ⟨ρ, e, he⟩ := MilnorJoin.exists_partitionOfUnity_trivialization (G := G)
  exact ⟨⟨_, ρ, e, he⟩, fun g x => MilnorJoin.eq_one_of_smul_eq,
    fun x y => MilnorJoin.proj_eq_proj_iff.trans
      ⟨fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩,
        fun ⟨g, hg⟩ => ⟨g⁻¹, by rw [← hg, inv_smul_smul]⟩⟩,
    MilnorJoin.isPrincipalBundle_proj.isOpenQuotientMap.isQuotientMap, inferInstance⟩

/-- Every point of `B G` lies in the base set of a local trivialisation with fibre `G`. -/
theorem exists_trivialization_base [IsTopologicalGroup G] (b : Base G) :
    ∃ e : Bundle.Trivialization G (proj G), b ∈ e.baseSet :=
  MilnorJoin.exists_trivialization b

/-- For a trivial group `B G` is contractible. -/
theorem contractibleSpace_base_of_subsingleton [Subsingleton G] : ContractibleSpace (Base G) :=
  MilnorJoin.contractibleSpace_base G

/-- For a discrete group `B G` has no homotopy above degree one, so it is `K(G, 1)`. -/
theorem subsingleton_homotopyGroup_base_of_discrete [DiscreteTopology G] (N : Type*) [Fintype N]
    [Nontrivial N] (b : Base G) : Subsingleton (HomotopyGroup N (Base G) b) :=
  MilnorJoin.subsingleton_homotopyGroup_base G N b

/-- The second homotopy group of `B S¹` is infinite: the topology of the group counts, and
`B S¹` is not the classifying space of the circle as a discrete group. -/
theorem infinite_pi_two_base_circle (x : Base Circle) : Infinite (π_ 2 (Base Circle) x) :=
  have := CircleOneType.infinite_pi_one_circle
  MilnorJoin.infinite_homotopyGroup_succ_base 1 x

end Classifying

end MilnorJoinSanity
