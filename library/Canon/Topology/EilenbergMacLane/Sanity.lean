/-
Sanity checks for Eilenberg–MacLane spaces of type `K(G, 1)`.
-/
import Canon.Topology.EilenbergMacLane
import Canon.Topology.UniversalCover
import Canon.Lemmas.Covering.SimplyConnectedCover
import Canon.Lemmas.HomotopyGroup.Basic
import Canon.Lemmas.HomotopyGroup.Sphere
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.FundamentalGroup.Circle
import Canon.Lemmas.FundamentalGroup.Product
import Canon.Lemmas.Supplements.SecondHomotopyGroupOnly
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Sanity checks for `IsEilenbergMacLaneOneB`

Examples: the circle is a `K(ℤ, 1)`, the torus is a `K(ℤ × ℤ, 1)`, a real topological vector
space is a `K(1, 1)`.  Properties: in a path-connected space the conditions only need to be
checked at one base point, the group is determined up to isomorphism, the notion is
invariant under homeomorphisms and under isomorphisms of the group, products of such spaces
are such spaces, and a path-connected space is a `K(G, 1)` exactly when its universal covering
space has trivial homotopy groups.  Non-examples: a discrete space with two points, the circle
for the trivial group, the spheres of dimension at least two and a space with no homotopy group but
the second for every group.
-/

namespace IsEilenbergMacLaneOneB

open scoped Topology

variable {G H : Type*} [Group G] [Group H] {X Y : Type*} [TopologicalSpace X]
  [TopologicalSpace Y]

/-! ### Immediate consequences of the definition -/

/-- An Eilenberg–MacLane space is path-connected. -/
theorem pathConnectedSpace (h : IsEilenbergMacLaneOneB G X) : PathConnectedSpace X :=
  h.1

/-- The fundamental group of a `K(G, 1)` is isomorphic to `G` at every base point. -/
theorem nonempty_mulEquiv_fundamentalGroup (h : IsEilenbergMacLaneOneB G X) (x : X) :
    Nonempty (FundamentalGroup X x ≃* G) :=
  (h.2 x).1

/-- The second homotopy group of a `K(G, 1)` is trivial. -/
theorem subsingleton_pi_two (h : IsEilenbergMacLaneOneB G X) (x : X) :
    Subsingleton (π_ 2 X x) :=
  (h.2 x).2 2 le_rfl

/-- In a path-connected space the conditions only need to be checked at one base point. -/
theorem of_basePoint [PathConnectedSpace X] (x₀ : X) (e : FundamentalGroup X x₀ ≃* G)
    (h : ∀ n ≥ 2, Subsingleton (π_ n X x₀)) : IsEilenbergMacLaneOneB G X := by
  refine ⟨inferInstance, fun x =>
    ⟨⟨(FundamentalGroup.fundamentalGroupMulEquivOfPathConnected x x₀).trans e⟩, fun n hn => ?_⟩⟩
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact HomotopyGroup.subsingleton_of_joined (PathConnectedSpace.joined x₀ x) (h n hn)

/-- A path-connected space is a `K(G, 1)` exactly when, at one base point, its fundamental group
is isomorphic to `G` and its homotopy groups of dimension at least two are trivial. -/
theorem iff_basePoint [PathConnectedSpace X] (x₀ : X) :
    IsEilenbergMacLaneOneB G X ↔
      Nonempty (FundamentalGroup X x₀ ≃* G) ∧ ∀ n ≥ 2, Subsingleton (π_ n X x₀) :=
  ⟨fun h => h.2 x₀, fun ⟨⟨e⟩, h⟩ => of_basePoint x₀ e h⟩

/-! ### The group is determined up to isomorphism -/

/-- A `K(G, 1)` is a `K(H, 1)` for every group `H` isomorphic to `G`. -/
theorem congr_mulEquiv (h : IsEilenbergMacLaneOneB G X) (e : G ≃* H) :
    IsEilenbergMacLaneOneB H X :=
  ⟨h.1, fun x => ⟨(h.2 x).1.map fun f => f.trans e, (h.2 x).2⟩⟩

/-- If a space is both a `K(G, 1)` and a `K(H, 1)` then `G` and `H` are isomorphic. -/
theorem nonempty_mulEquiv (h : IsEilenbergMacLaneOneB G X) (h' : IsEilenbergMacLaneOneB H X) :
    Nonempty (G ≃* H) := by
  have := h.1
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  obtain ⟨e⟩ := (h.2 x).1
  obtain ⟨e'⟩ := (h'.2 x).1
  exact ⟨e.symm.trans e'⟩

/-! ### Invariance under homeomorphisms, products -/

/-- A space homeomorphic to a `K(G, 1)` is a `K(G, 1)`. -/
theorem of_homeomorph (h : IsEilenbergMacLaneOneB G X) (e : X ≃ₜ Y) :
    IsEilenbergMacLaneOneB G Y := by
  have := h.1
  have hY : PathConnectedSpace Y := e.surjective.pathConnectedSpace e.continuous
  refine ⟨hY, fun y => ⟨?_, fun n hn => ?_⟩⟩
  · obtain ⟨f⟩ := (h.2 (e.symm y)).1
    have hb := FundamentalGroup.map_homeomorph_bijective e.symm y
    exact ⟨(MulEquiv.ofBijective (FundamentalGroup.map (e.symm : C(Y, X)) y) hb).trans f⟩
  · have := HomotopyGroup.subsingleton_of_homeomorph e ((h.2 (e.symm y)).2 n hn)
    rwa [e.apply_symm_apply] at this

/-- The product of a `K(G, 1)` and a `K(H, 1)` is a `K(G × H, 1)`. -/
theorem prod (h : IsEilenbergMacLaneOneB G X) (h' : IsEilenbergMacLaneOneB H Y) :
    IsEilenbergMacLaneOneB (G × H) (X × Y) := by
  have := h.1
  have := h'.1
  refine ⟨inferInstance, fun z => ⟨?_, fun n hn => ?_⟩⟩
  · obtain ⟨f⟩ := (h.2 z.1).1
    obtain ⟨f'⟩ := (h'.2 z.2).1
    exact ⟨(FundamentalGroup.prodMulEquiv z.1 z.2).trans (f.prodCongr f')⟩
  · exact HomotopyGroup.subsingleton_prod ((h.2 z.1).2 n hn) ((h'.2 z.2).2 n hn)

/-! ### Universal coverings -/

/-- A path-connected space whose universal covering space has trivial higher homotopy groups is
a `K(G, 1)` for `G` its fundamental group. -/
theorem of_isUniversalCovering [PathConnectedSpace X] {E : Type*} [TopologicalSpace E]
    {p : E → X} {e₀ : E} {x₀ : X} (hp : IsUniversalCovering p e₀ x₀)
    (hE : ∀ e : E, ∀ n ≥ 2, Subsingleton (π_ n E e)) :
    IsEilenbergMacLaneOneB (FundamentalGroup X x₀) X := by
  obtain ⟨hcov, hsc, rfl⟩ := hp
  refine of_basePoint (p e₀) (MulEquiv.refl _) fun n hn => ?_
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  exact hcov.subsingleton_homotopyGroup_base e₀ (hE e₀ n hn)

/-- The total space of a universal covering of a `K(G, 1)` has trivial homotopy groups in all
positive dimensions. -/
theorem subsingleton_homotopyGroup_of_isUniversalCovering (h : IsEilenbergMacLaneOneB G X)
    {E : Type*} [TopologicalSpace E] {p : E → X} {e₀ : E} {x₀ : X}
    (hp : IsUniversalCovering p e₀ x₀) (e : E) (n : ℕ) (hn : 1 ≤ n) :
    Subsingleton (π_ n E e) := by
  obtain ⟨hcov, hsc, -⟩ := hp
  rcases hn.eq_or_lt with rfl | hn'
  · exact (HomotopyGroup.pi1EquivFundamentalGroup (X := E) (x := e)).subsingleton
  · have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn'
    exact hcov.subsingleton_homotopyGroup_of_base e ((h.2 (p e)).2 n hn')

/-! ### Examples -/

/-- A real topological vector space is a `K(G, 1)` for the trivial group `G`. -/
theorem of_module (E : Type*) [AddCommGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [Module ℝ E] [ContinuousSMul ℝ E] : IsEilenbergMacLaneOneB Unit E := by
  have : PathConnectedSpace E := inferInstance
  refine ⟨inferInstance, fun x => ⟨⟨?_⟩, fun n _ => HomotopyGroup.subsingleton_of_module x⟩⟩
  have : Subsingleton (FundamentalGroup E x) := by
    have : SimplyConnectedSpace E := inferInstance
    infer_instance
  letI : Unique (FundamentalGroup E x) := uniqueOfSubsingleton 1
  exact MulEquiv.ofUnique

/-- Euclidean space `ℝⁿ` is a `K(G, 1)` for the trivial group `G`. -/
theorem euclideanSpace (n : ℕ) : IsEilenbergMacLaneOneB Unit (EuclideanSpace ℝ (Fin n)) :=
  of_module _

/-- The circle `ℝ / ℤ p` is a `K(ℤ, 1)`: its fundamental group is infinite cyclic and its
universal covering space is the real line. -/
theorem addCircle (p : ℝ) [Fact (0 < p)] :
    IsEilenbergMacLaneOneB (Multiplicative ℤ) (AddCircle p) := by
  refine ⟨inferInstance, fun x => ⟨⟨AddCircle.fundamentalGroupEquiv p x⟩, fun n hn => ?_⟩⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨t, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact (AddCircle.isCoveringMap_coe p).subsingleton_homotopyGroup_base t
    (HomotopyGroup.subsingleton_of_module t)

/-- The unit circle in the complex plane is a `K(ℤ, 1)`. -/
theorem circle : IsEilenbergMacLaneOneB (Multiplicative ℤ) Circle := by
  refine ⟨inferInstance, fun z => ⟨⟨Circle.fundamentalGroupEquiv z⟩, fun n hn => ?_⟩⟩
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.2 hn
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  exact Circle.isCoveringMap_exp.subsingleton_homotopyGroup_base t
    (HomotopyGroup.subsingleton_of_module t)

/-- The torus is a `K(ℤ × ℤ, 1)`. -/
theorem torus :
    IsEilenbergMacLaneOneB (Multiplicative ℤ × Multiplicative ℤ) (AddCircle (1 : ℝ) ×
      AddCircle (1 : ℝ)) :=
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  (addCircle 1).prod (addCircle 1)

/-- A `K(G, 1)` whose group is trivial is simply connected. -/
theorem simplyConnectedSpace_of_subsingleton [Subsingleton G] (h : IsEilenbergMacLaneOneB G X) :
    SimplyConnectedSpace X := by
  refine simply_connected_iff_loops_nullhomotopic.2 ⟨h.1, fun x γ => ?_⟩
  obtain ⟨e⟩ := (h.2 x).1
  have hs : Subsingleton (FundamentalGroup X x) := e.toEquiv.subsingleton
  exact Quotient.exact (hs.elim (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ))
    (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk (Path.refl x))))

/-! ### Non-examples -/

/-- The circle is not a `K(G, 1)` for the trivial group `G`: its fundamental group is not
trivial. -/
theorem not_unit_addCircle (p : ℝ) [Fact (0 < p)] : ¬ IsEilenbergMacLaneOneB Unit (AddCircle p) := by
  intro h
  obtain ⟨e⟩ := h.nonempty_mulEquiv (addCircle p)
  have h1 : e.symm (Multiplicative.ofAdd 1) = e.symm (Multiplicative.ofAdd 0) :=
    Subsingleton.elim _ _
  have h2 := e.symm.injective h1
  exact one_ne_zero (Multiplicative.ofAdd.injective h2)

/-- The discrete space with two points is not a `K(G, 1)` for the trivial group `G`, although
all its homotopy groups of positive dimension are trivial: it is not path-connected. -/
theorem not_unit_bool : ¬ IsEilenbergMacLaneOneB Unit Bool := by
  intro h
  have := h.1
  have hc : ConnectedSpace Bool := inferInstance
  have h1 : (true : Bool) = false :=
    (isPreconnected_univ (α := Bool)).subsingleton (Set.mem_univ _) (Set.mem_univ _)
  exact Bool.noConfusion h1

/-- No sphere of dimension at least two is a `K(G, 1)`: the `k`-th homotopy group of the
`k`-sphere is not trivial. -/
theorem not_sphere (G : Type*) [Group G] {k : ℕ} (hk : 2 ≤ k) :
    ¬ IsEilenbergMacLaneOneB G (Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := fun h =>
  EuclideanSpace.not_subsingleton_homotopyGroup_sphere (lt_of_lt_of_le two_pos hk)
    ((h.2 _).2 k hk)

/-- The 2-sphere is simply connected but it is not a `K(G, 1)` for the trivial group `G`, nor
for any other group. -/
theorem not_sphere_two (G : Type*) [Group G] :
    ¬ IsEilenbergMacLaneOneB G (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  not_sphere G le_rfl

/-- The second homotopy group has to be trivial as well: some path-connected space has no nontrivial
homotopy group but the second, and it is not a `K(G, 1)` for any group `G`. -/
theorem exists_not_of_nontrivial_pi_two :
    ∃ (X : Type) (_ : TopologicalSpace X), PathConnectedSpace X ∧
      (∀ x : X, Subsingleton (FundamentalGroup X x) ∧ ∀ n ≥ 3, Subsingleton (π_ n X x)) ∧
        ∀ (G : Type) [Group G], ¬ IsEilenbergMacLaneOneB G X := by
  obtain ⟨X, _, hX, h⟩ := Supplements.exists_second_homotopyGroup_only
  refine ⟨X, inferInstance, hX, fun x => ⟨(h x).1, (h x).2.2⟩, fun G _ hG => ?_⟩
  obtain ⟨x⟩ := hX.nonempty
  exact not_subsingleton_iff_nontrivial.2 (h x).2.1 (hG.subsingleton_pi_two x)

end IsEilenbergMacLaneOneB
