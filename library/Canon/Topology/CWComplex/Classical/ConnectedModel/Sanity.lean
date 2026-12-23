import Canon.Topology.CWComplex.Classical.ConnectedModel

universe u

open Set Function Topology Topology.Homotopy unitInterval

namespace ConnectedModelSanity

/-- A continuous map from a cube `Iᴺ`, `N ≠ ∅`, into a discrete space that sends `∂Iᴺ` to `x` is the
constant map at `x`. -/
theorem genLoop_eq_const_of_discrete {N X : Type*} [Nonempty N] [TopologicalSpace X]
    [DiscreteTopology X] {x : X} (p : Ω^ N X x) : p = GenLoop.const := by
  obtain ⟨j⟩ := ‹Nonempty N›
  refine GenLoop.ext _ _ fun y => ?_
  have hb : (fun _ => 0 : I^N) ∈ Cube.boundary N := ⟨j, Or.inl rfl⟩
  exact (PreconnectedSpace.constant inferInstance (p : C(I^N, X)).continuous (x := y)
    (y := fun _ => 0)).trans (GenLoop.boundary p _ hb)

/-- The homotopy groups `π_N` (`N ≠ ∅`) of a discrete space are trivial. -/
theorem subsingleton_homotopyGroup_of_discrete (N : Type*) [Nonempty N] (X : Type*)
    [TopologicalSpace X] [DiscreteTopology X] (x : X) : Subsingleton (HomotopyGroup N X x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => by
    rw [genLoop_eq_const_of_discrete p, genLoop_eq_const_of_discrete q]⟩

/-- Points of a discrete space joined by a path are equal. -/
theorem eq_of_joined_of_discrete {X : Type*} [TopologicalSpace X] [DiscreteTopology X] {x y : X}
    (h : Joined x y) : x = y := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

/-- A map between trivial groups `π_(i+1)` of discrete spaces is bijective. -/
theorem bijective_of_discrete {X Y : Type u} [TopologicalSpace X] [DiscreteTopology X]
    [TopologicalSpace Y] [DiscreteTopology Y] {x : X} {y : Y} (i : ℕ)
    (φ : π_ (i + 1) X x → π_ (i + 1) Y y) : Bijective φ := by
  have := subsingleton_homotopyGroup_of_discrete (Fin (i + 1)) X x
  have := subsingleton_homotopyGroup_of_discrete (Fin (i + 1)) Y y
  exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨default, Subsingleton.elim _ _⟩⟩

/-- The relative CW structure with no cells on `(Z, D)`, `D = Z`. -/
@[instance_reducible]
def relCWComplexOfEqUniv (Z : Type u) [TopologicalSpace Z] (D : Set Z) (hD : D = univ) :
    RelCWComplex (univ : Set Z) D where
  cell _ := PEmpty
  map _ i := i.elim
  source_eq _ i := i.elim
  continuousOn _ i := i.elim
  continuousOn_symm _ i := i.elim
  pairwiseDisjoint' := by rintro ⟨_, i⟩; exact i.elim
  disjointBase' _ i := i.elim
  mapsTo _ i := i.elim
  closed' A _ h := by simpa [hD] using h.2
  isClosedBase := hD ▸ isClosed_univ
  union' := by simp [hD]

/-- The point is a CW complex (one `0`-cell, Mathlib's discrete structure). -/
instance cwSpaceUnit : CWSpace Unit := {}

/-- `Bool` is a CW complex (two `0`-cells, Mathlib's discrete structure). -/
instance cwSpaceBool : CWSpace Bool := {}

/-- The empty space is aspherical: the condition is over all basepoints, and there are none.
Catalogue: ht-def-aspherical-space-2. -/
theorem isAspherical_empty : IsAspherical Empty := fun x => x.elim

/-- The two-point discrete space is aspherical, although it is not path-connected: `πₙ = 0` for
`n ≥ 2` is asked, and `π₀` has two elements. Catalogue: ht-def-aspherical-space-2. -/
theorem isAspherical_bool : IsAspherical Bool := fun x n hn => by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  exact subsingleton_homotopyGroup_of_discrete (Fin n) Bool x

/-- The basepoint component of `(Bool, true)` is `{true}`, not all of `Bool`.
Catalogue: ht-not-basepoint-component. -/
theorem pathComponent_bool_true : pathComponent (true : Bool) = {true} := by
  ext y
  rw [mem_pathComponent_iff, mem_singleton_iff]
  exact ⟨fun h => (eq_of_joined_of_discrete h).symm, fun h => h ▸ Joined.refl _⟩

/-- The point, with its one vertex as basepoint, is a based CW complex.
Catalogue: ht-def-based-cw-complex. -/
theorem isBasedCWComplex_unit : IsBasedCWComplex Unit () :=
  ⟨⟨⟨(), trivial⟩, fun _ => Subtype.ext rfl, rfl⟩, fun _ i => PEmpty.elim i⟩

/-- `Bool` (two vertices, no higher cells) is not a based CW complex at `false`: a based CW
complex has a single vertex. Catalogue: ht-def-based-cw-complex. -/
theorem not_isBasedCWComplex_bool : ¬ IsBasedCWComplex Bool false := by
  rintro ⟨⟨i, hi, -⟩, -⟩
  have h1 := hi ⟨true, trivial⟩
  have h2 := hi ⟨false, trivial⟩
  exact Bool.noConfusion (congrArg Subtype.val (h1.trans h2.symm))

/-- For `f = id : Bool → Bool`, attaching no cells (`B = A`, `g = f`) already improves `f` in
every degree `k`. Catalogue: ht-con-attaching-cells-to-a-map-to-improve-its-effect-on-homotopy-g. -/
theorem isImprovingCellAttachment_id (k : ℕ) :
    IsImprovingCellAttachment k (ContinuousMap.id Bool) (ContinuousMap.id Bool)
      (ContinuousMap.id Bool) :=
  ⟨IsEmbedding.id, inferInstance, rfl,
    ⟨relCWComplexOfEqUniv Bool _ (range_id), fun _ _ => inferInstanceAs (IsEmpty PEmpty)⟩,
    fun _ _ x => ⟨x, Joined.refl x⟩, fun _ i _ => (bijective_of_discrete i _).2,
    fun _ _ _ _ h => h, fun _ i _ => (bijective_of_discrete i _).1⟩

/-- The point `A = B` mapped to `false ∈ Bool`, with no cells attached, is no improvement in
degree `0`: `true` lies in a path component that `g` misses.
Catalogue: ht-con-attaching-cells-to-a-map-to-improve-its-effect-on-homotopy-g. -/
theorem not_isImprovingCellAttachment_point :
    ¬ IsImprovingCellAttachment 0 (ContinuousMap.const Unit false) (ContinuousMap.id Unit)
      (ContinuousMap.const Unit false) := by
  rintro ⟨-, -, -, -, h0, -⟩
  obtain ⟨b, hb⟩ := h0 rfl () true
  exact Bool.noConfusion (eq_of_joined_of_discrete hb)

/-- `g = not` on `B = A = Bool` meets every path component of `Bool`, but it does not extend
`f = id`, so it is no cell attachment for `f`.
Catalogue: ht-con-attaching-cells-to-a-map-to-improve-its-effect-on-homotopy-g. -/
theorem not_isImprovingCellAttachment_not :
    ¬ IsImprovingCellAttachment 0 (ContinuousMap.id Bool) (ContinuousMap.id Bool)
      ⟨not, continuous_of_discreteTopology⟩ := by
  rintro ⟨-, -, h, -⟩
  exact Bool.noConfusion (congrArg (fun g : C(Bool, Bool) => g true) h)

/-- The subspace `{false} ⊆ Bool`. -/
abbrev pt : Set Bool := {false}

/-- The inclusion `{false} → Bool`. -/
def incl : C(pt, Bool) := ⟨Subtype.val, continuous_subtype_val⟩

/-- The point `{false}`, with `f` the inclusion, is a `0`-connected CW model of
`(Bool, {false})`. `f_*` is injective but not surjective on `π₀`. Catalogue:
ht-def-n-connected-cw-model. -/
theorem isNConnectedCWModel_bool_point :
    IsNConnectedCWModel 0 pt (ContinuousMap.id pt) incl :=
  ⟨IsEmbedding.id, inferInstance, ⟨relCWComplexOfEqUniv pt _ range_id⟩, ⟨false, rfl⟩,
    ⟨fun z => ⟨z, ⟨z, rfl⟩, Joined.refl z⟩, fun k hk => absurd hk (Nat.not_lt_zero k)⟩,
    fun _ => rfl, fun _ i _ => bijective_of_discrete i _,
    fun _ z z' _ => Subsingleton.elim z z' ▸ Joined.refl z,
    fun _ i h => absurd h (Nat.succ_ne_zero i)⟩

/-- The pair `(Bool, ∅)` has no `0`-connected CW model, not even the empty one: the model needs
`A ≠ ∅`. Catalogue: ht-def-n-connected-cw-model. -/
theorem not_isNConnectedCWModel_empty :
    ¬ IsNConnectedCWModel 0 (∅ : Set Bool) (ContinuousMap.id (∅ : Set Bool))
      ⟨Subtype.val, continuous_subtype_val⟩ := by
  rintro ⟨-, -, -, ⟨x, hx⟩, -⟩
  exact hx

/-- The constant map at `true` on the point `{false}` is not a CW model of `(Bool, {false})`. Its
homotopy conditions hold, but it does not restrict to the inclusion on `A`. Catalogue:
ht-def-n-connected-cw-model. -/
theorem not_isNConnectedCWModel_const :
    ¬ IsNConnectedCWModel 0 pt (ContinuousMap.id pt) (ContinuousMap.const pt true) := by
  rintro ⟨-, -, -, -, -, h, -⟩
  exact Bool.noConfusion (h ⟨false, rfl⟩)

/-- For a finite index set, the weak product is the full product.
Catalogue: ht-def-weak-product. -/
theorem weakProduct_eq_univ_of_finite {ι : Type*} [Finite ι] {Y : ι → Type*} (y : ∀ i, Y i) :
    Pi.weakProduct y = univ :=
  eq_univ_of_forall fun _ => toFinite _

/-- The constant sequence `true` is not in the weak product of countably many `(Bool, false)`: it
differs from the basepoint in infinitely many coordinates. Catalogue: ht-def-weak-product. -/
theorem const_true_not_mem_weakProduct :
    (fun _ : ℕ => true) ∉ Pi.weakProduct (fun _ : ℕ => false) := by
  change ¬ {i : ℕ | true ≠ false}.Finite
  simpa using infinite_univ (α := ℕ)

/-- The sequence `(true, false, false, …)` is in the weak product of countably many
`(Bool, false)`, so that weak product is not just the basepoint. Catalogue: ht-def-weak-product. -/
theorem indicator_mem_weakProduct :
    (fun i : ℕ => decide (i = 0)) ∈ Pi.weakProduct (fun _ : ℕ => false) :=
  (finite_singleton 0).subset fun i hi => by simpa using hi

end ConnectedModelSanity
