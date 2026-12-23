import Canon.Topology.Homotopy.NConnected
import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.DirectSum.Finsupp
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.Finiteness.Finsupp
import Mathlib.Topology.Homotopy.Affine
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.CWComplex.Classical.Finite

open Set Topology Topology.Homotopy unitInterval CategoryTheory AlgebraicTopology ContinuousMap

universe u

noncomputable section

namespace NConnectedSanity

/-- In a real topological vector space every cube map with `∂Iᴺ ↦ x` is homotopic rel `∂Iᴺ` to
the constant one, by the affine homotopy. -/
theorem genLoop_homotopic_const {N E : Type*} [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] {x : E} (p : Ω^ N E x) :
    GenLoop.Homotopic p GenLoop.const :=
  ⟨{ toHomotopy := Homotopy.affine p.1 (GenLoop.const : Ω^ N E x).1
     prop' := fun t y hy => by
       have hp : p y = x := GenLoop.boundary p y hy
       simp [hp, GenLoop.const] }⟩

/-- A cube map into a discrete space with `∂Iⁱ⁺¹ ↦ x` is constant. -/
theorem genLoop_eq_of_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X] {x : X}
    {i : ℕ} (p : Ω^ (Fin (i + 1)) X x) (y : I^(Fin (i + 1))) : p y = x :=
  (PreconnectedSpace.constant inferInstance p.1.continuous (x := y) (y := fun _ => 0)).trans
    (GenLoop.boundary p _ ⟨0, Or.inl rfl⟩)

/-- Distinct points of a discrete space are not joined by a path. -/
theorem eq_of_joined_of_discrete {X : Type u} [TopologicalSpace X] [DiscreteTopology X] {a b : X}
    (h : Joined a b) : a = b := by
  obtain ⟨γ⟩ := h
  simpa using PreconnectedSpace.constant inferInstance γ.continuous (x := 0) (y := 1)

instance subsingleton_homotopyGroup_unit (i : ℕ) (z : Unit) : Subsingleton (π_ i Unit z) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => congrArg _ (GenLoop.ext p q fun _ => rfl)⟩

/-- `H₀(X; ℤ) ≅ ℤ[X]` for a discrete space `X` (Mathlib's computation for totally disconnected
spaces). -/
def homologyZeroEquiv (X : Type) [TopologicalSpace X] [DiscreteTopology X] :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).obj
      (TopCat.of X) ≃ₗ[ℤ] (X →₀ ℤ) := by
  classical
  haveI : TotallyDisconnectedSpace (TopCat.of X) := inferInstanceAs (TotallyDisconnectedSpace X)
  exact (singularHomologyFunctorZeroOfTotallyDisconnectedSpace (ModuleCat.{0} ℤ)
    (ModuleCat.of ℤ (ULift.{0} ℤ)) (TopCat.of X) ≪≫
      ModuleCat.coprodIsoDirectSum _).toLinearEquiv ≪≫ₗ
    (finsuppLEquivDirectSum ℤ (ULift.{0} ℤ) X).symm ≪≫ₗ
    Finsupp.mapRange.linearEquiv ULift.moduleEquiv

/-- `Hᵢ(X; ℤ) = 0` for `i > 0` and `X` discrete. -/
theorem subsingleton_homology_of_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X]
    {i : ℕ} (hi : i ≠ 0) : Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) i).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)) := by
  have : TotallyDisconnectedSpace (TopCat.of X) := inferInstanceAs (TotallyDisconnectedSpace X)
  exact ModuleCat.subsingleton_of_isZero
    (isZero_singularHomologyFunctor_of_totallyDisconnectedSpace _ i _ _ hi)

/-- A real topological vector space, a contractible space, is `n`-connected for every `n`.
Catalogue: ht-def-n-connected. -/
theorem isNConnected_of_module (n : ℕ) (E : Type u) [AddCommGroup E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [Module ℝ E] [ContinuousSMul ℝ E] : IsNConnected n E :=
  ⟨0, fun _ _ => ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound ((genLoop_homotopic_const p).trans (genLoop_homotopic_const q).symm)⟩⟩

/-- Agreement: `X` is `0`-connected iff it is path-connected (Mathlib's `PathConnectedSpace`,
which requires `X ≠ ∅`).
Catalogue: ht-def-n-connected. -/
theorem isNConnected_zero_iff (X : Type u) [TopologicalSpace X] :
    IsNConnected 0 X ↔ PathConnectedSpace X := by
  rw [pathConnectedSpace_iff_zerothHomotopy]
  constructor
  · rintro ⟨x, hx⟩
    have := hx 0 le_rfl
    exact ⟨⟨ZerothHomotopy.mk x⟩,
      (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).symm.subsingleton⟩
  · rintro ⟨⟨z⟩, hs⟩
    obtain ⟨x, -⟩ := ZerothHomotopy.mk_surjective z
    refine ⟨x, fun i hi => ?_⟩
    obtain rfl : i = 0 := Nat.le_zero.1 hi
    exact (HomotopyGroup.pi0EquivZerothHomotopy (X := X) (x := x)).subsingleton

/-- Non-instance: the discrete two-point space is `n`-connected for no `n` (`π₀` has two points).
Catalogue: ht-def-n-connected. -/
theorem not_isNConnected_bool (n : ℕ) : ¬ IsNConnected n Bool := by
  rintro ⟨x, hx⟩
  have := hx 0 (Nat.zero_le n)
  have := (HomotopyGroup.pi0EquivZerothHomotopy (X := Bool) (x := x)).symm.subsingleton
  exact Bool.false_ne_true (eq_of_joined_of_discrete (Quotient.exact
    (Subsingleton.elim (ZerothHomotopy.mk false) (ZerothHomotopy.mk true))))

/-- Degenerate: the empty space is `n`-connected for no `n`.
Catalogue: ht-def-n-connected. -/
theorem not_isNConnected_empty (n : ℕ) : ¬ IsNConnected n Empty :=
  fun ⟨x, _⟩ => x.elim

/-- Finite discrete spaces (`∅`, `S⁰`, …) are π∗-finite: finitely many path components, all higher
homotopy groups trivial at every basepoint.
Catalogue: ht-def-finite-and-h-finite-spaces. -/
theorem isPiFinite_of_discrete (X : Type u) [TopologicalSpace X] [DiscreteTopology X]
    [Finite X] : IsPiFinite X := by
  refine ⟨Finite.of_surjective _ ZerothHomotopy.mk_surjective, 0, fun x i => ?_⟩
  have : Subsingleton (π_ (i + 1) X x) := ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    congrArg _ (GenLoop.ext p q fun y =>
      (genLoop_eq_of_discrete p y).trans (genLoop_eq_of_discrete q y).symm)⟩
  exact ⟨inferInstance, fun _ => inferInstance⟩

/-- Degenerate: the empty space is π∗-finite (no basepoints, empty `π₀`).
Catalogue: ht-def-finite-and-h-finite-spaces. -/
theorem isPiFinite_empty : IsPiFinite Empty :=
  ⟨Finite.of_surjective _ ZerothHomotopy.mk_surjective, 0, fun x => x.elim⟩

/-- Non-instance: the discrete space `ℕ` is not π∗-finite: all its homotopy groups vanish, but it
has infinitely many path components.
Catalogue: ht-def-finite-and-h-finite-spaces. -/
theorem not_isPiFinite_nat : ¬ IsPiFinite ℕ := fun ⟨_, _⟩ => by
  have : Finite ℕ := Finite.of_injective (ZerothHomotopy.mk (X := ℕ)) fun a b hab =>
    eq_of_joined_of_discrete (Quotient.exact hab)
  exact not_finite ℕ

/-- Finite discrete spaces are H∗-finite: `H₀ = ℤ[X]` and `Hᵢ = 0` for `i > 0`.
Catalogue: ht-def-finite-and-h-finite-spaces. -/
theorem isHFinite_of_discrete (X : Type) [TopologicalSpace X] [DiscreteTopology X] [Finite X] :
    IsHFinite X := by
  refine ⟨1, fun i => ?_⟩
  intro H
  rcases Nat.eq_zero_or_pos i with rfl | hi
  · exact ⟨Module.Finite.equiv (homologyZeroEquiv X).symm, fun h => absurd h (by omega)⟩
  · have := subsingleton_homology_of_discrete X hi.ne'
    exact ⟨inferInstance, fun _ => inferInstance⟩

/-- Non-instance: the discrete space `ℕ` is not H∗-finite: `H₀(ℕ; ℤ) = ℤ[ℕ]` is not finitely
generated.
Catalogue: ht-def-finite-and-h-finite-spaces. -/
theorem not_isHFinite_nat : ¬ IsHFinite ℕ := fun ⟨_, h⟩ => by
  obtain ⟨hf, -⟩ := h 0
  exact Module.not_finite_of_infinite_basis Finsupp.basisSingleOne
    (Module.Finite.equiv (homologyZeroEquiv ℕ))

/-- Degenerate: over `(X, ∅)` every `Zₙ` of a tower is empty (`(Zₙ, ∅)` is `0`-connected).
Catalogue: ht-con-tower-of-n-connected-cw-models. -/
theorem isEmpty_space_of_empty {X : Type u} [TopologicalSpace X] [CWSpace (∅ : Set X)]
    (T : NConnectedCWModelTower (∅ : Set X)) (n : ℕ) : IsEmpty (T.space n) :=
  ⟨fun z => by
    obtain ⟨-, ⟨b, -⟩, -⟩ := (T.isNConnectedPair n).1 z
    exact (Set.mem_empty_iff_false _).1 b.2⟩

/-- Characterisation: the triangles commute rel `A`, so for a cube map `γ : Iᴺ → Zₙ₊₁` with
`∂Iᴺ ↦ ιₙ₊₁(a)`, `fₙ ∘ pₙ ∘ γ ≃ fₙ₊₁ ∘ γ` rel `∂Iᴺ`: `(fₙ ∘ pₙ)_* = (fₙ₊₁)_*` on `πᵢ(Zₙ₊₁, a)`.
Catalogue: ht-con-tower-of-n-connected-cw-models. -/
theorem homotopicRel_cube {X : Type u} [TopologicalSpace X] {A : Set X} [CWSpace A]
    (T : NConnectedCWModelTower A) (n : ℕ) {N : Type*} (a : A) (γ : C(I^N, T.space (n + 1)))
    (hγ : ∀ y ∈ Cube.boundary N, γ y = T.incl (n + 1) a) :
    (((T.map n).comp (T.proj n)).comp γ).HomotopicRel ((T.map (n + 1)).comp γ)
      (Cube.boundary N) := by
  obtain ⟨H⟩ := T.homotopicRel n
  exact ⟨{ toHomotopy := H.toHomotopy.compContinuousMap γ
           prop' := fun t y hy => H.prop' t (γ y) (by rw [hγ y hy]; exact ⟨a, rfl⟩) }⟩

/-- Characterisation: `f₀` lands in the path components of `X` meeting `A` (`(Z₀, A)` is
`0`-connected and `f₀|A` is the inclusion).
Catalogue: ht-con-tower-of-n-connected-cw-models. -/
theorem joined_map_zero {X : Type u} [TopologicalSpace X] {A : Set X} [CWSpace A]
    (T : NConnectedCWModelTower A) (z : T.space 0) : ∃ a ∈ A, Joined (T.map 0 z) a := by
  obtain ⟨-, ⟨b, rfl⟩, hj⟩ := (T.isNConnectedPair 0).1 z
  refine ⟨b.1, b.2, ?_⟩
  have h := hj.map (T.map 0).continuous
  rwa [show T.map 0 (T.incl 0 b) = b.1 from
    congrArg (fun f : C(A, X) => f b) (T.map_comp_incl 0)] at h

/-- The relative CW structure on `(Unit, Unit)` with no cells. -/
@[instance_reducible]
def relCWUnit (D : Set Unit) (hD : D = univ) : RelCWComplex (univ : Set Unit) D where
  cell _ := PEmpty
  map _ i := i.elim
  source_eq _ i := i.elim
  continuousOn _ i := i.elim
  continuousOn_symm _ i := i.elim
  pairwiseDisjoint' x _ := x.2.elim
  disjointBase' _ i := i.elim
  mapsTo _ i := i.elim
  closed' _ _ _ := isClosed_discrete _
  isClosedBase := isClosed_discrete _
  union' := by simp [hD]

instance : CWSpace (univ : Set Unit) := {}

/-- The constant tower `Zₙ = A = X = ∗`. -/
def pointTower : NConnectedCWModelTower (univ : Set Unit) where
  space _ := Unit
  topologicalSpace _ := inferInstanceAs (TopologicalSpace Unit)
  t2Space _ := inferInstanceAs (T2Space Unit)
  incl _ := ContinuousMap.const _ ()
  isClosedEmbedding_incl _ := .of_continuous_injective_isClosedMap (map_continuous _)
    (fun a b _ => Subsingleton.elim a b) fun _ _ => isClosed_discrete _
  relCWComplex _ := relCWUnit _ (eq_univ_of_forall fun _ => ⟨⟨(), trivial⟩, rfl⟩)
  map _ := ContinuousMap.const _ ()
  map_comp_incl _ := ContinuousMap.ext fun _ => rfl
  isNConnectedPair _ := ⟨fun _ => ⟨(), ⟨⟨(), trivial⟩, rfl⟩, Joined.refl _⟩, fun _ _ a =>
    ⟨⟨ContinuousMap.const _ (), fun _ _ => a.2⟩,
      mem_preimage.2 (mem_singleton_iff.2 (Subsingleton.elim _ _)), fun {g} hg => by
        obtain rfl : (⟨ContinuousMap.const _ (), fun _ _ => a.2⟩ : mapsOfPairs _ _) = g :=
          Subtype.ext (ContinuousMap.ext fun _ => rfl)
        exact JoinedIn.refl hg⟩⟩
  homotopyGroup_map _ _ _ _ :=
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ _ => ⟨default, Subsingleton.elim _ _⟩⟩
  proj _ := ContinuousMap.id _
  proj_comp_incl _ := ContinuousMap.ext fun _ => rfl
  homotopicRel _ := HomotopicRel.refl _

/-- Instance: the constant tower over a point is a tower of `n`-connected CW models of `(∗, ∗)`.
Catalogue: ht-con-tower-of-n-connected-cw-models. -/
theorem nonempty_tower_point : Nonempty (NConnectedCWModelTower (univ : Set Unit)) :=
  ⟨pointTower⟩

namespace TowerPrep

open Metric

local notation "𝔻" n:max => closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
local notation "∂𝔻" n:max =>
  (Subtype.val : closedBall (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 →
    EuclideanSpace ℝ (Fin (n + 1))) ⁻¹' sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- The basepoint `e₀ = (1, 0, …, 0)` of `Dᵏ⁺¹`, the one of `ContinuousMap.diskEvalOfPairs`. -/
def e₀ (k : ℕ) : 𝔻 k :=
  ⟨EuclideanSpace.single 0 1,
    by simp only [mem_closedBall, dist_zero_right, PiLp.norm_single, norm_one, le_refl]⟩

/-- Membership in the fiber over `a` is `g(e₀) = a`. -/
theorem mem_fiber_iff {Y : Type*} [TopologicalSpace Y] {k : ℕ} {A : Set Y} {a : A}
    (g : mapsOfPairs (∂𝔻 k) A) : g ∈ diskEvalOfPairsFiber k A a ↔ g.1 (e₀ k) = a := by
  rw [diskEvalOfPairsFiber, mem_preimage, mem_singleton_iff, Subtype.ext_iff]
  exact Iff.rfl

/-- The contraction `(t, x) ↦ t e₀ + (1 - t) x` of `Dᵏ⁺¹` onto `e₀`. -/
def contraction (k : ℕ) : C(unitInterval × 𝔻 k, 𝔻 k) where
  toFun p := ⟨(p.1 : ℝ) • ((e₀ k : 𝔻 k) : EuclideanSpace ℝ (Fin (k + 1))) +
      (1 - (p.1 : ℝ)) • (p.2 : EuclideanSpace ℝ (Fin (k + 1))),
    convex_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 (e₀ k).2 p.2.2 p.1.2.1
      (sub_nonneg.2 p.1.2.2) (by ring)⟩
  continuous_toFun := Continuous.subtype_mk (by fun_prop) _

theorem contraction_zero {k : ℕ} (x : 𝔻 k) : contraction k (0, x) = x :=
  Subtype.ext (by simp [contraction])

theorem contraction_one {k : ℕ} (x : 𝔻 k) : contraction k (1, x) = e₀ k :=
  Subtype.ext (by simp [contraction])

theorem contraction_e₀ {k : ℕ} (t : unitInterval) : contraction k (t, e₀ k) = e₀ k :=
  Subtype.ext <| by
    show (t : ℝ) • ((e₀ k : 𝔻 k) : EuclideanSpace ℝ (Fin (k + 1))) +
      (1 - (t : ℝ)) • ((e₀ k : 𝔻 k) : EuclideanSpace ℝ (Fin (k + 1))) = _
    rw [← add_smul, add_sub_cancel, one_smul]

/-- Every map of triples `(Dᵏ⁺¹, Sᵏ, e₀) → (Y, Y, a)` is joined to the constant map within the
fiber, by precomposition with the contraction. -/
theorem joinedIn_const {Y : Type*} [TopologicalSpace Y] {k : ℕ} (a : (univ : Set Y))
    (g : mapsOfPairs (∂𝔻 k) (univ : Set Y)) (hg : g ∈ diskEvalOfPairsFiber k univ a) :
    JoinedIn (diskEvalOfPairsFiber k univ a) g ⟨ContinuousMap.const _ a.1, mapsTo_univ _ _⟩ := by
  rw [mem_fiber_iff] at hg
  let γ : C(unitInterval, mapsOfPairs (∂𝔻 k) (univ : Set Y)) :=
    ⟨fun t => ⟨(g.1.comp (contraction k)).curry t, mapsTo_univ _ _⟩,
      (g.1.comp (contraction k)).curry.continuous.subtype_mk _⟩
  refine ⟨⟨γ, ?_, ?_⟩, fun t => ?_⟩
  · exact Subtype.ext (ContinuousMap.ext fun x => congrArg (fun y => g.1 y) (contraction_zero x))
  · exact Subtype.ext (ContinuousMap.ext fun x =>
      (congrArg (fun y => g.1 y) (contraction_one x)).trans hg)
  · rw [mem_fiber_iff]
    exact (congrArg (fun y => g.1 y) (contraction_e₀ t)).trans hg

/-- `(Y, Y)` is `n`-connected for every `n`. -/
theorem isNConnectedPair_univ {Y : Type*} [TopologicalSpace Y] (n : ℕ) :
    IsNConnectedPair n (univ : Set Y) :=
  ⟨fun x => ⟨x, trivial, Joined.refl x⟩, fun _k _ a =>
    ⟨⟨ContinuousMap.const _ a.1, mapsTo_univ _ _⟩, (mem_fiber_iff _).2 rfl,
      fun g hg => (joinedIn_const a g hg).symm⟩⟩

/-- The relative CW structure on `(Y, Y)`, no cells. -/
@[instance_reducible]
def relCWSelf {Y : Type*} [TopologicalSpace Y] (D : Set Y) (hD : D = univ) :
    RelCWComplex (univ : Set Y) D where
  cell _ := PEmpty
  map _ i := i.elim
  source_eq _ i := i.elim
  continuousOn _ i := i.elim
  continuousOn_symm _ i := i.elim
  pairwiseDisjoint' x _ := x.2.elim
  disjointBase' _ i := i.elim
  mapsTo _ i := i.elim
  closed' _ _ h := by simpa [hD] using h.2
  isClosedBase := hD ▸ isClosed_univ
  union' := by simp [hD]

/-- The subcomplex `A = S⁰ = {-1, 1}` of `X = ℝ`. -/
abbrev sphereZero : Set ℝ := {-1, 1}

/-- `S⁰` is a CW complex: two `0`-cells (it is finite and discrete). -/
instance : _root_.Topology.CWSpace sphereZero where

/-- The interval `D¹ = [-1, 1]`. -/
abbrev DiskOne : Type := Icc (-1 : ℝ) 1

theorem mem_Icc_of_mem_sphereZero {x : ℝ} (hx : x ∈ sphereZero) : x ∈ Icc (-1 : ℝ) 1 := by
  rcases hx with rfl | rfl | _ <;> norm_num

/-- The inclusion of the base `S⁰ ↪ D¹`. -/
def baseIncl : C(sphereZero, DiskOne) :=
  ⟨fun a => ⟨a.1, mem_Icc_of_mem_sphereZero a.2⟩, by fun_prop⟩

theorem range_baseIncl : range baseIncl = {y : DiskOne | |y.1| = 1} := by
  ext y
  constructor
  · rintro ⟨⟨a, ha⟩, rfl⟩
    rcases ha with rfl | rfl | _ <;> norm_num [baseIncl]
  · intro h
    refine ⟨⟨y.1, ?_⟩, rfl⟩
    rcases abs_eq (zero_le_one' ℝ) |>.1 h with h | h
    · exact Or.inr h
    · exact Or.inl h

theorem isClosedEmbedding_baseIncl : IsClosedEmbedding baseIncl :=
  .of_continuous_injective_isClosedMap baseIncl.continuous
    (fun _ _ h => Subtype.ext (congrArg (fun y : DiskOne => y.1) h))
    fun s _ => (s.toFinite.image _).isClosed

theorem neg_one_le_one' : (-1 : ℝ) ≤ 1 := by norm_num

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the open unit ball iff `|x 0| < 1`. -/
theorem mem_ball_fin_one {x : Fin 1 → ℝ} : x ∈ ball (0 : Fin 1 → ℝ) 1 ↔ |x 0| < 1 := by
  rw [mem_ball_zero_iff, pi_norm_lt_iff zero_lt_one, Fin.forall_fin_one, Real.norm_eq_abs]

/-- A point `x` of `ℝ¹ = Fin 1 → ℝ` lies in the closed unit ball iff `|x 0| ≤ 1`. -/
theorem mem_closedBall_fin_one {x : Fin 1 → ℝ} :
    x ∈ closedBall (0 : Fin 1 → ℝ) 1 ↔ |x 0| ≤ 1 := by
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one, Fin.forall_fin_one,
    Real.norm_eq_abs]

/-- A point of the unit sphere of `ℝ¹` has `|x 0| = 1`. -/
theorem abs_eq_one_of_mem_sphere {x : Fin 1 → ℝ} (hx : x ∈ sphere (0 : Fin 1 → ℝ) 1) :
    |x 0| = 1 := by
  have hx' : ‖x‖ = 1 := mem_sphere_zero_iff_norm.1 hx
  exact le_antisymm (mem_closedBall_fin_one.1 (mem_closedBall_zero_iff.2 hx'.le))
    (not_lt.1 fun h ↦ (mem_ball_zero_iff.1 (mem_ball_fin_one.2 h)).ne hx')

/-- The open `1`-cell of `D¹`: `x ↦ x₀`, clamped to `[-1, 1]` off the closed cube. -/
def diskCellMap : PartialEquiv (Fin 1 → ℝ) DiskOne where
  toFun x := projIcc (-1) 1 neg_one_le_one' (x 0)
  invFun y := fun _ ↦ y.1
  source := ball 0 1
  target := {y | |y.1| < 1}
  map_source' x hx := by
    have h := mem_ball_fin_one.1 hx
    change |(projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ)| < 1
    rw [projIcc_of_mem _ (abs_le.1 h.le)]
    exact h
  map_target' y hy := mem_ball_fin_one.2 hy
  left_inv' x hx := by
    funext i
    rw [Fin.fin_one_eq_zero i, projIcc_of_mem _ (abs_le.1 (mem_ball_fin_one.1 hx).le)]
  right_inv' y _ := projIcc_val _ y

theorem diskCellMap_val {x : Fin 1 → ℝ} (hx : x ∈ closedBall (0 : Fin 1 → ℝ) 1) :
    (diskCellMap x : ℝ) = x 0 := by
  change (projIcc (-1) 1 neg_one_le_one' (x 0) : ℝ) = x 0
  rw [projIcc_of_mem _ (abs_le.1 (mem_closedBall_fin_one.1 hx))]

theorem continuous_diskCellMap : Continuous diskCellMap :=
  show Continuous fun x : Fin 1 → ℝ ↦ projIcc (-1) 1 neg_one_le_one' (x 0) from
    (continuous_projIcc (h := neg_one_le_one')).comp (continuous_apply 0)

/-- The cells of `(D¹, S⁰)`: one `1`-cell. -/
def diskCell : ℕ → Type
  | 1 => Unit
  | _ => PEmpty

/-- The characteristic maps of `(D¹, S⁰) = S⁰ ∪ e¹`. -/
def diskMap : (n : ℕ) → diskCell n → PartialEquiv (Fin n → ℝ) DiskOne
  | 0, i => PEmpty.elim i
  | 1, _ => diskCellMap
  | _ + 2, i => PEmpty.elim i

/-- The relative CW structure `D¹ = S⁰ ∪ e¹` over the base `S⁰`. -/
@[instance_reducible]
def diskRelCW : RelCWComplex (univ : Set DiskOne) (range baseIncl) :=
  RelCWComplex.mkFinite univ (range baseIncl) diskCell diskMap
    (eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨2, fun n hn ↦ by
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
      exact (inferInstance : IsEmpty PEmpty.{1})⟩)
    (finite_cell := fun n ↦ match n with
      | 0 => (inferInstance : Finite PEmpty.{1})
      | 1 => (inferInstance : Finite Unit)
      | _ + 2 => (inferInstance : Finite PEmpty.{1}))
    (source_eq := fun n i ↦ match n, i with
      | 0, i => PEmpty.elim i
      | 1, _ => rfl
      | _ + 2, i => PEmpty.elim i)
    (continuousOn := fun n i ↦ match n, i with
      | 0, i => PEmpty.elim i
      | 1, _ => continuous_diskCellMap.continuousOn
      | _ + 2, i => PEmpty.elim i)
    (continuousOn_symm := fun n i ↦ match n, i with
      | 0, i => PEmpty.elim i
      | 1, _ => (continuous_pi fun _ ↦ continuous_subtype_val).continuousOn
      | _ + 2, i => PEmpty.elim i)
    (pairwiseDisjoint' := by
      rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
      rcases n with _ | _ | n
      · exact PEmpty.elim i
      · rcases m with _ | _ | m
        · exact PEmpty.elim j
        · obtain ⟨⟩ := i; obtain ⟨⟩ := j; exact (hne rfl).elim
        · exact PEmpty.elim j
      · exact PEmpty.elim i)
    (disjointBase' := fun n i ↦ match n, i with
      | 0, i => PEmpty.elim i
      | 1, _ => by
        rw [range_baseIncl, Set.disjoint_left]
        rintro _ ⟨b, hb, rfl⟩ h
        have h' : |(diskCellMap b : ℝ)| < 1 := diskCellMap.map_source hb
        have h1 : |(diskCellMap b : ℝ)| = 1 := h
        exact lt_irrefl _ (h1 ▸ h')
      | _ + 2, i => PEmpty.elim i)
    (mapsTo := fun n i ↦ match n, i with
      | 0, i => PEmpty.elim i
      | 1, _ => by
        intro x hx
        left
        rw [range_baseIncl]
        change |(diskCellMap x : ℝ)| = 1
        rw [diskCellMap_val (sphere_subset_closedBall hx)]
        exact abs_eq_one_of_mem_sphere hx
      | _ + 2, i => PEmpty.elim i)
    (isClosedBase := (finite_range baseIncl).isClosed)
    (union' := by
      refine eq_univ_of_forall fun y ↦ Or.inr ?_
      simp only [mem_iUnion, mem_image]
      exact ⟨1, (show diskCell 1 from ()), fun _ ↦ y.1,
        mem_closedBall_fin_one.2 (abs_le.2 ⟨y.2.1, y.2.2⟩), projIcc_val neg_one_le_one' y⟩)

/-- `D¹` is path connected (convex). -/
instance : PathConnectedSpace DiskOne :=
  isPathConnected_iff_pathConnectedSpace.1
    ((convex_Icc (-1 : ℝ) 1).isPathConnected (nonempty_Icc.2 neg_one_le_one'))

/-- Any two cube maps into `D¹` with `∂Iᴺ ↦ z` are homotopic rel `∂Iᴺ` (straight line). -/
theorem genLoop_homotopic_diskOne {N : Type*} {z : DiskOne} (p q : Ω^ N DiskOne z) :
    GenLoop.Homotopic p q :=
  ⟨{ toFun := fun x => ⟨(1 - (x.1 : ℝ)) • (p x.2 : ℝ) + (x.1 : ℝ) • (q x.2 : ℝ),
        convex_Icc (-1 : ℝ) 1 (p x.2).2 (q x.2).2 (sub_nonneg.2 x.1.2.2) x.1.2.1 (by ring)⟩
     continuous_toFun := Continuous.subtype_mk (by fun_prop) _
     map_zero_left := fun y => Subtype.ext (by simp)
     map_one_left := fun y => Subtype.ext (by simp)
     prop' := fun t y hy => by
       have hp : p y = z := GenLoop.boundary p y hy
       have hq : q y = z := GenLoop.boundary q y hy
       refine Subtype.ext ?_
       simp only [ContinuousMap.coe_mk, hp, hq]
       rw [← add_smul, sub_add_cancel, one_smul]
       exact (congrArg Subtype.val hp).symm }⟩

instance subsingleton_homotopyGroup_diskOne (i : ℕ) (z : DiskOne) :
    Subsingleton (π_ i DiskOne z) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q => Quotient.sound (genLoop_homotopic_diskOne p q)⟩

instance subsingleton_homotopyGroup_real (i : ℕ) (x : ℝ) : Subsingleton (π_ i ℝ x) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    Quotient.sound ((NConnectedSanity.genLoop_homotopic_const p).trans
      (NConnectedSanity.genLoop_homotopic_const q).symm)⟩

instance subsingleton_homotopyGroup_sphereZero (i : ℕ) (a : sphereZero) :
    Subsingleton (π_ (i + 1) sphereZero a) :=
  ⟨fun a b => Quotient.inductionOn₂ a b fun p q =>
    congrArg _ (GenLoop.ext p q fun y =>
      (NConnectedSanity.genLoop_eq_of_discrete p y).trans
        (NConnectedSanity.genLoop_eq_of_discrete q y).symm)⟩

/-- The stages of the tower: `Z₀ = D¹`, `Zₙ = S⁰` for `n ≥ 1`. -/
def towerSpace : ℕ → Type
  | 0 => DiskOne
  | _ + 1 => sphereZero

instance towerTop : ∀ n, TopologicalSpace (towerSpace n)
  | 0 => inferInstanceAs (TopologicalSpace DiskOne)
  | _ + 1 => inferInstanceAs (TopologicalSpace sphereZero)

instance towerT2 : ∀ n, T2Space (towerSpace n)
  | 0 => inferInstanceAs (T2Space DiskOne)
  | _ + 1 => inferInstanceAs (T2Space sphereZero)

/-- `ιₙ : S⁰ → Zₙ`. -/
def towerIncl : ∀ n, C(sphereZero, towerSpace n)
  | 0 => baseIncl
  | _ + 1 => ContinuousMap.id _

/-- `fₙ : Zₙ → ℝ`, the inclusion. -/
def towerMap : ∀ n, C(towerSpace n, ℝ)
  | 0 => ⟨Subtype.val, continuous_subtype_val⟩
  | _ + 1 => ⟨Subtype.val, continuous_subtype_val⟩

/-- `pₙ : Zₙ₊₁ → Zₙ`: the inclusion `S⁰ ↪ D¹` for `n = 0`, the identity after. -/
def towerProj : ∀ n, C(towerSpace (n + 1), towerSpace n)
  | 0 => baseIncl
  | _ + 1 => ContinuousMap.id _

/-- The relative CW structures on `(Zₙ, S⁰)`. -/
@[instance_reducible]
def towerRelCW : ∀ n, RelCWComplex (univ : Set (towerSpace n)) (range (towerIncl n))
  | 0 => diskRelCW
  | _ + 1 => relCWSelf _ range_id

end TowerPrep

open TowerPrep

/-- Instance: the tower of `n`-connected CW models of `(ℝ, S⁰)`, `S⁰ = {-1, 1}`.
Here `Z₀ = S⁰ ∪ e¹ = [-1, 1]`, `Zₙ = S⁰` for `n ≥ 1`, and all maps are inclusions. `Z₀` is the
`0`-connected model: a `1`-cell joins the two components of `S⁰` inside the path-connected `ℝ`.
For `n ≥ 1` no cells are needed, since `S⁰ → ℝ` is bijective on `πᵢ` for `i ≥ 1`.
Catalogue: ht-con-tower-of-n-connected-cw-models. -/
def tower_prepWitness : NConnectedCWModelTower sphereZero where
  space := towerSpace
  incl := towerIncl
  isClosedEmbedding_incl
    | 0 => isClosedEmbedding_baseIncl
    | _ + 1 => IsClosedEmbedding.id
  relCWComplex := towerRelCW
  map := towerMap
  map_comp_incl
    | 0 => ContinuousMap.ext fun _ => rfl
    | _ + 1 => ContinuousMap.ext fun _ => rfl
  isNConnectedPair
    | 0 => ⟨fun x => ⟨baseIncl ⟨1, Or.inr rfl⟩, ⟨_, rfl⟩,
        PathConnectedSpace.joined (X := DiskOne) x _⟩,
        fun k hk => absurd hk (Nat.not_lt_zero k)⟩
    | n + 1 => by
      have h : range (towerIncl (n + 1)) = univ := range_id
      rw [h]
      exact isNConnectedPair_univ (n + 1)
  homotopyGroup_map
    | 0, z, i, _ => ⟨fun a b _ => (subsingleton_homotopyGroup_diskOne i z).elim a b,
        fun _ w => ⟨default, Subsingleton.elim _ _⟩⟩
    | n + 1, z, i + 1, _ =>
      ⟨fun a b _ => (subsingleton_homotopyGroup_sphereZero i z).elim a b,
        fun _ w => ⟨default, Subsingleton.elim _ _⟩⟩
    | n + 1, z, 0, h => absurd h (by omega)
  proj := towerProj
  proj_comp_incl
    | 0 => ContinuousMap.ext fun _ => rfl
    | _ + 1 => ContinuousMap.ext fun _ => rfl
  homotopicRel
    | 0 => by
      have h : (towerMap 0).comp (towerProj 0) = towerMap 1 := ContinuousMap.ext fun _ => rfl
      exact h ▸ ContinuousMap.HomotopicRel.refl _
    | _ + 1 => ContinuousMap.HomotopicRel.refl _

end NConnectedSanity
