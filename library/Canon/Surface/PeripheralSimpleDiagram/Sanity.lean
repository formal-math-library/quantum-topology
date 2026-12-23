/-
Tests for peripheral simple diagrams.
-/
import Canon.Surface.PeripheralSimpleDiagram
import Canon.Lemmas.Surface.PeripheralSimpleDiagram
import Canon.Surface.Peripheral.Sanity

/-!
# Tests for `Surface.IsPeripheralSimpleDiagram`

The empty diagram is peripheral.  A peripheral simple diagram is a simple diagram
(`Surface.IsMulticurve`), and in a Hausdorff space it is a simple diagram all of whose connected
components are peripheral loops.  For a compact Hausdorff space with a finite set `V` of points
removed the notion is the one of the source: a finite union of pairwise disjoint loops, each
the boundary circle of a disc of the compact space containing exactly one point of `V`, and
none the boundary circle of a disc that misses `V`.

The examples are spheres with punctures, realised as the plane without finitely many points.
A round circle there is a peripheral simple diagram exactly when one removed point lies inside
it, or all of them do and there is one.  So the plane itself, a sphere with one puncture, has
the empty diagram only, although its loops are all peripheral; in the punctured plane every
simple diagram is peripheral; the sphere with three punctures has a peripheral simple diagram
with three loops, one around each puncture; and in the sphere with four punctures a loop that
separates the punctures in pairs is a simple diagram which is not peripheral.  Closed surfaces
have the empty diagram only.  Two loops around the puncture of the punctured plane that touch
in a point do not form a diagram.
-/

namespace Surface.PeripheralSimpleDiagramSanity

open Topology Set Metric

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-! ### First properties -/

/-- The empty set is a peripheral simple diagram. -/
theorem isPeripheralSimpleDiagram_empty : IsPeripheralSimpleDiagram (∅ : Set X) :=
  Surface.isPeripheralSimpleDiagram_empty

/-- The example of the entry: the empty diagram of a surface of finite type, here the sphere
with three punctures, is a peripheral simple diagram. -/
theorem isPeripheralSimpleDiagram_empty_thrice_punctured_sphere :
    IsPeripheralSimpleDiagram (∅ : Set {z : ℂ // z ≠ 0 ∧ z ≠ 1}) :=
  Surface.isPeripheralSimpleDiagram_empty

/-- A peripheral simple diagram is a simple diagram. -/
theorem isMulticurve_of_isPeripheralSimpleDiagram {α : Set X}
    (h : IsPeripheralSimpleDiagram α) : IsMulticurve α :=
  h.isMulticurve

/-- A single peripheral loop that does not bound a disc is a peripheral simple diagram. -/
theorem isPeripheralSimpleDiagram_of_isPeripheralLoop {C : Set X} (h : IsPeripheralLoop C)
    (hC : ¬ BoundsDisk C) : IsPeripheralSimpleDiagram C :=
  h.isPeripheralSimpleDiagram hC

/-- The union of two disjoint peripheral simple diagrams is a peripheral simple diagram. -/
theorem isPeripheralSimpleDiagram_union {α β : Set X} (hα : IsPeripheralSimpleDiagram α)
    (hβ : IsPeripheralSimpleDiagram β) (hαβ : Disjoint α β) :
    IsPeripheralSimpleDiagram (α ∪ β) :=
  hα.union hβ hαβ

/-- A homeomorphism maps peripheral simple diagrams to peripheral simple diagrams. -/
theorem isPeripheralSimpleDiagram_image_homeomorph (e : X ≃ₜ Y) {α : Set X}
    (h : IsPeripheralSimpleDiagram α) : IsPeripheralSimpleDiagram (e '' α) :=
  h.image_homeomorph e

/-- The union of two disjoint closed sets is a peripheral simple diagram exactly when both sets
are: a diagram is peripheral when all its parts are. -/
theorem isPeripheralSimpleDiagram_union_iff {α β : Set X} (hα : IsClosed α) (hβ : IsClosed β)
    (hd : Disjoint α β) :
    IsPeripheralSimpleDiagram (α ∪ β) ↔
      IsPeripheralSimpleDiagram α ∧ IsPeripheralSimpleDiagram β :=
  Surface.isPeripheralSimpleDiagram_union_iff hα hβ hd

/-! ### The wording of the source -/

/-- A simple diagram is peripheral when each of its component loops is: in a Hausdorff space a
subset is a peripheral simple diagram exactly when it is a simple diagram each of whose
connected components is a peripheral loop. -/
theorem isPeripheralSimpleDiagram_iff_forall_connectedComponentIn [T2Space X] {α : Set X} :
    IsPeripheralSimpleDiagram α ↔
      IsMulticurve α ∧ ∀ x ∈ α, IsPeripheralLoop (connectedComponentIn α x) :=
  Surface.isPeripheralSimpleDiagram_iff_forall_connectedComponentIn

/-- In a Hausdorff space a connected subset is a peripheral simple diagram exactly when it is a
peripheral loop that does not bound a disc. -/
theorem isPeripheralSimpleDiagram_iff_of_isConnected [T2Space X] {α : Set X}
    (hconn : IsConnected α) :
    IsPeripheralSimpleDiagram α ↔ IsPeripheralLoop α ∧ ¬ BoundsDisk α :=
  Surface.isPeripheralSimpleDiagram_iff_of_isConnected hconn

/-- The definition gives the notion of the source.  Let `S` be a compact Hausdorff space and `V`
a finite set of its points.  A subset of the complement of `V` is a peripheral simple diagram of
that complement if and only if it is the union of finitely many pairwise disjoint sets, each of
which is the boundary circle of an embedded closed disc of `S` containing exactly one point of
`V`, and none of which is the boundary circle of an embedded closed disc of `S` that misses
`V`. -/
theorem isPeripheralSimpleDiagram_iff_discs {S : Type*} [TopologicalSpace S] [T2Space S]
    [CompactSpace S] {V : Set S} (hV : V.Finite) (α : Set ↥Vᶜ) :
    IsPeripheralSimpleDiagram α ↔ ∃ (n : ℕ) (c : Fin n → Set ↥Vᶜ),
      (∀ i, (∃ (f : closedBall (0 : ℂ) 1 → S) (z₀ : closedBall (0 : ℂ) 1), IsEmbedding f ∧
          f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' c i ∧ f ⁻¹' V = {z₀}) ∧
        ¬ ∃ f : closedBall (0 : ℂ) 1 → S, IsEmbedding f ∧
          f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' c i ∧ Disjoint (range f) V) ∧
      Pairwise (Function.onFun Disjoint c) ∧ α = ⋃ i, c i := by
  have key : ∀ C : Set ↥Vᶜ, (IsPeripheralLoop C ∧ ¬ BoundsDisk C) ↔
      ((∃ (f : closedBall (0 : ℂ) 1 → S) (z₀ : closedBall (0 : ℂ) 1), IsEmbedding f ∧
          f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧ f ⁻¹' V = {z₀}) ∧
        ¬ ∃ f : closedBall (0 : ℂ) 1 → S, IsEmbedding f ∧
          f '' {z | ‖(z : ℂ)‖ = 1} = Subtype.val '' C ∧ Disjoint (range f) V) := by
    intro C
    rw [PeripheralSanity.isPeripheralLoop_iff_bounds_disc_with_one_puncture hV C,
      boundsDisk_subtype_iff]
    simp only [subset_compl_iff_disjoint_right]
  constructor
  · rintro ⟨n, c, hc, hd, rfl⟩
    exact ⟨n, c, fun i => (key (c i)).1 (hc i), hd, rfl⟩
  · rintro ⟨n, c, hc, hd, rfl⟩
    exact ⟨n, c, fun i => (key (c i)).2 (hc i), hd, rfl⟩

/-! ### Closed surfaces -/

/-- A compact space, for instance a closed surface, where the set of punctures is empty, has
the empty peripheral simple diagram only. -/
theorem isPeripheralSimpleDiagram_iff_eq_empty_of_compactSpace [CompactSpace X] {α : Set X} :
    IsPeripheralSimpleDiagram α ↔ α = ∅ :=
  Surface.isPeripheralSimpleDiagram_iff_eq_empty_of_compactSpace

/-- The meridian of the torus is a simple diagram which is not peripheral. -/
theorem not_isPeripheralSimpleDiagram_torus_meridian :
    IsMulticurve {p : Circle × Circle | p.2 = 1} ∧
      ¬ IsPeripheralSimpleDiagram {p : Circle × Circle | p.2 = 1} := by
  refine ⟨isMulticurve_torus_meridian, fun h => ?_⟩
  have h1 : ((1 : Circle), (1 : Circle)) ∈ {p : Circle × Circle | p.2 = 1} := rfl
  rw [Surface.isPeripheralSimpleDiagram_iff_eq_empty_of_compactSpace.1 h] at h1
  exact h1

/-! ### The plane: a sphere with one puncture -/

/-- The unit circle of the plane is a peripheral loop: it goes around the puncture at
infinity. -/
theorem isPeripheralLoop_complex_unit_circle : IsPeripheralLoop (sphere (0 : ℂ) 1) :=
  isPeripheralLoop_complex_sphere 0 one_pos

/-- The unit circle of the plane is not a peripheral simple diagram, although it is a peripheral
loop: it bounds a disc of the plane. -/
theorem not_isPeripheralSimpleDiagram_complex_unit_circle :
    ¬ IsPeripheralSimpleDiagram (sphere (0 : ℂ) 1) := fun h =>
  not_isMulticurve_unit_circle h.isMulticurve

/-- The plane has the empty peripheral simple diagram only. -/
theorem isPeripheralSimpleDiagram_complex_iff {α : Set ℂ} :
    IsPeripheralSimpleDiagram α ↔ α = ∅ :=
  Surface.isPeripheralSimpleDiagram_complex_iff

/-! ### The punctured plane: a sphere with two punctures -/

/-- The unit circle is a peripheral simple diagram of the punctured plane. -/
theorem isPeripheralSimpleDiagram_punctured_plane_unit_circle :
    IsPeripheralSimpleDiagram {z : {z : ℂ // z ≠ 0} | ‖(z : ℂ)‖ = 1} :=
  (isPeripheralLoop_punctured_plane_sphere one_pos).isPeripheralSimpleDiagram
    (not_boundsDisk_punctured_plane_sphere one_pos)

/-- The concentric circles of radii `1`, `2`, …, `2 ^ (n - 1)` about the puncture form a
peripheral simple diagram of the punctured plane: parallel loops are allowed. -/
theorem isPeripheralSimpleDiagram_punctured_plane_concentric (n : ℕ) :
    IsPeripheralSimpleDiagram {x : {z : ℂ // z ≠ 0} | ∃ k < n, ‖(x : ℂ)‖ = 2 ^ k} :=
  Surface.isPeripheralSimpleDiagram_punctured_plane_iff.2 (isMulticurve_concentric n)

/-- In the punctured plane every simple diagram is peripheral. -/
theorem isPeripheralSimpleDiagram_punctured_plane_iff {α : Set {z : ℂ // z ≠ 0}} :
    IsPeripheralSimpleDiagram α ↔ IsMulticurve α :=
  Surface.isPeripheralSimpleDiagram_punctured_plane_iff

/-- The unit circle and the circle of radius `3 / 4` about `1 / 4` both go around the puncture
of the punctured plane and touch in the point `1`: their union is not a peripheral simple
diagram, the loops of a diagram being disjoint. -/
theorem not_isPeripheralSimpleDiagram_punctured_plane_tangent_circles :
    ¬ IsPeripheralSimpleDiagram
      ({x : ↥{z : ℂ | z ≠ 0} | (x : ℂ) ∈ sphere (0 : ℂ) 1} ∪
        {x : ↥{z : ℂ | z ≠ 0} | (x : ℂ) ∈ sphere (1 / 4 : ℂ) (3 / 4)}) := by
  intro h
  have hS1 : sphere (0 : ℂ) 1 ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    simp at hz
  have hS2 : sphere (1 / 4 : ℂ) (3 / 4) ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    rw [mem_sphere_iff_norm, zero_sub, norm_neg] at hz
    norm_num at hz
  refine not_isMulticurve_union_of_inter_eq_singleton (p := ⟨1, one_ne_zero⟩)
    (isSimpleClosedCurve_round_circle one_pos hS1)
    (isSimpleClosedCurve_round_circle (by norm_num) hS2) ?_ h.isMulticurve
  ext x
  simp only [mem_inter_iff, mem_ofPred_eq, mem_singleton_iff, mem_sphere_iff_norm, sub_zero]
  constructor
  · rintro ⟨h1, h2⟩
    apply Subtype.ext
    have e1 : (x : ℂ).re ^ 2 + (x : ℂ).im ^ 2 = 1 := by
      have := Complex.sq_norm (x : ℂ)
      rw [h1, Complex.normSq_apply] at this
      nlinarith
    have e2 : ((x : ℂ).re - 1 / 4) ^ 2 + (x : ℂ).im ^ 2 = 9 / 16 := by
      have := Complex.sq_norm ((x : ℂ) - 1 / 4)
      rw [h2, Complex.normSq_apply] at this
      have hre : ((x : ℂ) - 1 / 4).re = (x : ℂ).re - 1 / 4 := by
        simp [Complex.sub_re]
      have him : ((x : ℂ) - 1 / 4).im = (x : ℂ).im := by
        simp [Complex.sub_im]
      rw [hre, him] at this
      nlinarith
    have hre : (x : ℂ).re = 1 := by nlinarith
    have him : (x : ℂ).im = 0 := by
      have : (x : ℂ).im ^ 2 = 0 := by nlinarith
      exact pow_eq_zero_iff (two_ne_zero) |>.1 this
    exact Complex.ext (by simp [hre]) (by simp [him])
  · rintro rfl
    constructor
    · simp
    · norm_num

/-! ### Round circles in spheres with punctures -/

/-- Round circles in a finitely punctured plane.  Let `U` be the plane with finitely many points
removed and let a round circle lie in `U`.  The circle is a peripheral simple diagram of `U` if
and only if exactly one of the removed points lies inside it, or all of them do and there is at
least one. -/
theorem isPeripheralSimpleDiagram_round_circle_iff {U : Set ℂ} (hU : Uᶜ.Finite) {c : ℂ} {r : ℝ}
    (hr : 0 < r) (hS : sphere c r ⊆ U) :
    IsPeripheralSimpleDiagram {x : ↥U | (x : ℂ) ∈ sphere c r} ↔
      (∃ v, Uᶜ ∩ ball c r = {v}) ∨ (Uᶜ.Nonempty ∧ Uᶜ ⊆ ball c r) :=
  Surface.isPeripheralSimpleDiagram_round_circle_iff hU hr hS

/-- A trivial loop: in the punctured plane the circle of radius `1` about `3` bounds a disc
without puncture, and it is not a peripheral simple diagram. -/
theorem not_isPeripheralSimpleDiagram_punctured_plane_trivial_circle :
    ¬ IsPeripheralSimpleDiagram {x : ↥{z : ℂ | z ≠ 0} | (x : ℂ) ∈ sphere (3 : ℂ) 1} := by
  have hU : ({z : ℂ | z ≠ 0}ᶜ).Finite := compl_setOf_ne_zero ▸ finite_singleton 0
  have hS : sphere (3 : ℂ) 1 ⊆ {z : ℂ | z ≠ 0} := by
    rintro z hz rfl
    rw [mem_sphere_iff_norm, zero_sub, norm_neg] at hz
    norm_num at hz
  have h0 : (0 : ℂ) ∉ ball (3 : ℂ) 1 := by
    rw [mem_ball, dist_zero_left]
    norm_num
  rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU one_pos hS, compl_setOf_ne_zero]
  rintro (⟨v, hv⟩ | ⟨-, h⟩)
  · have hvm : v ∈ ({0} : Set ℂ) ∩ ball (3 : ℂ) 1 := hv ▸ mem_singleton v
    exact h0 (mem_singleton_iff.1 hvm.1 ▸ hvm.2)
  · exact h0 (h (mem_singleton 0))

/-- In the sphere with three punctures, realised as the plane without `0` and `1`, the circle
of radius `1 / 2` about `0` is a peripheral simple diagram. -/
theorem isPeripheralSimpleDiagram_thrice_punctured_sphere :
    IsPeripheralSimpleDiagram
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 2)} := by
  have hU : ({z : ℂ | z ≠ 0 ∧ z ≠ 1}ᶜ).Finite :=
    compl_setOf_ne_zero_and_ne_one ▸ (finite_singleton (1 : ℂ)).insert 0
  have hS : sphere (0 : ℂ) (1 / 2) ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU (by norm_num) hS,
    compl_setOf_ne_zero_and_ne_one]
  refine Or.inl ⟨0, ?_⟩
  ext z
  simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ball, dist_zero_right]
  constructor
  · rintro ⟨rfl | rfl, hz⟩
    · rfl
    · norm_num at hz
  · rintro rfl
    exact ⟨Or.inl rfl, by norm_num⟩

/-- In the sphere with three punctures, realised as the plane without `0` and `1`, the circles
of radius `1 / 4` about `0` and about `1` and the circle of radius `3` about `0` form a
peripheral simple diagram with three loops, one around each puncture. -/
theorem isPeripheralSimpleDiagram_thrice_punctured_sphere_three_circles :
    IsPeripheralSimpleDiagram
      ({x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 4)} ∪
        {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (1 : ℂ) (1 / 4)} ∪
        {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (0 : ℂ) 3}) := by
  have hU : ({z : ℂ | z ≠ 0 ∧ z ≠ 1}ᶜ).Finite :=
    compl_setOf_ne_zero_and_ne_one ▸ (finite_singleton (1 : ℂ)).insert 0
  have hS0 : sphere (0 : ℂ) (1 / 4) ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  have hS1 : sphere (1 : ℂ) (1 / 4) ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    intro z hz
    rw [mem_sphere_iff_norm] at hz
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  have hS3 : sphere (0 : ℂ) 3 ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  have h0 : IsPeripheralSimpleDiagram
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 4)} := by
    rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU (by norm_num) hS0,
      compl_setOf_ne_zero_and_ne_one]
    refine Or.inl ⟨0, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨rfl | rfl, hz⟩
      · rfl
      · norm_num at hz
    · rintro rfl
      exact ⟨Or.inl rfl, by norm_num⟩
  have h1 : IsPeripheralSimpleDiagram
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (1 : ℂ) (1 / 4)} := by
    rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU (by norm_num) hS1,
      compl_setOf_ne_zero_and_ne_one]
    refine Or.inl ⟨1, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ball]
    constructor
    · rintro ⟨rfl | rfl, hz⟩
      · rw [dist_zero_left] at hz
        norm_num at hz
      · rfl
    · rintro rfl
      exact ⟨Or.inr rfl, by norm_num⟩
  have h3 : IsPeripheralSimpleDiagram
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1} | (x : ℂ) ∈ sphere (0 : ℂ) 3} := by
    rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU (by norm_num) hS3,
      compl_setOf_ne_zero_and_ne_one]
    refine Or.inr ⟨⟨0, Or.inl rfl⟩, ?_⟩
    rintro z (rfl | rfl) <;> rw [mem_ball, dist_zero_right] <;> norm_num
  refine (h0.union h1 ?_).union h3 ?_
  · refine disjoint_left.2 fun x hx hx' => ?_
    have e0 : ‖(x : ℂ)‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hx
    have e1 : ‖(x : ℂ) - 1‖ = 1 / 4 := mem_sphere_iff_norm.1 hx'
    have h2 : ‖(x : ℂ) - ((x : ℂ) - 1)‖ = 1 := by simp
    have := norm_sub_le (x : ℂ) ((x : ℂ) - 1)
    rw [h2, e0, e1] at this
    norm_num at this
  · refine disjoint_left.2 fun x hx hx' => ?_
    have e3 : ‖(x : ℂ)‖ = 3 := mem_sphere_zero_iff_norm.1 hx'
    rcases hx with hx | hx
    · have e0 : ‖(x : ℂ)‖ = 1 / 4 := mem_sphere_zero_iff_norm.1 hx
      rw [e3] at e0
      norm_num at e0
    · have e1 : ‖(x : ℂ) - 1‖ = 1 / 4 := mem_sphere_iff_norm.1 hx
      have := norm_sub_norm_le (x : ℂ) 1
      rw [e3, e1] at this
      norm_num at this

/-- A loop that is not peripheral: in the sphere with four punctures, realised as the plane
without `0`, `1` and `3`, the circle of radius `2` about `0` separates the punctures `0`, `1`
from `3` and the point at infinity.  It is a simple diagram, and it is not a peripheral simple
diagram. -/
theorem not_isPeripheralSimpleDiagram_four_punctured_sphere :
    IsMulticurve {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) 2} ∧
      ¬ IsPeripheralSimpleDiagram
        {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) 2} := by
  have hU : ({z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ).Finite :=
    compl_setOf_ne_zero_and_ne_one_and_ne_three ▸
      ((finite_singleton (3 : ℂ)).insert 1).insert 0
  have hS : sphere (0 : ℂ) 2 ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  constructor
  · refine (isSimpleClosedCurve_round_circle two_pos hS).isMulticurve fun hb => ?_
    exact ((boundsDisk_round_circle_iff two_pos hS).1 hb (mem_closedBall_self zero_le_two)).1 rfl
  · rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU two_pos hS,
      compl_setOf_ne_zero_and_ne_one_and_ne_three]
    have h0 : (0 : ℂ) ∈ ({0, 1, 3} : Set ℂ) ∩ ball (0 : ℂ) 2 :=
      ⟨Or.inl rfl, by rw [mem_ball, dist_self]; norm_num⟩
    have h1 : (1 : ℂ) ∈ ({0, 1, 3} : Set ℂ) ∩ ball (0 : ℂ) 2 :=
      ⟨Or.inr (Or.inl rfl), by rw [mem_ball, dist_zero_right]; norm_num⟩
    rintro (⟨v, hv⟩ | ⟨-, h⟩)
    · rw [hv] at h0 h1
      exact zero_ne_one ((mem_singleton_iff.1 h0).trans (mem_singleton_iff.1 h1).symm)
    · have hb := h (Or.inr (Or.inr rfl) : (3 : ℂ) ∈ ({0, 1, 3} : Set ℂ))
      rw [mem_ball, dist_zero_right] at hb
      norm_num at hb

/-- Every loop of a peripheral simple diagram is peripheral.  In the sphere with four
punctures, realised as the plane without `0`, `1` and `3`, the circle of radius `1 / 2` about
`0` is a peripheral simple diagram; together with the circle of radius `2` about `0` it forms a
simple diagram which is not peripheral. -/
theorem not_isPeripheralSimpleDiagram_four_punctured_sphere_two_circles :
    IsPeripheralSimpleDiagram
        {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 2)} ∧
      IsMulticurve
        ({x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 2)} ∪
          {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) 2}) ∧
      ¬ IsPeripheralSimpleDiagram
        ({x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 2)} ∪
          {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) 2}) := by
  have hU : ({z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3}ᶜ).Finite :=
    compl_setOf_ne_zero_and_ne_one_and_ne_three ▸
      ((finite_singleton (3 : ℂ)).insert 1).insert 0
  have hS : sphere (0 : ℂ) (1 / 2) ⊆ {z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} := by
    intro z hz
    rw [mem_sphere_zero_iff_norm] at hz
    refine ⟨?_, ?_, ?_⟩ <;> rintro rfl <;> norm_num at hz
  have hd : Disjoint
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 2)}
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) 2} := by
    refine disjoint_left.2 fun x hx hx' => ?_
    have e0 : ‖(x : ℂ)‖ = 1 / 2 := mem_sphere_zero_iff_norm.1 hx
    have e2 : ‖(x : ℂ)‖ = 2 := mem_sphere_zero_iff_norm.1 hx'
    rw [e2] at e0
    norm_num at e0
  have h0 : IsPeripheralSimpleDiagram
      {x : ↥{z : ℂ | z ≠ 0 ∧ z ≠ 1 ∧ z ≠ 3} | (x : ℂ) ∈ sphere (0 : ℂ) (1 / 2)} := by
    rw [Surface.isPeripheralSimpleDiagram_round_circle_iff hU (by norm_num) hS,
      compl_setOf_ne_zero_and_ne_one_and_ne_three]
    refine Or.inl ⟨0, ?_⟩
    ext z
    simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff, mem_ball, dist_zero_right]
    constructor
    · rintro ⟨rfl | rfl | rfl, hz⟩
      · rfl
      · norm_num at hz
      · norm_num at hz
    · rintro rfl
      exact ⟨Or.inl rfl, by norm_num⟩
  refine ⟨h0, h0.isMulticurve.union not_isPeripheralSimpleDiagram_four_punctured_sphere.1 hd,
    fun h => ?_⟩
  exact not_isPeripheralSimpleDiagram_four_punctured_sphere.2
    ((Surface.isPeripheralSimpleDiagram_union_iff
      (isClosed_sphere.preimage continuous_subtype_val)
      (isClosed_sphere.preimage continuous_subtype_val) hd).1 h).2

end Surface.PeripheralSimpleDiagramSanity
