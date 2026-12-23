import Canon.Lemmas.Topology.ClassifyingSpacePoints
import Canon.Lemmas.Topology.GraphOfGroupsSpace
import Canon.Topology.GraphOfGroupsSpace
import Canon.Topology.MappingCylinder
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.GroupTheory.FreeGroup.Basic
import Mathlib.Topology.Instances.Int

/-!
# Tests for the space of a graph of groups
-/

namespace GraphOfGroupsSpace

universe u

open unitInterval

section General

variable {V E : Type u} (t h : E → V) (G : V → Type u) [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, DiscreteTopology (G v)] (φ : ∀ e, G (t e) →* G (h e))

/-! ### The gluing -/

/-- The end at `0` of the cylinder of an edge is the vertex space of its tail. -/
theorem cylinderMap_apply_zero (e : E) (x : ClassifyingSpace (G (t e))) :
    cylinderMap t h G φ e (x, 0) = vertexMap t h G φ (t e) x :=
  cylinderMap_zero e x

/-- The end at `1` of the cylinder of an edge `e` is glued to the vertex space of its head by
the map `Bφ_e` of classifying spaces. -/
theorem cylinderMap_apply_one (e : E) (x : ClassifyingSpace (G (t e))) :
    cylinderMap t h G φ e (x, 1) = vertexMap t h G φ (h e)
      (ClassifyingSpace.map ⟨φ e, continuous_of_discreteTopology⟩ x) :=
  cylinderMap_one e x

/-- In the bar notation: the point with coordinate `x` of the simplex `[g₁ | ⋯ | gₙ]` at the end
`1` of the cylinder of `e` is the point with coordinate `x` of `[φ_e g₁ | ⋯ | φ_e gₙ]` in the
vertex space of the head of `e`. -/
theorem cylinderMap_apply_one_bar (e : E) {n : ℕ} (g : Fin n → G (t e))
    (x : stdSimplex ℝ (Fin (n + 1))) :
    cylinderMap t h G φ e (ClassifyingSpace.bar g x, 1) =
      vertexMap t h G φ (h e) (ClassifyingSpace.bar (φ e ∘ g) x) :=
  (cylinderMap_one e _).trans (congrArg (vertexMap t h G φ (h e))
    (ClassifyingSpace.map_bar_apply ⟨φ e, continuous_of_discreteTopology⟩ g x))

/-- The cylinder of an edge `e` and the vertex space of its head make up the mapping cylinder of
`Bφ_e`: the mapping cylinder maps to the space of the graph of groups, by the cylinder of `e` on
its cylinder and by the inclusion of the vertex space on its end. -/
theorem exists_mappingCylinder_map (e : E) :
    ∃ m : C(MappingCylinder (ClassifyingSpace.map
        (⟨φ e, continuous_of_discreteTopology⟩ : G (t e) →ₜ* G (h e))),
        GraphOfGroupsSpace t h G φ),
      (∀ (s : I) (x : ClassifyingSpace (G (t e))),
        m (Quot.mk _ (Sum.inl (s, x))) = cylinderMap t h G φ e (x, s)) ∧
      ∀ y : ClassifyingSpace (G (h e)), m (Quot.mk _ (Sum.inr y)) = vertexMap t h G φ (h e) y := by
  refine ⟨⟨Quot.lift (Sum.elim (fun p ↦ cylinderMap t h G φ e (p.2, p.1))
    (fun y ↦ vertexMap t h G φ (h e) y)) ?_, ?_⟩, fun s x ↦ rfl, fun y ↦ rfl⟩
  · rintro _ _ ⟨x, rfl, rfl⟩
    exact cylinderMap_one e x
  · exact continuous_quot_lift _ (continuous_sum_dom.2
      ⟨(cylinderMap t h G φ e).continuous.comp (continuous_snd.prodMk continuous_fst),
        (vertexMap t h G φ (h e)).continuous⟩)

/-! ### The points -/

/-- Points of vertex spaces are equal in `BΓ` only if they are the same point of the same vertex
space. -/
theorem vertexMap_eq_iff {v w : V} (x : ClassifyingSpace (G v)) (y : ClassifyingSpace (G w)) :
    vertexMap t h G φ v x = vertexMap t h G φ w y ↔
      (⟨v, x⟩ : Σ v, ClassifyingSpace (G v)) = ⟨w, y⟩ :=
  vertexMap_eq_vertexMap_iff

/-- The vertex spaces of different vertices are disjoint. -/
theorem vertexMap_ne_of_ne {v w : V} (hvw : v ≠ w) (x : ClassifyingSpace (G v))
    (y : ClassifyingSpace (G w)) : vertexMap t h G φ v x ≠ vertexMap t h G φ w y :=
  fun e ↦ hvw (congrArg Sigma.fst (vertexMap_eq_vertexMap_iff.1 e))

/-- Away from its two ends, the cylinder of an edge is embedded: points at heights strictly
between `0` and `1` are equal in `BΓ` only if they are the same point of the same cylinder. -/
theorem cylinderMap_eq_iff {e e' : E} (x : ClassifyingSpace (G (t e)))
    (x' : ClassifyingSpace (G (t e'))) {s s' : I} (h0 : s ≠ 0) (h1 : s ≠ 1) (h0' : s' ≠ 0)
    (h1' : s' ≠ 1) :
    cylinderMap t h G φ e (x, s) = cylinderMap t h G φ e' (x', s') ↔
      (⟨e, x, s⟩ : Σ e, ClassifyingSpace (G (t e)) × I) = ⟨e', x', s'⟩ :=
  cylinderMap_eq_cylinderMap_iff h0 h1 h0' h1'

/-- Away from its two ends, the cylinder of an edge meets no vertex space. -/
theorem cylinderMap_ne_vertexMap_of_ne {e : E} (x : ClassifyingSpace (G (t e))) {s : I}
    (h0 : s ≠ 0) (h1 : s ≠ 1) (v : V) (y : ClassifyingSpace (G v)) :
    cylinderMap t h G φ e (x, s) ≠ vertexMap t h G φ v y :=
  cylinderMap_ne_vertexMap x h0 h1 v y

/-- The vertex spaces and the cylinders cover `BΓ`. -/
theorem exists_vertexMap_or_cylinderMap (p : GraphOfGroupsSpace t h G φ) :
    (∃ (v : V) (x : ClassifyingSpace (G v)), vertexMap t h G φ v x = p) ∨
      ∃ (e : E) (x : ClassifyingSpace (G (t e))) (s : I),
        s ≠ 0 ∧ s ≠ 1 ∧ cylinderMap t h G φ e (x, s) = p :=
  exists_vertexMap_or_cylinderMap_eq p

/-! ### The topology -/

/-- `BΓ` carries the quotient topology: a subset is open exactly when its traces on the vertex
spaces and on the cylinders are open. -/
theorem isOpen_iff_preimage (U : Set (GraphOfGroupsSpace t h G φ)) :
    IsOpen U ↔ (∀ v, IsOpen (vertexMap t h G φ v ⁻¹' U)) ∧
      ∀ e, IsOpen (cylinderMap t h G φ e ⁻¹' U) :=
  isOpen_iff U

/-- Every vertex space `BG_v` is a closed subspace of `BΓ`. -/
theorem vertexMap_isClosedEmbedding (v : V) :
    Topology.IsClosedEmbedding (vertexMap t h G φ v) :=
  isClosedEmbedding_vertexMap v

/-- Over a connected graph, the case of the source, `BΓ` is path connected. -/
theorem pathConnectedSpace [Nonempty V]
    (hc : ∀ v w, Relation.EqvGen (fun a b ↦ ∃ e, t e = a ∧ h e = b) v w) :
    PathConnectedSpace (GraphOfGroupsSpace t h G φ) :=
  pathConnectedSpace_of_connected hc

end General

/-! ### Examples -/

/-- Over the graph with two vertices and no edge, which is not connected, the space is not
connected. -/
theorem not_connectedSpace_two_vertices :
    ¬ ConnectedSpace (GraphOfGroupsSpace (V := Bool) (E := PEmpty) PEmpty.elim PEmpty.elim
      (fun _ ↦ Unit) fun e ↦ e.elim) := by
  intro hconn
  let f : GraphOfGroupsSpace (V := Bool) (E := PEmpty) PEmpty.elim PEmpty.elim
      (fun _ ↦ Unit) (fun e ↦ e.elim) → Bool :=
    Quot.lift (Sum.elim (fun p ↦ p.1) fun q ↦ q.1.elim) (by
      rintro _ _ ⟨e, _⟩
      exact e.elim)
  have hf : Continuous f := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_sigma fun _ ↦ continuous_const, continuous_sigma fun e ↦ e.elim⟩)
  have e := PreconnectedSpace.constant hconn.toPreconnectedSpace hf
    (x := vertexMap _ _ _ _ false (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1))))
    (y := vertexMap _ _ _ _ true (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1))))
  exact Bool.false_ne_true e

/-- Over the graph with one vertex and no edge, the space is the classifying space of the
vertex group. -/
theorem nonempty_homeomorph_classifyingSpace (Γ : Type u) [Group Γ] [TopologicalSpace Γ]
    [DiscreteTopology Γ] :
    Nonempty (GraphOfGroupsSpace (V := PUnit.{u + 1}) (E := PEmpty.{u + 1}) PEmpty.elim
      PEmpty.elim (fun _ ↦ Γ) (fun e ↦ e.elim) ≃ₜ ClassifyingSpace Γ) := by
  let ι := vertexMap (V := PUnit.{u + 1}) (E := PEmpty.{u + 1}) PEmpty.elim PEmpty.elim
    (fun _ ↦ Γ) (fun e ↦ e.elim) PUnit.unit
  exact ⟨{
    toFun := Quot.lift (Sum.elim (fun p ↦ p.2) fun q ↦ q.1.elim) (by
      rintro _ _ ⟨e, _⟩
      exact e.elim)
    invFun := ι
    left_inv := fun p ↦ by
      induction p using Quot.ind with | _ a => ?_
      rcases a with ⟨⟨⟩, y⟩ | ⟨e, _⟩
      · rfl
      · exact e.elim
    right_inv := fun _ ↦ rfl
    continuous_toFun := continuous_quot_lift _ (continuous_sum_dom.2
      ⟨continuous_sigma fun _ ↦ continuous_id, continuous_sigma fun e ↦ e.elim⟩)
    continuous_invFun := ι.continuous }⟩

/-- Over the graph with one vertex and one loop, all groups trivial, the space is a circle. -/
theorem nonempty_homeomorph_addCircle :
    Nonempty (GraphOfGroupsSpace (V := Unit) (E := Unit) id id (fun _ ↦ Unit)
      (fun _ ↦ MonoidHom.id Unit) ≃ₜ AddCircle (1 : ℝ)) := by
  let c := cylinderMap (V := Unit) (E := Unit) id id (fun _ ↦ Unit) (fun _ ↦ MonoidHom.id Unit) ()
  have : CompactSpace (GraphOfGroupsSpace (V := Unit) (E := Unit) id id (fun _ ↦ Unit)
      (fun _ ↦ MonoidHom.id Unit)) := Quot.compactSpace
  let f : GraphOfGroupsSpace (V := Unit) (E := Unit) id id (fun _ ↦ Unit)
      (fun _ ↦ MonoidHom.id Unit) → AddCircle (1 : ℝ) :=
    Quot.lift (Sum.elim (fun _ ↦ 0) fun q ↦ ((q.2.2 : ℝ) : AddCircle (1 : ℝ))) (by
      rintro _ _ ⟨e, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · exact AddCircle.coe_period 1)
  have hf : Continuous f := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_const, continuous_sigma fun _ ↦
      (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_subtype_val.comp continuous_snd)⟩)
  have key : ∀ p, ∃ x, ∃ s : I, s ≠ 1 ∧ c (x, s) = p := by
    intro p
    rcases exists_vertexMap_or_cylinderMap_eq p with ⟨v, x, rfl⟩ | ⟨e, x, s, -, h1, rfl⟩
    · exact ⟨x, 0, zero_ne_one, cylinderMap_zero (t := id) (h := id) (G := fun _ ↦ Unit)
        (φ := fun _ ↦ MonoidHom.id Unit) () x⟩
    · exact ⟨x, s, h1, rfl⟩
  have hmem : ∀ s : I, s ≠ 1 → (s : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := fun s hs ↦
    ⟨s.2.1, by
      rw [zero_add]
      exact lt_of_le_of_ne s.2.2 fun e ↦ hs (Subtype.ext e)⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    obtain ⟨x, s, hs, rfl⟩ := key p
    obtain ⟨y, s', hs', rfl⟩ := key q
    have e : (s : ℝ) = s' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem s hs) (hmem s' hs')).1 hpq
    rw [Subsingleton.elim x y, Subtype.ext e]
  have hsurj : Function.Surjective f := by
    intro a
    have ha : a ∈ ((↑) : ℝ → AddCircle (1 : ℝ)) '' Set.Ico 0 (0 + 1) := by
      rw [AddCircle.coe_image_Ico_eq]
      trivial
    obtain ⟨r, ⟨hr0, hr1⟩, rfl⟩ := ha
    exact ⟨c (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1)),
      ⟨r, hr0, by linarith⟩), rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf⟩

/-- Over the graph with two vertices joined by one edge, all groups trivial, the space is a
segment. -/
theorem nonempty_homeomorph_unitInterval :
    Nonempty (GraphOfGroupsSpace (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true)
      (fun _ ↦ Unit) (fun _ ↦ MonoidHom.id Unit) ≃ₜ I) := by
  let c := cylinderMap (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ Unit)
    (fun _ ↦ MonoidHom.id Unit) ()
  have : CompactSpace (GraphOfGroupsSpace (V := Bool) (E := Unit) (fun _ ↦ false)
      (fun _ ↦ true) (fun _ ↦ Unit) (fun _ ↦ MonoidHom.id Unit)) := Quot.compactSpace
  let f : GraphOfGroupsSpace (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true)
      (fun _ ↦ Unit) (fun _ ↦ MonoidHom.id Unit) → I :=
    Quot.lift (Sum.elim (fun p ↦ if p.1 then 1 else 0) fun q ↦ q.2.2) (by
      rintro _ _ ⟨e, x, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · rfl
      · rfl)
  have hf : Continuous f := continuous_quot_lift _ (continuous_sum_dom.2
    ⟨continuous_sigma fun v ↦ by
        change Continuous fun _ ↦ (if v = true then (1 : I) else 0)
        exact continuous_const,
      continuous_sigma fun _ ↦ continuous_snd⟩)
  have key : ∀ p, ∃ x s, c (x, s) = p := by
    intro p
    rcases exists_vertexMap_or_cylinderMap_eq p with ⟨v, x, rfl⟩ | ⟨e, x, s, -, -, rfl⟩
    · cases v
      · exact ⟨x, 0, cylinderMap_zero (t := fun _ ↦ false) (h := fun _ ↦ true)
          (G := fun _ ↦ Unit) (φ := fun _ ↦ MonoidHom.id Unit) () x⟩
      · exact ⟨ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1)), 1,
          (cylinderMap_one (t := fun _ ↦ false) (h := fun _ ↦ true) (G := fun _ ↦ Unit)
            (φ := fun _ ↦ MonoidHom.id Unit) () _).trans
            (congrArg _ (Subsingleton.elim _ _))⟩
    · exact ⟨x, s, rfl⟩
  have hinj : Function.Injective f := by
    intro p q hpq
    obtain ⟨x, s, rfl⟩ := key p
    obtain ⟨y, s', rfl⟩ := key q
    have e : s = s' := hpq
    rw [Subsingleton.elim x y, e]
  have hsurj : Function.Surjective f := fun s ↦
    ⟨c (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1)), s), rfl⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f ⟨hinj, hsurj⟩) hf⟩

/-- In the segment, the end at `0` of the cylinder of the edge is the vertex at its tail. -/
theorem cylinderMap_zero_segment :
    cylinderMap (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ Unit)
        (fun _ ↦ MonoidHom.id Unit) ()
        (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1)), 0) =
      vertexMap (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ Unit)
        (fun _ ↦ MonoidHom.id Unit) false
        (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1))) :=
  cylinderMap_zero () _

/-- In the segment, the end at `1` of the cylinder of the edge is the vertex at its head. -/
theorem cylinderMap_one_segment :
    cylinderMap (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ Unit)
        (fun _ ↦ MonoidHom.id Unit) ()
        (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1)), 1) =
      vertexMap (V := Bool) (E := Unit) (fun _ ↦ false) (fun _ ↦ true) (fun _ ↦ Unit)
        (fun _ ↦ MonoidHom.id Unit) true
        (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1))) :=
  (cylinderMap_one () _).trans (congrArg _ (Subsingleton.elim _ _))

/-- For the identity of `ℤ` along a loop, the cylinder over the loop `[1]` of `Bℤ` ends on that
same loop. -/
theorem cylinderMap_one_int :
    cylinderMap (V := Unit) (E := Unit) id id (fun _ ↦ Multiplicative ℤ)
        (fun _ ↦ MonoidHom.id (Multiplicative ℤ)) ()
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1]
          (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)), 1) =
      vertexMap (V := Unit) (E := Unit) id id (fun _ ↦ Multiplicative ℤ)
        (fun _ ↦ MonoidHom.id (Multiplicative ℤ)) ()
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1]
          (stdSimplex.barycenter : stdSimplex ℝ (Fin 2))) :=
  cylinderMap_apply_one_bar (V := Unit) (E := Unit) id id (fun _ ↦ Multiplicative ℤ)
    (fun _ ↦ MonoidHom.id (Multiplicative ℤ)) () ![Multiplicative.ofAdd 1] stdSimplex.barycenter

/-! ### The graphs of groups of the examples of the source -/

section Amalgam

/-- The vertex groups of the graph of groups `A ← C → B`: the group `C` at the middle vertex
`none`, the groups `A` and `B` at the outer vertices `some false` and `some true`. -/
abbrev amalgamGroup (A B C : Type) : Option Bool → Type
  | none => C
  | some false => A
  | some true => B

variable (A B C : Type) [Group A] [Group B] [Group C] [TopologicalSpace A] [TopologicalSpace B]
  [TopologicalSpace C] [DiscreteTopology A] [DiscreteTopology B] [DiscreteTopology C]

instance amalgamGroup.instGroup : ∀ v, Group (amalgamGroup A B C v)
  | none => inferInstanceAs (Group C)
  | some false => inferInstanceAs (Group A)
  | some true => inferInstanceAs (Group B)

instance amalgamGroup.instTopologicalSpace : ∀ v, TopologicalSpace (amalgamGroup A B C v)
  | none => inferInstanceAs (TopologicalSpace C)
  | some false => inferInstanceAs (TopologicalSpace A)
  | some true => inferInstanceAs (TopologicalSpace B)

instance amalgamGroup.instDiscreteTopology : ∀ v, DiscreteTopology (amalgamGroup A B C v)
  | none => inferInstanceAs (DiscreteTopology C)
  | some false => inferInstanceAs (DiscreteTopology A)
  | some true => inferInstanceAs (DiscreteTopology B)

variable {A B C}

/-- The homomorphisms of the graph of groups `A ← C → B`: `f` along the edge `false` and `g`
along the edge `true`, both from the middle vertex. -/
abbrev amalgamHom (f : C →* A) (g : C →* B) :
    ∀ e : Bool, amalgamGroup A B C none →* amalgamGroup A B C (some e)
  | false => f
  | true => g

/-- The space of the graph of groups `A ← C → B` of the source is path connected. -/
theorem pathConnectedSpace_amalgam (f : C →* A) (g : C →* B) :
    PathConnectedSpace (GraphOfGroupsSpace (fun _ ↦ none) some (amalgamGroup A B C)
      (amalgamHom f g)) := by
  have key : ∀ v : Option Bool,
      Relation.EqvGen (fun a b ↦ ∃ e : Bool, (fun _ ↦ none) e = a ∧ some e = b) none v := by
    rintro (_ | e)
    · exact .refl _
    · exact .rel _ _ ⟨e, rfl, rfl⟩
  exact pathConnectedSpace_of_connected fun v w ↦ ((key v).symm _ _).trans _ _ _ (key w)

/-- In the space of `A ← C → B`, the cylinders of the two edges have the end at `0` in common,
in the vertex space `BC`; the one ends at `1` in the vertex space `BA`, along `Bf`, and the other
in the vertex space `BB`, along `Bg`. -/
theorem cylinderMap_amalgam (f : C →* A) (g : C →* B) {n : ℕ} (c : Fin n → C)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    cylinderMap (fun _ ↦ none) some (amalgamGroup A B C) (amalgamHom f g) false
        (ClassifyingSpace.bar c x, 0) =
      cylinderMap (fun _ ↦ none) some (amalgamGroup A B C) (amalgamHom f g) true
        (ClassifyingSpace.bar c x, 0) ∧
    cylinderMap (fun _ ↦ none) some (amalgamGroup A B C) (amalgamHom f g) false
        (ClassifyingSpace.bar c x, 1) =
      vertexMap (fun _ ↦ none) some (amalgamGroup A B C) (amalgamHom f g) (some false)
        (ClassifyingSpace.bar (f ∘ c) x) ∧
    cylinderMap (fun _ ↦ none) some (amalgamGroup A B C) (amalgamHom f g) true
        (ClassifyingSpace.bar c x, 1) =
      vertexMap (fun _ ↦ none) some (amalgamGroup A B C) (amalgamHom f g) (some true)
        (ClassifyingSpace.bar (g ∘ c) x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cylinderMap_zero false _).trans (cylinderMap_zero true _).symm
  · exact (cylinderMap_one false _).trans (congrArg _
      (ClassifyingSpace.map_bar_apply ⟨f, continuous_of_discreteTopology⟩ c x))
  · exact (cylinderMap_one true _).trans (congrArg _
      (ClassifyingSpace.map_bar_apply ⟨g, continuous_of_discreteTopology⟩ c x))

/-- The graph of groups `ℤ ← ℤ → ℤ` of the source, with multiplication by `m` and by `n` along
the edges: the cylinders over the loop `[1]` of the middle vertex space end on the loop `[m]` of
one outer vertex space and on the loop `[n]` of the other. -/
theorem cylinderMap_one_torusKnot (m n : ℤ) (x : stdSimplex ℝ (Fin 2)) :
    cylinderMap (fun _ ↦ none) some
        (amalgamGroup (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ))
        (amalgamHom (zpowGroupHom m) (zpowGroupHom n)) false
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1] x, 1) =
      vertexMap (fun _ ↦ none) some
        (amalgamGroup (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ))
        (amalgamHom (zpowGroupHom m) (zpowGroupHom n)) (some false)
        (ClassifyingSpace.bar ![Multiplicative.ofAdd m] x) ∧
    cylinderMap (fun _ ↦ none) some
        (amalgamGroup (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ))
        (amalgamHom (zpowGroupHom m) (zpowGroupHom n)) true
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1] x, 1) =
      vertexMap (fun _ ↦ none) some
        (amalgamGroup (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ))
        (amalgamHom (zpowGroupHom m) (zpowGroupHom n)) (some true)
        (ClassifyingSpace.bar ![Multiplicative.ofAdd n] x) := by
  have e : ∀ k : ℤ, (zpowGroupHom k : Multiplicative ℤ →* Multiplicative ℤ) ∘
      ![Multiplicative.ofAdd 1] = ![Multiplicative.ofAdd k] := fun k ↦ funext fun i ↦ by
    fin_cases i
    change (Multiplicative.ofAdd (1 : ℤ)) ^ k = Multiplicative.ofAdd k
    rw [← ofAdd_zsmul, smul_eq_mul, mul_one]
  have key := cylinderMap_amalgam (zpowGroupHom m : Multiplicative ℤ →* Multiplicative ℤ)
    (zpowGroupHom n) ![Multiplicative.ofAdd 1] x
  rw [e m, e n] at key
  exact key.2

/-- In the space of `ℤ ← ℤ → ℤ` for the trefoil knot, `m = 2` and `n = 3`, the cylinder over the
loop `[1]` of the middle vertex space ends, in the first outer vertex space, on the loop `[k]`
only for `k = 2`. -/
theorem cylinderMap_one_trefoil_iff (k : ℤ) :
    cylinderMap (fun _ ↦ none) some
        (amalgamGroup (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ))
        (amalgamHom (zpowGroupHom 2) (zpowGroupHom 3)) false
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1]
          (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)), 1) =
      vertexMap (fun _ ↦ none) some
        (amalgamGroup (Multiplicative ℤ) (Multiplicative ℤ) (Multiplicative ℤ))
        (amalgamHom (zpowGroupHom 2) (zpowGroupHom 3)) (some false)
        (ClassifyingSpace.bar ![Multiplicative.ofAdd k]
          (stdSimplex.barycenter : stdSimplex ℝ (Fin 2))) ↔ k = 2 := by
  rw [(cylinderMap_one_torusKnot 2 3 stdSimplex.barycenter).1]
  constructor
  · intro e
    have e' := vertexMap_injective _ e
    have hb : ∀ i : Fin 2, 0 < (stdSimplex.barycenter : stdSimplex ℝ (Fin 2)) i := fun i ↦ by
      change 0 < ((Fintype.card (Fin 2) : ℝ))⁻¹
      simp
    exact (Multiplicative.ofAdd.injective
      (ClassifyingSpace.eq_of_bar_singleton_eq (hb 0) (hb 1) e')).symm
  · rintro rfl
    rfl

open scoped commutatorElement in
/-- The boundary word `[a₁, b₁] ⋯ [a_k, b_k]` of the free group on `a₁, b₁, …, a_k, b_k`. -/
abbrev boundaryWord (k : ℕ) : FreeGroup (Fin k × Bool) :=
  (List.ofFn fun i : Fin k ↦ ⁅FreeGroup.of (i, false), FreeGroup.of (i, true)⁆).prod

/-- The free groups are taken with the discrete topology. -/
local instance (α : Type) : TopologicalSpace (FreeGroup α) := ⊥

local instance (α : Type) : DiscreteTopology (FreeGroup α) := ⟨rfl⟩

/-- The graph of groups `F₁ ← ℤ → F₂` of the source's surface example, of free groups of ranks
`2k` and `2l` with the generator of `ℤ` sent to the two boundary words: the cylinders over the
loop `[1]` of the middle vertex space end on the loops of the boundary words. -/
theorem cylinderMap_one_surface (k l : ℕ) (x : stdSimplex ℝ (Fin 2)) :
    cylinderMap (fun _ ↦ none) some
        (amalgamGroup (FreeGroup (Fin k × Bool)) (FreeGroup (Fin l × Bool)) (Multiplicative ℤ))
        (amalgamHom (zpowersHom _ (boundaryWord k)) (zpowersHom _ (boundaryWord l))) false
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1] x, 1) =
      vertexMap (fun _ ↦ none) some
        (amalgamGroup (FreeGroup (Fin k × Bool)) (FreeGroup (Fin l × Bool)) (Multiplicative ℤ))
        (amalgamHom (zpowersHom _ (boundaryWord k)) (zpowersHom _ (boundaryWord l))) (some false)
        (ClassifyingSpace.bar ![boundaryWord k] x) ∧
    cylinderMap (fun _ ↦ none) some
        (amalgamGroup (FreeGroup (Fin k × Bool)) (FreeGroup (Fin l × Bool)) (Multiplicative ℤ))
        (amalgamHom (zpowersHom _ (boundaryWord k)) (zpowersHom _ (boundaryWord l))) true
        (ClassifyingSpace.bar ![Multiplicative.ofAdd 1] x, 1) =
      vertexMap (fun _ ↦ none) some
        (amalgamGroup (FreeGroup (Fin k × Bool)) (FreeGroup (Fin l × Bool)) (Multiplicative ℤ))
        (amalgamHom (zpowersHom _ (boundaryWord k)) (zpowersHom _ (boundaryWord l))) (some true)
        (ClassifyingSpace.bar ![boundaryWord l] x) := by
  have e : ∀ {F : Type} [Group F] (w : F), (zpowersHom F w : Multiplicative ℤ →* F) ∘
      ![Multiplicative.ofAdd 1] = ![w] := fun {F} _ w ↦ funext fun i ↦ by
    fin_cases i
    change zpowersHom F w (Multiplicative.ofAdd 1) = w
    rw [zpowersHom_apply, toAdd_ofAdd, zpow_one]
  have key := cylinderMap_amalgam (zpowersHom _ (boundaryWord k))
    (zpowersHom _ (boundaryWord l)) ![Multiplicative.ofAdd 1] x
  rw [e, e] at key
  exact key.2

end Amalgam

section HNN

variable {A C : Type} [Group A] [Group C] [TopologicalSpace A] [TopologicalSpace C]
  [DiscreteTopology A] [DiscreteTopology C]

/-- The vertex groups of the graph of groups of an HNN extension: the group `C` at the vertex
`false` and the group `A` at the vertex `true`. -/
abbrev hnnGroup (A C : Type) : Bool → Type
  | false => C
  | true => A

instance hnnGroup.instGroup : ∀ v, Group (hnnGroup A C v)
  | false => inferInstanceAs (Group C)
  | true => inferInstanceAs (Group A)

instance hnnGroup.instTopologicalSpace : ∀ v, TopologicalSpace (hnnGroup A C v)
  | false => inferInstanceAs (TopologicalSpace C)
  | true => inferInstanceAs (TopologicalSpace A)

instance hnnGroup.instDiscreteTopology : ∀ v, DiscreteTopology (hnnGroup A C v)
  | false => inferInstanceAs (DiscreteTopology C)
  | true => inferInstanceAs (DiscreteTopology A)

/-- The homomorphisms of the graph of groups of an HNN extension: `ϕ` along the edge `false` and
`ψ` along the edge `true`, both from the vertex of `C` to the vertex of `A`. -/
abbrev hnnHom (ϕ ψ : C →* A) : Bool → (hnnGroup A C false →* hnnGroup A C true)
  | false => ϕ
  | true => ψ

/-- The space of the graph of groups of an HNN extension, the two edges from the vertex of `C`
to the vertex of `A` with the homomorphisms `ϕ` and `ψ`, is path connected. -/
theorem pathConnectedSpace_hnn (ϕ ψ : C →* A) :
    PathConnectedSpace (GraphOfGroupsSpace (fun _ : Bool ↦ false) (fun _ ↦ true) (hnnGroup A C)
      (hnnHom ϕ ψ)) := by
  have key : ∀ v : Bool,
      Relation.EqvGen (fun a b ↦ ∃ e : Bool, (fun _ ↦ false) e = a ∧ (fun _ ↦ true) e = b)
        false v := by
    rintro (_ | _)
    · exact .refl _
    · exact .rel _ _ ⟨false, rfl, rfl⟩
  exact pathConnectedSpace_of_connected fun v w ↦ ((key v).symm _ _).trans _ _ _ (key w)

/-- In the space of the graph of groups of an HNN extension, the cylinders of the two edges have
the end at `0` in common, in the vertex space `BC`, and both end at `1` in the vertex space
`BA`, the one along `Bϕ` and the other along `Bψ`. -/
theorem cylinderMap_hnn (ϕ ψ : C →* A) {n : ℕ} (c : Fin n → C)
    (x : stdSimplex ℝ (Fin (n + 1))) :
    cylinderMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) false
        (ClassifyingSpace.bar c x, 0) =
      cylinderMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) true
        (ClassifyingSpace.bar c x, 0) ∧
    cylinderMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) false
        (ClassifyingSpace.bar c x, 1) =
      vertexMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) true
        (ClassifyingSpace.bar (ϕ ∘ c) x) ∧
    cylinderMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) true
        (ClassifyingSpace.bar c x, 1) =
      vertexMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) true
        (ClassifyingSpace.bar (ψ ∘ c) x) := by
  refine ⟨?_, ?_, ?_⟩
  · exact (cylinderMap_zero false _).trans (cylinderMap_zero true _).symm
  · exact (cylinderMap_one false _).trans (congrArg _
      (ClassifyingSpace.map_bar_apply ⟨ϕ, continuous_of_discreteTopology⟩ c x))
  · exact (cylinderMap_one true _).trans (congrArg _
      (ClassifyingSpace.map_bar_apply ⟨ψ, continuous_of_discreteTopology⟩ c x))

/-- For a monomorphism `ϕ`, as in the source, the cylinders over different loops `[c]` and `[c']`
of `BC` stay apart at the end `1`, away from the end points of the loops. -/
theorem eq_of_cylinderMap_one_hnn_eq (ϕ ψ : C →* A) (hϕ : Function.Injective ϕ) {c c' : C}
    {x : stdSimplex ℝ (Fin 2)} (h0 : 0 < x 0) (h1 : 0 < x 1)
    (e : cylinderMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) false
        (ClassifyingSpace.bar ![c] x, 1) =
      cylinderMap (fun _ ↦ false) (fun _ ↦ true) (hnnGroup A C) (hnnHom ϕ ψ) false
        (ClassifyingSpace.bar ![c'] x, 1)) : c = c' := by
  rw [(cylinderMap_hnn ϕ ψ ![c] x).2.1, (cylinderMap_hnn ϕ ψ ![c'] x).2.1] at e
  have e' := vertexMap_injective _ e
  have hc : ∀ d : C, ϕ ∘ ![d] = ![ϕ d] := fun d ↦ funext fun i ↦ by
    fin_cases i
    rfl
  rw [hc, hc] at e'
  exact hϕ (ClassifyingSpace.eq_of_bar_singleton_eq h0 h1 e')

end HNN

section Star

variable {ι : Type} (H : ι → Type) [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, DiscreteTopology (H i)]

/-- The vertex groups of a star graph with trivial central vertex group: the trivial group at
the centre `none` and the group `H i` at the outer vertex `some i`. -/
abbrev starGroup {ι : Type} (H : ι → Type) : Option ι → Type
  | none => Unit
  | some i => H i

instance starGroup.instGroup : ∀ v, Group (starGroup H v)
  | none => inferInstanceAs (Group Unit)
  | some i => inferInstanceAs (Group (H i))

instance starGroup.instTopologicalSpace : ∀ v, TopologicalSpace (starGroup H v)
  | none => inferInstanceAs (TopologicalSpace Unit)
  | some i => inferInstanceAs (TopologicalSpace (H i))

instance starGroup.instDiscreteTopology : ∀ v, DiscreteTopology (starGroup H v)
  | none => inferInstanceAs (DiscreteTopology Unit)
  | some i => inferInstanceAs (DiscreteTopology (H i))

/-- The space of a star graph with trivial central vertex group, an edge from the centre to
every outer vertex, is path connected. -/
theorem pathConnectedSpace_star :
    PathConnectedSpace (GraphOfGroupsSpace (fun _ : ι ↦ none) some (starGroup H) fun _ ↦ 1) := by
  have key : ∀ v : Option ι,
      Relation.EqvGen (fun a b ↦ ∃ e : ι, (fun _ ↦ none) e = a ∧ some e = b) none v := by
    rintro (_ | e)
    · exact .refl _
    · exact .rel _ _ ⟨e, rfl, rfl⟩
  exact pathConnectedSpace_of_connected fun v w ↦ ((key v).symm _ _).trans _ _ _ (key w)

/-- In the space of a star graph with trivial central vertex group, the cylinder of every edge
is a segment: it runs from the one point of the central vertex space to the vertex of the
classifying space `BH_i` at the outer end of the edge. -/
theorem cylinderMap_star (i j : ι) (x y : ClassifyingSpace Unit) :
    cylinderMap (fun _ : ι ↦ none) some (starGroup H) (fun _ ↦ 1) i (x, 0) =
      cylinderMap (fun _ : ι ↦ none) some (starGroup H) (fun _ ↦ 1) j (y, 0) ∧
    ∀ s : I, cylinderMap (fun _ : ι ↦ none) some (starGroup H) (fun _ ↦ 1) i (x, s) =
      cylinderMap (fun _ : ι ↦ none) some (starGroup H) (fun _ ↦ 1) i (y, s) ∧
    cylinderMap (fun _ : ι ↦ none) some (starGroup H) (fun _ ↦ 1) i (x, 1) =
      vertexMap (fun _ : ι ↦ none) some (starGroup H) (fun _ ↦ 1) (some i)
        (ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1))) := by
  have hx : x = ClassifyingSpace.bar ![] (default : stdSimplex ℝ (Fin 1)) := Subsingleton.elim _ _
  refine ⟨?_, fun s ↦ ⟨?_, ?_⟩⟩
  · rw [Subsingleton.elim x y]
    exact (cylinderMap_zero i _).trans (cylinderMap_zero j _).symm
  · rw [Subsingleton.elim x y]
  · rw [hx]
    refine (cylinderMap_one i _).trans (congrArg _ ?_)
    refine (ClassifyingSpace.map_bar_apply ⟨1, continuous_of_discreteTopology⟩ ![]
      (default : stdSimplex ℝ (Fin 1))).trans ?_
    exact congrArg (fun g ↦ ClassifyingSpace.bar g (default : stdSimplex ℝ (Fin 1)))
      (Subsingleton.elim _ _)

end Star

end GraphOfGroupsSpace
