import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Topology.Connected.PathConnected

/-!
# Loops and components

A loop and its null-homotopies stay in one component, so a subset has no essential loops when its
components have none, and then a path connected component is simply connected. A part of a set
without essential loops has none if compact subsets of the set can be pushed into the part keeping
compact subsets of the part. A part that is closed and open in a set is injective on fundamental
groups in it.

## Main results

* `Canon.subsingleton_fundamentalGroup_of_components`
* `Canon.simplyConnectedSpace_connectedComponentIn`
* `Canon.subsingleton_fundamentalGroup_of_push`
* `Canon.fundamentalGroup_map_injective_of_relClopen`
-/

noncomputable section

open Set Filter Function Topology
open scoped unitInterval

namespace Canon

variable {X : Type*} [TopologicalSpace X] {A U V : Set X}

/-- A space all whose loops are null-homotopic has trivial fundamental groups. -/
private theorem subsingleton_of_loops {Y : Type*} [TopologicalSpace Y] {y : Y}
    (h : ∀ γ : Path y y, γ.Homotopic (Path.refl y)) : Subsingleton (FundamentalGroup Y y) := by
  refine ⟨fun p q => ?_⟩
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  exact Path.Homotopic.Quotient.eq.2 ((h γ).trans (h δ).symm)

/-- A set whose components are simply connected has no essential loops. -/
theorem subsingleton_fundamentalGroup_of_components
    (h : ∀ y ∈ A, SimplyConnectedSpace (connectedComponentIn A y)) (x : A) :
    Subsingleton (FundamentalGroup A x) := by
  have := h x x.2
  refine subsingleton_of_loops fun γ => ?_
  have hmem : ∀ t, (γ t : X) ∈ connectedComponentIn A x := fun t =>
    (isPreconnected_range (continuous_subtype_val.comp γ.continuous)).subset_connectedComponentIn
      ⟨0, congrArg Subtype.val γ.source⟩
      (range_subset_iff.2 fun t => (γ t).2) ⟨t, rfl⟩
  let x' : connectedComponentIn A (x : X) := ⟨x, mem_connectedComponentIn x.2⟩
  let γ' : Path x' x' :=
    { toFun := fun t => ⟨γ t, hmem t⟩
      continuous_toFun := (continuous_subtype_val.comp γ.continuous).subtype_mk hmem
      source' := Subtype.ext (show (γ 0 : X) = x by rw [γ.source])
      target' := Subtype.ext (show (γ 1 : X) = x by rw [γ.target]) }
  exact (SimplyConnectedSpace.paths_homotopic γ' (Path.refl _)).map
    ⟨Set.inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩

/-- A path connected component of a set without essential loops is simply connected. -/
theorem simplyConnectedSpace_connectedComponentIn
    (h : ∀ x : A, Subsingleton (FundamentalGroup A x)) {x : X}
    (hp : IsPathConnected (connectedComponentIn A x)) :
    SimplyConnectedSpace (connectedComponentIn A x) := by
  refine simply_connected_iff_loops_nullhomotopic.2
    ⟨isPathConnected_iff_pathConnectedSpace.1 hp, fun y γ => ?_⟩
  let j : C(connectedComponentIn A x, A) :=
    ⟨Set.inclusion (connectedComponentIn_subset _ _), continuous_inclusion _⟩
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 ((h (j y)).elim
    (Path.Homotopic.Quotient.mk (γ.map j.continuous)) (Path.Homotopic.Quotient.mk (Path.refl _)))
  have hy : (y : X) ∈ range fun p => (H p : X) := ⟨(0, 0), by simp [j]⟩
  have hmem : ∀ p, (H p : X) ∈ connectedComponentIn A x := fun p => by
    refine (connectedComponentIn_eq y.2).ge ?_
    exact (isPreconnected_range (continuous_subtype_val.comp H.continuous)
      ).subset_connectedComponentIn hy (range_subset_iff.2 fun p => (H p).2) ⟨p, rfl⟩
  exact ⟨{
    toFun := fun p => ⟨H p, hmem p⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk hmem
    map_zero_left := fun t => Subtype.ext (by simp [j])
    map_one_left := fun t => Subtype.ext (by simp [j])
    prop' := fun t s hs => Subtype.ext (congrArg Subtype.val (H.prop' t s hs) :) }⟩

/-- A part of a set without essential loops has none if compact subsets of the set go into the
part by maps that fix given compact subsets of the part. -/
theorem subsingleton_fundamentalGroup_of_push (hVU : V ⊆ U)
    (hU : ∀ x : U, Subsingleton (FundamentalGroup U x))
    (hpush : ∀ K L, IsCompact K → K ⊆ U → IsCompact L → L ⊆ V →
      ∃ r : X → X, Continuous r ∧ EqOn r id L ∧ MapsTo r K V) (x : V) :
    Subsingleton (FundamentalGroup V x) := by
  refine subsingleton_of_loops fun γ => ?_
  let j : C(V, U) := ⟨Set.inclusion hVU, continuous_inclusion _⟩
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 ((hU (j x)).elim
    (Path.Homotopic.Quotient.mk (γ.map j.continuous)) (Path.Homotopic.Quotient.mk (Path.refl _)))
  obtain ⟨r, hr, hfix, hmaps⟩ := hpush (range fun p => (H p : X)) (range fun t => (γ t : X))
    (isCompact_range (continuous_subtype_val.comp H.continuous))
    (range_subset_iff.2 fun p => (H p).2)
    (isCompact_range (continuous_subtype_val.comp γ.continuous))
    (range_subset_iff.2 fun t => (γ t).2)
  have hx : r x = x := hfix ⟨0, congrArg Subtype.val γ.source⟩
  exact ⟨{
    toFun := fun p => ⟨r (H p), hmaps ⟨p, rfl⟩⟩
    continuous_toFun := (hr.comp (continuous_subtype_val.comp H.continuous)).subtype_mk _
    map_zero_left := fun t => Subtype.ext (by
      simpa [j] using hfix ⟨t, rfl⟩)
    map_one_left := fun t => Subtype.ext (by simpa [j] using hx)
    prop' := fun t s hs => Subtype.ext (by
      rcases hs with rfl | rfl <;> simpa [j] using hx) }⟩

/-- A part that is closed and open in a set is injective on fundamental groups in it. -/
theorem fundamentalGroup_map_injective_of_relClopen (hVU : V ⊆ U) (hcl : closure V ∩ U ⊆ V)
    (ho : ∀ y ∈ V, ∀ᶠ v in 𝓝 y, v ∈ U → v ∈ V) (x : V) :
    Injective (FundamentalGroup.map
      (⟨Set.inclusion hVU, continuous_inclusion _⟩ : C(V, U)) x) := by
  intro p q hpq
  induction p using Path.Homotopic.Quotient.ind with | mk γ =>
  induction q using Path.Homotopic.Quotient.ind with | mk δ =>
  obtain ⟨H⟩ := Path.Homotopic.Quotient.eq.1 hpq
  have hclop : IsClopen {u : U | (u : X) ∈ V} :=
    ⟨isClosed_of_closure_subset fun u hu => hcl
      ⟨closure_mono (image_preimage_subset _ _) (closure_subtype.1 hu), u.2⟩,
      isOpen_iff_mem_nhds.2 fun u hu =>
        (continuous_subtype_val.continuousAt.eventually (ho u hu)).mono fun v hv => hv v.2⟩
  have hmem : ∀ p, (H p : X) ∈ V := fun p =>
    (isPreconnected_range H.continuous).subset_isClopen hclop
      ⟨H (0, 0), mem_range_self _, by rw [H.apply_zero]; exact (γ 0).2⟩ (mem_range_self p)
  exact Path.Homotopic.Quotient.eq.2 ⟨{
    toFun := fun p => ⟨H p, hmem p⟩
    continuous_toFun := (continuous_subtype_val.comp H.continuous).subtype_mk hmem
    map_zero_left := fun t => Subtype.ext (congrArg (Subtype.val : U → X) (H.map_zero_left t) :)
    map_one_left := fun t => Subtype.ext (congrArg (Subtype.val : U → X) (H.map_one_left t) :)
    prop' := fun t s hs => Subtype.ext (congrArg (Subtype.val : U → X) (H.prop' t s hs) :) }⟩

end Canon

end
