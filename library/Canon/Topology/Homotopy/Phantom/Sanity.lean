import Canon.Topology.Homotopy.Phantom
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Connected.TotallyDisconnected

open Set Topology unitInterval

namespace Phantom.Sanity

/-- The two-point discrete space `Bool` is a CW complex (two `0`-cells). -/
instance cwSpaceBool : CWSpace Bool := {}

/-- The CW structure of `Bool` is finite (two `0`-cells, nothing above). -/
instance finiteBool : RelCWComplex.Finite (univ : Set Bool) where
  eventually_isEmpty_cell := Filter.eventually_atTop.2 ⟨1, fun n hn ↦ by
    cases n with
    | zero => omega
    | succ k => exact (inferInstance : IsEmpty PEmpty)⟩
  finite_cell n := by
    cases n with
    | zero => exact (inferInstance : Finite (univ : Set Bool))
    | succ k => exact (inferInstance : Finite PEmpty.{1})

/-- Every point of `Bool` lies in the `0`-skeleton. -/
theorem mem_skeleton_zero_bool (b : Bool) :
    b ∈ (CWComplex.skeleton (univ : Set Bool) ((0 : ℕ) : ℕ∞) : Set Bool) :=
  RelCWComplex.closedCell_subset_skeleton (C := (univ : Set Bool)) 0
    (show RelCWComplex.cell (univ : Set Bool) 0 from ⟨b, trivial⟩)
    (RelCWComplex.map_zero_mem_closedCell _ _)

/-- A map to the discrete space `Bool` taking two different values is not
nullhomotopic. -/
theorem not_nullhomotopic_of_ne {S : Type*} [TopologicalSpace S] (f : C(S, Bool)) {a b : S}
    (hab : f a ≠ f b) : ¬ f.Nullhomotopic := by
  rintro ⟨y, ⟨H⟩⟩
  have key : ∀ s, f s = y := fun s ↦ by
    have := PreconnectedSpace.constant (inferInstance : PreconnectedSpace I)
      (f := fun t ↦ H (t, s)) (by fun_prop) (x := 0) (y := 1)
    simpa using this
  exact hab ((key a).trans (key b).symm)

/-- Every map into `ℝ` is nullhomotopic (`ℝ` is contractible). -/
theorem nullhomotopic_real {S : Type*} [TopologicalSpace S] (g : C(S, ℝ)) : g.Nullhomotopic := by
  simpa using (id_nullhomotopic ℝ).comp_left g

/-- The map `Bool → ℝ` sending `false ↦ 0` and `true ↦ 1`. -/
def boolToReal : C(Bool, ℝ) :=
  ⟨fun b ↦ if b then 1 else 0, continuous_of_discreteTopology⟩

/-- A constant map (the zero map of based spaces) out of a CW complex is skeletally
phantom. Catches a definition that fails on the trivial map (a phantom map required to be
essential).
Catalogue: ht-def-phantom-map-2. -/
theorem isSkeletallyPhantom_const {X Z : Type*} [TopologicalSpace X] [CWSpace X]
    [TopologicalSpace Z] (z : Z) : (ContinuousMap.const X z).IsSkeletallyPhantom :=
  fun _ ↦ ContinuousMap.nullhomotopic_of_constant (Y := Z) (X := _) z

/-- Characterisation, easiest instance: the non-constant map `Bool → ℝ` is skeletally phantom,
since each of its skeletal restrictions is nullhomotopic (into the contractible `ℝ`) although not
constant. Catches a definition that asks for the restrictions to be constant rather than
nullhomotopic.
Catalogue: ht-def-phantom-map-2. -/
theorem isSkeletallyPhantom_boolToReal : boolToReal.IsSkeletallyPhantom :=
  fun _ ↦ nullhomotopic_real _

/-- Non-instance: the identity of the two-point discrete space is not skeletally phantom: its
restriction to the `0`-skeleton (all of `Bool`) takes two values in a discrete space. Catches a
vacuous condition, and nullhomotopy tested cell by cell instead of on whole skeleta.
Catalogue: ht-def-phantom-map-2. -/
theorem not_isSkeletallyPhantom_id_bool : ¬ (ContinuousMap.id Bool).IsSkeletallyPhantom :=
  fun h ↦ not_nullhomotopic_of_ne _
    (a := ⟨true, mem_skeleton_zero_bool true⟩) (b := ⟨false, mem_skeleton_zero_bool false⟩)
    (by change true ≠ false; decide) (h 0)

/-- Characterisation, easiest instance: a nullhomotopic map is finitely phantom. Catches a
definition that excludes the trivial case or asks for more than nullhomotopy of the composites.
Catalogue: ht-def-phantom-map. -/
theorem isFinitelyPhantom_of_nullhomotopic {X Z : Type*} [TopologicalSpace X]
    [TopologicalSpace Z] {f : C(X, Z)} (hf : f.Nullhomotopic) : f.IsFinitelyPhantom :=
  fun _ _ _ _ g ↦ hf.comp_left g

/-- Instance: the identity of `ℝ` is finitely phantom, although its composite with the inclusion
of the two points `0, 1` (a finite CW complex) is not constant. Catches a definition that asks
for the composites to be constant rather than nullhomotopic.
Catalogue: ht-def-phantom-map. -/
theorem isFinitelyPhantom_id_real : (ContinuousMap.id ℝ).IsFinitelyPhantom :=
  fun _ _ _ _ _ ↦ nullhomotopic_real _

/-- Non-instance: the identity of the two-point discrete space, itself a finite CW complex, is
not finitely phantom: its composite with `id : Bool → Bool` takes two values in a discrete space.
Catches a wrong condition substituted for the intended one, and a vacuous condition.
Catalogue: ht-def-phantom-map. -/
theorem not_isFinitelyPhantom_id_bool : ¬ (ContinuousMap.id Bool).IsFinitelyPhantom :=
  fun h ↦ not_nullhomotopic_of_ne _ (a := true) (b := false) (by simp)
    (h Bool (ContinuousMap.id Bool))

end Phantom.Sanity

namespace Phantom.Sanity

/-- Instance, with the map written out explicitly: the map
`Bool → ℝ` sending `true ↦ 1`, `false ↦ 0` is skeletally phantom, since each skeletal restriction
lands in the contractible `ℝ`, although its restriction to the `0`-skeleton (all of `Bool`) is not
constant. Catches a definition that asks for the restrictions to be constant rather than
nullhomotopic.
Catalogue: ht-def-phantom-map-2. -/
theorem isSkeletallyPhantom_ite_bool_real :
    (⟨fun b : Bool ↦ if b then (1 : ℝ) else 0, continuous_of_discreteTopology⟩ :
      C(Bool, ℝ)).IsSkeletallyPhantom :=
  fun _ ↦ nullhomotopic_real _

end Phantom.Sanity
