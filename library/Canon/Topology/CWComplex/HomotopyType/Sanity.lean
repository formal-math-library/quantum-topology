import Canon.Topology.CWComplex.HomotopyType
import Canon.AlgebraicTopology.SimplicialCategory.HomotopyCategory
import Canon.AlgebraicGeometry.Spectral.ZariskiSpectrum
import Canon.Lemmas.CWComplex.HomotopyType
import Canon.Lemmas.CWComplex.Circle
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CWComplex.Classical.Finite
import Mathlib.Analysis.Convex.Contractible

/-!
# Tests for spaces of the homotopy type of a CW complex

* CW spaces qualify: discrete spaces of any size, and the circle.
* So do contractible spaces, Hausdorff or not: the real line, and the Sierpiński space, which is
  no CW space.
* The property is one of the homotopy type, and forces the path components to be open.
* The rational numbers fail it.
* On bundled spaces it agrees with `CompactlyGenerated.HasCWHomotopyType` and with
  `TopCat.HasCWHomotopyType`.
-/

namespace Topology.CWHomotopyTypeSanity

open Set
open scoped ContinuousMap

universe v

variable {X Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]

/-- A CW space has the homotopy type of a CW complex. -/
theorem of_cwSpace [c : CWSpace X] : HasCWHomotopyType X :=
  ⟨X, ‹_›, c, ⟨.refl X⟩⟩

/-- The property passes along homotopy equivalences, in both directions. -/
theorem congr (e : X ≃ₕ Y) : HasCWHomotopyType X ↔ HasCWHomotopyType Y :=
  ⟨fun ⟨K, tK, cK, ⟨f⟩⟩ ↦ ⟨K, tK, cK, ⟨e.symm.trans f⟩⟩,
    fun ⟨K, tK, cK, ⟨f⟩⟩ ↦ ⟨K, tK, cK, ⟨e.trans f⟩⟩⟩

/-- A discrete space, of any number of points, has the homotopy type of a CW complex. -/
theorem of_discreteTopology [DiscreteTopology X] : HasCWHomotopyType X :=
  @of_cwSpace X _ { toCWComplex := CWComplex.ofDiscreteTopology }

/-- The natural numbers, with infinitely many components, qualify. -/
theorem nat : HasCWHomotopyType ℕ :=
  of_discreteTopology

/-- The two-point discrete space, which is not connected, qualifies. -/
theorem bool : HasCWHomotopyType Bool :=
  of_discreteTopology

/-- The circle, which has a cell of dimension one, qualifies. -/
theorem unitAddCircle : HasCWHomotopyType UnitAddCircle :=
  @of_cwSpace _ _ { toCWComplex := UnitAddCircle.cwComplex }

/-- A contractible space has the homotopy type of a point, hence of a CW complex. -/
theorem of_contractibleSpace [ContractibleSpace X] : HasCWHomotopyType X :=
  have : ContractibleSpace PUnit.{v + 1} := inferInstance
  (congr ((ContractibleSpace.hequiv_unit X).some.trans
    (ContractibleSpace.hequiv_unit PUnit.{v + 1}).some.symm)).2 of_discreteTopology

/-- The real line qualifies. -/
theorem real : HasCWHomotopyType ℝ :=
  of_contractibleSpace

/-- The Sierpiński space qualifies, although it is not Hausdorff and so no CW space: only the
homotopy type counts. -/
theorem sierpinski : HasCWHomotopyType Prop := by
  have h : ContractibleSpace Prop := by
    rw [contractible_iff_id_nullhomotopic]
    refine ⟨True, ⟨{
      toFun := fun x : unitInterval × Prop ↦ x.2 ∨ 0 < (x.1 : ℝ)
      continuous_toFun := continuous_Prop.2 <| (continuous_Prop.1 continuous_snd).union
        (isOpen_lt continuous_const (continuous_subtype_val.comp continuous_fst))
      map_zero_left := fun p ↦ by simp
      map_one_left := fun p ↦ by simp }⟩⟩
  exact of_contractibleSpace

/-- The path components of a space of the homotopy type of a CW complex are open. -/
theorem isOpen_pathComponent (h : HasCWHomotopyType X) (x : X) : IsOpen (pathComponent x) := by
  obtain ⟨K, _, _, ⟨e⟩⟩ := h
  exact CWComplex.isOpen_pathComponent_of_homotopyEquiv e x

/-- The rational numbers have not the homotopy type of a CW complex. -/
theorem not_rat : ¬ HasCWHomotopyType ℚ := fun ⟨K, _, _, ⟨e⟩⟩ ↦
  (CWComplex.isEmpty_homotopyEquiv_rat (K := K)).false e

/-- On compactly generated spaces this is the property that cuts out the homotopy category. -/
theorem compactlyGenerated_iff (X : CompactlyGenerated.{v, v}) :
    CompactlyGenerated.HasCWHomotopyType X ↔ HasCWHomotopyType X :=
  ⟨fun ⟨K, tK, hK, ⟨c⟩, e⟩ ↦ ⟨K, tK, { toT2Space := hK, toCWComplex := c }, e⟩,
    fun ⟨K, tK, c, e⟩ ↦ ⟨K, tK, c.toT2Space, ⟨c.toCWComplex⟩, e⟩⟩

/-- On the category of topological spaces this is `TopCat.HasCWHomotopyType`. -/
theorem topCat_iff (X : TopCat.{v}) : X.HasCWHomotopyType ↔ HasCWHomotopyType X :=
  ⟨fun ⟨K, tK, hK, ⟨c⟩, e⟩ ↦ ⟨K, tK, { toT2Space := hK, toCWComplex := c }, e⟩,
    fun ⟨K, tK, c, e⟩ ↦ ⟨K, tK, c.toT2Space, ⟨c.toCWComplex⟩, e⟩⟩

end Topology.CWHomotopyTypeSanity
