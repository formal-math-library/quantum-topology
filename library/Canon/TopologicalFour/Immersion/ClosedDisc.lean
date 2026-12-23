/-
The closed unit disc as a smooth oriented surface with boundary.
-/
import Canon.Lemmas.Surface.CircleDomain

/-!
# The closed unit disc

The closed unit disc `D²` of the plane `ℂ`, with the smooth structure with boundary that it has as
a domain bounded by the unit circle, and the orientation of the plane.

## Main definitions

* `TopologicalFour.ClosedDisc`: the closed unit disc as a smooth surface with boundary.
* `TopologicalFour.ClosedDisc.val`: its inclusion in the plane.
* `TopologicalFour.ClosedDisc.orientation`: its orientation as a domain of the plane.

## Main results

* `TopologicalFour.ClosedDisc.isBoundaryPoint_iff`: the boundary is the unit circle.
* `TopologicalFour.ClosedDisc.contMDiff_mk`: a map into the disc is smooth when it is smooth as a
  map into the plane.
-/

open scoped Manifold ContDiff
open Metric Set

noncomputable section

namespace TopologicalFour

/-- The unit circle with its inside, as a system of circles in the plane. -/
def unitCircleDomain : Surface.CircleDomain 1 where
  centre _ := 0
  radius _ := 1
  side _ := 1
  radius_pos _ := one_pos
  side_eq _ := Or.inl rfl
  separated k j hkj := absurd (Subsingleton.elim k j) hkj

theorem mem_carrier_unitCircleDomain {z : ℂ} : z ∈ unitCircleDomain.carrier ↔ ‖z‖ ≤ 1 := by
  simp [Surface.CircleDomain.carrier, Surface.CircleDomain.defining, unitCircleDomain]

/-- The **closed unit disc** `D²`: the points `z` of the plane `ℂ` with `‖z‖ ≤ 1`, a compact smooth
surface with boundary the unit circle, for which the inclusion in the plane is smooth with
bijective differential.

See more: standard textbooks
Convention: the plane is `ℂ`, and the charts at the boundary flatten the unit circle by Möbius maps. -/
def ClosedDisc : Type := unitCircleDomain.carrier

namespace ClosedDisc

instance : TopologicalSpace ClosedDisc :=
  inferInstanceAs (TopologicalSpace unitCircleDomain.carrier)

instance : T2Space ClosedDisc := inferInstanceAs (T2Space unitCircleDomain.carrier)

instance : SecondCountableTopology ClosedDisc :=
  inferInstanceAs (SecondCountableTopology unitCircleDomain.carrier)

instance : CompactSpace ClosedDisc := unitCircleDomain.compactSpace rfl

instance : Nonempty ClosedDisc := ⟨⟨0, mem_carrier_unitCircleDomain.2 (by simp)⟩⟩

instance : ChartedSpace (EuclideanHalfSpace 2) ClosedDisc := unitCircleDomain.chartedSpace

instance : IsManifold (𝓡∂ 2) ∞ ClosedDisc := unitCircleDomain.isManifold

/-- The point of the plane underlying a point of the disc. -/
def val (x : ClosedDisc) : ℂ := Subtype.val x

theorem continuous_val : Continuous val := continuous_subtype_val

theorem norm_val_le (x : ClosedDisc) : ‖x.val‖ ≤ 1 :=
  mem_carrier_unitCircleDomain.1 (Subtype.property x)

@[ext]
theorem ext {x y : ClosedDisc} (h : x.val = y.val) : x = y := Subtype.ext h

/-- The point of the disc given by a point of the plane of norm at most one. -/
def mk (z : ℂ) (hz : ‖z‖ ≤ 1) : ClosedDisc := ⟨z, mem_carrier_unitCircleDomain.2 hz⟩

@[simp]
theorem val_mk (z : ℂ) (hz : ‖z‖ ≤ 1) : (mk z hz).val = z := rfl

/-- The boundary of the disc is the unit circle. -/
theorem isBoundaryPoint_iff (x : ClosedDisc) : (𝓡∂ 2).IsBoundaryPoint x ↔ ‖x.val‖ = 1 := by
  refine (unitCircleDomain.mem_boundary (x := x)).trans ?_
  simp [unitCircleDomain, val]

theorem contMDiff_val : ContMDiff (𝓡∂ 2) 𝓘(ℝ, ℂ) ∞ val := unitCircleDomain.contMDiff_val

theorem bijective_mfderiv_val (x : ClosedDisc) :
    Function.Bijective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℂ) val x) :=
  unitCircleDomain.bijective_mfderiv_val x

/-- A map into the disc is smooth when it is smooth as a map into the plane. -/
theorem contMDiff_mk {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type}
    [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type} [TopologicalSpace X]
    [ChartedSpace H X] {f : X → ℂ} (hf : ContMDiff J 𝓘(ℝ, ℂ) ∞ f) (h : ∀ p, ‖f p‖ ≤ 1) :
    ContMDiff J (𝓡∂ 2) ∞ fun p => mk (f p) (h p) := fun p =>
  Manifold.contMDiffAt_of_comp_val_halfPlaneChartedSpace unitCircleDomain.charts J
    (fun p => mk (f p) (h p)) p (hf p)

/-- The orientation of the closed disc: the usual orientation of the plane `ℂ`, pulled back by
the inclusion.

See more: standard textbooks
Convention: the plane is oriented by the basis `1, i`. -/
def orientation : Manifold.Orientation (𝓡∂ 2) ClosedDisc := unitCircleDomain.orientation

end ClosedDisc

end TopologicalFour

end
