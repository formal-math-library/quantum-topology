/-
Tests for singular null-bordisms.
-/
import Canon.Bordism.Bend
import Canon.Bordism.TwoDim
import Canon.Bordism.Witnesses.WeightedCount
import Canon.Lemmas.Bordism.SingularBordism
import Canon.Published3.Bordism.SingularNullBordism

/-!
# Tests for `Published3.SingularNullBordism`

* A map has a null-bordism exactly when its class in the oriented bordism group of the space is
  zero.
* The composite with a map of spaces; the sum of two null-bordisms.
* Examples: a map of the circle that extends over the disc, and a map on `M` together with the same
  map on `M` with the opposite orientation.
* Non-examples: a positive point, and two points of opposite signs at different places of the
  discrete space of two points.
-/

namespace Published3.SingularNullBordismSanity

open BordismB ClosedOrientedManifold

universe u v

variable {X : Type u} [TopologicalSpace X] {Y : Type v} [TopologicalSpace Y] {d : ℕ}
  {M N : ClosedOrientedManifold d} {f : C(N.carrier, X)}

/-- The value of the map at a point of the boundary. -/
theorem map_boundary (B : SingularNullBordism f) (y : N.carrier) :
    B.map (B.bordism.outCollar (Manifold.halfLineMk 0, y)) = f y :=
  DFunLike.congr_fun B.map_comp_outEnd y

/-- A map has a null-bordism exactly when its class in the oriented bordism group is zero. -/
theorem nonempty_iff_mk_eq_zero :
    Nonempty (SingularNullBordism f) ↔ SingularBordismGroup.mk f = 0 := by
  rw [← SingularBordismGroup.mk_emptyMap, eq_comm, SingularBordismGroup.mk_eq_mk_iff]
  constructor
  · rintro ⟨B⟩
    exact ⟨B.bordism, B.map, fun x => isEmptyElim x, map_boundary B⟩
  · rintro ⟨W, F, -, hF⟩
    exact ⟨⟨W, F, ContinuousMap.ext hF⟩⟩

/-- The composite of a null-bordism of `f` with a map of spaces `X → Y` is a null-bordism. -/
noncomputable def compLeft (ψ : C(X, Y)) (B : SingularNullBordism f) :
    SingularNullBordism (ψ.comp f) :=
  ⟨B.bordism, ψ.comp B.map, by rw [ContinuousMap.comp_assoc, B.map_comp_outEnd]⟩

/-- Homotopic maps have null-bordisms at the same time. -/
theorem nonempty_congr {f' : C(N.carrier, X)} (h : f.Homotopic f') :
    Nonempty (SingularNullBordism f) ↔ Nonempty (SingularNullBordism f') := by
  rw [nonempty_iff_mk_eq_zero, nonempty_iff_mk_eq_zero,
    SingularBordismGroup.mk_eq_mk_of_homotopic h]

/-- If `g` has a null-bordism, then the map made of `f` and `g` on the disjoint union has one
exactly when `f` has one. -/
theorem nonempty_sumMap_iff {g : C(M.carrier, X)} (hg : Nonempty (SingularNullBordism g)) :
    Nonempty (SingularNullBordism (sumMap f g)) ↔ Nonempty (SingularNullBordism f) := by
  rw [nonempty_iff_mk_eq_zero] at hg
  rw [nonempty_iff_mk_eq_zero, nonempty_iff_mk_eq_zero, SingularBordismGroup.mk_sumMap, hg,
    add_zero]

/-- A map on `N` with the opposite orientation and the same map on `N` form together a map with a
null-bordism. -/
theorem nonempty_reverse_sum_self (f : C(N.carrier, X)) :
    Nonempty (SingularNullBordism (sumMap (M := N.reverse) (N := N) f f)) :=
  nonempty_iff_mk_eq_zero.2
    ((SingularBordismGroup.mk_sumMap (M := N.reverse) (N := N) f f).trans (by
      rw [SingularBordismGroup.mk_reverse, neg_add_cancel]))

/-- A map of the disc is a null-bordism of its restriction to the circle. -/
noncomputable def ofDisc (F : C(disc.carrier, X)) : SingularNullBordism (F.comp disc.outEnd) :=
  ⟨disc, F, rfl⟩

/-- A positive point has no null-bordism. -/
theorem isEmpty_point (x : X) :
    IsEmpty (SingularNullBordism (ContinuousMap.const point.carrier x)) := by
  rw [← not_nonempty_iff, nonempty_iff_mk_eq_zero]
  intro h
  have h1 := congrArg (SingularBordismGroup.weightedCountHom _ (IsLocallyConstant.const (1 : ℤ))) h
  rw [SingularBordismGroup.weightedCountHom_mk_const_point, map_zero] at h1
  exact one_ne_zero h1

/-- A negative and a positive point of the discrete space of two points have together a
null-bordism exactly when they are at the same place. -/
theorem nonempty_points_iff (a b : Bool) :
    Nonempty (SingularNullBordism (sumMap (ContinuousMap.const negPoint.carrier a)
      (ContinuousMap.const point.carrier b))) ↔ a = b := by
  rw [nonempty_iff_mk_eq_zero, SingularBordismGroup.mk_sumMap]
  constructor
  · intro h
    have hc : IsLocallyConstant fun x : Bool => if x = a then (1 : ℤ) else 0 :=
      IsLocallyConstant.of_discrete _
    have h1 := congrArg (SingularBordismGroup.weightedCountHom _ hc) h
    rw [map_add, SingularBordismGroup.weightedCountHom_mk_const_point,
      SingularBordismGroup.weightedCountHom_mk_const_negPoint, map_zero] at h1
    by_contra hab
    simp [Ne.symm hab] at h1
  · rintro rfl
    exact (congrArg (· + _) (SingularBordismGroup.mk_reverse (M := point) _)).trans
      (neg_add_cancel _)

end Published3.SingularNullBordismSanity
