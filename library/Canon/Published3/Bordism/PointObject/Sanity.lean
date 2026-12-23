/-
Tests of the point as an object of bordisms.
-/
import Canon.Published3.Bordism.PointObject
import Canon.Bordism.Higher.Comparison
import Canon.Bordism.Higher.FramedPoint
import Canon.Bordism.Unoriented.Witnesses.Interval
import Canon.Lemmas.Bordism.Higher.FramedPoint

/-!
# The point as an object of bordisms: tests

The point is an open unit cube over the origin.  It is the framed point of the library without its
framing, and for bordisms of dimension one its fibre is the manifold with one point.

## Main results

* `Published3.forget_framedPoint`: the framed point without its framing is the point.
* `Published3.isEmbeddedClosedManifold_pointObject`: the fibre of the point has one point.
-/

namespace Published3

open CategoryTheory Opposite Simplicial HigherBord HigherCat Set

/-- The manifold of the point is the open unit cube over the origin of `ℝ^∞`. -/
theorem mem_total_pointObject (n : ℕ) (y : TotalInf n 0) :
    y ∈ PBordGamma.total (pointObject n) 0 ↔ y.1 = 0 ∧ ∀ i, 0 < y.2.1 i ∧ y.2.1 i < 1 := by
  change y ∈ Total.toInf '' (Prod.snd ⁻¹' boxFamily _) ↔ _
  rw [Total.toInf_image_zero]
  rfl

/-- **The framed point without its framing is the point.** -/
theorem forget_framedPoint (n : ℕ) :
    (((PBordFrGamma.forget n n).app (1 : ℕ)).app (op (zeroIndex n))).app (op ⦋0⦌)
      (PBordFrGamma.point n) = pointObject n := by
  refine PBordGamma.ext rfl (funext fun β => ?_)
  obtain rfl : β = 0 := Subsingleton.elim (α := Fin 1) _ _
  ext y
  rw [mem_total_pointObject]
  constructor
  · rintro ⟨z, hz, rfl⟩
    have h := (PBordFrGamma.mem_point_graph n z).1 hz
    exact ⟨h.1, h.2.1⟩
  · exact fun ⟨h, h'⟩ => ⟨((y, 0), ⟨PUnit.unit, WithLp.toLp 2 0⟩),
      (PBordFrGamma.mem_point_graph n _).2 ⟨h, h', rfl, rfl⟩, rfl⟩

/-- The point is not the empty manifold. -/
theorem pointObject_ne_empty (n : ℕ) : pointObject n ≠ PBordGamma.empty n n 1 := fun h => by
  have h0 := (mem_total_pointObject n (0, fun _ => 1 / 2, ExtSimplex.vertex 0)).2
    ⟨rfl, fun _ => by norm_num⟩
  rw [h] at h0
  exact h0

/-- The point of the bordisms of dimension one is not the empty manifold. -/
theorem pointObject_one_ne_empty : pointObject 1 ≠ PBordGamma.empty 1 1 1 :=
  pointObject_ne_empty 1

/-- For bordisms of dimension one the fibre of the point over the midpoint of its interval is the
manifold with one point. -/
theorem isEmbeddedClosedManifold_pointObject :
    PBordGamma.IsEmbeddedClosedManifold (k := 0) (l := 0) (pointObject 1)
      Unoriented.BordismB.point
      fun _ => Total.toInf (r := 0) (0, fun _ => 1 / 2, ExtSimplex.vertex 0) := by
  refine ⟨0, fun _ => (0, fun _ => 1 / 2), contMDiff_const, Function.injective_of_subsingleton _,
    fun x v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w, fun x => rfl, ?_⟩
  rw [range_const]
  ext y
  have hm : PBordGamma.midpoint (pointObject 1) (Fin.addNat 0 0) 0 = 1 / 2 := by
    change ((0 : ℝ) + 1) / 2 = 1 / 2
    norm_num
  have h0 : extendZero 0 0 = 0 := funext fun i => by simp [extendZero]
  refine ⟨?_, fun ⟨hy, hy'⟩ => ?_⟩
  · rintro rfl
    exact ⟨(mem_total_pointObject 1 _).2 ⟨h0, fun _ => by norm_num [Total.toInf]⟩, hm.symm⟩
  · refine Prod.ext (((mem_total_pointObject 1 y).1 hy).1.trans h0.symm)
      (Prod.ext (funext fun i => ?_) (Subsingleton.elim _ _))
    rw [Subsingleton.elim (α := Fin 1) i (Fin.addNat 0 0)]
    exact hy'.trans hm

end Published3
