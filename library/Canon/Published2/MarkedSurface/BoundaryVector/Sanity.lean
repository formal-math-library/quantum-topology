/-
Tests for the positive tangent vectors of the boundary of an oriented surface.
-/
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.PointsInto
import Canon.Lemmas.Surface.PlaneMaps
import Canon.Manifold.OrientedBoundary.Sanity
import Canon.Published2.MarkedSurface.BoundaryVector
import Canon.Published2.ManifoldOrientation.Induced.Sanity

/-!
# Tests for `Published2.MarkedSurface.IsPositiveBoundaryVector`

* The same notion with the inward vector last: `isPositiveBoundaryVector_iff_inward`.
* Values: on the closed half-plane `0 ≤ x₀` the positive boundary vectors point down the boundary
  line (`isPositiveBoundaryVector_halfPlane_iff`), on the closed disc they are the counterclockwise
  vectors of the circle (`isPositiveBoundaryVector_disc_iff`).
* Link with the oriented boundary of the library: `isPositiveBoundaryVector_mfderiv_iff`.
* Of two opposite tangent vectors of the boundary exactly one is positive
  (`isPositiveBoundaryVector_neg_iff_not`), the other one for the opposite orientation
  (`isPositiveBoundaryVector_neg_iff`); in the interior there is none
  (`not_isPositiveBoundaryVector_of_isInteriorPoint`).
-/

namespace Published2.MarkedSurface.BoundaryVectorSanity

open scoped Manifold ContDiff
open Module Set

/-- A quarter turn of a basis of a plane: the second vector followed by the opposite of the first is
a basis with the same orientation. -/
private theorem exists_basis_turn {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ} (h : 2 = n)
    (b : Basis (Fin n) ℝ V) : ∃ c : Basis (Fin n) ℝ V, c (Fin.cast h 0) = b (Fin.cast h 1) ∧
      c (Fin.cast h 1) = -b (Fin.cast h 0) ∧ c.orientation = b.orientation := by
  subst h
  let c : Basis (Fin 2) ℝ V := (b.reindex (Equiv.swap 0 1)).unitsSMul ![1, -1]
  have h0 : c 0 = b 1 := by
    simp [c, Basis.unitsSMul_apply]
  have h1 : c 1 = -b 0 := by
    simp [c, Basis.unitsSMul_apply]
  refine ⟨c, h0, h1, ?_⟩
  rw [eq_comm, Basis.orientation_eq_iff_det_pos, Basis.det_apply, Matrix.det_fin_two]
  simp [Basis.toMatrix_apply, h0, h1]

/-- A vector of a line that is not zero is a basis. -/
private theorem exists_basis_of_finrank_eq_one {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (h : finrank ℝ V = 1) (hn : n = 1) {e : V} (he : e ≠ 0) :
    ∃ b : Basis (Fin n) ℝ V, ∀ i, b i = e := by
  subst hn
  exact ⟨FiniteDimensional.basisSingleton (Fin 1) h e he,
    FiniteDimensional.basisSingleton_apply (Fin 1) h e he⟩

/-- Two bases of a plane with opposite second vectors, whose first vectors are on the same side of
the line of the second ones, have opposite orientations. -/
private theorem orientation_ne_of_neg {V : Type*} [AddCommGroup V] [Module ℝ V] {n : ℕ}
    (h : 2 = n) (b c : Basis (Fin n) ℝ V) (ℓ : V →ₗ[ℝ] ℝ) (hb : ℓ (b (Fin.cast h 0)) < 0)
    (hc : ℓ (c (Fin.cast h 0)) < 0) (hl : ℓ (b (Fin.cast h 1)) = 0)
    (hbc : c (Fin.cast h 1) = -b (Fin.cast h 1)) : b.orientation ≠ c.orientation := by
  subst h
  intro ho
  have hdet := (b.orientation_eq_iff_det_pos c).1 ho
  rw [Basis.det_apply, Matrix.det_fin_two] at hdet
  simp only [Fin.cast_refl, id] at hb hc hl hbc
  have hr := congrArg ℓ (b.sum_repr (c 0))
  rw [Fin.sum_univ_two, map_add, map_smul, map_smul, hl, smul_zero, add_zero, smul_eq_mul] at hr
  have h1 : b.repr (c 0) 0 < 0 := by
    simpa [Basis.toMatrix_apply, hbc] using hdet
  nlinarith

/-- A vector of the plane with first coordinate zero that is not zero is the second vector of a
basis with first vector `(-1, 0)`. -/
private theorem exists_basis_outward (h : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)))
    {v : EuclideanSpace ℝ (Fin 2)} (hv0 : v 0 = 0) (hv1 : v 1 ≠ 0) :
    ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)),
      b (Fin.cast h 0) = -EuclideanSpace.single 0 1 ∧ b (Fin.cast h 1) = v := by
  refine ⟨((EuclideanSpace.basisFun (Fin 2) ℝ).toBasis.unitsSMul
    ![-1, Units.mk0 (v 1) hv1]).reindex (finCongr h), ?_, ?_⟩
  · simp [Basis.unitsSMul_apply]
  · ext i
    fin_cases i <;> simp [Basis.unitsSMul_apply, hv0]

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-- The inward vector last: a vector tangent to the boundary is positive exactly when followed by
some vector that points into the surface it is a positive basis. -/
theorem isPositiveBoundaryVector_iff_inward (o : Manifold.Orientation I S) (p : S)
    (v : TangentSpace I p) : IsPositiveBoundaryVector o p v ↔
      v ∈ Manifold.boundaryTangentSpace I p ∧
        ∃ (h : 2 = finrank ℝ E) (b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I p)),
          b (Fin.cast h 0) = v ∧ Manifold.IsOutwardPointing I p (-b (Fin.cast h 1)) ∧
            b.orientation = o.toFun p := by
  refine and_congr_right fun _ => exists_congr fun h => ⟨?_, ?_⟩
  · rintro ⟨b, hb, hv, ho⟩
    obtain ⟨c, hc0, hc1, hco⟩ := exists_basis_turn h b
    exact ⟨c, hc0.trans hv, by rwa [hc1, neg_neg], hco.trans ho⟩
  · rintro ⟨b, hv, hb, ho⟩
    obtain ⟨c, hc0, hc1, hco⟩ := exists_basis_turn h b
    obtain ⟨d, hd0, hd1, hdo⟩ := exists_basis_turn h c
    obtain ⟨e, he0, he1, heo⟩ := exists_basis_turn h d
    refine ⟨e, ?_, ?_, heo.trans (hdo.trans (hco.trans ho))⟩
    · rwa [he0, hd1, hc0]
    · rw [he1, hd0, hc1, neg_neg, hv]

/-- With the opposite orientation of the surface the opposite vectors are positive. -/
theorem isPositiveBoundaryVector_neg_iff (o : Manifold.Orientation I S) (p : S)
    (v : TangentSpace I p) :
    IsPositiveBoundaryVector (-o) p v ↔ IsPositiveBoundaryVector o p (-v) := by
  have key : ∀ (o : Manifold.Orientation I S) (v : TangentSpace I p),
      IsPositiveBoundaryVector (-o) p v → IsPositiveBoundaryVector o p (-v) := by
    rintro o v ⟨hv, h, b, hb0, hb1, hbo⟩
    have h01 : Fin.cast h 0 ≠ Fin.cast h 1 := by simp
    refine ⟨neg_mem hv, h, b.unitsSMul (Function.update 1 (Fin.cast h 1) (-1)), ?_, ?_, ?_⟩
    · rwa [Basis.unitsSMul_apply, Function.update_of_ne h01, Pi.one_apply, one_smul]
    · rw [Basis.unitsSMul_apply, Function.update_self, hb1]
      exact neg_one_smul ℝ v
    · rw [Basis.orientation_neg_single, hbo]
      exact neg_neg (o.toFun p)
  refine ⟨key o v, fun h => ?_⟩
  have h1 := key (-o) (-v) (by rwa [Manifold.Orientation.neg_neg])
  rwa [neg_neg] at h1

end General

/-- Value: at a point of the closed half-plane `0 ≤ x₀`, with its standard orientation, the positive
boundary vectors are those that point down the boundary line. -/
theorem isPositiveBoundaryVector_halfPlane_iff (x : EuclideanHalfSpace 2)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveBoundaryVector (ManifoldOrientation.halfSpace 2) x v ↔
      x.1 0 = 0 ∧ v 0 = 0 ∧ v 1 < 0 := by
  constructor
  · rintro ⟨hv, h, b, hb0, hbv, hbo⟩
    obtain ⟨hx, hb0⟩ := (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hb0
    have hv0 := (Manifold.mem_boundaryTangentSpace_iff hx _).1 hv
    have hdet := (ManifoldOrientation.InducedSanity.halfSpace_positive_iff b x).1 hbo
    rw [Matrix.det_fin_two] at hdet
    refine ⟨(Surface.HalfSpace.mem_boundary_iff x).1 hx, hv0, ?_⟩
    obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 2), b (Fin.cast h 0) = u := ⟨_, rfl⟩
    have hdet' : 0 < u 0 * v 1 - v 0 * u 1 := by
      rw [← hu, ← hbv]
      exact hdet
    rw [hu] at hb0
    rw [hv0, zero_mul, sub_zero] at hdet'
    exact neg_of_mul_pos_right hdet' hb0.le
  · rintro ⟨hx, hv0, hv1⟩
    have hxb : (𝓡∂ 2).IsBoundaryPoint x := (Surface.HalfSpace.mem_boundary_iff x).2 hx
    have e : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
    obtain ⟨b, hb0, hb1⟩ := exists_basis_outward e hv0 hv1.ne
    have hb00 : b (Fin.cast e 0) 0 < 0 := by
      rw [hb0]
      simp
    refine ⟨(Manifold.mem_boundaryTangentSpace_iff hxb _).2 hv0, e, b,
      (Manifold.isOutwardPointing_iff_apply_zero_neg x _).2 ⟨hxb, hb00⟩, hb1, ?_⟩
    · refine (ManifoldOrientation.InducedSanity.halfSpace_positive_iff b x).2 ?_
      rw [Matrix.det_fin_two]
      change 0 < b (Fin.cast e 0) 0 * b (Fin.cast e 1) 1 - b (Fin.cast e 1) 0 * b (Fin.cast e 0) 1
      rw [hb0, hb1, hv0]
      simpa using hv1

/-- At a boundary point of a surface, of two opposite vectors that are tangent to the boundary and
not zero exactly one is positive. -/
theorem isPositiveBoundaryVector_neg_iff_not {S : Type*} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    (o : Manifold.Orientation (𝓡∂ 2) S) {p : S} (hp : (𝓡∂ 2).IsBoundaryPoint p)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v 0 = 0) (hv' : v ≠ 0) :
    IsPositiveBoundaryVector o p (-v) ↔ ¬ IsPositiveBoundaryVector o p v := by
  constructor
  · rintro ⟨-, h, c, hc0, hc1, hco⟩ ⟨-, _, b, hb0, hb1, hbo⟩
    exact orientation_ne_of_neg h b c (EuclideanSpace.proj (0 : Fin 2)).toLinearMap
      ((Manifold.isOutwardPointing_iff_apply_zero_neg p _).1 hb0).2
      ((Manifold.isOutwardPointing_iff_apply_zero_neg p _).1 hc0).2
      (by rw [hb1]; exact hv) (by rw [hb1]; exact hc1) (hbo.trans hco.symm)
  · intro h
    have e : 2 = finrank ℝ (EuclideanSpace ℝ (Fin 2)) := finrank_euclideanSpace_fin.symm
    have hv1 : v 1 ≠ 0 := fun h1 => hv' (by
      ext i
      fin_cases i
      · exact hv
      · exact h1)
    obtain ⟨b, hb0, hb1⟩ := exists_basis_outward e hv hv1
    have hb00 : b (Fin.cast e 0) 0 < 0 := by
      rw [hb0]
      simp
    have ho := (Manifold.isOutwardPointing_iff_apply_zero_neg p _).2 ⟨hp, hb00⟩
    have hm := (Manifold.mem_boundaryTangentSpace_iff hp _).2 hv
    rcases _root_.Orientation.eq_or_eq_neg b.orientation (o.toFun p) (Fintype.card_fin _)
      with h1 | h1
    · exact (h ⟨hm, e, b, ho, hb1, h1⟩).elim
    · exact (isPositiveBoundaryVector_neg_iff o p v).1 ⟨hm, e, b, ho, hb1, h1⟩

section Boundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] 
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [BoundarylessManifold I M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- Link with the oriented boundary of the library: let the curve `M` be the oriented boundary of
the surface `S` by the map `j`.  A tangent vector of `M` is positive exactly when its image is a
positive boundary vector of `S`. -/
theorem isPositiveBoundaryVector_mfderiv_iff {oM : Manifold.Orientation I M} {j : M → S}
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : oM.IsBoundary j o) (x : M) (e : TangentSpace I x) :
    IsPositiveBoundaryVector o (j x) (mfderiv I (𝓡∂ 2) j x e) ↔
      ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), (∀ i, b i = e) ∧
        b.orientation = oM.toFun x := by
  obtain ⟨hj, hemb, hrange, hinj, hd, hor⟩ := h
  have hx : j x ∈ (𝓡∂ 2).boundary S := hrange ▸ mem_range_self x
  have hfr : finrank ℝ E = 1 := by
    have h2 : finrank ℝ E + 1 = 2 := hd.trans finrank_euclideanSpace_fin
    omega
  have : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_eq_succ hfr
  have hi : ∀ i : Fin (finrank ℝ E), i = Fin.cast hfr.symm 0 := fun i => by
    ext
    have := i.2
    simp
    omega
  constructor
  · rintro ⟨-, h2, c, hc0, hc1, hco⟩
    have he : e ≠ 0 := by
      rintro rfl
      rw [map_zero] at hc1
      exact c.ne_zero _ hc1
    obtain ⟨b, hb⟩ : ∃ b : Basis (Fin (finrank ℝ E)) ℝ (TangentSpace I x), ∀ i, b i = e :=
      exists_basis_of_finrank_eq_one hfr hfr he
    refine ⟨b, hb, (hor x b c hc0 fun i => ?_).2 hco⟩
    rw [hb, ← hc1, hi i]
    rfl
  · rintro ⟨b, hb, hbo⟩
    obtain ⟨c, hc0, hci⟩ := Manifold.exists_basis_isOutwardPointing
      (hj.mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hx (hinj x) hd b
    refine ⟨(Manifold.mem_boundaryTangentSpace_iff hx _).2 (Manifold.mfderiv_apply_zero_eq_zero
      (hj.mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hx e),
      finrank_euclideanSpace_fin.symm, c, hc0, ?_, (hor x b c hc0 hci).1 hbo⟩
    rw [← hb (Fin.cast hfr.symm 0), ← hci]
    rfl

end Boundary

/-- Value: at a point of the boundary circle of the closed disc the positive boundary vectors are
the positive tangent vectors of the circle in its standard orientation, counterclockwise. -/
theorem isPositiveBoundaryVector_disc_iff
    (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (e : TangentSpace (𝓡 1) x) :
    IsPositiveBoundaryVector (Manifold.ClosedBall.orientation 2)
        (Manifold.ClosedBall.sphereInclusion 1 x)
        (mfderiv (𝓡 1) (𝓡∂ 2) (Manifold.ClosedBall.sphereInclusion 1) x e) ↔
      ∃ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (TangentSpace (𝓡 1) x),
        (∀ i, b i = e) ∧ b.orientation = (Manifold.sphereOrientation 1).toFun x :=
  isPositiveBoundaryVector_mfderiv_iff Manifold.Orientation.isBoundary_circle_disc x e

/-- At an interior point no vector is a positive boundary vector. -/
theorem not_isPositiveBoundaryVector_of_isInteriorPoint {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S] (o : Manifold.Orientation I S)
    {p : S} (hp : I.IsInteriorPoint p) (v : TangentSpace I p) :
    ¬ IsPositiveBoundaryVector o p v := by
  rintro ⟨-, _, b, hb, -, -⟩
  exact (I.isBoundaryPoint_iff_not_isInteriorPoint p).1 hb.1 hp

end Published2.MarkedSurface.BoundaryVectorSanity
