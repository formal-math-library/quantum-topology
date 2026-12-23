/-
Tests for geometric duals.
-/
import Canon.Published3.FourManifold.GeometricDual
import Canon.Lemmas.Manifold.Intersection
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Tests for `Published3.IsGeometricDual`

* In the product of two surfaces the two slices through a point are geometric duals of each other:
  so `S² × q` and `p × S²` in `S² × S²`.
* In `ℂ²` the vertical plane `0 × ℂ` is a geometric dual of the plane `ℂ × 0` in the family of
  that plane and the surface `(exp z, 1)`, which it misses.
* A plane that meets another member too, a disjoint plane, a tangent surface and a surface that
  meets twice are no geometric duals.
* A geometric dual is an algebraic one: for oriented manifolds of complementary dimensions its
  intersection number is `±1` with `f i` and `0` with the other members.
* For two surfaces the relation is symmetric.
-/

namespace Published3.GeometricDualSanity

open scoped Manifold
open Manifold Module

section Product

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]

/-- Example: in a product of two manifolds the two slices through a point are geometric duals. -/
theorem isGeometricDual_slices (a : A) (b : B) :
    IsGeometricDual IA IB (IA.prod IB) (fun (_ : Unit) (x : A) => (x, b)) ()
      fun y : B => (a, y) where
  transverse x y _ := by
    rintro ⟨u, v⟩
    refine ⟨(u, v), ?_⟩
    rw [sumDeriv_apply, mfderiv_prod_left, mfderiv_prod_right]
    change ((u, (0 : EB)) : EA × EB) + (0, v) = (u, v)
    simp
  existsUnique := ⟨(a, b), rfl, fun _ hp =>
    Prod.ext (Prod.mk.inj hp).1 (Prod.mk.inj hp).2.symm⟩
  ne_of_ne j hj := absurd (Subsingleton.elim j ()) hj

end Product

/-- Example: in `S² × S²` the sphere `p × S²` is a geometric dual of the sphere `S² × q`. -/
theorem isGeometricDual_spheres (p q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsGeometricDual (𝓡 2) (𝓡 2) ((𝓡 2).prod (𝓡 2))
      (fun (_ : Unit) (x : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) => (x, q)) ()
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 => (p, y) :=
  isGeometricDual_slices p q

/-- Two sheets in `ℂ²`: the plane `ℂ × 0` and the surface of the points `(exp z, 1)`. -/
noncomputable def sheets (i : Fin 2) (z : ℂ) : ℂ × ℂ := if i = 0 then (z, 0) else (Complex.exp z, 1)

/-- Example: the vertical plane is a geometric dual of the first sheet and misses the second. -/
theorem isGeometricDual_vertical :
    IsGeometricDual 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) sheets 0 fun w : ℂ => ((0 : ℂ), w) where
  transverse a b _ := by
    have h : sheets 0 = fun z => (z, 0) := funext fun z => if_pos rfl
    rw [h, sumDeriv_model (hasFDerivAt_prodMk_left a 0) (hasFDerivAt_prodMk_right 0 b)]
    exact fun p => ⟨p, by simp⟩
  existsUnique := ⟨(0, 0), by simp [sheets], fun p hp => by
    simpa [sheets, Prod.ext_iff, eq_comm] using hp⟩
  ne_of_ne j hj a b h := by
    have h1 := congrArg Prod.fst h
    simp [sheets, hj, Complex.exp_ne_zero] at h1

/-- Non-example: two disjoint planes are no geometric duals. -/
theorem not_isGeometricDual_disjoint :
    ¬ IsGeometricDual 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun (_ : Unit) (z : ℂ) => (z, (0 : ℂ))) ()
      fun w : ℂ => (w, (1 : ℂ)) := by
  rintro ⟨-, ⟨p, hp, -⟩, -⟩
  simpa using (Prod.mk.inj hp).2

/-- Non-example: the vertical plane meets two parallel planes, so it is no geometric dual of one of
them in the family of the two. -/
theorem not_isGeometricDual_parallel :
    ¬ IsGeometricDual 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun (i : Fin 2) (z : ℂ) => (z, (i : ℂ))) 0
      fun w : ℂ => ((0 : ℂ), w) :=
  fun h => h.ne_of_ne 1 one_ne_zero 0 1 (by simp)

/-- Non-example: the surface `(w, w²)` touches the plane `ℂ × 0` in one point. -/
theorem not_isGeometricDual_tangent :
    ¬ IsGeometricDual 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun (_ : Unit) (z : ℂ) => (z, (0 : ℂ))) ()
      fun w : ℂ => (w, w * w) := by
  intro h
  have hid : HasFDerivAt (fun w : ℂ => w) (ContinuousLinearMap.id ℝ ℂ) 0 := hasFDerivAt_id 0
  have hg : HasFDerivAt (fun w : ℂ => (w, w * w)) _ 0 := hid.prodMk (hid.mul hid)
  obtain ⟨p, hp⟩ := h.transverse 0 0 (by simp) (0, 1)
  rw [sumDeriv_model (hasFDerivAt_prodMk_left 0 0) hg] at hp
  simpa using congrArg Prod.snd hp

/-- Non-example: the surface `(w, w² - 1)` meets the plane `ℂ × 0` in two points. -/
theorem not_isGeometricDual_twice :
    ¬ IsGeometricDual 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ × ℂ) (fun (_ : Unit) (z : ℂ) => (z, (0 : ℂ))) ()
      fun w : ℂ => (w, w * w - 1) := by
  intro h
  have h1 := h.existsUnique.unique (y₁ := ((1 : ℂ), (1 : ℂ))) (y₂ := ((-1 : ℂ), (-1 : ℂ)))
    (by simp) (by simp)
  have h2 := congrArg (fun p : ℂ × ℂ => p.1.re) h1
  norm_num at h2

section General

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] [FiniteDimensional ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] [FiniteDimensional ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)] [∀ i, ChartedSpace HA (A i)]
  [∀ i, IsManifold IA 1 (A i)]
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B] [IsManifold IB 1 B]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

/-- Value: a geometric dual has intersection number `±1` with its member. -/
theorem intersectionNumber_eq_one_or [FiniteDimensional ℝ E] {f : ∀ i, A i → M} {i : ι} {g : B → M}
    (h : IsGeometricDual IA IB I f i g) (hdim : finrank ℝ EA + finrank ℝ EB = finrank ℝ E)
    (oA : Orientation IA (A i)) (oB : Orientation IB B) (oM : Orientation I M) :
    intersectionNumber oA oB oM (f i) g = 1 ∨ intersectionNumber oA oB oM (f i) g = -1 := by
  obtain ⟨p, hp, hu⟩ := h.existsUnique
  rw [intersectionNumber_eq_single oA oB oM p.1 p.2 fun a b hab =>
    Prod.ext_iff.1 (hu (a, b) hab)]
  exact h.transverse.intersectionSign_eq_one_or oA oB oM hdim hp

/-- Value: a geometric dual has intersection number `0` with the other members. -/
theorem intersectionNumber_eq_zero {f : ∀ i, A i → M} {i j : ι} {g : B → M}
    (h : IsGeometricDual IA IB I f i g) (hj : j ≠ i)
    (oA : Orientation IA (A j)) (oB : Orientation IB B) (oM : Orientation I M) :
    intersectionNumber oA oB oM (f j) g = 0 :=
  intersectionNumber_eq_zero_of_forall_ne oA oB oM (h.ne_of_ne j hj)

end General

section Symmetry

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*}
  [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB] {HB : Type*}
  [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- For two surfaces the relation is symmetric. -/
theorem isGeometricDual_symm {f : A → M} {g : B → M}
    (h : IsGeometricDual IA IB I (fun _ : Unit => f) () g) :
    IsGeometricDual IB IA I (fun _ : Unit => g) () f where
  transverse b a hab := by
    rw [sumDeriv_swap f g a b]
    exact (h.transverse a b hab.symm).comp (LinearEquiv.prodComm ℝ EB EA).surjective
  existsUnique := by
    obtain ⟨p, hp, hu⟩ := h.existsUnique
    exact ⟨p.swap, hp.symm, fun q hq => Prod.swap_injective (hu q.swap hq.symm)⟩
  ne_of_ne j hj := absurd (Subsingleton.elim j ()) hj

end Symmetry

end Published3.GeometricDualSanity
