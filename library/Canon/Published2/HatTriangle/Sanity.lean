import Canon.FloerApplications.ContactIndependence.IntegralTriangleMap.Sanity
import Canon.FloerApplications.ContactIndependence.TriangleOrientation.Sanity
import Canon.FloerAnalysis.TriangleMap
import Canon.Lemmas.FloerAnalysis.Naturality.GenusZeroTriangles
import Canon.Lemmas.FloerAnalysis.Triangle.ConstantTriangle
import Canon.Lemmas.FloerAnalysis.Triangle.QuarterTriangle
import Canon.Published2.HatTriangle

/-!
# Tests of the hat triangle map

* The class of the quarter of the unit disc is counted when the basepoints are outside, and is not
  when one is inside. The constant triangle at the common point of three lines is holomorphic and is
  not counted, its index not being zero.
* A coefficient of the map is the signed number of triangles. Where all triangles have signs, the
  map over the field with two elements is the count of triangles modulo two.
* The diagram of genus zero of the three-sphere: each complex has one generator, and the map is the
  multiplication with the sign of the one triangle, for either sign.
-/

namespace Published2.HatTriangle.HatTriangleSanity

open scoped Manifold ContDiff TensorProduct
open Set HeegaardFloer FloerAnalysis FarFloer.ContactIndependence

section Classes

open Complex Metric HeegaardFloer.ModelDisk HeegaardFloer.PlaneModel
open QuarterDisc TriangleModel ConstantTriangle

/-- The class of the quarter of the unit disc is counted for all basepoints outside. -/
theorem exists_isHatClass_quarter {k : ℕ} {w : Fin k → ℂ} (hw : ∀ i, w i ∈ outside) :
    ∃ ψ : TriangleClass (torus (single realArc)) (torus (single imagArc)) (torus (single roundArc))
        (pt 0) (pt I) (pt 1),
      IsHatClass (single realArc) (single imagArc) (single roundArc) w ψ ∧
        (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).Nonempty := by
  obtain ⟨u, ψ, -, hfree, hmem⟩ := exists_wFree_quarterTriangle hw
  exact ⟨ψ, ⟨hfree, isTriangleIndex_iff ψ⟩, u, hmem⟩

/-- With a basepoint inside the quarter no class of a holomorphic triangle is counted. -/
theorem not_isHatClass_inside {k : ℕ} {w : Fin k → ℂ} {i : Fin k} (hw : w i ∈ openQuarter)
    (ψ : TriangleClass (torus (single realArc)) (torus (single imagArc)) (torus (single roundArc))
      (pt 0) (pt I) (pt 1))
    (hψ : (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).Nonempty) :
    ¬ IsHatClass (single realArc) (single imagArc) (single roundArc) w ψ := fun h =>
  not_isWFree_inside hw hψ.some_mem h.1

/-- Without basepoints the class of the constant triangle at the common point of three lines is
not counted, its index not being zero. -/
theorem exists_not_isHatClass_constant (w : Fin 0 → ℂ) :
    ∃ ψ : TriangleClass (torus (single PlaneTriangle.horizontal))
        (torus (single PlaneTriangle.vertical)) (torus (single diagonal)) (pt 0) (pt 0) (pt 0),
      (triangleModuli 𝓘(ℝ, Fin 1 → ℂ) complexFamily ψ).Nonempty ∧
        ¬ IsHatClass (single PlaneTriangle.horizontal) (single PlaneTriangle.vertical)
          (single diagonal) w ψ := by
  obtain ⟨h, hmem, -⟩ := constantTriangle_mem
  exact ⟨_, ⟨_, hmem⟩, fun hψ => not_isTriangleIndex_zero _ ((hψ.2 0).2 rfl)⟩

end Classes

section General

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {a b c : Fin d → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)}
  (o : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) (w : Fin k → S)
  (K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))

/-- The rigid triangles that avoid the basepoints are those of the classes that are counted. -/
theorem mem_rigidTriangles_iff {x y v : SymmetricProductSpace S d}
    (u : C(Metric.closedBall (0 : ℂ) 1, SymmetricProductSpace S d)) :
    u ∈ rigidTriangles a b c w K x y v ↔
      ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x y v,
        IsHatClass a b c w ψ ∧ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ := by
  simp only [rigidTriangles, IsHatClass, mem_ofPred_eq, and_assoc]

/-- A coefficient of the map is the signed number of triangles in the classes that are counted. -/
theorem hatTriangleMap_coefficient {R : Type*} [CommRing R] [Finite ↥(torus a ∩ torus c)]
    (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)) :
    hatTriangleMap R o w K (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) v =
      (o.signedCount K x y v (IsHatClass a b c w) : R) := by
  classical
  have := Fintype.ofFinite ↥(torus a ∩ torus c)
  rw [hatTriangleMap, LinearMap.comp_apply, LinearEquiv.coe_coe,
    finsuppTensorFinsupp'_single_tmul_single, mul_one, Finsupp.linearCombination_single, one_smul,
    finsum_eq_sum_of_fintype, Finsupp.finsetSum_apply,
    Finset.sum_eq_single v (fun v' _ h => Finsupp.single_eq_of_ne' h)
      (fun h => absurd (Finset.mem_univ v) h), Finsupp.single_eq_same]

/-- Over the field with two elements the map is the map that counts triangles modulo two, where the
triangles that are counted have signs and are finitely many. -/
theorem hatTriangleMap_zmod_two [Finite ↥(torus a ∩ torus c)]
    (h : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
      TriangleOrientationTest.AreSigned o K (x := x) (y := y) (v := v) (IsHatClass a b c w)) :
    hatTriangleMap (ZMod 2) o w K = triangleMap a b c w K := by
  have e : ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
      (o.signedCount K x y v (IsHatClass a b c w) : ZMod 2) =
        ((rigidTriangles a b c w K x y v).ncard : ZMod 2) := fun x y v => by
    rw [TriangleOrientationTest.signedCount_mod_two o _ (h x y v)]
    exact congrArg (fun s : Set _ => (s.ncard : ZMod 2))
      (Set.ext fun u => (mem_rigidTriangles_iff w K u).symm)
  unfold hatTriangleMap triangleMap
  simp only [e]

end General

section GenusZero

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {k : ℕ} {a b c : Fin 0 → Set S}
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0))}

open HeegaardFloer.PointOrientation (pointOrientation)

/-- In genus zero, as on the diagram of the three-sphere without circles, the map sends the tensor
product of the generators to the generator times the sign `ε` of the one triangle; both signs
occur. -/
theorem exists_hatTriangleMap_point (ε : ℤˣ) (w : Fin k → S)
    {K : EndomorphismFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)} (hK : K ∈ 𝒦) :
    ∃ o : TriangleOrientation (pointOrientation 𝒥ab (torus a) (torus b))
        (pointOrientation 𝒥bc (torus b) (torus c)) (pointOrientation 𝒥ac (torus a) (torus c))
        Jab Jbc Jac 𝒦 ∅,
      ∀ (x : ↥(torus a ∩ torus b)) (y : ↥(torus b ∩ torus c)) (v : ↥(torus a ∩ torus c)),
        hatTriangleMap ℤ o w K (Finsupp.single x 1 ⊗ₜ Finsupp.single y 1) =
          Finsupp.single v (ε : ℤ) := by
  obtain ⟨z⟩ := ‹Nonempty S›
  refine ⟨IntegralTriangleMapSanity.pointTriangles ∅ ε, fun x y v => Finsupp.ext fun v' => ?_⟩
  have : Subsingleton ↥(torus a ∩ torus c) := ⟨fun _ _ => Subtype.ext (Subsingleton.elim _ _)⟩
  rw [Subsingleton.elim v' v, hatTriangleMap_coefficient, Finsupp.single_eq_same]
  have h := IntegralTriangleMapSanity.levelCount_point (𝒥ab := 𝒥ab) (𝒥bc := 𝒥bc) (𝒥ac := 𝒥ac)
    (Jab := Jab) (Jbc := Jbc) (Jac := Jac) ∅ ε z hK x y v 0
  rw [if_pos rfl] at h
  rw [Int.cast_id, ← h, TriangleOrientation.levelCount]
  refine congrArg (TriangleOrientation.signedCount _ K x y v)
    (funext fun ψ => propext ⟨fun _ => ?_, fun _ => ?_⟩)
  · exact ⟨GenusZeroTriangles.isTriangleIndex_iff ψ,
      GenusZeroTriangles.isTriangleMultiplicity_iff z ψ⟩
  · exact ⟨fun i => GenusZeroTriangles.isTriangleMultiplicity_iff (w i) ψ,
      GenusZeroTriangles.isTriangleIndex_iff ψ⟩

end GenusZero

end Published2.HatTriangle.HatTriangleSanity
