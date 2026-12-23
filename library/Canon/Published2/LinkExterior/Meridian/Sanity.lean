/-
Tests for the meridians in the exterior of a link and their homology classes.
-/
import Canon.Published2.LinkExterior.Meridian
import Canon.Published2.SolidTori.Classes
import Canon.Published2.SolidTori.OpenFamily.Sanity
import Canon.Lemmas.Knot.TubeTwist
import Canon.Lemmas.Surface.Circle
import Canon.StandardForms.Blanchfield

/-!
# Tests for meridians in the exterior of a link

The meridian runs through the points of the library's meridian of the tube, on the boundary torus of
the component.  For a link of the 3-sphere its class has infinite order.  It vanishes in the
surrounding manifold, and in the complement of the link it is the class
`Published2.SolidTori.meridianClass`.
-/

namespace Published2.LinkExterior.MeridianSanity

open AlgebraicTopology Metric Homology
open scoped Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- At the angle `θ` the meridian is at the point of parameter `θ` of the library's meridian of the
tube. -/
theorem meridian_exp (T : Knot.Tube L) (i : Fin n) (θ : ℝ) :
    (meridian T i (Circle.exp θ) : M) = T.meridian i 0 θ := rfl

/-- The meridian of a component runs on the boundary torus of this component and on no other one. -/
theorem meridian_mem_boundaryTorus_iff (T : Knot.Tube L) (i j : Fin n) (u : Circle) :
    (meridian T i u : M) ∈ T.boundaryTorus j ↔ i = j := by
  exact T.apply_mem_boundaryTorus_iff.trans (and_iff_left (Circle.norm_coe u))

/-- The class of the meridian is the class of this closed curve in the library's sense. -/
theorem meridianClass_eq_curveClass (T : Knot.Tube L) (i : Fin n) :
    meridianClass T i = StandardForms.Blanchfield.curveClass (meridian T i) := rfl

/-- In the surrounding manifold the class of the meridian vanishes. -/
theorem map_meridianClass (T : Knot.Tube L) (i : Fin n) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(T.exterior, M)))).hom
        (meridianClass T i) = 0 := by
  refine (map_curveClass _ (meridian T i)).trans (curveClass_eq_zero ?_)
  exact Circle.nullhomotopic_of_extends_closedBall
    ⟨fun w => T i (0, w), (T.continuous i).comp (by fun_prop)⟩

/-- In the 3-sphere the class of the meridian of each component of a link has infinite order in the
exterior of the link. -/
theorem zsmul_meridianClass_eq_zero_iff
    {L : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n} (T : Knot.Tube L) (i : Fin n)
    (k : ℤ) : k • meridianClass T i = 0 ↔ k = 0 := by
  refine ⟨fun hk => ?_, fun hk => by rw [hk, zero_smul]⟩
  have : SimplyConnectedSpace (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :=
    EuclideanSpace.simplyConnectedSpace_sphere (n := 3) (by norm_num)
  have : PathConnectedSpace ↥(Set.range (L i))ᶜ := isPathConnected_iff_pathConnectedSpace.1
    (T.isPathConnected_compl_range i)
  let f : C(T.exterior, ↥(Set.range (L i))ᶜ) := ⟨fun x => ⟨x, fun ⟨t, ht⟩ => x.2 <|
    Set.mem_iUnion.2 ⟨i, (t, 0), ⟨trivial, mem_ball_self one_pos⟩, (T.core i t).trans ht⟩⟩,
      continuous_subtype_val.subtype_mk _⟩
  let c := f.comp (meridian T i)
  have h1 : k • curveClass c = 0 := by
    have h := congrArg (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).map (TopCat.ofHom f)).hom hk
    rwa [map_zsmul, map_zero, meridianClass, map_curveClass] at h
  rw [curveClass_eq_loopClass (FundamentalGroup.representsLoop_circleClass c), ← map_zsmul,
    ← ofMul_zpow, Hurewicz.loopClass_eq_zero_iff] at h1
  obtain ⟨φ, -, -, hφ⟩ := T.exists_monoidHom_ker_eq_commutator_sphere i
    (FundamentalGroup.circleLoop c) fun s => by
      show T i (0, (Circle.exp (2 * Real.pi * s) : ℂ)) = _
      rw [Circle.coe_exp]
      push_cast
      rfl
  have h3 := Abelianization.commutator_subset_ker φ h1
  have h4 : φ (FundamentalGroup.circleClass c) = Multiplicative.ofAdd 1 := hφ
  rw [MonoidHom.mem_ker, map_zpow, h4, ← ofAdd_zsmul] at h3
  simpa using h3

/-- In the complement of the link the class of the meridian is the class of the meridian of the
solid torus around the component. -/
theorem map_meridianClass_coresComplement (T : Knot.Tube L) (i : Fin n)
    (h : SolidTori.IsDisjointFamily fun j (p : Circle × closedBall (0 : ℂ) 1) =>
      T j (Complex.arg p.1, p.2))
    (f : C(T.exterior, SolidTori.coresComplement fun j (p : Circle × closedBall (0 : ℂ) 1) =>
      T j (Complex.arg p.1, p.2))) (hf : ∀ x, (f x : M) = x) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom f)).hom (meridianClass T i) = SolidTori.meridianClass h i := by
  refine (map_curveClass f (meridian T i)).trans (congrArg curveClass
    (ContinuousMap.ext fun u => Subtype.ext ((hf _).trans ?_)))
  show T i (0, (u : ℂ)) = T i (Complex.arg ((1 : Circle) : ℂ), (u : ℂ))
  simp

end Published2.LinkExterior.MeridianSanity
