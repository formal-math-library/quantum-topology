import Canon.Published3.SingularHomology.SphereDegree
import Canon.Lemmas.SingularHomology.CircleDegree
import Canon.Lemmas.SingularHomology.SphereSquareHomology
import Canon.Lemmas.Topology.AnnulusCore
import Canon.Topology.CircleMapDegree.Sanity

/-!
# Tests for the degree of a map of spheres

The degree is the only integer by which the map can act. It is `1` for the identity, `0` for a map
that misses a point, multiplicative, the same for homotopic maps, a unit for homotopy equivalences,
and `2` for the squaring map. For the circle it is the degree defined by the fundamental group.
-/

namespace Published3.SphereDegreeSanity

open Metric CategoryTheory

variable {n : ℕ} (f g : C(sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1,
  sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))

/-- The homology group on which the map acts is infinite cyclic. -/
theorem nonempty_homology_addEquiv :
    Nonempty ((TopCat.singularHomology ℤ (n + 1)).obj
      (TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ≃+ ℤ) := by
  obtain ⟨i⟩ := AlgebraicTopology.nonempty_singularHomology_sphere_linearEquiv
    (ModuleCat.of ℤ ℤ) n.succ_ne_zero
  exact ⟨i.toAddEquiv⟩

/-- The map acts on the homology as the multiplication by its degree. -/
theorem isSphereDegree_sphereDegree : IsSphereDegree f (sphereDegree f) :=
  (exists_isSphereDegree f).choose_spec

/-- A map has one degree only. -/
theorem isSphereDegree_iff (d : ℤ) : IsSphereDegree f d ↔ sphereDegree f = d := by
  refine ⟨fun h => ?_, fun h => h ▸ isSphereDegree_sphereDegree f⟩
  obtain ⟨i⟩ := nonempty_homology_addEquiv (n := n)
  have h1 := congrArg i ((isSphereDegree_sphereDegree f (i.symm 1)).symm.trans (h (i.symm 1)))
  rw [map_zsmul, map_zsmul, i.apply_symm_apply] at h1
  simpa using h1

/-- The identity has degree `1`. -/
theorem sphereDegree_id :
    sphereDegree (ContinuousMap.id (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) = 1 := by
  refine (isSphereDegree_iff _ 1).1 fun α => ?_
  rw [one_smul]
  exact congrArg (fun φ => φ.hom α) ((TopCat.singularHomology ℤ (n + 1)).map_id _)

/-- The degree of a composite is the product of the degrees. -/
theorem sphereDegree_comp : sphereDegree (f.comp g) = sphereDegree f * sphereDegree g := by
  refine (isSphereDegree_iff _ _).1 fun α => ?_
  rw [mul_smul, ← isSphereDegree_sphereDegree g α, ← isSphereDegree_sphereDegree f]
  exact congrArg (fun φ => φ.hom α)
    ((TopCat.singularHomology ℤ (n + 1)).map_comp (TopCat.ofHom g) (TopCat.ofHom f))

/-- Homotopic maps have the same degree. -/
theorem sphereDegree_eq_of_homotopic (h : f.Homotopic g) : sphereDegree f = sphereDegree g := by
  refine (isSphereDegree_iff _ _).1 fun α => ?_
  rw [← isSphereDegree_sphereDegree g α]
  exact congrArg (fun φ => φ.hom α) (AlgebraicTopology.singularHomologyFunctor_map_eq_of_homotopic
    (ModuleCat.of ℤ ℤ) (n + 1) (f := TopCat.ofHom f) (g := TopCat.ofHom g) h)

/-- A homotopy equivalence of a sphere has degree `1` or `-1`. -/
theorem sphereDegree_of_comp_homotopic_id (h : (f.comp g).Homotopic (ContinuousMap.id _)) :
    sphereDegree f = 1 ∨ sphereDegree f = -1 := by
  have h1 := sphereDegree_eq_of_homotopic _ _ h
  rw [sphereDegree_comp, sphereDegree_id] at h1
  exact Int.eq_one_or_neg_one_of_mul_eq_one h1

/-- A map that misses a point has degree `0`. -/
theorem sphereDegree_eq_zero_of_notMem_range {x : sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1}
    (hx : x ∉ Set.range f) : sphereDegree f = 0 := by
  refine (isSphereDegree_iff _ _).1 fun α => ?_
  have := Metric.contractibleSpace_sphere_compl_singleton x
  let i : TopCat.of ↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) ⟶
      TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) :=
    TopCat.ofHom ⟨Subtype.val, continuous_subtype_val⟩
  let g : TopCat.of (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1) ⟶
      TopCat.of ↥({x}ᶜ : Set (sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1)) :=
    TopCat.ofHom ⟨fun y => ⟨f y, fun h => hx ⟨y, h⟩⟩, f.continuous.subtype_mk _⟩
  have h0 : (TopCat.singularHomology ℤ (n + 1)).map i = 0 :=
    (AlgebraicTopology.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℤ ℤ)
      n.succ_ne_zero _).eq_of_src _ _
  have h1 := (TopCat.singularHomology ℤ (n + 1)).map_comp g i
  rw [h0, Limits.comp_zero] at h1
  rw [zero_smul]
  exact congrArg (fun φ => φ.hom α) h1

/-- The squaring map of the sphere has degree `2`. -/
theorem sphereDegree_squareMap : sphereDegree (SphereSquare.squareMap n) = 2 := by
  refine (isSphereDegree_iff _ _).1 fun α => ?_
  exact congrArg (fun φ => φ.hom α)
    (SphereSquare.singularHomology_map_squareMap (LinearEquiv.refl ℤ (ModuleCat.of ℤ ℤ)) n)

/-- On the circle, identified with the unit circle of the complex plane, it is the degree that is
defined by the fundamental group. -/
theorem sphereDegree_conj_circle (h : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (f : C(Circle, Circle)) :
    sphereDegree (n := 0) ((h : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp
      (f.comp (h.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)))) =
        Circle.mapDegree f := by
  set m := Circle.mapDegree f with hm
  have hf : f.Homotopic (Circle.zpowMap m) :=
    Circle.homotopic_of_degree_eq
      ((Circle.mapDegree_eq_degree f).symm.trans (Circle.degree_zpow m).symm)
  refine (sphereDegree_eq_of_homotopic _ _ ((ContinuousMap.Homotopic.refl _).comp
    (hf.comp (ContinuousMap.Homotopic.refl _)))).trans ((isSphereDegree_iff _ _).1 fun α => ?_)
  let F := TopCat.singularHomology ℤ 1
  have h1 (x : F.obj (TopCat.of Circle)) :
      (F.map (TopCat.ofHom (Circle.zpowMap m))).hom x = m • x := by
    apply (Hurewicz.circleHomologyOneEquiv (LinearEquiv.refl ℤ (ModuleCat.of ℤ ℤ))).injective
    exact (Hurewicz.circleHomologyOneEquiv_map_zpowMap _ m x).trans (map_zsmul _ m x).symm
  have h2 : F.map (TopCat.ofHom (h.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))) ≫
      F.map (TopCat.ofHom (h : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) = 𝟙 _ := by
    rw [← F.map_comp, ← F.map_id]
    exact congrArg F.map (TopCat.hom_ext (ContinuousMap.ext fun x => h.apply_symm_apply x))
  have h3 : (F.map (TopCat.ofHom (h : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)))).hom
      ((F.map (TopCat.ofHom (Circle.zpowMap m))).hom
        ((F.map (TopCat.ofHom
          (h.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle)))).hom α)) = m • α := by
    rw [h1, map_zsmul]
    exact congrArg (fun φ => m • φ.hom α) h2
  rw [← h3]
  have h4 : F.map (TopCat.ofHom ((h : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1)).comp
      ((Circle.zpowMap m).comp (h.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))))) =
      F.map (TopCat.ofHom (h.symm : C(sphere (0 : EuclideanSpace ℝ (Fin 2)) 1, Circle))) ≫
        F.map (TopCat.ofHom (Circle.zpowMap m)) ≫
        F.map (TopCat.ofHom (h : C(Circle, sphere (0 : EuclideanSpace ℝ (Fin 2)) 1))) := by
    rw [← F.map_comp, ← F.map_comp]
    rfl
  exact congrArg (fun φ => φ.hom α) h4

end Published3.SphereDegreeSanity
