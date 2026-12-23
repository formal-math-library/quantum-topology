/-
Tests for the homology classes of meridians and longitudes of solid tori.
-/
import Canon.Published2.SolidTori.Classes
import Canon.Published2.SolidTori.Meridian.Sanity
import Canon.Published2.TubeLongitude
import Canon.Lemmas.Links2.SolidTori.Angle
import Canon.StandardForms.Blanchfield

/-!
# Tests for classes of meridians and longitudes

The classes are those of the closed curves in the library's sense.  For a solid torus of revolution
in three-space the class of the meridian has infinite order and that of the longitude is zero.  In
the surrounding space the class of a meridian vanishes and that of a longitude is the class of the
core.
-/

namespace Published2.SolidTori.ClassesSanity

open AlgebraicTopology Metric MeridianSanity Homology

section General

variable {X : Type} [TopologicalSpace X] {ι : Type*} {ν : ι → Circle × closedBall (0 : ℂ) 1 → X}

/-- The class of the meridian is the class of this closed curve in the library's sense, whichever
point of the circle the meridian lies over. -/
theorem meridianClass_eq_curveClass (h : IsDisjointFamily ν) (i : ι) (z : Circle) :
    meridianClass h i = StandardForms.Blanchfield.curveClass (meridian h i z) := by
  refine curveClass_eq_of_homotopic (c' := meridian h i z) ⟨?_⟩
  exact
    { toFun := fun p => meridian h i (Circle.exp (p.1 * Complex.arg z)) p.2
      continuous_toFun := by
        refine Continuous.subtype_mk ((h.isEmbedding i).continuous.comp ?_) _
        fun_prop
      map_zero_left := fun u => by simp
      map_one_left := fun u => by simp [Circle.exp_arg] }

/-- The class of the longitude is the class of this closed curve in the library's sense, whichever
point of the boundary of the disc the longitude runs through. -/
theorem longitudeClass_eq_curveClass (h : IsDisjointFamily ν) (i : ι) (u : Circle) :
    longitudeClass h i = StandardForms.Blanchfield.curveClass (longitude h i u) := by
  refine curveClass_eq_of_homotopic (c' := longitude h i u) ⟨?_⟩
  exact
    { toFun := fun p => longitude h i (Circle.exp (p.1 * Complex.arg u)) p.2
      continuous_toFun := by
        refine Continuous.subtype_mk ((h.isEmbedding i).continuous.comp ?_) _
        fun_prop
      map_zero_left := fun z => by simp
      map_one_left := fun z => by simp [Circle.exp_arg] }

/-- In the whole space the class of the meridian vanishes, since the meridian bounds a disc of the
solid torus. -/
theorem map_meridianClass (h : IsDisjointFamily ν) (i : ι) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(coresComplement ν, X)))).hom
        (meridianClass h i) = 0 := by
  refine (map_curveClass _ (meridian h i 1)).trans (curveClass_eq_zero ?_)
  exact Circle.nullhomotopic_of_extends_closedBall
    ⟨fun w => ν i (1, w), (h.isEmbedding i).continuous.comp (by fun_prop)⟩

/-- In the whole space the class of the longitude is the class of the core. -/
theorem map_longitudeClass (h : IsDisjointFamily ν) (i : ι) (c : C(Circle, X))
    (hc : ∀ z, c z = ν i (z, 0)) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ (ULift.{0} ℤ))).map
      (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ : C(coresComplement ν, X)))).hom
        (longitudeClass h i) = curveClass c := by
  refine (map_curveClass _ (longitude h i 1)).trans (curveClass_eq_of_homotopic ⟨?_⟩)
  exact
    { toFun := fun p => ν i (p.2, ⟨((1 - p.1 : ℝ) : ℂ), by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_eq_abs, abs_le]
        constructor <;> linarith [p.1.2.1, p.1.2.2]⟩)
      continuous_toFun := (h.isEmbedding i).continuous.comp (by fun_prop)
      map_zero_left := fun u => congrArg (fun w => ν i (u, w)) (Subtype.ext (by simp))
      map_one_left := fun u => (congrArg (fun w => ν i (u, w)) (Subtype.ext (by simp))).trans
        (hc u).symm }

/-- The longitude of a tube of a knot through the point `1` is the official longitude of the
tube. -/
theorem longitude_isTube {K : Set X} {μ : Circle × closedBall (0 : ℂ) 1 → X} (h : Knot.IsTube K μ)
    (z : Circle) : (longitude (isDisjointFamily_of_isTube h) () 1 z : X) =
      Published2.TubeLongitude.longitude h z := rfl

end General

/-- The class of the meridian of a solid torus of revolution in three-space has infinite order: the
meridian runs once around the core. -/
theorem zsmul_meridianClass_revolution_eq_zero_iff
    (h : IsDisjointFamily fun _ : Unit => revolution 0) (k : ℤ) :
    k • meridianClass h () = 0 ↔ k = 0 := by
  obtain ⟨a, ha⟩ := exists_angle
  exact zsmul_curveClass_eq_zero_iff (a := a) (c := meridian h () 1)
    (ContinuousMap.ext fun u => ha _ 1 u rfl) k

/-- The class of the longitude of a solid torus of revolution is zero: the longitude bounds a disc
that lies under the core. -/
theorem longitudeClass_revolution (h : IsDisjointFamily fun _ : Unit => revolution 0) :
    longitudeClass h () = 0 := by
  let d : C(closedBall (0 : ℂ) 1, coresComplement fun _ : Unit => revolution 0) :=
    ⟨fun w => ⟨(3 * (w : ℂ), ‖(w : ℂ)‖ - 1), fun hw => by
      obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 hw
      have h1 : ‖(2 : ℂ) * z‖ = ‖3 * (w : ℂ)‖ := by
        simpa [revolution] using congrArg (fun y : ℂ × ℝ => ‖y.1‖) hz
      have h2 : ‖(w : ℂ)‖ - 1 = 0 := by
        simpa [revolution] using (congrArg Prod.snd hz).symm
      rw [norm_mul, norm_mul, Circle.norm_coe, Complex.norm_ofNat, Complex.norm_ofNat] at h1
      linarith⟩, by fun_prop⟩
  refine curveClass_eq_zero (c := longitude h () 1) ?_
  have hd : longitude h () 1 = d.comp Circle.toClosedBall := by
    ext1 u
    refine Subtype.ext (Prod.ext ?_ ?_)
    · show ((2 + (1 : ℂ).re : ℝ) : ℂ) * u = 3 * u
      norm_num
    · show (1 : ℂ).im + 0 = ‖(u : ℂ)‖ - 1
      simp [Circle.norm_coe]
  rw [hd]
  exact Circle.nullhomotopic_of_extends_closedBall d

end Published2.SolidTori.ClassesSanity
