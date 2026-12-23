import Canon.Lemmas.FundamentalGroup.FreeLoopHomotopy
import Canon.Lemmas.Manifold.WindingHomCircle
import Canon.Lemmas.SingularHomology.LoopChain
import Canon.Published3.Manifold3.FillingCore

/-!
# Tests for the core of a Dehn filling

* `Properties`: in the filling the core is homotopic to each curve on the torus that runs once along
  the solid torus, so it has the same class.
* `Values`: in the solid torus, the filling of a torus, the core runs once around; in the 3-sphere,
  the union of two solid tori, its class is zero.
-/

namespace Published3.FillingCoreSanity

open AlgebraicTopology

noncomputable section

section Properties

/-- The curve `z ↦ b i (z, u)` on the `i`-th torus, in the filling. -/
def rimCurve {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S)) (i : ι)
    (u : Circle) : C(Circle, DehnFilling b) where
  toFun z := DehnFilling.ofSpace b (b i (z, u))
  continuous_toFun := continuous_quot_mk.comp (continuous_inl.comp (by fun_prop))

/-- The core is homotopic in the filling to each curve `z ↦ b i (z, u)` on the torus. -/
theorem fillingCore_homotopic {S ι : Type*} [TopologicalSpace S] (b : ι → C(Circle × Circle, S))
    (i : ι) (u : Circle) : (fillingCore b i).Homotopic (rimCurve b i u) := by
  refine ⟨{
    toFun := fun p => DehnFilling.ofSolidTorus b i (p.2, ⟨p.1 * u, by
      rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg p.1.2.1]
      exact p.1.2.2⟩)
    continuous_toFun := continuous_quot_mk.comp (continuous_inr.comp
      (continuous_sigmaMk.comp (by fun_prop)))
    map_zero_left := fun z => ?_
    map_one_left := fun z => ?_ }⟩
  · exact congrArg (fun w => DehnFilling.ofSolidTorus b i (z, w)) (Subtype.ext (by simp))
  · refine Eq.trans ?_ (Quot.sound ⟨i, z, u, rfl, rfl⟩)
    exact congrArg (fun w => DehnFilling.ofSolidTorus b i (z, w)) (Subtype.ext (by simp))

variable {S ι : Type} [TopologicalSpace S] (b : ι → C(Circle × Circle, S)) (i : ι)

/-- The class of the core is that of each curve `z ↦ b i (z, u)` on the torus. -/
theorem fillingCoreClass_eq (u : Circle) :
    fillingCoreClass b i = cycleClass ℤ (singularChainComplexB ℤ (DehnFilling b)) 1
      (singularChainComplexB.ofSimplex ℤ 1 ((rimCurve b i u).comp Circle.loopSimplex)) :=
  Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ (fillingCore_homotopic b i u)

/-- A circle-valued function on the filling that is `(z, w) ↦ z ^ n` on the `i`-th solid torus has
winding number `n` along the core. -/
theorem apply_fillingCoreClass {F : DehnFilling b → ℂ}
    {α : (singularChainComplexB ℤ (DehnFilling b)).homology 1 →+ ℤ} (hα : IsWindingHom F α) {n : ℤ}
    (hF : ∀ p, F (DehnFilling.ofSolidTorus b i p) = (p.1 : ℂ) ^ n) :
    α (fillingCoreClass b i) = n := by
  have h := hα.2.2 ((fillingCore b i).comp Circle.loopSimplex)
    ⟨fun x => n * stdSimplexHomeomorphUnitInterval x, by fun_prop⟩
    (congrArg (fillingCore b i) (Circle.loopSimplex_vertex_zero.trans
      Circle.loopSimplex_vertex_one.symm)) fun x => ?_
  · refine Int.cast_injective (h.trans ?_)
    change n * (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 1) : ℝ) -
      n * (stdSimplexHomeomorphUnitInterval (stdSimplex.vertex 0) : ℝ) = n
    rw [Circle.homeo_vertex_one, Circle.homeo_vertex_zero]
    simp
  · refine (hF _).trans ?_
    change (Circle.exp (2 * Real.pi * stdSimplexHomeomorphUnitInterval x) : ℂ) ^ n =
      Complex.exp (2 * Real.pi * ((n * stdSimplexHomeomorphUnitInterval x : ℝ) : ℂ) * Complex.I)
    rw [Circle.coe_exp, ← Complex.exp_int_mul]
    push_cast
    ring_nf

end Properties

section Values

/-- In the solid torus `S¹ × D²`, which is the filling of the torus `S¹ × S¹` along itself, the core
runs once around the first factor. -/
theorem exists_hom_solidTorus :
    ∃ α : (singularChainComplexB ℤ
        (DehnFilling fun _ : Unit => ContinuousMap.id (Circle × Circle))).homology 1 →+ ℤ,
      α (fillingCoreClass (fun _ : Unit => ContinuousMap.id (Circle × Circle)) ()) = 1 := by
  obtain ⟨α, hα⟩ := exists_addEquiv_isWindingHom_circle
  let p : C(DehnFilling fun _ : Unit => ContinuousMap.id (Circle × Circle), Circle) :=
    { toFun := Quot.lift (Sum.elim Prod.fst fun q => q.2.1) (by
        rintro _ _ ⟨_, z, u, rfl, rfl⟩
        rfl)
      continuous_toFun := continuous_quot_lift _ (continuous_fst.sumElim
        (continuous_sigma fun _ => continuous_fst)) }
  exact ⟨_, apply_fillingCoreClass _ _ (hα.comp_continuousMap p) fun _ => (zpow_one _).symm⟩

/-- The torus `S¹ × S¹` in the boundary of the solid torus `D² × S¹`. -/
def outerTorus (_ : Unit) : C(Circle × Circle, Metric.closedBall (0 : ℂ) 1 × Circle) where
  toFun p := (⟨p.1, mem_closedBall_zero_iff.mpr (Circle.norm_coe p.1).le⟩, p.2)

/-- In the 3-sphere `D² × S¹ ∪ S¹ × D²` the class of the core is zero. -/
theorem fillingCoreClass_sphere : fillingCoreClass outerTorus () = 0 := by
  have h : (rimCurve outerTorus () 1).Homotopic
      (ContinuousMap.const Circle (DehnFilling.ofSpace outerTorus (0, 1))) := by
    refine ⟨{
      toFun := fun p => DehnFilling.ofSpace outerTorus (⟨(1 - p.1 : ℝ) * p.2, by
        rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
          Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr p.1.2.2)]
        exact sub_le_self _ p.1.2.1⟩, 1)
      continuous_toFun := continuous_quot_mk.comp (continuous_inl.comp (by fun_prop))
      map_zero_left := fun z => ?_
      map_one_left := fun z => ?_ }⟩
    · exact congrArg (fun w => DehnFilling.ofSpace outerTorus (w, 1)) (Subtype.ext (by simp))
    · exact congrArg (fun w => DehnFilling.ofSpace outerTorus (w, 1)) (Subtype.ext (by simp))
  have hr : FundamentalGroup.RepresentsLoop (1 : FundamentalGroup (DehnFilling outerTorus) _)
      (ContinuousMap.const Circle (DehnFilling.ofSpace outerTorus (0, 1))) :=
    FundamentalGroup.representsLoop_fromPath (Path.refl _) _ fun _ => rfl
  rw [fillingCoreClass_eq outerTorus () 1,
    Circle.cycleClass_comp_loopSimplex_eq_of_homotopic ℤ h, ← symm_loopChain,
    cycleClass_loopChain hr, ofMul_one, map_zero]
  rfl

end Values

end

end Published3.FillingCoreSanity
