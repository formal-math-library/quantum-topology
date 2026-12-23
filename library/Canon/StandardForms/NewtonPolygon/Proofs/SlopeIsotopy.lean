/-
Curves of a given slope on the boundary torus of a tube are isotopic to the straight one.
-/
import Canon.Knot.Tube
import Canon.Lemmas.Knot.ExteriorGroup
import Canon.Slope.BoundarySlope
import Canon.StandardForms.NewtonPolygon.Proofs.TorusIsotopy
import Canon.Surface.Multicurve

/-!
# Slope curves on the boundary torus of a tube

The parametrisation `(z, w) ↦ T 0 (arg z, w)` carries the torus `S¹ × S¹` onto the boundary torus
of a tube of a knot.  It turns the isotopy of a simple closed curve of slope `p / q` to the straight
one on `S¹ × S¹` into an isotopy inside the boundary torus.

## Main results

* `StandardForms.NewtonPolygon.isotopicB_of_isSlopeCurve`.
-/

open Set Topology
open scoped Manifold

noncomputable section

namespace StandardForms.NewtonPolygon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [T2Space M]
  {K : Knot.Link (𝓡 3) M 1}

/-- The parametrisation `(z, w) ↦ T 0 (arg z, w)` of the boundary torus of the tube `T`. -/
theorem exists_homeomorph_boundaryTorus (T : Knot.Tube K) :
    ∃ e : Circle × Circle ≃ₜ ↥(T.boundaryTorus 0), ∀ s t : ℝ,
      (e (Circle.exp s, Circle.exp t) : M) = T 0 (s, Complex.exp (t * Complex.I)) := by
  have hmem : ∀ x : Circle × Circle,
      T 0 (Complex.arg (x.1 : ℂ), (x.2 : ℂ)) ∈ T.boundaryTorus 0 := fun x =>
    T.apply_mem_boundaryTorus_iff.2 ⟨rfl, Circle.norm_coe x.2⟩
  let f : Circle × Circle → ↥(T.boundaryTorus 0) := fun x => ⟨_, hmem x⟩
  have hf : Continuous f :=
    ((continuous_subtype_val.comp continuous_subtype_val).comp
      T.boundaryTorusMap.continuous).subtype_mk _
  have hbij : Function.Bijective f := by
    refine ⟨fun x y h => T.bijective_boundaryTorusMap.1 ?_, ?_⟩
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val h :))
    · rintro ⟨_, ⟨t, w⟩, ⟨-, hw⟩, rfl⟩
      have hw' : ‖w‖ = 1 := by simpa using hw
      exact ⟨(Circle.exp t, ⟨w, mem_sphere_zero_iff_norm.2 hw'⟩),
        Subtype.ext (T.apply_arg_exp 0 t w)⟩
  refine ⟨hf.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hbij), fun s t => ?_⟩
  change T 0 (Complex.arg (Circle.exp s : ℂ), (Circle.exp t : ℂ)) = _
  rw [T.apply_arg_exp, Circle.coe_exp]

/-- A simple closed curve of slope `p / q` on the boundary torus of a tube is isotopic in the torus
to the curve that runs `p` times along the meridian and `q` times along the parallel. -/
theorem isotopicB_of_isSlopeCurve (T : Knot.Tube K) {C : Set M} {p q : ℤ}
    (hC : T.IsSlopeCurve 0 C p q) :
    Surface.IsotopicB (X := ↥(T.boundaryTorus 0)) (Subtype.val ⁻¹' C)
      (Subtype.val ⁻¹'
        range fun t : ℝ => T 0 (q * t, Complex.exp (p * t * Complex.I))) := by
  obtain ⟨hpq, a, b, ha, hb, haper, hbper, hinj, rfl⟩ := hC
  obtain ⟨e, he⟩ := exists_homeomorph_boundaryTorus T
  have hpre : ∀ u v : ℝ → ℝ,
      (Subtype.val ⁻¹' range (fun t => T 0 (u t, Complex.exp (v t * Complex.I))) :
          Set ↥(T.boundaryTorus 0)) =
        e '' range (fun t => (Circle.exp (u t), Circle.exp (v t))) := fun u v => by
    ext x
    simp only [mem_preimage, mem_range, ← range_comp, Function.comp_apply, ← he]
    exact exists_congr fun t => Subtype.coe_inj
  obtain ⟨h, hhc, hh0, hh1⟩ := exists_isotopy_slopeLine hpq ha hb haper hbper fun s t hst =>
    hinj s t (by rw [← he, ← he, hst])
  refine ⟨fun x => e (h x.1 (e.symm x.2)),
    e.continuous.comp (hhc.comp (continuous_fst.prodMk
      (e.symm.continuous.comp (continuous_subtype_val.comp continuous_snd)))),
    fun t => ((e.symm.trans (h t)).trans e).isEmbedding.comp IsEmbedding.subtypeVal,
    fun x => by simp [hh0], ?_⟩
  have hstraight : (Subtype.val ⁻¹'
      range (fun t : ℝ => T 0 (q * t, Complex.exp (p * t * Complex.I))) :
        Set ↥(T.boundaryTorus 0)) = e '' range (fun z : Circle => (z ^ q, z ^ p)) := by
    rw [← Circle.exp_surjective.range_comp fun z : Circle => (z ^ q, z ^ p)]
    simp only [Function.comp_def, ← Circle.exp_intCast_mul]
    rw [← hpre]
    simp
  rw [hstraight, ← hh1, show (fun x : ↥(Subtype.val ⁻¹'
      range fun t => T 0 (a t, Complex.exp (b t * Complex.I))) => e (h 1 (e.symm x.1))) =
    (e ∘ h 1 ∘ e.symm) ∘ Subtype.val from rfl, range_comp, Subtype.range_coe, hpre,
    ← image_comp, ← image_comp]
  congr 1
  ext x
  simp

end StandardForms.NewtonPolygon
