import Canon.PL.Groupoid
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# An atlas on the line that is not piecewise linear

The line with the two global charts `x ↦ x` and `x ↦ x ^ 3` is a charted space whose coordinate
change is the cubing map.  A cubic meets the graph of an affine function in at most three points,
so the cubing map is nowhere a selection among finitely many affine maps: this charted space,
`PL.CubeLine`, is not a piecewise-linear manifold.
-/

namespace PL

open Set Filter Topology
open scoped Manifold

section Line

/-- An affine map of the line has the form `y ↦ c * y + d`. -/
theorem affineMap_real_apply (a : ℝ →ᵃ[ℝ] ℝ) (y : ℝ) : a y = (a 1 - a 0) * y + a 0 := by
  have h := a.apply_lineMap (0 : ℝ) 1 y
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add, sub_zero, smul_eq_mul, mul_one,
    add_zero] at h
  rw [h]
  ring

/-- A function on the line that agrees with every affine function only on a finite set is nowhere
a selection among finitely many affine maps. -/
theorem not_isAffineSelectionAt_of_finite_agree {f : ℝ → ℝ}
    (h : ∀ c d : ℝ, {y : ℝ | f y = c * y + d}.Finite) (x : ℝ) :
    ¬ IsAffineSelectionAt id f x := by
  rintro ⟨u, hu, A, hA⟩
  have hsub : u ⊆ ⋃ a ∈ A, {y : ℝ | f y = (a 1 - a 0) * y + a 0} := by
    intro y hy
    obtain ⟨a, ha, hf⟩ := hA y hy
    refine mem_biUnion ha ?_
    rw [mem_ofPred_eq, hf, id, affineMap_real_apply a y]
  exact (infinite_of_mem_nhds x hu)
    ((A.finite_toSet.biUnion fun a _ => h (a 1 - a 0) (a 0)).subset hsub)

/-- The cubing map agrees with an affine function at finitely many points only. -/
theorem finite_cube_eq_affine (c d : ℝ) : {y : ℝ | y ^ 3 = c * y + d}.Finite := by
  classical
  have hp :
      (Polynomial.X ^ 3 - Polynomial.C c * Polynomial.X - Polynomial.C d : Polynomial ℝ) ≠ 0 := by
    intro h0
    have h1 := congrArg (fun p : Polynomial ℝ => p.coeff 3) h0
    simp at h1
  refine (Polynomial.finite_setOfPred_isRoot hp).subset fun y hy => ?_
  rw [mem_ofPred_eq] at hy
  simp [Polynomial.IsRoot, hy]

/-- The cubing map is nowhere a selection among finitely many affine maps. -/
theorem not_isAffineSelectionAt_cube (x : ℝ) : ¬ IsAffineSelectionAt id (fun y : ℝ => y ^ 3) x :=
  not_isAffineSelectionAt_of_finite_agree finite_cube_eq_affine x

/-- The cubing map as a homeomorphism of the line. -/
noncomputable def cubeHomeo : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective (fun x : ℝ => x ^ 3) (Odd.strictMono_pow (by decide))
    (fun y => by
      rcases le_total 0 y with hy | hy
      · refine ⟨y ^ (1 / 3 : ℝ), ?_⟩
        change (y ^ (1 / 3 : ℝ)) ^ 3 = y
        rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
        norm_num
      · refine ⟨-(-y) ^ (1 / 3 : ℝ), ?_⟩
        change (-(-y) ^ (1 / 3 : ℝ)) ^ 3 = y
        have h : ((-y) ^ (1 / 3 : ℝ)) ^ 3 = -y := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (neg_nonneg.mpr hy)]
          norm_num
        rw [Odd.neg_pow (by decide), h, neg_neg])).toHomeomorph

/-- The real line, as a space of its own that is charted by the identity and by the cubing
map. -/
def CubeLine : Type := ℝ

/-- The line `CubeLine` carries the topology of the real line. -/
instance : TopologicalSpace CubeLine := inferInstanceAs (TopologicalSpace ℝ)

/-- The identity chart of the line `CubeLine`. -/
def cubeLineId : CubeLine ≃ₜ ℝ := Homeomorph.refl ℝ

/-- The cubing chart `x ↦ x ^ 3` of the line `CubeLine`. -/
noncomputable def cubeLineCube : CubeLine ≃ₜ ℝ := cubeHomeo

/-- Read in the identity chart of `CubeLine`, the cubing chart is the map `y ↦ y ^ 3`. -/
theorem cubeLineCube_cubeLineId_symm (y : ℝ) : cubeLineCube (cubeLineId.symm y) = y ^ 3 := rfl

/-- The two charts of the line `CubeLine`: the identity and the cubing map `x ↦ x ^ 3`. -/
noncomputable instance : ChartedSpace ℝ CubeLine where
  atlas := {cubeLineId.toOpenPartialHomeomorph, cubeLineCube.toOpenPartialHomeomorph}
  chartAt _ := cubeLineId.toOpenPartialHomeomorph
  mem_chart_source _ := mem_univ _
  chart_mem_atlas _ := mem_insert _ _

/-- The line charted by the identity and by the cubing map is not a piecewise-linear manifold:
the coordinate change between its two charts is not piecewise linear. -/
theorem not_hasGroupoid_cubeLine : ¬ HasGroupoid CubeLine (plGroupoid 𝓘(ℝ, ℝ)) := by
  intro h
  have hmem := h.compatible (e := cubeLineId.toOpenPartialHomeomorph)
    (e' := cubeLineCube.toOpenPartialHomeomorph) (mem_insert _ _) (mem_insert_of_mem _ rfl)
  have h0 := hmem.1 0 (by simp)
  refine not_isAffineSelectionAt_cube 0
    (h0.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_))
  exact (cubeLineCube_cubeLineId_symm y).symm

end Line

end PL
