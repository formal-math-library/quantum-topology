import Canon.Other.Proofs.Algebra.CompletedQuasiHopf
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.UniversalR.Existence

/-!
# The constant term and the counits of the universal R-matrix

The counit kills the root vectors exactly, so it sends the quasi-R-matrix to `1` in either leg. As
it also sends the Cartan factor to `1`, both counits of `D Θ⁻¹` are `1`, and so is its constant
term.

## Main results

* `Canon.FormalQuantumGroup.coeff_zero_universalRMatrix`
* `Canon.FormalQuantumGroup.counit_universalRMatrix`
-/

open scoped TensorProduct
open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [CommRing k] [Algebra ℚ k]
  (a : I → I → ℤ) (d : I → kˣ)

/-- The constant term of the universal R-matrix is `1`. -/
theorem coeff_zero_universalRMatrix (w : List I) : coeff 0 (universalRMatrix a d w) = 1 := by
  have h := congrArg constantCoeff (universalRMatrix_mul_quasiRMatrix a d w)
  rw [map_mul, constantCoeff_quasiRMatrix, mul_one] at h
  rw [coeff_zero_eq_constantCoeff_apply, h]
  simp [cartanFactor, expSeries, ← coeff_zero_eq_constantCoeff_apply]

omit [Fintype I] in
/-- The counit turns the symmetries into itself. -/
theorem counit_braidWord (w : List I) (x : Free I k) :
    mapAlgHom (counit I k) (braidWord a d w x) = C (counit I k x) := by
  induction w generalizing x with
  | nil => simp [braidWord, constSeries, mapAlgHom_apply]
  | cons i w ih =>
    have hgen : ∀ y, mapAlgHom (counit I k) (braidSymmetry a d i y) = C (counit I k y) := fun y ↦
      DFunLike.congr_fun (FreeAlgebra.hom_ext (funext fun z ↦ by
        rcases z with j | j | j <;>
          simp only [Function.comp_apply, AlgHom.comp_apply, braidSymmetry,
            FreeAlgebra.lift_ι_apply, Sum.elim_inl, Sum.elim_inr]
        · simp [counit, freeH, mapAlgHom_apply, constSeries]
        all_goals
          split_ifs <;>
            simp [counit, freeE, freeF, mapAlgHom_apply, constSeries, PowerSeries.map_C]) :
        (mapAlgHom (counit I k)).comp (braidSymmetry a d i) =
          (constSeries k k).comp (counit I k)) y
    change mapAlgHom (counit I k) (HAdic.extend (braidSymmetry a d i) (braidWord a d w x)) = _
    rw [← HAdic.extend_map_left, show (mapAlgHom (counit I k)).comp (braidSymmetry a d i) =
      (constSeries k k).comp (counit I k) from AlgHom.ext hgen, HAdic.extend_constSeries_comp, ih]

omit [Fintype I] in
/-- The counit in either leg sends the quasi-R-matrix to `1`. -/
theorem counit_quasiRMatrix (w : List I) (j : Fin 2) :
    mapAlgHom (HAdic.counitLeg (counit I k) j) (quasiRMatrix a d w) = 1 := by
  have hleg : ∀ u : PowerSeries (Free I k),
      mapAlgHom (HAdic.counitLeg (counit I k) j) (legSeries j u) =
        mapAlgHom (Algebra.ofId k (⨂[k] _ : Fin 1, Free I k)) (mapAlgHom (counit I k) u) :=
    fun u ↦ by
      refine PowerSeries.ext fun N ↦ ?_
      simp only [legSeries, mapAlgHom_apply, coeff_map, RingHom.coe_coe]
      exact (tensorPowerLift_single _ _ j _).trans (by simp)
  have hterm : ∀ m : Fin w.length → ℕ, m ≠ 0 →
      mapAlgHom (HAdic.counitLeg (counit I k) j) (quasiRTerm a d w m) = 0 := fun m hm ↦ by
    obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
    have hzero : ∀ g : Fin w.length → Free I k, counit I k (g r) = 0 →
        mapAlgHom (HAdic.counitLeg (counit I k) j) (legSeries j (List.ofFn fun s ↦
          braidWord a d (w.take s) (g s) ^ m s).reverse.prod) = 0 := fun g hg ↦ by
      rw [hleg, map_list_prod (mapAlgHom (counit I k)), List.map_reverse, List.map_ofFn,
        List.prod_eq_zero, map_zero]
      rw [List.mem_reverse, List.mem_ofFn]
      refine ⟨r, ?_⟩
      rw [Function.comp_apply, map_pow, counit_braidWord, hg, map_zero, zero_pow hr]
    rw [quasiRTerm, map_mul, map_mul]
    fin_cases j
    · rw [show mapAlgHom _ (legSeries 0 _) = 0 from hzero (fun s ↦ freeF (w.get s))
        (by simp [counit, freeF]), zero_mul, mul_zero]
    · rw [show mapAlgHom _ (legSeries 1 _) = 0 from hzero (fun s ↦ freeE (w.get s))
        (by simp [counit, freeE]), mul_zero, mul_zero]
  refine PowerSeries.ext fun N ↦ ?_
  rw [mapAlgHom_apply, coeff_map, quasiRMatrix, coeff_mk, map_sum]
  refine (Fintype.sum_eq_single (fun _ ↦ 0) fun m hm ↦ ?_).trans ?_
  · have h := congrArg (coeff N) (hterm (fun r ↦ m r) fun h ↦ hm (funext fun r ↦
      Fin.ext (congrFun h r)))
    rwa [mapAlgHom_apply, coeff_map, map_zero] at h
  · rcases N with _ | N <;>
      simp [quasiRTerm, invFactorial, qFactorial, scalarSeries, coeff_one]

/-- The counit in either leg sends the universal R-matrix to `1`. -/
theorem counit_universalRMatrix (w : List I) (j : Fin 2) :
    mapAlgHom (HAdic.counitLeg (counit I k) j) (universalRMatrix a d w) = 1 := by
  have h := congrArg (mapAlgHom (HAdic.counitLeg (counit I k) j))
    (universalRMatrix_mul_quasiRMatrix a d w)
  rw [map_mul, counit_quasiRMatrix, mul_one] at h
  rw [h, cartanFactor, mapAlgHom_expSeries_apply]
  convert expSeries_zero_eq_one (k := k) (A := ⨂[k] _ : Fin 1, Free I k)
  simp only [map_smul, map_sum, cartanPair, map_mul, HAdic.counitLeg, tensorPowerLift_single]
  fin_cases j <;> simp [counit, freeH]

end Canon.FormalQuantumGroup

end
