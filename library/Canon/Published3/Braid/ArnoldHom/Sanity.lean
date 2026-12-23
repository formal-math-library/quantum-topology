import Canon.Braid.Arnold.Sanity
import Canon.Lemmas.Braid.Arnold.Cohomology
import Canon.Published3.Braid.ArnoldHom

/-!
# Tests for Arnold's homomorphism

The value on a generator takes the value `1` on the loop in which one point runs once around the
other, and the homomorphism is bijective.
-/

namespace Published3.ArnoldHomSanity

open AlgebraicTopology Braid

/-- The generator of a pair goes to the class of the difference of its points. -/
theorem arnoldHom_gen {n : ℕ} (i j : Fin n) :
    arnoldHom n (ArnoldAlgebra.gen i j) = DirectSum.of
      (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
      (arnoldClass i j) :=
  (isArnoldFamily_arnoldClass n).lift_gen i j

/-- A homomorphism of rings that sends each generator to the class of the difference is Arnold's
homomorphism. -/
theorem eq_arnoldHom {n : ℕ}
    (Φ : ArnoldAlgebra n →ₐ[ℤ] singularCohomologyRing ℤ (TopCat.configurationSpace (Fin n) ℂ))
    (h : ∀ i j : Fin n, i ≠ j → Φ (ArnoldAlgebra.gen i j) = DirectSum.of
      (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
      (arnoldClass i j)) :
    Φ = arnoldHom n := by
  have e := arnoldAlgebra_algHom_ext (Φ := Φ.toRingHom.toIntAlgHom)
    (Ψ := (isArnoldFamily_arnoldClass n).lift) fun i j hij =>
      (h i j hij).trans ((isArnoldFamily_arnoldClass n).lift_gen i j).symm
  exact AlgHom.ext fun x => DFunLike.congr_fun e x

/-- **Arnold's theorem**: the homomorphism is bijective. -/
theorem bijective_arnoldHom (n : ℕ) : Function.Bijective (arnoldHom n) := by
  have e : (arnoldHom n : ArnoldAlgebra n → _) = ArnoldAlgebra.toCohomology n :=
    congrArg (DFunLike.coe : (ArnoldAlgebra n →ₐ[ℤ] _) → _)
      (arnoldAlgebra_algHom_ext (Φ := (isArnoldFamily_arnoldClass n).lift)
        (Ψ := (ArnoldAlgebra.toCohomology n).toRingHom.toIntAlgHom) fun i j _ => by
          refine ((isArnoldFamily_arnoldClass n).lift_gen i j).trans ?_
          rw [arnoldClass_eq_directionClass]
          exact (ArnoldAlgebra.toCohomology_gen i j).symm)
  rw [e]
  exact ArnoldAlgebra.bijective_toCohomology n

/-- The component of degree one of the image of a generator is the class of the difference. -/
theorem component_arnoldHom_gen {n : ℕ} (i j : Fin n) :
    DirectSum.component ℤ ℕ
        (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1
        (arnoldHom n (ArnoldAlgebra.gen i j)) = arnoldClass i j := by
  refine (congrArg _ (arnoldHom_gen i j)).trans ?_
  exact DirectSum.component.lof_self ℤ
    (M := fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin n) ℂ) ℤ d) 1 _

/-- When the first of two points runs once counterclockwise around the second, the image of the
generator has the value `1`. -/
theorem value_counterclockwise (γ : C(Circle, TopCat.configurationSpace (Fin 2) ℂ))
    (hγ : ∀ w, (γ w).1 = ![(w : ℂ), 0]) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ
      (DirectSum.component ℤ ℕ
        (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin 2) ℂ) ℤ d) 1
        (arnoldHom 2 (ArnoldAlgebra.gen 0 1)))) = 1 := by
  rw [component_arnoldHom_gen]
  exact (ArnoldSanity.value_counterclockwise γ hγ).1

/-- The image of the generator of a pair with a third point, which is far away, has the value `0`
on such a loop. -/
theorem value_far (γ : C(Circle, TopCat.configurationSpace (Fin 3) ℂ))
    (hγ : ∀ w, (γ w).1 = ![(w : ℂ), 0, 3]) :
    singularCohomologyOneCircle ℤ ℤ (singularCohomologyB.map ℤ ℤ 1 γ
      (DirectSum.component ℤ ℕ
        (fun d => singularCohomologyB ℤ (TopCat.configurationSpace (Fin 3) ℂ) ℤ d) 1
        (arnoldHom 3 (ArnoldAlgebra.gen 1 2)))) = 0 := by
  rw [component_arnoldHom_gen]
  exact (ArnoldSanity.value_far γ hγ).2

end Published3.ArnoldHomSanity
