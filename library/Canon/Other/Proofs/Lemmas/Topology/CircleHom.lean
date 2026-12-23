import Canon.Other.Proofs.Lemmas.Manifold.GreatCircle.Meridian
import Canon.Other.Proofs.Lemmas.Manifold.RiemannSphere
import Canon.Other.Proofs.Lemmas.Topology.ClosedCurveProduct
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Sphere

/-!
# Homomorphisms on the first homology of the circle

One turn generates the first homology of the circle, and closed curves in simply connected spaces
have the class zero.

## Main results

* `Canon.addMonoidHom_ext_circle`
* `Canon.closedCurveClass_eq_zero`
-/

noncomputable section

namespace Canon

/-- A homomorphism on the first homology of the circle is known from one turn. -/
theorem addMonoidHom_ext_circle {G : Type*} [AddCommGroup G]
    {u v : singularHomology 1 Circle →+ G}
    (h : u (closedCurveClass (ContinuousMap.id Circle)) =
      v (closedCurveClass (ContinuousMap.id Circle))) : u = v := by
  obtain ⟨E⟩ : Nonempty (singularHomology 1 Circle ≃+ ℤ) :=
    nonempty_singularHomology_sphere_equiv (E := ℂ) (m := 0) Complex.finrank_real_complex
  have hw : GreatCircle.winding (closedCurveClass (ContinuousMap.id Circle)) = 1 := by
    rw [closedCurveClass_eq_loopHomologyClass]
    exact GreatCircle.winding_turn
  set w := GreatCircle.winding (E.symm 1)
  have hlin : ∀ z, GreatCircle.winding z = E z * w := fun z => by
    conv_lhs => rw [← E.symm_apply_apply z, show E z = E z • (1 : ℤ) by simp, map_zsmul,
      map_zsmul, smul_eq_mul]
  rw [hlin] at hw
  have hgen : ∀ z, z = (E z * w) • closedCurveClass (ContinuousMap.id Circle) := fun z =>
    E.injective (by rw [map_zsmul, smul_eq_mul, mul_assoc, mul_comm w, hw, mul_one])
  refine AddMonoidHom.ext fun z => ?_
  rw [hgen z, map_zsmul, map_zsmul, h]

/-- A closed curve in a simply connected space has the class zero. -/
theorem closedCurveClass_eq_zero {X : Type} [TopologicalSpace X] [SimplyConnectedSpace X]
    (γ : C(Circle, X)) : closedCurveClass γ = 0 := by
  have : Subsingleton (AbelianizedFundamentalGroup X (γ 1)) :=
    RiemannSphere.firstHomology_subsingleton (γ 1)
  rw [closedCurveClass, Subsingleton.elim (abelianizedClass (curveClass γ)) 0, map_zero]
  rfl

end Canon

end
