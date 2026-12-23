import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.CoefficientMap
import Canon.Other.Proofs.Lemmas.Skein.Stated.Invariants
import Canon.Other.Proofs.Lemmas.Skein.Stated.Lift
import Canon.Other.Proofs.Lemmas.Skein.Stated.Relators
import Canon.Other.Proofs.Lemmas.Skein.Stated.ClassSum
import Canon.Other.Proofs.Skein.QuantumTrace.StatedTrace

/-!
# Change of coefficients for quantum traces

A homomorphism of coefficient rings sends a quantum trace to a quantum trace, whose values on
stated tangles are those of the given one with the homomorphism applied to the coefficients.

## Main results

* `Canon.Skein.StatedSkeinAlgebra.exists_algHom_comp`: semilinear homomorphisms act on maps out
  of stated skein algebras.
* `Canon.IdealTriangulation.IsQuantumTrace.exists_coeffMap`: the trace after a change of
  coefficients.
-/

noncomputable section

open scoped Manifold TensorProduct

namespace Canon

namespace Skein.StatedSkeinAlgebra

open scoped ContDiff

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : ManifoldOrientation (𝓡∂ 2) F} {R R' : Type*} [CommRing R]
  [CommRing R'] {B B' : Type*} [Ring B] [Algebra R B] [Ring B'] [Algebra R' B']

/-- A semilinear homomorphism after a map out of the stated skein algebra gives a map out of the
stated skein algebra with the new coefficients, with the same values on stated tangles. -/
theorem exists_algHom_comp {u : Rˣ} (φ : R →+* R') {v : R'ˣ}
    (hv : Units.map (φ : R →* R') u = v) (c : B →+* B') (hc : ∀ r x, c (r • x) = φ r • c x)
    (f : StatedSkeinAlgebra o u →ₐ[R] B) :
    ∃ f' : StatedSkeinAlgebra o v →ₐ[R'] B', ∀ α, f' (mk o v α) = c (f (mk o u α)) := by
  subst hv
  obtain ⟨f', hf', -⟩ := existsUnique_algHom (o := o) (u := Units.map (φ : R →* R') u)
    (fun α => c (f (mk o u α)))
    (fun α β h => by simp only [mk_eq_of_isIsotopic (o := o) (u := u) (.rel _ _ h)])
    (by simp only [mk_empty, map_one])
    (fun α β => by simp only [← mk_mul_mk, map_mul])
    (fun α αA αB h => by
      simp only [mk_kauffman h, map_add, map_smul, hc]
      simp [← map_inv])
    (fun β α h => by
      simp only [mk_trivialLoop h, map_smul, hc]
      simp [← map_inv])
    (fun β α h => by
      simp only [mk_capExtension h, map_smul, hc]
      simp [← map_inv])
    (fun ε β α h => by simp only [mk_capExtension_self h, map_zero])
    (fun α α' β h => by
      simp only [mk_boundaryTriple h, map_add, map_smul, hc]
      simp [← map_inv])
  exact ⟨f', hf'⟩

end Skein.StatedSkeinAlgebra

namespace BasedQuantumTorus

variable {R R' : Type*} [CommRing R] [CommRing R'] {n : Type*} [Fintype n] {κ : n → Type*}
  [∀ k, Fintype (κ k)] {u : Rˣ} {u' : R'ˣ} {L : ∀ k, Matrix (κ k) (κ k) ℤ}

omit [Fintype n] in
/-- The change of coefficients acts on tensor products of based quantum tori factor by factor. -/
theorem exists_coeffMap_tprod (φ : R →+* R') (h : Units.map (φ : R →* R') u = u') :
    ∃ Ψ : (⨂[R] k, BasedQuantumTorus u (L k)) →+ ⨂[R'] k, BasedQuantumTorus u' (L k),
      (∀ r x, Ψ (r • x) = φ r • Ψ x) ∧
      ∀ x, Ψ (PiTensorProduct.tprod R x) =
        PiTensorProduct.tprod R' fun k => coeffMap φ h (x k) := by
  let _ : Module R (⨂[R'] k, BasedQuantumTorus u' (L k)) := Module.compHom _ φ
  let m : MultilinearMap R (fun k => BasedQuantumTorus u (L k))
      (⨂[R'] k, BasedQuantumTorus u' (L k)) :=
    { toFun := fun x => PiTensorProduct.tprod R' fun k => coeffMap φ h (x k)
      map_update_add' := fun x i a b => by
        simp only [Function.apply_update (fun k => ⇑(coeffMap φ h (L := L k))) x i, map_add,
          MultilinearMap.map_update_add]
      map_update_smul' := fun x i r a => by
        simp only [Function.apply_update (fun k => ⇑(coeffMap φ h (L := L k))) x i,
          coeffMap_smul, MultilinearMap.map_update_smul]
        rfl }
  exact ⟨(PiTensorProduct.lift m).toAddMonoidHom, fun r x => map_smul (PiTensorProduct.lift m) r x,
    fun x => PiTensorProduct.lift.tprod x⟩

/-- The gluing map commutes with the change of coefficients. -/
theorem apply_gluingMapPi {ι : Type*} [Fintype ι] {L₀ : Matrix ι ι ℤ} {u₀ : Rˣ} {u₀' : R'ˣ}
    {φ : R →+* R'} (h₀ : Units.map (φ : R →* R') u₀ = u₀') (h : Units.map (φ : R →* R') u = u')
    {Ψ : (⨂[R] k, BasedQuantumTorus u (L k)) →+ ⨂[R'] k, BasedQuantumTorus u' (L k)}
    (hs : ∀ r x, Ψ (r • x) = φ r • Ψ x)
    (ht : ∀ x, Ψ (PiTensorProduct.tprod R x) =
      PiTensorProduct.tprod R' fun k => coeffMap φ h (x k))
    (π : ∀ k, κ k → ι) (x : BasedQuantumTorus u₀ L₀) :
    Ψ (gluingMapPi u₀ L₀ u L π x) = gluingMapPi u₀' L₀ u' L π (coeffMap φ h₀ x) := by
  have := mem_span_monomial u₀ L₀ x
  induction this using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, rfl⟩ := hx
    simp [gluingMapPi_monomial, ht]
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, hx, hy]
  | smul r x _ hx => rw [map_smul, hs, hx, coeffMap_smul, map_smul]

end BasedQuantumTorus

namespace IdealTriangulation

open Skein BasedQuantumTorus MulOpposite

variable {S : MarkedSurface} {T : IdealTriangulation S} {R R' : Type*} [CommRing R] [CommRing R']
  {ω : Rˣ}

/-- A quantum trace gives one after a change of coefficients, with the changed values. -/
theorem IsQuantumTrace.exists_coeffMap
    {f : StatedSkeinAlgebra S.puncturedOrientation ω⁻¹ →ₐ[R] (T.gluing.balancedAlgebra ω)ᵐᵒᵖ}
    (hf : T.IsQuantumTrace ω f) (φ : R →+* R') {ω' : R'ˣ}
    (h : Units.map (φ : R →* R') ω = ω') :
    ∃ f', T.IsQuantumTrace ω' f' ∧ ∀ α,
      ((unop (f' (StatedSkeinAlgebra.mk S.puncturedOrientation ω'⁻¹ α)) :
          T.gluing.balancedAlgebra ω') : T.gluing.ChekhovFockAlgebra ω') =
        coeffMap φ h ((unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
          T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω) := by
  obtain ⟨G, Tp, π, g, htri, hG, hcorner, hsum⟩ := hf
  have h' : Units.map (φ : R →* R') ω⁻¹ = ω'⁻¹ := by rw [map_inv, h]
  obtain ⟨f', hf'⟩ := StatedSkeinAlgebra.exists_algHom_comp φ h'
    (RingHom.op (T.gluing.balancedCoeffMap φ h))
    (fun r x => unop_injective (Subtype.ext
      (coeffMap_smul φ h r ((unop x : T.gluing.balancedAlgebra ω) :
        T.gluing.ChekhovFockAlgebra ω))))
    f
  choose g' hg' using fun k => StatedSkeinAlgebra.exists_algHom_comp φ h'
    (RingHom.op (coeffMap φ h : (Tp k).gluing.ChekhovFockAlgebra ω →+* _))
    (fun r x => unop_injective (coeffMap_smul φ h r (unop x))) (g k)
  refine ⟨f', ⟨G, Tp, π, g', htri, hG, fun k α p q hα hpq t n hp hq => ?_, fun α β hβ => ?_⟩,
    fun α => congrArg Subtype.val (congrArg unop (hf' α))⟩
  · have e := hcorner k α p q hα hpq t n hp hq
    simp only [hg', RingHom.op_apply_apply, unop_op] at e ⊢
    rw [e, apply_ite (coeffMap φ h), map_zero, coeffMap_monomial]
  · obtain ⟨Ψ, hs, ht⟩ := exists_coeffMap_tprod (κ := fun k => Fin (Tp k).numEdges)
      (L := fun k => (Tp k).gluing.skewAdjacency) φ h
    rw [show ((unop (f' (StatedSkeinAlgebra.mk S.puncturedOrientation ω'⁻¹ α)) :
        T.gluing.balancedAlgebra ω') : T.gluing.ChekhovFockAlgebra ω') = coeffMap φ h
          ((unop (f (StatedSkeinAlgebra.mk S.puncturedOrientation ω⁻¹ α)) :
            T.gluing.balancedAlgebra ω) : T.gluing.ChekhovFockAlgebra ω) from
              congrArg Subtype.val (congrArg unop (hf' α)),
      ← apply_gluingMapPi h h hs ht π, hsum α β hβ, map_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [ht]
    exact congrArg _ (funext fun k => (congrArg unop (hg' k _)).symm)

end IdealTriangulation

end Canon

end
