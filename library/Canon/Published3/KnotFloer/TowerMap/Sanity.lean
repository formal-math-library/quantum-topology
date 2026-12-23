/-
Tests for the numbers Vₛ of a knot complex.
-/
import Canon.Lemmas.FurtherTheory.KnotFloer.SmallKnots
import Canon.Lemmas.Links3.KnotFloer.SphereTower
import Canon.Published3.KnotFloer.TowerMap

/-!
# Tests for the numbers `Vₛ`

* The map induced in homology carries the class of a cycle to that of its image; identities and
  composites induce identities and composites.
* Multiplication by `U ^ n` on `T⁺` has the exponent `n`, a map has at most one exponent, and
  modules killed by a power of `U` do not matter.
* For the unknot `Vₛ = max (0, -s)`. For the torus knot `T(3, 4)` the numbers `V₋₂, …, V₃` are `3,
  2, 1, 1, 1, 0`.
* `Vₛ` does not increase with `s`, and drops by at most one.
-/

namespace Published3

open HeegaardFloer KnotFloer KnotFloer.SurgeryFormula FurtherTheory.SurgeryCone Polynomial
open scoped Polynomial LaurentPolynomial

variable {R : Type*} [CommRing R]

section Map

variable {M M' M'' : Type*} [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R M']
  [AddCommGroup M''] [Module R M''] {U δ : Module.End R M} {U' δ' : Module.End R M'}
  {U'' δ'' : Module.End R M''}

/-- The class of a cycle goes to the class of its image. -/
theorem polynomialHomologyMap_cycleClass {f : M →ₗ[R] M'} (hU : ∀ v, f (U v) = U' (f v))
    (hδ : ∀ v, f (δ v) = δ' (f v)) (h : Commute U δ) (h' : Commute U' δ') {v : M} (hv : δ v = 0) :
    polynomialHomologyMap f hU hδ (PolynomialHomology.cycleClass h v hv) =
      PolynomialHomology.cycleClass h' (f v) (by rw [← hδ, hv, map_zero]) :=
  rfl

/-- The identity induces the identity. -/
theorem polynomialHomologyMap_id :
    polynomialHomologyMap (U := U) (δ := δ) LinearMap.id (fun _ => rfl) (fun _ => rfl) =
      LinearMap.id := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

/-- Composites induce composites. -/
theorem polynomialHomologyMap_comp {f : M →ₗ[R] M'} {g : M' →ₗ[R] M''}
    (hU : ∀ v, f (U v) = U' (f v)) (hδ : ∀ v, f (δ v) = δ' (f v))
    (hU' : ∀ v, g (U' v) = U'' (g v)) (hδ' : ∀ v, g (δ' v) = δ'' (g v)) :
    polynomialHomologyMap (g ∘ₗ f) (fun v => (congrArg g (hU v)).trans (hU' _))
      (fun v => (congrArg g (hδ v)).trans (hδ' _)) =
        polynomialHomologyMap g hU' hδ' ∘ₗ polynomialHomologyMap f hU hδ := by
  refine LinearMap.ext fun a => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  rfl

end Map

/-- The identity of the integers, with `U` and the differential zero, does not induce zero. -/
theorem polynomialHomologyMap_ne_zero :
    polynomialHomologyMap (LinearMap.id : ℤ →ₗ[ℤ] ℤ) (U := 0) (U' := 0) (δ := 0) (δ' := 0)
      (fun _ => rfl) (fun _ => rfl) ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h (PolynomialHomology.cycleClass (Commute.zero_right 0) 1 rfl)
  rw [polynomialHomologyMap_id] at h1
  obtain ⟨n, hn⟩ := (PolynomialHomology.cycleClass_eq_zero (v := (1 : ℤ)) (hv := rfl)
    (Commute.zero_right 0)).1 h1
  exact zero_ne_one hn

/-- Every element of the tower is divisible by every power of `U`. -/
theorem towerPart_plusTower : towerPart R (PlusTower R) = ⊤ :=
  eq_top_iff.2 fun a _ => (Submodule.mem_iInf _).2 fun N => LaurentTower.exists_pow_smul N a

/-- Multiplication by `U ^ n` on the tower is multiplication by `U ^ n` on the towers. -/
theorem isTowerPower_lsmul (n : ℕ) :
    IsTowerPower (LinearMap.lsmul R[X] (PlusTower R) (X ^ n)) n :=
  ⟨(LinearEquiv.ofTop _ towerPart_plusTower).symm, (LinearEquiv.ofTop _ towerPart_plusTower).symm,
    fun _ => rfl⟩

/-- The identity of the tower has the exponent zero. -/
theorem isTowerPower_id : IsTowerPower (LinearMap.id : PlusTower ℤ →ₗ[ℤ[X]] PlusTower ℤ) 0 := by
  have h := isTowerPower_lsmul (R := ℤ) 0
  rwa [pow_zero, show LinearMap.lsmul ℤ[X] (PlusTower ℤ) 1 = LinearMap.id from
    LinearMap.ext fun a => one_smul _ a] at h

/-- A summand on which `U` is zero does not matter. -/
theorem isTowerPower_id_prod :
    IsTowerPower (LinearMap.id : PlusTower ℤ × (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}) →ₗ[ℤ[X]] _) 0 := by
  have hX : ∀ b : ℤ[X] ⧸ Ideal.span {(X : ℤ[X])}, (X : ℤ[X]) • b = 0 := fun b => by
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  have hr : LinearMap.range (LinearMap.inl ℤ[X] (PlusTower ℤ) (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) =
      towerPart ℤ (PlusTower ℤ × (ℤ[X] ⧸ Ideal.span {(X : ℤ[X])})) := by
    refine le_antisymm ?_ fun a ha => ?_
    · rintro _ ⟨a, rfl⟩
      refine (Submodule.mem_iInf _).2 fun N => ?_
      obtain ⟨b, rfl⟩ := LaurentTower.exists_pow_smul N a
      exact ⟨(b, 0), by simp⟩
    · obtain ⟨b, rfl⟩ := (Submodule.mem_iInf _).1 ha 1
      refine ⟨(X : ℤ[X]) • b.1, Prod.ext ?_ ?_⟩
      · show (X : ℤ[X]) • b.1 = (X ^ 1 : ℤ[X]) • b.1
        rw [pow_one]
      · show 0 = (X ^ 1 : ℤ[X]) • b.2
        rw [pow_one, hX]
  let e := (LinearEquiv.ofInjective _ LinearMap.inl_injective).trans (LinearEquiv.ofEq _ _ hr)
  exact ⟨e, e, fun t => by rw [pow_zero, one_smul]; rfl⟩

/-- A module without elements other than zero has no tower. -/
theorem not_isTowerPower_zero (n : ℕ) : ¬ IsTowerPower (0 : PUnit →ₗ[ℤ[X]] PUnit) n := by
  rintro ⟨e, -, -⟩
  exact LaurentTower.cls_zero_ne_zero (R := ℤ) (e.injective (Subsingleton.elim _ _))

/-- The numbers `Vₛ` of the unknot. -/
theorem knotV_unknot (s : ℤ) : (knotV unknotComplex s : ℤ) = max 0 (-s) := by
  rw [Links.knotV_eq_vee hasSphereColumn_unknotComplex, vee_unknotComplex]

/-- The number `V₋₁` of the unknot is one. -/
theorem knotV_unknot_neg_one : knotV unknotComplex (-1) = 1 := by
  have := knotV_unknot (-1)
  simpa using this

/-- The numbers `Vₛ` of the torus knot `T(3, 4)`. -/
theorem knotV_torusKnot (s : ℤ) : (knotV torusKnotComplex s : ℤ) =
    if 3 ≤ s then 0 else if 0 ≤ s then 1 else if s = -1 then 2 else if s = -2 then 3 else -s := by
  rw [Links.knotV_eq_vee hasSphereColumn_torusKnotComplex, vee_torusKnotComplex, torusKnotVee]

/-- The numbers `Vₛ` of a knot do not increase with `s`, and drop by at most one. -/
theorem knotV_succ_le {G : Type*} {C : KnotComplex G} (hcol : HasSphereColumn C) (s : ℤ) :
    knotV C (s + 1) ≤ knotV C s ∧ knotV C s ≤ knotV C (s + 1) + 1 := by
  have h := Links.knotV_eq_vee hcol
  have h1 := PlusCone.vee_succ_le hcol s
  have h2 := PlusCone.le_vee_succ_add_one hcol s
  rw [← h, ← h] at h1 h2
  omega

end Published3
