import Canon.Skein.Cluster.Double.Basic

noncomputable section

namespace ClusterAlgebra.DoubleFurtherChecks

open AddCommGroup TensorProduct

variable {I : Type} [Fintype I]

/-- The map `d log : Λ²K^× → Ω²_{K/ℚ}`, `u ∧ v ↦ d log u ∧ d log v`, `d log u = u⁻¹ du`, exists on
the exterior square `ExteriorSquare` of the units of a field `K` of characteristic zero (the
relation `u ⊗ v + v ⊗ u` goes to `0` since the wedge of 1-forms is alternating).
See more: fock-goncharov-quantum-dilogarithm, §2.5, unnumbered, sentence after (47) (p. 21).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem exists_dlogWedge (K : Type) [Field K] [CharZero K] :
    ∃ δ : ExteriorSquare (Additive Kˣ) →+ ⋀[K]^2 Ω[K⁄ℚ],
      ∀ u v : Kˣ, δ (ExteriorSquare.wedge (Additive.ofMul u) (Additive.ofMul v)) =
        exteriorPower.ιMulti K 2 ![((u⁻¹ : Kˣ) : K) • KaehlerDifferential.D ℚ K (u : K),
          ((v⁻¹ : Kˣ) : K) • KaehlerDifferential.D ℚ K (v : K)] := by
  have hadd1 : ∀ x x' y : Ω[K⁄ℚ], exteriorPower.ιMulti K 2 ![x + x', y] =
      exteriorPower.ιMulti K 2 ![x, y] + exteriorPower.ιMulti K 2 ![x', y] := by
    intro x x' y
    have h := (exteriorPower.ιMulti K 2).map_update_add ![x, y] 0 x x'
    have e : ∀ z, Function.update ![x, y] 0 z = ![z, y] := fun z => by
      ext j; fin_cases j <;> rfl
    rw [e, e, e] at h
    exact h
  have hadd2 : ∀ x y y' : Ω[K⁄ℚ], exteriorPower.ιMulti K 2 ![x, y + y'] =
      exteriorPower.ιMulti K 2 ![x, y] + exteriorPower.ιMulti K 2 ![x, y'] := by
    intro x y y'
    have h := (exteriorPower.ιMulti K 2).map_update_add ![x, y] 1 y y'
    have e : ∀ z, Function.update ![x, y] 1 z = ![x, z] := fun z => by
      ext j; fin_cases j <;> rfl
    rw [e, e, e] at h
    exact h
  have hswap : ∀ x y : Ω[K⁄ℚ],
      exteriorPower.ιMulti K 2 ![x, y] + exteriorPower.ιMulti K 2 ![y, x] = 0 := by
    intro x y
    have h := (exteriorPower.ιMulti K 2).map_swap_add ![x, y] (i := 0) (j := 1) (by decide)
    have e : ![x, y] ∘ Equiv.swap (0 : Fin 2) 1 = ![y, x] := by
      ext j; fin_cases j <;> rfl
    rw [e, add_comm] at h
    exact h
  let dl : Additive Kˣ →+ Ω[K⁄ℚ] :=
    AddMonoidHom.mk' (fun u => (((Additive.toMul u)⁻¹ : Kˣ) : K) •
      KaehlerDifferential.D ℚ K ((Additive.toMul u : Kˣ) : K)) (by
        intro u v
        simp only [toMul_add, mul_inv_rev, Units.val_mul, Derivation.leibniz, smul_add,
          smul_smul]
        rw [add_comm]
        congr 2 <;> field_simp <;> exact Units.inv_mul _)
  let β : Additive Kˣ →+ Additive Kˣ →+ ⋀[K]^2 Ω[K⁄ℚ] :=
    AddMonoidHom.mk' (fun u => AddMonoidHom.mk'
      (fun v => exteriorPower.ιMulti K 2 ![dl u, dl v]) (fun v v' => by simp [hadd2]))
      (fun u u' => by ext v; simp [hadd1])
  let τ : Additive Kˣ ⊗[ℤ] Additive Kˣ →+ ⋀[K]^2 Ω[K⁄ℚ] :=
    TensorProduct.liftAddHom β fun n a b => by simp
  refine ⟨QuotientAddGroup.lift _ τ ((AddSubgroup.closure_le _).mpr ?_), fun u v => ?_⟩
  · rintro _ ⟨a, b, rfl⟩
    simp [τ, β, hswap]
  · rfl

omit [Fintype I] in
/-- A `ℚ`-algebra map `φ : ℚ[D_i] → Q(D_i)` carries Kähler 2-forms of `ℚ[D_i]` to Kähler 2-forms of
`Q(D_i)`: `r · df ∧ dg ↦ φ(r) · d(φ f) ∧ d(φ g)`.
See more: fock-goncharov-quantum-dilogarithm, §2.5, unnumbered, sentence after (47) (p. 21).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem exists_dlogBaseChange (φ : DoubleTorusRing I →ₐ[ℚ] DoubleFunctionField I) :
    ∃ ψ : ⋀[DoubleTorusRing I]^2 Ω[DoubleTorusRing I⁄ℚ] →+
        ⋀[DoubleFunctionField I]^2 Ω[DoubleFunctionField I⁄ℚ],
      ∀ r f g : DoubleTorusRing I, ψ (r • exteriorPower.ιMulti _ 2
          ![KaehlerDifferential.D ℚ _ f, KaehlerDifferential.D ℚ _ g]) =
        φ r • exteriorPower.ιMulti _ 2
          ![KaehlerDifferential.D ℚ _ (φ f), KaehlerDifferential.D ℚ _ (φ g)] := by
  let R := DoubleTorusRing I
  let S := DoubleFunctionField I
  let _ : Module R Ω[S⁄ℚ] := Module.compHom _ φ.toRingHom
  let _ : Module R (⋀[S]^2 Ω[S⁄ℚ]) := Module.compHom _ φ.toRingHom
  have _ : IsScalarTower ℚ R Ω[S⁄ℚ] := ⟨fun q r x => by
    change φ (q • r) • x = q • (φ r • x)
    rw [map_smul, smul_assoc]⟩
  let d : Derivation ℚ R Ω[S⁄ℚ] :=
    { toLinearMap := (KaehlerDifferential.D ℚ S).toLinearMap ∘ₗ φ.toLinearMap
      map_one_eq_zero' := by simp
      leibniz' := fun a b => by
        change KaehlerDifferential.D ℚ S (φ (a * b)) =
          φ a • KaehlerDifferential.D ℚ S (φ b) + φ b • KaehlerDifferential.D ℚ S (φ a)
        rw [map_mul, Derivation.leibniz] }
  let dΦ : Ω[R⁄ℚ] →ₗ[R] Ω[S⁄ℚ] := d.liftKaehlerDifferential
  let A : Ω[R⁄ℚ] [⋀^Fin 2]→ₗ[R] ⋀[S]^2 Ω[S⁄ℚ] :=
    { toFun := fun v => exteriorPower.ιMulti S 2 (dΦ ∘ v)
      map_update_add' := fun v j x y => by
        simp only [Function.comp_update, map_add]
        exact (exteriorPower.ιMulti S 2).map_update_add _ _ _ _
      map_update_smul' := fun v j r x => by
        simp only [Function.comp_update, LinearMap.map_smul]
        exact (exteriorPower.ιMulti S 2).map_update_smul _ _ (φ r) _
      map_eq_zero_of_eq' := fun v j k h hjk =>
        (exteriorPower.ιMulti S 2).map_eq_zero_of_eq (dΦ ∘ v) (i := j) (j := k)
          (by simp [h]) hjk }
  refine ⟨(exteriorPower.alternatingMapLinearEquiv A).toAddMonoidHom, fun r f g => ?_⟩
  rw [LinearMap.toAddMonoidHom_coe, LinearMap.map_smul,
    exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
  change φ r • exteriorPower.ιMulti S 2 _ = _
  congr 2
  ext j
  fin_cases j
  · exact d.liftKaehlerDifferential_comp_D f
  · exact d.liftKaehlerDifferential_comp_D g

end ClusterAlgebra.DoubleFurtherChecks
