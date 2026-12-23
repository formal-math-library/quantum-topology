/-
Proof of the presentation of `V(λ)` by generators and relations with its crystal basis.
-/
import Canon.StandardForms.CanonicalBasis.CrystalPresentation.Statements
import Canon.Lemmas.StandardForms.CanonicalBasis.CrystalPresentation.IntegrableCrystal

/-!
# Crystal bases of `V(λ)` in its presentation by generators and relations: proof
-/

namespace StandardForms.CanonicalBasis

open QuantumGroup CrystalPresentation
open scoped Pointwise

/-- For a dominant weight the exponent read off from the torus is `⟨h_i, λ⟩`. -/
theorem corootValue_eval {I : Type*} {C : CartanDatum I} {P : Type*} [AddCommGroup P]
    (W : WeightLattice C P) {lam : P} (hlam : W.IsDominant lam) (i : I) :
    corootValue W.torusDatum (AddMonoidHom.eval lam) i = (W.coroot i lam).toNat := by
  rw [corootValue, IntegrableModule.eval_torus_root W lam hlam,
    Int.mul_ediv_cancel_left _ (by exact_mod_cast (C.d_pos i).ne'), Int.toNat_natCast]
  rfl

/-- Route: the presented module is identified with `V(λ)`, whose crystal basis comes from the
grand loop behind the earlier form of Kashiwara's theorem.  The algebra map `θ_i ↦ F_i` from `f`
onto `U⁻` is bijective by the quantum Gabber–Kac theorem
(`QuantumGroup.LusztigAlgebraB.mk_eq_zero_iff_mkAlgHom_serreRel_eq_zero`,
`QuantumGroup.Uq.lift_F_eq_zero_iff`), in
`StandardForms.CanonicalBasis.CrystalPresentation.existsUnique_algEquiv_negPart`.  The relations
show that `M(λ) = U⁻ v`
(`StandardForms.CanonicalBasis.CrystalPresentation.exists_toNeg_smul`), so the homomorphism to
`V(λ)` given by the presentation is bijective
(`StandardForms.CanonicalBasis.CrystalPresentation.existsUnique_linearEquiv_quotient`).
Simplicity, integrability and the weight spaces are those of `V(λ)`
(`QuantumGroup.IntegrableModule.isSimpleModule_torus`,
`QuantumGroup.IntegrableModule.isTypeOne_torus`,
`QuantumGroup.IntegrableModule.weightSpace_eq_of_free`).  Homomorphisms of integrable modules
commute with Kashiwara's operators (`QuantumGroup.Uq.kashiwaraE_map`,
`QuantumGroup.Uq.kashiwaraF_map`), so the crystal basis of `V(λ)` that the grand loop gives
(`QuantumGroup.IntegrableModule.RootForm.loopOutput`, read on `V(λ)` in
`StandardForms.CanonicalBasis.CrystalPresentation.isCrystalBasis_crystal`) is carried to `M(λ)`
by `StandardForms.CanonicalBasis.CrystalPresentation.crystal_transport`.
Departures: the crystal basis of `V(λ)` is read from the loop itself and not from the earlier
statement, which takes a nonempty index set.  The separation hypothesis is not used, because the
simple roots of a weight lattice are independent and the lattice is free; finiteness of the index
set is not used. -/
theorem crystal_basis_presented_module_proved {I : Type*} [Finite I] (C : CartanDatum I)
    {P : Type*}
    [AddCommGroup P] (W : WeightLattice C P)
    (_hsep : ∀ c : I →₀ ℤ, c ≠ 0 →
      ∃ h : P →+ ℤ, h (c.sum fun i m => m • W.root i) ≠ 0)
    (lam : P) (hlam : W.IsDominant lam) :
    let q : (RatFunc ℚ)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero
    let U := RationalQuantumGroup (weightLatticeDatum _ _ _ W.form_root_self
      W.coroot_eq W.coroot_root)
    let M := KashiwaraModule W lam
    let v : M := KashiwaraModule.generator W lam
    let L := KashiwaraModule.crystalLattice W lam
    let ws := QuantumGroup.weightSpace q (weightLatticeDatum _ _ _ W.form_root_self
      W.coroot_eq W.coroot_root) M
    (IsSimpleModule U M ∧
      IsIntegrableHighestWeight (weightLatticeDatum _ _ _ W.form_root_self
          W.coroot_eq W.coroot_root)
        M (AddMonoidHom.eval lam) v) ∧
    ((∀ (ν : I →₀ ℕ) (x : M),
        x ∈ ws (AddMonoidHom.eval (lam - ν.sum fun i m => m • W.root i)) ↔
          ∃ u ∈ negWeightSpace (weightLatticeDatum _ _ _ W.form_root_self
              W.coroot_eq W.coroot_root) ν, u • v = x) ∧
      ws (AddMonoidHom.eval lam) = Submodule.span (RatFunc ℚ) {v}) ∧
    (IsSimpleModule U (IntegrableModule W lam hlam) ∧
      IsIntegrable (weightLatticeDatum _ _ _ W.form_root_self W.coroot_eq W.coroot_root)
        (IntegrableModule W lam hlam)) ∧
    (∃ Φ : M ≃ₗ[U] IntegrableModule W lam hlam,
      Φ v = IntegrableModule.vector W lam hlam ∧
        (∀ Ψ, Ψ v = IntegrableModule.vector W lam hlam → Ψ = Φ) ∧
        (∀ (i : I) (x : M),
          Φ (Uq.kashiwaraE q (weightLatticeDatum _ _ _ W.form_root_self
              W.coroot_eq W.coroot_root) _ i x) =
              Uq.kashiwaraE q (weightLatticeDatum _ _ _ W.form_root_self
                  W.coroot_eq W.coroot_root) _ i (Φ x) ∧
            Φ (Uq.kashiwaraF q (weightLatticeDatum _ _ _ W.form_root_self
                W.coroot_eq W.coroot_root) _ i x) =
              Uq.kashiwaraF q (weightLatticeDatum _ _ _ W.form_root_self
                  W.coroot_eq W.coroot_root) _ i (Φ x)) ∧
        (∀ y : IntegrableModule W lam hlam, y ∈ IntegrableModule.crystalLattice W lam hlam ↔
          ∃ x ∈ L, Φ x = y) ∧
        ∃ π : (↥L ⧸ Submodule.comap L.subtype ((RatFunc.X : RatFunc ℚ) • L)) →
            (↥(IntegrableModule.crystalLattice W lam hlam) ⧸
              Submodule.comap (IntegrableModule.crystalLattice W lam hlam).subtype
                ((RatFunc.X : RatFunc ℚ) • IntegrableModule.crystalLattice W lam hlam)),
          (∀ x y, Φ (Subtype.val x) = Subtype.val y →
            π (Submodule.Quotient.mk x) = Submodule.Quotient.mk y) ∧
          Set.BijOn π (KashiwaraModule.crystal W lam) (IntegrableModule.crystal W lam hlam)) ∧
    QuantumGroup.IsCrystalBasis (weightLatticeDatum _ _ _ W.form_root_self
        W.coroot_eq W.coroot_root) M L (KashiwaraModule.crystal W lam) ∧
    ∃ φ : LusztigAlgebraB C ≃ₐ[RatFunc ℚ]
        Uq.negPart (RatFunc ℚ) q (weightLatticeDatum _ _ _ W.form_root_self
            W.coroot_eq W.coroot_root),
      (∀ i, (φ (LusztigAlgebraB.theta C i) : U) =
        Uq.F (RatFunc ℚ) q (weightLatticeDatum _ _ _ W.form_root_self
            W.coroot_eq W.coroot_root) i) ∧
      ∀ (ν : I →₀ ℕ) (x : M),
        x ∈ ws (AddMonoidHom.eval (lam - ν.sum fun i m => m • W.root i)) ↔
          ∃ p ∈ LusztigAlgebraB.weightSpace C ν, (φ p : U) • v = x := by
  intro q U M v L ws
  obtain ⟨hE0, hK0, hF0⟩ := relations_smul_vector W lam hlam
  set J := presentationIdeal W.torusDatum (AddMonoidHom.eval lam) with hJdef
  have hEJ : ∀ i, Uq.E (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i ∈ J := fun i =>
    Submodule.subset_span (Or.inl (Or.inl ⟨i, rfl⟩))
  have hKJ : ∀ h : P →+ ℤ, Uq.K (RatFunc ℚ) (genericParameter ℚ) W.torusDatum h -
      algebraMap (RatFunc ℚ) _ ((RatFunc.X : RatFunc ℚ) ^ h lam) ∈ J := fun h => by
    rw [← IntegrableModule.val_mk0_X_zpow]
    exact Submodule.subset_span (Or.inl (Or.inr ⟨h, rfl⟩))
  have hFJ : ∀ i, Uq.F (RatFunc ℚ) (genericParameter ℚ) W.torusDatum i ^
      ((W.coroot i lam).toNat + 1) ∈ J := fun i => by
    rw [← corootValue_eval W hlam i]
    exact Submodule.subset_span (Or.inr ⟨i, rfl⟩)
  have hann : ∀ u ∈ J, u • IntegrableModule.vector W lam hlam = 0 := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem x hx =>
      rcases hx with (⟨i, rfl⟩ | ⟨h, rfl⟩) | ⟨i, rfl⟩
      · exact hE0 i
      · have h1 := hK0 h
        rw [← IntegrableModule.val_mk0_X_zpow] at h1
        exact h1
      · beta_reduce
        rw [corootValue_eval W hlam i]
        exact hF0 i
    | zero => rw [zero_smul]
    | add x y _ _ hx hy => rw [add_smul, hx, hy, add_zero]
    | smul a x _ hx => rw [smul_eq_mul, mul_smul, hx, smul_zero]
  obtain ⟨Φ, hΦ, huniq⟩ := existsUnique_linearEquiv_quotient W lam hlam J hEJ hKJ hFJ hann
  let Φ' : PresentedModule W.torusDatum (AddMonoidHom.eval lam)
      ≃ₗ[Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum] IntegrableModule W lam hlam := Φ
  have hΦ' : Φ' (PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam)) =
      IntegrableModule.vector W lam hlam := hΦ
  obtain ⟨hv0, hvwt, hvE⟩ := IntegrableModule.isHighestWeightVector_torus_vector W lam hlam
  obtain ⟨hmap, ⟨π, hπ, hbij⟩, hcrystal⟩ := crystal_transport Φ' hΦ' _ rfl _ rfl
  obtain ⟨e, he, -⟩ := existsUnique_algEquiv_negPart W.torusDatum
  have hb : ∀ (ν : I →₀ ℕ) (x : PresentedModule W.torusDatum (AddMonoidHom.eval lam)),
      x ∈ QuantumGroup.weightSpace (genericParameter ℚ) W.torusDatum _
          (AddMonoidHom.eval (lam - ν.sum fun i m => m • W.root i)) ↔
        ∃ p ∈ LusztigAlgebraB.weightSpace C ν, toNeg W.torusDatum p •
          PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam) = x := fun ν x => by
    rw [weightSpace_eq_map Φ' hΦ' ν]
    rfl
  have hsimple : IsSimpleModule (RationalQuantumGroup W.torusDatum)
      (PresentedModule W.torusDatum (AddMonoidHom.eval lam)) := isSimpleModule_of_linearEquiv Φ'
  have hint : IsIntegrable W.torusDatum (PresentedModule W.torusDatum (AddMonoidHom.eval lam)) :=
    ⟨isTypeOne_of_linearEquiv Φ', exists_E_pow_smul_eq_zero_of_linearEquiv Φ',
      exists_F_pow_smul_eq_zero_of_linearEquiv Φ'⟩
  have hhigh : IsHighestWeightVector (genericParameter ℚ) W.torusDatum
      (PresentedModule W.torusDatum (AddMonoidHom.eval lam)) (AddMonoidHom.eval lam)
      (PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam)) := by
    refine ⟨fun h => hv0 (hΦ'.symm.trans ((congrArg Φ' h).trans (map_zero Φ'))), ?_,
      fun i => Φ'.injective ?_⟩
    · have h := Uq.map_mem_weightSpace Φ'.symm.toLinearMap hvwt
      rwa [← hΦ', LinearEquiv.coe_coe, Φ'.symm_apply_apply] at h
    · rw [map_smul, hΦ', hvE, map_zero]
  have hspan : Submodule.span (Uq (RatFunc ℚ) (genericParameter ℚ) W.torusDatum)
      {PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam)} = ⊤ := by
    apply Submodule.map_injective_of_injective (f := Φ'.toLinearMap) Φ'.injective
    rw [Submodule.map_span, Set.image_singleton, LinearEquiv.coe_coe, hΦ', Submodule.map_top,
      LinearEquiv.range]
    exact IntegrableModule.span_torus_vector W lam hlam
  have hneg : ∀ (ν : I →₀ ℕ) (x : PresentedModule W.torusDatum (AddMonoidHom.eval lam)),
      x ∈ QuantumGroup.weightSpace (genericParameter ℚ) W.torusDatum _
          (AddMonoidHom.eval (lam - ν.sum fun i m => m • W.root i)) ↔
        ∃ u ∈ negWeightSpace W.torusDatum ν,
          u • PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam) = x := fun ν x => by
    rw [hb ν x, negWeightSpace, ← map_weightSpace_toNeg W.torusDatum ν]
    exact ⟨fun ⟨p, hp, hpx⟩ => ⟨_, ⟨p, hp, rfl⟩, hpx⟩,
      fun ⟨_, ⟨p, hp, hu⟩, hux⟩ => ⟨p, hp, hu.symm ▸ hux⟩⟩
  have hf : ∀ (ν : I →₀ ℕ) (x : PresentedModule W.torusDatum (AddMonoidHom.eval lam)),
      x ∈ QuantumGroup.weightSpace (genericParameter ℚ) W.torusDatum _
          (AddMonoidHom.eval (lam - ν.sum fun i m => m • W.root i)) ↔
        ∃ p ∈ LusztigAlgebraB.weightSpace C ν, (e p : RationalQuantumGroup W.torusDatum) •
          PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam) = x := fun ν x => by
    simp_rw [hb ν x, coe_algEquiv_eq_toNeg W.torusDatum e he]
  have htop : QuantumGroup.weightSpace (genericParameter ℚ) W.torusDatum
      (PresentedModule W.torusDatum (AddMonoidHom.eval lam)) (AddMonoidHom.eval lam) =
      Submodule.span (RatFunc ℚ) {PresentedModule.vector W.torusDatum (AddMonoidHom.eval lam)} :=
    weightSpace_top_eq_span Φ' hΦ'
  exact ⟨⟨hsimple, ⟨hint, hhigh, hspan⟩⟩, ⟨hneg, htop⟩,
    ⟨IntegrableModule.isSimpleModule_torus W lam hlam,
      IntegrableModule.isTypeOne_torus W lam hlam,
      IntegrableModule.exists_torus_E_pow_smul_eq_zero W lam hlam,
      IntegrableModule.exists_torus_F_pow_smul_eq_zero W lam hlam⟩,
    ⟨Φ', hΦ', huniq, fun i x => ⟨map_kashiwaraE Φ' i x, map_kashiwaraF Φ' i x⟩,
      fun y => (Set.ext_iff.mp hmap y).symm, π, hπ, hbij⟩, hcrystal, e, he, hf⟩

end StandardForms.CanonicalBasis
