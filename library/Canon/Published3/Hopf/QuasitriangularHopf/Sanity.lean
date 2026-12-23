/-
Tests for quasitriangular Hopf algebras.
-/
import Canon.Published3.Hopf.QuasitriangularHopf
import Canon.Hopf.QuasitriangularQuasiHopf.Sanity
import Canon.Lemmas.Hopf.AdditiveGroupCoordinate
import Canon.Lemmas.Links3.Hopf.AdicExponential
import Canon.Lemmas.Links3.Hopf.FunctionQuasiHopf

/-!
# Tests for quasitriangular Hopf algebras
-/

namespace Published3

namespace QuasitriangularHopfSanity

open scoped TensorProduct

open AdicAlgebra Hopf

section General

variable {k : Type*} [CommRing k] {I : Ideal k} {H : Type*} [Ring H] [Algebra k H]

/-- The comultiplication is coassociative: `(id ⊗̂ Δ)(Δ h) = (Δ ⊗̂ id)(Δ h)`. -/
theorem comul_coassoc (T : QuasitriangularHopfAlgebra I H) (h : H) :
    comulRight I H T.comul (T.comul h) = comulLeft I T.comul (T.comul h) := by
  have e := T.comul_associator h
  rwa [T.associator_eq_one, Units.val_one, mul_one, one_mul] at e

/-- The first law of the universal R-matrix: `(Δ ⊗̂ id)(R) = R₁₃ R₂₃`. -/
theorem comulLeft_rMatrix (T : QuasitriangularHopfAlgebra I H) :
    comulLeft I T.comul T.rMatrix.val =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) T.rMatrix.val * oneTensor I H T.rMatrix.val := by
  have e := T.hexagon_fst
  rwa [T.associator_eq_one, inv_one, Units.val_one, map_one, map_one, one_mul, mul_one,
    mul_one] at e

/-- The second law of the universal R-matrix: `(id ⊗̂ Δ)(R) = R₁₃ R₁₂`. -/
theorem comulRight_rMatrix (T : QuasitriangularHopfAlgebra I H) :
    comulRight I H T.comul T.rMatrix.val =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) T.rMatrix.val * tensorOne I H T.rMatrix.val := by
  have e := T.hexagon_snd
  rwa [T.associator_eq_one, inv_one, Units.val_one, map_one, map_one, one_mul, mul_one,
    mul_one] at e

/-- A quasitriangular Hopf algebra has an antipode in the ordinary sense: a bijective
antihomomorphism `S` with `∑ S(a₁) a₂ = ε(a) = ∑ a₁ S(a₂)`. -/
theorem exists_antipode [IsHausdorff I H] (T : QuasitriangularHopfAlgebra I H) :
    ∃ S : H →ₗ[k] H, S 1 = 1 ∧ (∀ a b : H, S (a * b) = S b * S a) ∧
      (∀ a : H, mapLinear I (mulInsertTwo S 1 LinearMap.id) (T.comul a) =
        of I H (T.counit a • 1)) ∧
      (∀ a : H, mapLinear I (mulInsertTwo LinearMap.id 1 S) (T.comul a) =
        of I H (T.counit a • 1)) ∧
      Function.Bijective S := by
  obtain ⟨S, α, β, h1, hmul, hα, hβ, hmid, hout, hS⟩ := T.exists_antipode
  have hβα : β * α = 1 := by
    rw [T.associator_eq_one, Units.val_one, mapLinear_one,
      show (1 : (H ⊗[k] H) ⊗[k] H) = ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H) from rfl,
      mulInsertThree_tmul, h1] at hmid
    refine of_injective I H ?_
    simpa only [LinearMap.id_apply, one_mul, mul_one, map_one] using hmid
  have hαβ : α * β = 1 := by
    rw [T.associator_eq_one, inv_one, Units.val_one, mapLinear_one,
      show (1 : (H ⊗[k] H) ⊗[k] H) = ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H) from rfl,
      mulInsertThree_tmul, h1] at hout
    refine of_injective I H ?_
    simpa only [LinearMap.id_apply, one_mul, mul_one, map_one] using hout
  refine ⟨LinearMap.mulLeft k β ∘ₗ LinearMap.mulRight k α ∘ₗ S, ?_, fun a b => ?_, fun a => ?_,
    fun a => ?_, ?_⟩
  · simp [h1, hβα]
  · simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, hmul]
    rw [mul_assoc β (S b * α), mul_assoc (S b) α, ← mul_assoc α β, hαβ, one_mul, mul_assoc (S b)]
  · have e : mulInsertTwo (LinearMap.mulLeft k β ∘ₗ LinearMap.mulRight k α ∘ₗ S) 1 LinearMap.id =
        LinearMap.mulLeft k β ∘ₗ mulInsertTwo S α LinearMap.id := by
      refine TensorProduct.ext' fun x y => ?_
      simp [mulInsertTwo_tmul, mul_assoc]
    rw [e, mapLinear_comp, hα, mapLinear_of]
    simp [hβα]
  · have e : mulInsertTwo LinearMap.id 1 (LinearMap.mulLeft k β ∘ₗ LinearMap.mulRight k α ∘ₗ S) =
        LinearMap.mulRight k α ∘ₗ mulInsertTwo LinearMap.id β S := by
      refine TensorProduct.ext' fun x y => ?_
      simp [mulInsertTwo_tmul, mul_assoc]
    rw [e, mapLinear_comp, hβ, mapLinear_of]
    simp [hβα]
  · have hl : Function.Bijective (LinearMap.mulLeft k β) :=
      Function.bijective_iff_has_inverse.2 ⟨LinearMap.mulLeft k α,
        fun x => by simp [← mul_assoc, hαβ], fun x => by simp [← mul_assoc, hβα]⟩
    have hr : Function.Bijective (LinearMap.mulRight k α) :=
      Function.bijective_iff_has_inverse.2 ⟨LinearMap.mulRight k β,
        fun x => by simp [mul_assoc, hαβ], fun x => by simp [mul_assoc, hβα]⟩
    exact hl.comp (hr.comp hS)

/-- The usual definition.  A comultiplication `Δ`, a counit `ε` and an invertible element `R` are
those of a quasitriangular Hopf algebra exactly when `Δ` is coassociative with counit `ε`, there is
a bijective antipode, `R Δ(h) = Δᵒᵖ(h) R`, `(Δ ⊗̂ id)(R) = R₁₃ R₂₃` and `(id ⊗̂ Δ)(R) = R₁₃ R₁₂`.
-/
theorem exists_iff [IsHausdorff I H] (Δ : H →ₐ[k] completion I (H ⊗[k] H)) (ε : H →ₐ[k] k)
    (R : (completion I (H ⊗[k] H))ˣ) :
    (∃ T : QuasitriangularHopfAlgebra I H, T.comul = Δ ∧ T.counit = ε ∧ T.rMatrix = R) ↔
      (∀ h : H, comulRight I H Δ (Δ h) = comulLeft I Δ (Δ h)) ∧
      (∀ h : H, map I ((Algebra.TensorProduct.lid k H).toAlgHom.comp
        (Algebra.TensorProduct.map ε (AlgHom.id k H))) (Δ h) = of I H h) ∧
      (∀ h : H, map I ((Algebra.TensorProduct.rid k k H).toAlgHom.comp
        (Algebra.TensorProduct.map (AlgHom.id k H) ε)) (Δ h) = of I H h) ∧
      (∃ S : H →ₗ[k] H, S 1 = 1 ∧ (∀ a b : H, S (a * b) = S b * S a) ∧
        (∀ a : H, mapLinear I (mulInsertTwo S 1 LinearMap.id) (Δ a) = of I H (ε a • 1)) ∧
        (∀ a : H, mapLinear I (mulInsertTwo LinearMap.id 1 S) (Δ a) = of I H (ε a • 1)) ∧
        Function.Bijective S) ∧
      (∀ h : H, R.val * Δ h = map I (Algebra.TensorProduct.comm k H H).toAlgHom (Δ h) * R.val) ∧
      comulLeft I Δ R.val =
        map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) R.val * oneTensor I H R.val ∧
      comulRight I H Δ R.val =
        map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
          (AlgHom.id k H)) R.val * tensorOne I H R.val := by
  constructor
  · rintro ⟨T, rfl, rfl, rfl⟩
    exact ⟨comul_coassoc T, T.counit_comul, T.comul_counit, exists_antipode T, T.rMatrix_comul,
      comulLeft_rMatrix T, comulRight_rMatrix T⟩
  · rintro ⟨h₁, h₂, h₃, ⟨S, s₁, s₂, s₃, s₄, s₅⟩, h₄, h₅, h₆⟩
    have e : ((1 : (completion I ((H ⊗[k] H) ⊗[k] H))ˣ)⁻¹).val = 1 := by rw [inv_one, Units.val_one]
    refine ⟨{ comul := Δ, counit := ε, associator := 1, rMatrix := R
              comul_associator := fun h => by rw [Units.val_one, mul_one, one_mul, h₁]
              pentagon := by simp only [Units.val_one, map_one, mul_one]
              counit_comul := h₂
              comul_counit := h₃
              counit_associator := by rw [Units.val_one, map_one]
              exists_antipode := ⟨S, 1, 1, s₁, s₂, s₃, s₄, ?_, ?_, s₅⟩
              rMatrix_comul := h₄
              hexagon_fst := ?_
              hexagon_snd := ?_
              associator_eq_one := rfl }, rfl, rfl, rfl⟩
    · rw [Units.val_one, mapLinear_one,
        show (1 : (H ⊗[k] H) ⊗[k] H) = ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H) from rfl,
        mulInsertThree_tmul, s₁]
      simp
    · rw [e, mapLinear_one,
        show (1 : (H ⊗[k] H) ⊗[k] H) = ((1 : H) ⊗ₜ[k] (1 : H)) ⊗ₜ[k] (1 : H) from rfl,
        mulInsertThree_tmul, s₁]
      simp
    · rw [e, Units.val_one, map_one, map_one, one_mul, mul_one, mul_one, h₅]
    · rw [e, Units.val_one, map_one, map_one, one_mul, mul_one, mul_one, h₆]

end General

/-- The universal R-matrices of a Hopf algebra over `k` are the elements that make it a
quasitriangular Hopf algebra, the algebraic tensor product being the case `I = ⊥`. -/
theorem exists_ofBialgebra_iff {k : Type*} [CommRing k] (I : Ideal k) (H : Type*) [Ring H]
    [HopfAlgebra k H] [IsHausdorff I H] [IsHausdorff I (H ⊗[k] H)]
    [IsHausdorff I ((H ⊗[k] H) ⊗[k] H)] (R : (H ⊗[k] H)ˣ) :
    (∃ T : QuasitriangularHopfAlgebra I H,
        T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra I H ∧
        T.rMatrix = Units.map (of I (H ⊗[k] H)).toMonoidHom R) ↔
      IsUniversalRMatrix k R.val := by
  rw [← QuasitriangularQuasiHopfAlgebra.exists_ofBialgebra_iff I H R]
  constructor
  · rintro ⟨T, hT⟩
    exact ⟨T.toQuasitriangularQuasiHopfAlgebra, hT⟩
  · rintro ⟨T, hT, hR⟩
    have h : T.associator = 1 := (congrArg AdicQuasiBialgebra.associator hT).trans
      (AdicQuasiBialgebra.ofBialgebra_associator I H)
    exact ⟨{ T with associator_eq_one := h }, hT, hR⟩

/-- Example: Sweedler's Hopf algebra with its R-matrices. -/
theorem exists_sweedler (a : ℚ) :
    ∃ T : QuasitriangularHopfAlgebra (⊥ : Ideal ℚ) (Sweedler ℚ),
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra ⊥ (Sweedler ℚ) ∧
      T.rMatrix.val = of ⊥ _ (Sweedler.rMatrix 2⁻¹ a) := by
  obtain ⟨T, hT, hR⟩ := QuasitriangularQuasiHopfAlgebra.exists_sweedler a
  have h : T.associator = 1 := (congrArg AdicQuasiBialgebra.associator hT).trans
    (AdicQuasiBialgebra.ofBialgebra_associator ⊥ (Sweedler ℚ))
  exact ⟨{ T with associator_eq_one := h }, hT, hR⟩

/-- On the same Hopf algebra every invertible `R` with the three laws gives a quasitriangular Hopf
algebra. -/
theorem exists_rMatrix_eq {k : Type*} [CommRing k] {I : Ideal k} {H : Type*} [Ring H] [Algebra k H]
    (T : QuasitriangularHopfAlgebra I H) (R : (completion I (H ⊗[k] H))ˣ)
    (h₁ : ∀ h : H, R.val * T.comul h =
      map I (Algebra.TensorProduct.comm k H H).toAlgHom (T.comul h) * R.val)
    (h₂ : comulLeft I T.comul R.val =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) R.val * oneTensor I H R.val)
    (h₃ : comulRight I H T.comul R.val =
      map I (Algebra.TensorProduct.map (Algebra.TensorProduct.includeLeft : H →ₐ[k] H ⊗[k] H)
        (AlgHom.id k H)) R.val * tensorOne I H R.val) :
    ∃ T' : QuasitriangularHopfAlgebra I H,
      T'.toAdicQuasiBialgebra = T.toAdicQuasiBialgebra ∧ T'.rMatrix = R := by
  have e : ((1 : (completion I ((H ⊗[k] H) ⊗[k] H))ˣ)⁻¹).val = 1 := by rw [inv_one, Units.val_one]
  exact ⟨{ T with
    rMatrix := R
    rMatrix_comul := h₁
    hexagon_fst := by
      rw [T.associator_eq_one, e, Units.val_one, map_one, map_one, one_mul, mul_one, mul_one, h₂]
    hexagon_snd := by
      rw [T.associator_eq_one, e, Units.val_one, map_one, map_one, one_mul, mul_one, mul_one, h₃] },
    rfl, rfl⟩

section AdditiveGroup

open Polynomial HopfPoint

attribute [local instance] AdditiveGroup.bialgebra AdditiveGroup.hopfAlgebra

/-- Example: the polynomials in one variable `X` with `Δ X = X ⊗ 1 + 1 ⊗ X` and `R = 1`. -/
theorem exists_additiveGroup (k : Type) [CommRing k] (I : Ideal k) :
    ∃ T : QuasitriangularHopfAlgebra I k[X],
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra I k[X] ∧ T.rMatrix = 1 := by
  have hS : Function.Involutive (HopfAlgebra.antipode k (A := k[X])) := by
    have h : (AdditiveGroup.antipodeAlgHom k).comp (AdditiveGroup.antipodeAlgHom k) =
        AlgHom.id k k[X] := by
      apply Polynomial.algHom_ext
      simp [AdditiveGroup.antipodeAlgHom]
    exact fun p => AlgHom.congr_fun h p
  have h₁ : (QuasiBialgebra.ofBialgebra k k[X]).associator = 1 := rfl
  refine ⟨{ QuasitriangularQuasiHopfAlgebra.ofAlgebraic I (QuasiBialgebra.ofBialgebra k k[X])
    ((QuasiBialgebra.isQuasiHopf_ofBialgebra_iff k k[X]).2 hS.bijective) 1 (fun p => ?_)
      (by simp only [h₁, inv_one, Units.val_one, map_one, one_mul])
      (by simp only [h₁, inv_one, Units.val_one, map_one, one_mul]) with
    associator_eq_one := AdicQuasiBialgebra.ofBialgebra_associator I k[X] }, rfl, map_one _⟩
  rw [Units.val_one, one_mul, mul_one]
  exact (LinearMap.congr_fun (AdditiveGroup.isCocomm k).comm_comp_comul p).symm

/-- Example: on the same Hopf algebra, for `a` in the ideal, the exponential series
`R = exp (a X ⊗ X)`. -/
theorem exists_exponential (k : Type) [CommRing k] [Algebra ℚ k] (I : Ideal k) (a : I) :
    ∃ T : QuasitriangularHopfAlgebra I k[X],
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra I k[X] ∧
      T.rMatrix.val = AdicExponential.exp a ((X : k[X]) ⊗ₜ[k] (X : k[X])) := by
  obtain ⟨T, hT, -⟩ := exists_additiveGroup k I
  have hΔ : T.comul = (of I (k[X] ⊗[k] k[X])).comp (Bialgebra.comulAlgHom k k[X]) :=
    congrArg AdicQuasiBialgebra.comul hT
  have h₁ (p : k[X]) :
      (AdicExponential.expUnit a ((X : k[X]) ⊗ₜ[k] (X : k[X]))).val * T.comul p =
        map I (Algebra.TensorProduct.comm k k[X] k[X]).toAlgHom (T.comul p) *
          (AdicExponential.expUnit a ((X : k[X]) ⊗ₜ[k] (X : k[X]))).val := by
    have hc := LinearMap.congr_fun (AdditiveGroup.isCocomm k).comm_comp_comul p
    have hm := commute_of_map I (AlgHom.id k (k[X] ⊗[k] k[X])) (Coalgebra.comul (R := k) p)
      (fun s => .all _ _) (AdicExponential.exp a ((X : k[X]) ⊗ₜ[k] (X : k[X])))
    rw [AdicAlgebra.map_id] at hm
    rw [hΔ, AlgHom.comp_apply, map_of]
    exact hm.symm.eq.trans (congrArg (of I _ · * _) hc.symm)
  obtain ⟨T', h, hR⟩ := exists_rMatrix_eq T
    (AdicExponential.expUnit a ((X : k[X]) ⊗ₜ[k] (X : k[X]))) h₁
    (by rw [hΔ]; exact AdicExponential.comulLeft_exp a (AdditiveGroup.comul_X k) X)
    (by rw [hΔ]; exact AdicExponential.comulRight_exp a X (AdditiveGroup.comul_X k))
  exact ⟨T', h.trans hT, congrArg Units.val hR⟩

open scoped PowerSeries in
/-- The completion is needed: over the power series in `h` there is a universal R-matrix of this
Hopf algebra, `exp (h X ⊗ X)`, that does not come from the algebraic tensor product. -/
theorem exists_forall_of_ne :
    ∃ T : QuasitriangularHopfAlgebra (Ideal.span {(PowerSeries.X : ℚ⟦X⟧)}) ℚ⟦X⟧[X],
      T.toAdicQuasiBialgebra = AdicQuasiBialgebra.ofBialgebra _ ℚ⟦X⟧[X] ∧
      ∀ r, of _ _ r ≠ T.rMatrix.val := by
  obtain ⟨T, hT, hR⟩ := exists_exponential ℚ⟦X⟧ (Ideal.span {(PowerSeries.X : ℚ⟦X⟧)})
    ⟨PowerSeries.X, Ideal.mem_span_singleton_self _⟩
  refine ⟨T, hT, fun r h => ?_⟩
  rw [hR] at h
  have e := congrArg (map _ (Algebra.TensorProduct.lift (AlgHom.id ℚ⟦X⟧ ℚ⟦X⟧[X])
    (aeval (1 : ℚ⟦X⟧[X])) fun _ _ => .all _ _)) h
  rw [map_of, AdicExponential.map_exp, Algebra.TensorProduct.lift_tmul, aeval_X, mul_one] at e
  exact AdicExponential.of_ne_exp rfl _ e

end AdditiveGroup

/-- Non-example: on the functions on the cyclic group of order three there is a quasitriangular
quasi-Hopf algebra that is not a quasitriangular Hopf algebra. -/
theorem exists_forall_ne :
    ∃ Q : QuasitriangularQuasiHopfAlgebra (⊥ : Ideal ℚ) (Multiplicative (ZMod 3) → ℚ),
      ∀ T : QuasitriangularHopfAlgebra (⊥ : Ideal ℚ) (Multiplicative (ZMod 3) → ℚ),
        T.toQuasitriangularQuasiHopfAlgebra ≠ Q := by
  obtain ⟨Q, hQ⟩ := FunctionQuasiHopf.exists_associator_ne_one
  exact ⟨Q, fun T h => hQ (h ▸ T.associator_eq_one)⟩

end QuasitriangularHopfSanity

end Published3
