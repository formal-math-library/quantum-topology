import Canon.RepresentationTheory.QuantumGroup.Forms.UqAt


namespace QuantumGroup.Uqsl2

open FreeAlgebra

section CommRing

variable {k : Type*} [CommRing k] (q : kˣ)

theorem K_mul_Kinv :
    (UqAt.gen _ 1 q (Gen.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.Kinv ()) = 1 := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.K_Kinv (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ())
  simpa [UqAt.gen] using h

theorem Kinv_mul_K :
    (UqAt.gen _ 1 q (Gen.Kinv ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.K ()) = 1 := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.Kinv_K (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ())
  simpa [UqAt.gen] using h

theorem K_mul_E :
    (UqAt.gen _ 1 q (Gen.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.E ()) =
      ((q ^ 2 : kˣ) : k) • (UqAt.gen _ 1 q (Gen.E ()) * UqAt.gen _ 1 q (Gen.K ())) := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.K_E (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) () ())
  simpa [UqAt.gen] using h

theorem K_mul_F :
    (UqAt.gen _ 1 q (Gen.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.F ()) =
      ((q ^ (-2 : ℤ) : kˣ) : k) • (UqAt.gen _ 1 q (Gen.F ()) * UqAt.gen _ 1 q (Gen.K ())) := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.K_F (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) () ())
  simpa [UqAt.gen] using h

theorem sub_smul_commutator :
    ((q : k) - ((q⁻¹ : kˣ) : k)) •
      ((UqAt.gen _ 1 q (Gen.E ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.F ()) -
        UqAt.gen _ 1 q (Gen.F ()) * UqAt.gen _ 1 q (Gen.E ())) =
      UqAt.gen _ 1 q (Gen.K ()) - UqAt.gen _ 1 q (Gen.Kinv ()) := by
  have h := RingQuot.mkAlgHom_rel k
    (UqAt.Rel.E_F (A := (.of fun _ _ => 2 : Matrix Unit Unit ℤ)) (d := 1) (q := q) ())
  simpa [UqAt.gen] using h

theorem commutator_eq_inv_smul (h : IsUnit ((q : k) - ((q⁻¹ : kˣ) : k))) :
    (UqAt.gen _ 1 q (Gen.E ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.F ()) -
        UqAt.gen _ 1 q (Gen.F ()) * UqAt.gen _ 1 q (Gen.E ()) =
      ((h.unit⁻¹ : kˣ) : k) • (UqAt.gen _ 1 q (Gen.K ()) - UqAt.gen _ 1 q (Gen.Kinv ())) := by
  rw [← sub_smul_commutator q, smul_smul, h.val_inv_mul, one_smul]

theorem K_mul_E_mul_Kinv :
    (UqAt.gen _ 1 q (Gen.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.E ()) *
        UqAt.gen _ 1 q (Gen.Kinv ()) = ((q ^ 2 : kˣ) : k) • UqAt.gen _ 1 q (Gen.E ()) := by
  rw [K_mul_E, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

theorem K_mul_F_mul_Kinv :
    (UqAt.gen _ 1 q (Gen.K ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.F ()) *
        UqAt.gen _ 1 q (Gen.Kinv ()) = ((q ^ (-2 : ℤ) : kˣ) : k) • UqAt.gen _ 1 q (Gen.F ()) := by
  rw [K_mul_F, smul_mul_assoc, mul_assoc, K_mul_Kinv, mul_one]

theorem algHom_ext {R : Type*} [Ring R] [Algebra k R] (φ ψ : Uqsl2 q →ₐ[k] R)
    (hE : φ (UqAt.gen _ 1 q (Gen.E ())) = ψ (UqAt.gen _ 1 q (Gen.E ())))
    (hF : φ (UqAt.gen _ 1 q (Gen.F ())) = ψ (UqAt.gen _ 1 q (Gen.F ())))
    (hK : φ (UqAt.gen _ 1 q (Gen.K ())) = ψ (UqAt.gen _ 1 q (Gen.K ()))) : φ = ψ := by
  have hKi : φ (UqAt.gen _ 1 q (Gen.Kinv ())) = ψ (UqAt.gen _ 1 q (Gen.Kinv ())) := by
    calc φ (UqAt.gen _ 1 q (Gen.Kinv ()))
        = φ (UqAt.gen _ 1 q (Gen.Kinv ())) *
            (ψ (UqAt.gen _ 1 q (Gen.K ())) * ψ (UqAt.gen _ 1 q (Gen.Kinv ()))) := by
          rw [← map_mul, K_mul_Kinv, map_one, mul_one]
      _ = (φ (UqAt.gen _ 1 q (Gen.Kinv ())) * φ (UqAt.gen _ 1 q (Gen.K ()))) *
            ψ (UqAt.gen _ 1 q (Gen.Kinv ())) := by rw [hK, mul_assoc]
      _ = ψ (UqAt.gen _ 1 q (Gen.Kinv ())) := by rw [← map_mul, Kinv_mul_K, map_one, one_mul]
  apply RingQuot.ringQuot_ext'
  apply FreeAlgebra.hom_ext
  funext g
  cases g with
  | E i => cases i; exact hE
  | F i => cases i; exact hF
  | K i => cases i; exact hK
  | Kinv i => cases i; exact hKi

theorem exists_algHom_iff (h : IsUnit ((q : k) - ((q⁻¹ : kˣ) : k)))
    {R : Type*} [Ring R] [Algebra k R] (e f : R) (K : Rˣ) :
    (∃ φ : Uqsl2 q →ₐ[k] R, φ (UqAt.gen _ 1 q (Gen.E ())) = e ∧
        φ (UqAt.gen _ 1 q (Gen.F ())) = f ∧ φ (UqAt.gen _ 1 q (Gen.K ())) = K) ↔
      ((K : R) * e * ((K⁻¹ : Rˣ) : R) = ((q ^ 2 : kˣ) : k) • e ∧
        (K : R) * f * ((K⁻¹ : Rˣ) : R) = ((q ^ (-2 : ℤ) : kˣ) : k) • f ∧
        e * f - f * e = ((h.unit⁻¹ : kˣ) : k) • ((K : R) - ((K⁻¹ : Rˣ) : R))) := by
  constructor
  · rintro ⟨φ, hE, hF, hK⟩
    have hKi : ((K⁻¹ : Rˣ) : R) = φ (UqAt.gen _ 1 q (Gen.Kinv ())) :=
      Units.inv_eq_of_mul_eq_one_right (by rw [← hK, ← map_mul, K_mul_Kinv, map_one])
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg φ (K_mul_E_mul_Kinv q)
      rw [map_mul, map_mul, map_smul, hE, hK, ← hKi] at this
      exact this
    · have := congrArg φ (K_mul_F_mul_Kinv q)
      rw [map_mul, map_mul, map_smul, hF, hK, ← hKi] at this
      exact this
    · have := congrArg φ (commutator_eq_inv_smul q h)
      rw [map_sub, map_mul, map_mul, map_smul, map_sub, hE, hF, hK, ← hKi] at this
      exact this
  · rintro ⟨hE, hF, hEF⟩
    have hKE : (K : R) * e = ((q ^ 2 : kˣ) : k) • (e * K) := by
      rw [← smul_mul_assoc, ← hE, mul_assoc _ _ (K : R), Units.inv_mul, mul_one]
    have hKF : (K : R) * f = ((q ^ (-2 : ℤ) : kˣ) : k) • (f * K) := by
      rw [← smul_mul_assoc, ← hF, mul_assoc _ _ (K : R), Units.inv_mul, mul_one]
    have hC : ((q : k) - ((q⁻¹ : kˣ) : k)) • (e * f - f * e) = (K : R) - ((K⁻¹ : Rˣ) : R) := by
      rw [hEF, smul_smul, h.mul_val_inv, one_smul]
    let g : Gen Unit → R := fun
      | .E _ => e | .F _ => f | .K _ => K | .Kinv _ => ((K⁻¹ : Rˣ) : R)
    refine ⟨RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k g, ?_⟩, ?_, ?_, ?_⟩
    · rintro _ _ ⟨⟩
      · simp [g]
      · simp [g]
      · simp [g]
      · simpa [g] using hKE
      · simpa [g] using hKF
      · simpa [g] using hC
      · exact absurd (Subsingleton.elim _ _) ‹_›
      · exact absurd (Subsingleton.elim _ _) ‹_›
      · exact absurd (Subsingleton.elim _ _) ‹_›
    all_goals simp [UqAt.gen, g]

theorem existsUnique_algHom (h : IsUnit ((q : k) - ((q⁻¹ : kˣ) : k)))
    {R : Type*} [Ring R] [Algebra k R] (e f : R) (K : Rˣ)
    (hE : (K : R) * e * ((K⁻¹ : Rˣ) : R) = ((q ^ 2 : kˣ) : k) • e)
    (hF : (K : R) * f * ((K⁻¹ : Rˣ) : R) = ((q ^ (-2 : ℤ) : kˣ) : k) • f)
    (hEF : e * f - f * e = ((h.unit⁻¹ : kˣ) : k) • ((K : R) - ((K⁻¹ : Rˣ) : R))) :
    ∃! φ : Uqsl2 q →ₐ[k] R, φ (UqAt.gen _ 1 q (Gen.E ())) = e ∧
        φ (UqAt.gen _ 1 q (Gen.F ())) = f ∧ φ (UqAt.gen _ 1 q (Gen.K ())) = K := by
  obtain ⟨φ, hφ⟩ := (exists_algHom_iff q h e f K).2 ⟨hE, hF, hEF⟩
  refine ⟨φ, hφ, fun ψ hψ => algHom_ext q ψ φ ?_ ?_ ?_⟩
  · rw [hψ.1, hφ.1]
  · rw [hψ.2.1, hφ.2.1]
  · rw [hψ.2.2, hφ.2.2]

end CommRing

section Field

variable {k : Type*} [Field k] (q : kˣ)

theorem isUnit_sub_inv_iff :
    IsUnit ((q : k) - ((q⁻¹ : kˣ) : k)) ↔ (q : k) ≠ 1 ∧ (q : k) ≠ -1 := by
  rw [isUnit_iff_ne_zero, Units.val_inv_eq_inv_val]
  constructor
  · intro h
    refine ⟨fun h1 => h ?_, fun h1 => h ?_⟩ <;> rw [h1] <;> simp
  · rintro ⟨h1, h2⟩ h0
    have hqq : (q : k) * q = 1 := by
      rw [sub_eq_zero] at h0
      nth_rw 2 [h0]
      exact mul_inv_cancel₀ q.ne_zero
    rcases mul_self_eq_one_iff.1 hqq with h | h
    · exact h1 h
    · exact h2 h

theorem val_inv_unit_eq (h : IsUnit ((q : k) - ((q⁻¹ : kˣ) : k))) :
    ((h.unit⁻¹ : kˣ) : k) = ((q : k) - (q : k)⁻¹)⁻¹ := by
  rw [Units.val_inv_eq_inv_val, IsUnit.unit_spec, Units.val_inv_eq_inv_val]

theorem commutator_eq_inv_smul_of_ne (hq1 : (q : k) ≠ 1) (hq2 : (q : k) ≠ -1) :
    (UqAt.gen _ 1 q (Gen.E ()) : Uqsl2 q) * UqAt.gen _ 1 q (Gen.F ()) -
        UqAt.gen _ 1 q (Gen.F ()) * UqAt.gen _ 1 q (Gen.E ()) =
      ((q : k) - (q : k)⁻¹)⁻¹ • (UqAt.gen _ 1 q (Gen.K ()) - UqAt.gen _ 1 q (Gen.Kinv ())) := by
  have h := (isUnit_sub_inv_iff q).2 ⟨hq1, hq2⟩
  rw [commutator_eq_inv_smul q h, val_inv_unit_eq q h]

theorem exists_algHom_iff_of_ne (hq1 : (q : k) ≠ 1) (hq2 : (q : k) ≠ -1)
    {R : Type*} [Ring R] [Algebra k R] (e f : R) (K : Rˣ) :
    (∃ φ : Uqsl2 q →ₐ[k] R, φ (UqAt.gen _ 1 q (Gen.E ())) = e ∧
        φ (UqAt.gen _ 1 q (Gen.F ())) = f ∧ φ (UqAt.gen _ 1 q (Gen.K ())) = K) ↔
      ((K : R) * e * ((K⁻¹ : Rˣ) : R) = ((q ^ 2 : kˣ) : k) • e ∧
        (K : R) * f * ((K⁻¹ : Rˣ) : R) = ((q ^ (-2 : ℤ) : kˣ) : k) • f ∧
        e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • ((K : R) - ((K⁻¹ : Rˣ) : R))) := by
  have h := (isUnit_sub_inv_iff q).2 ⟨hq1, hq2⟩
  rw [exists_algHom_iff q h, val_inv_unit_eq q h]

theorem existsUnique_algHom_of_ne (hq1 : (q : k) ≠ 1) (hq2 : (q : k) ≠ -1)
    {R : Type*} [Ring R] [Algebra k R] (e f : R) (K : Rˣ)
    (hE : (K : R) * e * ((K⁻¹ : Rˣ) : R) = ((q ^ 2 : kˣ) : k) • e)
    (hF : (K : R) * f * ((K⁻¹ : Rˣ) : R) = ((q ^ (-2 : ℤ) : kˣ) : k) • f)
    (hEF : e * f - f * e = ((q : k) - (q : k)⁻¹)⁻¹ • ((K : R) - ((K⁻¹ : Rˣ) : R))) :
    ∃! φ : Uqsl2 q →ₐ[k] R, φ (UqAt.gen _ 1 q (Gen.E ())) = e ∧
        φ (UqAt.gen _ 1 q (Gen.F ())) = f ∧ φ (UqAt.gen _ 1 q (Gen.K ())) = K := by
  have h := (isUnit_sub_inv_iff q).2 ⟨hq1, hq2⟩
  exact existsUnique_algHom q h e f K hE hF (by rw [val_inv_unit_eq q h]; exact hEF)

end Field

end QuantumGroup.Uqsl2
