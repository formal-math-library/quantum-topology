import Canon.Other.Proofs.Lemmas.QuantumGroup.TypeOne.Nondegenerate
import Canon.Other.Proofs.QuantumGroup.NegativeHalf.Form

/-!
# Lusztig's form on `f` is nondegenerate

`f` is the half of the quantum group at `q⁻¹`, and up to a rescaling of the generators its form is
the pairing of the two skew derivations there. Hence the form is nondegenerate on the algebra
presented by the quantum Serre relations, for every Cartan datum.

## Main statements

* `Canon.NegativeHalf.eq_zero_of_form_eq_zero`: the form is nondegenerate.
-/

noncomputable section

open Finsupp

namespace Canon

open RootDatum.TriangularModel

variable {I : Type*} {D : CartanDatum I}

namespace RootDatum.TriangularModel.Pos

variable {k : Type*} [Field k] {q : kˣ}

/-- Parts of different degrees are orthogonal. -/
lemma pairing_eq_zero_of_ne {μ ν : I →₀ ℤ} {x y : Pos D q} (hx : x ∈ degreePart D q μ)
    (hy : y ∈ degreePart D q ν) (h : μ ≠ ν) : pairing D q x y = 0 := by
  induction hx using Submodule.span_induction generalizing ν y with
  | mem x hx =>
    obtain ⟨w, rfl, rfl⟩ := hx
    induction w generalizing ν y with
    | nil =>
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl, rfl⟩ := hy
        cases v with
        | nil => simp at h
        | cons i v => simp [pairing_one_left]
      | zero => simp
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul c a _ ha => rw [map_smul, ha, smul_zero]
    | cons i w ih =>
      rw [List.map_cons, List.prod_cons, pairing_theta_mul]
      refine ih (leftDeriv_mem hy i) fun e => h ?_
      rw [wordDegree_cons, e, add_sub_cancel]
  | zero => simp
  | add a b _ _ ha hb => simp [ha hy h, hb hy h]
  | smul c a _ ha => simp [ha hy h]

/-- An element is zero when all its components are. -/
lemma eq_zero_of_forall_degreeProj {x : Pos D q} (h : ∀ ν, degreeProj D q ν x = 0) : x = 0 := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_iSup_iff_exists_dfinsupp' _ x).1
    (by rw [iSup_degreePart]; trivial : x ∈ ⨆ ν, degreePart D q ν)
  rw [← hf]
  refine Finset.sum_eq_zero fun ν hν => ?_
  have e := h ν
  rw [← hf, DFinsupp.sum, map_sum, Finset.sum_eq_single ν] at e
  · rwa [degreeProj_of_mem (f ν).2] at e
  · exact fun μ _ hne => degreeProj_of_mem_ne (f μ).2 hne
  · exact fun hn => absurd hν hn

/-- The pairing is nondegenerate. -/
theorem eq_zero_of_forall_pairing_eq_zero (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) {x : Pos D q}
    (h : ∀ y, pairing D q x y = 0) : x = 0 := by
  classical
  have hp : ∀ z : Pos D q, ∀ ν, ∀ y ∈ degreePart D q ν,
      pairing D q (degreeProj D q ν z) y = pairing D q z y := fun z ν y hy => by
    refine LinearMap.congr_fun (f := (pairing D q).flip y ∘ₗ degreeProj D q ν)
      (g := (pairing D q).flip y) (linearMap_ext_degree fun μ w hw => ?_) z
    simp only [LinearMap.comp_apply]
    rcases eq_or_ne μ ν with rfl | hne
    · rw [degreeProj_of_mem hw]
    · simp [degreeProj_of_mem_ne hw hne, pairing_eq_zero_of_ne hw hy hne]
  have hx : ∀ ν, degreeProj D q ν x = 0 := fun ν =>
    QuantumGroup.isNondegenerateAt hq ν _ (degreeProj_mem ν x) fun y hy => by
      rw [pairing_comm, hp x ν y hy, h]
  refine eq_zero_of_forall_degreeProj hx

end RootDatum.TriangularModel.Pos

namespace NegativeHalf

variable (D) in
/-- The map to the half at `q⁻¹` that multiplies the generators by scalars. -/
def toPos (c : I → RatFunc ℚ) : NegativeHalf D →ₐ[RatFunc ℚ] Pos D qVar⁻¹ :=
  lift (fun i => c i • RootDatum.TriangularModel.theta D qVar⁻¹ i) fun i j h => by
    rw [← D.quantumSerre_inv_param, D.quantumSerre_smul_family,
      RootDatum.TriangularModel.quantumSerre_theta _ h, smul_zero]

@[simp] lemma toPos_theta (c : I → RatFunc ℚ) (i : I) :
    toPos D c (theta i) = c i • RootDatum.TriangularModel.theta D qVar⁻¹ i := lift_theta _ _ i

lemma toPos_bijective {c : I → RatFunc ℚ} (hc : ∀ i, c i ≠ 0) :
    Function.Bijective (toPos D c) := by
  let g : Pos D qVar⁻¹ →ₐ[RatFunc ℚ] NegativeHalf D :=
    Pos.lift (fun i => (c i)⁻¹ • theta i) fun i j h => by
      rw [D.quantumSerre_inv_param, D.quantumSerre_smul_family, quantumSerre_theta h, smul_zero]
  have h1 : g.comp (toPos D c) = AlgHom.id _ _ := algHom_ext fun i => by simp [g, smul_smul, hc i]
  have h2 : (toPos D c).comp g = AlgHom.id _ _ := Pos.hom_ext fun i => by
    simp [g, smul_smul, hc i]
  exact ⟨Function.LeftInverse.injective (g := g) (AlgHom.congr_fun h1),
    Function.RightInverse.surjective (g := g) (AlgHom.congr_fun h2)⟩

lemma toPos_skewDerivation (i : I) (y : NegativeHalf D) :
    toPos D 1 (skewDerivation i y) = Pos.leftDeriv D qVar⁻¹ i (toPos D 1 y) ∧
      toPos D 1 (twist i y) = Pos.twist D qVar⁻¹ (single i 1) (toPos D 1 y) := by
  classical
  induction y using induction with
  | algebraMap r => simp [Algebra.algebraMap_eq_smul_one]
  | theta l =>
    refine ⟨?_, ?_⟩
    · by_cases h : l = i <;> simp [Pos.leftDeriv_theta, h]
    · simp [D.form_single]
  | mul a b ha hb =>
    exact ⟨by simp [skewDerivation_mul, Pos.leftDeriv_mul, ha.1, ha.2, hb.1], by
      simp [ha.2, hb.2]⟩
  | add a b ha hb => exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩

/-- The form is the pairing of the half at `q⁻¹`, rescaled. -/
lemma form_eq_pairing (x y : NegativeHalf D) :
    form D x y = Pos.pairing D qVar⁻¹ (toPos D (formWeight D) x) (toPos D 1 y) := by
  suffices key : ∀ a w : NegativeHalf D,
      (∀ y, form D w y = Pos.pairing D qVar⁻¹ (toPos D (formWeight D) w) (toPos D 1 y)) →
      ∀ y, form D (a * w) y =
        Pos.pairing D qVar⁻¹ (toPos D (formWeight D) (a * w)) (toPos D 1 y) by
    have hc : ∀ z, augmentation D z = Pos.counit D qVar⁻¹ (toPos D 1 z) :=
      AlgHom.congr_fun (φ₁ := augmentation D) (φ₂ := (Pos.counit D qVar⁻¹).comp (toPos D 1))
        (algHom_ext fun i => by simp)
    simpa using key x 1 (fun y => by simp [form_one_left, Pos.pairing_one_left, hc]) y
  intro a
  induction a using induction with
  | algebraMap r => intro w hw y; simp [← Algebra.smul_def, hw]
  | theta i =>
    intro w hw y
    simp [form_theta_mul, hw, Pos.pairing_theta_mul, (toPos_skewDerivation i y).1]
  | mul c d hc hd =>
    intro w hw
    rw [mul_assoc]
    exact hc _ (hd _ hw)
  | add c d hc hd => intro w hw y; simp [add_mul, hc _ hw, hd _ hw]

/-- Lusztig's form on `f` is nondegenerate. -/
theorem eq_zero_of_form_eq_zero {x : NegativeHalf D} (h : ∀ y, form D x y = 0) : x = 0 := by
  have hq : ∀ n : ℕ, 0 < n → (qVar⁻¹ : (RatFunc ℚ)ˣ) ^ n ≠ 1 := fun n hn e => by
    rw [inv_pow, inv_eq_one, ← zpow_natCast, ← zpow_zero qVar] at e
    have := qVar_zpow_injective e
    omega
  have hw : ∀ i, formWeight D i ≠ 0 := fun i => by
    rw [formWeight, ne_eq, inv_eq_zero, sub_eq_zero, eq_comm, ← Units.val_pow_eq_pow_val,
      Units.val_eq_one, ← pow_mul, ← zpow_natCast, ← zpow_zero qVar]
    intro e
    have := qVar_zpow_injective e
    have := D.d_pos i
    omega
  refine (toPos_bijective hw).1 ?_
  rw [map_zero]
  refine Pos.eq_zero_of_forall_pairing_eq_zero hq fun z => ?_
  obtain ⟨y, rfl⟩ := (toPos_bijective (D := D) (c := 1) fun _ => one_ne_zero).2 z
  rw [← form_eq_pairing, h]

end NegativeHalf

end Canon

end
