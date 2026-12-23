import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Published.QuantumGroup.InverseParameter
import Canon.QuantumGroup.CartanSlTwo
import Canon.QuantumGroup.UqBar

/-!
# Tests for the quantum groups at inverse parameters

* The two algebra maps `U_{q⁻¹} → U_q` have the values on the generators that determine them, and
  each is the only algebra map with its values.
* They are bijective, and the maps for `q` and for `q⁻¹` are inverse to each other.
* The second is the first followed by the Chevalley involution.
* Over `ℚ(q)` the first one is Lusztig's bar involution up to the change of coefficients
  `q ↦ q⁻¹`.
* No algebra map `U_{q⁻¹} → U_q` keeps both `E_i` and `K_i`, for generic `q`.
-/

namespace Published.QuantumGroup.InverseParameterSanity

open _root_.QuantumGroup

variable {I Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I} {k : Type*} [Field k] {q : kˣ}
  {R : LatticeDatum C Λ}

/-- An algebra map `U_{q⁻¹} → U_q` is `invParameterMap` exactly when it sends `E_i` to `E_i`, `F_i`
to `F_i` and `K_μ` to `K_{-μ}`. -/
theorem eq_invParameterMap_iff (f : Uq k q⁻¹ R →ₐ[k] Uq k q R) :
    f = invParameterMap k q R ↔ (∀ i, f (Uq.E k q⁻¹ R i) = Uq.E k q R i) ∧
      (∀ i, f (Uq.F k q⁻¹ R i) = Uq.F k q R i) ∧ ∀ μ, f (Uq.K k q⁻¹ R μ) = Uq.K k q R (-μ) := by
  have h : (∀ i, invParameterMap k q R (Uq.E k q⁻¹ R i) = Uq.E k q R i) ∧
      (∀ i, invParameterMap k q R (Uq.F k q⁻¹ R i) = Uq.F k q R i) ∧
        ∀ μ, invParameterMap k q R (Uq.K k q⁻¹ R μ) = Uq.K k q R (-μ) :=
    ⟨fun _ => Uq.lift_E .., fun _ => Uq.lift_F .., fun _ => Uq.lift_K ..⟩
  refine ⟨fun e => e ▸ h, fun ⟨hE, hF, hK⟩ => ?_⟩
  exact Uq.hom_ext (fun i => (hE i).trans (h.1 i).symm) (fun i => (hF i).trans (h.2.1 i).symm)
    fun μ => (hK μ).trans (h.2.2 μ).symm

/-- An algebra map `U_{q⁻¹} → U_q` is `invParameterSwap` exactly when it sends `E_i` to `F_i`, `F_i`
to `E_i` and `K_μ` to `K_μ`. -/
theorem eq_invParameterSwap_iff (f : Uq k q⁻¹ R →ₐ[k] Uq k q R) :
    f = invParameterSwap k q R ↔ (∀ i, f (Uq.E k q⁻¹ R i) = Uq.F k q R i) ∧
      (∀ i, f (Uq.F k q⁻¹ R i) = Uq.E k q R i) ∧ ∀ μ, f (Uq.K k q⁻¹ R μ) = Uq.K k q R μ := by
  have h : (∀ i, invParameterSwap k q R (Uq.E k q⁻¹ R i) = Uq.F k q R i) ∧
      (∀ i, invParameterSwap k q R (Uq.F k q⁻¹ R i) = Uq.E k q R i) ∧
        ∀ μ, invParameterSwap k q R (Uq.K k q⁻¹ R μ) = Uq.K k q R μ :=
    ⟨fun _ => Uq.lift_E .., fun _ => Uq.lift_F .., fun _ => Uq.lift_K ..⟩
  refine ⟨fun e => e ▸ h, fun ⟨hE, hF, hK⟩ => ?_⟩
  exact Uq.hom_ext (fun i => (hE i).trans (h.1 i).symm) (fun i => (hF i).trans (h.2.1 i).symm)
    fun μ => (hK μ).trans (h.2.2 μ).symm

/-- The map `invParameterMap` is an isomorphism, and its inverse has the same values on the
generators. -/
theorem exists_algEquiv_invParameterMap :
    ∃ e : Uq k q⁻¹ R ≃ₐ[k] Uq k q R, (∀ x, e x = invParameterMap k q R x) ∧
      (∀ i, e.symm (Uq.E k q R i) = Uq.E k q⁻¹ R i) ∧
      (∀ i, e.symm (Uq.F k q R i) = Uq.F k q⁻¹ R i) ∧
      ∀ μ, e.symm (Uq.K k q R μ) = Uq.K k q⁻¹ R (-μ) := by
  have h : ∀ q' : kˣ, q'⁻¹ = q → ∃ g : Uq k q R →ₐ[k] Uq k q' R,
      (∀ i, g (Uq.E k q R i) = Uq.E k q' R i) ∧ (∀ i, g (Uq.F k q R i) = Uq.F k q' R i) ∧
        ∀ μ, g (Uq.K k q R μ) = Uq.K k q' R (-μ) := by
    rintro q' rfl
    exact ⟨_, (eq_invParameterMap_iff _).1 rfl⟩
  obtain ⟨g, hE, hF, hK⟩ := h q⁻¹ (inv_inv q)
  obtain ⟨hE', hF', hK'⟩ := (eq_invParameterMap_iff (invParameterMap k q R)).1 rfl
  refine ⟨AlgEquiv.ofAlgHom (invParameterMap k q R) g ?_ ?_, fun _ => rfl, hE, hF, hK⟩
  · exact Uq.hom_ext (fun i => by simp [hE, hE']) (fun i => by simp [hF, hF'])
      fun μ => by simp [hK, hK']
  · exact Uq.hom_ext (fun i => by simp [hE, hE']) (fun i => by simp [hF, hF'])
      fun μ => by simp [hK, hK']

/-- The map `invParameterSwap` is an isomorphism, and its inverse has the same values on the
generators. -/
theorem exists_algEquiv_invParameterSwap :
    ∃ e : Uq k q⁻¹ R ≃ₐ[k] Uq k q R, (∀ x, e x = invParameterSwap k q R x) ∧
      (∀ i, e.symm (Uq.E k q R i) = Uq.F k q⁻¹ R i) ∧
      (∀ i, e.symm (Uq.F k q R i) = Uq.E k q⁻¹ R i) ∧
      ∀ μ, e.symm (Uq.K k q R μ) = Uq.K k q⁻¹ R μ := by
  have h : ∀ q' : kˣ, q'⁻¹ = q → ∃ g : Uq k q R →ₐ[k] Uq k q' R,
      (∀ i, g (Uq.E k q R i) = Uq.F k q' R i) ∧ (∀ i, g (Uq.F k q R i) = Uq.E k q' R i) ∧
        ∀ μ, g (Uq.K k q R μ) = Uq.K k q' R μ := by
    rintro q' rfl
    exact ⟨_, (eq_invParameterSwap_iff _).1 rfl⟩
  obtain ⟨g, hE, hF, hK⟩ := h q⁻¹ (inv_inv q)
  obtain ⟨hE', hF', hK'⟩ := (eq_invParameterSwap_iff (invParameterSwap k q R)).1 rfl
  refine ⟨AlgEquiv.ofAlgHom (invParameterSwap k q R) g ?_ ?_, fun _ => rfl, hE, hF, hK⟩
  · exact Uq.hom_ext (fun i => by simp [hE, hF']) (fun i => by simp [hF, hE'])
      fun μ => by simp [hK, hK']
  · exact Uq.hom_ext (fun i => by simp [hF, hE']) (fun i => by simp [hE, hF'])
      fun μ => by simp [hK, hK']

/-- The map `invParameterSwap` is `invParameterMap` followed by the Chevalley involution of `U_q`,
which exchanges `E_i` and `F_i` and sends `K_μ` to `K_{-μ}`. -/
theorem invParameterSwap_eq :
    invParameterSwap k q R = (Uq.chevalleyHom k q R).comp (invParameterMap k q R) := by
  obtain ⟨hE, hF, hK⟩ := (eq_invParameterMap_iff (invParameterMap k q R)).1 rfl
  refine ((eq_invParameterSwap_iff _).2 ⟨fun i => ?_, fun i => ?_, fun μ => ?_⟩).symm
  · rw [AlgHom.comp_apply, hE, Uq.chevalleyHom_E]
  · rw [AlgHom.comp_apply, hF, Uq.chevalleyHom_F]
  · rw [AlgHom.comp_apply, hK, Uq.chevalleyHom_K, neg_neg]

/-- Lusztig's bar involution of the quantum group over `ℚ(q)` is `invParameterMap` after the change
of coefficients: the ring map from the quantum group at `q` to the quantum group at `q⁻¹` that
replaces `q` by `q⁻¹` in the coefficients and keeps all generators. -/
theorem exists_barInvolution_eq (R : LatticeDatum C Λ) :
    ∃ φ : Uq (RatFunc ℚ) Udot.indeterminate R →+* Uq (RatFunc ℚ) Udot.indeterminate⁻¹ R,
      (∀ (c : RatFunc ℚ) x, φ (c • x) = ratFuncBar c • φ x) ∧
      (∀ i, φ (Uq.E _ _ R i) = Uq.E _ _ R i) ∧ (∀ i, φ (Uq.F _ _ R i) = Uq.F _ _ R i) ∧
      (∀ μ, φ (Uq.K _ _ R μ) = Uq.K _ _ R μ) ∧
      ∀ x, Uq.barInvolution R x = invParameterMap _ _ R (φ x) := by
  obtain ⟨e, he, hE, hF, hK⟩ :=
    exists_algEquiv_invParameterMap (k := RatFunc ℚ) (q := Udot.indeterminate) (R := R)
  obtain ⟨-, h2, h3, h4, h5⟩ := (Uq.existsUnique_bar R).choose_spec.1
  refine ⟨e.symm.toRingEquiv.toRingHom.comp (Uq.barInvolution R), fun c x => ?_, fun i => ?_,
    fun i => ?_, fun μ => ?_, fun x => ?_⟩
  · exact (congrArg e.symm (h2 c x)).trans (map_smul e.symm _ _)
  · exact (congrArg e.symm (h3 i)).trans (hE i)
  · exact (congrArg e.symm (h4 i)).trans (hF i)
  · exact (congrArg e.symm (h5 μ)).trans ((hK _).trans (by rw [neg_neg]))
  · exact ((he _).symm.trans (e.apply_symm_apply _)).symm

/-- For `U_q(𝔰𝔩₂)` over `ℚ(q)`, Lusztig's bar involution is a ring map that keeps the `K_μ`, followed
by `invParameterMap`. -/
theorem exists_barInvolution_slTwo_eq :
    ∃ φ : Uq (RatFunc ℚ) Udot.indeterminate (RootDatum.rootLattice CartanDatum.slTwo) →+*
        Uq (RatFunc ℚ) Udot.indeterminate⁻¹ (RootDatum.rootLattice CartanDatum.slTwo),
      (∀ μ, φ (Uq.K _ _ _ μ) = Uq.K _ _ _ μ) ∧
      ∀ x, Uq.barInvolution _ x = invParameterMap _ _ _ (φ x) := by
  obtain ⟨φ, -, -, -, hK, h⟩ := exists_barInvolution_eq (RootDatum.rootLattice CartanDatum.slTwo)
  exact ⟨φ, hK, h⟩

/-- For `U_q(𝔰𝔩₂)` over `ℚ(q)`, the map `invParameterSwap` is `invParameterMap` followed by the
Chevalley involution. -/
theorem invParameterSwap_slTwo_eq :
    invParameterSwap (RatFunc ℚ) Udot.indeterminate (RootDatum.rootLattice CartanDatum.slTwo) =
      (Uq.chevalleyHom _ _ _).comp (invParameterMap _ _ _) :=
  invParameterSwap_eq

/-- The `K_μ` have to be inverted: when `q_i ^ 4 ≠ 1`, no algebra map from the quantum group at
`q⁻¹` to the quantum group at `q` keeps both `E_i` and `K_i`. -/
theorem not_exists_algHom_keeping (i : I) (hr : R.root i ≠ -R.root i)
    (hq : q ^ (4 * C.d i) ≠ 1) :
    ¬∃ f : Uq k q⁻¹ R →ₐ[k] Uq k q R, f (Uq.E k q⁻¹ R i) = Uq.E k q R i ∧
      f (Uq.K k q⁻¹ R (R.root i)) = Uq.K k q R (R.root i) := by
  rintro ⟨f, hE, hK⟩
  have h := congrArg f (Uq.K_mul_E (k := k) (q := q⁻¹) (R := R) (R.root i) i)
  rw [map_mul, map_smul, map_mul, hE, hK, Uq.K_mul_E, inv_zpow', ← sub_eq_zero, ← sub_smul,
    Uq.pairing_root_self] at h
  rcases smul_eq_zero.1 h with h0 | h0
  · refine hq ?_
    have h1 := Units.ext (sub_eq_zero.1 h0)
    rw [zpow_neg, ← mul_eq_one_iff_eq_inv, ← zpow_add] at h1
    rw [← zpow_natCast, ← h1]
    congr 1
    push_cast
    ring
  · refine Uq.E_ne_zero_of_root_ne (k := k) (q := q) R i hr (fun h1 => hq ?_) ?_
    · have h2 := Units.ext h1
      rw [← mul_eq_one_iff_eq_inv, ← pow_add] at h2
      rw [show 4 * C.d i = (C.d i + C.d i) * 2 by ring, pow_mul, h2, one_pow]
    · rw [← mul_one (Uq.E k q R i), ← Uq.K_mul_K_neg (k := k) (q := q) (R := R) (R.root i),
        ← mul_assoc, h0, zero_mul]

end Published.QuantumGroup.InverseParameterSanity
