import Canon.QuantumGroup.GenericSlTwo
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.Hopf
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.Sl2WeylRep

/-!
# Tests for the generic quantum group `U_v^rat(𝔰𝔩₂)`

The Hopf algebra `genericSlTwo k` over `k(v)` is tested, for every field `k`.  The generators
are `E = E_0`, `F = F_0`, `K = K_α` and `K⁻¹ = K_{-α}`, where `α = Finsupp.single 0 1` is the
simple root, and `v` is `RatFunc.X`.

* It is the Hopf algebra structure `Uq.hopfAlgebra` of the quantum group of type `A₁`.
* The algebra: `K` is invertible, the three relations of the source hold, and the algebra has
  the universal property of the presentation by `E`, `F`, `K`, `K⁻¹` and these relations.
* The Hopf structure: the values of the coproduct, the counit and the antipode on `E`, `F`,
  `K`, and these values determine the structure.
* It is not degenerate: `E` and `F` are not zero, `E F ≠ F E`, `K E ≠ E K`, and the square of
  the antipode is conjugation by `K`, which is not the identity.
-/

namespace QuantumGroup.GenericSlTwoSanity

open scoped TensorProduct

open Uq

variable (k : Type*) [Field k]

/-- The generic quantum group is the Hopf algebra structure `Uq.hopfAlgebra` on the quantum
group of type `A₁` over `k(v)` at the parameter `v`, with torus the root lattice. -/
theorem genericSlTwo_eq_hopfAlgebra :
    genericSlTwo k = hopfAlgebra (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice (CartanDatum.typeA 1)) :=
  rfl

/-- The parameter is the variable `v` of the field `k(v)`. -/
theorem val_genericParameter : ((genericParameter k : (RatFunc k)ˣ) : RatFunc k) = RatFunc.X :=
  rfl

/-- `K K⁻¹ = 1`. -/
theorem K_mul_K_neg :
    (K _ _ _ (Finsupp.single 0 1) * K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) = 1 :=
  Uq.K_mul_K_neg _

/-- `K⁻¹ K = 1`. -/
theorem K_neg_mul_K :
    (K _ _ _ (-Finsupp.single 0 1) * K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) = 1 :=
  Uq.K_neg_mul_K _

/-- The pairing of the simple root with itself is `2`. -/
theorem pairing_single :
    (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 (Finsupp.single 0 1) = 2 := by
  have h : CartanMatrix.A 1 0 0 = 2 := congrFun (CartanMatrix.A_diag 1) 0
  simp [RootDatum.rootLattice, LatticeDatum.pairing, LatticeDatum.mk, CartanDatum.typeA,
    CartanDatum.ofSymm, h]

/-- The relation `K E K⁻¹ = v² E`. -/
theorem K_mul_E_mul_K_neg :
    (K _ _ _ (Finsupp.single 0 1) * E _ _ _ 0 * K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) =
      (RatFunc.X ^ 2 : RatFunc k) • (E _ _ _ 0 : GenericSlTwo k) := by
  rw [Uq.K_mul_E, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, pairing_single]
  rfl

/-- The relation `K F K⁻¹ = v⁻² F`. -/
theorem K_mul_F_mul_K_neg :
    (K _ _ _ (Finsupp.single 0 1) * F _ _ _ 0 * K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) =
      ((RatFunc.X ^ 2)⁻¹ : RatFunc k) • (F _ _ _ 0 : GenericSlTwo k) := by
  rw [Uq.K_mul_F, smul_mul_assoc, mul_assoc, Uq.K_mul_K_neg, mul_one, pairing_single]
  congr 1
  simp [zpow_neg]

/-- The relation `E F - F E = (K - K⁻¹) / (v - v⁻¹)`. -/
theorem E_mul_F_sub_F_mul_E :
    (E _ _ _ 0 * F _ _ _ 0 - F _ _ _ 0 * E _ _ _ 0 : GenericSlTwo k) =
      ((RatFunc.X - RatFunc.X⁻¹ : RatFunc k))⁻¹ •
        (K _ _ _ (Finsupp.single 0 1) - K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) := by
  have h := Uq.E_mul_F_sub (k := RatFunc k) (q := genericParameter k)
    (R := RootDatum.rootLattice (CartanDatum.typeA 1)) 0
  have hd : (CartanDatum.typeA 1).d (0 : Fin 1) = 1 := rfl
  rw [hd, pow_one] at h
  exact h

/-- The coproduct: `Δ K = K ⊗ K`, `Δ E = E ⊗ K + 1 ⊗ E` and `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`. -/
theorem comul_values :
    (genericSlTwo k).comul (K _ _ _ (Finsupp.single 0 1)) =
        (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) ⊗ₜ[RatFunc k]
          (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) ∧
      (genericSlTwo k).comul (E _ _ _ 0) =
        (E _ _ _ 0 : GenericSlTwo k) ⊗ₜ[RatFunc k]
            (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) +
          (1 : GenericSlTwo k) ⊗ₜ[RatFunc k] (E _ _ _ 0 : GenericSlTwo k) ∧
      (genericSlTwo k).comul (F _ _ _ 0) =
        (F _ _ _ 0 : GenericSlTwo k) ⊗ₜ[RatFunc k] (1 : GenericSlTwo k) +
          (K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) ⊗ₜ[RatFunc k]
            (F _ _ _ 0 : GenericSlTwo k) :=
  ⟨Uq.comul_K _, Uq.comul_E 0, Uq.comul_F 0⟩

/-- The counit: `ε K = 1` and `ε E = ε F = 0`. -/
theorem counit_values :
    (genericSlTwo k).counit (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) = 1 ∧
      (genericSlTwo k).counit (E _ _ _ 0 : GenericSlTwo k) = 0 ∧
      (genericSlTwo k).counit (F _ _ _ 0 : GenericSlTwo k) = 0 :=
  ⟨Uq.counit_K _, Uq.counit_E 0, Uq.counit_F 0⟩

/-- The antipode: `S K = K⁻¹`, `S E = -E K⁻¹` and `S F = -K F`. -/
theorem antipode_values :
    (genericSlTwo k).antipode (K _ _ _ (Finsupp.single 0 1)) =
        (K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) ∧
      (genericSlTwo k).antipode (E _ _ _ 0) =
        -(E _ _ _ 0 * K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) ∧
      (genericSlTwo k).antipode (F _ _ _ 0) =
        -(K _ _ _ (Finsupp.single 0 1) * F _ _ _ 0 : GenericSlTwo k) :=
  ⟨congrArg MulOpposite.unop (Uq.antipode_K _), congrArg MulOpposite.unop (Uq.antipode_E 0),
    congrArg MulOpposite.unop (Uq.antipode_F 0)⟩

/-- Uniqueness of the Hopf algebra structure: a Hopf algebra structure on the algebra
`GenericSlTwo k` whose coproduct and counit have the values of the source on `K`, `E`, `F` is
`genericSlTwo k`; its antipode then has the values of the source too. -/
theorem eq_genericSlTwo (H : HopfAlgebra (RatFunc k) (GenericSlTwo k))
    (hA : H.toAlgebra = Uq.instAlgebra (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice (CartanDatum.typeA 1)))
    (hK : letI := H.toAlgebra
      H.comul (K _ _ _ (Finsupp.single 0 1)) =
        (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) ⊗ₜ[RatFunc k]
          (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k))
    (hE : letI := H.toAlgebra
      H.comul (E _ _ _ 0) =
        (E _ _ _ 0 : GenericSlTwo k) ⊗ₜ[RatFunc k]
            (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) +
          (1 : GenericSlTwo k) ⊗ₜ[RatFunc k] (E _ _ _ 0 : GenericSlTwo k))
    (hF : letI := H.toAlgebra
      H.comul (F _ _ _ 0) =
        (F _ _ _ 0 : GenericSlTwo k) ⊗ₜ[RatFunc k] (1 : GenericSlTwo k) +
          (K _ _ _ (-Finsupp.single 0 1) : GenericSlTwo k) ⊗ₜ[RatFunc k]
            (F _ _ _ 0 : GenericSlTwo k))
    (hε : H.counit (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) = 1 ∧
      H.counit (E _ _ _ 0 : GenericSlTwo k) = 0 ∧ H.counit (F _ _ _ 0 : GenericSlTwo k) = 0) :
    H = genericSlTwo k :=
  Hopf.hopfAlgebra_ext (Uq.bialgebra_unique H.toBialgebra hA fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact ⟨hK, hE, hF, hε.1, hε.2.1, hε.2.2⟩)

section Presentation

variable {k}
variable {B : Type*} [Ring B] [Algebra (RatFunc k) B]

/-- If `g e = c • e g` for a unit `g` and a unit scalar `c`, then `g ^ n e = c ^ n • e g ^ n` for
every integer `n`. -/
theorem zpow_mul_eq_smul (g : Bˣ) (e : B) (c : (RatFunc k)ˣ)
    (h : (g : B) * e = (c : RatFunc k) • (e * g)) (n : ℤ) :
    ((g ^ n : Bˣ) : B) * e = ((c ^ n : (RatFunc k)ˣ) : RatFunc k) • (e * ((g ^ n : Bˣ) : B)) := by
  have hinv : ((g⁻¹ : Bˣ) : B) * e = ((c⁻¹ : (RatFunc k)ˣ) : RatFunc k) • (e * ((g⁻¹ : Bˣ) : B)) := by
    have h1 : e * ((g⁻¹ : Bˣ) : B) = (c : RatFunc k) • (((g⁻¹ : Bˣ) : B) * e) := by
      calc e * ((g⁻¹ : Bˣ) : B) = ((g⁻¹ : Bˣ) : B) * ((g : B) * e) * ((g⁻¹ : Bˣ) : B) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = (c : RatFunc k) • (((g⁻¹ : Bˣ) : B) * e) := by
            rw [h, mul_smul_comm, smul_mul_assoc, mul_assoc, mul_assoc, Units.mul_inv, mul_one]
    rw [h1, smul_smul, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [zpow_add_one, zpow_add_one, Units.val_mul, Units.val_mul, mul_assoc, h, mul_smul_comm,
      ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc, mul_comm]
  | pred n ih =>
    rw [zpow_sub_one, zpow_sub_one, Units.val_mul, Units.val_mul, mul_assoc, hinv, mul_smul_comm,
      ← mul_assoc, ih, smul_mul_assoc, smul_smul, mul_assoc, mul_comm]

/-- Every element of the root lattice of type `A₁` is a multiple of the simple root. -/
theorem eq_zsmul_single (μ : Fin 1 →₀ ℤ) : μ = μ 0 • Finsupp.single 0 1 := by
  refine Finsupp.ext fun i => ?_
  obtain rfl : i = 0 := Subsingleton.elim _ _
  simp

/-- The pairing of an element `μ` of the root lattice with the simple root is twice its
coordinate. -/
theorem pairing_eq (μ : Fin 1 →₀ ℤ) :
    (RootDatum.rootLattice (CartanDatum.typeA 1)).pairing 0 μ = 2 * μ 0 := by
  conv_lhs => rw [eq_zsmul_single μ]
  rw [map_zsmul, pairing_single, smul_eq_mul, mul_comm]

/-- The universal property of the presentation: for elements `e`, `f` and an invertible element
`g` of a `k(v)`-algebra with `g e g⁻¹ = v² e`, `g f g⁻¹ = v⁻² f` and
`e f - f e = (g - g⁻¹) / (v - v⁻¹)`, exactly one algebra map from `GenericSlTwo k` sends `E`,
`F`, `K` to `e`, `f`, `g`.  So the algebra is the one generated by `E`, `F` and an invertible
`K` with the three relations of the source. -/
theorem existsUnique_algHom (e f : B) (g : Bˣ)
    (hge : (g : B) * e * ((g⁻¹ : Bˣ) : B) = (RatFunc.X ^ 2 : RatFunc k) • e)
    (hgf : (g : B) * f * ((g⁻¹ : Bˣ) : B) = ((RatFunc.X ^ 2)⁻¹ : RatFunc k) • f)
    (hef : e * f - f * e =
      ((RatFunc.X - RatFunc.X⁻¹ : RatFunc k))⁻¹ • ((g : B) - ((g⁻¹ : Bˣ) : B))) :
    ∃! φ : GenericSlTwo k →ₐ[RatFunc k] B,
      φ (E _ _ _ 0) = e ∧ φ (F _ _ _ 0) = f ∧ φ (K _ _ _ (Finsupp.single 0 1)) = g := by
  have hge' : (g : B) * e = ((genericParameter k ^ (2 : ℤ) : (RatFunc k)ˣ) : RatFunc k) •
      (e * g) := by
    have h1 := congrArg (· * (g : B)) hge
    simp only [mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc] at h1
    rw [h1]
    rfl
  have hgf' : (g : B) * f = ((genericParameter k ^ (-2 : ℤ) : (RatFunc k)ˣ) : RatFunc k) •
      (f * g) := by
    have h1 := congrArg (· * (g : B)) hgf
    simp only [mul_assoc, Units.inv_mul, mul_one, smul_mul_assoc] at h1
    rw [h1]
    congr 1
    simp [zpow_neg]
  have hd : (CartanDatum.typeA 1).d (0 : Fin 1) = 1 := rfl
  have hroot : (RootDatum.rootLattice (CartanDatum.typeA 1)).root 0 = Finsupp.single 0 1 := rfl
  let φ : GenericSlTwo k →ₐ[RatFunc k] B :=
    lift (fun _ => e) (fun _ => f) (fun μ => ((g ^ μ 0 : Bˣ) : B)) (by simp)
      (fun μ ν => by rw [← Units.val_mul, ← zpow_add, Finsupp.add_apply])
      (fun μ i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [zpow_mul_eq_smul g e _ hge' (μ 0), pairing_eq, ← zpow_mul])
      (fun μ i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [zpow_mul_eq_smul g f _ hgf' (μ 0), pairing_eq, ← zpow_mul]
        congr 3
        ring)
      (fun i => by
        obtain rfl : i = 0 := Subsingleton.elim _ _
        rw [hef, hd, pow_one, hroot]
        simp)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
  have hφE : φ (E _ _ _ 0) = e := lift_E ..
  have hφF : φ (F _ _ _ 0) = f := lift_F ..
  have hφK : ∀ μ : Fin 1 →₀ ℤ, φ (K _ _ _ μ) = ((g ^ μ 0 : Bˣ) : B) := fun μ => lift_K ..
  refine ⟨φ, ⟨hφE, hφF, by rw [hφK]; simp⟩, ?_⟩
  rintro ψ ⟨hE, hF, hK⟩
  have hKneg : ψ (K _ _ _ (-Finsupp.single 0 1)) = ((g⁻¹ : Bˣ) : B) := by
    have h1 : ψ (K _ _ _ (-Finsupp.single 0 1)) * (g : B) = 1 := by
      rw [← hK, ← map_mul, Uq.K_neg_mul_K, map_one]
    calc ψ (K _ _ _ (-Finsupp.single 0 1)) =
          ψ (K _ _ _ (-Finsupp.single 0 1)) * ((g : B) * ((g⁻¹ : Bˣ) : B)) := by
            rw [Units.mul_inv, mul_one]
      _ = ((g⁻¹ : Bˣ) : B) := by rw [← mul_assoc, h1, one_mul]
  refine hom_ext (fun i => ?_) (fun i => ?_) (fun μ => ?_)
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hE, hφE]
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [hF, hφF]
  · rw [hφK μ]
    obtain ⟨n, hn | hn⟩ := (μ 0).eq_nat_or_neg
    · have hμ : μ = n • Finsupp.single 0 1 := by
        rw [eq_zsmul_single μ, hn, natCast_zsmul]
      rw [hn, zpow_natCast, Units.val_pow_eq_pow_val, hμ, Uq.K_nsmul, map_pow, hK]
    · have hμ : μ = n • (-Finsupp.single 0 1) := by
        rw [eq_zsmul_single μ, hn]
        simp
      rw [hn, zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, hμ, Uq.K_nsmul,
        map_pow, hKneg]

end Presentation

section Nondegenerate

/-- `v - v⁻¹ ≠ 0` in `k(v)`, in the form used by the two-dimensional representation. -/
theorem genericParameter_sub_inv_ne_zero :
    ((genericParameter k ^ (CartanDatum.typeA 1).d default : (RatFunc k)ˣ) : RatFunc k) -
      (((genericParameter k ^ (CartanDatum.typeA 1).d default)⁻¹ : (RatFunc k)ˣ) :
        RatFunc k) ≠ 0 := by
  have h : (CartanDatum.typeA 1).d default = 1 := rfl
  rw [h, pow_one]
  exact val_sub_val_inv_ne_zero (genericParameter k) fun n hn => ratFuncX_zpow_eq_one n hn

/-- `E` is not zero. -/
theorem E_ne_zero : (E _ _ _ 0 : GenericSlTwo k) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => Sl2Weyl.rootLatticeRep (genericParameter k) 1
    (genericParameter_sub_inv_ne_zero k) x 0 1) h
  simp [Sl2Weyl.E_apply] at h1

/-- `F` is not zero. -/
theorem F_ne_zero : (F _ _ _ 0 : GenericSlTwo k) ≠ 0 := by
  intro h
  have h1 := congrArg (fun x => Sl2Weyl.rootLatticeRep (genericParameter k) 1
    (genericParameter_sub_inv_ne_zero k) x 1 0) h
  simp [Sl2Weyl.F_apply] at h1

/-- `v² ≠ 1` in `k(v)`. -/
theorem X_sq_ne_one : (RatFunc.X ^ 2 : RatFunc k) ≠ 1 := by
  intro h
  have h2 : genericParameter k ^ (2 : ℤ) = 1 := Units.ext (by simpa using h)
  exact absurd (ratFuncX_zpow_eq_one 2 h2) (by norm_num)

/-- The algebra is not commutative: `K E ≠ E K`. -/
theorem K_mul_E_ne_E_mul_K :
    (K _ _ _ (Finsupp.single 0 1) * E _ _ _ 0 : GenericSlTwo k) ≠
      E _ _ _ 0 * K _ _ _ (Finsupp.single 0 1) := by
  intro h
  have h1 := K_mul_E_mul_K_neg k
  rw [h, mul_assoc, Uq.K_mul_K_neg, mul_one] at h1
  have h2 : ((1 : RatFunc k) - RatFunc.X ^ 2) • (E _ _ _ 0 : GenericSlTwo k) = 0 := by
    rw [sub_smul, one_smul, ← h1, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact X_sq_ne_one k (sub_eq_zero.mp h3).symm
  · exact E_ne_zero k h3

/-- The square of the antipode is conjugation by `K`: `S (S E) = K E K⁻¹ = v² E`. -/
theorem antipode_antipode_E :
    (genericSlTwo k).antipode ((genericSlTwo k).antipode (E _ _ _ 0)) =
      (RatFunc.X ^ 2 : RatFunc k) • (E _ _ _ 0 : GenericSlTwo k) := by
  have hS : ∀ x y : GenericSlTwo k, (genericSlTwo k).antipode (x * y) =
      (genericSlTwo k).antipode y * (genericSlTwo k).antipode x := fun x y =>
    congrArg MulOpposite.unop (map_mul (Uq.antipode (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice (CartanDatum.typeA 1))) x y)
  have hK : (genericSlTwo k).antipode (K _ _ _ (-Finsupp.single 0 1)) =
      (K _ _ _ (Finsupp.single 0 1) : GenericSlTwo k) := by
    have h := congrArg MulOpposite.unop (Uq.antipode_K (k := RatFunc k)
      (q := genericParameter k) (R := RootDatum.rootLattice (CartanDatum.typeA 1))
      (-Finsupp.single 0 1))
    rw [neg_neg] at h
    exact h
  rw [(antipode_values k).2.1, map_neg, hS, hK, (antipode_values k).2.1, mul_neg, neg_neg,
    ← mul_assoc, K_mul_E_mul_K_neg]

/-- The antipode is not an involution: `S (S E) ≠ E`. -/
theorem antipode_antipode_E_ne :
    (genericSlTwo k).antipode ((genericSlTwo k).antipode (E _ _ _ 0)) ≠
      (E _ _ _ 0 : GenericSlTwo k) := by
  rw [antipode_antipode_E]
  intro h
  have h2 : ((RatFunc.X ^ 2 : RatFunc k) - 1) • (E _ _ _ 0 : GenericSlTwo k) = 0 := by
    rw [sub_smul, one_smul, h, sub_self]
  rcases smul_eq_zero.mp h2 with h3 | h3
  · exact X_sq_ne_one k (sub_eq_zero.mp h3)
  · exact E_ne_zero k h3

/-- `E F ≠ F E`: in the two-dimensional representation the commutator is `K - K⁻¹` up to the
scalar `(v - v⁻¹)⁻¹`, and `K - K⁻¹` is not zero there. -/
theorem E_mul_F_ne_F_mul_E :
    (E _ _ _ 0 * F _ _ _ 0 : GenericSlTwo k) ≠ F _ _ _ 0 * E _ _ _ 0 := by
  intro h
  have h0 := E_mul_F_sub_F_mul_E k
  rw [h, sub_self] at h0
  have hne : ((RatFunc.X - RatFunc.X⁻¹ : RatFunc k))⁻¹ ≠ 0 := by
    have := genericParameter_sub_inv_ne_zero k
    have hd : (CartanDatum.typeA 1).d default = 1 := rfl
    rw [hd, pow_one] at this
    exact inv_ne_zero this
  have h1 := (smul_eq_zero.mp h0.symm).resolve_left hne
  have h2 := congrArg (fun x => Sl2Weyl.rootLatticeRep (genericParameter k) 1
    (genericParameter_sub_inv_ne_zero k) x 0 0) h1
  have hroot : (RootDatum.rootLattice (CartanDatum.typeA 1)).root default = Finsupp.single 0 1 :=
    rfl
  simp only [map_sub, map_zero] at h2
  rw [← hroot, Sl2Weyl.rootLatticeRep_K_root, Sl2Weyl.rootLatticeRep_K_neg_root] at h2
  simp [Sl2Weyl.K, Sl2Weyl.Kinv] at h2
  exact genericParameter_sub_inv_ne_zero k (by simpa [sub_eq_zero] using h2)

end Nondegenerate

end QuantumGroup.GenericSlTwoSanity
