import Canon.Other.Proofs.Lemmas.Skein.BasedQuantumTorus.FractionRing

/-!
# Algebra maps out of the skew field of a based quantum torus

Such a map is determined by its values at the monomials, and the exponents at which two of them
agree form a subgroup of the lattice. Lattice maps act functorially on the skew fields.

## Main definitions

* `Canon.BasedQuantumTorus.agreementSubgroup`
-/

namespace Canon.BasedQuantumTorus

variable {ι κ μ : Type*} [Fintype ι] [Fintype κ] [Fintype μ]
variable {R : Type*} [CommRing R] [IsDomain R] {u : Rˣ}
variable {L : Matrix ι ι ℤ} {L' : Matrix κ κ ℤ} {L'' : Matrix μ μ ℤ}
variable {D : Type*} [DivisionRing D] [Algebra R D]

/-- The monomial `M^a` seen in the skew field of fractions is not zero. -/
theorem toFractionRing_monomial_ne_zero (a : ι → ℤ) :
    toFractionRing u L (monomial u L a) ≠ 0 :=
  toFractionRing_ne_zero _ _ (isUnit_monomial _ _ _).ne_zero

/-- The product of two monomials in the skew field of fractions. -/
theorem toFractionRing_monomial_mul (a b : ι → ℤ) :
    toFractionRing u L (monomial u L a) * toFractionRing u L (monomial u L b) =
      ((u ^ (a ⬝ᵥ L.mulVec b) : Rˣ) : R) • toFractionRing u L (monomial u L (a + b)) := by
  rw [← map_mul, monomial_mul_monomial, map_smul]

/-- The exponents at whose monomials two maps out of the skew field agree. -/
noncomputable def agreementSubgroup (f g : FractionRing u L →ₐ[R] D) : AddSubgroup (ι → ℤ) where
  carrier := {a | f (toFractionRing u L (monomial u L a)) = g (toFractionRing u L (monomial u L a))}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    have key : ∀ φ : FractionRing u L →ₐ[R] D,
        φ (toFractionRing u L (monomial u L (a + b))) =
          ((u ^ (-(a ⬝ᵥ L.mulVec b)) : Rˣ) : R) • (φ (toFractionRing u L (monomial u L a)) *
            φ (toFractionRing u L (monomial u L b))) := fun φ => by
      rw [← map_mul, toFractionRing_monomial_mul, map_smul, smul_smul, ← Units.val_mul,
        ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [key f, key g, ha, hb]
  neg_mem' := by
    intro a ha
    have key : ∀ φ : FractionRing u L →ₐ[R] D,
        φ (toFractionRing u L (monomial u L (-a))) =
          ((u ^ (-(a ⬝ᵥ L.mulVec a)) : Rˣ) : R) •
            (φ (toFractionRing u L (monomial u L a)))⁻¹ := fun φ => by
      have h := congrArg (fun z => φ (toFractionRing u L z)) (monomial_mul_neg_smul u L a)
      simp only [map_mul, map_one, map_smul] at h
      rw [← inv_eq_of_mul_eq_one_right h |>.symm, smul_smul, ← Units.val_mul, ← zpow_add,
        neg_add_cancel, zpow_zero, Units.val_one, one_smul]
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [key f, key g, ha]

@[simp]
theorem mem_agreementSubgroup {f g : FractionRing u L →ₐ[R] D} {a : ι → ℤ} :
    a ∈ agreementSubgroup f g ↔
      f (toFractionRing u L (monomial u L a)) = g (toFractionRing u L (monomial u L a)) :=
  Iff.rfl

/-- Two maps out of the skew field that agree on all monomials are equal. -/
theorem fractionAlgHom_ext {f g : FractionRing u L →ₐ[R] D}
    (h : ∀ a, f (toFractionRing u L (monomial u L a)) = g (toFractionRing u L (monomial u L a))) :
    f = g := by
  have h' : f.comp (toFractionRing u L) = g.comp (toFractionRing u L) := algHom_ext h
  refine AlgHom.ext fun x => ?_
  obtain ⟨r, s, -, rfl⟩ := exists_inv_mul_eq u L x
  rw [map_mul, map_mul, map_inv₀, map_inv₀]
  congr 1
  exacts [congrArg (·⁻¹) (AlgHom.congr_fun h' s), AlgHom.congr_fun h' r]

/-- Two maps out of the skew field that agree on the generators are equal. -/
theorem fractionAlgHom_ext_gen [DecidableEq ι] {f g : FractionRing u L →ₐ[R] D}
    (h : ∀ i, f (toFractionRing u L (gen u L i)) = g (toFractionRing u L (gen u L i))) : f = g := by
  refine fractionAlgHom_ext fun a => mem_agreementSubgroup.1 ?_
  rw [← Finset.univ_sum_single a]
  refine sum_mem fun i _ => ?_
  rw [show (Pi.single i (a i) : ι → ℤ) = a i • Pi.single i (1 : ℤ) by
    rw [← Pi.single_smul, smul_eq_mul, mul_one]]
  exact zsmul_mem (mem_agreementSubgroup.2 (h i)) _

/-- The value at a monomial of the map induced on skew fields by a lattice map. -/
@[simp]
theorem mapFraction_monomial (H : (ι → ℤ) →+ (κ → ℤ))
    (h : ∀ a b, u ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b))
    (hH : Function.Injective H) (a : ι → ℤ) :
    mapFraction H h hH (toFractionRing u L (monomial u L a)) =
      toFractionRing u L' (monomial u L' (H a)) :=
  (liftFraction_toFractionRing _ _ _).trans (by simp)

/-- The maps induced on skew fields by lattice maps compose. -/
theorem mapFraction_comp (H : (ι → ℤ) →+ (κ → ℤ)) (K : (κ → ℤ) →+ (μ → ℤ))
    (h : ∀ a b, u ^ (H a ⬝ᵥ L'.mulVec (H b)) = u ^ (a ⬝ᵥ L.mulVec b))
    (k : ∀ a b, u ^ (K a ⬝ᵥ L''.mulVec (K b)) = u ^ (a ⬝ᵥ L'.mulVec b))
    (hH : Function.Injective H) (hK : Function.Injective K) :
    (mapFraction K k hK).comp (mapFraction H h hH) =
      mapFraction (K.comp H) (fun a b => (k _ _).trans (h a b)) (hK.comp hH) :=
  fractionAlgHom_ext fun a => by simp

end Canon.BasedQuantumTorus
