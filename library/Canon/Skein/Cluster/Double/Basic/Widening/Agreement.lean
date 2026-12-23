import Canon.Skein.Cluster.Double.Basic
import Mathlib.RingTheory.Localization.LocalizationLocalization
import Mathlib.RingTheory.MvPolynomial.Localization

noncomputable section

open ClusterAlgebra

namespace ClusterAlgebra.DoubleAgreement

open Finset

variable {I : Type}

/-- The image of `ℤ[B, X]` in `Q(D_i)` lies in the Laurent ring `ℤ[B^{±1}, X^{±1}]`.
See more: fock-goncharov-quantum-dilogarithm, §2.5, eq. (47).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem algebraMap_mem_laurent (x : MvPolynomial (I ⊕ I) ℤ) :
    algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I) x ∈
      Algebra.adjoin ℤ
        (Set.range (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inl a))) ∪
          Set.range (fun a => (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inl a)))⁻¹) ∪
          Set.range (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inr a))) ∪
          Set.range (fun a => (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inr a)))⁻¹)) := by
  induction x using MvPolynomial.induction_on with
  | C n =>
    rw [← MvPolynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply ℤ (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)]
    exact Subalgebra.algebraMap_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p s hp =>
    rw [map_mul]
    refine mul_mem hp (Algebra.subset_adjoin ?_)
    rcases s with a | a
    · exact Or.inl (Or.inl (Or.inl ⟨a, rfl⟩))
    · exact Or.inl (Or.inr ⟨a, rfl⟩)

/-- `Q(D_i) = Frac ℤ[B_a, X_a]` (`B_a ↔ inl a`, `X_a ↔ inr a`) is a fraction field of the
Laurent ring `ℤ[B^{±1}, X^{±1}]`, the adjoin over `ℤ` of the initial coordinates and their
inverses (the Laurent ring of the initial coordinate system in `doubleRing`).
See more: fock-goncharov-quantum-dilogarithm, §2.5, eq. (47).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem isFractionRing_laurent :
    IsFractionRing
      (Algebra.adjoin ℤ
        (Set.range (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inl a))) ∪
          Set.range (fun a => (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inl a)))⁻¹) ∪
          Set.range (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inr a))) ∪
          Set.range (fun a => (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inr a)))⁻¹)))
      (DoubleFunctionField I) := by
  have : FaithfulSMul (Algebra.adjoin ℤ
        (Set.range (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inl a))) ∪
          Set.range (fun a => (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inl a)))⁻¹) ∪
          Set.range (fun a => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inr a))) ∪
          Set.range (fun a => (algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
            (MvPolynomial.X (Sum.inr a)))⁻¹))) (DoubleFunctionField I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 Subtype.val_injective
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (I ⊕ I) ℤ) z
  exact ⟨⟨_, algebraMap_mem_laurent x⟩, ⟨_, algebraMap_mem_laurent y⟩, rfl⟩

/-- `Q(D_i) = Frac ℤ[B_a, X_a]` is a fraction field of `ℚ[B, X]`, with `B_a ↦ inl a`,
`X_a ↦ inr a` (the algebra map is `aeval` at the coordinates).
See more: fock-goncharov-quantum-dilogarithm, §2.5, eq. (47).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem isFractionRing_rat :
    letI : Algebra (MvPolynomial (I ⊕ I) ℚ) (DoubleFunctionField I) :=
      (MvPolynomial.aeval fun s => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
        (MvPolynomial.X s)).toRingHom.toAlgebra
    IsFractionRing (MvPolynomial (I ⊕ I) ℚ) (DoubleFunctionField I) := by
  let : Algebra (MvPolynomial (I ⊕ I) ℚ) (DoubleFunctionField I) :=
    (MvPolynomial.aeval fun s => algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
      (MvPolynomial.X s)).toRingHom.toAlgebra
  let : Algebra (MvPolynomial (I ⊕ I) ℤ) (MvPolynomial (I ⊕ I) ℚ) :=
    MvPolynomial.algebraMvPolynomial
  have : IsScalarTower (MvPolynomial (I ⊕ I) ℤ) (MvPolynomial (I ⊕ I) ℚ)
      (DoubleFunctionField I) := by
    refine IsScalarTower.of_algebraMap_eq' ?_
    refine MvPolynomial.ringHom_ext (fun n => ?_) fun s => ?_
    · simp [RingHom.algebraMap_toAlgebra]
    · simp only [RingHom.algebraMap_toAlgebra, RingHom.comp_apply]
      change _ = MvPolynomial.aeval _ (MvPolynomial.map (Int.castRingHom ℚ) (MvPolynomial.X s))
      rw [MvPolynomial.map_X, MvPolynomial.aeval_X]
  exact IsFractionRing.isFractionRing_of_isDomain_of_isLocalization
    ((nonZeroDivisors ℤ).map (MvPolynomial.C (σ := I ⊕ I))) (MvPolynomial (I ⊕ I) ℚ)
    (DoubleFunctionField I)

/-- For finite `I`, `Q(D_i) = Frac ℤ[B_a, X_a]` is a fraction field of the Laurent ring
`ℤ[ℤ^I × ℤ^I]` (the coordinate ring over `ℤ` of the split torus), with
`χ^(e_a, 0) ↦ B_a = inl a`, `χ^(0, e_a) ↦ X_a = inr a`.
See more: fock-goncharov-quantum-dilogarithm, §2.5, eq. (47).
Catalogue: qt-con-the-k2-class-w-i-of-the-symplectic-double. -/
theorem isFractionRing_addMonoidAlgebra [Fintype I] [DecidableEq I] :
    ∃ f : AddMonoidAlgebra ℤ ((I → ℤ) × (I → ℤ)) →+* DoubleFunctionField I,
      (∀ a, f (AddMonoidAlgebra.single (Pi.single a 1, 0) 1) =
        algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inl a))) ∧
      (∀ a, f (AddMonoidAlgebra.single (0, Pi.single a 1) 1) =
        algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inr a))) ∧
      (letI := f.toAlgebra
       IsFractionRing (AddMonoidAlgebra ℤ ((I → ℤ) × (I → ℤ))) (DoubleFunctionField I)) := by
  let φ : ((I → ℤ) × (I → ℤ)) →+ Additive (DoubleFunctionField I)ˣ :=
    AddMonoidHom.coprod
      (∑ a, (zmultiplesHom _ (Additive.ofMul (coordUnit (Sum.inl a : I ⊕ I)))).comp
        (Pi.evalAddMonoidHom (fun _ => ℤ) a))
      (∑ a, (zmultiplesHom _ (Additive.ofMul (coordUnit (Sum.inr a : I ⊕ I)))).comp
        (Pi.evalAddMonoidHom (fun _ => ℤ) a))
  let f : AddMonoidAlgebra ℤ ((I → ℤ) × (I → ℤ)) →+* DoubleFunctionField I :=
    (AddMonoidAlgebra.lift ℤ (DoubleFunctionField I) ((I → ℤ) × (I → ℤ))
      ((Units.coeHom (DoubleFunctionField I)).comp
        (AddMonoidHom.toMultiplicativeLeft (α := (I → ℤ) × (I → ℤ))
          (β := (DoubleFunctionField I)ˣ) φ))).toRingHom
  have hf : ∀ m r, f (AddMonoidAlgebra.single m r) = r • ((Additive.toMul (φ m) : _) :
      DoubleFunctionField I) := by
    intro m r
    simp [f, AddMonoidAlgebra.lift_single]
  have hB : ∀ a, f (AddMonoidAlgebra.single (Pi.single a 1, 0) 1) =
      algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inl a)) := by
    intro a
    rw [hf, one_smul]
    simp [φ, Pi.single_apply, coordUnit]
  have hX : ∀ a, f (AddMonoidAlgebra.single (0, Pi.single a 1) 1) =
      algebraMap (MvPolynomial (I ⊕ I) ℤ) _ (MvPolynomial.X (Sum.inr a)) := by
    intro a
    rw [hf, one_smul]
    simp [φ, Pi.single_apply, coordUnit]
  let ι : (I ⊕ I →₀ ℕ) →+ ((I → ℤ) × (I → ℤ)) :=
    { toFun := fun e => (fun a => (e (Sum.inl a) : ℤ), fun a => (e (Sum.inr a) : ℤ))
      map_zero' := by ext <;> simp
      map_add' := fun e e' => by ext <;> simp }
  let g : MvPolynomial (I ⊕ I) ℤ →+* AddMonoidAlgebra ℤ ((I → ℤ) × (I → ℤ)) :=
    AddMonoidAlgebra.mapDomainRingHom ℤ ι
  have hg : ∀ x, f (g x) = algebraMap (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I) x := by
    intro x
    rw [← RingHom.comp_apply]
    congr 1
    refine MvPolynomial.ringHom_ext (fun n => by simp) fun s => ?_
    rw [RingHom.comp_apply]
    change f (AddMonoidAlgebra.mapDomain ι (AddMonoidAlgebra.single (Finsupp.single s 1) 1)) = _
    rw [AddMonoidAlgebra.mapDomain_single]
    rcases s with a | a
    · convert hB a using 3
      ext b <;> simp [ι, Pi.single_apply, Finsupp.single_apply, eq_comm]
    · convert hX a using 3
      ext b <;> simp [ι, Pi.single_apply, Finsupp.single_apply, eq_comm]
  have hrange : ∀ p : AddMonoidAlgebra ℤ ((I → ℤ) × (I → ℤ)),
      (∀ m ∈ p.coeff.support, ∀ a, 0 ≤ m.1 a ∧ 0 ≤ m.2 a) → p ∈ g.range := by
    intro p hp
    rw [← AddMonoidAlgebra.sum_coeff_single p, Finsupp.sum]
    refine Subring.sum_mem _ fun m hm => ?_
    refine ⟨AddMonoidAlgebra.single (Finsupp.equivFunOnFinite.symm
      (Sum.elim (fun a => (m.1 a).toNat) (fun a => (m.2 a).toNat))) (p.coeff m), ?_⟩
    change AddMonoidAlgebra.mapDomain ι _ = _
    rw [AddMonoidAlgebra.mapDomain_single]
    congr 1
    ext a
    · simpa [ι] using (hp m hm a).1
    · simpa [ι] using (hp m hm a).2
  have hinj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    let N : (I → ℤ) × (I → ℤ) :=
      (fun a => ∑ m ∈ p.coeff.support, |m.1 a|, fun a => ∑ m ∈ p.coeff.support, |m.2 a|)
    have hq : p * AddMonoidAlgebra.single N 1 ∈ g.range := by
      refine hrange _ fun m hm a => ?_
      rw [AddMonoidAlgebra.support_coeff_mul_single p 1 (by simp) N, Finset.mem_map] at hm
      obtain ⟨m', hm', rfl⟩ := hm
      have h1 : |m'.1 a| ≤ N.1 a :=
        Finset.single_le_sum (f := fun m : (I → ℤ) × (I → ℤ) => |m.1 a|)
          (fun _ _ => abs_nonneg _) hm'
      have h2 : |m'.2 a| ≤ N.2 a :=
        Finset.single_le_sum (f := fun m : (I → ℤ) × (I → ℤ) => |m.2 a|)
          (fun _ _ => abs_nonneg _) hm'
      simp only [addRightEmbedding_apply, Prod.fst_add, Prod.snd_add, Pi.add_apply]
      constructor
      · linarith [neg_abs_le (m'.1 a)]
      · linarith [neg_abs_le (m'.2 a)]
    obtain ⟨r, hr⟩ := hq
    have hr0 : r = 0 := by
      apply IsFractionRing.injective (MvPolynomial (I ⊕ I) ℤ) (DoubleFunctionField I)
      rw [← hg, hr, map_mul, hp, zero_mul, map_zero]
    rw [hr0, map_zero] at hr
    calc p = p * AddMonoidAlgebra.single N 1 * AddMonoidAlgebra.single (-N) 1 := by
          rw [mul_assoc, AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
            ← AddMonoidAlgebra.one_def, mul_one]
      _ = 0 := by rw [← hr, zero_mul]
  refine ⟨f, hB, hX, ?_⟩
  let := f.toAlgebra
  have : FaithfulSMul (AddMonoidAlgebra ℤ ((I → ℤ) × (I → ℤ))) (DoubleFunctionField I) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 hinj
  refine IsFractionRing.of_field _ _ fun z => ?_
  obtain ⟨x, y, -, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (I ⊕ I) ℤ) z
  exact ⟨g x, g y, by rw [RingHom.algebraMap_toAlgebra, hg, hg]⟩

end ClusterAlgebra.DoubleAgreement
