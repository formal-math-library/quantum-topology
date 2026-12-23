/-
Tests for the projection from the De Concini–Kac quantum group onto the small quantum group.
-/
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationCharacters
import Canon.Published3.QuantumGroup.DeConciniKacToSmall
import Canon.QuantumGroup.ReducedLusztigForm.Sanity
import Canon.QuantumGroup.SmallQuantumGroup.Sanity

/-!
# Tests for the projection onto the small quantum group

The projection is surjective and determined by its values on the generators.  At a root of unity of
odd order `ℓ` it sends `E_i ^ ℓ` and `F_i ^ ℓ` to zero and `K_i ^ ℓ` to one, and for `sl₂` the small
quantum group is the quotient by these relations, as in the source.  Where no quantum factorial
vanishes, the projection goes onto Lusztig's quantum group.
-/

noncomputable section

namespace Published3.DeConciniKacToSmallSanity

open QuantumGroup QuantumGroup.CartanDatum QuantumGroup.Uq

variable {k I : Type*} [Field k] [Fintype I] {C : CartanDatum I} (hC : C.IsFiniteType) (ζ : kˣ)
  (p : ℕ)

/-- Property. The projection is the only homomorphism that keeps the generators. -/
theorem eq_deConciniKacToSmall_iff
    (f : deConciniKacSpecialization k C ζ →ₐ[k] C.reducedSmallQuantumGroup k ζ p) :
    f = deConciniKacToSmall hC ζ p ↔
      (∀ i, (f (deConciniKacSpecialization.E k C ζ i) : C.reducedLusztigQuantumGroup k ζ p) =
        reducedLusztigQuantumGroup.mk C k ζ p (lusztigQuantumGroup.E C k ζ i 1)) ∧
      (∀ i, (f (deConciniKacSpecialization.F k C ζ i) : C.reducedLusztigQuantumGroup k ζ p) =
        reducedLusztigQuantumGroup.mk C k ζ p (lusztigQuantumGroup.F C k ζ i 1)) ∧
      ∀ i, (f (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1)) :
          C.reducedLusztigQuantumGroup k ζ p) =
        reducedLusztigQuantumGroup.mk C k ζ p (lusztigQuantumGroup.K C k ζ i) := by
  obtain ⟨hE, hF, hK, -⟩ := (DeConciniKacReduction.exists_reduction hC ζ).choose_spec
  have hE' i := congrArg (reducedLusztigQuantumGroup.mk C k ζ p) (hE i)
  have hF' i := congrArg (reducedLusztigQuantumGroup.mk C k ζ p) (hF i)
  have hK' i := congrArg (reducedLusztigQuantumGroup.mk C k ζ p) (hK i)
  refine ⟨?_, fun h => deConciniKacSpecialization.algHom_ext_generators
    (fun i => Subtype.ext ((h.1 i).trans (hE' i).symm))
    (fun i => Subtype.ext ((h.2.1 i).trans (hF' i).symm))
    fun i => Subtype.ext ((h.2.2 i).trans (hK' i).symm)⟩
  rintro rfl
  exact ⟨hE', hF', hK'⟩

/-- Property. The projection is surjective. -/
theorem surjective_deConciniKacToSmall : Function.Surjective (deConciniKacToSmall hC ζ p) := by
  rintro ⟨_, y, hy, rfl⟩
  obtain ⟨x, hx⟩ := (DeConciniKacReduction.range_eq
    (DeConciniKacReduction.exists_reduction hC ζ).choose_spec).ge hy
  exact ⟨x, Subtype.ext (congrArg (reducedLusztigQuantumGroup.mk C k ζ p) hx)⟩

/-- Value. At a root of unity of odd order `p > 1`, prime to `d_i`, the projection sends `E_i ^ p`
and `F_i ^ p` to zero and `K_i ^ p` to one. -/
theorem deConciniKacToSmall_pow (hp : 1 < p) (hodd : Odd p) (hζ : IsPrimitiveRoot (ζ : k) p) (i : I)
    (hd : (C.d i).Coprime p) :
    deConciniKacToSmall hC ζ p (deConciniKacSpecialization.E k C ζ i ^ p) = 0 ∧
      deConciniKacToSmall hC ζ p (deConciniKacSpecialization.F k C ζ i ^ p) = 0 ∧
      deConciniKacToSmall hC ζ p (deConciniKacSpecialization.K k C ζ (Finsupp.single i 1) ^ p) =
        1 := by
  obtain ⟨hE, hF, hK⟩ := (eq_deConciniKacToSmall_iff hC ζ p _).1 rfl
  obtain ⟨h1, h2⟩ := ReducedLusztigFormSanity.generators_pow_eq_zero C k ζ p i hp hodd hd hζ
  refine ⟨Subtype.ext ?_, Subtype.ext ?_, Subtype.ext ?_⟩ <;> rw [map_pow, Subalgebra.coe_pow]
  · rw [hE, h1]; rfl
  · rw [hF, h2]; rfl
  · rw [hK, ReducedLusztigFormSanity.mk_K_pow]; rfl

/-- Property. Where no quantum factorial vanishes, every element of Lusztig's quantum group is a
value of the projection. -/
theorem exists_deConciniKacToSmall_eq (h : ∀ i n, QuantumGroup.qFactorial (ζ ^ C.d i) n ≠ 0)
    (y : C.reducedLusztigQuantumGroup k ζ p) : ∃ x, deConciniKacToSmall hC ζ p x = y := by
  obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (TorusPowRel C k ζ p) y
  have hy : y ∈ C.smallQuantumGroup k ζ :=
    (SmallQuantumGroupSanity.smallQuantumGroup_eq_top C k ζ fun i n => (h i n).isUnit).ge trivial
  obtain ⟨x, hx⟩ := surjective_deConciniKacToSmall hC ζ p ⟨_, y, hy, rfl⟩
  exact ⟨x, congrArg Subtype.val hx⟩

/-- Property. For `sl₂` at a primitive root of unity of odd order `ℓ > 1` the small quantum group is
the quotient by the relations `E ^ ℓ = F ^ ℓ = 0` and `K ^ ℓ = 1`: a homomorphism in whose image
they hold factors through the projection in exactly one way. -/
theorem existsUnique_factor_typeA_one (hC : (typeA 1).IsFiniteType) (ζ : ℂˣ) {ℓ : ℕ} (hℓ : 1 < ℓ)
    (hodd : Odd ℓ) (hζ : IsPrimitiveRoot (ζ : ℂ) ℓ) {A : Type*} [Ring A] [Algebra ℂ A]
    (f : deConciniKacSpecialization ℂ (typeA 1) ζ →ₐ[ℂ] A)
    (hE : f (deConciniKacSpecialization.E ℂ (typeA 1) ζ 0) ^ ℓ = 0)
    (hF : f (deConciniKacSpecialization.F ℂ (typeA 1) ζ 0) ^ ℓ = 0)
    (hK : f (deConciniKacSpecialization.K ℂ (typeA 1) ζ (Finsupp.single 0 1)) ^ ℓ = 1) :
    ∃! g : (typeA 1).reducedSmallQuantumGroup ℂ ζ ℓ →ₐ[ℂ] A,
      g.comp (deConciniKacToSmall hC ζ ℓ) = f := by
  obtain ⟨Φ, ΦE, ΦF, ΦK⟩ := ReducedLusztigFormSanity.typeA1_equiv_smallU ζ ℓ hℓ hodd hζ
  obtain ⟨gE, gF, gK⟩ := (eq_deConciniKacToSmall_iff hC ζ ℓ _).1 rfl
  let v : UqSl2.Gen → A
    | .E => f (deConciniKacSpecialization.E ℂ (typeA 1) ζ 0)
    | .F => f (deConciniKacSpecialization.F ℂ (typeA 1) ζ 0)
    | .K => f (deConciniKacSpecialization.K ℂ (typeA 1) ζ (Finsupp.single 0 1))
    | .Kinv => f (deConciniKacSpecialization.K ℂ (typeA 1) ζ (-Finsupp.single 0 1))
  obtain ⟨hK0, hKK⟩ := deConciniKacSpecialization.K_relations ℂ (typeA 1) ζ
  have hpair : (RootDatum.rootLattice (typeA 1)).pairing 0 (Finsupp.single 0 1) = 2 := by
    simp [RootDatum.rootLattice, show (typeA 1).cartan 0 0 = 2 from (typeA 1).cartan_diag 0,
      show (typeA 1).d 0 = 1 from rfl]
  have hrel : ∀ ⦃x y⦄, UqSl2.Rel ζ x y → FreeAlgebra.lift ℂ v x = FreeAlgebra.lift ℂ v y := by
    intro x y h
    cases h <;> simp only [map_mul, map_smul, map_sub, map_one, FreeAlgebra.lift_ι_apply, v]
    · rw [← map_mul, hKK, add_neg_cancel, hK0, map_one]
    · rw [← map_mul, hKK, neg_add_cancel, hK0, map_one]
    · rw [← map_mul, deConciniKacSpecialization.K_mul_E, hpair, map_smul, map_mul]
      rfl
    · rw [← map_mul, deConciniKacSpecialization.K_mul_F, hpair, map_smul, map_mul]
    · have h := congrArg f (deConciniKacSpecialization.E_mul_F_sub ℂ (typeA 1) ζ 0)
      rw [map_smul, map_sub, map_sub, map_mul, map_mul, show (typeA 1).d 0 = 1 from rfl,
        pow_one] at h
      exact h.symm
  let φ₀ : UqSl2.U ζ →ₐ[ℂ] A := RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ v, hrel⟩
  have hφ₀ x : φ₀ (UqSl2.gen x) = v x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)
  have hsmall : ∀ ⦃x y⦄, UqSl2.SmallRel ζ ℓ x y → φ₀ x = φ₀ y := by
    rintro x y (_ | _ | _) <;> simp [hφ₀, v, hE, hF, hK]
  let φ : UqSl2.SmallU ζ ℓ →ₐ[ℂ] A := RingQuot.liftAlgHom ℂ ⟨φ₀, hsmall⟩
  have hφ x : φ (UqSl2.toSmall ζ ℓ (UqSl2.gen x)) = v x :=
    (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (hφ₀ x)
  have h1 : (φ.comp Φ.symm.toAlgHom).comp (deConciniKacToSmall hC ζ ℓ) = f := by
    refine deConciniKacSpecialization.algHom_ext_generators (fun i => ?_) (fun i => ?_)
      fun i => ?_ <;> obtain rfl : i = 0 := Subsingleton.elim _ _
    · exact (congrArg φ ((AlgEquiv.symm_apply_eq Φ).2 (Subtype.ext ((gE 0).trans ΦE.symm)))).trans
        (hφ .E)
    · exact (congrArg φ ((AlgEquiv.symm_apply_eq Φ).2 (Subtype.ext ((gF 0).trans ΦF.symm)))).trans
        (hφ .F)
    · exact (congrArg φ ((AlgEquiv.symm_apply_eq Φ).2 (Subtype.ext ((gK 0).trans ΦK.symm)))).trans
        (hφ .K)
  refine ⟨_, h1, fun g hg => AlgHom.ext fun y => ?_⟩
  obtain ⟨x, rfl⟩ := surjective_deConciniKacToSmall hC ζ ℓ y
  exact DFunLike.congr_fun (hg.trans h1.symm) x

end Published3.DeConciniKacToSmallSanity

end
