import Canon.QuantumGroup.ReducedLusztigForm.Sanity
import Canon.QuantumGroup.ReducedLusztigHopf

/-!
# Tests for the Hopf algebra structures on the reduced quantum groups

* On the images of the generators the structure maps are the standard ones: `K_i` is group-like
  with `S K_i = K_i⁻¹`, and `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`, `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`.
* The antipode has `S F_i = -K_i F_i`; a divided power has the comultiplication of Lusztig, whose
  last term at the exponent `p` is `E_i^(p) ⊗ 1` as `K_i^p = 1`; with `p = 0` Lusztig's Hopf
  algebra is given back.
* The quotient map and the inclusion of the small quantum group preserve the structure maps.
* In type `A₁` at odd order `ℓ` the small quantum group is the presentation `E^ℓ = F^ℓ = 0`,
  `K^ℓ = 1` of dimension `ℓ³` (`27` at `ℓ = 3`), with the standard structure maps on `E`, `F`, `K`.
* At a primitive cube root of unity in type `A₁` the comultiplication is not cocommutative.
-/

noncomputable section

open Coalgebra TensorProduct

namespace QuantumGroup.CartanDatum.ReducedLusztigHopfSanity

open lusztigQuantumGroup RestrictedWeightSanity
  _root_.QuantumGroup.CartanDatum.ReducedLusztigFormSanity

variable {I : Type*} (C : CartanDatum I) (q : ℂˣ) (p : ℕ)

/-- The quotient map. -/
abbrev quot : C.lusztigQuantumGroup ℂ q →ₐ[ℂ] C.reducedLusztigQuantumGroup ℂ q p :=
  reducedLusztigQuantumGroup.mk C ℂ q p

/-- The counit is `1` on `K_i` and `0` on `E_i`, `F_i`. -/
theorem counit_generators (i : I) :
    counit (R := ℂ) (quot C q p (K C ℂ q i)) = 1 ∧ counit (R := ℂ) (quot C q p (E C ℂ q i 1)) = 0 ∧
      counit (R := ℂ) (quot C q p (F C ℂ q i 1)) = 0 := by
  simp only [reducedLusztigQuantumGroup.counit_mk]
  exact ⟨RestrictedUq.counit_K _ ℂ q _, RestrictedUq.counit_E _ ℂ q i 1,
    RestrictedUq.counit_F _ ℂ q i 1⟩

/-- `Δ K_i = K_i ⊗ K_i`. -/
theorem comul_K (i : I) :
    comul (R := ℂ) (quot C q p (K C ℂ q i)) = quot C q p (K C ℂ q i) ⊗ₜ[ℂ] quot C q p (K C ℂ q i) := by
  rw [reducedLusztigQuantumGroup.comul_mk,
    show comul (R := ℂ) (K C ℂ q i) = K C ℂ q i ⊗ₜ[ℂ] K C ℂ q i from
      RestrictedUq.comul_K _ ℂ q _, Algebra.TensorProduct.map_tmul]

/-- `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`. -/
theorem comul_E (i : I) :
    comul (R := ℂ) (quot C q p (E C ℂ q i 1)) =
      quot C q p (E C ℂ q i 1) ⊗ₜ[ℂ] quot C q p (K C ℂ q i) + 1 ⊗ₜ[ℂ] quot C q p (E C ℂ q i 1) := by
  rw [reducedLusztigQuantumGroup.comul_mk,
    show comul (R := ℂ) (E C ℂ q i 1) = E C ℂ q i 1 ⊗ₜ[ℂ] K C ℂ q i + 1 ⊗ₜ[ℂ] E C ℂ q i 1 from
      RestrictedUq.comul_E_one _ ℂ q i, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one]

/-- `Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
theorem comul_F (i : I) :
    comul (R := ℂ) (quot C q p (F C ℂ q i 1)) =
      quot C q p (F C ℂ q i 1) ⊗ₜ[ℂ] 1 + quot C q p (Kinv C ℂ q i) ⊗ₜ[ℂ] quot C q p (F C ℂ q i 1) := by
  rw [reducedLusztigQuantumGroup.comul_mk,
    show comul (R := ℂ) (F C ℂ q i 1) =
        F C ℂ q i 1 ⊗ₜ[ℂ] 1 + Kinv C ℂ q i ⊗ₜ[ℂ] F C ℂ q i 1 from
      RestrictedUq.comul_F_one _ ℂ q i, map_add, Algebra.TensorProduct.map_tmul,
    Algebra.TensorProduct.map_tmul, map_one]

/-- `S K_i = K_i⁻¹` and `S E_i = -E_i K_i⁻¹`. -/
theorem antipode_generators (i : I) :
    HopfAlgebra.antipode ℂ (quot C q p (K C ℂ q i)) = quot C q p (Kinv C ℂ q i) ∧
      HopfAlgebra.antipode ℂ (quot C q p (E C ℂ q i 1)) = -(quot C q p (E C ℂ q i 1) * quot C q p (Kinv C ℂ q i)) := by
  rw [reducedLusztigQuantumGroup.antipode_mk, reducedLusztigQuantumGroup.antipode_mk]
  constructor
  · exact congrArg (quot C q p) (RestrictedUq.antipode_K _ ℂ q _)
  · rw [show HopfAlgebra.antipode ℂ (E C ℂ q i 1) = -(E C ℂ q i 1 * Kinv C ℂ q i) from
      RestrictedUq.antipode_E_one _ ℂ q i, map_neg, map_mul]

/-- `S F_i = -K_i F_i`. -/
theorem antipode_F (i : I) :
    HopfAlgebra.antipode ℂ (quot C q p (F C ℂ q i 1)) =
      -(quot C q p (K C ℂ q i) * quot C q p (F C ℂ q i 1)) := by
  rw [reducedLusztigQuantumGroup.antipode_mk,
    show HopfAlgebra.antipode ℂ (F C ℂ q i 1) = -(K C ℂ q i * F C ℂ q i 1) from
      RestrictedUq.antipode_F_one _ ℂ q i, map_neg, map_mul]

/-- The comultiplication of a divided power:
`Δ E_i^(n) = ∑ s, q_i^(-s (n - s)) E_i^(s) ⊗ K_i^s E_i^(n - s)`. -/
theorem comul_E_dividedPower (i : I) (n : ℕ) :
    comul (R := ℂ) (quot C q p (E C ℂ q i n)) =
      ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : ℂˣ) : ℂ) ^ (s * (n - s))) •
        (quot C q p (E C ℂ q i s) ⊗ₜ[ℂ]
          (quot C q p (K C ℂ q i) ^ s * quot C q p (E C ℂ q i (n - s)))) := by
  rw [reducedLusztigQuantumGroup.comul_mk,
    show comul (R := ℂ) (E C ℂ q i n) =
        ∑ s ∈ Finset.range (n + 1), ((((q ^ C.d i)⁻¹ : ℂˣ) : ℂ) ^ (s * (n - s))) •
          (E C ℂ q i s ⊗ₜ[ℂ] (K C ℂ q i ^ s * E C ℂ q i (n - s))) from
      RestrictedUq.comul_E _ ℂ q i n, map_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, Algebra.TensorProduct.map_tmul, map_mul, map_pow]

/-- At the exponent of the quotient the last term of `Δ E_i^(p)` is `E_i^(p) ⊗ 1`: the relation
`K_i^p = 1` is seen by the comultiplication. -/
theorem comul_E_dividedPower_exponent (i : I) :
    comul (R := ℂ) (quot C q p (E C ℂ q i p)) =
      (∑ s ∈ Finset.range p, ((((q ^ C.d i)⁻¹ : ℂˣ) : ℂ) ^ (s * (p - s))) •
        (quot C q p (E C ℂ q i s) ⊗ₜ[ℂ]
          (quot C q p (K C ℂ q i) ^ s * quot C q p (E C ℂ q i (p - s))))) +
        quot C q p (E C ℂ q i p) ⊗ₜ[ℂ] 1 := by
  rw [comul_E_dividedPower, Finset.sum_range_succ, Nat.sub_self, mul_zero, pow_zero, one_smul]
  congr 2
  rw [show quot C q p (K C ℂ q i) ^ p = 1 from mk_K_pow C ℂ q p i, one_mul,
    show E C ℂ q i 0 = 1 from RestrictedUq.E_zero _ ℂ q i, map_one]

/-- With exponent `0` the quotient map is an isomorphism of Hopf algebras: Lusztig's quantum group
is given back. -/
theorem mk_zero_structure :
    Function.Bijective (quot C q 0) ∧ ∀ x : C.lusztigQuantumGroup ℂ q,
      counit (R := ℂ) (quot C q 0 x) = counit (R := ℂ) x ∧
        comul (R := ℂ) (quot C q 0 x) =
          Algebra.TensorProduct.map (quot C q 0) (quot C q 0) (comul (R := ℂ) x) ∧
        HopfAlgebra.antipode ℂ (quot C q 0 x) = quot C q 0 (HopfAlgebra.antipode ℂ x) :=
  ⟨(_root_.QuantumGroup.ReducedLusztigFormSanity.mk_zero_bijective C q).1, fun x => ⟨reducedLusztigQuantumGroup.counit_mk C q 0 x,
    reducedLusztigQuantumGroup.comul_mk C q 0 x,
    reducedLusztigQuantumGroup.antipode_mk C q 0 x⟩⟩

/-- On the small quantum group `val ⊗ val` is the inclusion of tensor squares. -/
theorem map_val_eq_tensorVal
    (t : C.reducedSmallQuantumGroup ℂ q p ⊗[ℂ] C.reducedSmallQuantumGroup ℂ q p) :
    Algebra.TensorProduct.map (C.reducedSmallQuantumGroup ℂ q p).val
        (C.reducedSmallQuantumGroup ℂ q p).val t =
      (C.reducedSmallQuantumGroup ℂ q p).tensorVal (K := ℂ) t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul a b => rfl
  | add a b ha hb => simp [map_add, ha, hb]

/-- The inclusion of the small quantum group preserves counit, comultiplication and antipode. -/
theorem small_structure (x : C.reducedSmallQuantumGroup ℂ q p) :
    counit (R := ℂ) x = counit (R := ℂ) (x : C.reducedLusztigQuantumGroup ℂ q p) ∧
      Algebra.TensorProduct.map (C.reducedSmallQuantumGroup ℂ q p).val
          (C.reducedSmallQuantumGroup ℂ q p).val (comul (R := ℂ) x) =
        comul (R := ℂ) (x : C.reducedLusztigQuantumGroup ℂ q p) ∧
      ((HopfAlgebra.antipode ℂ x : C.reducedSmallQuantumGroup ℂ q p) :
          C.reducedLusztigQuantumGroup ℂ q p) =
        HopfAlgebra.antipode ℂ (x : C.reducedLusztigQuantumGroup ℂ q p) := by
  have : IsFractionRing ℂ ℂ := IsFractionRing.idem ℂ ℂ
  exact ⟨Subalgebra.algebraMap_counitOfFractionRing (K := ℂ) _ _ x,
    (map_val_eq_tensorVal C q p _).trans (Subalgebra.tensorVal_comulOfFractionRing (K := ℂ) _ _ x), rfl⟩

/-- In the small quantum group `K_i` is group-like. -/
theorem small_isGroupLikeElem_K (i : I) :
    IsGroupLikeElem ℂ (⟨quot C q p (K C ℂ q i), _root_.QuantumGroup.ReducedLusztigFormSanity.mk_K_mem C ℂ q p i⟩ :
      C.reducedSmallQuantumGroup ℂ q p) := by
  have : IsFractionRing ℂ ℂ := IsFractionRing.idem ℂ ℂ
  obtain ⟨h₁, h₂, -⟩ := small_structure C q p
    ⟨quot C q p (K C ℂ q i), _root_.QuantumGroup.ReducedLusztigFormSanity.mk_K_mem C ℂ q p i⟩
  refine ⟨h₁.trans (counit_generators C q p i).1, ?_⟩
  refine Subalgebra.tensorVal_injective (K := ℂ) _ ?_
  exact (map_val_eq_tensorVal C q p _).symm.trans (h₂.trans (comul_K C q p i))

/-- At a primitive cube root of unity in type `A₁` the small quantum group has
`Δ E = E ⊗ K + 1 ⊗ E`. -/
theorem small_comul_E_cube_root (ζ : ℂˣ) (_hζ : IsPrimitiveRoot (ζ : ℂ) 3)
    (x : (typeA 1).reducedSmallQuantumGroup ℂ ζ 3)
    (hx : (x : (typeA 1).reducedLusztigQuantumGroup ℂ ζ 3) =
      reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (E (typeA 1) ℂ ζ 0 1)) :
    Algebra.TensorProduct.map ((typeA 1).reducedSmallQuantumGroup ℂ ζ 3).val
        ((typeA 1).reducedSmallQuantumGroup ℂ ζ 3).val (comul (R := ℂ) x) =
      reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (E (typeA 1) ℂ ζ 0 1) ⊗ₜ[ℂ]
          reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (K (typeA 1) ℂ ζ 0) +
        1 ⊗ₜ[ℂ] reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (E (typeA 1) ℂ ζ 0 1) := by
  rw [(small_structure (typeA 1) ζ 3 x).2.1, hx]
  exact comul_E (typeA 1) ζ 3 0

/-- At a primitive cube root of unity in type `A₁` the quotient is not cocommutative. -/
theorem not_isCocomm (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) 3) :
    TensorProduct.comm ℂ _ _
        (comul (R := ℂ) (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (E (typeA 1) ℂ ζ 0 1))) ≠
      comul (R := ℂ) (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (E (typeA 1) ℂ ζ 0 1)) := by
  have hζ' : IsPrimitiveRoot ζ 3 := IsPrimitiveRoot.coe_units_iff.1 hζ
  obtain ⟨g, hg⟩ := exists_weyl_factor 3 ζ hζ'.pow_eq_one 1
  have hgmk : ∀ x, g (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 x) = weylEnd ℂ ζ 1 x :=
    fun x => congrArg (· x) hg
  let ent : Fin 2 → Fin 2 → (typeA 1).reducedLusztigQuantumGroup ℂ ζ 3 →ₗ[ℂ] ℂ := fun a b =>
    LinearMap.proj a ∘ₗ LinearMap.applyₗ (Pi.single b 1) ∘ₗ g.toLinearMap
  have hK : ∀ a b, ent a b (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (K (typeA 1) ℂ ζ 0)) =
      ((ζ ^ ((1 : ℤ) - 2 * ((a : ℕ) : ℤ)) : ℂˣ) : ℂ) * (Pi.single b 1 : Fin 2 → ℂ) a := by
    intro a b
    show g (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (K (typeA 1) ℂ ζ 0)) (Pi.single b 1) a = _
    rw [hgmk]
    change weylEnd ℂ ζ 1 (RestrictedUq.K (RootDatum.rootLattice (typeA 1)) ℂ ζ
      ((RootDatum.rootLattice (typeA 1)).root 0)) _ a = _
    rw [weylEnd_K_root]
    simp
  have hE : ∀ a b, ent a b (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3
      (E (typeA 1) ℂ ζ 0 1)) = if a = 0 ∧ b = 1 then 1 else 0 := by
    intro a b
    show g (reducedLusztigQuantumGroup.mk (typeA 1) ℂ ζ 3 (E (typeA 1) ℂ ζ 0 1)) (Pi.single b 1) a = _
    rw [hgmk]
    change weylEnd ℂ ζ 1 (RestrictedUq.E (RootDatum.rootLattice (typeA 1)) ℂ ζ 0 1) _ a = _
    rw [weylEnd_apply, RestrictedUq.weylRep_E]
    fin_cases a <;> fin_cases b <;>
      simp [Sl2Weyl.EDiv_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have h1 : ∀ a b, ent a b 1 = (Pi.single b 1 : Fin 2 → ℂ) a := fun a b => by simp [ent]
  intro h
  have h' := congrArg (LinearMap.mul' ℂ ℂ ∘ₗ TensorProduct.map (ent 0 1) (ent 0 0)) h
  rw [comul_E, map_add] at h'
  simp [hK, hE, h1] at h'
  exact hζ'.ne_one (by norm_num) (Units.ext h'.symm)

/-- In type `A₁` at odd order `ℓ > 1` the small quantum group is the algebra with `E^ℓ = F^ℓ = 0`,
`K^ℓ = 1`, of dimension `ℓ³`, and the structure maps of its generators are
`Δ E = E ⊗ K + 1 ⊗ E`, `Δ F = F ⊗ 1 + K⁻¹ ⊗ F`, `Δ K = K ⊗ K`, `ε E = ε F = 0`, `ε K = 1`,
`S E = -E K⁻¹`, `S F = -K F`, `S K = K⁻¹`. -/
theorem typeA1_presentation_structure (ζ : ℂˣ) (ℓ : ℕ) (hℓ : 1 < ℓ) (hodd : Odd ℓ)
    (hζ : IsPrimitiveRoot (ζ : ℂ) ℓ) :
    let u := (typeA 1).reducedSmallQuantumGroup ℂ ζ ℓ
    let m := quot (typeA 1) ζ ℓ
    let e := m (E (typeA 1) ℂ ζ 0 1)
    let f := m (F (typeA 1) ℂ ζ 0 1)
    let k := m (K (typeA 1) ℂ ζ 0)
    let k' := m (Kinv (typeA 1) ℂ ζ 0)
    Module.finrank ℂ u = ℓ ^ 3 ∧ ∃ Φ : UqSl2.SmallU ζ ℓ ≃ₐ[ℂ] u,
      let x := Φ (UqSl2.toSmall ζ ℓ (UqSl2.gen .E))
      let y := Φ (UqSl2.toSmall ζ ℓ (UqSl2.gen .F))
      let z := Φ (UqSl2.toSmall ζ ℓ (UqSl2.gen .K))
      let Δ := fun w : u => Algebra.TensorProduct.map u.val u.val (comul (R := ℂ) w)
      let S := fun w : u => ((HopfAlgebra.antipode ℂ w : u) :
        (typeA 1).reducedLusztigQuantumGroup ℂ ζ ℓ)
      ((x : (typeA 1).reducedLusztigQuantumGroup ℂ ζ ℓ) = e ∧
        (y : (typeA 1).reducedLusztigQuantumGroup ℂ ζ ℓ) = f ∧
        (z : (typeA 1).reducedLusztigQuantumGroup ℂ ζ ℓ) = k) ∧
      (counit (R := ℂ) x = 0 ∧ counit (R := ℂ) y = 0 ∧ counit (R := ℂ) z = 1) ∧
      (Δ x = e ⊗ₜ[ℂ] k + 1 ⊗ₜ[ℂ] e ∧ Δ y = f ⊗ₜ[ℂ] 1 + k' ⊗ₜ[ℂ] f ∧ Δ z = k ⊗ₜ[ℂ] k) ∧
      (S x = -(e * k') ∧ S y = -(k * f) ∧ S z = k') := by
  intro u m e f k k'
  refine ⟨_root_.QuantumGroup.ReducedLusztigFormSanity.typeA1_finrank ζ ℓ hℓ hodd hζ, ?_⟩
  obtain ⟨Φ, hx, hy, hz⟩ :=
    _root_.QuantumGroup.ReducedLusztigFormSanity.typeA1_equiv_smallU ζ ℓ hℓ hodd hζ
  refine ⟨Φ, ?_⟩
  intro x y z Δ S
  obtain ⟨hεK, hεE, hεF⟩ := counit_generators (typeA 1) ζ ℓ 0
  obtain ⟨hx₁, hx₂, hx₃⟩ := small_structure (typeA 1) ζ ℓ x
  obtain ⟨hy₁, hy₂, hy₃⟩ := small_structure (typeA 1) ζ ℓ y
  obtain ⟨hz₁, hz₂, hz₃⟩ := small_structure (typeA 1) ζ ℓ z
  refine ⟨⟨hx, hy, hz⟩, ⟨hx₁.trans ?_, hy₁.trans ?_, hz₁.trans ?_⟩,
    ⟨hx₂.trans ?_, hy₂.trans ?_, hz₂.trans ?_⟩, hx₃.trans ?_, hy₃.trans ?_, hz₃.trans ?_⟩
  · rw [hx]; exact hεE
  · rw [hy]; exact hεF
  · rw [hz]; exact hεK
  · rw [hx]; exact comul_E (typeA 1) ζ ℓ 0
  · rw [hy]; exact comul_F (typeA 1) ζ ℓ 0
  · rw [hz]; exact comul_K (typeA 1) ζ ℓ 0
  · rw [hx]; exact (antipode_generators (typeA 1) ζ ℓ 0).2
  · rw [hy]; exact antipode_F (typeA 1) ζ ℓ 0
  · rw [hz]; exact (antipode_generators (typeA 1) ζ ℓ 0).1

/-- At a cube root of unity the small quantum group of `𝔰𝔩₂` has dimension `27`. -/
theorem finrank_cube_root (ζ : ℂˣ) (hζ : IsPrimitiveRoot (ζ : ℂ) 3) :
    Module.finrank ℂ ((typeA 1).reducedSmallQuantumGroup ℂ ζ 3) = 27 :=
  _root_.QuantumGroup.ReducedLusztigFormSanity.typeA1_finrank ζ 3 (by norm_num) (by decide) hζ

end QuantumGroup.CartanDatum.ReducedLusztigHopfSanity

end
