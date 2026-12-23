import Canon.RingTheory.HopfAlgebra.Representation.Rigid
import Mathlib.Data.Int.Order.Units
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open CategoryTheory MonoidalCategory
open scoped TensorProduct

universe u

namespace HopfAlgebra.RigidSanity

/-- `ℚ[ℤˣ]`, the group algebra over `ℚ` of the cyclic group `ℤˣ = {±1}` of order two. -/
abbrev Q2 := MonoidAlgebra ℚ ℤˣ

/-- The sign character `±1 ↦ ±1` of `ℤˣ`, in `End ℚ ℚ`. -/
noncomputable def signHom : ℤˣ →* Module.End ℚ ℚ :=
  (algebraMap ℚ (Module.End ℚ ℚ) : ℚ →+* Module.End ℚ ℚ).toMonoidHom.comp
    ((Units.coeHom ℚ).comp (Units.map (Int.castRingHom ℚ).toMonoidHom))

/-- The sign representation of `ℚ[ℤˣ]` on `ℚ`. -/
noncomputable abbrev sign : FDRep ℚ Q2 where
  carrier := ℚ
  ρ := MonoidAlgebra.lift ℚ (Module.End ℚ ℚ) ℤˣ signHom

/-- `φ ↦ φ 1`, the identification of the carrier `ℚ* ` of `signᘁ` with `ℚ`. -/
noncomputable def dualSignEquiv : (signᘁ : FDRep ℚ Q2) ≃ₗ[ℚ] sign :=
  LinearMap.ringLmapEquivSelf ℚ ℚ ℚ

/-- Contracting the coevaluation of a vector space against `y` gives back `y`. -/
theorem rid_lTensor_eval_coevaluation (V : Type u) [AddCommGroup V] [Module ℚ V]
    [FiniteDimensional ℚ V] (y : V) : TensorProduct.rid ℚ V
      (LinearMap.lTensor V (Module.Dual.eval ℚ V y) (coevaluation ℚ V 1)) = y := by
  simpa [coevaluation_apply_one, map_sum] using (Module.Basis.ofVectorSpace ℚ V).sum_repr y

/-- `g` acts on `sign` by the scalar `g = ±1`. -/
theorem sign_ρ_of (g : ℤˣ) (x : ℚ) : sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) x = ((g : ℤ) : ℚ) * x := by
  have h : sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) = signHom g := MonoidAlgebra.lift_of signHom g
  rw [h]
  simp [signHom]

/-- The antipode of `ℚ[ℤˣ]` inverts the basis elements. -/
theorem antipode_of (g : ℤˣ) :
    antipode ℚ (MonoidAlgebra.of ℚ ℤˣ g) = MonoidAlgebra.of ℚ ℤˣ g⁻¹ := by
  rw [MonoidAlgebra.of_apply, MonoidAlgebra.antipode_single, antipode_one,
    ← MonoidAlgebra.of_apply]

/-- A grouplike element acts on a trivial representation by `1`. -/
theorem trivial_ρ_of (g : ℤˣ) :
    (FDRep.trivial ℚ : FDRep ℚ Q2).ρ (MonoidAlgebra.of ℚ ℤˣ g) = 1 := by
  show Algebra.ofId ℚ (Module.End ℚ ℚ) (Bialgebra.counitAlgHom ℚ Q2 _) = 1
  rw [Bialgebra.counitAlgHom_apply,
    (MonoidAlgebra.isGroupLikeElem_of (R := ℚ) (A := ℚ) g).counit_eq_one, map_one]

/-- The sign representation is not isomorphic to the unit (`-1` acts by `-1`, not by `1`). -/
theorem not_nonempty_sign_iso_unit : ¬ Nonempty (sign ≅ 𝟙_ (FDRep ℚ Q2)) := by
  rintro ⟨e⟩
  have hc := LinearMap.congr_fun (e.hom.comm (MonoidAlgebra.of ℚ ℤˣ (-1))) 1
  have h1 := LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap e.hom_inv_id) (1 : ℚ)
  change e.hom.toLinearMap (sign.ρ _ 1) = (FDRep.trivial ℚ : FDRep ℚ Q2).ρ _ _ at hc
  change e.inv.toLinearMap (e.hom.toLinearMap 1) = 1 at h1
  rw [sign_ρ_of, trivial_ρ_of, Module.End.one_apply,
    show (((-1 : ℤˣ) : ℤ) : ℚ) * 1 = (-1 : ℚ) • (1 : ℚ) by norm_num, map_smul] at hc
  obtain ⟨y, hy⟩ : ∃ y : ℚ, e.hom.toLinearMap 1 = y := ⟨_, rfl⟩
  rw [hy] at hc h1
  have hy0 : y = 0 := by
    have h2 : (-1 : ℚ) * y = y := hc
    linarith
  rw [hy0] at h1
  exact zero_ne_one ((map_zero e.inv.toLinearMap).symm.trans h1)

/-- Test (node): `ε_ X Xᘁ (φ ⊗ x) = φ x`, for every `X` over every Hopf algebra. -/
theorem evaluation_tmul {k : Type u} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    (X : FDRep k U) (φ : Module.Dual k X) (x : X) : (ε_ X Xᘁ).toLinearMap (φ ⊗ₜ[k] x) = φ x :=
  rfl

/-- Test, concrete: on `sign`, `ε_ (2 · id ⊗ 3) = 6`. -/
theorem evaluation_sign : (ε_ sign signᘁ).toLinearMap
    (((2 : ℚ) • (LinearMap.id : Module.Dual ℚ ℚ)) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) := by
  change ((2 : ℚ) • (LinearMap.id : Module.Dual ℚ ℚ)) (3 : ℚ) = 6
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-- Test (basis-free coevaluation): contracting `η_ X Xᘁ 1` against `y` gives `y`. -/
theorem coevaluation_contract {U : Type*} [Ring U] [HopfAlgebra ℚ U] (X : FDRep ℚ U) (y : X) :
    TensorProduct.rid ℚ X (LinearMap.lTensor X (Module.Dual.eval ℚ X y)
      ((η_ X Xᘁ).toLinearMap (1 : ℚ))) = y :=
  rid_lTensor_eval_coevaluation X y

/-- Test, concrete: on `sign`, contracting `η_ 1` against `5` gives `5`. -/
theorem coevaluation_sign : TensorProduct.rid ℚ ℚ (LinearMap.lTensor ℚ
    (Module.Dual.eval ℚ ℚ (5 : ℚ)) ((η_ sign signᘁ).toLinearMap (1 : ℚ))) = (5 : ℚ) :=
  rid_lTensor_eval_coevaluation ℚ 5

/-- Test, written out (the trivial representation `ℚ` of `ℚ`): the pairing's `ε_ (id ⊗ 1)` is
`1`, not `-1`; catches a pairing transported along `-𝟙 X`.
Catalogue: qt-con-right-duals-of-finite-dimensional-modules-over-a-hopf-algebra. -/
theorem evaluation_trivial_id_one :
    (ε_ (FDRep.trivial ℚ : FDRep ℚ ℚ) (FDRep.trivial ℚ : FDRep ℚ ℚ)ᘁ).toLinearMap
      ((LinearMap.id : Module.Dual ℚ ℚ) ⊗ₜ[ℚ] (1 : ℚ)) = (1 : ℚ) :=
  rfl

/-- Agreement: the right dual is `X.dual` itself, not an isomorphic copy. -/
theorem rightDual_eq {k : Type u} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]
    (X : FDRep k U) : Xᘁ = X.dual :=
  rfl

/-- Characterisation (all `U`): the mate `fᘁ` is the transpose `f.dualMap`. -/
theorem rightAdjointMate_toLinearMap {k : Type u} {U : Type*} [Field k] [Ring U]
    [HopfAlgebra k U] {X Y : FDRep k U} (f : X ⟶ Y) :
    (fᘁ).toLinearMap = f.toLinearMap.dualMap := by
  refine LinearMap.ext fun φ => LinearMap.ext fun y => ?_
  exact LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap (rightAdjointMate_comp_evaluation f))
    (φ ⊗ₜ[k] y)

/-- Test, concrete: the mate of `2 · id_sign` sends `φ` to `2 φ`. -/
theorem rightAdjointMate_two_smul_sign (φ : Module.Dual ℚ ℚ) :
    ((2 : ℚ) • 𝟙 sign)ᘁ.toLinearMap φ = (2 : ℚ) • φ := by
  rw [rightAdjointMate_toLinearMap]
  exact LinearMap.ext fun x => by
    change φ ((2 : ℚ) • x) = (2 : ℚ) • φ x
    rw [map_smul]

/-- `φ ↦ φ 1` intertwines `signᘁ` and `sign`: `g` acts on `signᘁ` by `g⁻¹ = g`. -/
theorem dualSign_comm (a : Q2) : dualSignEquiv.toLinearMap ∘ₗ (signᘁ : FDRep ℚ Q2).ρ a =
    sign.ρ a ∘ₗ dualSignEquiv.toLinearMap := by
  induction a using MonoidAlgebra.induction_on with
  | of g =>
    refine LinearMap.ext fun φ => ?_
    let ψ : Module.Dual ℚ ℚ := φ
    change ψ (sign.ρ (antipode ℚ (MonoidAlgebra.of ℚ ℤˣ g)) 1) =
      sign.ρ (MonoidAlgebra.of ℚ ℤˣ g) (ψ 1)
    rw [antipode_of, sign_ρ_of, sign_ρ_of, Int.units_inv_eq_self, mul_one,
      ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  | add x y hx hy => rw [map_add, LinearMap.comp_add, hx, hy, map_add, LinearMap.add_comp]
  | smul r x hx => rw [map_smul, LinearMap.comp_smul, hx, map_smul, LinearMap.smul_comp]

/-- Test (separating, node): the dual of the sign representation is the sign representation. -/
theorem nonempty_rightDual_sign_iso : Nonempty ((signᘁ : FDRep ℚ Q2) ≅ sign) :=
  ⟨FDRep.isoMk dualSignEquiv dualSign_comm⟩

/-- Test (separating, node): the dual of the sign representation is not the unit. -/
theorem not_nonempty_rightDual_sign_iso_unit :
    ¬ Nonempty ((signᘁ : FDRep ℚ Q2) ≅ 𝟙_ (FDRep ℚ Q2)) := fun ⟨i⟩ =>
  not_nonempty_sign_iso_unit ⟨(FDRep.isoMk dualSignEquiv dualSign_comm).symm ≪≫ i⟩

section Named

variable {k : Type u} {U : Type*} [Field k] [Ring U] [HopfAlgebra k U]

/-- The evaluation on pure tensors: `ev_X (f ⊗ x) = f x`, for every finite-dimensional module
over every Hopf algebra. -/
theorem evaluation_apply_tmul (X : FDRep k U) (f : Module.Dual k X) (x : X) :
    (FDRep.evaluation X).toLinearMap (f ⊗ₜ[k] x) = f x :=
  rfl

/-- An element `t` of `V ⊗ V*` whose contraction against every vector `y` is `y` is the image
of `1` under the coevaluation of vector spaces. -/
theorem eq_coevaluation_of_contract (V : Type u) [AddCommGroup V] [Module k V]
    [FiniteDimensional k V] (t : V ⊗[k] Module.Dual k V)
    (h : ∀ y : V, TensorProduct.rid k V (LinearMap.lTensor V (Module.Dual.eval k V y) t) = y) :
    t = coevaluation k V 1 := by
  let Φ : V ⊗[k] Module.Dual k V →ₗ[k] Module.End k V :=
    dualTensorHom k V V ∘ₗ (TensorProduct.comm k V (Module.Dual k V)).toLinearMap
  have hΦ : Function.Injective Φ :=
    (dualTensorHom_bijective (R := k) (M := V) (N := V)).injective.comp
      (TensorProduct.comm k V (Module.Dual k V)).injective
  have key (s : V ⊗[k] Module.Dual k V) (y : V) :
      Φ s y = TensorProduct.rid k V (LinearMap.lTensor V (Module.Dual.eval k V y) s) := by
    induction s using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [map_add, LinearMap.add_apply, ha, hb]
    | tmul x f => simp [Φ, dualTensorHom_apply]
  refine hΦ (LinearMap.ext fun y => ?_)
  rw [key, key, h]
  simpa [coevaluation_apply_one, map_sum] using
    ((Module.Basis.ofVectorSpace k V).sum_repr y).symm

/-- The coevaluation in an arbitrary basis `(xᵢ)` of `X`, with dual basis `(xⁱ)`:
`coev_X 1 = Σ xᵢ ⊗ xⁱ`. -/
theorem coevaluation_apply_one (X : FDRep k U) {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k X) :
    (FDRep.coevaluation X).toLinearMap (1 : k) = ∑ i, b i ⊗ₜ[k] b.coord i := by
  refine (eq_coevaluation_of_contract (k := k) X.carrier
    (∑ i, b i ⊗ₜ[k] b.coord i) fun y => ?_).symm
  simp [map_sum, b.sum_repr y]

/-- The unit and counit of the duality between `X` and its right dual `Xᘁ` in Mathlib's sense
are the coevaluation and the evaluation, and `Xᘁ` is the dual module. -/
theorem rightDual_unit_counit (X : FDRep k U) :
    Xᘁ = X.dual ∧ HEq (η_ X Xᘁ) (FDRep.coevaluation X) ∧ HEq (ε_ X Xᘁ) (FDRep.evaluation X) :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- First zigzag identity: `(coev ⊗ id_X)` followed by `(id_X ⊗ ev)` is the identity of `X`,
up to the unit constraints. -/
theorem coevaluation_whiskerRight_comp_evaluation (X : FDRep k U) :
    FDRep.coevaluation X ▷ X ≫ (α_ X X.dual X).hom ≫ X ◁ FDRep.evaluation X =
      (λ_ X).hom ≫ (ρ_ X).inv :=
  ExactPairing.evaluation_coevaluation X X.dual

/-- Second zigzag identity: `(id_{X*} ⊗ coev)` followed by `(ev ⊗ id_{X*})` is the identity of
`X*`, up to the unit constraints. -/
theorem whiskerLeft_coevaluation_comp_evaluation (X : FDRep k U) :
    X.dual ◁ FDRep.coevaluation X ≫ (α_ X.dual X X.dual).inv ≫ FDRep.evaluation X ▷ X.dual =
      (ρ_ X.dual).hom ≫ (λ_ X.dual).inv :=
  ExactPairing.coevaluation_evaluation X X.dual

/-- The coevaluation is the only morphism `c : 𝟙 ⟶ X ⊗ X*` of modules that satisfies the
first zigzag identity with the evaluation. -/
theorem eq_coevaluation_of_zigzag (X : FDRep k U) (c : 𝟙_ (FDRep k U) ⟶ X ⊗ X.dual)
    (h : c ▷ X ≫ (α_ X X.dual X).hom ≫ X ◁ FDRep.evaluation X = (λ_ X).hom ≫ (ρ_ X).inv) :
    c = FDRep.coevaluation X := by
  refine FDRep.Hom.ext (LinearMap.ext_ring ?_)
  refine eq_coevaluation_of_contract (k := k) X.carrier _ fun y => ?_
  have h' := LinearMap.congr_fun (congrArg FDRep.Hom.toLinearMap h) ((1 : k) ⊗ₜ[k] y)
  have key (t : X.carrier ⊗[k] Module.Dual k X.carrier) :
      LinearMap.lTensor X.carrier (contractLeft k X.carrier)
        (TensorProduct.assoc k X.carrier (Module.Dual k X.carrier) X.carrier (t ⊗ₜ[k] y)) =
      LinearMap.lTensor X.carrier (Module.Dual.eval k X.carrier y) t := by
    induction t using TensorProduct.induction_on with
    | zero => simp
    | add a b ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
    | tmul x f => simp
  have h'' : LinearMap.lTensor X.carrier (Module.Dual.eval k X.carrier y)
      (c.toLinearMap (1 : k)) =
      (TensorProduct.rid k X.carrier).symm (TensorProduct.lid k X.carrier ((1 : k) ⊗ₜ[k] y)) :=
    (key _).symm.trans h'
  exact (congrArg (TensorProduct.rid k X.carrier) h'').trans (by simp)

end Named

/-- The two-dimensional module `sign ⊕ ℚ` over `ℚ[ℤˣ]`: the element `-1` of the group acts on
`ℚ × ℚ` by `(x, y) ↦ (-x, y)`. -/
noncomputable abbrev signPlusUnit : FDRep ℚ Q2 :=
  sign.prod (FDRep.trivial ℚ)

/-- A value of the evaluation on a two-dimensional module: the functional `2 x + 3 y` on
`sign ⊕ ℚ`, evaluated at the vector `(5, 7)`, gives `31`. -/
theorem evaluation_signPlusUnit :
    (FDRep.evaluation signPlusUnit).toLinearMap
      (((2 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (3 : ℚ) • LinearMap.snd ℚ ℚ ℚ) ⊗ₜ[ℚ] ((5, 7) : ℚ × ℚ)) =
      (31 : ℚ) := by
  change ((2 : ℚ) • LinearMap.fst ℚ ℚ ℚ + (3 : ℚ) • LinearMap.snd ℚ ℚ ℚ) ((5, 7) : ℚ × ℚ) = 31
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.fst_apply,
    LinearMap.snd_apply, smul_eq_mul]
  norm_num

/-- The value of the coevaluation on a two-dimensional module: on `sign ⊕ ℚ` it sends `1` to
`(1, 0) ⊗ x + (0, 1) ⊗ y`, the sum over the standard basis and its dual basis, the two
coordinate functionals. -/
theorem coevaluation_signPlusUnit :
    (FDRep.coevaluation signPlusUnit).toLinearMap (1 : ℚ) =
      ((1, 0) : ℚ × ℚ) ⊗ₜ[ℚ] LinearMap.fst ℚ ℚ ℚ + ((0, 1) : ℚ × ℚ) ⊗ₜ[ℚ] LinearMap.snd ℚ ℚ ℚ := by
  refine (eq_coevaluation_of_contract (k := ℚ) (ℚ × ℚ) _ fun y => ?_).symm
  ext <;> simp

/-- A multiple of the coevaluation is a morphism of modules `𝟙 ⟶ X ⊗ X*` that fails the zigzag
identity: twice the coevaluation of the sign representation does not satisfy it with the
evaluation. -/
theorem not_zigzag_two_smul_coevaluation_sign :
    ¬ ((2 : ℚ) • FDRep.coevaluation sign) ▷ sign ≫ (α_ sign sign.dual sign).hom ≫
      sign ◁ FDRep.evaluation sign = (λ_ sign).hom ≫ (ρ_ sign).inv := by
  intro h
  have h1 := congrArg (fun c => TensorProduct.rid ℚ ℚ (LinearMap.lTensor ℚ
    (Module.Dual.eval ℚ ℚ (1 : ℚ)) (FDRep.Hom.toLinearMap c (1 : ℚ))))
    (eq_coevaluation_of_zigzag sign _ h)
  have h2 : TensorProduct.rid ℚ ℚ (LinearMap.lTensor ℚ (Module.Dual.eval ℚ ℚ (1 : ℚ))
      (coevaluation ℚ ℚ (1 : ℚ))) = 1 := rid_lTensor_eval_coevaluation ℚ 1
  change TensorProduct.rid ℚ ℚ (LinearMap.lTensor ℚ (Module.Dual.eval ℚ ℚ (1 : ℚ))
    ((2 : ℚ) • coevaluation ℚ ℚ (1 : ℚ))) = TensorProduct.rid ℚ ℚ (LinearMap.lTensor ℚ
      (Module.Dual.eval ℚ ℚ (1 : ℚ)) (coevaluation ℚ ℚ (1 : ℚ))) at h1
  rw [map_smul, map_smul, h2] at h1
  norm_num at h1

/-- A value of the evaluation (the module `ℚ` over the Hopf algebra `ℚ`): the functional
`x ↦ 2 x` evaluated at `3` gives `6`. -/
theorem evaluation_trivial_two_three :
    (FDRep.evaluation (FDRep.trivial ℚ : FDRep ℚ ℚ)).toLinearMap
      (((2 : ℚ) • (LinearMap.id : Module.Dual ℚ ℚ)) ⊗ₜ[ℚ] (3 : ℚ)) = (6 : ℚ) := by
  change ((2 : ℚ) • (LinearMap.id : Module.Dual ℚ ℚ)) (3 : ℚ) = 6
  rw [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
  norm_num

/-- A value of the coevaluation (the module `ℚ` over the Hopf algebra `ℚ`): contracting the
image of `1` against the vector `5` gives `5` back. -/
theorem coevaluation_trivial_contract_five :
    TensorProduct.rid ℚ ℚ (LinearMap.lTensor ℚ (Module.Dual.eval ℚ ℚ (5 : ℚ))
      ((FDRep.coevaluation (FDRep.trivial ℚ : FDRep ℚ ℚ)).toLinearMap (1 : ℚ))) = (5 : ℚ) :=
  rid_lTensor_eval_coevaluation ℚ 5

end HopfAlgebra.RigidSanity

