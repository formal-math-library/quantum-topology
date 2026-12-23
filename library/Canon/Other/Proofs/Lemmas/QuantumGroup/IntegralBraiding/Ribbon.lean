import Canon.Other.Proofs.Category.DualClosed
import Canon.Other.Proofs.Lemmas.Category.Pivotal.Balancing
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralBraiding.ExtremeWeights
import Canon.Other.Proofs.Lemmas.QuantumGroup.IntegralBraiding.WeightPivotal
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.BraidingTriangular
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.CentralShift
import Canon.Other.Proofs.Lemmas.QuantumGroup.Reductive.IntegralColour
import Canon.Other.Proofs.QuantumGroup.PivotalElement

/-!
# The ribbon structure of a standard braiding of integral representations

The pivotal structure of `K_{2ρ}` and the Drinfeld morphism give a balancing, which is
`q^(B(μ, μ + 2ρ))` on highest weight vectors. A highest weight and the negative of a lowest one
have the same exponent, by the bounds on weights in both representations, so the balancing
commutes with duality and is a twist.

## Main definitions

* `Canon.RepQFd.twoRhoCharacter`: the values of `K_{2ρ}`.
* `Canon.RepQFd.standardTwist`: the balancing.

## Main results

* `Canon.RepQFd.standardTwist_highest`
* `Canon.RepQFd.nonempty_ribbonCategory`
-/

open scoped TensorProduct LaurentPolynomial
open CategoryTheory MonoidalCategory ExactPairing

noncomputable section

namespace Canon

universe v w

variable {I : Type w} {D : CartanDatum I} {X : Type v} [AddCommGroup X] {R : RootDatum D X}
  {d : ℕ} {b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ}

open Finsupp (single)

namespace RepQFd

open WeightRepresentation

variable (R d) in
/-- The value of `K_{2ρ}` on a weight. -/
def twoRhoCharacter (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ) (μ : X) : ℤ[T;T⁻¹]ˣ :=
  rootVariable ^ b (R.rootHom D.twoRho) μ

theorem twoRhoCharacter_add (μ μ' : X) :
    twoRhoCharacter R b (μ + μ') = twoRhoCharacter R b μ * twoRhoCharacter R b μ' := by
  simp [twoRhoCharacter, zpow_add]

theorem twoRhoCharacter_root (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b) (i : I) :
    twoRhoCharacter R b (R.root i) = KValue R (rootVariable ^ d) i (R.root i) := by
  rw [twoRhoCharacter, KValue_eq hb, hb.symm, hb.root_left, hb.root_left, R.coroot_root,
    D.a_self, ← corootValues_apply (R := R) (R.rootHom D.twoRho) i, corootValues_rootHom,
    D.weightLattice_rootHom_apply, hD.coroot_twoRho]

/-- The pivotal structure of `K_{2ρ}` on integral representations. -/
@[implicit_reducible]
def twoRhoPivotal (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b) :
    PivotalCategory (RepQFd R d) :=
  letI := WeightRepresentation.pivotalOfCharacter R (rootVariable ^ d)
    (g := twoRhoCharacter R b) twoRhoCharacter_add (twoRhoCharacter_root hD hb)
  DualClosed.pivotalCategory _

variable [BraidedCategory (RepQFd R d)]

/-- The balancing of `K_{2ρ}`. -/
def standardTwist (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b) (V : RepQFd R d) : V ≅ V :=
  letI := twoRhoPivotal hD hb
  pivotalBalancing V

/-- The balancing as a linear map. -/
abbrev standardTwistMap (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b) (V : RepQFd R d) :
    Module.End ℤ[T;T⁻¹] V.obj.space :=
  (standardTwist hD hb V).hom.hom.toLinearMap

/-- The exponent of the twist on a highest weight. -/
abbrev standardTwistExponent (R : RootDatum D X) (b : X →ₗ[ℤ] X →ₗ[ℤ] ℤ) (μ : X) : ℤ :=
  b μ μ + b (R.rootHom D.twoRho) μ

variable (hbr : RepQFd.IsStandardBraiding (R := R) (d := d) b)

include hbr in
/-- The Drinfeld morphism on a highest weight vector. -/
theorem drinfeldMorphism_highest {V : RepQFd R d} {μ : X} {v : V.obj.space}
    (hv : v ∈ V.obj.weightSpace μ) (hE : ∀ i, V.obj.E i v = 0)
    (φ : Module.Dual ℤ[T;T⁻¹] V.obj.space) :
    DFunLike.coe (F := Module.Dual ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.space))
      ((drinfeldMorphism V).hom.toLinearMap v) φ =
      ((rootVariable ^ (-b μ μ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * φ v := by
  let L : Module.Dual ℤ[T;T⁻¹] V.obj.space →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] :=
    (drinfeldMorphism V).hom.toLinearMap v
  refine LinearMap.congr_fun (f := L)
    (g := ((rootVariable ^ (-b μ μ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) •
      Module.Dual.eval ℤ[T;T⁻¹] V.obj.space v)
    (V.obj.dual.ext_weight fun ν ψ hψ => ?_) φ
  refine (congrArg (fun f => f.hom.toLinearMap (v ⊗ₜ[ℤ[T;T⁻¹]] ψ))
    (drinfeldMorphism_whiskerRight_comp_evaluation V)).trans ?_
  change contractLeft ℤ[T;T⁻¹] V.obj.space (braidingLinearMap V Vᘁ (v ⊗ₜ[ℤ[T;T⁻¹]] ψ)) = _
  refine ((congrArg (contractLeft ℤ[T;T⁻¹] V.obj.space)
    (hbr.braiding_tmul V Vᘁ μ ν _ hv hE ψ hψ)).trans
    ((contractLeft ℤ[T;T⁻¹] V.obj.space).map_smul _ _)).trans ?_
  change ((rootVariable ^ b μ ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * ψ v =
    ((rootVariable ^ (-b μ μ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * ψ v
  rcases eq_or_ne μ (-ν) with rfl | h
  · simp
  · rw [V.obj.mem_dualWeightSpace.1 hψ μ h _ hv, mul_zero, mul_zero]

include hbr in
/-- The balancing is `q^(B(μ, μ + 2ρ))` on a highest weight vector. -/
theorem standardTwist_highest (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b) {V : RepQFd R d}
    {μ : X} {v : V.obj.space} (hv : v ∈ V.obj.weightSpace μ) (hE : ∀ i, V.obj.E i v = 0) :
    standardTwistMap hD hb V v =
      ((rootVariable ^ standardTwistExponent R b μ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • v := by
  let := twoRhoPivotal hD hb
  refine Module.eval_apply_injective ℤ[T;T⁻¹] (LinearMap.ext fun φ => ?_)
  change φ (standardTwistMap hD hb V v) = φ _
  have hE' : ∀ i, V.obj.E i (standardTwistMap hD hb V v) = 0 := fun i => by
    rw [standardTwistMap, ← (standardTwist hD hb V).hom.hom.comm_E, hE i, map_zero]
  have hv' := (standardTwist hD hb V).hom.hom.map_mem μ v hv
  have h := congrArg
    (fun f : V ⟶ (Vᘁ)ᘁ => DFunLike.coe
      (F := Module.Dual ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.space)) (f.hom.toLinearMap v) φ)
    (pivotalBalancing_comp_drinfeldMorphism V)
  replace h := ((drinfeldMorphism_highest hbr hv' hE' φ).symm.trans h).trans
    (bidualIso_apply twoRhoCharacter_add (twoRhoCharacter_root hD hb) V.obj hv φ)
  rw [map_smul, smul_eq_mul, standardTwistExponent, zpow_add, Units.val_mul, mul_assoc,
    ← twoRhoCharacter, ← h, ← mul_assoc, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero,
    Units.val_one,
    one_mul]

omit [BraidedCategory (RepQFd R d)] in
/-- A highest weight and the highest weight of a representation that pairs with it have the same
exponent. -/
theorem standardTwistExponent_eq {K : Type} [Field K] {q : Kˣ} (hD : D.IsFiniteType)
    (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (hb : R.IsBraidingForm d b)
    {V V' : WeightRepresentation R q} (h : V.HighestVector) (h' : V'.HighestVector)
    {η : I →₀ ℤ} (hη : 0 ≤ η) (e : h'.weight = -h.weight + R.rootHom η)
    {x : h.rep.space} (hx : x ∈ h.rep.weightSpace (h.weight - R.rootHom η)) (h0 : x ≠ 0)
    {y : h'.rep.space} (hy : y ∈ h'.rep.weightSpace (h'.weight - R.rootHom η)) (h0' : y ≠ 0) :
    standardTwistExponent R b h'.weight = standardTwistExponent R b h.weight := by
  have P₁ := h.form_le hD hq hx h0 hη
  have P₂ := h'.form_le hD hq hy h0' hη
  have A₁ := h.neg_pairing_le hD hq hx h0
  have A₂ := h'.neg_pairing_le hD hq hy h0'
  have hl : corootValues R h'.weight =
      -corootValues R h.weight + D.weightLattice.rootHom η := by
    rw [e, map_add, map_neg, corootValues_rootHom]
  have hneg : ∀ x, D.weightPairing (-corootValues R h.weight) x =
      -D.weightPairing (corootValues R h.weight) x := fun x => by
    have := CartanDatum.weightPairing_add_left (D := D) (-corootValues R h.weight)
      (corootValues R h.weight) x
    have h00 : D.weightPairing (0 : I → ℤ) x = 0 := by
      simp [CartanDatum.weightPairing, Finsupp.linearCombination_apply]
    rw [neg_add_cancel, h00] at this
    linarith
  rw [hl] at P₂ A₂
  rw [add_sub_cancel_right] at A₂
  simp only [CartanDatum.weightPairing_add_left, CartanDatum.weightPairing_sub_left, hneg,
    CartanDatum.weightPairing_rootHom] at P₂ A₁ A₂
  have h₁ : b (R.rootHom η) h.weight = d * D.weightPairing (corootValues R h.weight) η :=
    hb.rootHom_left η _
  have h₂ : b (R.rootHom η) (R.rootHom η) = d * D.form η η := hb.rootHom_rootHom η η
  have h₃ : b (R.rootHom D.twoRho) h.weight =
      d * D.weightPairing (corootValues R h.weight) D.twoRho := hb.rootHom_left _ _
  have h₄ : b (R.rootHom D.twoRho) (R.rootHom η) = d * D.form D.twoRho η :=
    hb.rootHom_rootHom _ η
  have hform : 2 * D.weightPairing (corootValues R h.weight) η = D.form η η := by linarith
  have hlin : 2 * D.weightPairing (corootValues R h.weight) D.twoRho = D.form D.twoRho η := by
    linarith
  simp only [standardTwistExponent, e, map_add, map_neg, LinearMap.add_apply, LinearMap.neg_apply,
    hb.symm h.weight (R.rootHom η), h₁, h₂, h₃, h₄]
  rw [← hform, ← hlin]
  ring

omit [BraidedCategory (RepQFd R d)] in
/-- The parameter is no root of unity. -/
theorem parameter_pow_ne_one (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    (rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ n ≠ 1 := fun h =>
  extension_parameter_pow_ne_one hd n hn (by rw [← map_pow, h, map_one])

omit [BraidedCategory (RepQFd R d)] in
/-- A product of the operators of the dual, at a vector, is a value of a product of the `F i`. -/
theorem exists_monomialF_apply_ne_zero (V : WeightRepresentation R (rootVariable ^ d))
    (φ : Module.Dual ℤ[T;T⁻¹] V.space) : ∀ (a : List I) {μ : X} {v : V.space},
    v ∈ V.weightSpace μ → DFunLike.coe (F := Module.Dual ℤ[T;T⁻¹] V.space)
      (V.dual.monomialF a φ) v ≠ 0 →
    ∃ a' : List I, HighestVector.wordWeight a' = HighestVector.wordWeight a ∧
      φ (V.monomialF a' v) ≠ 0
  | [], _, v, _, h => ⟨[], rfl, h⟩
  | i :: a, μ, v, hv, h => by
    change DFunLike.coe (F := Module.Dual ℤ[T;T⁻¹] V.space) (V.dual.monomialF a φ)
      ((-(V.K i * V.F i)) v) ≠ 0 at h
    rw [LinearMap.neg_apply, Module.End.mul_apply, V.K_apply i (V.F_mem i μ v hv), map_neg,
      map_smul, neg_ne_zero, smul_ne_zero_iff] at h
    obtain ⟨a', hw, ha'⟩ := exists_monomialF_apply_ne_zero V φ a (V.F_mem i μ v hv) h.2
    refine ⟨a' ++ [i], ?_, by
      simpa [monomialF, List.map_append, List.prod_append] using ha'⟩
    have hsnoc : ∀ c : List I, HighestVector.wordWeight (c ++ [i]) =
        HighestVector.wordWeight c + single i 1 := fun c => by
      induction c with
      | nil => simp [HighestVector.wordWeight]
      | cons j c ih =>
        rw [List.cons_append, HighestVector.wordWeight, HighestVector.wordWeight, ih, add_assoc]
    rw [hsnoc, hw, HighestVector.wordWeight, add_comm]

omit [BraidedCategory (RepQFd R d)] in
/-- The highest vector of the extension given by a highest weight vector. -/
def extensionVector (V : RepQFd R d) {μ : X} {v : V.obj.space} (hv : v ∈ V.obj.weightSpace μ)
    (hE : ∀ i, V.obj.E i v = 0) (h0 : v ≠ 0) : (extension V).HighestVector where
  weight := μ
  vec := (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v
  ne_zero h := h0 (tmul_one_injective (K := FractionRing ℤ[T;T⁻¹])
    (h.trans (TensorProduct.tmul_zero _ _).symm))
  mem := V.obj.tmul_mem_baseChangeWeightSpace _ 1 hv
  E_eq_zero i := by
    change (V.obj.E i).baseChange _ ((1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] v) = 0
    rw [LinearMap.baseChange_tmul, hE, TensorProduct.tmul_zero]

omit [BraidedCategory (RepQFd R d)] in
/-- A vector reached from a highest weight vector gives a weight vector of the generated
representation. -/
theorem exists_rep_weight_vector (V : RepQFd R d) {μ : X} {v : V.obj.space}
    (hv : v ∈ V.obj.weightSpace μ) (hE : ∀ i, V.obj.E i v = 0) (h0 : v ≠ 0) {a : List I}
    (ha : V.obj.monomialF a v ≠ 0) :
    ∃ x ∈ (extensionVector V hv hE h0).rep.weightSpace
      (μ - R.rootHom (HighestVector.wordWeight a)), x ≠ 0 := by
  set h := extensionVector V hv hE h0
  have hw : ∀ c : List I, h.wordVector c =
      (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] V.obj.monomialF c v := fun c => by
    induction c with
    | nil => rfl
    | cons i c ih =>
      rw [HighestVector.wordVector, ih, monomialF_cons, Module.End.mul_apply]
      exact LinearMap.baseChange_tmul _ _ _
  refine ⟨⟨h.wordVector a, h.wordVector_mem_wordSpan a⟩, h.wordVector_mem a, fun e => ha ?_⟩
  refine tmul_one_injective (K := FractionRing ℤ[T;T⁻¹]) ?_
  change (1 : FractionRing ℤ[T;T⁻¹]) ⊗ₜ[ℤ[T;T⁻¹]] V.obj.monomialF a v = 1 ⊗ₜ[ℤ[T;T⁻¹]] 0
  rw [← hw, show h.wordVector a = 0 from congrArg Subtype.val e, TensorProduct.tmul_zero]

include hbr in
/-- On a highest weight vector of the dual the balancing and its transpose agree. -/
theorem apply_standardTwist_of_highest_dual (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b)
    (V : RepQFd R d) {ν : X} {φ : Module.Dual ℤ[T;T⁻¹] V.obj.space}
    (hφ : φ ∈ V.obj.dual.weightSpace ν) (hE : ∀ i, V.obj.dualE i φ = 0) (v : V.obj.space) :
    φ (standardTwistMap hD hb V v) =
      ((rootVariable ^ standardTwistExponent R b ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) * φ v := by
  set θ := standardTwistMap hD hb V
  set c : ℤ[T;T⁻¹] := ((rootVariable ^ standardTwistExponent R b ν : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])
  let N : Submodule ℤ[T;T⁻¹] (Module.Dual ℤ[T;T⁻¹] V.obj.space) :=
    Submodule.span ℤ[T;T⁻¹] (Set.range fun a : List I => V.obj.dual.monomialF a φ)
  have hN : ∀ i, ∀ y ∈ N, V.obj.dualF i y ∈ N := fun i y hy => by
    have hle : N ≤ N.comap (V.obj.dualF i) := Submodule.span_le.2 fun _ ⟨a, e⟩ =>
      Submodule.subset_span ⟨i :: a, e ▸ rfl⟩
    exact hle hy
  let G : N → V.obj.space →ₗ[ℤ[T;T⁻¹]] ℤ[T;T⁻¹] := fun y =>
    (y : Module.Dual ℤ[T;T⁻¹] V.obj.space) ∘ₗ θ -
      c • (y : Module.Dual ℤ[T;T⁻¹] V.obj.space)
  suffices hG : ∀ y, G y = 0 by
    simpa [G, sub_eq_zero, smul_eq_mul] using
      LinearMap.congr_fun (hG ⟨φ, Submodule.subset_span ⟨[], rfl⟩⟩) v
  intro y
  refine eq_zero_of_forall_singular hD (parameter_pow_ne_one hb.pos) V.obj G
    (fun i y => ?_) (fun μ u hu hEu y => ?_) y
  · set k : ℤ[T;T⁻¹]ˣ := ((rootVariable ^ d : ℤ[T;T⁻¹]ˣ) ^ D.d i) ^ (-D.a i i) with hk
    refine ⟨((k⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • ⟨_, hN i _ y.2⟩, 0,
      LinearMap.ext fun z => ?_⟩
    have hKF : ∀ z, V.obj.F i z =
        ((k⁻¹ : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) • V.obj.K i (V.obj.F i (V.obj.Kinv i z)) := fun z => by
      rw [← Module.End.mul_apply (V.obj.K i), V.obj.K_mul_F i i, LinearMap.smul_apply,
        Module.End.mul_apply, ← Module.End.mul_apply (V.obj.K i) (V.obj.Kinv i),
        V.obj.K_mul_Kinv i, Module.End.one_apply, smul_smul, ← Units.val_mul, ← hk,
        inv_mul_cancel, Units.val_one, one_smul]
    have hθF : θ (V.obj.F i z) = V.obj.F i (θ z) :=
      (standardTwist hD hb V).hom.hom.comm_F i z
    have hθK : θ (V.obj.Kinv i z) = V.obj.Kinv i (θ z) :=
      map_Kinv (standardTwist hD hb V).hom.hom i z
    simp only [G, LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.smul_apply, zero_sub,
      LinearMap.zero_apply, hθF, hθK, SetLike.val_smul, smul_eq_mul, neg_sub]
    conv_lhs => rw [hKF, hKF z]
    simp only [dualF, LinearMap.dualMap_apply, LinearMap.neg_apply, Module.End.mul_apply,
      map_smul, map_neg, smul_eq_mul]
    ring
  · obtain ⟨y, hy⟩ := y
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨a, rfl⟩ := hy
      change DFunLike.coe (F := Module.Dual ℤ[T;T⁻¹] V.obj.space)
          (V.obj.dual.monomialF a φ) (θ u) - c • DFunLike.coe
          (F := Module.Dual ℤ[T;T⁻¹] V.obj.space) (V.obj.dual.monomialF a φ) u = 0
      rw [standardTwist_highest hbr hD hb hu hEu, map_smul, ← sub_smul]
      by_contra hne
      obtain ⟨hne, hau⟩ := smul_ne_zero_iff.1 hne
      refine hne (sub_eq_zero.2 ?_)
      obtain ⟨a', hw, ha'⟩ := exists_monomialF_apply_ne_zero V.obj φ a hu hau
      have hu0 : u ≠ 0 := fun e => hau (by rw [e, map_zero])
      have hφ0 : φ ≠ 0 := fun e => ha' (by rw [e]; rfl)
      obtain ⟨x, hx, hx0⟩ := exists_rep_weight_vector V hu hEu hu0
        (a := a') fun e => ha' (by rw [e, map_zero])
      obtain ⟨z, hz, hz0⟩ := exists_rep_weight_vector Vᘁ (μ := ν) (v := φ) hφ hE hφ0 (a := a)
        fun e => hau (by
          change DFunLike.coe (F := Module.Dual ℤ[T;T⁻¹] V.obj.space)
            ((Vᘁ : RepQFd R d).obj.monomialF a φ) u = 0
          rw [e]; rfl)
      have hweight : ν = -μ + R.rootHom (HighestVector.wordWeight a) := by
        have hmem : ∀ c : List I, V.obj.monomialF c u ∈
            V.obj.weightSpace (μ - R.rootHom (HighestVector.wordWeight c)) := fun c => by
          induction c with
          | nil => simpa [monomialF, HighestVector.wordWeight] using hu
          | cons j c ih =>
            rw [monomialF_cons, HighestVector.wordWeight, map_add, RootDatum.rootHom_single,
              one_smul, add_comm, ← sub_sub]
            exact V.obj.F_mem j _ _ ih
        have e : μ - R.rootHom (HighestVector.wordWeight a') = -ν := by
          by_contra hne'
          exact ha' (V.obj.mem_dualWeightSpace.1 hφ _ hne' _ (hmem a'))
        rw [← neg_neg ν, ← e, hw, neg_sub, sub_eq_neg_add]
      refine congrArg (fun n : ℤ => ((rootVariable ^ n : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) ?_
      exact (standardTwistExponent_eq hD (extension_parameter_pow_ne_one hb.pos) hb
        (extensionVector V hu hEu hu0) (extensionVector Vᘁ hφ hE hφ0)
        (HighestVector.wordWeight_nonneg a) hweight (hw ▸ hx) hx0 hz hz0).symm
    | zero => simp [G]
    | add p p' _ _ hp hp' =>
      simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply,
        LinearMap.smul_apply, smul_add] at hp hp' ⊢
      rw [add_sub_add_comm, hp, hp', add_zero]
    | smul s p _ hp =>
      simp only [G, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
        smul_eq_mul] at hp ⊢
      linear_combination s * hp

include hbr in
/-- The balancing commutes with duality. -/
theorem standardTwist_rightDual (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b)
    (V : RepQFd R d) :
    (standardTwist hD hb Vᘁ).hom = ((standardTwist hD hb V).hom)ᘁ := by
  let f : V.obj.dual ⟶ V.obj.dual := (standardTwist hD hb Vᘁ).hom.hom
  let g : V.obj.dual ⟶ V.obj.dual := (((standardTwist hD hb V).hom)ᘁ).hom
  let G : Bool → V.obj.dual.space →ₗ[ℤ[T;T⁻¹]] V.obj.dual.space := fun t =>
    if t then f.toLinearMap - g.toLinearMap else 0
  have hG : G true = 0 := by
    refine eq_zero_of_forall_singular hD (parameter_pow_ne_one hb.pos) V.obj.dual G
      (fun i t => ⟨false, V.obj.dual.F i, LinearMap.ext fun φ => ?_⟩)
      (fun μ φ hφ hE t => ?_) true
    · cases t
      · simp [G]
      · simp only [G, if_true, Bool.false_eq_true, if_false, LinearMap.zero_comp, sub_zero,
          LinearMap.comp_apply, LinearMap.sub_apply, map_sub, f.comm_F, g.comm_F]
    · cases t
      · simp [G]
      · refine sub_eq_zero.2 (LinearMap.ext fun v => ?_)
        refine (congrArg (fun y => DFunLike.coe (F := Module.Dual ℤ[T;T⁻¹] V.obj.space) y v)
          (standardTwist_highest hbr hD hb (V := Vᘁ) hφ hE)).trans ?_
        refine ((apply_standardTwist_of_highest_dual hbr hD hb V hφ hE v).symm.trans ?_)
        exact (WeightRepresentation.rightAdjointMate_apply
          (standardTwist hD hb V).hom.hom φ v).symm
  exact ObjectProperty.hom_ext _ (WeightRepresentation.hom_ext (sub_eq_zero.1 hG))

include hbr in
/-- A standard braiding of the integral representations of a root datum of finite type has a
ribbon structure. -/
theorem nonempty_ribbonCategory (hD : D.IsFiniteType) (hb : R.IsBraidingForm d b) :
    Nonempty (RibbonCategory (RepQFd R d)) := by
  let := twoRhoPivotal hD hb
  exact ⟨{
    twist := standardTwist hD hb
    twist_naturality := fun f => pivotalBalancing_naturality f
    twist_tensor := fun V W => pivotalBalancing_tensor V W
    twist_rightDual := fun V => standardTwist_rightDual hbr hD hb V }⟩

end RepQFd

end Canon

end
