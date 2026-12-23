/-
Tests for the ribbon category `Rep_ħ^fd(G)` of a connected reductive group.
-/
import Mathlib
import Canon.QuantumGroup.FormalLusztigRep
import Canon.QuantumGroup.LusztigRepBraiding.Sanity
import Canon.Lemmas.QuantumGroup.LusztigRep.Examples
import Canon.Lemmas.QuantumGroup.ReductiveDatumExamples

/-!
# Tests for `QuantumGroup.FormalLusztigRep.ribbonCategory`

* The parameter: `q = exp ħ` has the coefficients `1 / n!`; `q ^ n = exp (n ħ)` for every
  integer `n`, which is `1` modulo `ħ` and is `1` only for `n = 0`, so that `q` is not a root of
  unity; the image `exp (ħ / d)` of `q^(1/d)` is a `d`-th root of `q`.
* Objects: they are the objects of `QuantumGroup.FreeLusztigRep` over `ℂ⟦ħ⟧`; an object of
  `Rep_q(G)` over `ℂ⟦ħ⟧` is one of `Rep_ħ^fd(G)` exactly when its module is free of finite rank;
  the characters of rank one, among them the trivial object, and the Weyl modules in rank one
  are; the trivial action on a free module of infinite rank is not, nor is the trivial action
  on `ℂ = ℂ⟦ħ⟧ / ħ`, which is finitely generated and not free.
* Values: `K_μ` multiplies the vectors of degree `λ` by `exp (⟨λ, μ⟩ ħ)`, hence fixes them
  modulo `ħ`; on the determinant character of `GL₂` and on the vector representation of `SL₂`
  these are the exponentials one expects.
* Morphisms: those of `Rep_q(G)`; the inclusion is full and faithful.
* The structure: the tensor product is the one of `Rep_q(G)`; the braiding multiplies by
  `q^B (x, y) = exp (B(x, y) ħ / d)` on highest weight vectors and the twist by
  `(-1) ^ φ(x) q^B (x, x + 2ρ)`, and they are the only braiding and the only twist with these
  values; the twist is a ribbon structure.  The braiding is the R-matrix braiding of the
  generic fibres (`FreeLusztigRep.braidedCategory`), the twist is the one of the pivotal structure
  of `φ` and of the Drinfeld morphism (`FreeLusztigRep.twist`), and the two are those of every
  structure `QuantumGroup.LusztigRibbonData` of the data.  For `SL₂` with `d = 2` the braiding
  on the tensor square of the vector representation is the R-matrix of Example 1.19 of the
  source at `q^(1/2) = exp (ħ / 2)`; it is not the exchange of the factors; the twist
  multiplies the vector representation by `± exp (3 ħ / 2)`, with the sign of `φ`, so that the
  structure depends on `φ`.
* The form: the law `B(x, α_i) = (α_i · α_i / 2) ⟨x, α_i^∨⟩` asked of it holds for the forms
  that are invariant under the simple reflections and restrict to the symmetrized Cartan
  matrix; for a semisimple group it is the source's `B(α_i, α_j) = α_i · α_j`; the form
  `2 x₁ y₁` of `GL₂`, which is symmetric with `B(α, α) = α · α` and is not invariant, does
  not satisfy it.
-/

namespace QuantumGroup

namespace FormalLusztigRep

open CategoryTheory PowerSeries RestrictedUq ReductiveDatum

section Parameter

/-- The homomorphism `a ↦ exp (a ħ)` from the additive group of `ℂ` to the units of `ℂ⟦ħ⟧`. -/
noncomputable def expHom : Multiplicative ℂ →* ℂ⟦X⟧ˣ where
  toFun a :=
    { val := rescale a.toAdd (exp ℂ)
      inv := rescale (-a.toAdd) (exp ℂ)
      val_inv := by rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]; simp
      inv_val := by rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero]; simp }
  map_one' := Units.ext (by simp)
  map_mul' a b := Units.ext (by simp [exp_mul_exp_eq_exp_add])

/-- The parameter is `exp ħ`. -/
theorem expHom_one : expHom (Multiplicative.ofAdd 1) = formalParameter :=
  Units.ext (by simp [expHom, formalParameter])

/-- `q ^ n = exp (n ħ)` for every integer `n`. -/
theorem val_formalParameter_zpow (n : ℤ) :
    ((formalParameter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = rescale (n : ℂ) (exp ℂ) := by
  rw [← expHom_one, ← map_zpow, ← ofAdd_zsmul]
  simp [expHom]

/-- The coefficient of `ħ ^ n` in `q = exp ħ` is `1 / n!`: the parameter is
`1 + ħ + ħ² / 2 + ħ³ / 6 + …`. -/
theorem coeff_formalParameter (n : ℕ) :
    coeff n (formalParameter : ℂ⟦X⟧) = 1 / (n.factorial : ℂ) := by
  change coeff n (exp ℂ) = _
  rw [coeff_exp]
  simp

/-- The coefficient of `ħ` in `q ^ n` is `n`. -/
theorem coeff_one_formalParameter_zpow (n : ℤ) :
    coeff 1 ((formalParameter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = n := by
  rw [val_formalParameter_zpow, coeff_rescale, coeff_exp]
  simp

/-- The parameter is not a root of unity: `q ^ n = 1` only for `n = 0`. -/
theorem formalParameter_zpow_eq_one_iff (n : ℤ) : formalParameter ^ n = 1 ↔ n = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, zpow_zero]⟩
  have h1 := coeff_one_formalParameter_zpow n
  rw [h, Units.val_one, coeff_one, if_neg one_ne_zero] at h1
  exact_mod_cast h1.symm

/-- Modulo `ħ` the parameter and its powers are `1`: the constant coefficient of `q ^ n` is
`1`. -/
theorem constantCoeff_formalParameter_zpow (n : ℤ) :
    constantCoeff ((formalParameter ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = 1 := by
  rw [val_formalParameter_zpow, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
  simp

/-- The image of `q^(1/d)` is the series `exp (ħ / d)`. -/
theorem formalRoot_eq_expHom (d : ℤ) :
    formalRoot d = expHom (Multiplicative.ofAdd ((d : ℂ)⁻¹)) :=
  Units.ext rfl

/-- The image of `q^(1/d)` is a `d`-th root of `q = exp ħ`, and its powers are the series
`exp (n ħ / d)`. -/
theorem formalRoot_zpow_eq {d : ℤ} (hd : d ≠ 0) (n : ℤ) :
    formalRoot d ^ d = formalParameter ∧
      ((formalRoot d ^ n : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) = rescale ((n : ℂ) / d) (exp ℂ) := by
  refine ⟨formalRoot_zpow hd, ?_⟩
  rw [formalRoot_eq_expHom, ← map_zpow, ← ofAdd_zsmul, zsmul_eq_mul, div_eq_mul_inv]
  rfl

/-- The image of `q^(1/d)` is `1` modulo `ħ`: its constant coefficient is `1`, and the
coefficient of `ħ` is `1 / d`. -/
theorem coeff_formalRoot (d : ℤ) :
    constantCoeff (formalRoot d : ℂ⟦X⟧) = 1 ∧ coeff 1 (formalRoot d : ℂ⟦X⟧) = (d : ℂ)⁻¹ := by
  constructor
  · change constantCoeff (rescale ((d : ℂ)⁻¹) (exp ℂ)) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp]
    simp
  · change coeff 1 (rescale ((d : ℂ)⁻¹) (exp ℂ)) = _
    rw [coeff_rescale, coeff_exp]
    simp

end Parameter

section Category

open MonoidalCategory TensorProduct

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} (d : ℤ) (hd : d ≠ 0) (B : Λ →+ Λ →+ ℤ)
  (hsymm : ∀ x y, B x y = B y x)
  (hroot : ∀ (x : Λ) (i : I), B x (G.root i) = d * G.rootPairing i x) (φ : Λ →+ ZMod 2)
  (hφ : ∀ i, φ (G.root i) = 0)

/-! ### Objects -/

/-- The objects are those of the category `QuantumGroup.FreeLusztigRep` over `ℂ⟦ħ⟧` at
`q = exp ħ`, whatever the data `d`, `B`, `φ`. -/
theorem obj_eq :
    (ribbonCategory d hd B hsymm hroot φ hφ).Obj = FreeLusztigRep G ℂ⟦X⟧ formalParameter :=
  rfl

/-- An object of `Rep_q(G)` over `ℂ⟦ħ⟧` at `q = exp ħ` is an object of `Rep_ħ^fd(G)` exactly
when its underlying module is free of finite rank. -/
theorem exists_obj_eq_iff (V : LusztigRep G ℂ⟦X⟧ formalParameter) :
    (∃ W : (ribbonCategory d hd B hsymm hroot φ hφ).Obj, W.obj = V) ↔
      Module.Free ℂ⟦X⟧ V.V ∧ Module.Finite ℂ⟦X⟧ V.V := by
  constructor
  · rintro ⟨W, rfl⟩
    exact ⟨W.property.2, W.property.1⟩
  · rintro ⟨hfree, hfin⟩
    exact ⟨⟨V, hfin, hfree⟩, rfl⟩

/-- The underlying module of an object of `Rep_ħ^fd(G)` is free of finite rank. -/
theorem free_and_finite (V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj) :
    Module.Free ℂ⟦X⟧ V.obj.V ∧ Module.Finite ℂ⟦X⟧ V.obj.V :=
  (exists_obj_eq_iff d hd B hsymm hroot φ hφ V.obj).mp ⟨V, rfl⟩

/-- The objects of rank one of the characters of `G`, among them the trivial object, are
objects of `Rep_ħ^fd(G)`. -/
theorem exists_obj_eq_ofCharacter {x : Λ} (hx : ∀ i, G.coroot i x = 0) :
    ∃ V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj,
      V.obj = LusztigRep.ofCharacter G ℂ⟦X⟧ formalParameter hx ℂ⟦X⟧ :=
  (exists_obj_eq_iff d hd B hsymm hroot φ hφ _).mpr
    ⟨inferInstanceAs (Module.Free ℂ⟦X⟧ ℂ⟦X⟧), inferInstanceAs (Module.Finite ℂ⟦X⟧ ℂ⟦X⟧)⟩

/-- The Weyl modules in rank one, free of rank `n + 1` over `ℂ⟦ħ⟧`, are objects of
`Rep_ħ^fd(G)`. -/
theorem exists_obj_eq_weyl [Unique I] (lam : Λ) (n : ℕ) (hn : G.coroot default lam = (n : ℤ)) :
    ∃ V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj,
      V.obj = LusztigRep.weyl G ℂ⟦X⟧ formalParameter lam n hn :=
  (exists_obj_eq_iff d hd B hsymm hroot φ hφ _).mpr
    ⟨inferInstanceAs (Module.Free ℂ⟦X⟧ (Fin (n + 1) → ℂ⟦X⟧)),
      inferInstanceAs (Module.Finite ℂ⟦X⟧ (Fin (n + 1) → ℂ⟦X⟧))⟩

/-- A free module of infinite rank with the trivial action is not an object of
`Rep_ħ^fd(G)`. -/
theorem not_exists_obj_eq_ofCharacter_finsupp :
    ¬ ∃ V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj, V.obj =
      LusztigRep.ofCharacter G ℂ⟦X⟧ formalParameter (x := 0) (fun _ => map_zero _)
        (ℕ →₀ ℂ⟦X⟧) := by
  rw [exists_obj_eq_iff]
  rintro ⟨-, h⟩
  have h2 : Module.Finite ℂ⟦X⟧ (ℕ →₀ ℂ⟦X⟧) := h
  have : Finite ℕ := Module.Finite.finite_basis (Finsupp.basisSingleOne (R := ℂ⟦X⟧))
  exact not_finite ℕ

/-- The module `ℂ = ℂ⟦ħ⟧ / ħ` with the trivial action is finitely generated, and it is not an
object of `Rep_ħ^fd(G)`: it is killed by `ħ`, so it is not free. -/
theorem finite_and_not_exists_obj_eq_ofCharacter_quotient :
    Module.Finite ℂ⟦X⟧ (LusztigRep.ofCharacter G ℂ⟦X⟧ formalParameter (x := 0)
        (fun _ => map_zero _) (ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)})).V ∧
      ¬ ∃ V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj, V.obj =
        LusztigRep.ofCharacter G ℂ⟦X⟧ formalParameter (x := 0) (fun _ => map_zero _)
          (ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)}) := by
  refine ⟨inferInstanceAs (Module.Finite ℂ⟦X⟧ (ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)})), ?_⟩
  rw [exists_obj_eq_iff]
  rintro ⟨h, -⟩
  have h2 : Module.Free ℂ⟦X⟧ (ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)}) := h
  have h3 : (X : ℂ⟦X⟧) • (1 : ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)}) = 0 := by
    have h : (X : ℂ⟦X⟧) • (1 : ℂ⟦X⟧ ⧸ Ideal.span {(X : ℂ⟦X⟧)}) =
        Ideal.Quotient.mk (Ideal.span {(X : ℂ⟦X⟧)}) (X * 1) := rfl
    rw [h, mul_one]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  rcases smul_eq_zero.mp h3 with h4 | h4
  · exact X_ne_zero h4
  · rw [← map_one (Ideal.Quotient.mk (Ideal.span {(X : ℂ⟦X⟧)})),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, X_dvd_iff, map_one] at h4
    exact one_ne_zero h4

/-! ### The action of the torus -/

/-- In an object of `Rep_ħ^fd(G)` the element `K_μ` multiplies the vectors of degree `λ` by
`exp (⟨λ, μ⟩ ħ)`. -/
theorem K_apply_eq_rescale_exp (V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj) (μ : Λ →+ ℤ)
    {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) :
    V.obj.ρ (K G.latticeDatum ℂ⟦X⟧ formalParameter μ) v = rescale ((μ x : ℤ) : ℂ) (exp ℂ) • v := by
  rw [V.obj.K_apply μ x v hv, val_formalParameter_zpow]

/-- Modulo `ħ` the elements `K_μ` act as the identity, as they do on a representation of the
group `G`: `K_μ v - v` is a multiple of `ħ` for every vector `v` of some degree. -/
theorem exists_K_apply_sub_eq_smul (V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj)
    (μ : Λ →+ ℤ) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x) :
    ∃ w : V.obj.V, V.obj.ρ (K G.latticeDatum ℂ⟦X⟧ formalParameter μ) v - v = (X : ℂ⟦X⟧) • w := by
  have h : (X : ℂ⟦X⟧) ∣ ((formalParameter ^ μ x : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) - 1 := by
    rw [X_dvd_iff, map_sub, constantCoeff_formalParameter_zpow, map_one, sub_self]
  obtain ⟨g, hg⟩ := h
  refine ⟨g • v, ?_⟩
  rw [V.obj.K_apply μ x v hv, smul_smul, ← hg, sub_smul, one_smul]

/-! ### Morphisms and the tensor product -/

/-- The morphisms of `Rep_ħ^fd(G)` between two objects are the morphisms of `Rep_q(G)` between
them. -/
theorem bijective_hom (V W : (ribbonCategory d hd B hsymm hroot φ hφ).Obj) :
    Function.Bijective fun f : V ⟶ W => f.hom :=
  ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun g => ⟨ObjectProperty.homMk g, rfl⟩⟩

/-- A morphism of `Rep_ħ^fd(G)` is a `ℂ⟦ħ⟧`-linear map that commutes with the action of the
quantum group and preserves the degrees. -/
theorem hom_apply_rho_and_mem_weight {V W : (ribbonCategory d hd B hsymm hroot φ hφ).Obj}
    (f : V ⟶ W)
    (a : RestrictedUq G.latticeDatum ℂ⟦X⟧ formalParameter) (v : V.obj.V) :
    f.hom.1 (V.obj.ρ a v) = W.obj.ρ a (f.hom.1 v) ∧
      ∀ x, v ∈ V.obj.weight x → f.hom.1 v ∈ W.obj.weight x :=
  ⟨LinearMap.congr_fun (f.hom.2.1 a) v, fun x hv => f.hom.2.2 x v hv⟩

/-- The tensor product and the unit are those of `Rep_q(G)`: the tensor product of two objects
is the tensor product `QuantumGroup.LusztigRep.tensorObj` of the underlying objects, on the
tensor product of the modules over `ℂ⟦ħ⟧`, and the unit is the trivial object on `ℂ⟦ħ⟧`. -/
theorem tensorObj_obj (V W : (ribbonCategory d hd B hsymm hroot φ hφ).Obj) :
    (V ⊗ W).obj = LusztigRep.tensorObj V.obj W.obj ∧
      (V ⊗ W).obj.V = (V.obj.V ⊗[ℂ⟦X⟧] W.obj.V) ∧
      (𝟙_ (ribbonCategory d hd B hsymm hroot φ hφ).Obj).obj =
        LusztigRep.trivial G ℂ⟦X⟧ formalParameter :=
  ⟨rfl, rfl, rfl⟩

/-! ### The braiding and the ribbon structure -/

/-- The braiding of the category has the values of the braiding of `q^B` on highest weight
vectors, and the twist is a ribbon structure of this braiding with the values of the ribbon
structure of `φ`, for the data `d`, `B`, `φ` and the image `exp (ħ / d)` of `q^(1/d)`. -/
theorem isRMatrixBraiding_and_isRibbonTwist :
    letI : BraidedCategory (FreeLusztigRep G ℂ⟦X⟧ formalParameter) :=
      (ribbonCategory d hd B hsymm hroot φ hφ).braided
    FreeLusztigRep.IsRMatrixBraiding (ribbonDatum d hd B hsymm hroot φ hφ) ∧
      FreeLusztigRep.IsRibbonTwist (ribbonDatum d hd B hsymm hroot φ hφ)
        (ribbonCategory d hd B hsymm hroot φ hφ).twist :=
  ribbonStructure_spec (ribbonDatum d hd B hsymm hroot φ hφ)

/-- The braiding and the twist of the category are Lusztig's braiding of `q^B` and the
automorphism of `φ`, for the data `d`, `B`, `φ` and the image `exp (ħ / d)` of `q^(1/d)`. -/
theorem isLusztigBraiding_and_isDrinfeldTwist :
    letI : BraidedCategory (FreeLusztigRep G ℂ⟦X⟧ formalParameter) :=
      (ribbonCategory d hd B hsymm hroot φ hφ).braided
    FreeLusztigRep.IsLusztigBraiding (ribbonDatum d hd B hsymm hroot φ hφ) ∧
      FreeLusztigRep.IsDrinfeldTwist (ribbonDatum d hd B hsymm hroot φ hφ)
        (ribbonCategory d hd B hsymm hroot φ hφ).twist :=
  letI : BraidedCategory (FreeLusztigRep G ℂ⟦X⟧ formalParameter) :=
    (ribbonCategory d hd B hsymm hroot φ hφ).braided
  have h := isRMatrixBraiding_and_isRibbonTwist d hd B hsymm hroot φ hφ
  ⟨FreeLusztigRep.IsRMatrixBraiding.isLusztigBraiding two_ne_zero_formal
      formalParameter_pow_ne_one h.1,
    (FreeLusztigRep.natIso_eq_of_isDomain two_ne_zero_formal formalParameter_pow_ne_one _
        (FreeLusztigRep.twist φ hφ)
        (fun x => (((-1) ^ (φ x).val * (ribbonDatum d hd B hsymm hroot φ hφ).bicharacter x
          (x + G.twoRho) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧))
        h.2.2 fun V =>
          (FreeLusztigRep.isDrinfeldTwist_twist (ribbonDatum d hd B hsymm hroot φ hφ)).isTwistAt
            h.1 V).symm ▸
      FreeLusztigRep.isDrinfeldTwist_twist (ribbonDatum d hd B hsymm hroot φ hφ)⟩

/-- **The braiding and the twist are those of the braided monoidal and ribbon structure of the
data**: every structure `R : QuantumGroup.LusztigRibbonData` for the data `d`, `B`, `φ` and the
image `exp (ħ / d)` of `q^(1/d)` has the braiding, on the objects of the category, and the twist
of the category. -/
theorem braided_eq_and_twist_eq (R : LusztigRibbonData (ribbonDatum d hd B hsymm hroot φ hφ)) :
    (ribbonCategory d hd B hsymm hroot φ hφ).braided =
        (letI := R.braided;
          ObjectProperty.fullBraidedSubcategory
            (LusztigRep.isFiniteFree G ℂ⟦X⟧ formalParameter)) ∧
      (ribbonCategory d hd B hsymm hroot φ hφ).twist = R.twist := by
  obtain ⟨h1, h2⟩ := isLusztigBraiding_and_isDrinfeldTwist d hd B hsymm hroot φ hφ
  have hb := FreeLusztigRep.IsLusztigBraiding.braidedCategory_eq _ _ h1
    (@FreeLusztigRep.isLusztigBraiding_restrict _ _ _ _ _ _ G ℂ⟦X⟧ _ formalParameter _ R.braided
      R.isLusztigBraiding)
  exact ⟨hb, FreeLusztigRep.IsDrinfeldTwist.eq_of_braided_eq hb h2 R.isDrinfeldTwist⟩

/-- The form `q^B` of the data is `q^B (x, y) = exp (B(x, y) ħ / d)`: the power of the image
`exp (ħ / d)` of `q^(1/d)` with the integer exponent `B x y`, the value of `d` times the
form. -/
theorem val_bicharacter (x y : Λ) :
    (((ribbonDatum d hd B hsymm hroot φ hφ).bicharacter x y : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      rescale ((B x y : ℂ) / d) (exp ℂ) :=
  (formalRoot_zpow_eq hd (B x y)).2

/-- The braiding sends `v ⊗ w` to `exp (B(x, y) ħ / d) • w ⊗ v`, for a highest weight vector
`v` of degree `x` and a vector `w` of degree `y`. -/
theorem braiding_tmul (V W : (ribbonCategory d hd B hsymm hroot φ hφ).Obj) {x y : Λ}
    {v : V.obj.V} {w : W.obj.V}
    (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hE : ∀ i n, n ≠ 0 → V.obj.ρ (E G.latticeDatum ℂ⟦X⟧ formalParameter i n) v = 0) :
    (β_ V W).hom.hom.1 (v ⊗ₜ[ℂ⟦X⟧] w) =
      rescale ((B x y : ℂ) / d) (exp ℂ) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  rw [← val_bicharacter d hd B hsymm hroot φ hφ]
  exact (isRMatrixBraiding_and_isRibbonTwist d hd B hsymm hroot φ hφ).1 V W x y v w hv hw hE

/-- The twist multiplies a highest weight vector of degree `x` by
`(-1) ^ φ(x) * exp (B(x, x + 2ρ) ħ / d)`. -/
theorem twist_apply (V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj) {x : Λ} {v : V.obj.V}
    (hv : v ∈ V.obj.weight x)
    (hE : ∀ i n, n ≠ 0 → V.obj.ρ (E G.latticeDatum ℂ⟦X⟧ formalParameter i n) v = 0) :
    ((ribbonCategory d hd B hsymm hroot φ hφ).twist.hom.app V).hom.1 v =
      ((-1 : ℂ⟦X⟧) ^ (φ x).val * rescale ((B x (x + G.twoRho) : ℂ) / d) (exp ℂ)) • v := by
  rw [← val_bicharacter d hd B hsymm hroot φ hφ]
  have h := (isRMatrixBraiding_and_isRibbonTwist d hd B hsymm hroot φ hφ).2.2 V x v hv hE
  rw [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at h
  exact h

/-- The twist is a ribbon structure of the braiding: it is a twist,
`θ_(V ⊗ W) = (θ_V ⊗ θ_W) ∘ c_(W,V) ∘ c_(V,W)`, compatible with duals. -/
theorem isRibbon_twist : TensorCat.IsRibbon (ribbonCategory d hd B hsymm hroot φ hφ).twist :=
  (ribbonCategory d hd B hsymm hroot φ hφ).isRibbon

/-- **The braiding and the twist are the only pair with their values**: a pair of a braiding of
the monoidal category `Rep_ħ^fd(G)` with the values of the braiding of `q^B` on highest weight
vectors and of a ribbon structure for it with the values of the ribbon structure of `φ` is the
pair of the braiding and the twist of the category. -/
theorem eq_of_isRibbonPair
    (R : BraidedCategory (FreeLusztigRep G ℂ⟦X⟧ formalParameter) ×
      (𝟭 (FreeLusztigRep G ℂ⟦X⟧ formalParameter) ≅ 𝟭 _))
    (hR : IsRibbonPair (ribbonDatum d hd B hsymm hroot φ hφ) R) :
    R = ((ribbonCategory d hd B hsymm hroot φ hφ).braided,
      (ribbonCategory d hd B hsymm hroot φ hφ).twist) :=
  (ribbonStructure (ribbonDatum d hd B hsymm hroot φ hφ)).2.2 R hR

/-- **The braiding is the only one with its values**: a braiding of the monoidal category
`Rep_ħ^fd(G)` that sends `v ⊗ w` to `q^B (x, y) • w ⊗ v` for every highest weight vector `v` of
degree `x` and every vector `w` of degree `y` is the braiding of the category. -/
theorem braided_unique (c : BraidedCategory (FreeLusztigRep G ℂ⟦X⟧ formalParameter))
    (hc : FreeLusztigRep.IsRMatrixBraiding (ribbonDatum d hd B hsymm hroot φ hφ)) :
    c = (ribbonCategory d hd B hsymm hroot φ hφ).braided :=
  (ribbonDatum d hd B hsymm hroot φ hφ).isRMatrixBraiding_unique two_ne_zero_formal
    formalParameter_pow_ne_one c (ribbonCategory d hd B hsymm hroot φ hφ).braided hc
    (isRMatrixBraiding_and_isRibbonTwist d hd B hsymm hroot φ hφ).1

/-- **The twist is the only one with its values**: a natural automorphism of the identity
functor of `Rep_ħ^fd(G)` that multiplies every highest weight vector of degree `x` by
`(-1) ^ φ(x) * q^B (x, x + 2ρ)` is the twist of the category. -/
theorem twist_unique (θ : 𝟭 (FreeLusztigRep G ℂ⟦X⟧ formalParameter) ≅ 𝟭 _)
    (hθ : ∀ V : FreeLusztigRep G ℂ⟦X⟧ formalParameter,
      (ribbonDatum d hd B hsymm hroot φ hφ).IsTwistAt V.obj (θ.hom.app V).hom.1) :
    θ = (ribbonCategory d hd B hsymm hroot φ hφ).twist :=
  FreeLusztigRep.natIso_eq_of_isDomain two_ne_zero_formal formalParameter_pow_ne_one θ
    (ribbonCategory d hd B hsymm hroot φ hφ).twist
    (fun x => (((-1) ^ (φ x).val *
      (ribbonDatum d hd B hsymm hroot φ hφ).bicharacter x (x + G.twoRho) : ℂ⟦X⟧ˣ) : ℂ⟦X⟧))
    hθ (isRMatrixBraiding_and_isRibbonTwist d hd B hsymm hroot φ hφ).2.2

/-- **The braiding is the R-matrix braiding**: the braiding of the category is the restriction
to `V ⊗ W` of the braiding of the generic fibres over the field of fractions of `ℂ⟦ħ⟧`, the
composite of the quasi-R-matrix, the multiplication by `q^B` and the exchange of the factors. -/
theorem braided_eq_braidedCategory :
    (ribbonCategory d hd B hsymm hroot φ hφ).braided =
      FreeLusztigRep.braidedCategory formalParameter_pow_ne_one
        (ReductiveDatum.isBraidingForm_zpow (formalRoot_zpow hd) hroot hsymm) :=
  (braided_unique d hd B hsymm hroot φ hφ _ fun V W _ _ _ _ hv hw hE =>
    FreeLusztigRep.braidedCategory_hom_tmul_zpow_of_forall_E_eq_zero formalParameter_pow_ne_one
      (formalRoot_zpow hd) hsymm hroot V W hv (fun i => hE i 1 one_ne_zero) hw).symm

/-- **The twist is the twist of the pivotal structure**: the twist of the category is the
natural automorphism `θ` with `ψ_V = u_V ∘ θ_V`, where `ψ_V : V ≅ V**` is the pivotal
isomorphism of `φ`, the action of `K_2ρ` multiplied by the sign `(-1) ^ φ`, and `u_V` is the
Drinfeld morphism of the braiding of the category. -/
theorem twist_eq_twist :
    (ribbonCategory d hd B hsymm hroot φ hφ).twist =
      (letI : BraidedCategory (FreeLusztigRep G ℂ⟦X⟧ formalParameter) :=
         (ribbonCategory d hd B hsymm hroot φ hφ).braided
       FreeLusztigRep.twist (k := ℂ⟦X⟧) (q := formalParameter) φ hφ) := by
  refine (twist_unique d hd B hsymm hroot φ hφ _ fun V x v hv hE => ?_).symm
  have h := FreeLusztigRep.twist_braidedCategory_hom_app_apply_zpow formalParameter_pow_ne_one
    (formalRoot_zpow hd) hsymm hroot φ hφ V hv (fun i => hE i 1 one_ne_zero)
  rw [← braided_eq_braidedCategory d hd B hsymm hroot φ hφ] at h
  exact h

end Category

section Form

/-- The law asked of the form holds for every form that is invariant under the simple
reflections `s_i x = x - ⟨x, α_i^∨⟩ α_i` and has `B(α_i, α_i) = α_i · α_i`, written for its
multiple `d B`: the Weyl-invariant forms that restrict to the symmetrized Cartan matrix are
admitted. -/
theorem hroot_of_reflection_invariant {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (d : ℤ) (B : Λ →+ Λ →+ ℤ)
    (hinv : ∀ (i : I) (x y : Λ),
      B (x - G.coroot i x • G.root i) (y - G.coroot i y • G.root i) = B x y)
    (hnorm : ∀ i, B (G.root i) (G.root i) = d * (2 * G.cartan.d i)) (x : Λ) (i : I) :
    B x (G.root i) = d * G.rootPairing i x := by
  have h := hinv i x (G.root i)
  rw [G.coroot_root, G.cartan.cartan_diag, two_smul, sub_add_cancel_left, map_neg, map_sub,
    AddMonoidHom.sub_apply, map_zsmul, AddMonoidHom.smul_apply, hnorm, smul_eq_mul] at h
  have h2 : (2 : ℤ) * B x (G.root i) = 2 * (d * G.rootPairing i x) := by
    rw [ReductiveDatum.rootPairing, AddMonoidHom.smul_apply, smul_eq_mul]
    linear_combination (-1 : ℤ) * h
  exact mul_left_cancel₀ two_ne_zero h2

/-- For a semisimple group, where a multiple of every weight is a sum of simple roots, the law
asked of the form is the source's: every form with `B(α_j, α_i) = α_i · α_j`, written for its
multiple `d B`, satisfies it. -/
theorem hroot_of_root_of_span {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ]
    [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (G : ReductiveDatum I Λ) (d : ℤ) (B : Λ →+ Λ →+ ℤ)
    (hspan : ∀ x : Λ, ∃ n : ℤ, n ≠ 0 ∧ n • x ∈ AddSubgroup.closure (Set.range G.root))
    (hB : ∀ i j, B (G.root j) (G.root i) = d * ((G.cartan.d i : ℤ) * G.cartan.cartan i j))
    (x : Λ) (i : I) : B x (G.root i) = d * G.rootPairing i x := by
  obtain ⟨n, hn, hx⟩ := hspan x
  have key : Set.EqOn (B.flip (G.root i)) ((d • G.rootPairing i : Λ →+ ℤ))
      (AddSubgroup.closure (Set.range G.root)) := by
    refine AddMonoidHom.eqOn_closure ?_
    rintro _ ⟨j, rfl⟩
    rw [AddMonoidHom.flip_apply, AddMonoidHom.smul_apply, G.rootPairing_root, hB, smul_eq_mul]
  have h := key hx
  rw [AddMonoidHom.flip_apply, AddMonoidHom.smul_apply, map_zsmul, AddMonoidHom.smul_apply,
    map_zsmul, smul_eq_mul, smul_eq_mul, smul_eq_mul, mul_left_comm] at h
  exact mul_left_cancel₀ hn h

/-- The symmetric form `B(x, y) = 2 x₁ y₁` on the weight lattice `ℤ × ℤ` of `GL₂`. -/
def gl2Form : ℤ × ℤ →+ ℤ × ℤ →+ ℤ :=
  AddMonoidHom.mk' (fun x => (AddMonoidHom.mulLeft (2 * x.1)).comp (AddMonoidHom.fst ℤ ℤ))
    fun x y => AddMonoidHom.ext fun z => by
      simp only [AddMonoidHom.coe_comp, Function.comp_apply, AddMonoidHom.coe_fst,
        AddMonoidHom.coe_mulLeft, AddMonoidHom.add_apply, Prod.fst_add]
      ring

/-- The form `2 x₁ y₁` on the weight lattice of `GL₂` is symmetric and has the value
`α · α = 2` on the simple root `α = (1, -1)`, which is all that the source writes, and it does
not satisfy the law asked here of the form with `d = 1`: it is not invariant under the
reflection, and it is not admitted. -/
theorem gl2Form_symm_and_root_and_not_hroot :
    (∀ x y, gl2Form x y = gl2Form y x) ∧ gl2Form (gl2.root 0) (gl2.root 0) = 2 ∧
      ¬ ∀ (x : ℤ × ℤ) (i : Fin 1), gl2Form x (gl2.root i) = 1 * gl2.rootPairing i x := by
  refine ⟨fun x y => ?_, by decide, fun h => ?_⟩
  · change 2 * x.1 * y.1 = 2 * y.1 * x.1
    ring
  · exact absurd (h (0, 1) 0) (by decide)

end Form

section Examples

open MonoidalCategory TensorProduct

/-- The determinant character of `GL₂` over `ℂ⟦ħ⟧`, of rank one in the degree `(1, 1)`, is an
object of `Rep_ħ^fd(GL₂)`, on which `K_μ` acts by `exp (μ (1, 1) ħ)`. -/
theorem gl2_det (d : ℤ) (hd : d ≠ 0) (B : ℤ × ℤ →+ ℤ × ℤ →+ ℤ) (hsymm : ∀ x y, B x y = B y x)
    (hroot : ∀ (x : ℤ × ℤ) (i : Fin 1), B x (gl2.root i) = d * gl2.rootPairing i x)
    (φ : ℤ × ℤ →+ ZMod 2) (hφ : ∀ i, φ (gl2.root i) = 0) (μ : ℤ × ℤ →+ ℤ) (v : ℂ⟦X⟧) :
    (∃ V : (ribbonCategory d hd B hsymm hroot φ hφ).Obj, V.obj =
        LusztigRep.ofCharacter gl2 ℂ⟦X⟧ formalParameter (x := (1, 1)) (fun _ => rfl) ℂ⟦X⟧) ∧
      (LusztigRep.ofCharacter gl2 ℂ⟦X⟧ formalParameter (x := (1, 1)) (fun _ => rfl) ℂ⟦X⟧).ρ
        (K gl2.latticeDatum ℂ⟦X⟧ formalParameter μ) v =
          rescale ((μ (1, 1) : ℤ) : ℂ) (exp ℂ) • v := by
  refine ⟨exists_obj_eq_ofCharacter d hd B hsymm hroot φ hφ _, ?_⟩
  rw [← val_formalParameter_zpow]
  refine (LusztigRep.ofCharacter gl2 ℂ⟦X⟧ formalParameter (x := (1, 1)) (fun _ => rfl)
    ℂ⟦X⟧).K_apply μ (1, 1) v ?_
  change v ∈ singleDegree ℂ⟦X⟧ ℂ⟦X⟧ ((1, 1) : ℤ × ℤ) (1, 1)
  rw [singleDegree_self]
  exact Submodule.mem_top

/-- The law of the form of `SL₂` of Example 1.19 of the source: `B(x, y) = x y / 2` with
`d = 2`, whose multiple `d B` is the product of integers. -/
theorem sl2_hroot (x : ℤ) (i : Fin 1) :
    AddMonoidHom.mul x (sl2.root i) = 2 * sl2.rootPairing i x := by
  change x * 2 = 2 * (((1 : ℕ) : ℤ) • x)
  rw [Nat.cast_one, one_smul, mul_comm]

/-- Every homomorphism `φ : ℤ → ℤ/2` vanishes on the simple root `2` of `SL₂`. -/
theorem sl2_hφ (φ : ℤ →+ ZMod 2) (i : Fin 1) : φ (sl2.root i) = 0 := by
  change φ (1 + 1) = 0
  rw [map_add]
  exact CharTwo.add_self_eq_zero _

/-- The ribbon category `Rep_ħ^fd(SL₂)` of Example 1.19 of the source over `ℂ⟦ħ⟧`: `d = 2`,
`B(x, y) = x y / 2`, so that the image of `q^(1/2)` is `exp (ħ / 2)`, and a homomorphism
`φ : ℤ → ℤ/2`. -/
noncomputable abbrev sl2Cat (φ : ℤ →+ ZMod 2) : TensorCat.LinearRibbonCat ℂ⟦X⟧ :=
  ribbonCategory (G := sl2) 2 two_ne_zero AddMonoidHom.mul (fun x y => mul_comm x y) sl2_hroot φ
    (sl2_hφ φ)

/-- The vector representation of `SL₂` over `ℂ⟦ħ⟧`, the Weyl module of highest weight `1`, is
an object of `Rep_ħ^fd(SL₂)`, free of rank two; for the identity coweight `μ`, the element
`K_μ` multiplies its basis vector `e_0` by `exp ħ` and `e_1` by `exp (-ħ)`. -/
theorem sl2_weyl_one (φ : ℤ →+ ZMod 2) :
    (∃ V : (sl2Cat φ).Obj, V.obj = LusztigRep.weyl sl2 ℂ⟦X⟧ formalParameter 1 1 rfl) ∧
      (LusztigRep.weyl sl2 ℂ⟦X⟧ formalParameter 1 1 rfl).ρ
        (K sl2.latticeDatum ℂ⟦X⟧ formalParameter (AddMonoidHom.id ℤ)) (Pi.single 0 1) =
          exp ℂ • (Pi.single 0 1 : Fin 2 → ℂ⟦X⟧) ∧
      (LusztigRep.weyl sl2 ℂ⟦X⟧ formalParameter 1 1 rfl).ρ
        (K sl2.latticeDatum ℂ⟦X⟧ formalParameter (AddMonoidHom.id ℤ)) (Pi.single 1 1) =
          evalNegHom (exp ℂ) • (Pi.single 1 1 : Fin 2 → ℂ⟦X⟧) := by
  refine ⟨exists_obj_eq_weyl _ _ _ _ _ _ _ 1 1 rfl, ?_, ?_⟩
  · refine ((LusztigRep.weyl sl2 ℂ⟦X⟧ formalParameter 1 1 rfl).K_apply (AddMonoidHom.id ℤ) 1 _
      (sl2.single_mem_weylDegree ℂ⟦X⟧ 1 1 0 1)).trans ?_
    rw [AddMonoidHom.id_apply, zpow_one]
    rfl
  · refine ((LusztigRep.weyl sl2 ℂ⟦X⟧ formalParameter 1 1 rfl).K_apply (AddMonoidHom.id ℤ) (-1) _
      (sl2.single_mem_weylDegree ℂ⟦X⟧ 1 1 1 1)).trans ?_
    rw [AddMonoidHom.id_apply, zpow_neg_one]
    rfl

/-- For these data `q^B (1, 1)` is the image `exp (ħ / 2)` of `q^(1/2)`. -/
theorem sl2_bicharacter (φ : ℤ →+ ZMod 2) :
    (ribbonDatum (G := sl2) 2 two_ne_zero AddMonoidHom.mul (fun x y => mul_comm x y) sl2_hroot φ
      (sl2_hφ φ)).bicharacter 1 1 = expHom (Multiplicative.ofAdd ((2 : ℂ)⁻¹)) := by
  change formalRoot 2 ^ ((1 : ℤ) * 1) = _
  rw [mul_one, zpow_one, formalRoot_eq_expHom]
  rfl

/-- The vector representation of `SL₂` over `ℂ⟦ħ⟧`, free of rank two with the basis `v₊ = e_0`,
`v₋ = e_1`, as an object of the category. -/
noncomputable def sl2Vect (φ : ℤ →+ ZMod 2) : (sl2Cat φ).Obj :=
  FreeLusztigRep.sl2Vect ℂ⟦X⟧ formalParameter

/-- **Example 1.19 of the source over `ℂ⟦ħ⟧`**: the braiding of `Rep_ħ^fd(SL₂)` on the tensor
square of the vector representation multiplies `v₊ ⊗ v₊` by `exp (ħ / 2)` and sends `v₋ ⊗ v₊`
to `exp (-ħ / 2) (v₊ ⊗ v₋ + (exp ħ - exp (-ħ)) v₋ ⊗ v₊)`. -/
theorem sl2_braiding_tmul (φ : ℤ →+ ZMod 2) :
    (β_ (sl2Vect φ) (sl2Vect φ)).hom.hom.1
        ((Pi.single 0 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (Pi.single 0 1 : Fin 2 → ℂ⟦X⟧)) =
      rescale ((2 : ℂ)⁻¹) (exp ℂ) •
        ((Pi.single 0 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (Pi.single 0 1 : Fin 2 → ℂ⟦X⟧)) ∧
    (β_ (sl2Vect φ) (sl2Vect φ)).hom.hom.1
        ((Pi.single 1 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (Pi.single 0 1 : Fin 2 → ℂ⟦X⟧)) =
      rescale (-(2 : ℂ)⁻¹) (exp ℂ) •
        ((Pi.single 0 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (Pi.single 1 1 : Fin 2 → ℂ⟦X⟧) +
          (exp ℂ - evalNegHom (exp ℂ)) •
            (Pi.single 1 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (Pi.single 0 1 : Fin 2 → ℂ⟦X⟧)) := by
  let : BraidedCategory (FreeLusztigRep sl2 ℂ⟦X⟧ formalParameter) := (sl2Cat φ).braided
  have hc := (isRMatrixBraiding_and_isRibbonTwist (G := sl2) 2 two_ne_zero AddMonoidHom.mul
    (fun x y => mul_comm x y) sl2_hroot φ (sl2_hφ φ)).1
  have h := FreeLusztigRep.IsRMatrixBraiding.braiding_sl2Vector_tmul _ hc
  replace h := And.intro h.2.2.2 h.2.1
  have h1 : ((((ribbonDatum (G := sl2) 2 two_ne_zero AddMonoidHom.mul (fun x y => mul_comm x y)
      sl2_hroot φ (sl2_hφ φ)).bicharacter 1 1)⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) =
      rescale (-(2 : ℂ)⁻¹) (exp ℂ) := by
    rw [sl2_bicharacter]
    rfl
  have h2 : ((((ribbonDatum (G := sl2) 2 two_ne_zero AddMonoidHom.mul (fun x y => mul_comm x y)
      sl2_hroot φ (sl2_hφ φ)).bicharacter 1 1)⁻¹ : ℂ⟦X⟧ˣ) : ℂ⟦X⟧) * (formalParameter : ℂ⟦X⟧) =
      rescale ((2 : ℂ)⁻¹) (exp ℂ) := by
    rw [sl2_bicharacter, ← expHom_one, ← map_inv, ← Units.val_mul, ← map_mul, ← ofAdd_neg,
      ← ofAdd_add]
    norm_num
    rfl
  rw [h2, h1] at h
  exact h

/-- The braiding of `Rep_ħ^fd(SL₂)` is not the exchange of the factors: on the tensor square of
the vector representation the two differ, as `exp (ħ / 2) ≠ 1`. -/
theorem sl2_braiding_ne_comm (φ : ℤ →+ ZMod 2) :
    (β_ (sl2Vect φ) (sl2Vect φ)).hom.hom.1 ≠
      (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap := by
  intro h
  have h1 := (ribbonDatum (G := sl2) 2 two_ne_zero AddMonoidHom.mul (fun x y => mul_comm x y)
    sl2_hroot φ (sl2_hφ φ)).bicharacter_eq_one_of_isBraidingAt_comm
      (h ▸ (isRMatrixBraiding_and_isRibbonTwist (G := sl2) 2 two_ne_zero AddMonoidHom.mul
        (fun x y => mul_comm x y) sl2_hroot φ (sl2_hφ φ)).1 (sl2Vect φ) (sl2Vect φ))
  rw [sl2_bicharacter] at h1
  have h2 := congrArg (coeff 1) h1
  change coeff 1 (rescale ((2 : ℂ)⁻¹) (exp ℂ)) = coeff 1 1 at h2
  rw [coeff_rescale, coeff_exp, coeff_one, if_neg one_ne_zero] at h2
  norm_num at h2

/-- The twist of `Rep_ħ^fd(SL₂)` multiplies the vector representation by
`(-1) ^ φ(1) * exp (3 ħ / 2)`. -/
theorem sl2_twist_app (φ : ℤ →+ ZMod 2) :
    ((sl2Cat φ).twist.hom.app (sl2Vect φ)).hom.1 =
      ((-1 : ℂ⟦X⟧) ^ (φ 1).val * rescale ((3 : ℂ) / 2) (exp ℂ)) • LinearMap.id := by
  let : BraidedCategory (FreeLusztigRep sl2 ℂ⟦X⟧ formalParameter) := (sl2Cat φ).braided
  have h := FreeLusztigRep.IsRibbonTwist.app_sl2Vector _ _
    (isRMatrixBraiding_and_isRibbonTwist (G := sl2) 2 two_ne_zero AddMonoidHom.mul
      (fun x y => mul_comm x y) sl2_hroot φ (sl2_hφ φ)).2
  rw [sl2_bicharacter, ← map_pow, ← ofAdd_nsmul, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_neg, Units.val_one] at h
  refine h.trans ?_
  congr 2
  change rescale ((3 : ℕ) • (2 : ℂ)⁻¹) (exp ℂ) = _
  norm_num

/-- The structure depends on `φ`: for `SL₂` the twists of the zero homomorphism and of the
reduction modulo `2` multiply the highest weight vector of the vector representation by
`exp (3 ħ / 2)` and by `-exp (3 ħ / 2)`, which are different. -/
theorem sl2_twist_ne :
    ((sl2Cat 0).twist.hom.app (sl2Vect 0)).hom.1 (Pi.single 0 1) ≠
      ((sl2Cat (Int.castAddHom (ZMod 2))).twist.hom.app
        (sl2Vect (Int.castAddHom (ZMod 2)))).hom.1 (Pi.single 0 1) := by
  intro h
  rw [sl2_twist_app 0, sl2_twist_app (Int.castAddHom (ZMod 2))] at h
  have h3 : ((0 : ℤ →+ ZMod 2) 1).val = 0 := rfl
  have h4 : ((Int.castAddHom (ZMod 2)) 1).val = 1 := rfl
  have h2 : (-1 : ℂ⟦X⟧) ^ ((0 : ℤ →+ ZMod 2) 1).val * rescale ((3 : ℂ) / 2) (exp ℂ) * 1 =
      (-1 : ℂ⟦X⟧) ^ ((Int.castAddHom (ZMod 2)) 1).val * rescale ((3 : ℂ) / 2) (exp ℂ) * 1 :=
    congrFun h 0
  rw [h3, h4, pow_zero, pow_one, one_mul, mul_one, mul_one, neg_one_mul] at h2
  have h5 := congrArg constantCoeff h2
  rw [map_neg, ← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_exp] at h5
  norm_num at h5

end Examples

end FormalLusztigRep

end QuantumGroup
