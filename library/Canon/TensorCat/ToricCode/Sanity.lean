/-
Tests for the toric code and the three-fermion category.
-/
import Canon.TensorCat.ToricCode
import Canon.TensorCat.ToricCode.Rigid
import Canon.TensorCat.DrinfeldCenter.Rigid
import Canon.TensorCat.SimpleGroup
import Canon.TensorCat.Functor
import Canon.TensorCat.GaussSum
import Canon.TensorCat.PivotalTwist
import Canon.TensorCat.Prime
import Canon.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.GaussSum
import Canon.Lemmas.TensorCat.SimpleGroup
import Canon.Lemmas.TensorCat.VecG.CenterLift
import Canon.Lemmas.TensorCat.VecG.KleinPrime
import Canon.Lemmas.TensorCat.VecG.Modular
import Canon.Lemmas.TensorCat.VecG.SVecBridge
import Canon.Lemmas.TensorCat.VecG.SuperModels
import Canon.Lemmas.TensorCat.VecG.ToricCenter
import Canon.Lemmas.TensorCat.VecG.ToricModular
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Tests for the toric code and the three-fermion category

Both categories are the vector spaces graded by `ℤ/2 × ℤ/2` with a braiding and a twist given
by a sign; the tests recover the modular data that the source lists for each of them.

* The toric code: four simple objects `1`, `m`, `e`, `ε` up to isomorphism, of degrees
  `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)`, with fusion rules given by the group law; the nine
  braiding scalars of the source (`toricCode_braiding_values`), which the exchange of `e`
  and `m` turns into those of the reverse braiding (`toricCode_braiding_swap`), and its
  trivial F-matrices (`toricCode_associator_values`); twists `1, 1, 1, -1` and double
  braiding `-1` between `e` and `m` (`toricCode_exists_anyons`).  Its twist is a balancing
  (`toricCode_isTwist`); with it the toric code is modular, all dimensions are `1`, the total
  dimension is `4` and the central charge is `1`, that is `c = 0` modulo `8`
  (`toricCode_modular_data`); the S-matrix has the entries `(-1)^(a b' + a' b)`
  (`toricCode_sMatrix`); its twist is the only one for which it is modular with positive
  dimensions (`toricCode_eq_twist_of_isPositiveTwist`); it is a prime modular category
  (`toricCode_isPrimeModular`); it is a minimal extension of the category of super vector
  spaces; and it is braided equivalent to the Drinfeld centre of the vector spaces graded by
  `ℤ/2`, the category of the quantum double of `ℤ/2`
  (`toricCode_isBraidedEquivalent_drinfeldCenter`), whose twist, that of the pivotal structure
  of the centre, has the same values.
* The three-fermion category: the same fusion rules and trivial F-matrices, the nine braiding
  scalars of the source (`threeFermion_braiding_values`), which the exchange of `e` and `m`
  turns into those of the reverse braiding (`threeFermion_braiding_swap`), the braiding `-1`
  of each of `e`, `m`, `ε` with itself, the double braiding `-1` of any two of them, and the
  modular data: all dimensions `1`, twists `1, -1, -1, -1`, total dimension `4`, central
  charge `-1`, that is `c = 4` modulo `8`, and the S-matrix of the toric code.  It is a prime
  modular category and a minimal extension of the category of super vector spaces as well,
  and the two categories are not braided equivalent.
-/

namespace TensorCat

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

namespace ToricCodeSanity

open CategoryTheory MonoidalCategory groupCohomology

section ToricCode

/-- The braiding scalar of the toric code, as a complex number, is the sign `(-1)^(a b')`. -/
theorem toricCode_cocycle_apply (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    ((ToricCode.cocycle.1.2 x y : ℂˣ) : ℂ) =
      ((ToricCode.sign (Multiplicative.toAdd x) (Multiplicative.toAdd y) : ℤˣ) : ℤ) :=
  rfl

/-- The 3-cocycle of the toric code is trivial: its F-matrices are `1`. -/
theorem toricCode_cocycle_fst : ToricCode.cocycle.1.1 = 1 :=
  rfl

/-- The twist of the toric code is the twist of the graded vector spaces for its braiding: a
homogeneous vector of degree `g` is multiplied by the braiding scalar of `g` with itself. -/
theorem toricCode_twist_eq : ToricCode.twist = VecG.twist ToricCode.cocycle :=
  rfl

/-- The twist of the toric code is a balancing: `θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}`
for all objects `X` and `Y`. -/
theorem toricCode_isTwist : IsTwist ToricCode.twist :=
  VecG.isTwist_twist ToricCode.cocycle

/-- The nine braiding scalars of the source, for `e = (0, 1)`, `m = (1, 0)` and
`ε = (1, 1)`: `R_{ε,ε} = -1`, `R_{e,m} = 1`, `R_{m,e} = -1`, `R_{e,e} = R_{m,m} = 1`,
`R_{ε,m} = 1`, `R_{m,ε} = -1`, `R_{e,ε} = 1` and `R_{ε,e} = -1`. -/
theorem toricCode_sign_values :
    ToricCode.sign (1, 1) (1, 1) = -1 ∧ ToricCode.sign (0, 1) (1, 0) = 1 ∧
      ToricCode.sign (1, 0) (0, 1) = -1 ∧ ToricCode.sign (0, 1) (0, 1) = 1 ∧
      ToricCode.sign (1, 0) (1, 0) = 1 ∧ ToricCode.sign (1, 1) (1, 0) = 1 ∧
      ToricCode.sign (1, 0) (1, 1) = -1 ∧ ToricCode.sign (0, 1) (1, 1) = 1 ∧
      ToricCode.sign (1, 1) (0, 1) = -1 := by
  decide

/-- The braiding scalars of the source as braidings of the toric code.  The braiding of the
line of degree `s` with the line of degree `t` is a scalar `R s t`, the entry of its matrix in
the bases of the basis vectors, and for `e = (0, 1)`, `m = (1, 0)` and `ε = (1, 1)` these
scalars are the nine of the source: `R_{ε,ε} = -1`, `R_{e,m} = 1`, `R_{m,e} = -1`,
`R_{e,e} = R_{m,m} = 1`, `R_{ε,m} = 1`, `R_{m,ε} = -1`, `R_{e,ε} = 1` and `R_{ε,e} = -1`. -/
theorem toricCode_braiding_values :
    ∃ R : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℂ,
      (∀ s t p q, VecG.mat (β_ (VecG.single ℂ _ (Multiplicative.ofAdd s) : ToricCode.1)
        (VecG.single ℂ _ (Multiplicative.ofAdd t) : ToricCode.1)).hom p q = R s t) ∧
      R (1, 1) (1, 1) = -1 ∧ R (0, 1) (1, 0) = 1 ∧ R (1, 0) (0, 1) = -1 ∧
      R (0, 1) (0, 1) = 1 ∧ R (1, 0) (1, 0) = 1 ∧ R (1, 1) (1, 0) = 1 ∧
      R (1, 0) (1, 1) = -1 ∧ R (0, 1) (1, 1) = 1 ∧ R (1, 1) (0, 1) = -1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := toricCode_sign_values
  refine ⟨fun s t => ((ToricCode.sign s t : ℤˣ) : ℤ), fun s t p q => rfl, ?_⟩
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Exchanging the names `e` and `m` reverses the braiding of the toric code: the braiding
scalar of the lines of degrees `(b, a)` and `(b', a')` is that of the lines of degrees
`(a', b')` and `(a, b)`, taken in the other order.  In these scalars the reverse braiding is
the braiding with `e` and `m` exchanged. -/
theorem toricCode_braiding_swap (s t : ZMod 2 × ZMod 2) (p q p' q') :
    VecG.mat (β_ (VecG.single ℂ _ (Multiplicative.ofAdd s.swap) : ToricCode.1)
        (VecG.single ℂ _ (Multiplicative.ofAdd t.swap) : ToricCode.1)).hom p q =
      VecG.mat (β_ (VecG.single ℂ _ (Multiplicative.ofAdd t) : ToricCode.1)
        (VecG.single ℂ _ (Multiplicative.ofAdd s) : ToricCode.1)).hom p' q' := by
  have h : ∀ s t : ZMod 2 × ZMod 2, ToricCode.sign s.swap t.swap = ToricCode.sign t s := by
    decide
  change (((ToricCode.sign s.swap t.swap : ℤˣ) : ℤ) : ℂ) =
    (((ToricCode.sign t s : ℤˣ) : ℤ) : ℂ)
  rw [h]

/-- The F-matrices of the toric code are trivial: the associator of three lines, a map of
one-dimensional graded vector spaces, has the matrix entry `1` in the bases of the basis
vectors. -/
theorem toricCode_associator_values (s t u : ZMod 2 × ZMod 2) (p q) :
    VecG.mat (α_ (VecG.single ℂ _ (Multiplicative.ofAdd s) : ToricCode.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd t) : ToricCode.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd u) : ToricCode.1)).hom p q = 1 := by
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := q
  have h : VecG.mat (α_ (VecG.single ℂ _ (Multiplicative.ofAdd s) : ToricCode.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd t) : ToricCode.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd u) : ToricCode.1)).hom
        ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) =
      ((1 : ℂˣ) : ℂ) := rfl
  rw [h, Units.val_one]

/-- The sign of an element paired with itself is `-1` for `ε = (1, 1)` and `1` for the three
other elements: the twists `1, 1, 1, -1`. -/
theorem toricCode_sign_self :
    ∀ t : ZMod 2 × ZMod 2, ToricCode.sign t t = if t = (1, 1) then -1 else 1 := by
  decide

/-- The product of the signs of two elements `(a, b)` and `(a', b')` in the two orders is
`(-1)^(a b' + a' b)`. -/
theorem toricCode_sign_mul_sign :
    ∀ s t : ZMod 2 × ZMod 2, ToricCode.sign s t * ToricCode.sign t s =
      if s.1 * t.2 + t.1 * s.2 = 0 then 1 else -1 := by
  decide

/-- Only zero has sign product `1` in the two orders with every element. -/
theorem toricCode_sign_nondegenerate :
    ∀ s : ZMod 2 × ZMod 2,
      (∀ t, ToricCode.sign s t * ToricCode.sign t s = 1) → s = 0 := by
  decide

/-- The signs of the elements paired with themselves add up to `2`. -/
theorem toricCode_sum_sign_self :
    ∑ t : ZMod 2 × ZMod 2, ((ToricCode.sign t t : ℤˣ) : ℤ) = 2 := by
  decide

/-- The braiding scalar of an element with itself is `-1` for `ε = (1, 1)` and `1` for the
three other elements. -/
theorem toricCode_cocycle_self (t : ZMod 2 × ZMod 2) :
    ((ToricCode.cocycle.1.2 (Multiplicative.ofAdd t) (Multiplicative.ofAdd t) : ℂˣ) : ℂ) =
      if t = (1, 1) then -1 else 1 := by
  rw [toricCode_cocycle_apply]
  change (((ToricCode.sign t t : ℤˣ) : ℤ) : ℂ) = _
  rw [toricCode_sign_self t]
  split_ifs <;> simp

/-- The double braiding scalar of the elements `(a, b)` and `(a', b')` is
`(-1)^(a b' + a' b)`. -/
theorem toricCode_cocycle_mul_cocycle (s t : ZMod 2 × ZMod 2) :
    ((ToricCode.cocycle.1.2 (Multiplicative.ofAdd s) (Multiplicative.ofAdd t) *
      ToricCode.cocycle.1.2 (Multiplicative.ofAdd t) (Multiplicative.ofAdd s) : ℂˣ) : ℂ) =
      if s.1 * t.2 + t.1 * s.2 = 0 then 1 else -1 := by
  rw [Units.val_mul, toricCode_cocycle_apply, toricCode_cocycle_apply]
  change (((ToricCode.sign s t : ℤˣ) : ℤ) : ℂ) * (((ToricCode.sign t s : ℤˣ) : ℤ) : ℂ) = _
  rw [← Int.cast_mul, ← Units.val_mul, toricCode_sign_mul_sign s t]
  split_ifs <;> simp

/-- Only the trivial element has double braiding scalar `1` with every element. -/
theorem toricCode_cocycle_nondegenerate (g : Multiplicative (ZMod 2 × ZMod 2))
    (hg : ∀ h, ToricCode.cocycle.1.2 g h * ToricCode.cocycle.1.2 h g = 1) : g = 1 := by
  have h0 : Multiplicative.toAdd g = 0 := toricCode_sign_nondegenerate _ fun t => by
    have h := hg (Multiplicative.ofAdd t)
    have hinj : Function.Injective (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) :=
      Units.map_injective (f := (Int.castRingHom ℂ : ℤ →* ℂ)) Int.cast_injective
    apply hinj
    rw [map_mul, map_one]
    exact h
  exact h0

/-- The anyons of the toric code: four simple objects indexed by `ℤ/2 × ℤ/2`, with `e` of
index `(0, 1)`, `m` of index `(1, 0)` and `ε` of index `(1, 1)`.  Every simple object is
isomorphic to exactly one of them; the tensor product adds indices; the anyon of index
`(0, 0)` is the unit object; the twists are `1, 1, 1, -1`, the fermion being `ε`; the braiding
of each anyon with itself is the same sign; and the double braiding of `e` and `m` is `-1`. -/
theorem toricCode_exists_anyons :
    ∃ X : ZMod 2 × ZMod 2 → ToricCode.1,
      (∀ t, Simple (X t)) ∧
      (∀ Y : ToricCode.1, Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ ToricCode.1) ∧
      (∀ t, ToricCode.twist.hom.app (X t) = (if t = (1, 1) then (-1 : ℂ) else 1) • 𝟙 (X t)) ∧
      (∀ t, (β_ (X t) (X t)).hom = (if t = (1, 1) then (-1 : ℂ) else 1) • 𝟙 (X t ⊗ X t)) ∧
      (β_ (X (0, 1)) (X (1, 0))).hom ≫ (β_ (X (1, 0)) (X (0, 1))).hom =
        (-1 : ℂ) • 𝟙 (X (0, 1) ⊗ X (1, 0)) := by
  have hx := VecG.isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)
  refine ⟨fun t => VecG.single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)
    (Multiplicative.ofAdd t), fun t => hx.1 _, fun Y hY => ?_, fun s t => ?_, ⟨Iso.refl _⟩,
    fun t => ?_, fun t => ?_, ?_⟩
  · obtain ⟨g, hg, huniq⟩ := hx.2.1 Y hY
    exact ⟨Multiplicative.toAdd g, hg, fun t ht => by
      rw [← huniq (Multiplicative.ofAdd t) ht]
      rfl⟩
  · obtain ⟨e⟩ := hx.2.2.1 (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)
    exact ⟨e.symm⟩
  · have h := VecG.twist_hom_app_single ToricCode.cocycle (Multiplicative.ofAdd t)
    rw [toricCode_cocycle_self t] at h
    exact h
  · have h := VecG.braiding_single_self ToricCode.cocycle (Multiplicative.ofAdd t)
    rw [toricCode_cocycle_self t] at h
    exact h
  · have h := VecG.braiding_single_comp_braiding_single ToricCode.cocycle
      (Multiplicative.ofAdd (0, 1)) (Multiplicative.ofAdd (1, 0))
    rw [toricCode_cocycle_mul_cocycle, if_neg (by decide)] at h
    exact h

/-- The toric code has a boson: a simple object other than the unit object whose braiding
with itself is the identity. -/
theorem toricCode_exists_boson :
    ∃ E : ToricCode.1, Simple E ∧ IsEmpty (E ≅ 𝟙_ ToricCode.1) ∧
      (β_ E E).hom = 𝟙 (E ⊗ E) := by
  obtain ⟨X, h1, h2, -, ⟨i0⟩, -, h5, -⟩ := toricCode_exists_anyons
  refine ⟨X (1, 0), h1 _, ⟨fun e => ?_⟩, ?_⟩
  · obtain ⟨t, -, huniq⟩ := h2 (X (1, 0)) (h1 _)
    have h10 := huniq (1, 0) ⟨Iso.refl _⟩
    have h00 := huniq 0 ⟨e ≪≫ i0.symm⟩
    exact absurd (h10.trans h00.symm) (by decide)
  · rw [h5, if_neg (by decide), one_smul]

/-- The toric code has rank four. -/
theorem rank_toricCode : rank ToricCode.1 = 4 := by
  have h := VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)
  rw [Nat.card_eq_fintype_card] at h
  exact h.trans (by decide)

/-- The modular data of the toric code.  With its twist it is modular and all simple objects
have positive dimension; it is pointed, with group of simple objects `ℤ/2 × ℤ/2`; every
simple object has dimension `1`; the twists are `1, 1, 1, -1`, the fermion being the anyon of
index `(1, 1)`; the total dimension is `4`, the square of the total quantum order `D = 2`;
and the central charge is `1 = exp(2πi · 0/8)`, that is `c = 0`. -/
theorem toricCode_modular_data :
    ∃ x : Multiplicative (ZMod 2 × ZMod 2) → ToricCode.1,
      IsModular ℂ ToricCode.twist ∧ IsPositiveTwist (RingHom.id ℂ) ToricCode.twist ∧
      IsPointed ToricCode.1 ∧ IsGroupOfSimples x ∧
      (∀ g, ribbonScalarDim ℂ ToricCode.twist (x g) = 1) ∧
      (∀ g, twistScalar ℂ ToricCode.twist (x g) =
        if g = Multiplicative.ofAdd (1, 1) then -1 else 1) ∧
      premodularDim ℂ ToricCode.twist = 4 ∧
      centralCharge (RingHom.id ℂ) ToricCode.twist = 1 := by
  have hx := VecG.isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)
  have hmod : IsModular ℂ (VecG.twist ToricCode.cocycle) :=
    (VecG.isModular_twist_iff ToricCode.cocycle).2 toricCode_cocycle_nondegenerate
  have hpos : IsPositiveTwist (RingHom.id ℂ) (VecG.twist ToricCode.cocycle) :=
    ⟨hmod.1, fun a => ⟨1, one_pos, by
      obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ
        (mulAbelianCocycles₃.toCocycle ToricCode.cocycle)).surjective a
      rw [VecG.ribbonScalarDim_twist_out, Complex.ofReal_one, RingHom.id_apply]⟩⟩
  have hdim : premodularDim ℂ (VecG.twist ToricCode.cocycle) = 4 := by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_prod, ZMod.card]
  have hgauss : gaussSum ℂ (VecG.twist ToricCode.cocycle) 1 = 2 := by
    rw [gaussSum, if_pos hmod.1, gaussSumAux, ← finsum_comp_equiv (VecG.simpleClassEquiv ℂ
      (mulAbelianCocycles₃.toCocycle ToricCode.cocycle))]
    simp only [VecG.twistScalar_twist_out, VecG.ribbonScalarDim_twist_out, one_pow, mul_one,
      Units.val_one, zpow_one]
    rw [finsum_eq_sum_of_fintype]
    have h := congrArg (Int.cast : ℤ → ℂ) toricCode_sum_sign_self
    rw [Int.cast_sum, Int.cast_ofNat] at h
    exact h
  have hc : centralCharge (RingHom.id ℂ) (VecG.twist ToricCode.cocycle) = 1 := by
    have h4 : Real.sqrt ((4 : ℂ).re) = 2 := by
      rw [show ((4 : ℂ).re) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [centralCharge_id, hgauss, hdim, h4]
    norm_num
  refine ⟨fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle) g,
    hmod, hpos, hx.isPointed, hx,
    fun g => VecG.ribbonScalarDim_twist_single ToricCode.cocycle g, fun g => ?_, hdim, hc⟩
  have h := VecG.twistScalar_twist_single ToricCode.cocycle g
  rw [← ofAdd_toAdd g, toricCode_cocycle_self (Multiplicative.toAdd g)] at h
  refine h.trans ?_
  by_cases hg : g = Multiplicative.ofAdd (1, 1)
  · rw [if_pos hg, if_pos (show Multiplicative.toAdd g = (1, 1) from hg)]
  · rw [if_neg hg, if_neg (show ¬ Multiplicative.toAdd g = (1, 1) from hg)]

/-- The twist of the toric code is the only twist for which it is modular with all
dimensions positive. -/
theorem toricCode_eq_twist_of_isPositiveTwist (θ : 𝟭 ToricCode.1 ≅ 𝟭 ToricCode.1)
    (h : IsModular ℂ θ) (hp : IsPositiveTwist (RingHom.id ℂ) θ) : θ = ToricCode.twist := by
  obtain ⟨-, hmod, hpos, -⟩ := toricCode_modular_data
  exact IsPositiveTwist.eq_of_isPremodular h.1 hmod.1 hp hpos

/-- The toric code is a prime modular category: it is modular, it is not the category of
vector spaces, and its only modular subcategories are the trivial one and the toric code
itself.  This is the sense in which the theory, whose fusion rules are those of the group
`ℤ/2 × ℤ/2`, is not a direct product. -/
theorem toricCode_isPrimeModular : IsPrimeModular ℂ ToricCode.twist := by
  obtain ⟨-, hmod, -⟩ := toricCode_modular_data
  obtain ⟨E, hE, hE1, -⟩ := toricCode_exists_boson
  refine ⟨hmod, ⟨E, hE, hE1⟩, VecG.forall_isModularSubcategory_klein ToricCode.cocycle
    (fun g => ?_) (fun g => ?_)⟩
  · exact Units.ext (by
      rw [Units.val_mul, toricCode_cocycle_apply, toricCode_cocycle_apply]
      change (((ToricCode.sign (Multiplicative.toAdd g) 0 : ℤˣ) : ℤ) : ℂ) *
        (((ToricCode.sign 0 (Multiplicative.toAdd g) : ℤˣ) : ℤ) : ℂ) = 1
      rw [show ToricCode.sign (Multiplicative.toAdd g) 0 = 1 from
          (by decide : ∀ t, ToricCode.sign t 0 = 1) _,
        show ToricCode.sign 0 (Multiplicative.toAdd g) = 1 from
          (by decide : ∀ t, ToricCode.sign 0 t = 1) _]
      simp)
  · exact Units.ext (by
      rw [Units.val_mul, toricCode_cocycle_apply]
      change (((ToricCode.sign (Multiplicative.toAdd g) (Multiplicative.toAdd g) : ℤˣ) : ℤ) :
          ℂ) * (((ToricCode.sign (Multiplicative.toAdd g) (Multiplicative.toAdd g) : ℤˣ) : ℤ) :
          ℂ) = 1
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp)

/-- The S-matrix of the toric code.  The classes of simple objects are indexed by
`ℤ/2 × ℤ/2`, the class of index `g` being that of the anyon `x g`, and the entry of the
S-matrix at the indices `(a, b)` and `(a', b')` is the sign `(-1)^(a b' + a' b)`: in the
order `1`, `e`, `m`, `ε` of the indices `(0, 0)`, `(0, 1)`, `(1, 0)`, `(1, 1)` the rows are
`(1, 1, 1, 1)`, `(1, 1, -1, -1)`, `(1, -1, 1, -1)` and `(1, -1, -1, 1)`, the matrix of the
source without its factor `1/2`. -/
theorem toricCode_sMatrix :
    ∃ (x : Multiplicative (ZMod 2 × ZMod 2) → ToricCode.1)
      (φ : Multiplicative (ZMod 2 × ZMod 2) ≃ SimpleClass ToricCode.1),
      IsGroupOfSimples x ∧ (∀ g, Nonempty ((φ g).out ≅ x g)) ∧
      ∀ g h, sMatrix ℂ ToricCode.twist (φ g) (φ h) =
        if (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).2 +
          (Multiplicative.toAdd h).1 * (Multiplicative.toAdd g).2 = 0 then 1 else -1 := by
  have h : ∃ (x : Multiplicative (ZMod 2 × ZMod 2) →
        VecG ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle))
      (φ : Multiplicative (ZMod 2 × ZMod 2) ≃
        SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle))),
      IsGroupOfSimples x ∧ (∀ g, Nonempty ((φ g).out ≅ x g)) ∧
      ∀ g h, sMatrix ℂ (VecG.twist ToricCode.cocycle) (φ g) (φ h) =
        if (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).2 +
          (Multiplicative.toAdd h).1 * (Multiplicative.toAdd g).2 = 0 then 1 else -1 := by
    refine ⟨fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle) g,
      VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle),
      VecG.isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle ToricCode.cocycle),
      fun g => VecG.nonempty_out_simpleClassEquiv_iso ℂ
        (mulAbelianCocycles₃.toCocycle ToricCode.cocycle) g, fun g h => ?_⟩
    rw [VecG.sMatrix_twist, ← Units.val_mul, ← ofAdd_toAdd g, ← ofAdd_toAdd h,
      toricCode_cocycle_mul_cocycle]
    rfl
  exact h

/-- The sign `(-1)^z` of a residue `z` modulo `2`, as a complex unit, is the sign character
of `ℤ/2` used by the pointed models. -/
theorem sign_eq_zsign (z : ZMod 2) :
    Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ((-1 : ℤˣ) ^ z.val) = VecG.zsign ℂ z := by
  have h : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  rcases h z with rfl | rfl
  · rw [VecG.zsign_zero, ZMod.val_zero, pow_zero, map_one]
  · rw [VecG.zsign_one, ZMod.val_one, pow_one]
    ext
    simp

/-- The abelian 3-cocycle of the toric code is the toric cocycle of the pointed models,
built there from the bicharacter `(-1)^(a b')`. -/
theorem toricCode_cocycle_eq : ToricCode.cocycle = VecG.toricCocycle ℂ := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext x y
  exact sign_eq_zsign _

/-- The toric code is a minimal extension of the category of super vector spaces. -/
theorem toricCode_exists_isMinimalExtension :
    ∃ (ι : SVec.1 ⥤ ToricCode.1) (_ : ι.Braided), IsMinimalExtension ι := by
  obtain ⟨E, hB, hE, hEq⟩ := (VecG.isBraidedEquivalent_sVec).symm
  have key : ∀ ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ,
      ζ = VecG.toricCocycle ℂ →
      ∃ (ι : SVec.1 ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) (_ : ι.Braided),
        IsMinimalExtension ι := by
    rintro _ rfl
    exact ⟨E ⋙ VecG.pushforward (VecG.sVecToToric ℂ).toCocycleHom, inferInstance,
      VecG.isMinimalExtension_sVecToToric.equivalence_comp E hE⟩
  exact key ToricCode.cocycle toricCode_cocycle_eq

end ToricCode

section QuantumDouble

/-- **The realisation as a quantum double.** The toric code is braided equivalent to the
Drinfeld centre of the category of finite dimensional complex vector spaces graded by the
group with two elements, the category of the quantum double of `ℤ/2`. -/
theorem toricCode_isBraidedEquivalent_drinfeldCenter :
    IsBraidedEquivalent ℂ ToricCode.1
      (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
  have key : ∀ ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ,
      ζ = VecG.toricCocycle ℂ →
      IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle ζ))
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))) := by
    rintro _ rfl
    obtain ⟨F, hB, hA, hL, hE⟩ := VecG.exists_braided_equivalence_toricCenter ℂ two_ne_zero
      (VecG.toricCocycle ℂ) (fun _ _ _ => rfl) VecG.toricCocycle_braid_eq_ite
    exact ⟨F, hB, IsTensorFunctor.of_isEquivalence F, hE⟩
  exact key ToricCode.cocycle toricCode_cocycle_eq

/-- **The modular data of the quantum double.** The Drinfeld centre of the vector spaces
graded by `ℤ/2`, with the twist of the pivotal structure that the centre inherits from the
graded vector spaces, has the modular data of the toric code on its anyons: the fusion rules
are those of `ℤ/2 × ℤ/2`; the twists are `1, 1, 1, -1`; the double braiding of the anyons of
indices `s` and `t` is `(-1)^(s₁ t₂ + s₂ t₁)`; every anyon has quantum dimension `1`; and the
entry of the S-matrix at `s`, `t`, not normalised by the total quantum order `2`, is
`(-1)^(s₁ t₂ + s₂ t₁)`. -/
theorem drinfeldCenter_exists_anyons_modular_data :
    ∃ X : ZMod 2 × ZMod 2 →
        DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)),
      (∀ t, Simple (X t)) ∧
      (∀ Y : DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)),
        Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ _) ∧
      (∀ t, (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality).hom.app (X t) =
        ((-1 : ℂ) ^ (t.1.val * t.2.val)) • 𝟙 (X t)) ∧
      (∀ s t, (β_ (X s) (X t)).hom ≫ (β_ (X t) (X s)).hom =
        ((-1 : ℂ) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) • 𝟙 (X s ⊗ X t)) ∧
      (∀ t, ribbonDim (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) (X t) = 𝟙 (𝟙_ _)) ∧
      (∀ s t, sPairing (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) (X s) (X t) =
        ((-1 : ℂ) ^ (s.1.val * t.2.val + s.2.val * t.1.val)) • 𝟙 (𝟙_ _)) := by
  obtain ⟨X, h1, h2, h3, h4, h5, h6, h7, h8⟩ := VecG.exists_toric_modular_data ℂ two_ne_zero
  refine ⟨X, h1, h2, h3, h4, fun t => ?_, h6, fun t => ?_, fun s t => ?_⟩
  -- the instances of the statement and of the lemma agree only after unfolding: compare the
  -- two sides part by part
  · convert h5 t using 4
  · convert h7 t using 3
  · convert h8 s t using 3

/-- The Drinfeld centre of the vector spaces graded by `ℤ/2` is a modular category for the
twist of its pivotal structure; its total dimension is `4`, its two Gauss sums are `2`, and
its central charge is `1 = exp(2πi · 0/8)`, that is `c = 0`, as for the toric code. -/
theorem drinfeldCenter_isModular_pivotalTwist :
    IsModular ℂ (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) ∧
      premodularDim ℂ (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) = 4 ∧
      gaussSum ℂ (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) 1 = 2 ∧
      gaussSum ℂ (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) (-1) = 2 ∧
      centralCharge (RingHom.id ℂ) (pivotalTwist
        (DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)))
          pivotalIso pivotalIso_naturality) = 1 := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hG : ((Nat.card (Multiplicative (ZMod 2)) : ℕ) : ℂ) ≠ 0 := by
    rw [hc]
    norm_num
  have h1 := VecG.isModular_pivotalTwist_drinfeldCenter ℂ
    (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) hG
  have h2 := VecG.premodularDim_pivotalTwist_drinfeldCenter ℂ
    (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) hG
  have h3 := VecG.gaussSum_pivotalTwist_drinfeldCenter ℂ
    (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ) hG
  have h4 := VecG.centralCharge_pivotalTwist_drinfeldCenter
    (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ)
  rw [hc] at h2 h3
  refine ⟨h1, ?_, ?_, ?_, h4⟩
  · refine h2.trans ?_
    norm_num
  · refine (h3 1).trans ?_
    norm_num
  · refine (h3 (-1)).trans ?_
    norm_num

end QuantumDouble

section ThreeFermion

/-- The duals of the three-fermion category: those of graded vector spaces. -/
noncomputable instance : RightRigidCategory ThreeFermion.1 :=
  inferInstanceAs (RightRigidCategory (VecG ℂ _))

/-- The braiding scalar of the three-fermion category, as a complex number, is the sign
`(-1)^(a a' + b b' + a b')`. -/
theorem threeFermion_cocycle_apply (x y : Multiplicative (ZMod 2 × ZMod 2)) :
    ((ThreeFermion.cocycle.1.2 x y : ℂˣ) : ℂ) =
      ((ThreeFermion.sign (Multiplicative.toAdd x) (Multiplicative.toAdd y) : ℤˣ) : ℤ) :=
  rfl

/-- The 3-cocycle of the three-fermion category is trivial: its F-matrices are `1`. -/
theorem threeFermion_cocycle_fst : ThreeFermion.cocycle.1.1 = 1 :=
  rfl

/-- The sign of the three-fermion category is `-1` on each non-zero element paired with
itself: `R^1_{e,e} = R^1_{m,m} = R^1_{ε,ε} = -1`. -/
theorem threeFermion_sign_self :
    ∀ t : ZMod 2 × ZMod 2, t ≠ 0 → ThreeFermion.sign t t = -1 := by
  decide

/-- The signs of the three-fermion category on the pairs of `e = (1, 0)`, `m = (0, 1)` and
`ε = (1, 1)`: `R_{e,m} = -1`, `R_{m,e} = 1`, `R_{ε,m} = 1`, `R_{m,ε} = -1`, `R_{e,ε} = 1` and
`R_{ε,e} = -1`. -/
theorem threeFermion_sign_values :
    ThreeFermion.sign (1, 0) (0, 1) = -1 ∧ ThreeFermion.sign (0, 1) (1, 0) = 1 ∧
      ThreeFermion.sign (1, 1) (0, 1) = 1 ∧ ThreeFermion.sign (0, 1) (1, 1) = -1 ∧
      ThreeFermion.sign (1, 0) (1, 1) = 1 ∧ ThreeFermion.sign (1, 1) (1, 0) = -1 := by
  decide

/-- The braiding scalars of the source as braidings of the three-fermion category.  The
braiding of the line of degree `s` with the line of degree `t` is a scalar `R s t`, the entry
of its matrix in the bases of the basis vectors, and for `e = (1, 0)`, `m = (0, 1)` and
`ε = (1, 1)` these scalars are the nine of the source: `R_{ε,ε} = -1`, `R_{e,m} = -1`,
`R_{m,e} = 1`, `R_{e,e} = R_{m,m} = -1`, `R_{ε,m} = 1`, `R_{m,ε} = -1`, `R_{e,ε} = 1` and
`R_{ε,e} = -1`. -/
theorem threeFermion_braiding_values :
    ∃ R : ZMod 2 × ZMod 2 → ZMod 2 × ZMod 2 → ℂ,
      (∀ s t p q, VecG.mat (β_ (VecG.single ℂ _ (Multiplicative.ofAdd s) : ThreeFermion.1)
        (VecG.single ℂ _ (Multiplicative.ofAdd t) : ThreeFermion.1)).hom p q = R s t) ∧
      R (1, 1) (1, 1) = -1 ∧ R (1, 0) (0, 1) = -1 ∧ R (0, 1) (1, 0) = 1 ∧
      R (1, 0) (1, 0) = -1 ∧ R (0, 1) (0, 1) = -1 ∧ R (1, 1) (0, 1) = 1 ∧
      R (0, 1) (1, 1) = -1 ∧ R (1, 0) (1, 1) = 1 ∧ R (1, 1) (1, 0) = -1 := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := threeFermion_sign_values
  have h7 := threeFermion_sign_self (1, 1) (by decide)
  have h8 := threeFermion_sign_self (1, 0) (by decide)
  have h9 := threeFermion_sign_self (0, 1) (by decide)
  refine ⟨fun s t => ((ThreeFermion.sign s t : ℤˣ) : ℤ), fun s t p q => rfl, ?_⟩
  simp [h1, h2, h3, h4, h5, h6, h7, h8, h9]

/-- Exchanging the names `e` and `m` reverses the braiding of the three-fermion category: the
braiding scalar of the lines of degrees `(b, a)` and `(b', a')` is that of the lines of degrees
`(a', b')` and `(a, b)`, taken in the other order.  In these scalars the reverse braiding is
the braiding with `e` and `m` exchanged. -/
theorem threeFermion_braiding_swap (s t : ZMod 2 × ZMod 2) (p q p' q') :
    VecG.mat (β_ (VecG.single ℂ _ (Multiplicative.ofAdd s.swap) : ThreeFermion.1)
        (VecG.single ℂ _ (Multiplicative.ofAdd t.swap) : ThreeFermion.1)).hom p q =
      VecG.mat (β_ (VecG.single ℂ _ (Multiplicative.ofAdd t) : ThreeFermion.1)
        (VecG.single ℂ _ (Multiplicative.ofAdd s) : ThreeFermion.1)).hom p' q' := by
  have h : ∀ s t : ZMod 2 × ZMod 2,
      ThreeFermion.sign s.swap t.swap = ThreeFermion.sign t s := by
    decide
  change (((ThreeFermion.sign s.swap t.swap : ℤˣ) : ℤ) : ℂ) =
    (((ThreeFermion.sign t s : ℤˣ) : ℤ) : ℂ)
  rw [h]

/-- The F-matrices of the three-fermion category are trivial: the associator of three lines,
a map of one-dimensional graded vector spaces, has the matrix entry `1` in the bases of the
basis vectors. -/
theorem threeFermion_associator_values (s t u : ZMod 2 × ZMod 2) (p q) :
    VecG.mat (α_ (VecG.single ℂ _ (Multiplicative.ofAdd s) : ThreeFermion.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd t) : ThreeFermion.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd u) : ThreeFermion.1)).hom p q = 1 := by
  obtain ⟨⟨⟨⟩, ⟨⟩⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩, ⟨⟩⟩ := q
  have h : VecG.mat (α_ (VecG.single ℂ _ (Multiplicative.ofAdd s) : ThreeFermion.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd t) : ThreeFermion.1)
      (VecG.single ℂ _ (Multiplicative.ofAdd u) : ThreeFermion.1)).hom
        ((PUnit.unit, PUnit.unit), PUnit.unit) (PUnit.unit, PUnit.unit, PUnit.unit) =
      ((1 : ℂˣ) : ℂ) := rfl
  rw [h, Units.val_one]

/-- The product of the signs of two distinct non-zero elements in the two orders is `-1`. -/
theorem threeFermion_sign_mul_sign :
    ∀ s t : ZMod 2 × ZMod 2, s ≠ 0 → t ≠ 0 → s ≠ t →
      ThreeFermion.sign s t * ThreeFermion.sign t s = -1 := by
  decide

/-- Only zero has sign product `1` in the two orders with every element. -/
theorem threeFermion_sign_nondegenerate :
    ∀ s : ZMod 2 × ZMod 2,
      (∀ t, ThreeFermion.sign s t * ThreeFermion.sign t s = 1) → s = 0 := by
  decide

/-- The signs of the elements paired with themselves add up to `-2`. -/
theorem threeFermion_sum_sign_self :
    ∑ t : ZMod 2 × ZMod 2, ((ThreeFermion.sign t t : ℤˣ) : ℤ) = -2 := by
  decide

/-- The braiding scalar of a non-trivial element with itself is `-1`. -/
theorem threeFermion_cocycle_self (t : ZMod 2 × ZMod 2) (ht : t ≠ 0) :
    ((ThreeFermion.cocycle.1.2 (Multiplicative.ofAdd t) (Multiplicative.ofAdd t) : ℂˣ) : ℂ) =
      -1 := by
  rw [threeFermion_cocycle_apply]
  change (((ThreeFermion.sign t t : ℤˣ) : ℤ) : ℂ) = -1
  rw [threeFermion_sign_self t ht]
  simp

/-- The braiding scalar of an element with itself is `1` for the trivial element and `-1` for
the three others: the twists `1, -1, -1, -1`. -/
theorem threeFermion_cocycle_self' (t : ZMod 2 × ZMod 2) :
    ((ThreeFermion.cocycle.1.2 (Multiplicative.ofAdd t) (Multiplicative.ofAdd t) : ℂˣ) : ℂ) =
      if t = 0 then 1 else -1 := by
  by_cases ht : t = 0
  · rw [if_pos ht, ht, threeFermion_cocycle_apply]
    change (((ThreeFermion.sign 0 0 : ℤˣ) : ℤ) : ℂ) = 1
    rw [show ThreeFermion.sign 0 0 = 1 by decide]
    simp
  · rw [if_neg ht, threeFermion_cocycle_self t ht]

/-- The twist of the three-fermion category is the twist of the graded vector spaces for its
braiding: a homogeneous vector of degree `g` is multiplied by the braiding scalar of `g` with
itself. -/
theorem threeFermion_twist_eq : ThreeFermion.twist = VecG.twist ThreeFermion.cocycle :=
  rfl

/-- The twist of the three-fermion category is a balancing:
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` for all objects `X` and `Y`. -/
theorem threeFermion_isTwist : IsTwist ThreeFermion.twist :=
  VecG.isTwist_twist ThreeFermion.cocycle

/-- The double braiding scalar of two distinct non-trivial elements is `-1`. -/
theorem threeFermion_cocycle_mul_cocycle (s t : ZMod 2 × ZMod 2) (hs : s ≠ 0) (ht : t ≠ 0)
    (hst : s ≠ t) :
    ((ThreeFermion.cocycle.1.2 (Multiplicative.ofAdd s) (Multiplicative.ofAdd t) *
      ThreeFermion.cocycle.1.2 (Multiplicative.ofAdd t) (Multiplicative.ofAdd s) : ℂˣ) : ℂ) =
      -1 := by
  rw [Units.val_mul, threeFermion_cocycle_apply, threeFermion_cocycle_apply]
  change (((ThreeFermion.sign s t : ℤˣ) : ℤ) : ℂ) * (((ThreeFermion.sign t s : ℤˣ) : ℤ) : ℂ) =
    -1
  rw [← Int.cast_mul, ← Units.val_mul, threeFermion_sign_mul_sign s t hs ht hst]
  simp

/-- Only the trivial element has double braiding scalar `1` with every element. -/
theorem threeFermion_cocycle_nondegenerate (g : Multiplicative (ZMod 2 × ZMod 2))
    (hg : ∀ h, ThreeFermion.cocycle.1.2 g h * ThreeFermion.cocycle.1.2 h g = 1) : g = 1 := by
  have h0 : Multiplicative.toAdd g = 0 := threeFermion_sign_nondegenerate _ fun t => by
    have h := hg (Multiplicative.ofAdd t)
    have hinj : Function.Injective (Units.map (Int.castRingHom ℂ : ℤ →* ℂ)) :=
      Units.map_injective (f := (Int.castRingHom ℂ : ℤ →* ℂ)) Int.cast_injective
    apply hinj
    rw [map_mul, map_one]
    exact h
  exact h0

/-- The anyons of the three-fermion category: four simple objects indexed by `ℤ/2 × ℤ/2`,
with `e` of index `(1, 0)`, `m` of index `(0, 1)` and `ε` of index `(1, 1)`.  Every simple
object is isomorphic to exactly one of them; the tensor product adds indices; the anyon of
index `(0, 0)` is the unit object; the twists are `1, -1, -1, -1`; the braiding of each of `e`,
`m`, `ε` with itself is `-1`; and the double braiding of any two distinct anyons among `e`,
`m`, `ε` is `-1`. -/
theorem threeFermion_exists_anyons :
    ∃ X : ZMod 2 × ZMod 2 → ThreeFermion.1,
      (∀ t, Simple (X t)) ∧
      (∀ Y : ThreeFermion.1, Simple Y → ∃! t, Nonempty (Y ≅ X t)) ∧
      (∀ s t, Nonempty (X (s + t) ≅ X s ⊗ X t)) ∧
      Nonempty (X 0 ≅ 𝟙_ ThreeFermion.1) ∧
      (∀ t, ThreeFermion.twist.hom.app (X t) = (if t = 0 then (1 : ℂ) else -1) • 𝟙 (X t)) ∧
      (∀ t, t ≠ 0 → (β_ (X t) (X t)).hom = -𝟙 (X t ⊗ X t)) ∧
      ∀ s t, s ≠ 0 → t ≠ 0 → s ≠ t →
        (β_ (X s) (X t)).hom ≫ (β_ (X t) (X s)).hom = -𝟙 (X s ⊗ X t) := by
  have hx := VecG.isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
  refine ⟨fun t => VecG.single ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
    (Multiplicative.ofAdd t), fun t => hx.1 _, fun Y hY => ?_, fun s t => ?_, ⟨Iso.refl _⟩,
    fun t => ?_, fun t ht => ?_, fun s t hs ht hst => ?_⟩
  · obtain ⟨g, hg, huniq⟩ := hx.2.1 Y hY
    exact ⟨Multiplicative.toAdd g, hg, fun t ht => by
      rw [← huniq (Multiplicative.ofAdd t) ht]
      rfl⟩
  · obtain ⟨e⟩ := hx.2.2.1 (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)
    exact ⟨e.symm⟩
  · have h := VecG.twist_hom_app_single ThreeFermion.cocycle (Multiplicative.ofAdd t)
    rw [threeFermion_cocycle_self' t] at h
    exact h
  · have h := VecG.braiding_single_self ThreeFermion.cocycle (Multiplicative.ofAdd t)
    rw [threeFermion_cocycle_self t ht, neg_one_smul] at h
    exact h
  · have h := VecG.braiding_single_comp_braiding_single ThreeFermion.cocycle
      (Multiplicative.ofAdd s) (Multiplicative.ofAdd t)
    rw [threeFermion_cocycle_mul_cocycle s t hs ht hst, neg_one_smul] at h
    exact h

/-- The simple objects of the three-fermion category other than the unit object are
fermions: the braiding of such an object with itself is `-1`. -/
theorem threeFermion_braiding_self (X : ThreeFermion.1) (hX : Simple X)
    (h1 : IsEmpty (X ≅ 𝟙_ ThreeFermion.1)) : (β_ X X).hom = -𝟙 (X ⊗ X) := by
  have hX' : Simple (C := VecG ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)) X := hX
  obtain ⟨i, hi⟩ := VecG.exists_iso_single_of_simple
    (ω := mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle) X
  have hne : Multiplicative.toAdd (VecG.Obj.deg X i) ≠ 0 := by
    intro h0
    have h0' : VecG.Obj.deg X i = 1 := h0
    refine h1.false ((asIso (VecG.incl X i)).symm ≪≫ ?_)
    rw [h0']
    exact Iso.refl _
  have h := VecG.braiding_self_of_iso_single ThreeFermion.cocycle (asIso (VecG.incl X i)).symm
  rw [← ofAdd_toAdd (VecG.Obj.deg X i), threeFermion_cocycle_self _ hne, neg_one_smul] at h
  exact h

/-- The three-fermion category has rank four. -/
theorem rank_threeFermion : rank ThreeFermion.1 = 4 := by
  have h := VecG.rank_eq ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
  rw [Nat.card_eq_fintype_card] at h
  exact h.trans (by decide)

/-- The modular data of the three-fermion category.  With its twist it is modular and all
simple objects have positive dimension; it is pointed, with group of simple objects
`ℤ/2 × ℤ/2`; every simple object has dimension `1`; the unit has twist `1` and the three
other simple objects have twist `-1`; the total dimension is `4`, the square of the total
quantum order `D = 2`; and the central charge is `-1 = exp(2πi · 4/8)`, that is `c = 4`. -/
theorem threeFermion_modular_data :
    ∃ x : Multiplicative (ZMod 2 × ZMod 2) → ThreeFermion.1,
      IsModular ℂ ThreeFermion.twist ∧ IsPositiveTwist (RingHom.id ℂ) ThreeFermion.twist ∧
      IsPointed ThreeFermion.1 ∧ IsGroupOfSimples x ∧
      (∀ g, ribbonScalarDim ℂ ThreeFermion.twist (x g) = 1) ∧
      (∀ g, twistScalar ℂ ThreeFermion.twist (x g) = if g = 1 then 1 else -1) ∧
      premodularDim ℂ ThreeFermion.twist = 4 ∧
      centralCharge (RingHom.id ℂ) ThreeFermion.twist = -1 := by
  have hx := VecG.isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)
  have hmod : IsModular ℂ (VecG.twist ThreeFermion.cocycle) :=
    (VecG.isModular_twist_iff ThreeFermion.cocycle).2 threeFermion_cocycle_nondegenerate
  have hpos : IsPositiveTwist (RingHom.id ℂ) (VecG.twist ThreeFermion.cocycle) :=
    ⟨hmod.1, fun a => ⟨1, one_pos, by
      obtain ⟨g, rfl⟩ := (VecG.simpleClassEquiv ℂ
        (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle)).surjective a
      rw [VecG.ribbonScalarDim_twist_out, Complex.ofReal_one, RingHom.id_apply]⟩⟩
  have hdim : premodularDim ℂ (VecG.twist ThreeFermion.cocycle) = 4 := by
    rw [VecG.premodularDim_twist, Nat.card_eq_fintype_card]
    norm_num [Fintype.card_prod, ZMod.card]
  have hgauss : gaussSum ℂ (VecG.twist ThreeFermion.cocycle) 1 = -2 := by
    rw [gaussSum, if_pos hmod.1, gaussSumAux, ← finsum_comp_equiv (VecG.simpleClassEquiv ℂ
      (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle))]
    simp only [VecG.twistScalar_twist_out, VecG.ribbonScalarDim_twist_out, one_pow, mul_one,
      Units.val_one, zpow_one]
    rw [finsum_eq_sum_of_fintype]
    have h := congrArg (Int.cast : ℤ → ℂ) threeFermion_sum_sign_self
    rw [Int.cast_sum, Int.cast_neg, Int.cast_ofNat] at h
    exact h
  have hc : centralCharge (RingHom.id ℂ) (VecG.twist ThreeFermion.cocycle) = -1 := by
    have h4 : Real.sqrt ((4 : ℂ).re) = 2 := by
      rw [show ((4 : ℂ).re) = (2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [centralCharge_id, hgauss, hdim, h4]
    norm_num
  refine ⟨fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle) g,
    hmod, hpos, hx.isPointed, hx,
    fun g => VecG.ribbonScalarDim_twist_single ThreeFermion.cocycle g, fun g => ?_, hdim, hc⟩
  have h := VecG.twistScalar_twist_single ThreeFermion.cocycle g
  rw [← ofAdd_toAdd g, threeFermion_cocycle_self' (Multiplicative.toAdd g)] at h
  refine h.trans ?_
  by_cases hg : g = 1
  · rw [if_pos hg, if_pos (show Multiplicative.toAdd g = 0 from hg)]
  · rw [if_neg hg, if_neg (show ¬ Multiplicative.toAdd g = 0 from hg)]

/-- The twist of the three-fermion category is the only twist for which it is modular with
all dimensions positive. -/
theorem threeFermion_eq_twist_of_isPositiveTwist (θ : 𝟭 ThreeFermion.1 ≅ 𝟭 ThreeFermion.1)
    (h : IsModular ℂ θ) (hp : IsPositiveTwist (RingHom.id ℂ) θ) : θ = ThreeFermion.twist := by
  obtain ⟨-, hmod, hpos, -⟩ := threeFermion_modular_data
  exact IsPositiveTwist.eq_of_isPremodular h.1 hmod.1 hp hpos

/-- The three-fermion category is a prime modular category: it is modular, it is not the
category of vector spaces, and its only modular subcategories are the trivial one and the
three-fermion category itself.  This is the sense in which the theory, whose fusion rules are
those of the group `ℤ/2 × ℤ/2`, is not a direct product. -/
theorem threeFermion_isPrimeModular : IsPrimeModular ℂ ThreeFermion.twist := by
  obtain ⟨-, hmod, -⟩ := threeFermion_modular_data
  obtain ⟨X, h1, h2, -, ⟨i0⟩, -⟩ := threeFermion_exists_anyons
  have hne : IsEmpty (X (1, 0) ≅ 𝟙_ ThreeFermion.1) := ⟨fun e => by
    obtain ⟨t, -, huniq⟩ := h2 (X (1, 0)) (h1 _)
    have h10 := huniq (1, 0) ⟨Iso.refl _⟩
    have h00 := huniq 0 ⟨e ≪≫ i0.symm⟩
    exact absurd (h10.trans h00.symm) (by decide)⟩
  refine ⟨hmod, ⟨X (1, 0), h1 _, hne⟩,
    VecG.forall_isModularSubcategory_klein ThreeFermion.cocycle (fun g => ?_) (fun g => ?_)⟩
  · exact Units.ext (by
      rw [Units.val_mul, threeFermion_cocycle_apply, threeFermion_cocycle_apply]
      change (((ThreeFermion.sign (Multiplicative.toAdd g) 0 : ℤˣ) : ℤ) : ℂ) *
        (((ThreeFermion.sign 0 (Multiplicative.toAdd g) : ℤˣ) : ℤ) : ℂ) = 1
      rw [show ThreeFermion.sign (Multiplicative.toAdd g) 0 = 1 from
          (by decide : ∀ t, ThreeFermion.sign t 0 = 1) _,
        show ThreeFermion.sign 0 (Multiplicative.toAdd g) = 1 from
          (by decide : ∀ t, ThreeFermion.sign 0 t = 1) _]
      simp)
  · exact Units.ext (by
      rw [Units.val_mul, threeFermion_cocycle_apply]
      change (((ThreeFermion.sign (Multiplicative.toAdd g) (Multiplicative.toAdd g) : ℤˣ) :
          ℤ) : ℂ) * (((ThreeFermion.sign (Multiplicative.toAdd g) (Multiplicative.toAdd g) :
          ℤˣ) : ℤ) : ℂ) = 1
      rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self]
      simp)

/-- The S-matrix of the three-fermion category is that of the toric code.  The classes of
simple objects are indexed by `ℤ/2 × ℤ/2`, the class of index `g` being that of the anyon
`x g`, and the entry of the S-matrix at the indices `(a, b)` and `(a', b')` is the sign
`(-1)^(a b' + a' b)`: `1` in the row and column of the unit and on the diagonal, `-1` between
any two distinct anyons other than the unit, the matrix of the source without its factor
`1/2`. -/
theorem threeFermion_sMatrix :
    ∃ (x : Multiplicative (ZMod 2 × ZMod 2) → ThreeFermion.1)
      (φ : Multiplicative (ZMod 2 × ZMod 2) ≃ SimpleClass ThreeFermion.1),
      IsGroupOfSimples x ∧ (∀ g, Nonempty ((φ g).out ≅ x g)) ∧
      ∀ g h, sMatrix ℂ ThreeFermion.twist (φ g) (φ h) =
        if (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).2 +
          (Multiplicative.toAdd h).1 * (Multiplicative.toAdd g).2 = 0 then 1 else -1 := by
  have h : ∃ (x : Multiplicative (ZMod 2 × ZMod 2) →
        VecG ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle))
      (φ : Multiplicative (ZMod 2 × ZMod 2) ≃
        SimpleClass (VecG ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle))),
      IsGroupOfSimples x ∧ (∀ g, Nonempty ((φ g).out ≅ x g)) ∧
      ∀ g h, sMatrix ℂ (VecG.twist ThreeFermion.cocycle) (φ g) (φ h) =
        if (Multiplicative.toAdd g).1 * (Multiplicative.toAdd h).2 +
          (Multiplicative.toAdd h).1 * (Multiplicative.toAdd g).2 = 0 then 1 else -1 := by
    refine ⟨fun g => VecG.single ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle) g,
      VecG.simpleClassEquiv ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle),
      VecG.isGroupOfSimples_single ℂ (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle),
      fun g => VecG.nonempty_out_simpleClassEquiv_iso ℂ
        (mulAbelianCocycles₃.toCocycle ThreeFermion.cocycle) g, fun g h => ?_⟩
    have key : ∀ s t : ZMod 2 × ZMod 2,
        ((ThreeFermion.sign s t * ThreeFermion.sign t s : ℤˣ) : ℤ) =
          if s.1 * t.2 + t.1 * s.2 = 0 then 1 else -1 := by
      decide
    rw [VecG.sMatrix_twist, threeFermion_cocycle_apply, threeFermion_cocycle_apply,
      ← Int.cast_mul, ← Units.val_mul, key]
    split_ifs <;> simp
  exact h

/-- The abelian 3-cocycle of the three-fermion category is the three-fermion cocycle of the
pointed models, built there from the bicharacter `(-1)^(a a' + b b' + a b')`. -/
theorem threeFermion_cocycle_eq : ThreeFermion.cocycle = VecG.threeFermionCocycle ℂ := by
  apply Subtype.ext
  refine Prod.ext rfl ?_
  funext x y
  exact sign_eq_zsign _

/-- The three-fermion category is a minimal extension of the category of super vector
spaces. -/
theorem threeFermion_exists_isMinimalExtension :
    ∃ (ι : SVec.1 ⥤ ThreeFermion.1) (_ : ι.Braided), IsMinimalExtension ι := by
  obtain ⟨E, hB, hE, hEq⟩ := (VecG.isBraidedEquivalent_sVec).symm
  have key : ∀ ζ : mulAbelianCocycles₃ (Multiplicative (ZMod 2 × ZMod 2)) ℂˣ,
      ζ = VecG.threeFermionCocycle ℂ →
      ∃ (ι : SVec.1 ⥤ VecG ℂ (mulAbelianCocycles₃.toCocycle ζ)) (_ : ι.Braided),
        IsMinimalExtension ι := by
    rintro _ rfl
    exact ⟨E ⋙ VecG.pushforward (VecG.sVecToThreeFermion ℂ).toCocycleHom, inferInstance,
      VecG.isMinimalExtension_sVecToThreeFermion.equivalence_comp E hE⟩
  exact key ThreeFermion.cocycle threeFermion_cocycle_eq

/-- The toric code and the three-fermion category are not braided equivalent: the toric code
has a simple object other than the unit whose braiding with itself is the identity, and the
three-fermion category has none. -/
theorem not_isBraidedEquivalent_toricCode_threeFermion :
    ¬ IsBraidedEquivalent ℂ ToricCode.1 ThreeFermion.1 := by
  rintro ⟨F, hB, hF, hE⟩
  obtain ⟨X, h1, h2, h3, ⟨i0⟩, -, h5, -⟩ := toricCode_exists_anyons
  have := hF.additive
  have := hF.linear
  have hb1 : (β_ (X (1, 0)) (X (1, 0))).hom = 𝟙 (X (1, 0) ⊗ X (1, 0)) := by
    rw [h5, if_neg (by decide), one_smul]
  have hs : Simple (F.obj (X (1, 0))) := by
    have := h1 (1, 0)
    exact simple_obj F _
  have hne : IsEmpty (F.obj (X (1, 0)) ≅ 𝟙_ ThreeFermion.1) := by
    refine ⟨fun e => ?_⟩
    have e' : X (1, 0) ≅ X 0 :=
      F.preimageIso (e ≪≫ Functor.Monoidal.εIso F) ≪≫ i0.symm
    obtain ⟨t, -, huniq⟩ := h2 (X (1, 0)) (h1 _)
    have h10 := huniq (1, 0) ⟨Iso.refl _⟩
    have h00 := huniq 0 ⟨e'⟩
    exact absurd (h10.trans h00.symm) (by decide)
  have hb := threeFermion_braiding_self _ hs hne
  have hmap := F.map_braiding (X (1, 0)) (X (1, 0))
  rw [hb1, hb, F.map_id, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp,
    Functor.Monoidal.δ_μ] at hmap
  obtain ⟨e⟩ := h3 (1, 0) (1, 0)
  have hs2 : Simple (F.obj (X (1, 0) ⊗ X (1, 0))) := by
    have := h1 ((1, 0) + (1, 0))
    have : Simple (X (1, 0) ⊗ X (1, 0)) := Simple.of_iso e.symm
    exact simple_obj F _
  have h2 : (2 : ℂ) • 𝟙 (F.obj (X (1, 0) ⊗ X (1, 0))) = 0 := by
    rw [two_smul]
    nth_rewrite 1 [hmap]
    exact neg_add_cancel _
  exact id_nonzero _ ((smul_eq_zero.1 h2).resolve_left two_ne_zero)

end ThreeFermion

end ToricCodeSanity

end TensorCat
