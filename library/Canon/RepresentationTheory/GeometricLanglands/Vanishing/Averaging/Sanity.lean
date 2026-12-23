import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Averaging
import Canon.Lemmas.ComplementaryLemmas.ShriekSheaf.PointFunctions
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Data.Rat.Lemmas
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.NormNum

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory ShriekSheafFormalism
  AlgebraicGeometry.Laumon ComplementaryLemmas ComplementaryLemmas.ShriekSheaf

namespace VanishingAveragingSanity

section General

variable {C : Type*} [Category C] [CartesianMonoidalCategory C] {F : ShriekSheafFormalism C}
  {κ : Type*} [Field κ] {ι : (FGAlgCat κ)ᵒᵖ ⥤ C} [ι.Full] [ι.Faithful]

/-- `ℚ_ℓ(1/2)` is invertible, with inverse `ℚ_ℓ(-1/2)`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem halfTateTwist_one_tensor_neg_one (τ : F.HalfTateTwist ι) :
    Nonempty (τ.obj 1 ⊗ τ.obj (-1) ≅ 𝟙_ (F.D (𝟙_ C))) :=
  ⟨(τ.addIso 1 (-1)).symm ≪≫ eqToIso (congrArg τ.obj (by norm_num)) ≪≫ τ.zeroIso⟩

/-- `ℚ_ℓ(1/2)` is a square root of the Tate twist: `ℚ_ℓ(1/2) ⊗ ℚ_ℓ(1/2)` is inverse to
`ℚ_ℓ(-1) = p_! ℚ_ℓ[2]` for the affine line `p : 𝔸¹ → 𝟙_ C`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem halfTateTwist_one_tensor_one (τ : F.HalfTateTwist ι) :
    Nonempty ((τ.obj 1 ⊗ τ.obj 1) ⊗
      ((F.pushShriek (toUnit (affineLine ι))).obj (𝟙_ _))⟦(2 : ℤ)⟧ ≅ 𝟙_ (F.D (𝟙_ C))) :=
  ⟨((τ.addIso 1 1).symm ⊗ᵢ ((shiftFunctor _ (2 : ℤ)).mapIso τ.affineLineIso ≪≫
    (shiftFunctorCompIsoId (F.D (𝟙_ C)) (-2 : ℤ) 2 (by norm_num)).app _)) ≪≫
    (τ.addIso (1 + 1) (-2)).symm ≪≫ eqToIso (congrArg τ.obj (by norm_num)) ≪≫ τ.zeroIso⟩

/-- The normalisation `⊗ ℚ_ℓ(0/2)[0]` is the identity.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem normalize_zero (τ : F.HalfTateTwist ι) (Y : C) : Nonempty (τ.normalize Y 0 ≅ 𝟭 _) :=
  ⟨Functor.isoWhiskerRight ((tensoringRight _).mapIso ((F.pull (toUnit Y)).mapIso τ.zeroIso ≪≫
    (Functor.Monoidal.εIso (F.pull (toUnit Y))).symm) ≪≫ rightUnitorNatIso _) _ ≪≫
    Functor.leftUnitor _ ≪≫ shiftFunctorZero _ ℤ⟩

end General

section Functions

variable {k : Type} [Field k] [Finite k] {K : Type} [Field K]

/-- The half Tate twists of functions on the rational points of spaces over the field with `q`
elements, for a chosen square root of `q`: the shift by `n` is multiplication by `s ^ n` (by
`(-1) ^ n` in the dictionary between sheaves and functions), and `ℚ_ℓ(m/2)` is the constant
`r ^ m`, where `r s` is an inverse of a square root of `q`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
def pointTwist (s r : Kˣ) (h : (Nat.card k : K) * (r * s : Kˣ) ^ 2 = 1) :
    (pointFunctions k s).HalfTateTwist coyoneda where
  obj := constantPower s r
  zeroIso := constantPowerZero s r
  addIso := constantPowerAdd s r
  compactifiable := compactifiable_lineSpace s
  affineLineIso := lineSpaceIso s r h

/-- In the dictionary between sheaves and functions every `ℚ_ℓ(1/2)` is the inverse of a square root
of the number `q` of elements of the ground field.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem card_mul_halfTateTwist_one_sq
    (τ : (pointFunctions k (-1 : Kˣ)).HalfTateTwist coyoneda) :
    (Nat.card k : K) * (τ.obj 1).as PUnit.unit ^ 2 = 1 := by
  obtain ⟨e⟩ := halfTateTwist_one_tensor_one τ
  have h := congrFun (Discrete.eq_of_hom e.hom) PUnit.unit
  change (τ.obj 1).as PUnit.unit * (τ.obj 1).as PUnit.unit *
    (((-1 : Kˣ) ^ (2 : ℤ) : Kˣ) * fibreSum _ (fun _ => (1 : K)) PUnit.unit) = 1 at h
  rw [fibreSum_lineSpace, zpow_ofNat, neg_one_sq, Units.val_one, one_mul, ← sq, mul_comm] at h
  exact h

/-- There is no half Tate twist for functions with rational values over the field with two elements,
as `2` has no square root in `ℚ`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem isEmpty_halfTateTwist_two :
    IsEmpty ((pointFunctions (ZMod 2) (-1 : ℚˣ)).HalfTateTwist coyoneda) := by
  refine ⟨fun τ => ?_⟩
  have h := card_mul_halfTateTwist_one_sq τ
  rw [Nat.card_zmod] at h
  generalize (τ.obj 1).as PUnit.unit = x at h
  have h2 : IsSquare ((2 : ℕ) : ℚ) := ⟨2 * x, by linear_combination 2 * h.symm⟩
  rw [Rat.isSquare_natCast_iff] at h2
  exact Nat.prime_two.prime.irreducible.not_isSquare h2

end Functions

section Model

/-- The field with four elements. -/
abbrev F₄ : Type := GaloisField 2 2

/-- Functions on the rational points of spaces over the field with four elements; the shift by `n` is
multiplication by `3 ^ n`, so that the tests see it. -/
abbrev valModel : ShriekSheafFormalism.{0} (Space F₄) :=
  pointFunctions F₄ (Units.mk0 (3 : ℚ) three_ne_zero)

/-- The half Tate twists `ℚ_ℓ(m/2) = 6⁻ᵐ` of `valModel`. -/
def valTwist : valModel.HalfTateTwist coyoneda :=
  pointTwist _ (Units.mk0 (6⁻¹ : ℚ) (by norm_num)) (by
    rw [GaloisField.card 2 2 two_ne_zero, Units.val_mul, Units.val_mk0, Units.val_mk0]
    norm_num)

/-- A set as a constant space. -/
abbrev cst (T : Type) : Space F₄ := (Functor.const _).obj T

/-- A map of sets as a map of constant spaces. -/
abbrev cstMap {T U : Type} (f : T → U) : cst T ⟶ cst U := (Functor.const _).map (TypeCat.ofHom f)

open Classical in
/-- The sum over the fibres of `PUnit → Y`. -/
theorem finsum_punit {Y : Type} (f : PUnit.{1} → Y) (g : PUnit.{1} → ℚ) (y : Y) :
    ∑ᶠ x ∈ {x | f x = y}, g x = if f PUnit.unit = y then g PUnit.unit else 0 := by
  rw [finsum_unique]; exact finsum_eq_if

/-- In `valModel` the normalisation `⊗ ℚ_ℓ(m/2)[m]` is multiplication by `4^{-m/2} = 2⁻ᵐ`: the twist
is `ℚ_ℓ(+m/2)` (`6⁻ᵐ`) and the shift is `[+m]` (`3ᵐ`).
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem normalize_apply {X : Space F₄} (m : ℤ) (φ : valModel.D X) (x : (rationalPoints F₄).obj X) :
    ((valTwist.normalize X m).obj φ).as x = (2 : ℚ) ^ (-m) * φ.as x := by
  show ((Units.mk0 (3 : ℚ) three_ne_zero ^ m : ℚˣ) : ℚ) *
    (φ.as x * (Units.mk0 (6⁻¹ : ℚ) _ ^ m : ℚˣ)) = _
  rw [Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val, Units.val_mk0, Units.val_mk0,
    zpow_neg, ← inv_zpow, mul_comm (φ.as x), ← mul_assoc, ← mul_zpow]
  norm_num

/-- `H^d_{k,E}` on functions, for any correspondence: the sum over the modifications with `h^→ = y`
of `K(h^←) L(π)`, times `4^{-dk/2} = 2^{-dk}`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem averagingFunctor_points {Mod Coh Bun : Space F₄} (hl hr : Mod ⟶ Bun) (π : Mod ⟶ Coh)
    (K : valModel.D Bun) (L : valModel.D Coh) (d k : ℕ) (y : (rationalPoints F₄).obj Bun) :
    ((averagingFunctor valTwist hl hr π L d k).obj K).as y = (2 : ℚ) ^ (-((d * k : ℕ) : ℤ)) *
      ∑ᶠ x ∈ {x | (rationalPoints F₄).map hr x = y},
        K.as ((rationalPoints F₄).map hl x) * L.as ((rationalPoints F₄).map π x) :=
  normalize_apply _ _ _

/-- The points `h^← = false`, `h^→ = true` of one modification. -/
abbrev toFalse : cst PUnit ⟶ cst Bool := cstMap fun _ ↦ false

@[inherit_doc toFalse]
abbrev toTrue : cst PUnit ⟶ cst Bool := cstMap fun _ ↦ true

/-- `H^d_{k,E}` for one modification `false ↦ true`: `H(K)(true) = 2^{-dk} K(false) L`
(so `H^1_{1,E}(δ_false) = L/2`, `H^1_{2,E}(δ_false) = L/4`).
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem averagingFunctor_apply (K : valModel.D (cst Bool)) (L : valModel.D (cst PUnit)) (d k : ℕ) :
    ((averagingFunctor valTwist toFalse toTrue (𝟙 _) L d k).obj K).as true =
      (2 : ℚ) ^ (-((d * k : ℕ) : ℤ)) * (K.as false * L.as PUnit.unit) :=
  (normalize_apply _ _ _).trans (congrArg _ ((finsum_punit (fun _ ↦ true) _ true).trans
    (if_pos rfl)))

/-- `H^0_{k,E}` has no normalisation: `H^0(K)(true) = K(false) · L`, for every `K`, `L`, `k`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem averagingFunctor_zero (K : valModel.D (cst Bool)) (L : valModel.D (cst PUnit)) (k : ℕ) :
    ((averagingFunctor valTwist toFalse toTrue (𝟙 _) L 0 k).obj K).as true =
      K.as false * L.as PUnit.unit := by
  rw [averagingFunctor_apply, zero_mul, Nat.cast_zero, neg_zero, zpow_zero, one_mul]

/-- `H^d_{k,E}` pushes along `h^→`: nothing lands on `false = h^←`, for every `K`, `L`, `d`, `k`.
Catalogue: rt-con-averaging-functor-h-d-k-e-bun-k. -/
theorem averagingFunctor_source (K : valModel.D (cst Bool)) (L : valModel.D (cst PUnit))
    (d k : ℕ) : ((averagingFunctor valTwist toFalse toTrue (𝟙 _) L d k).obj K).as false = 0 :=
  (normalize_apply _ _ _).trans (mul_eq_zero_of_right _ ((finsum_punit (fun _ ↦ true) _ false).trans
    (if_neg Bool.noConfusion)))

/-- `π = not : Mod = Bool → Coh = Bool`. -/
def notHom : cst Bool ⟶ cst Bool := cstMap not

/-- `'H^d_{n,E}` for `Q̃^0 ∋ true ← pt → false ∈ Q̃^d`, `'q = false`, `π = not`:
`'H(K)(false) = 2^{-dn} K(true) L(π('q)) = 2^{-dn} K(true) L(true)`.
Catalogue: rt-con-averaging-functor-h-d-n-e. -/
theorem averagingFunctorQ_apply (K L : valModel.D (cst Bool)) (d n : ℕ) :
    ((averagingFunctorQ valTwist toTrue toFalse toFalse notHom L d n).obj K).as false =
      (2 : ℚ) ^ (-((d * n : ℕ) : ℤ)) * (K.as true * L.as true) :=
  (normalize_apply _ _ _).trans (congrArg _ ((finsum_punit (fun _ ↦ false) _ false).trans
    (if_pos rfl)))

/-- `'H^0_{n,E}` has no normalisation: `K(true) · L(π('q))`, for every `K`, `L`, `n`.
Catalogue: rt-con-averaging-functor-h-d-n-e. -/
theorem averagingFunctorQ_zero (K L : valModel.D (cst Bool)) (n : ℕ) :
    ((averagingFunctorQ valTwist toTrue toFalse toFalse notHom L 0 n).obj K).as false =
      K.as true * L.as true := by
  rw [averagingFunctorQ_apply, zero_mul, Nat.cast_zero, neg_zero, zpow_zero, one_mul]

/-- `'H^d_{n,E}` lands on the image of `'h^→`: the value at `true` vanishes.
Catalogue: rt-con-averaging-functor-h-d-n-e. -/
theorem averagingFunctorQ_off_image (K L : valModel.D (cst Bool)) (d n : ℕ) :
    ((averagingFunctorQ valTwist toTrue toFalse toFalse notHom L d n).obj K).as true = 0 :=
  (normalize_apply _ _ _).trans (mul_eq_zero_of_right _ ((finsum_punit (fun _ ↦ false) _ true).trans
    (if_neg Bool.noConfusion)))

/-- `W^d_{E,+}` for `Q^{d+1} ∋ true ← pt → false ∈ Y`, `i = false`: `2^{2-n} W(true)`; the
normalisation is negative for `n = 1` (`W^d_{E,+} = 2 W(true)`).
Catalogue: rt-con-complex-w-d-e. -/
theorem whittakerComplexPlus_apply (W : valModel.D (cst Bool)) (n : ℕ) :
    (whittakerComplexPlus valTwist toTrue toFalse toFalse W n).as PUnit.unit =
      (2 : ℚ) ^ (-((n : ℤ) - 2)) * W.as true :=
  (normalize_apply _ _ _).trans (congrArg _ ((finsum_punit (fun _ ↦ false) _ false).trans
    (if_pos rfl)))

/-- Restricting to a point off the image of `h̃^→` gives `0`.
Catalogue: rt-con-complex-w-d-e. -/
theorem whittakerComplexPlus_off_image (W : valModel.D (cst Bool)) (n : ℕ) :
    (whittakerComplexPlus valTwist toTrue toFalse toTrue W n).as PUnit.unit = 0 :=
  (normalize_apply _ _ _).trans (mul_eq_zero_of_right _ ((finsum_punit (fun _ ↦ false) _ true).trans
    (if_neg Bool.noConfusion)))

end Model

section Factorizable

variable {P : Type*} [Category P] {G : Type*} [Group G] {ι : Type*} {parts : ι → ℕ}
  {U : ι → Type*} [∀ i, Category (U i)] {res : ∀ i, P ⥤ U i} {size : ∀ i, Fin (parts i) → ℕ}
  {swap : ∀ i (a b : Fin (parts i)), a ≠ b → size i a = size i b → U i ⥤ U i}
  {swapIso : ∀ i a b hab hs, res i ⋙ swap i a b hab hs ≅ res i}
  {R : ι → ι → Type*} {restr : ∀ {i j}, R i j → U i ⥤ U j}
  {restrIso : ∀ {i j} (r : R i j), res i ⋙ restr r ≅ res j}
  {block : ∀ {i j}, R i j → Fin (parts j) → Fin (parts i)}

/-- For a partition with one part the `G^1`-action carries no new structure: it is `p^*` of the
`G`-action.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
theorem factor_of_parts_eq_one
    (A : FactorizableAction G parts res swap swapIso restr restrIso block) (i : ι)
    (h1 : parts i = 1) (h : Fin (parts i) → G) :
    A.factor i h = (res i).map (A.toAction.ρ (h ⟨0, by omega⟩)) := by
  have : h = fun _ ↦ h ⟨0, by omega⟩ := funext fun j ↦ congrArg h (Fin.ext (by omega))
  rw [this, A.factor_diag]

/-- The parts-zero trap: an index with `parts i = 0` (no part) forces `p_i^*` of the whole
`G`-action to be trivial, since `G^0` is the trivial group; so `ι` indexes partitions with at
least one part.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
theorem res_map_rho_of_parts_eq_zero
    (A : FactorizableAction G parts res swap swapIso restr restrIso block) (i : ι)
    (h0 : parts i = 0) (g : G) : (res i).map (A.toAction.ρ g) = 𝟙 _ := by
  rw [← A.factor_diag]
  have : (fun _ : Fin (parts i) ↦ g) = 1 := funext fun j ↦ absurd j.isLt (by omega)
  rw [this, map_one]
  rfl

/-- `not` as a unit of `End Bool`. -/
def flipAut : (End (Bool : Type))ˣ where
  val := TypeCat.ofHom not
  inv := TypeCat.ofHom not
  val_inv := ConcreteCategory.hom_ext _ _ fun b ↦ by cases b <;> rfl
  inv_val := ConcreteCategory.hom_ext _ _ fun b ↦ by cases b <;> rfl

/-- `ℤ` acting on `Bool` through `not`. -/
def flipHom : Multiplicative ℤ →* End (Bool : Type) :=
  (Units.coeHom _).comp (zpowersHom _ flipAut)

/-- The generator acts by `not`. -/
theorem flipHom_ofAdd_one (b : Bool) :
    ConcreteCategory.hom (flipHom (Multiplicative.ofAdd 1)) b = !b := by
  simp [flipHom, flipAut]

/-- `Bool` with `ℤ` acting through `not`. -/
def flipAction : Action Type (Multiplicative ℤ) := ⟨Bool, flipHom⟩

/-- Test partition data: one partition `d = (d₁, d₂)` of two parts of sizes `sz`, on `Bool ∈
Type` with `res = 𝟭`, the swap `σ^* = 𝟭` (with `σ^* 𝟭 ≅ 𝟭` the unitor) and no refinements. -/
abbrev TwoParts (sz : ∀ _ : Unit, Fin 2 → ℕ) :=
  FactorizableAction (Multiplicative ℤ) (fun _ : Unit ↦ 2) (U := fun _ ↦ Type) (fun _ ↦ 𝟭 Type)
    (size := sz) (fun _ _ _ _ _ ↦ 𝟭 Type) (fun _ _ _ _ _ ↦ Functor.rightUnitor _)
    (R := fun _ _ ↦ Empty) (fun r ↦ r.elim) (fun r ↦ r.elim) (fun r ↦ r.elim)

/-- `G²` acting on `p^* Bool = Bool` through the `j`-th factor, for the partition `d = (1, 2)`
(distinct sizes, so the swap condition is vacuous). -/
def coordAction (j : Fin 2) : TwoParts (fun _ ↦ ![1, 2]) where
  toAction := flipAction
  factor _ := flipHom.comp (Pi.evalMonoidHom _ j)
  factor_diag _ _ := rfl
  factor_swap _ a b hab hs _ := by
    exfalso
    revert hab hs
    fin_cases a <;> fin_cases b <;> decide
  factor_restr r := r.elim

/-- The first-factor factorization of `flipAction`, as one object: `ℤ` acts on `Bool` by `not`,
`ℤ²` through the first factor, over the partition `d = (1, 2)` of distinct part sizes (with
equal sizes it is not an object: `not_factorizable_coordActionFst_equal_parts`).
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. Stated with `FactorizableAction` itself as the head of its type (`TwoParts` unfolded). -/
def coordActionFst :
    FactorizableAction (Multiplicative ℤ) (fun _ : Unit ↦ 2) (U := fun _ ↦ Type) (fun _ ↦ 𝟭 Type)
      (size := fun _ ↦ ![1, 2]) (fun _ _ _ _ _ ↦ 𝟭 Type) (fun _ _ _ _ _ ↦ Functor.rightUnitor _)
      (R := fun _ _ ↦ Empty) (fun r ↦ r.elim) (fun r ↦ r.elim) (fun r ↦ r.elim) :=
  coordAction 0

/-- Non-instance (equal parts, FGV p. 51): for the partition `d = (1, 1)` the first-factor
`ℤ²`-action on `Bool` is not a factorization of `flipAction`: it does not commute with the swap
of the two parts (`(1, 0)` acts by `not`, its swap `(0, 1)` by the identity).
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
theorem not_factorizable_coordActionFst_equal_parts :
    ¬ ∃ A : TwoParts (fun _ _ ↦ 1),
      A.toAction = flipAction ∧
        HEq (A.factor ())
          (flipHom.comp (Pi.evalMonoidHom (fun _ : Fin 2 ↦ Multiplicative ℤ) 0)) := by
  rintro ⟨⟨A, factor, _, swp, _⟩, rfl, hf⟩
  have h := congrArg (fun f : Bool ⟶ Bool ↦ ConcreteCategory.hom f true)
    (swp () 0 1 (by decide) rfl (Pi.mulSingle 0 (Multiplicative.ofAdd 1)))
  have hf' : factor () = flipHom.comp (Pi.evalMonoidHom _ 0) := eq_of_heq hf
  simp only [hf'] at h
  change ConcreteCategory.hom (flipHom (Multiplicative.ofAdd 1)) true =
    ConcreteCategory.hom (flipHom 1) true at h
  rw [flipHom_ofAdd_one, map_one] at h
  exact Bool.noConfusion h

/-- Test: the partition `(3, 4)` (index `false`) and its refinement `(1, 2, 4)` (index `true`). -/
abbrev refParts : Bool → ℕ
  | false => 2
  | true => 3

/-- Test: the part sizes of `(3, 4)` and `(1, 2, 4)`. -/
def refSize : ∀ b : Bool, Fin (refParts b) → ℕ
  | false => ![3, 4]
  | true => ![1, 2, 4]

/-- Test: one refinement, from `false = (3, 4)` to `true = (1, 2, 4)`. -/
def RefTest : Bool → Bool → Type
  | false, true => Unit
  | _, _ => Empty

/-- Test: the block map of `(1, 2, 4) → (3, 4)`: `1, 2 ↦` the first part, `4 ↦` the second. -/
def refBlock : ∀ {i j : Bool}, RefTest i j → Fin (refParts j) → Fin (refParts i)
  | false, true, _ => ![0, 0, 1]
  | false, false, r => (r : Empty).elim
  | true, false, r => (r : Empty).elim
  | true, true, r => (r : Empty).elim

/-- Test partition data with a refinement, on `Bool ∈ Type`: `res = 𝟭`, `σ^* = 𝟭`, `q^* = 𝟭`
(all identifications the unitor); all part sizes distinct. -/
abbrev Refined :=
  FactorizableAction (Multiplicative ℤ) refParts (U := fun _ ↦ Type) (fun _ ↦ 𝟭 Type)
    (size := refSize) (fun _ _ _ _ _ ↦ 𝟭 Type) (fun _ _ _ _ _ ↦ Functor.rightUnitor _)
    (R := RefTest) (fun _ ↦ 𝟭 Type) (fun _ ↦ Functor.rightUnitor _) refBlock

/-- The first-factor factorization of `flipAction` over `(3, 4)` and over its refinement
`(1, 2, 4)`: `ℤ` acts on `Bool` by `not`, `ℤ²` and `ℤ³` through the first factor. Stated with
`FactorizableAction` itself as the head of its type (`Refined` unfolded).
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
def refinedFst :
    FactorizableAction (Multiplicative ℤ) refParts (U := fun _ ↦ Type) (fun _ ↦ 𝟭 Type)
      (size := refSize) (fun _ _ _ _ _ ↦ 𝟭 Type) (fun _ _ _ _ _ ↦ Functor.rightUnitor _)
      (R := RefTest) (fun _ ↦ 𝟭 Type) (fun _ ↦ Functor.rightUnitor _) refBlock where
  toAction := flipAction
  factor
    | false => flipHom.comp (Pi.evalMonoidHom _ 0)
    | true => flipHom.comp (Pi.evalMonoidHom _ 0)
  factor_diag i _ := by cases i <;> rfl
  factor_swap i a b hab hs _ := by
    exfalso
    revert hab hs
    cases i <;> fin_cases a <;> fin_cases b <;> decide
  factor_restr {i j} r _ := by
    cases i <;> cases j
    all_goals first | exact (r : Empty).elim | rfl

/-- Non-instance (compatibility between partitions): over `(3, 4)` and its refinement
`(1, 2, 4)`, `ℤ²` through the first factor and `ℤ³` through the third factor do not form a
factorization of `flipAction`, although each satisfies the diagonal condition: restricted to
`(1, 2, 4)`, `(1, 0) ∈ ℤ²` acts by `not`, while `(1, 0) ∘ block = (1, 1, 0)` acts trivially.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
theorem not_factorizable_refined_mismatch :
    ¬ ∃ A : Refined, A.toAction = flipAction ∧
      HEq (A.factor false)
        (flipHom.comp (Pi.evalMonoidHom (fun _ : Fin 2 ↦ Multiplicative ℤ) 0)) ∧
      HEq (A.factor true)
        (flipHom.comp (Pi.evalMonoidHom (fun _ : Fin 3 ↦ Multiplicative ℤ) 2)) := by
  rintro ⟨⟨A, factor, _, _, rst⟩, rfl, h0, h2⟩
  have h := congrArg (fun f : Bool ⟶ Bool ↦ ConcreteCategory.hom f true)
    (rst (i := false) (j := true) () (Pi.mulSingle 0 (Multiplicative.ofAdd 1)))
  have h0' : factor false = flipHom.comp (Pi.evalMonoidHom _ 0) := eq_of_heq h0
  have h2' : factor true = flipHom.comp (Pi.evalMonoidHom _ 2) := eq_of_heq h2
  simp only [h0', h2'] at h
  change ConcreteCategory.hom (flipHom (Multiplicative.ofAdd 1)) true =
    ConcreteCategory.hom (flipHom 1) true at h
  rw [flipHom_ofAdd_one, map_one] at h
  exact Bool.noConfusion h

/-- Every `flipHom g` commutes with `not`. -/
theorem flipHom_comm_not (g : Multiplicative ℤ) :
    flipHom g ≫ TypeCat.ofHom not = TypeCat.ofHom not ≫ flipHom g := by
  have h : Commute (flipHom g) (flipAut : End (Bool : Type)) :=
    ((Commute.refl flipAut).zpow_left _).map (Units.coeHom _)
  have h' := h.eq
  simp only [End.mul_def] at h'
  exact h'.symm

/-- `not : Bool → Bool` as a non-identity endomorphism of `coordActionFst`: it commutes with the
`ℤ`-action and with the `ℤ²`-action on `p^* Bool = Bool`.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
def flipEndo : FactorizableAction.Hom coordActionFst coordActionFst where
  hom := ⟨TypeCat.ofHom not, flipHom_comm_not⟩
  comm _ h := flipHom_comm_not (h 0)

/-- `flipEndo` is not the identity. -/
theorem flipEndo_ne_id : flipEndo.hom.hom ≠ 𝟙 _ := fun h ↦ by
  have := congrArg (fun f : (Bool : Type) ⟶ Bool ↦ ConcreteCategory.hom f true) h
  exact Bool.noConfusion this

/-- Non-instance: the trivial `G²`-action is not a factorization of `flipAction`, since on the
diagonal it must be `not`.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
theorem not_factorizable_trivial : ¬ ∃ A : TwoParts (fun _ ↦ ![1, 2]),
      A.toAction = flipAction ∧ A.factor () = 1 := by
  rintro ⟨⟨A, factor, diag, _, _⟩, rfl, hf⟩
  have h := congrArg (fun f : Bool ⟶ Bool ↦ ConcreteCategory.hom f true)
    (diag () (Multiplicative.ofAdd 1))
  have hf' : factor () = 1 := hf
  simp only [hf'] at h
  change true = ConcreteCategory.hom (flipHom (Multiplicative.ofAdd 1)) true at h
  rw [flipHom_ofAdd_one] at h
  exact Bool.noConfusion h

/-- The identity of `Bool` is not a morphism from the first-factor to the second-factor
factorization: morphisms must respect the `G²`-actions, not only the `G`-action.
Catalogue: rt-con-categories-analogous-d-n-partially-symmetrized-powers-x. -/
theorem not_hom_coordAction :
    ¬ ∃ f : FactorizableAction.Hom (coordAction 0) (coordAction 1), f.hom.hom = 𝟙 _ := by
  rintro ⟨f, hf⟩
  have h := congrArg (fun g : Bool ⟶ Bool ↦ ConcreteCategory.hom g true)
    (f.comm () (Pi.mulSingle 0 (Multiplicative.ofAdd 1)))
  rw [hf] at h
  change ConcreteCategory.hom (flipHom (Multiplicative.ofAdd 1)) true =
    ConcreteCategory.hom (flipHom 1) true at h
  rw [flipHom_ofAdd_one, map_one] at h
  exact Bool.noConfusion h

end Factorizable

end VanishingAveragingSanity

end
