/-
Tests of basic data with signs.
-/
import Canon.Lemmas.FurtherTheory.RelativeModular.SignedBasicData
import Canon.Lemmas.FurtherTheory.RelativeModular.WeightRepBasicData
import Canon.Lemmas.RelativeModular.Pointed
import Canon.Lemmas.TensorCat.PointedFiber
import Canon.RelativeModular.Spherical.SignedBasicData
import Mathlib.Algebra.Category.FGModuleCat.Basic
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Tests of basic data with signs

* The notion of the source: on a family that has basic data of the source, the basic data with signs
  are these. This is so exactly when the signs of the objects are all `1`.
* Basic data with signs exist exactly for the families of simple objects, without non-zero morphisms
  between different ones, in which `V i` is isomorphic to the dual of `V i*`. Two of them have the
  same involution, and their isomorphisms differ by scalars, equal for `i` and `i*`.
* The sign of an object with `i* = i` is its second Frobenius–Schur indicator.
* Examples: the lines of an abelian group for every pivotal structure, among them the lines of `ℤ/2`
  with the pivotal structure by signs, where the odd one has the sign `-1`; the weight modules `V_α`
  of quantum `sl(2)`.
* Non-examples: a line without its dual, an object that occurs twice, an object that is not simple.
-/

namespace FurtherTheory.SignedBasicDataSanity

open CategoryTheory MonoidalCategory TensorCat

universe w v u

/-! ### Properties -/

section Properties

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {I : Type*} {V : I → C} {star star' : I → I}

/-- Property. On a family that has basic data of the source, the basic data with signs are the basic
data of the source. -/
theorem bijective_signed (h : Nonempty (BasicData k V)) :
    Function.Bijective fun D : BasicData k V => (⟨D.star, D.signed⟩ : Σ s, SignedBasicData k V s) := by
  obtain ⟨D₀⟩ := h
  refine ⟨fun ⟨_, _, _, _, _, _⟩ ⟨_, _, _, _, _, _⟩ h => by cases h; rfl, fun ⟨s, D⟩ => ?_⟩
  exact ⟨{ D with
    star := s
    pairing_eq := fun i j h h' => (D.pairing_eq i j h h').trans
      (by rw [D₀.indicatorSign_eq_one i, one_smul]) }, rfl⟩

/-- Property. A family with basic data with signs has basic data of the source exactly when the
signs are all `1`. -/
theorem nonempty_basicData_iff (D : SignedBasicData k V star) :
    Nonempty (BasicData k V) ↔ ∀ i, indicatorSign k (V i) = 1 :=
  ⟨fun ⟨D⟩ => D.indicatorSign_eq_one, fun h => ⟨{ D with
    star := star
    pairing_eq := fun i j h₁ h₂ => (D.pairing_eq i j h₁ h₂).trans (by rw [h i, one_smul]) }⟩⟩

/-- Property. In a finite family the objects with `i* ≠ i` come in pairs. -/
theorem even_card_star_ne [Finite I] (D : SignedBasicData k V star) :
    Even (Nat.card {i // star i ≠ i}) := by
  have := Fintype.ofFinite {i // star i ≠ i}
  let σ : Equiv.Perm {i // star i ≠ i} := Function.Involutive.toPerm
    (fun i => ⟨star i, fun h => i.2 (by rw [D.star_star] at h; exact h.symm)⟩)
    fun i => Subtype.ext (D.star_star i)
  by_contra h
  rw [Nat.card_eq_fintype_card, even_iff_two_dvd] at h
  obtain ⟨i, hi⟩ := σ.exists_fixed_point_of_prime (n := 1) h
    (Equiv.ext fun i => Subtype.ext (D.star_star i))
  exact i.2 (congrArg Subtype.val hi)

/-- Property. The index `i*` is the one `j` for which `V i` is dual to `V j`. -/
theorem star_eq_iff (D : SignedBasicData k V star) {i j : I} :
    star i = j ↔ Nonempty (V i ≅ ((V j)ᘁ : C)) := by
  refine ⟨fun h => ⟨D.iso i j h⟩, fun ⟨e⟩ => ?_⟩
  obtain ⟨w, -⟩ := existsUnique_familyIso e
  exact BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero (D.iso _ i (D.star_star i) ≪≫ w.symm)

/-- Property. Basic data with signs exist exactly for the families of simple objects, without
non-zero morphisms between different ones, in which every `V i` is isomorphic to the dual of
`V i*`. -/
theorem nonempty_iff :
    Nonempty (SignedBasicData k V star) ↔ (∀ i, ModifiedTrace.IsSimple k (V i)) ∧
      (∀ i j, i ≠ j → ∀ f : V i ⟶ V j, f = 0) ∧ ∀ i, Nonempty (V i ≅ ((V (star i))ᘁ : C)) :=
  ⟨fun ⟨D⟩ => ⟨D.isSimple, D.hom_eq_zero, fun i => ⟨D.iso i _ rfl⟩⟩,
    fun ⟨hs, h0, hd⟩ => nonempty_signedBasicData hs h0 hd⟩

omit [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] in
/-- Multiples of an isomorphism with simple source are equal only for equal factors. -/
private theorem eq_of_smul_hom_eq {X Y : C} (hX : ModifiedTrace.IsSimple k X) (e : X ≅ Y) {a b : k}
    (h : a • e.hom = b • e.hom) : a = b :=
  hX.1 (by
    change a • 𝟙 X = b • 𝟙 X
    rw [← e.hom_inv_id, ← Linear.smul_comp, h, Linear.smul_comp])

/-- Property. The isomorphism `w_{i*}` is, up to the sign of `V i`, the pivotal isomorphism of
`V i*` followed by the dual of `w_i`. -/
theorem iso_eq_smul (D : SignedBasicData k V star) {i j : I} (h : star i = j) (h' : star j = i) :
    (D.iso j i h').hom = indicatorSign k (V i) •
      ((PivotalCategoryB.pivotalIso (V j)).hom ≫ rightAdjointMate (D.iso i j h).hom) :=
  (signedFamilyIso_iff _ _ _).1 (D.pairing_eq i j h h')

/-- Property. The sign of an object with `i* = i` is its second Frobenius–Schur indicator. -/
theorem sign_eq_indicator (D : SignedBasicData k V star) {i : I} (hi : star i = i) :
    ((indicatorSign k (V i) : ℤ) : k) = FrobeniusSchur.indicator k 2 (V i) :=
  cast_indicatorSign (D.isSimple i) (D.iso i i hi)

/-- Property. Two basic data with signs on the same objects have the same involution, and their
isomorphisms differ by a scalar for each index, which is the same for `i` and `i*`. -/
theorem exists_scalars (D : SignedBasicData k V star) (D' : SignedBasicData k V star') :
    star' = star ∧ ∃ c : I → kˣ, (∀ i, c (star i) = c i) ∧
      ∀ i j h h', (D'.iso i j h').hom = (c i : k) • (D.iso i j h).hom := by
  obtain rfl : star' = star := funext fun i => (star_eq_iff D').2 ⟨D.iso i _ rfl⟩
  refine ⟨rfl, ?_⟩
  have key : ∀ i, ∃ c : kˣ, ∀ j h, (D'.iso i j h).hom = (c : k) • (D.iso i j h).hom := by
    intro i
    obtain ⟨a, ha⟩ := (D.isSimple i).2 ((D'.iso i _ rfl).hom ≫ (D.iso i _ rfl).inv)
    have ha' : (D'.iso i _ rfl).hom = a • (D.iso i _ rfl).hom := by
      rw [← cancel_mono (D.iso i _ rfl).inv, ← ha, Linear.smul_comp, Iso.hom_inv_id]
    refine ⟨Units.mk0 a fun h => (D.isSimple i).id_ne_zero ?_, fun j h => ?_⟩
    · rw [← (D'.iso i _ rfl).hom_inv_id, ha', h, zero_smul, Limits.zero_comp]
    · subst h
      exact ha'
  choose c hc using key
  refine ⟨c, fun i => Units.ext ?_, fun i j h _ => hc i j h⟩
  have hi := D.star_star i
  have h1 := iso_eq_smul D' rfl hi
  rw [hc _ _ hi, hc i _ rfl, show rightAdjointMate ((c i : k) • (D.iso i _ rfl).hom) =
      (c i : k) • rightAdjointMate (D.iso i _ rfl).hom by simp [rightAdjointMate],
    Linear.comp_smul, smul_comm, ← iso_eq_smul D rfl hi] at h1
  exact eq_of_smul_hom_eq (D.isSimple _) _ h1

end Properties

/-! ### Lines -/

section Lines

variable {Γ : Type} [AddCommGroup Γ]

/-- The lines of a group `Γ`: the objects are its elements, the product adds them, and the
morphisms from `u` to `v` are the rational numbers if `u = v` and zero otherwise. -/
abbrev Lines (Γ : Type) [AddCommGroup Γ] : Type := Pointed (trivialBicharacter Γ ℚ)

/-- The line of an element. -/
abbrev line (u : Γ) : Lines Γ := ⟨u⟩

/-- Example. For every pivotal structure the lines have basic data with signs, for the inverse of the
group as involution. -/
theorem nonempty_lines [PivotalCategoryB (Lines Γ)] :
    Nonempty (SignedBasicData ℚ (line : Γ → Lines Γ) fun u => -u) :=
  nonempty_signedBasicData (fun _ => Pointed.isSimple _)
    (fun _ _ h f => Pointed.eq_zero_of_deg_ne f h) fun u => ⟨Pointed.isoOfUnit 1 (neg_neg u).symm⟩

/-- Example. The two lines of `ℤ/2` have a pivotal structure by signs, for which the odd one, its
own dual, has the sign `-1`. They have basic data with signs, in which the two pairings of the odd
line with itself are opposite, and no basic data of the source. -/
theorem exists_sign_eq_neg_one : ∃ _ : PivotalCategoryB (Lines (ZMod 2)),
    indicatorSign ℚ (line (0 : ZMod 2)) = 1 ∧ indicatorSign ℚ (line (1 : ZMod 2)) = -1 ∧
      Nonempty (SignedBasicData ℚ (line : ZMod 2 → Lines (ZMod 2)) id) ∧
      IsEmpty (BasicData ℚ (line : ZMod 2 → Lines (ZMod 2))) := by
  let _ : PivotalCategoryB (Lines (ZMod 2)) :=
    Pointed.pivotalOfCharacter (fun z : ZMod 2 => if z = 0 then (1 : ℚˣ) else -1)
      (by decide +kernel)
  have hid : (fun u : ZMod 2 => -u) = id := by decide
  obtain ⟨D⟩ := hid ▸ nonempty_lines (Γ := ZMod 2)
  have key (z : ZMod 2) : ((indicatorSign ℚ (line z) : ℤ) : ℚ) =
      Pointed.scalar (PivotalCategoryB.pivotalIso (line z)).hom := by
    have hs := congrArg Pointed.scalar (iso_eq_smul D (i := z) (j := z) rfl rfl)
    have h := congrArg Pointed.scalar (D.iso z z rfl).hom_inv_id
    rw [Pointed.scalar_comp, Pointed.scalar_id] at h
    have h0 : Pointed.scalar (D.iso z z rfl).hom ≠ 0 := left_ne_zero_of_mul_eq_one h
    rw [units_smul_eq_cast_smul ℚ, Pointed.scalar_smul, Pointed.scalar_comp,
      Pointed.scalar_rightAdjointMate, smul_eq_mul, ← mul_assoc] at hs
    have h1 := mul_right_cancel₀ h0 ((one_mul _).trans hs)
    rcases Int.units_eq_one_or (indicatorSign ℚ (line z)) with h | h <;> rw [h] at h1 ⊢ <;>
      push_cast at h1 ⊢ <;> linarith
  have h0 : indicatorSign ℚ (line (0 : ZMod 2)) = 1 :=
    Units.ext (Int.cast_injective (α := ℚ) ((key 0).trans (by simp)))
  have h1 : indicatorSign ℚ (line (1 : ZMod 2)) = -1 :=
    Units.ext (Int.cast_injective (α := ℚ) ((key 1).trans (by simp)))
  exact ⟨inferInstance, h0, h1, ⟨D⟩, ⟨fun D' =>
    absurd ((D'.indicatorSign_eq_one 1).symm.trans h1) (by decide)⟩⟩

/-- Non-example. A line without its dual is not enough. -/
theorem isEmpty_one_line [PivotalCategoryB (Lines ℤ)] (star : Unit → Unit) :
    IsEmpty (SignedBasicData ℚ (fun _ : Unit => line (1 : ℤ)) star) :=
  ⟨fun D => by simpa using Pointed.deg_eq_of_iso (D.iso () _ rfl)⟩

/-- Non-example. No object may occur twice. -/
theorem isEmpty_twice [PivotalCategoryB (Lines ℤ)] (star : Bool → Bool) :
    IsEmpty (SignedBasicData ℚ (fun _ : Bool => line (0 : ℤ)) star) :=
  ⟨fun D => Bool.false_ne_true
    (BasicData.index_eq_of_iso D.isSimple D.hom_eq_zero (i := false) (j := true) (Iso.refl _))⟩

end Lines

/-! ### Other examples -/

/-- Non-example. The objects must be simple: a vector space of dimension two is not. -/
theorem isEmpty_plane [PivotalCategoryB (FGModuleCat.{0} ℚ)] (star : Unit → Unit) :
    IsEmpty (SignedBasicData ℚ (fun _ : Unit => FGModuleCat.of ℚ (Fin 2 → ℚ)) star) :=
  ⟨fun D => by
    obtain ⟨a, ha⟩ := (D.isSimple ()).2
      (FGModuleCat.ofHom (LinearMap.single ℚ (fun _ : Fin 2 => ℚ) 0 ∘ₗ LinearMap.proj 0))
    have h (v : Fin 2 → ℚ) (i : Fin 2) : a * v i = (Pi.single 0 (v 0) : Fin 2 → ℚ) i :=
      congrArg (fun f => f.hom.hom v i) ha
    have h0 := h 1 0
    have h1 := h 1 1
    simp at h0 h1
    exact zero_ne_one (h1.symm.trans h0)⟩

open QuantumGroup.SemiRestricted in
/-- Example. The weight modules `V_α` of quantum `sl(2)` at `q = exp (π i / r)`, one for each class
of numbers `α` modulo `2 r` that are not integers, have basic data with the signs `1`. -/
theorem nonempty_weightModules (r : ℕ) [NeZero r] :
    (∃ star, Nonempty (SignedBasicData ℂ (fun i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) //
      ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)} => WeightRep.typical r i.1.out) star)) ∧
    ∀ i : {x : ℂ ⧸ AddSubgroup.zmultiples (2 * r : ℂ) // ∀ n : ℤ, x ≠ ((n : ℂ) : ℂ ⧸ _)},
      indicatorSign ℂ (WeightRep.typical r i.1.out) = 1 :=
  let ⟨D⟩ := WeightModules.nonempty_basicData (r := r)
  ⟨⟨_, ⟨D.signed⟩⟩, D.indicatorSign_eq_one⟩

end FurtherTheory.SignedBasicDataSanity
