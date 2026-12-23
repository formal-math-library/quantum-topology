import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Mathlib.Algebra.Order.Positive.Field


noncomputable section

open CategoryTheory AlgebraicGeometry

namespace PositiveAtlasPointRat

local notation "𝕃" n:max => AddMonoidAlgebra ℚ (Fin n →₀ ℤ)

local notation "𝕩" j:max => AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)

instance (n : ℕ) : IsFractionRing (𝕃 n) (standardTorus n).functionField :=
  functionField_isFractionRing_of_affine (.of (𝕃 n))

theorem coeff_one_nonneg (n : ℕ) (m : Fin n →₀ ℤ) : 0 ≤ (1 : 𝕃 n).coeff m := by
  rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem coeff_x_nonneg {n : ℕ} (j : Fin n) (m : Fin n →₀ ℤ) : 0 ≤ (𝕩 j).coeff m := by
  rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> norm_num

theorem coordinates_refl (n : ℕ) :
    (Scheme.PartialIso.refl (standardTorus n)).coordinates = algebraMap (𝕃 n) _ := by
  have key : ∀ {R S : CommRingCat} (f : R ⟶ S),
      (Scheme.ΓSpecIso R).inv ≫ (Spec.map f).appTop ≫ (Scheme.ΓSpecIso S).hom = f := by
    intro R S f; simp
  have h : (Scheme.PartialIso.refl (standardTorus n)).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫ 𝟙 _ ≫
      (⊤ : (standardTorus n).Opens).ι = _
    rw [Category.id_comp]
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  rw [Scheme.PartialIso.coordinates, h, Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (key _)

def tautAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Unit
  nonempty := inferInstance
  chart _ := .refl _
  isPositiveFraction_coordinates _ _ j := by
    rw [coordinates_refl]
    exact ⟨𝕩 j, 1, by simp, one_ne_zero, coeff_x_nonneg j, coeff_one_nonneg n,
      by simp, by simp⟩
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg n, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩

theorem isPositiveFraction_algebraMap {n : ℕ} (f : (tautAtlas n).positiveSemifield) :
    IsPositiveFraction (algebraMap (𝕃 n) _) (f : (standardTorus n).functionField) := by
  have := f.2 ()
  rwa [show (tautAtlas n).chart () = .refl _ from rfl, coordinates_refl] at this

def evalOne (n : ℕ) : 𝕃 n →ₐ[ℚ] ℚ := AddMonoidAlgebra.lift ℚ ℚ (Fin n →₀ ℤ) 1

theorem evalOne_pos {n : ℕ} {a : 𝕃 n} (ha : a ≠ 0) (hac : ∀ m, 0 ≤ a.coeff m) :
    0 < evalOne n a := by
  rw [evalOne, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  simp only [MonoidHom.one_apply, smul_eq_mul, mul_one]
  refine Finset.sum_pos (fun m hm => lt_of_le_of_ne (hac m)
    (Ne.symm (Finsupp.mem_support_iff.mp hm))) ?_
  rw [Finsupp.support_nonempty_iff]
  exact fun h => ha (AddMonoidAlgebra.coeff_eq_zero.mp h)

def evalOneFrac {n : ℕ} {f : (standardTorus n).functionField}
    (hf : IsPositiveFraction (algebraMap (𝕃 n) _) f) : {x : ℚ // 0 < x} :=
  ⟨evalOne n hf.choose / evalOne n hf.choose_spec.choose,
    div_pos (evalOne_pos hf.choose_spec.choose_spec.1 hf.choose_spec.choose_spec.2.2.1)
      (evalOne_pos hf.choose_spec.choose_spec.2.1 hf.choose_spec.choose_spec.2.2.2.1)⟩

theorem evalOne_div_eq {n : ℕ} {f : (standardTorus n).functionField} {a b a' b' : 𝕃 n}
    (hb : evalOne n b ≠ 0) (hb' : evalOne n b' ≠ 0)
    (h : f * algebraMap (𝕃 n) _ b = algebraMap (𝕃 n) _ a)
    (h' : f * algebraMap (𝕃 n) _ b' = algebraMap (𝕃 n) _ a') :
    evalOne n a / evalOne n b = evalOne n a' / evalOne n b' := by
  have key : a * b' = a' * b := by
    apply IsFractionRing.injective (𝕃 n) (standardTorus n).functionField
    rw [map_mul, map_mul, ← h, ← h']; ring
  have := congrArg (evalOne n) key
  rw [map_mul, map_mul] at this
  rw [div_eq_div_iff hb hb']
  exact this

def evalOneFun (n : ℕ) (f : (tautAtlas n).positiveSemifield) : {x : ℚ // 0 < x} :=
  evalOneFrac (isPositiveFraction_algebraMap f)

theorem evalOneFun_val {n : ℕ} (f : (tautAtlas n).positiveSemifield) {a b : 𝕃 n}
    (hb : evalOne n b ≠ 0) (h : (f : (standardTorus n).functionField) *
      algebraMap (𝕃 n) _ b = algebraMap (𝕃 n) _ a) :
    (evalOneFun n f : ℚ) = evalOne n a / evalOne n b :=
  evalOne_div_eq (evalOne_pos (isPositiveFraction_algebraMap f).choose_spec.choose_spec.2.1
    (isPositiveFraction_algebraMap f).choose_spec.choose_spec.2.2.2.1).ne' hb
    (isPositiveFraction_algebraMap f).choose_spec.choose_spec.2.2.2.2.2 h

def evalOnePoint (n : ℕ) : (tautAtlas n).Point {x : ℚ // 0 < x} where
  toFun := evalOneFun n
  map_add' f g h e := by
    obtain ⟨a, b, -, hb, -, hbc, -, hf⟩ := isPositiveFraction_algebraMap f
    obtain ⟨c, d, -, hd, -, hdc, -, hg⟩ := isPositiveFraction_algebraMap g
    have hb' := (evalOne_pos hb hbc).ne'
    have hd' := (evalOne_pos hd hdc).ne'
    apply Subtype.ext
    rw [Positive.coe_add, evalOneFun_val f hb' hf, evalOneFun_val g hd' hg,
      evalOneFun_val h (a := a * d + c * b) (b := b * d)
        (by rw [map_mul]; exact mul_ne_zero hb' hd')
        (by rw [e, map_add, map_mul, map_mul, map_mul, ← hf, ← hg]; ring)]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  map_mul' f g h e := by
    obtain ⟨a, b, -, hb, -, hbc, -, hf⟩ := isPositiveFraction_algebraMap f
    obtain ⟨c, d, -, hd, -, hdc, -, hg⟩ := isPositiveFraction_algebraMap g
    have hb' := (evalOne_pos hb hbc).ne'
    have hd' := (evalOne_pos hd hdc).ne'
    apply Subtype.ext
    rw [Positive.val_mul, evalOneFun_val f hb' hf, evalOneFun_val g hd' hg,
      evalOneFun_val h (a := a * c) (b := b * d)
        (by rw [map_mul]; exact mul_ne_zero hb' hd')
        (by rw [e, map_mul, map_mul, ← hf, ← hg]; ring)]
    rw [map_mul, map_mul]
    field_simp

def evalOnePointRat (n : ℕ) : (tautAtlas n).Point ℚ where
  toFun f := (evalOneFun n f : ℚ)
  map_add' f g h e := by
    have := congrArg Subtype.val ((evalOnePoint n).map_add' f g h e)
    rwa [Positive.coe_add] at this
  map_mul' f g h e := by
    have := congrArg Subtype.val ((evalOnePoint n).map_mul' f g h e)
    rwa [Positive.val_mul] at this

def evalOnePointRatTwo : (tautAtlas 2).Point ℚ := evalOnePointRat 2

theorem x_mem_positiveSemifield :
    ((tautAtlas 2).chart ()).coordinates (𝕩 0) ∈ (tautAtlas 2).positiveSemifield :=
  fun β => (tautAtlas 2).isPositiveFraction_coordinates β () 0

theorem one_add_x_mem_positiveSemifield :
    ((tautAtlas 2).chart ()).coordinates (1 + 𝕩 0) ∈ (tautAtlas 2).positiveSemifield := by
  intro _
  change IsPositiveFraction (Scheme.PartialIso.refl _).coordinates
    ((Scheme.PartialIso.refl _).coordinates (1 + 𝕩 0))
  rw [coordinates_refl]
  refine ⟨1 + 𝕩 0, 1, ?_, one_ne_zero, fun m => ?_, coeff_one_nonneg 2, by simp, by simp⟩
  · intro h
    have := congrArg (evalOne 2) h
    simp [evalOne] at this
  · rw [AddMonoidAlgebra.coeff_add]
    exact add_nonneg (coeff_one_nonneg 2 m) (coeff_x_nonneg 0 m)

theorem evalOnePointRatTwo_x_and_one_add_x :
    evalOnePointRatTwo.toFun ⟨_, x_mem_positiveSemifield⟩ = 1 ∧
      evalOnePointRatTwo.toFun ⟨_, one_add_x_mem_positiveSemifield⟩ = 2 := by
  constructor
  · refine (evalOneFun_val ⟨_, x_mem_positiveSemifield⟩ (a := 𝕩 0) (b := 1) (by simp) ?_).trans ?_
    · change (Scheme.PartialIso.refl _).coordinates (𝕩 0) * _ = _
      rw [coordinates_refl]; simp
    · simp [evalOne]
  · refine (evalOneFun_val ⟨_, one_add_x_mem_positiveSemifield⟩ (a := 1 + 𝕩 0) (b := 1)
      (by simp) ?_).trans ?_
    · change (Scheme.PartialIso.refl _).coordinates (1 + 𝕩 0) * _ = _
      rw [coordinates_refl]; simp
    · simp [evalOne]
      norm_num

theorem not_exists_commGroup_rat_mul :
    ¬ ∃ G : CommGroup ℚ, ∀ a b : ℚ, @HMul.hMul ℚ ℚ ℚ (@instHMul ℚ G.toMul) a b = a * b := by
  rintro ⟨G, hG⟩
  have h0 := @mul_inv_cancel ℚ G.toGroup 0
  have h1 := @one_mul ℚ G.toMulOneClass (1 : ℚ)
  rw [hG, zero_mul] at h0
  rw [hG, ← h0, zero_mul] at h1
  exact zero_ne_one h1

theorem zero_no_inverse_rat : ∀ b : ℚ, (0 : ℚ) * b ≠ 1 := fun b => by
  rw [zero_mul]; exact zero_ne_one

theorem evalOnePointRatTwo_eq_coe :
    (∃ G : CommGroup {x : ℚ // 0 < x}, ∀ a b : {x : ℚ // 0 < x},
      ((@HMul.hMul _ _ _ (@instHMul _ G.toMul) a b : {x : ℚ // 0 < x}) : ℚ) = (a : ℚ) * b) ∧
      ∀ f, evalOnePointRatTwo.toFun f = ((evalOnePoint 2).toFun f : ℚ) :=
  ⟨⟨inferInstance, fun a b => Positive.val_mul a b⟩, fun _ => rfl⟩

end PositiveAtlasPointRat
