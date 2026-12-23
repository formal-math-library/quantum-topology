/-
Tests for congruence subgroups and the Bianchi groups.
-/
import Canon.Lemmas.Hyperbolic.Borromean.Congruence
import Canon.Lemmas.Hyperbolic.ConjugateModel
import Canon.Lemmas.Hyperbolic.CuspEnds
import Canon.Lemmas.Hyperbolic.PicardVolume
import Canon.Published2.Bianchi
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups

/-!
# Tests for congruence subgroups and the Bianchi groups

* `principalCongruenceSubgroup`: membership entry by entry; over the integers and in size two it is
  Mathlib's `CongruenceSubgroup.Gamma`; the levels `(1)` and `(0)`; intersections; normality and
  finite index; over `ℤ[i]` the matrix `(1, 2 - i; 0, 1)` has level `2 - i` and `(1, 1; 0, 1)` has
  not.
* `isometryGroup`: the orbit space of hyperbolic 3-space by the congruence subgroup of level `2 - i`
  of the Picard group is a hyperbolic 3-manifold of finite volume, whereas the Picard group has a
  rotation; the groups of a matrix and of its negative agree.
* `extendedIsometryGroup`: its elements for `ℤ[i]`, those that preserve orientation, and an isometry
  that is not in it.
-/

namespace Published2.BianchiSanity

open Hyperbolic Matrix Published2.Bianchi

/-! ### Congruence subgroups -/

section Congruence

variable {n : Type*} [Fintype n] [DecidableEq n] {O : Type*} [CommRing O]

/-- A matrix of determinant one is in the principal congruence subgroup exactly when all entries of
its difference from the identity matrix lie in the ideal. -/
theorem mem_principalCongruenceSubgroup_iff (𝔞 : Ideal O) (g : SpecialLinearGroup n O) :
    g ∈ principalCongruenceSubgroup n 𝔞 ↔ ∀ i j, g i j - (1 : Matrix n n O) i j ∈ 𝔞 := by
  rw [principalCongruenceSubgroup, MonoidHom.mem_ker, SpecialLinearGroup.ext_iff]
  refine forall₂_congr fun i j => ?_
  rw [← Ideal.Quotient.eq, SpecialLinearGroup.map_apply_coe, RingHom.mapMatrix_apply,
    Matrix.map_apply, SpecialLinearGroup.coe_one]
  rcases eq_or_ne i j with rfl | h
  · rw [one_apply_eq, one_apply_eq, map_one]
  · rw [one_apply_ne h, one_apply_ne h, map_zero]

/-- Over the integers and in size two, the principal congruence subgroup of level `N` is Mathlib's
congruence subgroup `Γ(N)`. -/
theorem principalCongruenceSubgroup_int (N : ℕ) :
    principalCongruenceSubgroup (Fin 2) (Ideal.span {(N : ℤ)}) = CongruenceSubgroup.Gamma N := by
  ext g
  rw [mem_principalCongruenceSubgroup_iff, CongruenceSubgroup.Gamma_mem]
  have h1 : ∀ x : ℤ, (x : ZMod N) = 1 ↔ x - 1 ∈ Ideal.span {(N : ℤ)} := fun x => by
    rw [Ideal.mem_span_singleton, ← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_one,
      sub_eq_zero]
  have h0 : ∀ x : ℤ, (x : ZMod N) = 0 ↔ x - 0 ∈ Ideal.span {(N : ℤ)} := fun x => by
    rw [Ideal.mem_span_singleton, sub_zero, ZMod.intCast_zmod_eq_zero_iff_dvd]
  rw [h1, h0, h0, h1]
  simp [Fin.forall_fin_two, and_assoc]

/-- The principal congruence subgroup of level `(1)` is the whole group. -/
theorem principalCongruenceSubgroup_top :
    principalCongruenceSubgroup n (⊤ : Ideal O) = ⊤ :=
  (Subgroup.eq_top_iff' _).2 fun g =>
    (mem_principalCongruenceSubgroup_iff _ g).2 fun _ _ => Submodule.mem_top

/-- The principal congruence subgroup of level `(0)` is trivial. -/
theorem principalCongruenceSubgroup_bot :
    principalCongruenceSubgroup n (⊥ : Ideal O) = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).2 fun g hg =>
    (SpecialLinearGroup.ext_iff _ _).2 fun i j => ?_
  have h := (mem_principalCongruenceSubgroup_iff _ g).1 hg i j
  rw [Ideal.mem_bot, sub_eq_zero] at h
  exact h

/-- The matrices of two levels are those of the intersection of the two ideals. -/
theorem principalCongruenceSubgroup_inf (𝔞 𝔟 : Ideal O) :
    principalCongruenceSubgroup n (𝔞 ⊓ 𝔟) =
      principalCongruenceSubgroup n 𝔞 ⊓ principalCongruenceSubgroup n 𝔟 := by
  ext g
  simp only [Subgroup.mem_inf, mem_principalCongruenceSubgroup_iff, Ideal.mem_inf]
  exact ⟨fun h => ⟨fun i j => (h i j).1, fun i j => (h i j).2⟩, fun h i j => ⟨h.1 i j, h.2 i j⟩⟩

/-- A principal congruence subgroup is normal. -/
theorem normal_principalCongruenceSubgroup (𝔞 : Ideal O) :
    (principalCongruenceSubgroup n 𝔞).Normal :=
  MonoidHom.normal_ker _

/-- A principal congruence subgroup has finite index when the ring is finite modulo the ideal. -/
theorem finiteIndex_principalCongruenceSubgroup (𝔞 : Ideal O) [Finite (O ⧸ 𝔞)] :
    (principalCongruenceSubgroup n 𝔞).FiniteIndex := by
  have : Finite (SpecialLinearGroup n (O ⧸ 𝔞)) :=
    Finite.of_injective (fun g : SpecialLinearGroup n (O ⧸ 𝔞) => (g : Matrix n n (O ⧸ 𝔞)))
      Subtype.val_injective
  exact Subgroup.finiteIndex_ker _

/-- The matrix `(1, a; 0, 1)`. -/
def upper (a : O) : SpecialLinearGroup (Fin 2) O :=
  ⟨!![1, a; 0, 1], by simp [det_fin_two]⟩

/-- The matrix `(1, a; 0, 1)` has level `𝔞` exactly when `a` lies in `𝔞`. -/
theorem upper_mem_principalCongruenceSubgroup_iff (𝔞 : Ideal O) (a : O) :
    upper a ∈ principalCongruenceSubgroup (Fin 2) 𝔞 ↔ a ∈ 𝔞 := by
  rw [mem_principalCongruenceSubgroup_iff]
  simp [Fin.forall_fin_two, upper]

end Congruence

/-- The matrix `(1, 2 - i; 0, 1)` is in the principal congruence subgroup of level `2 - i` of the
Picard group, and `(1, 1; 0, 1)` is not. -/
theorem upper_mem_and_notMem :
    upper ⟨2, -1⟩ ∈ principalCongruenceSubgroup (Fin 2) (Ideal.span {(⟨2, -1⟩ : GaussianInt)}) ∧
      upper 1 ∉ principalCongruenceSubgroup (Fin 2) (Ideal.span {(⟨2, -1⟩ : GaussianInt)}) := by
  refine ⟨(upper_mem_principalCongruenceSubgroup_iff _ _).2 (Ideal.mem_span_singleton_self _),
    fun h => ?_⟩
  obtain ⟨w, hw⟩ := Ideal.mem_span_singleton.1
    ((upper_mem_principalCongruenceSubgroup_iff _ _).1 h)
  have h1 := congrArg Zsqrtd.re hw
  have h2 := congrArg Zsqrtd.im hw
  simp only [Zsqrtd.re_one, Zsqrtd.im_one, Zsqrtd.re_mul, Zsqrtd.im_mul] at h1 h2
  omega

/-! ### Groups of isometries -/

/-- A matrix and its negative give the same group of isometries. -/
theorem isometryGroup_zpowers_neg {O : Type*} [CommRing O] (φ : O →+* ℂ)
    (g : SpecialLinearGroup (Fin 2) O) :
    isometryGroup φ (Subgroup.zpowers (-g)) = isometryGroup φ (Subgroup.zpowers g) := by
  have h : (moebius.comp (SpecialLinearGroup.map φ)) (-1) = 1 := by
    refine (moebius_eq_one_iff _).2 (Or.inr ((SpecialLinearGroup.ext_iff _ _).2 fun i j => ?_))
    simp [SpecialLinearGroup.map_apply_coe, Matrix.one_apply, apply_ite]
  rw [isometryGroup, isometryGroup, MonoidHom.map_zpowers, MonoidHom.map_zpowers,
    ← neg_one_mul g, map_mul, h, one_mul]

/-- An isometry is in the group given by the principal congruence subgroup of level `𝔞` of the
Picard group exactly when it is the Möbius transformation of a matrix of determinant one with
Gaussian integer entries that is congruent to the identity modulo `𝔞`. -/
theorem mem_isometryGroup_principalCongruenceSubgroup_iff (𝔞 : Ideal GaussianInt)
    (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    h ∈ isometryGroup GaussianInt.toComplex (principalCongruenceSubgroup (Fin 2) 𝔞) ↔
      ∃ g : SpecialLinearGroup (Fin 2) GaussianInt,
        (g 0 0 - 1 ∈ 𝔞 ∧ g 0 1 ∈ 𝔞 ∧ g 1 0 ∈ 𝔞 ∧ g 1 1 - 1 ∈ 𝔞) ∧
          ∀ p : UpperHalfSpace, h p = poincareExtension (Picard.toSL g) p := by
  constructor
  · rintro ⟨g, hg, rfl⟩
    have hg' := (mem_principalCongruenceSubgroup_iff _ g).1 hg
    refine ⟨g, ⟨by simpa using hg' 0 0, by simpa using hg' 0 1, by simpa using hg' 1 0,
      by simpa using hg' 1 1⟩, fun p => rfl⟩
  · rintro ⟨g, ⟨h00, h01, h10, h11⟩, hp⟩
    refine ⟨g, (mem_principalCongruenceSubgroup_iff _ g).2 fun i j => ?_,
      IsometryEquiv.ext fun p => (hp p).symm⟩
    fin_cases i <;> fin_cases j
    · simpa using h00
    · simpa using h01
    · simpa using h10
    · simpa using h11

/-- The principal congruence subgroup of level `2 + i` of the Picard group gives the group of
isometries of the lemma files. -/
theorem isometryGroup_two_add_I :
    isometryGroup GaussianInt.toComplex
      (principalCongruenceSubgroup (Fin 2) (Ideal.span {(⟨2, 1⟩ : GaussianInt)})) =
        Picard.isomGamma := by
  ext h
  rw [mem_isometryGroup_principalCongruenceSubgroup_iff, Picard.mem_isomGamma_iff]
  simp only [Ideal.mem_span_singleton]
  exact exists_congr fun g => and_congr_right fun _ =>
    ⟨fun hp => IsometryEquiv.ext fun p => hp p, fun hp p => by rw [hp]; rfl⟩

/-- The reflection `(z, t) ↦ (conj z, t)` carries the group of isometries of a subgroup of the
Picard group to that of the subgroup with the conjugate entries. -/
theorem map_conj_reflection_isometryGroup (G : Subgroup (SpecialLinearGroup (Fin 2) GaussianInt)) :
    (isometryGroup GaussianInt.toComplex G).map (MulAut.conj reflection).toMonoidHom =
      isometryGroup GaussianInt.toComplex (G.map Borromean.conjMatrix) := by
  rw [isometryGroup, isometryGroup, Subgroup.map_map, Subgroup.map_map]
  refine congrArg (fun f => G.map f) (MonoidHom.ext fun g => ?_)
  have h : reflection * moebius (Picard.toSL g) * reflection⁻¹ =
      moebius (Picard.toSL (Borromean.conjMatrix g)) := by
    rw [Borromean.reflection_mul_moebius, Borromean.toSL_conjMatrix, mul_inv_cancel_right]
  exact h

/-- The entrywise conjugate of the principal congruence subgroup of level `𝔞` of the Picard group is
that of the conjugate level. -/
theorem map_conjMatrix_principalCongruenceSubgroup (𝔞 : Ideal GaussianInt) :
    (principalCongruenceSubgroup (Fin 2) 𝔞).map Borromean.conjMatrix =
      principalCongruenceSubgroup (Fin 2) (𝔞.comap (starRingEnd GaussianInt)) := by
  have hinv : ∀ g, Borromean.conjMatrix (Borromean.conjMatrix g) = g := fun g =>
    (SpecialLinearGroup.ext_iff _ _).2 fun i j => by
      rw [Borromean.conjMatrix_apply, Borromean.conjMatrix_apply, star_star]
  have hmem : ∀ g : SpecialLinearGroup (Fin 2) GaussianInt,
      g ∈ principalCongruenceSubgroup (Fin 2) (𝔞.comap (starRingEnd GaussianInt)) ↔
        Borromean.conjMatrix g ∈ principalCongruenceSubgroup (Fin 2) 𝔞 := fun g => by
    rw [mem_principalCongruenceSubgroup_iff, mem_principalCongruenceSubgroup_iff]
    refine forall₂_congr fun i j => ?_
    rw [Ideal.mem_comap, map_sub, Borromean.conjMatrix_apply, starRingEnd_apply]
    rcases eq_or_ne i j with rfl | h
    · rw [one_apply_eq, map_one]
    · rw [one_apply_ne h, map_zero]
  ext g
  constructor
  · rintro ⟨k, hk, rfl⟩
    rw [hmem, hinv]
    exact hk
  · intro hg
    exact ⟨Borromean.conjMatrix g, (hmem g).1 hg, hinv g⟩

/-- **The principal congruence subgroup of level `2 - i` of the Picard group is the group of a
hyperbolic 3-manifold of finite volume.** -/
theorem exists_completeStructure_two_sub_I :
    ∃ (X : Type) (_ : TopologicalSpace X) (S : CompleteStructure X),
      S.Γ = isometryGroup GaussianInt.toComplex
        (principalCongruenceSubgroup (Fin 2) (Ideal.span {(⟨2, -1⟩ : GaussianInt)})) ∧
      S.volume < ⊤ := by
  let S : CompleteStructure (MulAction.orbitRel.Quotient Picard.isomGamma UpperHalfSpace) :=
    ⟨Picard.isomGamma, Picard.eq_one_of_mem_isomGamma_of_fixed, Picard.finite_closedBall_inter,
      Homeomorph.refl _⟩
  have h : (Ideal.span {(⟨2, 1⟩ : GaussianInt)}).comap (starRingEnd GaussianInt) =
      Ideal.span {(⟨2, -1⟩ : GaussianInt)} := by
    ext x
    rw [Ideal.mem_comap, Ideal.mem_span_singleton, Ideal.mem_span_singleton, starRingEnd_apply]
    constructor
    · rintro ⟨w, hw⟩
      refine ⟨star w, ?_⟩
      rw [← star_star x, hw, star_mul, mul_comm]
      rfl
    · rintro ⟨w, rfl⟩
      refine ⟨star w, ?_⟩
      rw [star_mul, mul_comm]
      rfl
  refine ⟨_, _, S.conjugate reflection, ?_, ?_⟩
  · rw [S.conjugate_Γ, ← h, ← map_conjMatrix_principalCongruenceSubgroup,
      ← map_conj_reflection_isometryGroup, isometryGroup_two_add_I]
  · rw [S.conjugate_volume]
    exact (S.volume_le_of_forall_exists_mem Picard.measurableSet_coverSet
      Picard.exists_mem_isomGamma_mem_coverSet).trans_lt Picard.volume_coverSet_lt_top

/-- The Picard group has a rotation, given by the matrix `(0, -1; 1, 0)`: it fixes the point
`(0, 1)` and is not the identity, so that the Picard group is the group of no hyperbolic
3-manifold. -/
theorem exists_rotation_mem_isometryGroup :
    ∃ h ∈ isometryGroup GaussianInt.toComplex ⊤,
      h (UpperHalfSpace.mk 0 1 one_pos) = UpperHalfSpace.mk 0 1 one_pos ∧ h ≠ 1 := by
  refine ⟨moebius (Picard.toSL Picard.invn), ⟨_, Subgroup.mem_top _, rfl⟩, ?_, fun h => ?_⟩
  · obtain ⟨h00, h01, h10, h11⟩ := Picard.toSL_invn
    rw [moebius_apply]
    refine UpperHalfSpace.ext ?_ ?_
    · rw [UpperHalfSpace.smul_z, h00, h01, h10, h11]
      simp
    · rw [UpperHalfSpace.smul_t, Picard.denom_invn]
      simp
  · have h2 := congrArg UpperHalfSpace.t
      (DFunLike.congr_fun h (UpperHalfSpace.mk 0 2 two_pos))
    rw [moebius_apply, UpperHalfSpace.smul_t, Picard.denom_invn] at h2
    norm_num at h2

/-! ### The extended group -/

/-- The elements of the extended Picard group are the isometries given by matrices of determinant
one with Gaussian integer entries, and their composites with complex conjugation. -/
theorem mem_extendedIsometryGroup_iff (h : UpperHalfSpace ≃ᵢ UpperHalfSpace) :
    h ∈ extendedIsometryGroup GaussianInt.toComplex ↔
      ∃ g : SpecialLinearGroup (Fin 2) GaussianInt,
        h = moebius (Picard.toSL g) ∨ h = moebius (Picard.toSL g) * reflection := by
  let K : Subgroup (UpperHalfSpace ≃ᵢ UpperHalfSpace) :=
    { carrier := {f | ∃ (g : SpecialLinearGroup (Fin 2) GaussianInt) (k : ℕ),
        f = moebius (Picard.toSL g) * reflection ^ k}
      one_mem' := ⟨1, 0, by simp⟩
      mul_mem' := by
        rintro _ _ ⟨g, k, rfl⟩ ⟨g', l, rfl⟩
        exact ⟨_, _, Borromean.moebius_mul_reflection_pow_mul g g' k l⟩
      inv_mem' := by
        rintro _ ⟨g, k, rfl⟩
        exact ⟨_, _, Borromean.inv_moebius_mul_reflection_pow g k⟩ }
  have hK : extendedIsometryGroup GaussianInt.toComplex ≤ K := by
    refine sup_le ?_ ((Subgroup.zpowers_le).2 ⟨1, 1, by simp⟩)
    rintro _ ⟨g, -, rfl⟩
    exact ⟨g, 0, by rw [pow_zero, mul_one]; rfl⟩
  constructor
  · intro hh
    obtain ⟨g, k, rfl⟩ := hK hh
    refine ⟨g, ?_⟩
    rcases Nat.even_or_odd' k with ⟨m, rfl | rfl⟩
    · left
      rw [pow_mul, sq, Borromean.reflection_mul_reflection, one_pow, mul_one]
    · right
      rw [pow_succ, pow_mul, sq, Borromean.reflection_mul_reflection, one_pow, one_mul]
  · have h1 : ∀ g, moebius (Picard.toSL g) ∈ extendedIsometryGroup GaussianInt.toComplex := fun g =>
      Subgroup.mem_sup_left ⟨g, Subgroup.mem_top _, rfl⟩
    have h2 : reflection ∈ extendedIsometryGroup GaussianInt.toComplex :=
      Subgroup.mem_sup_right (Subgroup.mem_zpowers _)
    rintro ⟨g, rfl | rfl⟩
    · exact h1 g
    · exact mul_mem (h1 g) h2

/-- The elements of the extended Picard group that preserve orientation form the Picard group. -/
theorem extendedIsometryGroup_inf_orientationPreserving :
    extendedIsometryGroup GaussianInt.toComplex ⊓ orientationPreserving =
      isometryGroup GaussianInt.toComplex ⊤ := by
  ext h
  rw [Subgroup.mem_inf, mem_extendedIsometryGroup_iff]
  constructor
  · rintro ⟨⟨g, rfl | rfl⟩, hh⟩
    · exact ⟨g, Subgroup.mem_top _, rfl⟩
    · have hg : moebius (Picard.toSL g) ∈ orientationPreserving := ⟨Picard.toSL g, rfl⟩
      exact absurd ((Subgroup.mul_mem_cancel_left _ hg).1 hh)
        reflection_notMem_orientationPreserving
  · rintro ⟨g, -, rfl⟩
    exact ⟨⟨g, Or.inl rfl⟩, Picard.toSL g, rfl⟩

/-- The translation by `1 / 2` is not in the extended Picard group. -/
theorem translation_half_notMem_extendedIsometryGroup :
    translation (1 / 2) ∉ extendedIsometryGroup GaussianInt.toComplex := by
  intro h
  have h' := extendedIsometryGroup_inf_orientationPreserving.le
    ⟨h, translation_mem_orientationPreserving _⟩
  obtain ⟨g, -, hg⟩ := h'
  have e : moebius (Picard.toSL g * (upper (1 / 2))⁻¹) = 1 := by
    rw [map_mul, map_inv, mul_inv_eq_one]
    exact hg.trans (moebius_translation _).symm
  have e01 : Picard.toSL g 0 1 = 1 / 2 ∨ Picard.toSL g 0 1 = -(1 / 2) := by
    rcases (moebius_eq_one_iff _).1 e with e | e
    · rw [mul_inv_eq_one] at e
      exact Or.inl (by rw [e]; rfl)
    · rw [mul_inv_eq_iff_eq_mul, neg_one_mul] at e
      exact Or.inr (by rw [e]; rfl)
  have e2 : ((2 * (g 0 1).re : ℤ) : ℝ) = 1 ∨ ((2 * (g 0 1).re : ℤ) : ℝ) = -1 := by
    rw [Picard.toSL_apply] at e01
    refine e01.imp (fun e => ?_) fun e => ?_
    · have := congrArg Complex.re e
      rw [← GaussianInt.intCast_re] at this
      push_cast
      rw [this]
      norm_num
    · have := congrArg Complex.re e
      rw [← GaussianInt.intCast_re] at this
      push_cast
      rw [this]
      norm_num
  rcases e2 with e2 | e2
  · have : 2 * (g 0 1).re = 1 := by exact_mod_cast e2
    omega
  · have : 2 * (g 0 1).re = -1 := by exact_mod_cast e2
    omega

end Published2.BianchiSanity
