import Canon.RingTheory.HopfAlgebra.Pointed.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.LinearAlgebra.TensorProduct.Basis
import Mathlib.RingTheory.Bialgebra.MonoidAlgebra
import Mathlib.Tactic.LinearCombination

noncomputable section

open Coalgebra TensorProduct WithConv Algebra.TensorProduct

namespace RT.Witnesses.RingTheory.HopfAlgebra.Pointed.Basic

section Drinfeld

variable {A : Type*} [CommRing A] [Bialgebra ℚ A]

/-- The idempotent `(1 - a)/2` attached to an involution `a`. -/
def halfIdem (a : A) : A := algebraMap ℚ A 2⁻¹ * (1 - a)

theorem two_mul_algebraMap_half (B : Type*) [Ring B] [Algebra ℚ B] :
    (2 : B) * algebraMap ℚ B 2⁻¹ = 1 := by
  rw [← map_ofNat (algebraMap ℚ B) 2, ← map_mul]; norm_num

theorem halfIdem_mul_self {a : A} (ha : a * a = 1) : halfIdem a * halfIdem a = halfIdem a := by
  have hc := two_mul_algebraMap_half A
  unfold halfIdem
  linear_combination (algebraMap ℚ A 2⁻¹ * (1 - a)) * hc + (algebraMap ℚ A 2⁻¹) ^ 2 * ha

/-- `a ↦ a ⊗ 1`. -/
abbrev iL : A →ₐ[ℚ] A ⊗[ℚ] A := includeLeft

/-- `a ↦ 1 ⊗ a`. -/
abbrev iR : A →ₐ[ℚ] A ⊗[ℚ] A := includeRight

theorem comulAlgHom_halfIdem {a : A} (ha : IsGroupLikeElem ℚ a) :
    Bialgebra.comulAlgHom ℚ A (halfIdem a) =
      iL (halfIdem a) + iR (halfIdem a) - 2 * (iL (halfIdem a) * iR (halfIdem a)) := by
  have hc := two_mul_algebraMap_half (A ⊗[ℚ] A)
  have haa : a ⊗ₜ[ℚ] a = iL a * iR a := by simp
  unfold halfIdem
  simp only [map_mul, map_sub, map_one, AlgHom.commutes, Bialgebra.comulAlgHom_apply,
    ha.comul_eq_tmul_self, haa]
  linear_combination (algebraMap ℚ (A ⊗[ℚ] A) 2⁻¹ * (1 - iL a) * (1 - iR a)) * hc

theorem counit_halfIdem {a : A} (ha : IsGroupLikeElem ℚ a) :
    Bialgebra.counitAlgHom ℚ A (halfIdem a) = 0 := by
  unfold halfIdem
  simp [ha.counit_eq_one]

/-- The element `F = 1 ⊗ 1 - 2 P ⊗ Q`, `P = (1 - a)/2`, `Q = (1 - b)/2`. -/
def twistElem (a b : A) : A ⊗[ℚ] A := 1 - 2 * (halfIdem a ⊗ₜ[ℚ] halfIdem b)

theorem twistElem_mul_self {a b : A} (ha : a * a = 1) (hb : b * b = 1) :
    twistElem a b * twistElem a b = 1 := by
  have hX : halfIdem a ⊗ₜ[ℚ] halfIdem b * halfIdem a ⊗ₜ[ℚ] halfIdem b =
      halfIdem a ⊗ₜ[ℚ] halfIdem b := by
    rw [Algebra.TensorProduct.tmul_mul_tmul, halfIdem_mul_self ha, halfIdem_mul_self hb]
  unfold twistElem
  linear_combination 4 * hX

/-- `F` as a unit of `A ⊗ A` (it is its own inverse). -/
def twistUnit (a b : A) (ha : a * a = 1) (hb : b * b = 1) : (A ⊗[ℚ] A)ˣ :=
  ⟨twistElem a b, twistElem a b, twistElem_mul_self ha hb, twistElem_mul_self ha hb⟩

/-- `x ⊗ y = (x ⊗ 1)(1 ⊗ y)`. -/
theorem tmul_eq_iL_mul_iR {C B : Type*} [CommRing C] [Algebra ℚ C] [CommRing B] [Algebra ℚ B]
    (x : C) (y : B) : x ⊗ₜ[ℚ] y = (includeLeft : C →ₐ[ℚ] C ⊗[ℚ] B) x * includeRight y := by
  simp

/-- The three slot embeddings `A → A ⊗ (A ⊗ A)`. -/
abbrev ι₁ : A →ₐ[ℚ] A ⊗[ℚ] (A ⊗[ℚ] A) := includeLeft

/-- The second slot embedding. -/
abbrev ι₂ : A →ₐ[ℚ] A ⊗[ℚ] (A ⊗[ℚ] A) := includeRight.comp includeLeft

/-- The third slot embedding. -/
abbrev ι₃ : A →ₐ[ℚ] A ⊗[ℚ] (A ⊗[ℚ] A) := includeRight.comp includeRight

theorem isDrinfeldTwist_twistUnit {a b : A} (ha : IsGroupLikeElem ℚ a) (hb : IsGroupLikeElem ℚ b)
    (ha2 : a * a = 1) (hb2 : b * b = 1) :
    Bialgebra.IsDrinfeldTwist (twistUnit a b ha2 hb2) where
  cocycle := by
    have hp1 : ι₁ (halfIdem a) * ι₁ (halfIdem a) = ι₁ (halfIdem a) := by
      rw [← map_mul, halfIdem_mul_self ha2]
    have hq3 : ι₃ (halfIdem b) * ι₃ (halfIdem b) = ι₃ (halfIdem b) := by
      rw [← map_mul, halfIdem_mul_self hb2]
    have hL : (1 : A) ⊗ₜ[ℚ] (twistElem a b) = 1 - 2 * (ι₂ (halfIdem a) * ι₃ (halfIdem b)) := by
      rw [show (1 : A) ⊗ₜ[ℚ] (twistElem a b) =
        (includeRight : A ⊗[ℚ] A →ₐ[ℚ] A ⊗[ℚ] (A ⊗[ℚ] A)) (twistElem a b) from rfl, twistElem]
      simp only [map_sub, map_mul, map_one, map_ofNat, tmul_eq_iL_mul_iR, ι₂, ι₃,
        AlgHom.comp_apply]
    have hL' : map (.id ℚ A) (Bialgebra.comulAlgHom ℚ A) (twistElem a b) =
        1 - 2 * (ι₁ (halfIdem a) * (ι₂ (halfIdem b) + ι₃ (halfIdem b) -
          2 * (ι₂ (halfIdem b) * ι₃ (halfIdem b)))) := by
      rw [twistElem, map_sub, map_mul, map_one, map_ofNat, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, comulAlgHom_halfIdem hb, tmul_eq_iL_mul_iR]
      simp only [map_sub, map_mul, map_ofNat, iL, iR, ι₁, ι₂, ι₃, map_add, AlgHom.comp_apply]
    have hR : Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A (twistElem a b ⊗ₜ[ℚ] (1 : A)) =
        1 - 2 * (ι₁ (halfIdem a) * ι₂ (halfIdem b)) := by
      rw [show twistElem a b ⊗ₜ[ℚ] (1 : A) =
        (includeLeft : A ⊗[ℚ] A →ₐ[ℚ] (A ⊗[ℚ] A) ⊗[ℚ] A) (twistElem a b) from rfl, twistElem]
      simp only [map_sub, map_mul, map_one, map_ofNat]
      simp only [includeLeft_apply, includeRight_apply, ι₁, ι₂, AlgHom.comp_apply, assoc_tmul,
        tmul_mul_tmul, mul_one, one_mul]
    have hR' : Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A
        (map (Bialgebra.comulAlgHom ℚ A) (.id ℚ A) (twistElem a b)) =
        1 - 2 * ((ι₁ (halfIdem a) + ι₂ (halfIdem a) -
          2 * (ι₁ (halfIdem a) * ι₂ (halfIdem a))) * ι₃ (halfIdem b)) := by
      rw [twistElem, map_sub, map_mul, map_one, map_ofNat, Algebra.TensorProduct.map_tmul,
        AlgHom.id_apply, comulAlgHom_halfIdem ha, tmul_eq_iL_mul_iR]
      simp only [map_sub, map_add, map_mul, map_ofNat]
      simp only [iL, iR, ι₁, ι₂, ι₃, AlgHom.comp_apply, includeLeft_apply, includeRight_apply,
        assoc_tmul, Algebra.TensorProduct.one_def]
    change (1 : A) ⊗ₜ[ℚ] (twistElem a b) *
        map (.id ℚ A) (Bialgebra.comulAlgHom ℚ A) (twistElem a b) =
      Algebra.TensorProduct.assoc ℚ ℚ ℚ A A A (twistElem a b ⊗ₜ[ℚ] (1 : A) *
        map (Bialgebra.comulAlgHom ℚ A) (.id ℚ A) (twistElem a b))
    rw [map_mul, hL, hL', hR, hR']
    linear_combination (4 * ι₁ (halfIdem a) * ι₂ (halfIdem a) -
        8 * ι₁ (halfIdem a) * ι₂ (halfIdem a) * ι₂ (halfIdem b)) * hq3 -
      (4 * ι₂ (halfIdem b) * ι₃ (halfIdem b) -
        8 * ι₂ (halfIdem a) * ι₂ (halfIdem b) * ι₃ (halfIdem b)) * hp1
  counit_left := by
    change Algebra.TensorProduct.lid ℚ A
      (map (Bialgebra.counitAlgHom ℚ A) (.id ℚ A) (twistElem a b)) = 1
    simp [twistElem, counit_halfIdem ha]
  counit_right := by
    change Algebra.TensorProduct.rid ℚ ℚ A
      (map (.id ℚ A) (Bialgebra.counitAlgHom ℚ A) (twistElem a b)) = 1
    simp [twistElem, counit_halfIdem hb]

end Drinfeld

/-- The Klein four-group `ℤˣ × ℤˣ ≅ ℤ/2 × ℤ/2`. -/
abbrev V4 : Type := ℤˣ × ℤˣ

/-- The group algebra `ℚ[ℤ/2 × ℤ/2]`. -/
abbrev KleinAlg : Type := MonoidAlgebra ℚ V4

/-- The generator `a = (-1, 1)`. -/
def kleinA : KleinAlg := MonoidAlgebra.single ((-1, 1) : V4) 1

/-- The generator `b = (1, -1)`. -/
def kleinB : KleinAlg := MonoidAlgebra.single ((1, -1) : V4) 1

theorem kleinA_mul_self : kleinA * kleinA = 1 := by
  simp [kleinA, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  rfl

theorem kleinB_mul_self : kleinB * kleinB = 1 := by
  simp [kleinB, MonoidAlgebra.single_mul_single, MonoidAlgebra.one_def]
  rfl

/-- The twist `F = 1 ⊗ 1 - (1 - a) ⊗ (1 - b)/2 = (1 ⊗ 1 + 1 ⊗ b + a ⊗ 1 - a ⊗ b)/2` of
`ℚ[ℤ/2 × ℤ/2]`, the element `Σ β(χ, ψ) e_χ ⊗ e_ψ` of the bicharacter `β(χ, ψ) = (-1)^{χ₁ψ₂}` of the
dual group. -/
def kleinTwist : (KleinAlg ⊗[ℚ] KleinAlg)ˣ :=
  twistUnit kleinA kleinB kleinA_mul_self kleinB_mul_self

/-- (`drtw` = Drinfeld twist.) Model: the Drinfeld twist `F = 1 ⊗ 1 - 2 P ⊗ Q`
(`P = (1 - a)/2`, `Q = (1 - b)/2`) of the group algebra `ℚ[ℤ/2 × ℤ/2]`, attached to a
non-symmetric bicharacter of the dual group. -/
theorem drtw : Bialgebra.IsDrinfeldTwist kleinTwist :=
  isDrinfeldTwist_twistUnit (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) _)
    (MonoidAlgebra.isGroupLikeElem_single_one (R := ℚ) (A := ℚ) _) _ _

/-- The bicharacter `β(g, h) = (-1)^{g₁ h₂}` of `ℤ/2 × ℤ/2` (with `ℤˣ = {±1} ≅ ℤ/2`). -/
def kleinBichar (g h : V4) : ℤˣ := if g.1 = -1 ∧ h.2 = -1 then -1 else 1

theorem kleinBichar_cocycle (g h l : V4) :
    kleinBichar g h * kleinBichar (g * h) l = kleinBichar h l * kleinBichar g (h * l) := by
  revert g h l
  decide

theorem kleinBichar_mul_self (g h : V4) : kleinBichar g h * kleinBichar g h = 1 :=
  Int.units_mul_self _

theorem kleinBichar_one_right (g : V4) : kleinBichar g 1 = 1 := by
  simp [kleinBichar]

theorem kleinBichar_one_left (h : V4) : kleinBichar 1 h = 1 := by
  simp [kleinBichar]

/-- `σ(g, h) = β(g, h)` extended bilinearly to `ℚ[V4] ⊗ ℚ[V4] → ℚ`. -/
def kleinSigmaLin : KleinAlg ⊗[ℚ] KleinAlg →ₗ[ℚ] ℚ :=
  ((MonoidAlgebra.basis V4 ℚ).tensorProduct (MonoidAlgebra.basis V4 ℚ)).constr ℚ
    fun p => ((kleinBichar p.1 p.2 : ℤ) : ℚ)

theorem kleinSigmaLin_single (g h : V4) :
    kleinSigmaLin (MonoidAlgebra.single g 1 ⊗ₜ MonoidAlgebra.single h 1) =
      ((kleinBichar g h : ℤ) : ℚ) := by
  rw [← MonoidAlgebra.basis_apply, ← MonoidAlgebra.basis_apply,
    ← Module.Basis.tensorProduct_apply, kleinSigmaLin, Module.Basis.constr_basis]

theorem kleinSigma_mul_self :
    toConv kleinSigmaLin * toConv kleinSigmaLin = 1 := by
  apply WithConv.ext
  ext g h
  simp [kleinSigmaLin_single]
  rw [← Int.cast_mul, ← Units.val_mul, kleinBichar_mul_self]
  simp

/-- `σ` as a unit of the convolution algebra `Hom(ℚ[V4] ⊗ ℚ[V4], ℚ)` (it is its own inverse). -/
def kleinSigma : (WithConv (KleinAlg ⊗[ℚ] KleinAlg →ₗ[ℚ] ℚ))ˣ :=
  ⟨toConv kleinSigmaLin, toConv kleinSigmaLin, kleinSigma_mul_self, kleinSigma_mul_self⟩

theorem kleinSigma_single_tmul (g : V4) (r : ℚ) (y : KleinAlg) :
    kleinSigma.val.ofConv (MonoidAlgebra.single g r ⊗ₜ y) =
      r * kleinSigma.val.ofConv (MonoidAlgebra.single g 1 ⊗ₜ y) := by
  rw [show MonoidAlgebra.single g r = r • MonoidAlgebra.single g (1 : ℚ) by simp, ← smul_tmul',
    map_smul, smul_eq_mul]

/-- (`doiSig` = Doi twist `σ`.) Model: the invertible 2-cocycle `σ(g, h) = (-1)^{g₁h₂}` on the
group algebra `ℚ[ℤ/2 × ℤ/2]`. -/
theorem doiSig : Bialgebra.IsTwoCocycle kleinSigma where
  cocycle := by
    apply WithConv.ext
    ext g h l
    simp [kleinSigma, kleinSigmaLin_single, MonoidAlgebra.single_mul_single]
    rw [← Int.cast_mul, ← Units.val_mul, kleinBichar_cocycle, Units.val_mul, Int.cast_mul]
  apply_tmul_one x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [add_tmul, map_add, hx, hy, map_add]
    | single g r =>
      rw [kleinSigma_single_tmul, MonoidAlgebra.one_def]
      simp [kleinSigma, kleinSigmaLin_single, kleinBichar_one_right]
  apply_one_tmul x := by
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => rw [tmul_add, map_add, hx, hy, map_add]
    | single h r =>
      rw [show MonoidAlgebra.single h r = r • MonoidAlgebra.single h (1 : ℚ) by simp, tmul_smul,
        map_smul, MonoidAlgebra.one_def]
      simp [kleinSigma, kleinSigmaLin_single, kleinBichar_one_left]

/-- Non-degeneracy: `σ` is not the trivial cocycle `ε ⊗ ε`, as `σ(a, b) = -1`. -/
theorem kleinSigma_ne_one : kleinSigma ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : (WithConv (KleinAlg ⊗[ℚ] KleinAlg →ₗ[ℚ] ℚ))ˣ =>
    u.val.ofConv (kleinA ⊗ₜ kleinB)) h
  simp [kleinSigma, kleinSigmaLin_single, kleinA, kleinB, kleinBichar] at h1
  norm_num at h1

/-- Non-degeneracy: `F ≠ 1 ⊗ 1`, as `σ(F) = 2 ≠ 1 = σ(1 ⊗ 1)`. -/
theorem kleinTwist_ne_one : kleinTwist ≠ 1 := by
  intro h
  have h1 := congrArg (fun u : (KleinAlg ⊗[ℚ] KleinAlg)ˣ => kleinSigmaLin u.val) h
  simp only [kleinTwist, twistUnit, twistElem, halfIdem, kleinA, kleinB, Units.val_one,
    ← Algebra.smul_def, two_mul, tmul_smul, map_sub, map_add, map_smul, tmul_sub,
    Algebra.TensorProduct.one_def, MonoidAlgebra.one_def] at h1
  simp [kleinSigmaLin_single, kleinBichar, ← smul_tmul', sub_tmul] at h1

end RT.Witnesses.RingTheory.HopfAlgebra.Pointed.Basic

