import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum.Sanity
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace QT.Witnesses.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- `sl₂(ℂ)`: trace-zero `2 × 2` complex matrices. -/
abbrev sl2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

/-- The basis vector `e = E₀₁` of `sl₂(ℂ)`. -/
def eSl2 : sl2 := single (0 : Fin 2) 1 (by decide) (1 : ℂ)

/-- The basis vector `f = E₁₀` of `sl₂(ℂ)`. -/
def fSl2 : sl2 := single (1 : Fin 2) 0 (by decide) (1 : ℂ)

/-- The basis vector `h = E₀₀ - E₁₁` of `sl₂(ℂ)`. -/
def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

lemma val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

lemma decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

lemma lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

lemma lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

lemma lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℂ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma lie_e_h : ⁅eSl2, hSl2⁆ = (-2 : ℂ) • eSl2 := by
  rw [← lie_skew, lie_h_e, neg_smul]

lemma lie_f_h : ⁅fSl2, hSl2⁆ = (2 : ℂ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

lemma lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

lemma lie_f_e : ⁅fSl2, eSl2⁆ = -hSl2 := by
  rw [← lie_skew, lie_e_f]

lemma mem_of_smul_mem {I : LieIdeal ℂ sl2} {c : ℂ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

lemma eq_top_of_h_mem {I : LieIdeal ℂ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
  have he : eSl2 ∈ I := by
    have := I.lie_mem (x := eSl2) hh
    rw [lie_e_h] at this
    exact mem_of_smul_mem (by norm_num) this
  have hf : fSl2 ∈ I := by
    have := I.lie_mem (x := fSl2) hh
    rw [lie_f_h] at this
    exact mem_of_smul_mem (by norm_num) this
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

lemma eq_top_of_ne_bot (I : LieIdeal ℂ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    refine not_forall_not.mp fun hcon => hI ((LieSubmodule.eq_bot_iff I).mpr fun m hm => ?_)
    by_contra h0
    exact hcon m ⟨hm, h0⟩
  by_cases hc : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
  · by_cases hb : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0
    · have hxh : x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
        conv_lhs => rw [decomp x]
        rw [hb, hc]
        simp
      have ha : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [hxh, ha, zero_smul]
      have : (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 ∈ I := by rwa [← hxh]
      exact eq_top_of_h_mem (mem_of_smul_mem ha this)
    · have := I.lie_mem (x := fSl2) (I.lie_mem (x := fSl2) hxI)
      rw [lie_f_lie_f] at this
      have hf := mem_of_smul_mem (mul_ne_zero (by norm_num) hb) this
      have := I.lie_mem (x := eSl2) hf
      rw [lie_e_f] at this
      exact eq_top_of_h_mem this
  · have := I.lie_mem (x := eSl2) (I.lie_mem (x := eSl2) hxI)
    rw [lie_e_lie_e] at this
    have he := mem_of_smul_mem (mul_ne_zero (by norm_num) hc) this
    have := I.lie_mem (x := fSl2) he
    rw [lie_f_e] at this
    exact eq_top_of_h_mem (neg_mem_iff.mp this)

/-- `sl₂(ℂ)` is simple. -/
instance isSimple_sl2 : IsSimple ℂ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
    simp [eSl2] at this

instance : Module.Finite ℂ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

/-- `sl₂(ℂ)` has non-degenerate Killing form (Cartan's criterion). -/
instance : IsKilling ℂ sl2 := HasTrivialRadical.instIsKilling ℂ sl2

/-- The diagonal Cartan subalgebra of `sl₂(ℂ)`: the trace-zero diagonal matrices. -/
def cartanSl2 : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  add_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    exact ⟨by simp [hx1, hy1], by simp [hx2, hy2]⟩
  zero_mem' := by simp
  smul_mem' c x hx := by
    obtain ⟨hx1, hx2⟩ := hx
    exact ⟨by simp [hx1], by simp [hx2]⟩
  lie_mem' {x y} hx hy := by
    obtain ⟨hx1, hx2⟩ := hx
    obtain ⟨hy1, hy2⟩ := hy
    refine ⟨?_, ?_⟩ <;>
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx1, hx2,
      hy1, hy2]

lemma hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

/-- `h` as an element of `𝔥`. -/
def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

/-- The coordinate `x ↦ x₀₀` on `𝔥`, so that `x = x₀₀ • h`. -/
def coord : cartanSl2 →ₗ[ℂ] ℂ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma coord_h₀ : coord h₀ = 1 := by
  show (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp [hSl2]

lemma eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

lemma dual_eq (φ : Dual ℂ cartanSl2) : φ = φ h₀ • coord := by
  ext x
  conv_lhs => rw [eq_coord_smul x]
  simp [mul_comm]

instance : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `𝔥` is a Cartan subalgebra: abelian and self-normalising (`⁅h, x⁆ ∈ 𝔥` forces `x ∈ 𝔥`). -/
instance : cartanSl2.IsCartanSubalgebra where
  nilpotent := inferInstance
  self_normalizing := by
    refine le_antisymm (fun x hx => ?_) (LieSubalgebra.le_normalizer _)
    have hx' := (LieSubalgebra.mem_normalizer_iff' cartanSl2 x).mp hx hSl2 hSl2_mem
    obtain ⟨h01, h10⟩ := hx'
    simp [hSl2, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] at h01 h10
    refine ⟨?_, ?_⟩
    · linear_combination h01
    · linear_combination -h10 / 2

lemma lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

/-- The root `α` of `(sl₂, 𝔥)`: the weight `x ↦ 2 x₀₀` of `e`. -/
def alphaWeight : LieModule.Weight ℂ cartanSl2 sl2 where
  toFun x := 2 * coord x
  genWeightSpace_ne_bot' := by
    rw [← LieSubmodule.nontrivial_iff_ne_bot]
    refine ⟨⟨⟨eSl2, ?_⟩, 0, fun h => ?_⟩⟩
    · rw [LieModule.mem_genWeightSpace]
      intro x
      refine ⟨1, ?_⟩
      rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
        LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
      simp
    · have h' : eSl2 = 0 := congrArg Subtype.val h
      have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h'
      simp [eSl2] at this

lemma alphaWeight_apply (x : cartanSl2) : alphaWeight x = 2 * coord x := rfl

lemma alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  simp [alphaWeight_apply, coord_h₀] at this

/-- `α` as an element of `cartanSl2.root`. -/
def alpha : cartanSl2.root := ⟨alphaWeight, by simpa using alphaWeight_isNonZero⟩

/-- The root system of `(sl₂, 𝔥)`. -/
abbrev P := IsKilling.rootSystem cartanSl2

lemma root_alpha_apply (x : cartanSl2) : P.root alpha x = 2 * coord x := rfl

lemma root_alpha_h₀ : P.root alpha h₀ = 2 := by rw [root_alpha_apply, coord_h₀, mul_one]

/-- Every root is `±α`: `𝔥*` is a line and the root system is reduced. -/
lemma root_eq_or_eq_neg (i : cartanSl2.root) :
    P.root i = P.root alpha ∨ P.root i = -P.root alpha := by
  refine RootPairing.IsReduced.eq_or_eq_neg i alpha fun hli => ?_
  have hφ := dual_eq (P.root i)
  have hα := dual_eq (P.root alpha)
  rw [root_alpha_h₀] at hα
  have hrel : (2 : ℂ) • P.root i + -(P.root i h₀) • P.root alpha = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    conv_lhs => rw [hφ]
    conv_rhs => rw [hα]
    rw [smul_smul, smul_smul, mul_comm]
  exact two_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hrel).1

lemma coroot_eq_or_eq_neg (i : cartanSl2.root) :
    (P.root i = P.root alpha ∧ P.coroot i = P.coroot alpha) ∨
      (P.root i = -P.root alpha ∧ P.coroot i = -P.coroot alpha) := by
  rcases root_eq_or_eq_neg i with h | h
  · exact Or.inl ⟨h, by rw [P.root.injective h]⟩
  · exact Or.inr ⟨h, P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)⟩

/-- The base `{α}` of the root system of `(sl₂, 𝔥)`. -/
def baseSl2 : P.Base where
  support := {alpha}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (P.ne_zero alpha)
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]
    exact LinearIndepOn.singleton (P.ne_zero' alpha)
  root_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    rcases root_eq_or_eq_neg i with h | h
    · exact Or.inl (h ▸ AddSubmonoid.subset_closure rfl)
    · exact Or.inr (by rw [h, neg_neg]; exact AddSubmonoid.subset_closure rfl)
  coroot_mem_or_neg_mem i := by
    rw [Finset.coe_singleton, Set.image_singleton]
    rcases coroot_eq_or_eq_neg i with ⟨-, h⟩ | ⟨-, h⟩
    · exact Or.inl (h ▸ AddSubmonoid.subset_closure rfl)
    · exact Or.inr (by rw [h, neg_neg]; exact AddSubmonoid.subset_closure rfl)

/-- `sl₂(ℂ)` with its diagonal Cartan subalgebra `𝔥 = ℂ·h` and the base `{α}`: the `A₁` entry of
Habiro–Lê's Table 1, the smallest simple Lie algebra over `ℂ` (`𝔥` is splitting since `ℂ` is
algebraically closed). Inhabits `LieAlgebra.CartanBase`.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def sl2CartanBase : CartanBase ℂ sl2 where
  cartan := cartanSl2
  base := baseSl2

/-- The base of the inhabitant has one simple root: `ℓ = 1`. -/
theorem card_support_sl2CartanBase : sl2CartanBase.base.support.card = 1 :=
  Finset.card_singleton alpha

/-- The source's first fact about the datum, in the inhabitant: `|Π| = ℓ = dim 𝔥^* = 1`. -/
theorem finrank_dual_cartanSl2 : finrank ℂ (Dual ℂ cartanSl2) = 1 :=
  (LieAlgebra.CartanBase.card_simpleRoots sl2CartanBase).symm.trans card_support_sl2CartanBase

/-- The inhabitant's root system has exactly the roots `±α`. -/
theorem root_sl2CartanBase_eq_or_eq_neg (i : sl2CartanBase.cartan.root) :
    (IsKilling.rootSystem sl2CartanBase.cartan).root i = P.root alpha ∨
      (IsKilling.rootSystem sl2CartanBase.cartan).root i = -P.root alpha :=
  root_eq_or_eq_neg i

end QT.Witnesses.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
