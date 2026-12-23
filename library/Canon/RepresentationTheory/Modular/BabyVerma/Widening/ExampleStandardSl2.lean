import Canon.RepresentationTheory.Modular.BabyVerma
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

open LieAlgebra LieAlgebra.SpecialLinear LieModule Matrix Module UniversalEnvelopingAlgebra

attribute [local instance 100] LieRing.ofAssociativeRing

namespace BabyVermaStandardSl2

/-- `sl₂(ℂ)`: the trace-zero `2 × 2` complex matrices.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
abbrev sl2 : LieSubalgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := sl (Fin 2) ℂ

/-- The basis vector `e = E₀₁` of `sl₂(ℂ)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def eSl2 : sl2 := single (0 : Fin 2) 1 Fin.zero_ne_one (1 : ℂ)

/-- The basis vector `f = E₁₀` of `sl₂(ℂ)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def fSl2 : sl2 := single (1 : Fin 2) 0 Fin.zero_ne_one.symm (1 : ℂ)

/-- The basis vector `h = E₀₀ - E₁₁` of `sl₂(ℂ)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℂ)

/-- The lower right entry of a trace-zero matrix is minus the upper left one.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℂ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℂ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

/-- Every element of `sl₂(ℂ)` is `x₀₁ e + x₁₀ f + x₀₀ h`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

/-- `[e, [e, x]] = -2 x₁₀ e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

/-- `[f, [f, x]] = -2 x₀₁ f`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℂ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

/-- `[h, e] = 2 e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℂ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

/-- `[e, h] = -2 e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_e_h : ⁅eSl2, hSl2⁆ = (-2 : ℂ) • eSl2 := by
  rw [← lie_skew, lie_h_e, neg_smul]

/-- `[f, h] = 2 f`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_f_h : ⁅fSl2, hSl2⁆ = (2 : ℂ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

/-- `[h, f] = -2 f`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_h_f : ⁅hSl2, fSl2⁆ = (-2 : ℂ) • fSl2 := by
  rw [← lie_skew, lie_f_h, neg_smul]

/-- `[e, f] = h`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

/-- `[f, e] = -h`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_f_e : ⁅fSl2, eSl2⁆ = -hSl2 := by
  rw [← lie_skew, lie_e_f]

/-- An ideal containing a nonzero multiple of `y` contains `y`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem mem_of_smul_mem {I : LieIdeal ℂ sl2} {c : ℂ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- An ideal of `sl₂(ℂ)` containing `h` is everything.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eq_top_of_h_mem {I : LieIdeal ℂ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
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

/-- A nonzero ideal of `sl₂(ℂ)` is everything.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eq_top_of_ne_bot (I : LieIdeal ℂ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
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

/-- `sl₂(ℂ)` is simple.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
instance isSimple_sl2 : IsSimple ℂ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h1
    simp [eSl2] at this

/-- `sl₂(ℂ)` is finite-dimensional.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
instance finite_sl2 : Module.Finite ℂ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

/-- `sl₂(ℂ)` has nondegenerate Killing form (it is simple).

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
instance isKilling_sl2 : IsKilling ℂ sl2 := HasTrivialRadical.instIsKilling ℂ sl2

/-- The diagonal Cartan subalgebra `𝔥` of `sl₂(ℂ)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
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

/-- `h` lies in `𝔥`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

/-- `h` as an element of `𝔥`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

/-- The coordinate `x ↦ x₀₀` on `𝔥`, so that `x = x₀₀ h`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def coord : cartanSl2 →ₗ[ℂ] ℂ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coordinate of `h` is `1`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem coord_h₀ : coord h₀ = 1 := by
  show (hSl2 : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = 1
  simp [hSl2]

/-- Every `x ∈ 𝔥` is `x₀₀ h`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

/-- A linear form on `𝔥` is determined by its value at `h`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem dual_eq (φ : Dual ℂ cartanSl2) : φ = φ h₀ • coord := by
  ext x
  conv_lhs => rw [eq_coord_smul x]
  simp [mul_comm]

/-- `𝔥` is abelian.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
instance isLieAbelian_cartanSl2 : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `𝔥` is a Cartan subalgebra: abelian and self-normalising.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
instance isCartanSubalgebra_cartanSl2 : cartanSl2.IsCartanSubalgebra where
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

/-- `[x, e] = 2 x₀₀ e` for `x ∈ 𝔥`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

/-- `e` is a weight vector of the weight `x ↦ 2 x₀₀` of `𝔥`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eSl2_mem_genWeightSpace :
    eSl2 ∈ genWeightSpace sl2 (fun x : cartanSl2 => 2 * coord x) := by
  rw [LieModule.mem_genWeightSpace]
  intro x
  refine ⟨1, ?_⟩
  rw [pow_one, LinearMap.sub_apply, LieModule.toEnd_apply_apply,
    LieSubalgebra.coe_bracket_of_module, lie_cartan_e]
  simp

/-- The root `α` of `(sl₂, 𝔥)`: the weight `x ↦ 2 x₀₀` of `e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def alphaWeight : LieModule.Weight ℂ cartanSl2 sl2 where
  toFun x := 2 * coord x
  genWeightSpace_ne_bot' := by
    rw [← LieSubmodule.nontrivial_iff_ne_bot]
    refine ⟨⟨⟨eSl2, eSl2_mem_genWeightSpace⟩, 0, fun h => ?_⟩⟩
    have h' : eSl2 = 0 := congrArg Subtype.val h
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 0 1) h'
    simp [eSl2] at this

/-- `α(x) = 2 x₀₀`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem alphaWeight_apply (x : cartanSl2) : alphaWeight x = 2 * coord x := rfl

/-- `α ≠ 0`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  simp [alphaWeight_apply, coord_h₀] at this

/-- `α` as a root.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def alpha : cartanSl2.root := ⟨alphaWeight, by simpa using alphaWeight_isNonZero⟩

/-- The root system of `(sl₂, 𝔥)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
abbrev P := IsKilling.rootSystem cartanSl2

/-- `α(x) = 2 x₀₀`, read in the root system.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem root_alpha_apply (x : cartanSl2) : P.root alpha x = 2 * coord x := rfl

/-- `α(h) = 2`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem root_alpha_h₀ : P.root alpha h₀ = 2 := by rw [root_alpha_apply, coord_h₀, mul_one]

/-- Every root is `±α`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem root_eq_or_eq_neg (i : cartanSl2.root) :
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

/-- Every coroot is `±α^∨`, with the sign of its root.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem coroot_eq_or_eq_neg (i : cartanSl2.root) :
    (P.root i = P.root alpha ∧ P.coroot i = P.coroot alpha) ∨
      (P.root i = -P.root alpha ∧ P.coroot i = -P.coroot alpha) := by
  rcases root_eq_or_eq_neg i with h | h
  · exact Or.inl ⟨h, by rw [P.root.injective h]⟩
  · exact Or.inr ⟨h, P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)⟩

/-- The base `{α}` of the root system of `(sl₂, 𝔥)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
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

/-- `h` lies in Miličić's Borel subalgebra `𝔟₀ = 𝔥 ⊕ ℂ e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem hSl2_mem_borel : hSl2 ∈ IsKilling.standardParabolic cartanSl2 baseSl2 ∅ :=
  LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hSl2_mem))

/-- `e` lies in Miličić's Borel subalgebra `𝔟₀`: it spans the root space of the simple root `α`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eSl2_mem_borel : eSl2 ∈ IsKilling.standardParabolic cartanSl2 baseSl2 ∅ :=
  LieSubalgebra.subset_lieSpan (Or.inl (Or.inr (Set.mem_iUnion₂.2
    ⟨alpha, RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self _),
      eSl2_mem_genWeightSpace⟩)))

/-- In `U(𝔤)`: `x y = y x + [x, y]`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem ι_mul_ι (x y : sl2) : ι ℂ x * ι ℂ y = ι ℂ y * ι ℂ x + ι ℂ ⁅x, y⁆ := by
  rw [LieHom.map_lie, LieRing.of_associative_ring_bracket]
  abel

section Cyclic

variable {M : Type} [AddCommGroup M] [Module (UniversalEnvelopingAlgebra ℂ sl2) M] [Module ℂ M]
  [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ sl2) M] {g : M} {μ : ℂ}

/-- `h fᵏ g = (μ - 2k) fᵏ g` when `h g = μ g`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem h_smul_pow (hh : ι ℂ hSl2 • g = μ • g) (k : ℕ) :
    ι ℂ hSl2 • (ι ℂ fSl2 ^ k • g) = (μ - 2 * k : ℂ) • (ι ℂ fSl2 ^ k • g) := by
  induction k with
  | zero => rw [pow_zero, one_smul, hh]; simp
  | succ k ih =>
    have e1 : ι ℂ fSl2 ^ (k + 1) • g = ι ℂ fSl2 • (ι ℂ fSl2 ^ k • g) := by
      rw [pow_succ', mul_smul]
    rw [e1, ← mul_smul, ι_mul_ι, add_smul, mul_smul, ih, smul_comm (ι ℂ fSl2) (μ - 2 * (k : ℂ)),
      lie_h_f, map_smul, smul_assoc, ← add_smul]
    congr 1
    push_cast
    ring

variable (g) in
/-- The span `W k` of `g, f g, …, fᵏ g`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def lowerSpan (k : ℕ) : Submodule ℂ M :=
  Submodule.span ℂ ((fun j : ℕ => ι ℂ fSl2 ^ j • g) '' Set.Iic k)

omit [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ sl2) M] in
/-- `fʲ g ∈ W k` for `j ≤ k`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem pow_mem_lowerSpan {j k : ℕ} (h : j ≤ k) : ι ℂ fSl2 ^ j • g ∈ lowerSpan g k :=
  Submodule.subset_span ⟨j, h, rfl⟩

omit [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ sl2) M] in
/-- `W k ≤ W k'` for `k ≤ k'`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem lowerSpan_mono {k k' : ℕ} (h : k ≤ k') : lowerSpan g k ≤ lowerSpan g k' :=
  Submodule.span_mono (Set.image_mono (Set.Iic_subset_Iic.2 h))

/-- `f W k ⊆ W (k + 1)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem f_smul_mem {k : ℕ} {m : M} (hm : m ∈ lowerSpan g k) :
    ι ℂ fSl2 • m ∈ lowerSpan g (k + 1) := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [← mul_smul, ← pow_succ']
    exact pow_mem_lowerSpan (Nat.succ_le_succ hj)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- `h W k ⊆ W k`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem h_smul_mem (hh : ι ℂ hSl2 • g = μ • g) {k : ℕ} {m : M} (hm : m ∈ lowerSpan g k) :
    ι ℂ hSl2 • m ∈ lowerSpan g k := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [h_smul_pow hh]
    exact Submodule.smul_mem _ _ (pow_mem_lowerSpan hj)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- `e fᵏ g ∈ W k`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem e_smul_pow_mem (he : ι ℂ eSl2 • g = 0) (hh : ι ℂ hSl2 • g = μ • g) (k : ℕ) :
    ι ℂ eSl2 • (ι ℂ fSl2 ^ k • g) ∈ lowerSpan g k := by
  induction k with
  | zero =>
    rw [pow_zero, one_smul, he]
    exact zero_mem _
  | succ k ih =>
    have e1 : ι ℂ fSl2 ^ (k + 1) • g = ι ℂ fSl2 • (ι ℂ fSl2 ^ k • g) := by
      rw [pow_succ', mul_smul]
    rw [e1, ← mul_smul, ι_mul_ι, add_smul, mul_smul, lie_e_f]
    exact add_mem (f_smul_mem ih)
      (lowerSpan_mono (Nat.le_succ k) (h_smul_mem hh (pow_mem_lowerSpan le_rfl)))

/-- `e W k ⊆ W k`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem e_smul_mem (he : ι ℂ eSl2 • g = 0) (hh : ι ℂ hSl2 • g = μ • g) {k : ℕ} {m : M}
    (hm : m ∈ lowerSpan g k) : ι ℂ eSl2 • m ∈ lowerSpan g k := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    exact lowerSpan_mono hj (e_smul_pow_mem he hh j)
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- Every `u ∈ U(𝔤)` sends `W k` into some `W k'`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem exists_smul_mem (he : ι ℂ eSl2 • g = 0) (hh : ι ℂ hSl2 • g = μ • g)
    (u : UniversalEnvelopingAlgebra ℂ sl2) :
    ∀ k, ∀ m ∈ lowerSpan g k, ∃ k', u • m ∈ lowerSpan g k' := by
  obtain ⟨t, rfl⟩ : ∃ t, mkAlgHom ℂ sl2 t = u := RingCon.mkₐ_surjective _ u
  induction t using TensorAlgebra.induction with
  | algebraMap r =>
    intro k m hm
    refine ⟨k, ?_⟩
    rw [AlgHom.commutes, algebraMap_smul]
    exact Submodule.smul_mem _ r hm
  | ι x =>
    intro k m hm
    refine ⟨k + 1, ?_⟩
    change ι ℂ x • m ∈ _
    rw [decomp x, map_add, map_add, map_smul, map_smul, map_smul, add_smul, add_smul,
      smul_assoc, smul_assoc, smul_assoc]
    refine add_mem (add_mem ?_ ?_) ?_
    · exact Submodule.smul_mem _ _ (lowerSpan_mono (Nat.le_succ k) (e_smul_mem he hh hm))
    · exact Submodule.smul_mem _ _ (f_smul_mem hm)
    · exact Submodule.smul_mem _ _ (lowerSpan_mono (Nat.le_succ k) (h_smul_mem hh hm))
  | mul a b ha hb =>
    intro k m hm
    obtain ⟨k₁, h₁⟩ := hb k m hm
    obtain ⟨k₂, h₂⟩ := ha k₁ _ h₁
    exact ⟨k₂, by rw [map_mul, mul_smul]; exact h₂⟩
  | add a b ha hb =>
    intro k m hm
    obtain ⟨k₁, h₁⟩ := ha k m hm
    obtain ⟨k₂, h₂⟩ := hb k m hm
    refine ⟨max k₁ k₂, ?_⟩
    rw [map_add, add_smul]
    exact add_mem (lowerSpan_mono (le_max_left _ _) h₁) (lowerSpan_mono (le_max_right _ _) h₂)

/-- Every `u g` lies in some `W k`: the span of the `fᵏ g` is stable under `U(sl₂)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem exists_smul_gen_mem (he : ι ℂ eSl2 • g = 0) (hh : ι ℂ hSl2 • g = μ • g)
    (u : UniversalEnvelopingAlgebra ℂ sl2) : ∃ k, u • g ∈ lowerSpan g k := by
  refine exists_smul_mem he hh u 0 g ?_
  have h := pow_mem_lowerSpan (g := g) (j := 0) (k := 0) le_rfl
  rwa [pow_zero, one_smul] at h

omit [IsScalarTower ℂ (UniversalEnvelopingAlgebra ℂ sl2) M] in
/-- `W 0` is the line `ℂ g`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem exists_eq_smul_of_mem_lowerSpan_zero {m : M} (hm : m ∈ lowerSpan g 0) :
    ∃ a : ℂ, m = a • g := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    obtain rfl : j = 0 := Nat.le_zero.mp hj
    exact ⟨1, by simp only [pow_zero, one_smul]⟩
  | zero => exact ⟨0, (zero_smul ℂ g).symm⟩
  | add x y _ _ hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a + b, (add_smul a b g).symm⟩
  | smul r x _ hx =>
    obtain ⟨a, rfl⟩ := hx
    exact ⟨r * a, (mul_smul r a g).symm⟩

/-- `(h + 2(n + 1) - μ) W (n + 1) ⊆ W n`: the operator kills `fⁿ⁺¹ g` and rescales the lower
`fʲ g`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem shift_smul_mem (hh : ι ℂ hSl2 • g = μ • g) (n : ℕ) {m : M}
    (hm : m ∈ lowerSpan g (n + 1)) :
    (ι ℂ hSl2 + algebraMap ℂ _ (2 * ((n : ℂ) + 1) - μ)) • m ∈ lowerSpan g n := by
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, hj, rfl⟩ := hx
    rw [add_smul, h_smul_pow hh, algebraMap_smul, ← add_smul]
    rcases Nat.lt_or_ge j (n + 1) with hlt | hge
    · exact Submodule.smul_mem _ _ (pow_mem_lowerSpan (Nat.lt_succ_iff.mp hlt))
    · obtain rfl : j = n + 1 := le_antisymm hj hge
      have h0 : μ - 2 * (((n + 1 : ℕ)) : ℂ) + (2 * ((n : ℂ) + 1) - μ) = 0 := by
        push_cast; ring
      rw [h0, zero_smul]
      exact zero_mem _
  | zero => rw [smul_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy
  | smul a x _ hx => rw [smul_comm]; exact Submodule.smul_mem _ a hx

/-- If a functional `ε̄` with `ε̄(h m) = μ ε̄(m)` does not vanish at some `m ∈ N ∩ W n`, then the
submodule `N` contains `g`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem mem_of_eps_ne_zero (hh : ι ℂ hSl2 • g = μ • g) (eps : M →ₗ[ℂ] ℂ)
    (heps : ∀ m : M, eps (ι ℂ hSl2 • m) = μ * eps m)
    (N : Submodule (UniversalEnvelopingAlgebra ℂ sl2) M) (n : ℕ) :
    ∀ m ∈ N, m ∈ lowerSpan g n → eps m ≠ 0 → g ∈ N := by
  induction n with
  | zero =>
    intro m hmN hm hε
    obtain ⟨a, rfl⟩ := exists_eq_smul_of_mem_lowerSpan_zero hm
    have ha : a ≠ 0 := by
      rintro rfl
      rw [zero_smul, map_zero] at hε
      exact hε rfl
    have h := N.smul_of_tower_mem a⁻¹ hmN
    rwa [smul_smul, inv_mul_cancel₀ ha, one_smul] at h
  | succ n ih =>
    intro m hmN hm hε
    refine ih _ (N.smul_mem _ hmN) (shift_smul_mem hh n hm) ?_
    rw [add_smul, map_add, heps, algebraMap_smul, map_smul, smul_eq_mul, ← add_mul]
    have h2 : μ + (2 * ((n : ℂ) + 1) - μ) = 2 * ((n : ℂ) + 1) := by ring
    rw [h2]
    exact mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_add_one_ne_zero n)) hε

/-- In a module generated by `g` (with `e g = 0`, `h g = μ g`), every proper submodule lies in the
kernel of such a functional `ε̄`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eps_eq_zero_of_ne_top (he : ι ℂ eSl2 • g = 0) (hh : ι ℂ hSl2 • g = μ • g)
    (hcyc : ∀ m : M, ∃ u : UniversalEnvelopingAlgebra ℂ sl2, m = u • g) (eps : M →ₗ[ℂ] ℂ)
    (heps : ∀ m : M, eps (ι ℂ hSl2 • m) = μ * eps m)
    (N : Submodule (UniversalEnvelopingAlgebra ℂ sl2) M) (hN : N ≠ ⊤) {m : M} (hm : m ∈ N) :
    eps m = 0 := by
  by_contra hε
  obtain ⟨u, rfl⟩ := hcyc m
  obtain ⟨n, hn⟩ := exists_smul_gen_mem he hh u
  have hg := mem_of_eps_ne_zero hh eps heps N n _ hm hn hε
  apply hN
  rw [eq_top_iff]
  intro x _
  obtain ⟨w, rfl⟩ := hcyc x
  exact N.smul_mem w hg

/-- In a module generated by `g` (with `e g = 0`, `h g = μ g`) carrying a functional `ε̄` with
`ε̄(h m) = μ ε̄(m)`, the sum of the proper submodules lies in the kernel of `ε̄`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eps_eq_zero_of_mem_supProper (he : ι ℂ eSl2 • g = 0) (hh : ι ℂ hSl2 • g = μ • g)
    (hcyc : ∀ m : M, ∃ u : UniversalEnvelopingAlgebra ℂ sl2, m = u • g) (eps : M →ₗ[ℂ] ℂ)
    (heps : ∀ m : M, eps (ι ℂ hSl2 • m) = μ * eps m) {m : M}
    (hm : m ∈ Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2) M) : eps m = 0 := by
  unfold Submodule.supProper at hm
  rw [sSup_eq_iSup'] at hm
  exact Submodule.iSup_induction (motive := fun x => eps x = 0) _ hm
    (fun N x hx => eps_eq_zero_of_ne_top he hh hcyc eps heps N.1 N.2 hx) (map_zero eps)
    (fun x y hx hy => by rw [map_add, hx, hy, add_zero])

end Cyclic

/-- `α` is the only positive root for the base `{α}`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem isPos_iff_eq_alpha (i : cartanSl2.root) : baseSl2.IsPos i ↔ i = alpha := by
  constructor
  · intro hi
    rcases root_eq_or_eq_neg i with h | h
    · exact P.root.injective h
    · exfalso
      let := P.indexNeg
      have h' : P.root i = P.root (-alpha) := by
        rw [h, RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
          RootPairing.reflection_apply_self]
      have hi' : i = -alpha := P.root.injective h'
      have hpos : baseSl2.IsPos alpha :=
        RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self _)
      rw [hi', RootPairing.Base.IsPos.neg_iff_not] at hi
      exact hi hpos
  · rintro rfl
    exact RootPairing.Base.isPos_of_mem_support (Finset.mem_singleton_self _)

/-- `ρ = α / 2`, so `ρ(h) = 1`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem rho_h₀ : baseSl2.rho h₀ = 1 := by
  classical
  have hf : Finset.univ.filter baseSl2.IsPos = {alpha} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact isPos_iff_eq_alpha i
  show (RootPairing.Base.weylVector baseSl2) h₀ = 1
  unfold RootPairing.Base.weylVector
  rw [hf, Finset.sum_singleton, LinearMap.smul_apply, root_alpha_h₀]
  norm_num

/-- `ρ(x) = x₀₀` on `𝔥`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem rho_apply (x : cartanSl2) : baseSl2.rho x = coord x := by
  have h := LinearMap.congr_fun (dual_eq baseSl2.rho) x
  rw [h, LinearMap.smul_apply, rho_h₀, one_smul]

/-- Miličić's Borel subalgebra `𝔟₀ = 𝔥 ⊕ 𝔤_α` of `sl₂(ℂ)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
abbrev borelSl2 : LieSubalgebra ℂ sl2 := IsKilling.standardParabolic cartanSl2 baseSl2 ∅

/-- The upper triangular part of `sl₂(ℂ)`: the `x` with `x₁₀ = 0`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def upperSl2 : LieSubalgebra ℂ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0}
  add_mem' {x y} hx hy := by
    show (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 + (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [show (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 from hx,
      show (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 from hy, add_zero]
  zero_mem' := rfl
  smul_mem' c x hx := by
    show c * (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    rw [show (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 from hx, mul_zero]
  lie_mem' {x y} hx hy := by
    have hx' : (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hx
    have hy' : (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := hy
    show (⁅x, y⁆ : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    simp [Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hx', hy']

/-- Miličić's Borel subalgebra `𝔟₀` is upper triangular: `𝔥` is diagonal, and `[h, x] = 2x` forces
`x₁₀ = 0` on the root space of `α`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem borel_le_upper : borelSl2 ≤ upperSl2 := by
  refine LieSubalgebra.lieSpan_le.2 ?_
  rintro x ((hx | hx) | hx)
  · exact hx.2
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.1 hx
    obtain ⟨hpos, hx⟩ := Set.mem_iUnion.1 hi
    rw [isPos_iff_eq_alpha] at hpos
    subst hpos
    have h := IsKilling.lie_eq_smul_of_mem_rootSpace hx h₀
    have hs : ((alpha : cartanSl2.root).1 : cartanSl2 → ℂ) h₀ = 2 := root_alpha_h₀
    rw [hs] at h
    have h' := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℂ) 1 0) h
    simp [h₀, hSl2, LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply,
      Fin.sum_univ_two] at h'
    show (x : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0
    linear_combination -h' / 4
  · simp at hx

/-- The character `x ↦ x₀₀` of `𝔟₀`: it is `ρ` on `𝔥` and `0` on `e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def chiSl2 : LieCharacter ℂ borelSl2 where
  toFun y := ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  map_lie' {y z} := by
    have hy : ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := borel_le_upper y.2
    have hz : ((z : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := borel_le_upper z.2
    simp [LieSubalgebra.coe_bracket, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, hy, hz]

/-- `χ(y) = y₀₀`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem chiSl2_apply (y : borelSl2) : chiSl2 y = ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
  rfl

/-- `χ` extends `ρ`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem chiSl2_spec (x : cartanSl2) :
    chiSl2 ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = baseSl2.rho x := by
  rw [rho_apply]
  rfl

/-- Every character of `𝔟₀` extending `ρ` is `χ`: it kills `e = [h, e] / 2`, and `𝔟₀ = ℂ h ⊕ ℂ e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem eq_chiSl2 (χ : LieCharacter ℂ borelSl2)
    (hχ : ∀ x : cartanSl2,
      χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = baseSl2.rho x) :
    χ = chiSl2 := by
  let hb : borelSl2 := ⟨hSl2, hSl2_mem_borel⟩
  let eb : borelSl2 := ⟨eSl2, eSl2_mem_borel⟩
  have hχh : χ hb = 1 := by rw [← rho_h₀]; exact hχ h₀
  have hχe : χ eb = 0 := by
    have hl : ⁅hb, eb⁆ = (2 : ℂ) • eb := Subtype.ext lie_h_e
    have h1 := χ.map_lie hb eb
    rw [hl, map_smul, Ring.lie_def, mul_comm, sub_self, smul_eq_mul] at h1
    exact (mul_eq_zero.1 h1).resolve_left two_ne_zero
  ext y
  have hy10 : ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := borel_le_upper y.2
  have hdec : y = ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 1 • eb +
      ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 0 0 • hb := by
    apply Subtype.ext
    have h := decomp (y : sl2)
    rw [hy10, zero_smul, add_zero] at h
    exact h
  conv_lhs => rw [hdec]
  rw [map_add, map_smul, map_smul, hχh, hχe, smul_eq_mul, smul_eq_mul,
    mul_zero, mul_one, zero_add, chiSl2_apply]

/-- The character of `𝔟₀` extending `ρ` is `χ : x ↦ x₀₀`: Miličić's `M(2ρ)` induces from it.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem extendCharacter_rho :
    extendCharacter cartanSl2 borelSl2
      (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx))) baseSl2.rho = chiSl2 := by
  have hex : ∃! χ : LieCharacter ℂ borelSl2, ∀ x : cartanSl2,
      χ ⟨x, LieSubalgebra.subset_lieSpan (Or.inl (Or.inl x.2))⟩ = baseSl2.rho x :=
    ⟨chiSl2, chiSl2_spec, eq_chiSl2⟩
  unfold extendCharacter
  split_ifs with h
  · exact eq_chiSl2 _ h.exists.choose_spec
  · exact (h hex).elim

/-- The standard representation of `sl₂(ℂ)` on `ℂ²`, as an algebra map `U(sl₂) → End(ℂ²)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def stdRep : UniversalEnvelopingAlgebra ℂ sl2 →ₐ[ℂ] Module.End ℂ (Fin 2 → ℂ) :=
  lift ℂ ((Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℂ ≃ₐ[ℂ]
    Module.End ℂ (Fin 2 → ℂ)).toAlgHom.toLieHom.comp (sl (Fin 2) ℂ).incl)

/-- `x ∈ sl₂(ℂ)` acts on `ℂ²` by its matrix.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem stdRep_ι (x : sl2) (v : Fin 2 → ℂ) :
    stdRep (ι ℂ x) v = (x : Matrix (Fin 2) (Fin 2) ℂ) *ᵥ v := by
  rw [stdRep, lift_ι_apply]
  rfl

/-- The defining left ideal of the Verma module of a character `c = χ` kills the highest weight
vector `(1, 0)` of `ℂ²`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem stdRep_eq_zero_of_mem (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y)
    {u : UniversalEnvelopingAlgebra ℂ sl2}
    (hu : u ∈ Submodule.span (UniversalEnvelopingAlgebra ℂ sl2)
      (Set.range fun x : borelSl2 ↦ ι ℂ (x : sl2) - algebraMap ℂ _ (c x))) :
    stdRep u ![1, 0] = 0 := by
  induction hu using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, rfl⟩ := hx
    have hy10 : ((y : sl2) : Matrix (Fin 2) (Fin 2) ℂ) 1 0 = 0 := borel_le_upper y.2
    rw [map_sub, LinearMap.sub_apply, AlgHom.commutes, Module.algebraMap_end_apply, stdRep_ι, hc,
      chiSl2_apply]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hy10]
  | zero => rw [map_zero, LinearMap.zero_apply]
  | add x y _ _ hx hy => rw [map_add, LinearMap.add_apply, hx, hy, add_zero]
  | smul a x _ hx => rw [smul_eq_mul, map_mul, Module.End.mul_apply, hx, map_zero]

/-- The map `M → ℂ²`, `[u] ↦ u (1, 0)`, from the Verma module of the character `χ`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def toStd (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    inducedCharacterModule borelSl2 c →ₗ[ℂ] (Fin 2 → ℂ) :=
  (((Submodule.span (UniversalEnvelopingAlgebra ℂ sl2) (Set.range fun x : borelSl2 ↦
      ι ℂ (x : sl2) - algebraMap ℂ _ (c x))).restrictScalars ℂ).liftQ
      ((LinearMap.applyₗ ![1, 0]).comp stdRep.toLinearMap)
      (fun _ hx ↦ LinearMap.mem_ker.2 (stdRep_eq_zero_of_mem c hc hx))).comp
    (Submodule.Quotient.restrictScalarsEquiv ℂ _).symm.toLinearMap

/-- `[u] ↦ u (1, 0)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem toStd_mk (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y)
    (u : UniversalEnvelopingAlgebra ℂ sl2) :
    toStd c hc (Submodule.Quotient.mk u) = stdRep u ![1, 0] :=
  rfl

/-- The map `M → ℂ²` is a map of `U(sl₂)`-modules.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem toStd_smul (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y)
    (u : UniversalEnvelopingAlgebra ℂ sl2) (m : inducedCharacterModule borelSl2 c) :
    toStd c hc (u • m) = stdRep u (toStd c hc m) := by
  obtain ⟨w, rfl⟩ := Submodule.Quotient.mk_surjective _ m
  rw [← Submodule.Quotient.mk_smul, smul_eq_mul, toStd_mk, toStd_mk, map_mul,
    Module.End.mul_apply]

/-- The first coordinate of the map `M → ℂ²`: `h` acts on it by `1`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
def topCoord (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    inducedCharacterModule borelSl2 c →ₗ[ℂ] ℂ :=
  (LinearMap.proj 0).comp (toStd c hc)

/-- `ε̄(h m) = 1 · ε̄(m)` for the first coordinate `ε̄`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem topCoord_h_smul (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y)
    (m : inducedCharacterModule borelSl2 c) :
    topCoord c hc (ι ℂ hSl2 • m) = 1 * topCoord c hc m := by
  simp only [topCoord, LinearMap.comp_apply, toStd_smul, stdRep_ι]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hSl2]

/-- For `x ∈ 𝔟₀`, `x v = c(x) v` on the generator `v = [1]` of the Verma module.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem smul_gen_of_mem (c : LieCharacter ℂ borelSl2) (x : sl2) (hx : x ∈ borelSl2) :
    ι ℂ x • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) =
      c ⟨x, hx⟩ • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) := by
  have hmem : ι ℂ x - algebraMap ℂ _ (c ⟨x, hx⟩) ∈
      Submodule.span (UniversalEnvelopingAlgebra ℂ sl2)
        (Set.range fun y : borelSl2 ↦ ι ℂ (y : sl2) - algebraMap ℂ _ (c y)) :=
    Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, ← sub_eq_zero,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero, smul_eq_mul, mul_one,
    Algebra.smul_def, mul_one]
  exact hmem

/-- The generator of the Verma module of `χ` does not lie in the sum of its proper submodules.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem gen_not_mem_supProper (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) ∉
      Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c) := by
  intro hmem
  have he : ι ℂ eSl2 • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) = 0 := by
    rw [smul_gen_of_mem c _ eSl2_mem_borel, hc, chiSl2_apply]
    simp [eSl2]
  have hh : ι ℂ hSl2 • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) =
      (1 : ℂ) • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) := by
    rw [smul_gen_of_mem c _ hSl2_mem_borel, hc, chiSl2_apply]
    simp [hSl2]
  have h0 := eps_eq_zero_of_mem_supProper he hh
    (fun m => by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
      exact ⟨u, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩)
    (topCoord c hc) (topCoord_h_smul c hc) hmem
  have h1 : topCoord c hc (Submodule.Quotient.mk 1) = 1 := by
    simp [topCoord, toStd_mk]
  rw [h1] at h0
  exact one_ne_zero h0

/-- For the character `χ`, `e` kills the generator `v = [1]` of the Verma module.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem e_smul_gen (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    ι ℂ eSl2 • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) = 0 := by
  rw [smul_gen_of_mem c _ eSl2_mem_borel, hc, chiSl2_apply]
  simp [eSl2]

/-- For the character `χ`, `h v = v` on the generator `v = [1]` of the Verma module.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem h_smul_gen (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    ι ℂ hSl2 • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) =
      (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) := by
  rw [smul_gen_of_mem c _ hSl2_mem_borel, hc, chiSl2_apply]
  simp [hSl2]

/-- In a `U(sl₂)`-module, if `v ≠ 0`, `e v = 0` and `h v = v`, then `f v ≠ 0`: `e f v = v`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem f_smul_ne_zero_of {V : Type*} [AddCommGroup V]
    [Module (UniversalEnvelopingAlgebra ℂ sl2) V] {v : V} (hv : v ≠ 0)
    (he : ι ℂ eSl2 • v = 0) (hh : ι ℂ hSl2 • v = v) : ι ℂ fSl2 • v ≠ 0 := by
  intro hf
  have h1 : ι ℂ eSl2 • (ι ℂ fSl2 • v) = v := by
    rw [← mul_smul, ι_mul_ι, add_smul, mul_smul, he, smul_zero, zero_add, lie_e_f, hh]
  rw [hf, smul_zero] at h1
  exact hv h1.symm

/-- The map `M → ℂ²` is onto: `v ↦ (1, 0)` and `f v ↦ (0, 1)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem toStd_surjective (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    Function.Surjective (toStd c hc) := by
  intro w
  refine ⟨w 0 • Submodule.Quotient.mk 1 + w 1 • Submodule.Quotient.mk (ι ℂ fSl2), ?_⟩
  rw [map_add, map_smul, map_smul, toStd_mk, toStd_mk, map_one, stdRep_ι]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, fSl2, Module.End.one_apply]

/-- Every proper submodule of the Verma module of `χ` lies in the kernel of `M → ℂ²`: its first
coordinate vanishes on it by the weight argument, and its second coordinate is the first one
after `e`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem toStd_eq_zero_of_ne_top (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y)
    (N : Submodule (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c)) (hN : N ≠ ⊤)
    {m : inducedCharacterModule borelSl2 c} (hm : m ∈ N) : toStd c hc m = 0 := by
  have hcyc : ∀ m : inducedCharacterModule borelSl2 c, ∃ u : UniversalEnvelopingAlgebra ℂ sl2,
      m = u • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) := fun m => by
    obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective _ m
    exact ⟨u, by rw [← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one]⟩
  have hh : ι ℂ hSl2 • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) =
      (1 : ℂ) • (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) := by
    rw [h_smul_gen c hc, one_smul]
  have h0 := eps_eq_zero_of_ne_top (e_smul_gen c hc) hh hcyc (topCoord c hc)
    (topCoord_h_smul c hc) N hN hm
  have h1 := eps_eq_zero_of_ne_top (e_smul_gen c hc) hh hcyc (topCoord c hc)
    (topCoord_h_smul c hc) N hN (N.smul_mem (ι ℂ eSl2) hm)
  simp only [topCoord, LinearMap.comp_apply, toStd_smul, stdRep_ι, LinearMap.proj_apply] at h0 h1
  ext i
  fin_cases i
  · exact h0
  · simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, eSl2] using h1

/-- The sum of the proper submodules of the Verma module of `χ` is the kernel of `M → ℂ²`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem supProper_eq_ker (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    (Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2)
      (inducedCharacterModule borelSl2 c)).restrictScalars ℂ = LinearMap.ker (toStd c hc) := by
  apply le_antisymm
  · intro m hm
    have hm' : m ∈ Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2)
        (inducedCharacterModule borelSl2 c) := hm
    unfold Submodule.supProper at hm'
    rw [sSup_eq_iSup'] at hm'
    exact Submodule.iSup_induction (motive := fun x => x ∈ LinearMap.ker (toStd c hc)) _ hm'
      (fun N x hx => LinearMap.mem_ker.2 (toStd_eq_zero_of_ne_top c hc N.1 N.2 hx))
      (zero_mem _) (fun x y hx hy => add_mem hx hy)
  · intro m hm
    let K : Submodule (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c) :=
      { carrier := {x | toStd c hc x = 0}
        add_mem' := fun {a b} ha hb => by
          show toStd c hc (a + b) = 0
          rw [map_add, show toStd c hc a = 0 from ha, show toStd c hc b = 0 from hb, add_zero]
        zero_mem' := map_zero _
        smul_mem' := fun u x hx => by
          show toStd c hc (u • x) = 0
          rw [toStd_smul, show toStd c hc x = 0 from hx, map_zero] }
    have hK : K ≠ ⊤ := by
      intro htop
      have h1 : (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) ∈ K :=
        htop ▸ Submodule.mem_top
      have h2 : toStd c hc (Submodule.Quotient.mk 1) = 0 := h1
      rw [toStd_mk, map_one] at h2
      have h3 := congrFun h2 0
      simp [Module.End.one_apply] at h3
    have hle : K ≤ Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2)
        (inducedCharacterModule borelSl2 c) := le_sSup hK
    exact hle (show toStd c hc m = 0 from LinearMap.mem_ker.1 hm)

/-- The simple quotient of the Verma module of `χ` is two-dimensional: it is `ℂ²`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem quotient_finrank_two (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y) :
    Module.finrank ℂ (inducedCharacterModule borelSl2 c ⧸
      Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c)) = 2 := by
  have e := ((Submodule.Quotient.restrictScalarsEquiv ℂ
    (Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c))).symm.trans
    (Submodule.quotEquivOfEq _ _ (supProper_eq_ker c hc))).trans
    (LinearMap.quotKerEquivOfSurjective (toStd c hc) (toStd_surjective c hc))
  rw [e.finrank_eq, Module.finrank_fin_fun]

/-- In the simple quotient of the Verma module of `χ`, the vectors on which `h` acts by `1` are the
multiples of the image of the generator: that weight space is a line.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem quotient_weight_eq_smul (c : LieCharacter ℂ borelSl2) (hc : ∀ y, c y = chiSl2 y)
    (x : inducedCharacterModule borelSl2 c ⧸
      Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c))
    (hx : ι ℂ hSl2 • x = x) :
    ∃ a : ℂ, x = a • Submodule.Quotient.mk (Submodule.Quotient.mk 1 : inducedCharacterModule borelSl2 c) := by
  obtain ⟨m, rfl⟩ := Submodule.Quotient.mk_surjective _ x
  have hker : ∀ n : inducedCharacterModule borelSl2 c, (Submodule.Quotient.mk n : inducedCharacterModule borelSl2 c ⧸
      Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2) (inducedCharacterModule borelSl2 c)) = 0 ↔
      toStd c hc n = 0 := by
    intro n
    rw [Submodule.Quotient.mk_eq_zero, ← Submodule.restrictScalars_mem ℂ, supProper_eq_ker c hc,
      LinearMap.mem_ker]
  have h1 : toStd c hc (ι ℂ hSl2 • m - m) = 0 := by
    rw [← hker, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_smul, hx, sub_self]
  rw [map_sub, toStd_smul, stdRep_ι, sub_eq_zero] at h1
  have hw1 : toStd c hc m 1 = 0 := by
    have h2 := congrFun h1 1
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hSl2] at h2
    linear_combination -h2 / 2
  refine ⟨toStd c hc m 0, ?_⟩
  rw [← sub_eq_zero, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_sub, hker, map_sub,
    map_smul, toStd_mk, map_one]
  ext i
  fin_cases i <;> simp [Module.End.one_apply, hw1]

/-- The weight `λ = 2ρ = α`, for which `λ - ρ = ρ` is the fundamental weight.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
abbrev twoRho : Dual ℂ cartanSl2 := baseSl2.rho + baseSl2.rho

/-- `λ(h) = 2` for `λ = 2ρ`, and `λ ≠ ρ`.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem twoRho_h₀ : twoRho h₀ = 2 ∧ twoRho ≠ baseSl2.rho := by
  have h2 : twoRho h₀ = 2 := by
    rw [LinearMap.add_apply, rho_h₀]
    norm_num
  refine ⟨h2, fun h => ?_⟩
  have h' := LinearMap.congr_fun h h₀
  rw [h2, rho_h₀] at h'
  norm_num at h'

/-- The Borel character of Miličić's `M(2ρ)`, the one extending `2ρ - ρ = ρ`, is `χ`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem extendCharacter_twoRho_sub_rho (y : borelSl2) :
    extendCharacter cartanSl2 borelSl2
      (fun _ hx ↦ LieSubalgebra.subset_lieSpan (Or.inl (Or.inl hx)))
      (twoRho - baseSl2.rho) y = chiSl2 y := by
  rw [add_sub_cancel_right, extendCharacter_rho]

/-- The vector `v̄`: the image in Miličić's `L(2ρ)` of the generator of `M(2ρ)`.

See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
abbrev genL : IsKilling.simpleQuotientVerma cartanSl2 baseSl2 (twoRho - baseSl2.rho) :=
  Submodule.Quotient.mk (Submodule.Quotient.mk 1 :
    IsKilling.verma cartanSl2 baseSl2 (twoRho - baseSl2.rho))

/-- The sum of the proper submodules of Miličić's `M(2ρ)` for `sl₂(ℂ)` is proper: the maximal
submodule by which `L(2ρ)` is formed is not all of `M(2ρ)`.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem verma_twoRho_supProper_ne_top :
    Submodule.supProper (UniversalEnvelopingAlgebra ℂ sl2)
      (IsKilling.verma cartanSl2 baseSl2 (twoRho - baseSl2.rho)) ≠ ⊤ := by
  intro h
  exact gen_not_mem_supProper _ extendCharacter_twoRho_sub_rho (Submodule.eq_top_iff'.1 h _)

/-- In Miličić's `L(2ρ)` for `sl₂(ℂ)` the image `v̄` of the generator is not zero.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem genL_ne_zero : genL ≠ 0 := by
  rw [Ne, Submodule.Quotient.mk_eq_zero]
  exact gen_not_mem_supProper _ extendCharacter_twoRho_sub_rho

/-- Miličić's `L(2ρ)` for `sl₂(ℂ)` is a nonzero module.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem milicicL_twoRho_nontrivial :
    Nontrivial (IsKilling.simpleQuotientVerma cartanSl2 baseSl2 (twoRho - baseSl2.rho)) :=
  ⟨⟨_, 0, genL_ne_zero⟩⟩

/-- `e v̄ = 0` in Miličić's `L(2ρ)`.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem e_smul_genL : ι ℂ eSl2 • genL = 0 :=
  (congrArg Submodule.Quotient.mk (e_smul_gen _ extendCharacter_twoRho_sub_rho)).trans
    (Submodule.Quotient.mk_zero _)

/-- `h v̄ = v̄` in Miličić's `L(2ρ)`: `h` acts on `v̄` by `(2ρ - ρ)(h) = ρ(h) = 1`.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem h_smul_genL : ι ℂ hSl2 • genL = genL :=
  congrArg Submodule.Quotient.mk (h_smul_gen _ extendCharacter_twoRho_sub_rho)

/-- The `ρ`-shift and the quotient are both seen: on the nonzero `v̄ ∈ L(2ρ)`, `h` acts neither by
`λ(h) = 2` (an unshifted reading, highest weight `λ`) nor by `0` (the trivial module).
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem h_smul_genL_ne : ι ℂ hSl2 • genL ≠ twoRho h₀ • genL ∧ ι ℂ hSl2 • genL ≠ 0 := by
  have key : ∀ {V : Type} [AddCommGroup V] [Module ℂ V] (x y : V) (a : ℂ),
      a = 2 → y = x → x ≠ 0 → y ≠ a • x ∧ y ≠ 0 := by
    intro V _ _ x y a ha hy hx
    subst ha hy
    refine ⟨fun h => hx ?_, hx⟩
    have h' : (2 : ℂ) • y - y = 0 := by rw [← h, sub_self]
    rwa [two_smul, add_sub_cancel_right] at h'
  exact key _ _ _ twoRho_h₀.1 h_smul_genL genL_ne_zero

/-- `f v̄ ≠ 0` in Miličić's `L(2ρ)`, since `e f v̄ = f e v̄ + h v̄ = v̄`: `L(2ρ)` is not the trivial
module.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem f_smul_genL_ne_zero : ι ℂ fSl2 • genL ≠ 0 :=
  f_smul_ne_zero_of genL_ne_zero e_smul_genL h_smul_genL

/-- Miličić's `L(2ρ)` for `sl₂(ℂ)` is two-dimensional: it is the standard representation `ℂ²`, the
irreducible module of highest weight `2ρ - ρ = ρ` (neither `M(2ρ)`, which is infinite-dimensional,
nor the trivial module).
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem milicicL_twoRho_finrank :
    Module.finrank ℂ (IsKilling.simpleQuotientVerma cartanSl2 baseSl2 (twoRho - baseSl2.rho)) = 2 :=
  quotient_finrank_two _ extendCharacter_twoRho_sub_rho

/-- The weight space `L(2ρ)^{2ρ-ρ}` is the line `ℂ v̄`: since `𝔥 = ℂ h` and `(2ρ - ρ)(h) = 1`, a
vector of that weight is one with `h x = x`, and every such `x` is a multiple of `v̄ ≠ 0`.
See more: milicic-localization-book, p. 95, unnumbered (following Lemma 1.5).
Catalogue: rt-def-irreducible-highest-weight-module-l. -/
theorem milicicL_twoRho_weightSpace
    (x : IsKilling.simpleQuotientVerma cartanSl2 baseSl2 (twoRho - baseSl2.rho))
    (hx : ι ℂ hSl2 • x = x) : ∃ a : ℂ, x = a • genL :=
  quotient_weight_eq_smul _ extendCharacter_twoRho_sub_rho x hx

end BabyVermaStandardSl2
