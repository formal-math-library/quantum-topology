import Canon.RepresentationTheory.QuantumGroup.HabiroLe.RootDatum
import Mathlib.Algebra.Lie.CartanCriterion
import Mathlib.Algebra.Lie.Classical
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section

namespace HabiroLeRootDatumWidening.CartanBaseWider

open LieAlgebra LieAlgebra.SpecialLinear Matrix Module

attribute [local instance 100] LieRing.ofAssociativeRing

/-- The zero Lie algebra over `ℂ`: the one-point ring `PUnit` with the commutator bracket. Its
Killing form lives on the zero space and is non-degenerate.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance isKilling_zeroLie : IsKilling ℂ PUnit where
  killingCompl_top_eq_bot := (LieSubmodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0

/-- On the zero Lie algebra every weight space is zero, so there is no weight and no root.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem isEmpty_root (H : LieSubalgebra ℂ PUnit) [H.IsCartanSubalgebra] :
    IsEmpty H.root :=
  ⟨fun i => i.1.genWeightSpace_ne_bot'
    ((LieSubmodule.eq_bot_iff _).2 fun x _ => Subsingleton.elim x 0)⟩

/-- The datum `(𝔤, 𝔥, Π) = (0, 0, ∅)`: the zero Lie algebra over `ℂ`, its only subalgebra `𝔥 = ⊤`
as Cartan subalgebra (abelian, hence nilpotent), and the empty base of its empty root system.
Degenerate: there are no roots. The source's standing assumption that `𝔤` is simple fails here
(`not_isSimple_zeroLie`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def zeroCartanBase : CartanBase ℂ PUnit where
  cartan := ⊤
  isCartanSubalgebra := LieAlgebra.top_isCartanSubalgebra_of_nilpotent
  base :=
    { support := ∅
      linearIndepOn_root := by simp
      linearIndepOn_coroot := by simp
      root_mem_or_neg_mem := fun i => (isEmpty_root ⊤).elim i
      coroot_mem_or_neg_mem := fun i => (isEmpty_root ⊤).elim i }

/-- The datum's base has no simple root: rank `ℓ = 0`. A restatement of the field `support := ∅`;
every datum on the zero Lie algebra has it, the root set being empty (`isEmpty_root`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem card_support_zeroCartanBase : zeroCartanBase.base.support.card = 0 :=
  Finset.card_empty

/-- The source's assumption fails at the same instance: the zero Lie algebra over `ℂ` is not
simple, being abelian.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem not_isSimple_zeroLie : ¬ IsSimple ℂ PUnit := fun h =>
  h.non_abelian ⟨fun _ _ => Subsingleton.elim _ _⟩

/-- `sl₂(ℚ)`: trace-zero `2 × 2` rational matrices.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
abbrev sl2 : LieSubalgebra ℚ (Matrix (Fin 2) (Fin 2) ℚ) := sl (Fin 2) ℚ

/-- The basis vector `e = E₀₁` of `sl₂(ℚ)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def eSl2 : sl2 := single (0 : Fin 2) 1 (by decide) (1 : ℚ)

/-- The basis vector `f = E₁₀` of `sl₂(ℚ)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def fSl2 : sl2 := single (1 : Fin 2) 0 (by decide) (1 : ℚ)

/-- The basis vector `h = E₀₀ - E₁₁` of `sl₂(ℚ)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def hSl2 : sl2 := singleSubSingle (0 : Fin 2) 1 (1 : ℚ)

/-- The `(1,1)` entry of a trace-zero matrix is minus its `(0,0)` entry.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma val_one_one (x : sl2) :
    (x : Matrix (Fin 2) (Fin 2) ℚ) 1 1 = -(x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 := by
  have h : Matrix.trace (x : Matrix (Fin 2) (Fin 2) ℚ) = 0 := LinearMap.mem_ker.mp x.prop
  rw [Matrix.trace_fin_two] at h
  linear_combination h

/-- `x = x₀₁ e + x₁₀ f + x₀₀ h` in `sl₂(ℚ)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma decomp (x : sl2) :
    x = (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 • eSl2 + (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 • fSl2 +
      (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> simp [eSl2, fSl2, hSl2, val_one_one]

/-- `[e, [e, x]] = -2 x₁₀ e`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_e_lie_e (x : sl2) :
    ⁅eSl2, ⁅eSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

/-- `[f, [f, x]] = -2 x₀₁ f`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_f_lie_f (x : sl2) :
    ⁅fSl2, ⁅fSl2, x⁆⁆ = (-2 * (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply]
  ring

/-- `[h, e] = 2e`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_h_e : ⁅hSl2, eSl2⁆ = (2 : ℚ) • eSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

/-- `[h, f] = -2f`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_h_f : ⁅hSl2, fSl2⁆ = (-2 : ℚ) • fSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [fSl2, hSl2, Ring.lie_def, Matrix.mul_apply, Matrix.single_apply]
  ring

/-- `[e, f] = h`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_e_f : ⁅eSl2, fSl2⁆ = hSl2 := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [eSl2, fSl2, hSl2, Ring.lie_def]

/-- An ideal that holds a non-zero multiple of `y` holds `y`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma mem_of_smul_mem {I : LieIdeal ℚ sl2} {c : ℚ} (hc : c ≠ 0) {y : sl2} (h : c • y ∈ I) :
    y ∈ I := by
  have := SMulMemClass.smul_mem c⁻¹ h
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this

/-- An ideal of `sl₂(ℚ)` that holds `h` is everything.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma eq_top_of_h_mem {I : LieIdeal ℚ sl2} (hh : hSl2 ∈ I) : I = ⊤ := by
  have he : eSl2 ∈ I := by
    have := I.lie_mem (x := eSl2) hh
    rw [← lie_skew, lie_h_e, ← neg_smul] at this
    exact mem_of_smul_mem (by norm_num) this
  have hf : fSl2 ∈ I := by
    have := I.lie_mem (x := fSl2) hh
    rw [← lie_skew, lie_h_f, ← neg_smul] at this
    exact mem_of_smul_mem (by norm_num) this
  rw [eq_top_iff]
  intro x _
  rw [decomp x]
  exact add_mem (add_mem (SMulMemClass.smul_mem _ he) (SMulMemClass.smul_mem _ hf))
    (SMulMemClass.smul_mem _ hh)

/-- A non-zero ideal of `sl₂(ℚ)` is everything.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma eq_top_of_ne_bot (I : LieIdeal ℚ sl2) (hI : I ≠ ⊥) : I = ⊤ := by
  obtain ⟨x, hxI, hx0⟩ : ∃ x ∈ I, x ≠ 0 := by
    refine not_forall_not.mp fun hcon => hI ((LieSubmodule.eq_bot_iff I).mpr fun m hm => ?_)
    by_contra h0
    exact hcon m ⟨hm, h0⟩
  by_cases hc : (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0
  · by_cases hb : (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0
    · have hxh : x = (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • hSl2 := by
        conv_lhs => rw [decomp x]
        rw [hb, hc]
        simp
      have ha : (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 ≠ 0 := by
        intro ha
        apply hx0
        rw [hxh, ha, zero_smul]
      have : (x : Matrix (Fin 2) (Fin 2) ℚ) 0 0 • hSl2 ∈ I := by rwa [← hxh]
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
    rw [← lie_skew, lie_e_f] at this
    exact eq_top_of_h_mem (neg_mem_iff.mp this)

/-- `sl₂(ℚ)` is simple.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance isSimple_sl2 : IsSimple ℚ sl2 where
  eq_bot_or_eq_top I := (eq_or_ne I ⊥).imp_right (eq_top_of_ne_bot I)
  non_abelian := by
    intro hab
    have h1 : ⁅hSl2, eSl2⁆ = 0 := hab.trivial _ _
    rw [lie_h_e] at h1
    have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h1
    simp [eSl2] at this

/-- `sl₂(ℚ)` is finite-dimensional.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance finite_sl2 : Module.Finite ℚ sl2 :=
  Module.Finite.of_injective (LieSubalgebra.incl sl2).toLinearMap Subtype.val_injective

/-- `sl₂(ℚ)` has non-degenerate Killing form (Cartan's criterion).

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance isKilling_sl2 : IsKilling ℚ sl2 := HasTrivialRadical.instIsKilling ℚ sl2

/-- The diagonal Cartan subalgebra of `sl₂(ℚ)`: the trace-zero diagonal matrices.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def cartanSl2 : LieSubalgebra ℚ sl2 where
  carrier := {x | (x : Matrix (Fin 2) (Fin 2) ℚ) 0 1 = 0 ∧ (x : Matrix (Fin 2) (Fin 2) ℚ) 1 0 = 0}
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

/-- `h` lies in the diagonal Cartan subalgebra.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma hSl2_mem : hSl2 ∈ cartanSl2 := by
  constructor <;> simp [hSl2]

/-- `h` as an element of `𝔥`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def h₀ : cartanSl2 := ⟨hSl2, hSl2_mem⟩

/-- The coordinate `x ↦ x₀₀` on `𝔥`, so that `x = x₀₀ • h`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def coord : cartanSl2 →ₗ[ℚ] ℚ where
  toFun x := ((x : sl2) : Matrix (Fin 2) (Fin 2) ℚ) 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `coord h = 1`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma coord_h₀ : coord h₀ = 1 := by
  show (hSl2 : Matrix (Fin 2) (Fin 2) ℚ) 0 0 = 1
  simp [hSl2]

/-- Every `x ∈ 𝔥` is `coord x • h`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma eq_coord_smul (x : cartanSl2) : x = coord x • h₀ := by
  apply Subtype.ext
  have h := decomp (x : sl2)
  rw [x.2.1, x.2.2, zero_smul, zero_smul, zero_add, zero_add] at h
  exact h

/-- Every linear form on `𝔥` is a multiple of `coord`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma dual_eq (φ : Dual ℚ cartanSl2) : φ = φ h₀ • coord := by
  ext x
  conv_lhs => rw [eq_coord_smul x]
  simp [mul_comm]

/-- `𝔥` is abelian.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance isLieAbelian_cartanSl2 : IsLieAbelian cartanSl2 := by
  refine ⟨fun x y => ?_⟩
  rw [eq_coord_smul x, eq_coord_smul y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- `𝔥` is a Cartan subalgebra: abelian and self-normalising (`⁅h, x⁆ ∈ 𝔥` forces `x ∈ 𝔥`).

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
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

/-- `⁅x, e⁆ = 2 coord(x) e` for `x ∈ 𝔥`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_cartan_e (x : cartanSl2) :
    ⁅(x : sl2), eSl2⁆ = (2 * coord x) • eSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, eSl2⁆ = _
  rw [smul_lie, lie_h_e, smul_smul, mul_comm]

/-- `⁅x, f⁆ = -2 coord(x) f` for `x ∈ 𝔥`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_cartan_f (x : cartanSl2) :
    ⁅(x : sl2), fSl2⁆ = (-2 * coord x) • fSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, fSl2⁆ = _
  rw [smul_lie, lie_h_f, smul_smul, mul_comm]

/-- `⁅x, h⁆ = 0` for `x ∈ 𝔥`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma lie_cartan_h (x : cartanSl2) : ⁅(x : sl2), hSl2⁆ = (0 : ℚ) • hSl2 := by
  conv_lhs => rw [eq_coord_smul x]
  change ⁅coord x • hSl2, hSl2⁆ = _
  rw [smul_lie, lie_self, smul_zero, zero_smul]

/-- `𝔥` is splitting over `ℚ`: `ad x` has the eigenvectors `e, f, h` for every `x ∈ 𝔥`, which
span `sl₂(ℚ)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
instance isTriangularizable_cartanSl2 : LieModule.IsTriangularizable ℚ cartanSl2 sl2 where
  maxGenEigenspace_eq_top x := by
    have hv : ∀ (v : sl2) (μ : ℚ), ⁅(x : sl2), v⁆ = μ • v →
        v ∈ ⨆ φ, (LieModule.toEnd ℚ cartanSl2 sl2 x).maxGenEigenspace φ := fun v μ hvμ =>
      Submodule.mem_iSup_of_mem μ (Module.End.eigenspace_le_maxGenEigenspace
        (Module.End.mem_eigenspace_iff.2 hvμ))
    rw [eq_top_iff]
    intro y _
    rw [decomp y]
    exact add_mem (add_mem (Submodule.smul_mem _ _ (hv _ _ (lie_cartan_e x)))
      (Submodule.smul_mem _ _ (hv _ _ (lie_cartan_f x))))
      (Submodule.smul_mem _ _ (hv _ _ (lie_cartan_h x)))

/-- The root `α` of `(sl₂(ℚ), 𝔥)`: the weight `x ↦ 2 x₀₀` of `e`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def alphaWeight : LieModule.Weight ℚ cartanSl2 sl2 where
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
      have := congrArg (fun y : sl2 => (y : Matrix (Fin 2) (Fin 2) ℚ) 0 1) h'
      simp [eSl2] at this

/-- The value of `α`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma alphaWeight_apply (x : cartanSl2) : alphaWeight x = 2 * coord x := rfl

/-- `α` is non-zero.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma alphaWeight_isNonZero : alphaWeight.IsNonZero := by
  intro h
  have := congrFun h h₀
  simp [alphaWeight_apply, coord_h₀] at this

/-- `α` as an element of `cartanSl2.root`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def alpha : cartanSl2.root := ⟨alphaWeight, by simpa using alphaWeight_isNonZero⟩

/-- The root system of `(sl₂(ℚ), 𝔥)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
abbrev P := IsKilling.rootSystem cartanSl2

/-- `α(h) = 2`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma root_alpha_h₀ : P.root alpha h₀ = 2 := by
  change 2 * coord h₀ = 2
  rw [coord_h₀, mul_one]

/-- Every root is `±α`: `𝔥*` is a line and the root system is reduced.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma root_eq_or_eq_neg (i : cartanSl2.root) :
    P.root i = P.root alpha ∨ P.root i = -P.root alpha := by
  refine RootPairing.IsReduced.eq_or_eq_neg i alpha fun hli => ?_
  have hφ := dual_eq (P.root i)
  have hα := dual_eq (P.root alpha)
  rw [root_alpha_h₀] at hα
  have hrel : (2 : ℚ) • P.root i + -(P.root i h₀) • P.root alpha = 0 := by
    rw [neg_smul, ← sub_eq_add_neg, sub_eq_zero]
    conv_lhs => rw [hφ]
    conv_rhs => rw [hα]
    rw [smul_smul, smul_smul, mul_comm]
  exact two_ne_zero (LinearIndependent.pair_iff.mp hli _ _ hrel).1

/-- Every coroot is `±α^∨`, with the sign of its root.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
lemma coroot_eq_or_eq_neg (i : cartanSl2.root) :
    (P.root i = P.root alpha ∧ P.coroot i = P.coroot alpha) ∨
      (P.root i = -P.root alpha ∧ P.coroot i = -P.coroot alpha) := by
  rcases root_eq_or_eq_neg i with h | h
  · exact Or.inl ⟨h, by rw [P.root.injective h]⟩
  · exact Or.inr ⟨h, P.coroot_eq_neg_iff.mpr (P.root_eq_neg_iff.mp h)⟩

/-- The base `{α}` of the root system of `(sl₂(ℚ), 𝔥)`.

See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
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

/-- The datum `(sl₂(ℚ), 𝔥, {α})`: trace-zero rational `2 × 2` matrices, the diagonal Cartan
subalgebra (splitting over `ℚ`), and the base `{α}`, `α(h) = 2`. Non-degenerate: one simple root.
The source's standing assumption that the field is `ℂ` fails here (`not_isAlgClosed_rat`).
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
def sl2RatCartanBase : CartanBase ℚ sl2 where
  cartan := cartanSl2
  base := baseSl2

/-- The datum over `ℚ` has one simple root, `ℓ = 1`, and the root `α` takes the value `2` at `h`.
The first part restates the field `support := {alpha}`; the second is `root_alpha_h₀`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem card_support_sl2RatCartanBase :
    sl2RatCartanBase.base.support.card = 1 ∧ P.root alpha h₀ = 2 :=
  ⟨Finset.card_singleton alpha, root_alpha_h₀⟩

/-- The source's assumption fails at the same instance: the field `ℚ` is not algebraically closed
(`x² = -1` has no rational root), so it is not `ℂ`.
See more: Habiro–Lê, *Unified WRT invariants for simple Lie algebras*, §3.1.1, p. 36.
Catalogue: qt-def-simple-lie-algebra-with-a-fixed-cartan-subalgebra-and-base-o. -/
theorem not_isAlgClosed_rat : ¬ IsAlgClosed ℚ := fun h => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : ℚ) (by norm_num : 0 < 2)
  nlinarith [sq_nonneg z]

end HabiroLeRootDatumWidening.CartanBaseWider
