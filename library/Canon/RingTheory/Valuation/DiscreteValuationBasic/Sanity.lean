import Canon.RingTheory.Valuation.DiscreteValuationBasic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.NumberTheory.Ostrowski

open AbsoluteValue

/-- The trivial valuation on `ℚ` has trivial value group `{1}`. -/
theorem valueGroup_trivial_rat :
    MonoidWithZeroHom.valueGroup
      (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).toMonoidWithZeroHom = ⊥ := by
  ext u
  rw [Subgroup.mem_bot]
  constructor
  · intro hu
    have h : u.val ∈ Set.range (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).toMonoidWithZeroHom
        \ {0} := by
      rw [← MonoidWithZeroHom.valueGroup_eq_range]; exact ⟨u, hu, rfl⟩
    obtain ⟨⟨x, hx⟩, -⟩ := h
    rw [coe_toMonoidWithZeroHom] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
    ext
    rw [← hx]
    simp [hx0]
  · rintro rfl
    exact Subgroup.one_mem _

/-- The trivial valuation on `ℚ` is not discrete: its value group is cyclic but finite. -/
theorem not_isDiscrete_trivial_rat :
    ¬ (AbsoluteValue.trivial : AbsoluteValue ℚ ℝ).IsDiscrete := by
  rintro ⟨-, h⟩
  rw [valueGroup_trivial_rat] at h
  exact not_finite (⊥ : Subgroup ℝˣ)

/-- The value group of the `p`-adic absolute value on `ℚ` is the subgroup of `ℝˣ` generated
by `p`. -/
theorem valueGroup_padic (p : ℕ) [Fact p.Prime] :
    MonoidWithZeroHom.valueGroup (Rat.AbsoluteValue.padic p).toMonoidWithZeroHom =
      Subgroup.zpowers (Units.mk0 (p : ℝ) (by exact_mod_cast (Fact.out : p.Prime).ne_zero)) := by
  ext u
  rw [Subgroup.mem_zpowers_iff]
  constructor
  · intro hu
    have h : u.val ∈ Set.range (Rat.AbsoluteValue.padic p).toMonoidWithZeroHom \ {0} := by
      rw [← MonoidWithZeroHom.valueGroup_eq_range]; exact ⟨u, hu, rfl⟩
    obtain ⟨⟨x, hx⟩, -⟩ := h
    rw [coe_toMonoidWithZeroHom] at hx
    have hx0 : x ≠ 0 := by
      rintro rfl; rw [map_zero] at hx; exact u.ne_zero hx.symm
    refine ⟨-padicValRat p x, ?_⟩
    ext
    rw [← hx]
    simp [hx0]
  · rintro ⟨n, rfl⟩
    refine MonoidWithZeroHom.mem_valueGroup _ ⟨(p : ℚ) ^ (-n), ?_⟩
    rw [coe_toMonoidWithZeroHom]
    simp

/-- The `p`-adic absolute value on `ℚ` is a discrete valuation. -/
theorem isDiscrete_padic (p : ℕ) [Fact p.Prime] : (Rat.AbsoluteValue.padic p).IsDiscrete := by
  rw [AbsoluteValue.IsDiscrete, valueGroup_padic]
  refine ⟨inferInstance, Set.infinite_coe_iff.mpr (infinite_zpowers.mpr ?_)⟩
  intro h
  obtain ⟨n, hn, hpow⟩ := h.exists_pow_eq_one
  have h1 : (p : ℝ) ^ n = 1 := by simpa using congrArg Units.val hpow
  have h2 : (1 : ℝ) < (p : ℝ) ^ n :=
    one_lt_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_lt) hn.ne'
  exact h2.ne' h1

/-- The character `y ↦ (-1)^y` of `ZMod 2` with values in `ℚ`. -/
def signCharRat : AddChar (ZMod 2) ℚ := AddChar.zmodChar 2 (ζ := (-1 : ℚ)) (by norm_num)

/-- `ZMod 2` and `ℚ` satisfy condition (E): `ℚ` contains the primitive square root of unity `-1`
and `2 ≠ 0` in `ℚ`. -/
theorem conditionE_zmod_two_rat : AddChar.ConditionE (ZMod 2) ℚ := by
  intro Y₁
  have h1 : signCharRat 1 = -1 := by
    unfold signCharRat
    simpa using AddChar.zmodChar_apply' (C := ℚ) (n := 2) (ζ := (-1 : ℚ)) (by norm_num) 1
  have hY : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  refine eq_top_iff.mpr fun g _ => ?_
  let f : ZMod 2 → ℚ := fun y => if h : y ∈ Y₁ then g ⟨y, h⟩ else 0
  have hf : ∀ y : ZMod 2, f y = (f 0 + f 1) / 2 * 1 + (f 0 - f 1) / 2 * signCharRat y := by
    intro y
    rcases hY y with rfl | rfl
    · rw [AddChar.map_zero_eq_one]; ring
    · rw [h1]; ring
  have key : g = ((f 0 + f 1) / 2) • (fun y : Y₁ => (1 : AddChar (ZMod 2) ℚ) y) +
      ((f 0 - f 1) / 2) • (fun y : Y₁ => signCharRat y) := by
    funext y
    have hgy : g y = f y := by simp [f, y.2]
    rw [hgy, hf y.1]
    simp
  rw [key]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨signCharRat, rfl⟩))

/-- The trivial group satisfies condition (E) over every field `k`: on a nonempty subset of the
one-point group every function is a multiple of the trivial character, and on the empty subset
the function space is zero. -/
theorem conditionE_punit (k : Type*) [Field k] : AddChar.ConditionE PUnit k := by
  intro Y₁
  refine eq_top_iff.mpr fun g _ => ?_
  rcases isEmpty_or_nonempty Y₁ with hY | hne
  · rw [Subsingleton.elim g 0]
    exact Submodule.zero_mem _
  · obtain ⟨y₀⟩ := hne
    have key : g = g y₀ • (fun y : Y₁ => (1 : AddChar PUnit k) y) := by
      funext y
      rw [Subsingleton.elim y y₀]
      simp
    rw [key]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)

/-- `ZMod 2` and the field `ZMod 2` do not satisfy condition (E): the only character
`ZMod 2 → (ZMod 2)ˣ` is trivial, and constants do not span the functions on `{0, 1}`. -/
theorem not_conditionE_zmod_two_zmod_two : ¬ AddChar.ConditionE (ZMod 2) (ZMod 2) := by
  intro h
  have hY : ∀ y : ZMod 2, y = 0 ∨ y = 1 := by decide
  have hsq : ∀ x : ZMod 2, x * x = 1 → x = 1 := by decide
  have hψ : ∀ (ψ : AddChar (ZMod 2) (ZMod 2)) (y : ZMod 2), ψ y = 1 := by
    intro ψ y
    have h11 : ψ 1 * ψ 1 = 1 := by
      rw [← AddChar.map_add_eq_mul, show (1 + 1 : ZMod 2) = 0 by decide,
        AddChar.map_zero_eq_one]
    rcases hY y with rfl | rfl
    · exact AddChar.map_zero_eq_one ψ
    · exact hsq _ h11
  let a : (Finset.univ : Finset (ZMod 2)) := ⟨0, Finset.mem_univ _⟩
  let b : (Finset.univ : Finset (ZMod 2)) := ⟨1, Finset.mem_univ _⟩
  let L : (↥(Finset.univ : Finset (ZMod 2)) → ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
    LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) a -
      LinearMap.proj (R := ZMod 2) (φ := fun _ => ZMod 2) b
  have hle : Submodule.span (ZMod 2) (Set.range fun (ψ : AddChar (ZMod 2) (ZMod 2))
      (y : (Finset.univ : Finset (ZMod 2))) => ψ y) ≤ LinearMap.ker L := by
    rw [Submodule.span_le]
    rintro _ ⟨ψ, rfl⟩
    simp [L, hψ]
  have hspan : Submodule.span (ZMod 2) (Set.range fun (ψ : AddChar (ZMod 2) (ZMod 2))
      (y : (Finset.univ : Finset (ZMod 2))) => ψ y) = ⊤ := h Finset.univ
  rw [hspan] at hle
  have hδ := LinearMap.mem_ker.mp
    (hle (Submodule.mem_top (x := fun y : ↥(Finset.univ : Finset (ZMod 2)) =>
      if y.1 = 0 then (1 : ZMod 2) else 0)))
  revert hδ
  simp [L, a, b]
