import Canon.RepresentationTheory.Hecke.Affine

noncomputable section

namespace RootPairing.FixingPointWidening

/-- The Coxeter matrix of the infinite dihedral group `⟨s₀, s₁ | s₀² = s₁² = 1⟩` on `Fin 2`
(off-diagonal entry `0`, no relation on `s₀ s₁`); the same matrix as the library's
`CoxeterMatrix.infiniteDihedral`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def dihedralMatrix : CoxeterMatrix (Fin 2) where
  M := Matrix.of fun i j => if i = j then 1 else 0
  isSymm := by unfold Matrix.IsSymm; aesop
  diagonal := by simp only [Matrix.of_apply, ↓reduceIte, implies_true]
  off_diagonal := by
    intro i j h
    simp only [Matrix.of_apply, h, ↓reduceIte, ne_eq, zero_ne_one, not_false_eq_true]

/-- Multiplication `ℚ →ₗ ℚ →ₗ ℚ` is a bijection onto the dual.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem mul_bijective : Function.Bijective (LinearMap.mul ℚ ℚ) := by
  refine ⟨fun x y h ↦ by simpa using LinearMap.congr_fun h 1, fun f ↦ ⟨f 1, ?_⟩⟩
  ext; simp

/-- The roots `±1` of `A₁` on the line.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def a1RootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 1 else -1, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The coroots `±2` of `A₁` on the line.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def a1CorootEmb : Bool ↪ ℚ := ⟨fun b ↦ bif b then 2 else -2, by
  intro a b h; cases a <;> cases b <;> first | rfl | (norm_num at h)⟩

/-- The values of `a1RootEmb`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
@[simp] theorem a1RootEmb_apply (b : Bool) : a1RootEmb b = bif b then 1 else -1 := rfl

/-- The values of `a1CorootEmb`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
@[simp] theorem a1CorootEmb_apply (b : Bool) : a1CorootEmb b = bif b then 2 else -2 := rfl

/-- The root pairing `A₁` over `ℚ` on `M = N = ℚ`: `α = 1`, `α^∨ = 2`, so `s_{α,m}(x) = m - x`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def pairingA1 : RootPairing Bool ℚ ℚ ℚ where
  toLinearMap := LinearMap.mul ℚ ℚ
  isPerfPair_toLinearMap := LinearMap.IsPerfPair.of_bijective _ mul_bijective
  root := a1RootEmb
  coroot := a1CorootEmb
  root_coroot_two i := by cases i <;> norm_num
  reflectionPerm _ := Equiv.swap true false
  reflectionPerm_root i j := by
    cases i <;> cases j <;> norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]
  reflectionPerm_coroot i j := by
    cases i <;> cases j <;>
      norm_num [Equiv.swap_apply_left, Equiv.swap_apply_right]

/-- The roots of `pairingA1`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
@[simp] theorem pairingA1_root (b : Bool) : pairingA1.root b = bif b then 1 else -1 := rfl

/-- The coroots of `pairingA1`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
@[simp] theorem pairingA1_coroot (b : Bool) : pairingA1.coroot b = bif b then 2 else -2 := rfl

/-- The pairing of `pairingA1` is multiplication.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
@[simp] theorem pairingA1_toLinearMap (x y : ℚ) : pairingA1.toLinearMap x y = x * y := rfl

/-- `A₁` over `ℚ` is crystallographic: its pairings are `±2`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
instance : pairingA1.IsCrystallographic where
  exists_value i j := by
    refine ⟨(bif j then 2 else -2) * (bif i then 1 else -1), ?_⟩
    cases i <;> cases j <;> simp [RootPairing.pairing, RootPairing.root']

/-- `A₁` over `ℚ` is reduced.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
instance : pairingA1.IsReduced where
  eq_or_eq_neg i j _ := by cases i <;> cases j <;> simp

/-- The affine reflections of `A₁` over `ℚ`: `s_{±α,m}(x) = ±m - x`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem affineReflection_pairingA1 (b : Bool) (m : ℤ) (x : ℚ) :
    pairingA1.affineReflection b m x = (bif b then (m : ℚ) else -m) - x := by
  cases b <;> simp [RootPairing.reflection_apply, RootPairing.coroot'] <;> ring

/-- The affine reflection `s_{α,m}` of `A₁` as an element of `W_a`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def sA1 (m : ℤ) : pairingA1.affineWeylGroup :=
  ⟨pairingA1.affineReflection true m, Subgroup.subset_closure ⟨(true, m), rfl⟩⟩

/-- `s_{α,m}(x) = m - x`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem sA1_apply (m : ℤ) (x : ℚ) :
    ((sA1 m : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = m - x := by
  show pairingA1.affineReflection true m x = _
  rw [affineReflection_pairingA1]; rfl

/-- `s_{α,m}` is an involution.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem sA1_mul_self (m : ℤ) : sA1 m * sA1 m = 1 := by
  refine Subtype.ext (AffineEquiv.ext fun x ↦ ?_)
  simp only [Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, sA1_apply,
    OneMemClass.coe_one, AffineEquiv.coe_one, id_eq]
  ring

/-- The infinite dihedral group `⟨s₀, s₁ | s₀² = s₁² = 1⟩` maps to `W_a`, `s_i ↦ s_{α,i}`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def toAffineA1 : dihedralMatrix.Group →* pairingA1.affineWeylGroup :=
  dihedralMatrix.toCoxeterSystem.lift ⟨fun i ↦ sA1 (i : ℕ), by
    intro i i'
    by_cases h : i = i'
    · subst h; simp [dihedralMatrix, sA1_mul_self]
    · simp [dihedralMatrix, h]⟩

/-- The simple reflection `s_i` of the infinite dihedral group.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
abbrev uSimple (i : Fin 2) : dihedralMatrix.Group :=
  dihedralMatrix.toCoxeterSystem.simple i

/-- `s_i ↦ s_{α,i}`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem toAffineA1_simple (i : Fin 2) : toAffineA1 (uSimple i) = sA1 (i : ℕ) :=
  CoxeterSystem.lift_apply_simple _ _ i

/-- The translation `t = s₁ s₀`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
abbrev uT : dihedralMatrix.Group := uSimple 1 * uSimple 0

/-- `t^k` acts as the translation `x ↦ k + x`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem toAffineA1_uT_zpow (k : ℤ) (x : ℚ) :
    ((toAffineA1 (uT ^ k) : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k + x := by
  have ht : ((toAffineA1 uT : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) =
      AffineEquiv.constVAdd ℚ ℚ (1 : ℚ) := by
    ext x
    simp only [map_mul, toAffineA1_simple, Subgroup.coe_mul, AffineEquiv.coe_mul,
      Function.comp_apply, sA1_apply, AffineEquiv.constVAdd_apply, vadd_eq_add]
    simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, Int.cast_zero, Int.cast_one]
    ring
  rw [map_zpow, Subgroup.coe_zpow, ht, ← AffineEquiv.constVAdd_zsmul]
  simp

/-- `t^k s₀` acts as `x ↦ k - x`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem toAffineA1_uT_zpow_mul (k : ℤ) (x : ℚ) :
    ((toAffineA1 (uT ^ k * uSimple 0) : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = k - x := by
  rw [map_mul, Subgroup.coe_mul, AffineEquiv.coe_mul, Function.comp_apply, toAffineA1_uT_zpow,
    toAffineA1_simple, sA1_apply]
  simp only [Fin.val_zero, Nat.cast_zero, Int.cast_zero]
  ring

/-- `s₀ t^k = t^{-k} s₀`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem uSimple_zero_mul_uT_zpow (k : ℤ) : uSimple 0 * uT ^ k = uT ^ (-k) * uSimple 0 := by
  have hs : ∀ i, uSimple i * uSimple i = 1 := fun i ↦ by simp
  have h1 : uSimple 0 * uT * (uSimple 0)⁻¹ = uT⁻¹ := by
    rw [inv_eq_of_mul_eq_one_right (hs 0), mul_inv_rev, inv_eq_of_mul_eq_one_right (hs 0),
      inv_eq_of_mul_eq_one_right (hs 1), mul_assoc, mul_assoc, hs 0, mul_one]
  have h0 : (uSimple 0)⁻¹ = uSimple 0 := inv_eq_of_mul_eq_one_right (hs 0)
  have h2 := conj_zpow (a := uSimple 0) (b := uT) (i := k)
  rw [h1, inv_zpow', h0] at h2
  rw [h2, mul_assoc (uSimple 0 * uT ^ k), hs 0, mul_one]

/-- Normal form in the infinite dihedral group: every element is `t^k` or `t^k s₀`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem exists_normalForm (w : dihedralMatrix.Group) :
    ∃ k : ℤ, w = uT ^ k ∨ w = uT ^ k * uSimple 0 := by
  induction w using dihedralMatrix.toCoxeterSystem.simple_induction_left with
  | one => exact ⟨0, Or.inl (zpow_zero _).symm⟩
  | mul_simple_left w i ih =>
    have hs : ∀ i, uSimple i * uSimple i = 1 := fun i ↦ by simp
    have h1 : uSimple 1 = uT * uSimple 0 := by rw [mul_assoc, hs 0, mul_one]
    obtain ⟨k, rfl | rfl⟩ := ih <;> fin_cases i
    · exact ⟨-k, Or.inr (uSimple_zero_mul_uT_zpow k)⟩
    · refine ⟨1 - k, Or.inr ?_⟩
      show uSimple 1 * uT ^ k = _
      rw [h1, mul_assoc, uSimple_zero_mul_uT_zpow, ← mul_assoc, ← zpow_one_add, sub_eq_add_neg]
    · refine ⟨-k, Or.inl ?_⟩
      show uSimple 0 * (uT ^ k * uSimple 0) = _
      rw [← mul_assoc, uSimple_zero_mul_uT_zpow, mul_assoc, hs 0, mul_one]
    · refine ⟨1 - k, Or.inl ?_⟩
      show uSimple 1 * (uT ^ k * uSimple 0) = _
      rw [h1, mul_assoc uT, ← mul_assoc (uSimple 0) (uT ^ k), uSimple_zero_mul_uT_zpow,
        mul_assoc (uT ^ (-k)), hs 0, mul_one, ← zpow_one_add, sub_eq_add_neg]

/-- The map `s_i ↦ s_{α,i}` is injective.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem toAffineA1_injective : Function.Injective toAffineA1 := by
  refine (injective_iff_map_eq_one _).mpr fun w hw ↦ ?_
  have hw' : ∀ x : ℚ, ((toAffineA1 w : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = x := by
    intro x; rw [hw]; rfl
  obtain ⟨k, rfl | rfl⟩ := exists_normalForm w
  · have := hw' 0
    rw [toAffineA1_uT_zpow, add_zero, Int.cast_eq_zero] at this
    rw [this, zpow_zero]
  · have h0 := hw' 0
    have h1 := hw' 1
    rw [toAffineA1_uT_zpow_mul] at h0 h1
    linarith

/-- The map `s_i ↦ s_{α,i}` is surjective onto `W_a`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem toAffineA1_surjective : Function.Surjective toAffineA1 := by
  have hle :
      pairingA1.affineWeylGroup ≤ toAffineA1.range.map pairingA1.affineWeylGroup.subtype := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨⟨b, m⟩, rfl⟩
    refine ⟨toAffineA1 (uT ^ (bif b then m else -m) * uSimple 0), ⟨_, rfl⟩, ?_⟩
    ext x
    simp only [Subgroup.coe_subtype, toAffineA1_uT_zpow_mul, affineReflection_pairingA1]
    cases b <;> simp
  intro w
  obtain ⟨_, ⟨g, rfl⟩, hg⟩ := hle w.2
  exact ⟨g, Subtype.ext hg⟩

/-- The infinite dihedral Coxeter system on the affine Weyl group of `A₁` over `ℚ`: `W_a` with the
simple reflections `s_{α,0}(x) = -x` and `s_{α,1}(x) = 1 - x`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
def coxeterSystemAffA1 : CoxeterSystem dihedralMatrix pairingA1.affineWeylGroup :=
  ⟨(MulEquiv.ofBijective toAffineA1 ⟨toAffineA1_injective, toAffineA1_surjective⟩).symm⟩

/-- The simple reflections of `coxeterSystemAffA1` are `s_{α,0}` and `s_{α,1}`.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem coxeterSystemAffA1_simple (i : Fin 2) : coxeterSystemAffA1.simple i = sA1 (i : ℕ) :=
  toAffineA1_simple i

/-- The walls of the alcove of `S`: `s_{α,0}` fixes `0` and no other point, `s_{α,1}` fixes `1/2`
and no other point.

See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem simple_fixes_walls (x : ℚ) :
    (((coxeterSystemAffA1.simple 0 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = x ↔ x = 0) ∧
      (((coxeterSystemAffA1.simple 1 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) x = x ↔
        x = 1 / 2) := by
  simp only [coxeterSystemAffA1_simple, sA1_apply, Fin.val_zero, Fin.val_one, Nat.cast_zero,
    Nat.cast_one, Int.cast_zero, Int.cast_one]
  exact ⟨⟨fun h ↦ by linarith, fun h ↦ by rw [h]; ring⟩,
    ⟨fun h ↦ by linarith, fun h ↦ by rw [h]; norm_num⟩⟩

/-- Fact (1): at the point `1` the declaration gives `W′(1) = ⊥`: both simple reflections move
`1` (`s_{α,0}(1) = -1`, `s_{α,1}(1) = 0`).
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem fixingParabolicSubgroup_affA1_one :
    pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 1 = ⊥ := by
  have h : {b | ((coxeterSystemAffA1.simple b : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) 1 =
      1} = ∅ := by
    ext b
    fin_cases b <;> norm_num [coxeterSystemAffA1_simple, sA1_apply]
  rw [fixingParabolicSubgroup, h, CoxeterSystem.parabolicSubgroup, Set.image_empty,
    Subgroup.closure_empty]

/-- Fact (2): `1` lies outside the closed alcove of `S`. The closed alcove of `S` is the
segment between its two walls, the fixed point `a` of `s_{α,0}` and the fixed point `b` of
`s_{α,1}`; `1` does not lie in `[a, b]` (`a = 0`, `b = 1/2`).
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem not_mem_closedAlcove_one :
    ¬ ∃ a b : ℚ, ((coxeterSystemAffA1.simple 0 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) a = a ∧
      ((coxeterSystemAffA1.simple 1 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) b = b ∧
      (1 : ℚ) ∈ Set.uIcc a b := by
  rintro ⟨a, b, ha, hb, h⟩
  rw [(simple_fixes_walls a).1.mp ha, (simple_fixes_walls b).2.mp hb,
    Set.uIcc_of_le (by norm_num)] at h
  have := h.2
  norm_num at this

/-- The reflection `s_{α,2}` of `W_a` is not `1` and fixes `1`, yet is not in `W′(1)`: `W′(1)` is
not the stabiliser of `1`, as `W′` is for a point of the closed alcove.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem sA1_two_fixes_one :
    sA1 2 ≠ 1 ∧ ((sA1 2 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) 1 = 1 ∧
      sA1 2 ∉ pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 1 := by
  have hne : sA1 2 ≠ 1 := fun h ↦ by
    have := congrArg (fun w : pairingA1.affineWeylGroup ↦ (w : ℚ ≃ᵃ[ℚ] ℚ) 0) h
    simp only [sA1_apply, OneMemClass.coe_one, AffineEquiv.coe_one, id_eq] at this
    norm_num at this
  refine ⟨hne, ?_, ?_⟩
  · rw [sA1_apply]; norm_num
  · rw [fixingParabolicSubgroup_affA1_one, Subgroup.mem_bot]; exact hne

/-- At `0`, a vertex of the closed alcove `[0, 1/2]` (not the printed point `ρ`), `W′(0)` is the
subgroup `{1, s_{α,0}}` generated by `s_{α,0}` (the finite Weyl group): `s_{α,0}` fixes `0`,
`s_{α,1}` does not.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem fixingParabolicSubgroup_affA1_zero :
    pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 0 =
      Subgroup.zpowers (coxeterSystemAffA1.simple 0) := by
  have h : {b | ((coxeterSystemAffA1.simple b : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) 0 = 0} =
      {0} := by
    ext b
    fin_cases b <;> simp [coxeterSystemAffA1_simple, sA1_apply]
  rw [fixingParabolicSubgroup, h, CoxeterSystem.parabolicSubgroup, Set.image_singleton,
    Subgroup.zpowers_eq_closure]

/-- The widening of `RootPairing.fixingParabolicSubgroup`: at the point `1`, outside
the closed alcove of `S`, the declaration is evaluated (`W′(1) = ⊥`), the condition that
the point lie in the closed alcove fails, and an element `≠ 1` of `W_a` fixes `1` outside `W′(1)`.
See more: Lusztig, *Singularities, character formulas, and a q-analog of weight multiplicities*,
§7, unnumbered (prose after the construction of `M`), p. 220.
Catalogue: rt-def-parabolic-subgroup-w-affine-weyl-group. -/
theorem widening :
    pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 1 = ⊥ ∧
      (¬ ∃ a b : ℚ, ((coxeterSystemAffA1.simple 0 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) a = a ∧
        ((coxeterSystemAffA1.simple 1 : pairingA1.affineWeylGroup) : ℚ ≃ᵃ[ℚ] ℚ) b = b ∧
        (1 : ℚ) ∈ Set.uIcc a b) ∧
      ∃ w : pairingA1.affineWeylGroup, w ≠ 1 ∧ (w : ℚ ≃ᵃ[ℚ] ℚ) 1 = 1 ∧
        w ∉ pairingA1.fixingParabolicSubgroup coxeterSystemAffA1 1 :=
  ⟨fixingParabolicSubgroup_affA1_one, not_mem_closedAlcove_one, sA1 2, sA1_two_fixes_one⟩

end RootPairing.FixingPointWidening
