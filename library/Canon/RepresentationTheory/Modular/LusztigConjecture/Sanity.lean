import Canon.RepresentationTheory.Modular.LusztigConjecture
import Mathlib.LinearAlgebra.Basis.Basic
import Mathlib.Algebra.Polynomial.Expand
import Mathlib.Algebra.Polynomial.Inductions

open RootPairing

namespace LusztigConjectureSanity

/-- `ℤˣ = {1, -1}`. -/
lemma units_int_cases (u : ℤˣ) : u = 1 ∨ u = -1 := Int.units_eq_one_or u

/-- `-1 ≠ 1` in `ℤˣ`. -/
lemma units_neg_one_ne_one : (-1 : ℤˣ) ≠ 1 := by decide

/-- Multiplication `ℤ × ℤ → ℤ` is a perfect pairing. -/
lemma isPerfPair_mul_int : (LinearMap.mul ℤ ℤ).IsPerfPair where
  bijective_left := ⟨fun a b h => by
      simpa only [LinearMap.mul_apply_apply, mul_one] using LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring (by simp only [LinearMap.mul_apply_apply, mul_one])⟩⟩
  bijective_right := ⟨fun a b h => by
      simpa only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one] using
        LinearMap.congr_fun h 1,
    fun f => ⟨f 1, LinearMap.ext_ring
      (by simp only [LinearMap.flip_mul, LinearMap.mul_apply_apply, mul_one])⟩⟩

/-- `u ↦ c u`, `ℤˣ ↪ ℤ`, for `c ≠ 0`. -/
def unitsScale (c : ℤ) (hc : c ≠ 0) : ℤˣ ↪ ℤ :=
  ⟨fun u => c * u, fun _ _ h => Units.ext (mul_left_cancel₀ hc h)⟩

@[simp] lemma unitsScale_apply (c : ℤ) (hc : c ≠ 0) (u : ℤˣ) : unitsScale c hc u = c * u := rfl

/-- The root datum of `SL₂`: `X = Y = ℤ`, roots `±2`, coroots `±1`, indexed by `ℤˣ`. -/
def sl2 : RootPairing ℤˣ ℤ ℤ ℤ where
  toLinearMap := LinearMap.mul ℤ ℤ
  isPerfPair_toLinearMap := isPerfPair_mul_int
  root := unitsScale 2 two_ne_zero
  coroot := unitsScale 1 one_ne_zero
  root_coroot_two u := by rcases units_int_cases u with rfl | rfl <;> simp only [unitsScale_apply,
      Units.val_one, mul_one, LinearMap.mul_apply_apply, Units.val_neg, Int.reduceNeg, mul_neg,
      map_neg, LinearMap.neg_apply, neg_neg]
  reflectionPerm _ := Equiv.neg ℤˣ
  reflectionPerm_root u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceMul, Int.reduceSub, Equiv.neg_apply, Units.val_neg,
        Int.reduceNeg, mul_neg, map_neg, LinearMap.neg_apply, neg_mul, sub_neg_eq_add,
        Int.reduceAdd, neg_neg]
  reflectionPerm_coroot u v := by
    rcases units_int_cases u with rfl | rfl <;> rcases units_int_cases v with rfl | rfl <;>
      simp only [unitsScale_apply, Units.val_one, mul_one, LinearMap.mul_apply_apply,
        Int.zsmul_eq_mul, Int.reduceSub, Equiv.neg_apply, Units.val_neg, Int.reduceNeg, mul_neg,
        sub_neg_eq_add, Int.reduceAdd, neg_neg, map_neg, LinearMap.neg_apply]

lemma sl2_root (u : ℤˣ) : sl2.root u = 2 * u := by simp only [sl2, unitsScale_apply]

lemma sl2_coroot' (u : ℤˣ) (x : ℤ) : sl2.coroot' u x = x * u := by simp only [sl2,
    LinearMap.flip_apply, unitsScale_apply, one_mul, LinearMap.mul_apply_apply]

lemma sl2_pairing (u v : ℤˣ) : sl2.pairing u v = 2 * u * v := by
  rw [← root_coroot_eq_pairing]; simp only [sl2, unitsScale_apply, one_mul,
      LinearMap.mul_apply_apply, mul_assoc]

lemma sl2_reflectionPerm (u v : ℤˣ) : sl2.reflectionPerm u v = -v := rfl

/-- The base `{α}`, `α = 2`, of `sl2`. -/
def sl2Base : sl2.Base where
  support := {1}
  linearIndepOn_root := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true])
  linearIndepOn_coroot := by
    rw [Finset.coe_singleton]; exact LinearIndepOn.singleton (by simp only [sl2, unitsScale_apply,
        Units.val_one, mul_one, ne_eq, one_ne_zero, not_false_eq_true])
  root_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)
  coroot_mem_or_neg_mem u := by
    rcases units_int_cases u with rfl | rfl
    · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], rfl⟩)
    · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp only [Finset.coe_singleton,
        Set.mem_singleton_iff], by simp only [sl2, unitsScale_apply, Units.val_one, mul_one,
        Units.val_neg, Int.reduceNeg, mul_neg, neg_neg]⟩)

lemma sl2Base_isPos_one : sl2Base.IsPos 1 := by
  rw [Base.isPos_iff,
    Base.height_one_of_mem_support (b := sl2Base) (i := 1) (Finset.mem_singleton_self 1)]
  norm_num

lemma sl2Base_not_isPos_neg_one : ¬ sl2Base.IsPos (-1) := by
  rw [Base.isPos_iff, Base.height_eq_sum (b := sl2Base) (f := fun _ => -1) ?_] <;>
    simp only [sl2, sl2Base, Int.reduceNeg, Finset.sum_neg_distrib, Finset.sum_const,
        Finset.card_singleton, Int.nsmul_eq_mul, Nat.cast_one, mul_one, Int.neg_pos, Int.reduceLT,
        not_false_eq_true, unitsScale_apply, Units.val_neg, Units.val_one, mul_neg,
        Int.zsmul_eq_mul, neg_mul, one_mul, Finset.sum_singleton]

lemma sl2Base_isPos_iff (u : ℤˣ) : sl2Base.IsPos u ↔ u = 1 := by
  rcases units_int_cases u with rfl | rfl
  · exact iff_of_true sl2Base_isPos_one rfl
  · exact iff_of_false sl2Base_not_isPos_neg_one units_neg_one_ne_one

lemma sl2Base_filter_isPos {d : DecidablePred sl2Base.IsPos} :
    @Finset.filter ℤˣ sl2Base.IsPos d Finset.univ = {1} := by
  ext u
  rw [Finset.mem_filter, sl2Base_isPos_iff, Finset.mem_singleton]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

lemma sl2_rhoPairing (u : ℤˣ) : sl2Base.rhoPairing u = u := by
  rw [Base.rhoPairing, sl2Base_filter_isPos, Finset.sum_singleton, sl2_pairing]
  rcases units_int_cases u with rfl | rfl <;> norm_num

lemma sl2_shiftedPairing (μ : ℤ) (u : ℤˣ) : sl2Base.shiftedPairing μ u = (μ + 1) * u := by
  rw [Base.shiftedPairing, sl2_coroot', sl2_rhoPairing]; ring

/-- A dot reflection of `sl2` at level `3` is `x ↦ -x - 2 + 6 m u`. -/
lemma sl2_dotGen (u : ℤˣ) (m x : ℤ) :
    sl2.affineReflection u (m * ((3 : ℕ) : ℤ) - sl2Base.rhoPairing u) x = -x - 2 + 6 * (m * u) := by
  rw [affineReflection_apply, reflection_apply, sl2_rhoPairing, sl2_root, sl2_coroot']
  rcases units_int_cases u with rfl | rfl <;>
    simp only [Units.val_one, Units.val_neg, smul_eq_mul, Nat.cast_ofNat] <;> ring

/-- A set of weights stable under every dot reflection `x ↦ -x - 2 + 6k` of `sl2` is
stable under the dot action of `W_3`. -/
lemma sl2_dot_invariant (S : Set ℤ) (hS : ∀ x k : ℤ, -x - 2 + 6 * k ∈ S ↔ x ∈ S)
    {w : ℤ ≃ᵃ[ℤ] ℤ} (hw : w ∈ sl2Base.dotAffineWeylGroup 3) : ∀ x, w x ∈ S ↔ x ∈ S := by
  induction hw using Subgroup.closure_induction with
  | mem w hw =>
    obtain ⟨⟨u, m⟩, rfl⟩ := hw
    intro x
    dsimp only
    rw [sl2_dotGen]
    exact hS x _
  | one => intro x; rfl
  | mul w₁ w₂ _ _ h₁ h₂ => intro x; rw [AffineEquiv.coe_mul, Function.comp_apply, h₁, h₂]
  | inv w _ h =>
    intro x
    rw [← h (w⁻¹ x), AffineEquiv.inv_def, AffineEquiv.apply_symm_apply]

section General

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  [Fintype ι] (b : P.Base)

/-- The dot reflection `s_{β,mp}·ν₀ = ν₀ - (⟨ν₀ + ρ, β^∨⟩ - mp) β` lies in the dot orbit of `ν₀`. -/
theorem dotOrbit_dotReflection (p : ℕ) (ν₀ : M) (β : ι) (m : ℤ) :
    ν₀ - (b.shiftedPairing ν₀ β - m * p) • P.root β ∈ b.dotOrbit p ν₀ := by
  refine ⟨P.affineReflection β (m * p - b.rhoPairing β), Subgroup.subset_closure ⟨(β, m), rfl⟩, ?_⟩
  rw [affineReflection_apply, reflection_apply, Base.shiftedPairing]
  simp only [sub_smul, add_smul]
  abel

/-- If `μ` is the only element of `Γ` in the closed alcove of `ν`, then `ν_Γ = μ`. -/
theorem orbitProjection_eq_of_unique {p : ℕ} {Γ : Set M} {ν μ : M}
    (hμ : μ ∈ Γ ∧ μ ∈ b.dotAlcoveClosure p ν)
    (huniq : ∀ μ', μ' ∈ Γ ∧ μ' ∈ b.dotAlcoveClosure p ν → μ' = μ) :
    b.orbitProjection p Γ ν = μ := by
  have h : ∃! μ, μ ∈ Γ ∧ μ ∈ b.dotAlcoveClosure p ν := ⟨μ, hμ, huniq⟩
  rw [Base.orbitProjection, dif_pos h]
  exact huniq _ h.exists.choose_spec

/-- Degenerate case: projecting to the empty set returns the weight itself. -/
theorem orbitProjection_empty (p : ℕ) (ν : M) : b.orbitProjection p ∅ ν = ν := by
  rw [Base.orbitProjection, dif_neg]
  rintro ⟨μ, ⟨h, _⟩, _⟩
  exact h

open scoped Classical in
/-- At level `p = 1` every positive root has a wall through every weight: `N_ν = |R⁺|`. -/
theorem wallCount_one (ν : M) : b.wallCount 1 ν = (Finset.univ.filter b.IsPos).card := by
  rw [Base.wallCount]
  congr 1
  ext β
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Nat.cast_one, one_dvd, and_true]

/-- The orbit invariant of a one-point set is the wall count of its point. -/
theorem orbitWallCount_singleton (p : ℕ) (ν : M) : b.orbitWallCount p {ν} = b.wallCount p ν := by
  rw [Base.orbitWallCount, Set.image_singleton, csInf_singleton]

/-- For `ν` on no wall, `o(ν, Γ) + u(ν, Γ) = N_{ν_Γ}`: every wall through `ν_Γ` has `ν` on one
side. -/
theorem wallsBelow_add_wallsAbove (p : ℕ) (Γ : Set M) (ν : M)
    (hν : ∀ β, b.IsPos β → ¬ (p : ℤ) ∣ b.shiftedPairing ν β) :
    b.wallsBelow p Γ ν + b.wallsAbove p Γ ν = b.wallCount p (b.orbitProjection p Γ ν) := by
  classical
  rw [Base.wallsBelow, Base.wallsAbove, Base.wallCount,
    ← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun β => b.IsPos β ∧
      (p : ℤ) ∣ b.shiftedPairing (b.orbitProjection p Γ ν) β)
      (fun β => b.shiftedPairing (b.orbitProjection p Γ ν) β < b.shiftedPairing ν β),
    Finset.filter_filter, Finset.filter_filter]
  refine congrArg₂ (· + ·) (congrArg Finset.card ?_) (congrArg Finset.card ?_)
  · ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact and_assoc.symm
  · ext β
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
    constructor
    · rintro ⟨hA, hD, hlt⟩
      exact ⟨⟨hA, hD⟩, hlt.le⟩
    · rintro ⟨⟨hA, hD⟩, hle⟩
      refine ⟨hA, hD, lt_of_le_of_ne hle fun heq => hν β hA ?_⟩
      rw [heq]
      exact hD

/-- Degenerate `Γ = ∅`: the projection takes its junk value `λ↑ = λ`, and no wall through `λ`
has `λ` strictly on one side, so `o(λ, ∅) = u(λ, ∅) = 0`. -/
theorem wallsBelow_wallsAbove_empty (p : ℕ) (ν : M) :
    b.wallsBelow p ∅ ν = 0 ∧ b.wallsAbove p ∅ ν = 0 := by
  classical
  simp only [Base.wallsBelow, Base.wallsAbove, orbitProjection_empty, lt_self_iff_false,
    and_false, Finset.filter_false, Finset.card_empty, and_self]

end General

/-- `s_{α,3}·0 = 4` lies in the dot orbit of `0` at level `3`, and `2` (in it for the level-`1`
group) does not. -/
theorem sl2_dotOrbit : (4 : ℤ) ∈ sl2Base.dotOrbit 3 0 ∧ (2 : ℤ) ∉ sl2Base.dotOrbit 3 0 := by
  refine ⟨?_, ?_⟩
  · have h := dotOrbit_dotReflection sl2Base 3 (0 : ℤ) 1 1
    rw [sl2_shiftedPairing, sl2_root] at h
    convert h using 1
    norm_num
  · rintro ⟨w, hw, hw2⟩
    have h := sl2_dot_invariant {x | x % 6 = 0 ∨ x % 6 = 4}
      (by intro x k; simp only [Set.mem_ofPred_eq]; omega) hw 0
    rw [hw2] at h
    have h0 : (0 : ℤ) ∈ {x : ℤ | x % 6 = 0 ∨ x % 6 = 4} := Or.inl rfl
    have h2 := h.2 h0
    simp only [Set.mem_ofPred_eq] at h2
    omega

/-- Membership in the closed dot alcove of `sl2` at level `3`. -/
lemma sl2_mem_dotAlcoveClosure (ν μ : ℤ) : μ ∈ sl2Base.dotAlcoveClosure 3 ν ↔
    ∀ n : ℤ, (ν + 1 < n * 3 → μ + 1 ≤ n * 3) ∧ (n * 3 < ν + 1 → n * 3 ≤ μ + 1) := by
  constructor
  · intro h n
    simpa [sl2_shiftedPairing] using h 1 n
  · intro h α n
    rcases units_int_cases α with rfl | rfl
    · simpa [sl2_shiftedPairing] using h n
    · obtain ⟨h1, h2⟩ := h (-n)
      simp only [sl2_shiftedPairing, Units.val_neg, Units.val_one, mul_neg, mul_one,
        Nat.cast_ofNat]
      constructor
      · intro hlt; have := h2 (by linarith); linarith
      · intro hlt; have := h1 (by linarith); linarith

/-- The closed dot alcove of `0` for `SL₂` at `p = 3` is `[-1, 2]` (walls `⟨x + ρ, α^∨⟩ ∈ 3ℤ`). -/
theorem sl2_dotAlcoveClosure_zero : sl2Base.dotAlcoveClosure 3 (0 : ℤ) = Set.Icc (-1) 2 := by
  ext μ
  rw [sl2_mem_dotAlcoveClosure, Set.mem_Icc]
  constructor
  · intro h
    have h1 := (h 0).2 (by norm_num)
    have h2 := (h 1).1 (by norm_num)
    omega
  · rintro ⟨h1, h2⟩ n
    constructor <;> intro h <;> omega

/-- For `Γ = {x ≡ 5 (mod 6)}` (the dot orbit of `-ρ`): `0_Γ = -1` and `4_Γ = 5`. -/
theorem sl2_orbitProjection :
    sl2Base.orbitProjection 3 {x : ℤ | x % 6 = 5} 0 = -1 ∧
      sl2Base.orbitProjection 3 {x : ℤ | x % 6 = 5} 4 = 5 := by
  constructor
  · apply orbitProjection_eq_of_unique
    · refine ⟨(by norm_num : (-1 : ℤ) % 6 = 5), ?_⟩
      rw [sl2_mem_dotAlcoveClosure]
      intro n
      constructor <;> intro h <;> omega
    · rintro μ ⟨hΓ, hcl⟩
      rw [sl2_mem_dotAlcoveClosure] at hcl
      have h1 := (hcl 0).2 (by norm_num)
      have h2 := (hcl 1).1 (by norm_num)
      simp only [Set.mem_ofPred_eq] at hΓ
      omega
  · apply orbitProjection_eq_of_unique
    · refine ⟨(by norm_num : (5 : ℤ) % 6 = 5), ?_⟩
      rw [sl2_mem_dotAlcoveClosure]
      intro n
      constructor <;> intro h <;> omega
    · rintro μ ⟨hΓ, hcl⟩
      rw [sl2_mem_dotAlcoveClosure] at hcl
      have h1 := (hcl 1).2 (by norm_num)
      have h2 := (hcl 2).1 (by norm_num)
      simp only [Set.mem_ofPred_eq] at hΓ
      omega

/-- A weight of `sl2` on a wall (`3 ∣ y + 1`) has `N_y = 1`. -/
lemma sl2_wallCount_eq_one (y : ℤ) (h : (3 : ℤ) ∣ y + 1) : sl2Base.wallCount 3 y = 1 := by
  rw [Base.wallCount, Finset.card_eq_one]
  refine ⟨1, ?_⟩
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
    sl2Base_isPos_iff, sl2_shiftedPairing]
  constructor
  · exact fun h => h.1
  · rintro rfl
    simpa using h

/-- `N_{-ρ} = 1` and `N_0 = 0` for `SL₂` at `p = 3` (only positive roots count). -/
theorem sl2_wallCount : sl2Base.wallCount 3 (-1) = 1 ∧ sl2Base.wallCount 3 0 = 0 := by
  classical
  refine ⟨sl2_wallCount_eq_one _ (by norm_num), ?_⟩
  rw [Base.wallCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  rw [sl2Base_isPos_iff, sl2_shiftedPairing]
  rintro ⟨rfl, h⟩
  simp only [Nat.cast_ofNat, Units.val_one, zero_add, mul_one] at h
  omega

/-- `N_Γ = 1` for the dot orbit `Γ` of `-ρ`, each of whose points lies on one wall. -/
theorem sl2_orbitWallCount : sl2Base.orbitWallCount 3 (sl2Base.dotOrbit 3 (-1)) = 1 := by
  have himg : sl2Base.wallCount 3 '' sl2Base.dotOrbit 3 (-1) = {1} := by
    ext k
    simp only [Set.mem_image, Set.mem_singleton_iff]
    constructor
    · rintro ⟨y, ⟨w, hw, rfl⟩, rfl⟩
      have h5 := (sl2_dot_invariant {x | x % 6 = 5}
        (by intro x k; simp only [Set.mem_ofPred_eq]; omega) hw (-1)).2
        (by norm_num : (-1 : ℤ) % 6 = 5)
      simp only [Set.mem_ofPred_eq] at h5
      exact sl2_wallCount_eq_one _ (by omega)
    · rintro rfl
      exact ⟨-1, ⟨1, one_mem _, rfl⟩, sl2_wallCount.1⟩
  rw [Base.orbitWallCount, himg, csInf_singleton]

/-- For `SL₂`, `p = 3`, `Γ = W_3·(-ρ)`: `o(0) = 1`, `u(0) = 0` (`0` lies above the wall through
`0_Γ = -1`), and `r(4) = -1` (`4` lies below the wall through `4_Γ = 5`). -/
theorem sl2_hyperplaneCounts :
    sl2Base.wallsBelow 3 {x : ℤ | x % 6 = 5} 0 = 1 ∧
      sl2Base.wallsAbove 3 {x : ℤ | x % 6 = 5} 0 = 0 ∧
        sl2Base.wallDefect 3 {x : ℤ | x % 6 = 5} 4 = -1 := by
  classical
  obtain ⟨h0, h4⟩ := sl2_orbitProjection
  have hb : sl2Base.wallsBelow 3 {x : ℤ | x % 6 = 5} 4 = 0 := by
    rw [Base.wallsBelow, h4, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rw [sl2Base_isPos_iff]
    rintro ⟨rfl, _, h⟩
    simp [sl2_shiftedPairing] at h
  have ha : sl2Base.wallsAbove 3 {x : ℤ | x % 6 = 5} 4 = 1 := by
    rw [Base.wallsAbove, h4, Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      sl2Base_isPos_iff, sl2_shiftedPairing]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, ⟨2, by norm_num⟩, by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Base.wallsBelow, h0, Finset.card_eq_one]
    refine ⟨1, ?_⟩
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      sl2Base_isPos_iff, sl2_shiftedPairing]
    constructor
    · exact fun h => h.1
    · rintro rfl
      exact ⟨rfl, by simp, by simp⟩
  · rw [Base.wallsAbove, h0, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro u _
    rw [sl2Base_isPos_iff]
    rintro ⟨rfl, _, h⟩
    simp [sl2_shiftedPairing] at h
  · rw [Base.wallDefect, hb, ha]
    norm_num

/-- The shifted free module `S(r)` (`S(r)_n = S_{n-r}`, basis `{1}` in degree `r`) has graded rank
`t^{-r}`, as AJS §15.11 prescribes (`rk(M(r)) = t^{-r} rk M`, `rk S = 1`). -/
theorem gradedRank_shift {S : Type*} [CommRing S] (𝒜 : ℤ → AddSubgroup S) (r : ℤ) :
    (⟨Module.Basis.singleton Unit S, fun _ => r, fun n x => by
        simp only [Module.Basis.singleton_repr, forall_const]⟩ :
      GradedBasis Unit 𝒜 (fun n => 𝒜 (n - r))).gradedRank = LaurentPolynomial.T (-r) := by
  simp [GradedBasis.gradedRank]

/-- Raising every basis degree by `r` multiplies the graded rank by `t^{-r}`. -/
theorem gradedRank_degree_add {κ S M M' : Type*} [Fintype κ] [CommRing S] [AddCommGroup M]
    [Module S M] [AddCommGroup M'] [Module S M'] {𝒜 : ℤ → AddSubgroup S}
    {𝓜 : ℤ → AddSubgroup M} {𝓜' : ℤ → AddSubgroup M'} (B : GradedBasis κ 𝒜 𝓜)
    (B' : GradedBasis κ 𝒜 𝓜') (r : ℤ) (h : ∀ i, B'.degree i = B.degree i + r) :
    B'.gradedRank = LaurentPolynomial.T (-r) * B.gradedRank := by
  rw [GradedBasis.gradedRank, GradedBasis.gradedRank, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h, ← LaurentPolynomial.T_add]
  congr 1
  ring

/-- Degenerate: a graded basis indexed by `Empty` (the zero module) has graded rank `0`. -/
theorem gradedRank_empty {S M : Type*} [CommRing S] [AddCommGroup M] [Module S M]
    {𝒜 : ℤ → AddSubgroup S} {𝓜 : ℤ → AddSubgroup M} (B : GradedBasis Empty 𝒜 𝓜) :
    B.gradedRank = 0 := by
  simp only [GradedBasis.gradedRank, Finset.univ_eq_empty, Finset.sum_empty]

namespace InvariantsModel

open Polynomial

/-- The grading of `ℚ[X]` with `X` in degree `w`: the `n`-th piece is spanned by the monomials
`X^m` with `w m = n`. -/
def grading (w : ℕ) (n : ℤ) : AddSubgroup ℚ[X] where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → (w : ℤ) * m = n}
  zero_mem' := fun m h => absurd (coeff_zero m) h
  add_mem' := by
    intro f g hf hg m h
    rw [coeff_add] at h
    by_cases h' : f.coeff m = 0
    · rw [h', zero_add] at h
      exact hg m h
    · exact hf m h'
  neg_mem' := by
    intro f hf m h
    rw [coeff_neg, neg_ne_zero] at h
    exact hf m h

theorem mem_grading (w : ℕ) (n : ℤ) (f : ℚ[X]) :
    f ∈ grading w n ↔ ∀ m, f.coeff m ≠ 0 → (w : ℤ) * m = n := Iff.rfl

/-- `S_k = ℚ[α]`, as a type synonym of `ℚ[X]` (`X = α`) carrying the `S_k^W`-action. -/
def Sk : Type := ℚ[X]

noncomputable instance instAddCommGroupSk : AddCommGroup Sk :=
  inferInstanceAs (AddCommGroup ℚ[X])

/-- `f ∈ S_k^W = ℚ[X]` (`X = α²`) acts on `S_k` by multiplication with `f(α²)`. -/
noncomputable instance instModuleSk : Module ℚ[X] Sk :=
  letI : Module ℚ[X] Sk := inferInstanceAs (Module ℚ[X] ℚ[X])
  Module.compHom Sk (expand ℚ 2 : ℚ[X] →ₐ[ℚ] ℚ[X]).toRingHom

/-- The grading of `S_k^W = ℚ[α²]`: `α²` in degree `4`. -/
def gradingInv (n : ℤ) : AddSubgroup ℚ[X] := grading 4 n

/-- The grading of `S_k = ℚ[α]`: `α` in degree `2`. -/
def gradingSk (n : ℤ) : AddSubgroup Sk := grading 2 n

/-- `(f, g) ↦ f(α²) + α g(α²)`. -/
noncomputable def combine (v : Fin 2 → ℚ[X]) : ℚ[X] := expand ℚ 2 (v 0) + X * expand ℚ 2 (v 1)

/-- `p ↦ (f, g)` with `p = f(α²) + α g(α²)`: the even and the odd part of `p`. -/
noncomputable def split (p : ℚ[X]) : Fin 2 → ℚ[X] := ![contract 2 p, contract 2 (divX p)]

/-- Coefficients of `f(α²) + α g(α²)` in even degree. -/
theorem coeff_combine_even (v : Fin 2 → ℚ[X]) (j : ℕ) :
    (combine v).coeff (2 * j) = (v 0).coeff j := by
  rw [combine, coeff_add, coeff_expand two_pos, if_pos (dvd_mul_right 2 j),
    Nat.mul_div_cancel_left j two_pos]
  rcases j with _ | j
  · rw [mul_zero, coeff_X_mul_zero, add_zero]
  · rw [show 2 * (j + 1) = (2 * j + 1) + 1 by ring, coeff_X_mul, coeff_expand two_pos,
      if_neg (by omega), add_zero]

/-- Coefficients of `f(α²) + α g(α²)` in odd degree. -/
theorem coeff_combine_odd (v : Fin 2 → ℚ[X]) (j : ℕ) :
    (combine v).coeff (2 * j + 1) = (v 1).coeff j := by
  rw [combine, coeff_add, coeff_X_mul, coeff_expand two_pos, coeff_expand two_pos,
    if_neg (by omega), if_pos (dvd_mul_right 2 j), Nat.mul_div_cancel_left j two_pos, zero_add]

theorem coeff_split_zero (p : ℚ[X]) (j : ℕ) : (split p 0).coeff j = p.coeff (2 * j) := by
  rw [split, Matrix.cons_val_zero, coeff_contract two_ne_zero, mul_comm]

theorem coeff_split_one (p : ℚ[X]) (j : ℕ) : (split p 1).coeff j = p.coeff (2 * j + 1) := by
  rw [split, Matrix.cons_val_one, Matrix.cons_val_fin_one, coeff_contract two_ne_zero,
    coeff_divX, mul_comm]

theorem split_combine (v : Fin 2 → ℚ[X]) : split (combine v) = v := by
  funext i
  fin_cases i <;> ext j
  · rw [Fin.zero_eta, coeff_split_zero, coeff_combine_even]
  · rw [Fin.mk_one, coeff_split_one, coeff_combine_odd]

theorem combine_split (p : ℚ[X]) : combine (split p) = p := by
  ext k
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
  · rw [coeff_combine_even, coeff_split_zero]
  · rw [coeff_combine_odd, coeff_split_one]

theorem combine_add (v w : Fin 2 → ℚ[X]) : combine (v + w) = combine v + combine w := by
  simp only [combine, Pi.add_apply, map_add]
  ring

theorem combine_smul (f : ℚ[X]) (v : Fin 2 → ℚ[X]) :
    combine (f • v) = expand ℚ 2 f * combine v := by
  simp only [combine, Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- The coordinates of `S_k` over `S_k^W`: `p = f(α²) + α g(α²)` goes to `(f, g)`. -/
noncomputable def coords : Sk ≃ₗ[ℚ[X]] (Fin 2 → ℚ[X]) :=
  LinearEquiv.symm
  { toFun := fun v => (combine v : Sk)
    map_add' := combine_add
    map_smul' := fun f v => combine_smul f v
    invFun := fun p => split p
    left_inv := split_combine
    right_inv := combine_split }

/-- The grading law for the decomposition `p = f(α²) + α g(α²)`. -/
theorem mem_grading_iff_split (n : ℤ) (p : ℚ[X]) :
    p ∈ grading 2 n ↔ ∀ i, split p i ∈ grading 4 (n - (![0, 2] : Fin 2 → ℤ) i) := by
  simp only [Fin.forall_fin_two, mem_grading, coeff_split_zero, coeff_split_one, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  constructor
  · intro h
    refine ⟨fun m hm => ?_, fun m hm => ?_⟩
    · have := h _ hm
      push_cast at this
      omega
    · have := h _ hm
      push_cast at this
      omega
  · rintro ⟨h0, h1⟩ k hk
    obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' k
    · have := h0 j hk
      push_cast
      omega
    · have := h1 j hk
      push_cast
      omega

end InvariantsModel

/-- `S_k = ℚ[α]` (`α` in degree `2`) as a free graded module over `S_k^W = ℚ[α²]` (`α²` in degree
`4`), with homogeneous basis `{1, α}` in degrees `0` and `2`: `S = S^W ⊕ α S^W`, so
`S_k ≅ S_k^W ⊕ S_k^W(2)`.

AJS §15.11, p. 203, defines graded free `S_k`-modules and their graded rank in general; this
example is not in AJS. It applies the definition with the graded polynomial ring `S_k^W` in the
role of `S_k`: the rank-one case of Chevalley's theorem that `S` is free over `S^W`. For this
example the following are proved below: `invariants_gradedBasis_degrees` (every graded basis
has exactly one vector in degree `0`, one in degree `2`, and no other),
`invariants_gradedRank_unique` (`rk = 1 + t⁻²` for every finite graded basis) and
`invariants_gradedBasis_card` (rank two: neither the zero module nor some `S(r)`).
Catalogue: rt-def-graded-rank-free-graded-s-k-module. -/
noncomputable def invariantsGradedBasis_prepWitness :
    GradedBasis (Fin 2) InvariantsModel.gradingInv InvariantsModel.gradingSk where
  basis := Module.Basis.ofEquivFun InvariantsModel.coords
  degree := ![0, 2]
  mem_iff n p := InvariantsModel.mem_grading_iff_split n p

/-- The graded rank of `S_k` over `S_k^W` is `1 + t⁻²` (the model is neither empty nor of rank
one). Catalogue: rt-def-graded-rank-free-graded-s-k-module. -/
theorem invariantsGradedBasis_prepWitness_gradedRank :
    invariantsGradedBasis_prepWitness.gradedRank = 1 + LaurentPolynomial.T (-2) := by
  simp [GradedBasis.gradedRank, invariantsGradedBasis_prepWitness, Fin.sum_univ_two,
    LaurentPolynomial.T_zero]

/-- The dot orbit of `1` for the `SL₂` datum written out (`sl2Base`) at level `3` is
`{x ≡ 1, 3 (mod 6)}`, so it misses `5 = s_{α,3}(1)` for the LINEAR reflection. Catches a group
generated by linear affine reflections. Catalogue: rt-def-regular-orbit-k. -/
theorem sl2_five_not_mem_dotOrbit_one_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    (5 : ℤ) ∉ b.dotOrbit 3 1 := by
  show (5 : ℤ) ∉ sl2Base.dotOrbit 3 1
  rintro ⟨w, hw, hw5⟩
  have h := sl2_dot_invariant {x | x % 6 = 1 ∨ x % 6 = 3}
    (by intro x k; simp only [Set.mem_ofPred_eq]; omega) hw 1
  rw [hw5] at h
  have h5 := h.2 (Or.inl rfl)
  simp only [Set.mem_ofPred_eq] at h5
  omega

/-- `2` is not in the level-`3` dot orbit of `0` (`sl2_dotOrbit`, with the `SL₂` datum written out).
Catches the level-`1` generators `s_{β,m}`. Catalogue: rt-def-regular-orbit-k. -/
theorem sl2_two_not_mem_dotOrbit_zero_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    (2 : ℤ) ∉ b.dotOrbit 3 0 := by
  exact sl2_dotOrbit.2

/-- `3` is not in the closed dot alcove `[-1, 2]` of `0` (`sl2_dotAlcoveClosure_zero`, with the
`SL₂` datum written out). Catches linear alcoves (walls `⟨ν, α^∨⟩ ∈ 3ℤ`, where `0` lies on a
wall and its closed alcove is `[-3, 3]`). Catalogue: rt-not-projection-regular-orbit-good-orbit. -/
theorem sl2_three_not_mem_dotAlcoveClosure_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    (3 : ℤ) ∉ b.dotAlcoveClosure 3 0 := by
  show (3 : ℤ) ∉ sl2Base.dotAlcoveClosure 3 0
  rw [sl2_dotAlcoveClosure_zero, Set.mem_Icc]
  omega

/-- `0_Γ = -1` for `Γ = {x ≡ 5 (mod 6)}` (`sl2_orbitProjection`, with the `SL₂` datum written out).
Catches a projection that forgets `Γ` (the closed alcove `[-1, 2]` of `0` has no unique point).
Catalogue: rt-not-projection-regular-orbit-good-orbit. -/
theorem sl2_orbitProjection_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    b.orbitProjection 3 {x : ℤ | x % 6 = 5} 0 = -1 := by
  exact sl2_orbitProjection.1

/-- At level `1` every positive root has a wall through `0`: `N_0 = |R⁺| = 1` for the `SL₂` datum
written out. Catches a count over all roots (which gives `2`).
Catalogue: rt-def-wall-count-invariant-n-orbit-invariant-n. -/
theorem sl2_wallCount_level_one_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    b.wallCount 1 0 = 1 := by
  show sl2Base.wallCount 1 0 = 1
  rw [wallCount_one, sl2Base_filter_isPos, Finset.card_singleton]

/-- `N_{{-1}} = 1 ≠ 0 = N_{{0}}` for the `SL₂` datum written out at level `3`: the orbit invariant
depends on the set. Catches an invariant read off a fixed orbit.
Catalogue: rt-def-wall-count-invariant-n-orbit-invariant-n. -/
theorem sl2_orbitWallCount_ne_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    b.orbitWallCount 3 {-1} ≠ b.orbitWallCount 3 {0} := by
  show sl2Base.orbitWallCount 3 {-1} ≠ sl2Base.orbitWallCount 3 {0}
  rw [orbitWallCount_singleton, orbitWallCount_singleton, sl2_wallCount.1, sl2_wallCount.2]
  decide

/-- `o(0, Γ) = 1 ≠ 0 = u(0, Γ)` for `Γ = {x ≡ 5 (mod 6)}` (`sl2_hyperplaneCounts`, with the `SL₂`
datum written out). Catches `o` counting `λ < H` (then `o = u`).
Catalogue: rt-def-hyperplane-counting-functions-o-u-r. -/
theorem sl2_wallsBelow_ne_wallsAbove_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    b.wallsBelow 3 {x : ℤ | x % 6 = 5} 0 ≠ b.wallsAbove 3 {x : ℤ | x % 6 = 5} 0 := by
  show sl2Base.wallsBelow 3 {x : ℤ | x % 6 = 5} 0 ≠
    sl2Base.wallsAbove 3 {x : ℤ | x % 6 = 5} 0
  rw [sl2_hyperplaneCounts.1, sl2_hyperplaneCounts.2.1]
  decide

/-- For `Γ = {1}` (off every wall) `0_Γ = 1` lies on no wall, so `u(0, Γ) = 0` although `0` lies
below `1` along `α`. Catches `u` without the condition `λ↑ ∈ H`.
Catalogue: rt-def-hyperplane-counting-functions-o-u-r. -/
theorem sl2_wallsAbove_off_wall_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    b.wallsAbove 3 {1} 0 = 0 := by
  show sl2Base.wallsAbove 3 {1} 0 = 0
  classical
  have hp : sl2Base.orbitProjection 3 {1} 0 = 1 := orbitProjection_eq_of_unique _
    ⟨Set.mem_singleton _, by
      rw [sl2_mem_dotAlcoveClosure]; intro n; constructor <;> intro h <;> omega⟩
    fun μ h => h.1
  rw [Base.wallsAbove, hp, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro u _
  rw [sl2Base_isPos_iff, sl2_shiftedPairing, sl2_shiftedPairing]
  rintro ⟨rfl, h, _⟩
  simp only [Units.val_one, mul_one, Nat.cast_ofNat] at h
  omega

/-- For `Γ = {-1}`: `0_Γ = -1` and `r(0, Γ) = o - u = 1 - 0 = 1` for the `SL₂` datum written out.
Catches the sign `r = u - o`. Catalogue: rt-def-hyperplane-counting-functions-o-u-r. -/
theorem sl2_wallDefect_singleton_explicit :
    let P : RootPairing ℤˣ ℤ ℤ ℤ :=
      { toLinearMap := LinearMap.mul ℤ ℤ
        isPerfPair_toLinearMap :=
          ⟨⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩,
            ⟨fun a b h => by simpa using LinearMap.congr_fun h 1,
              fun f => ⟨f 1, LinearMap.ext_ring (by simp)⟩⟩⟩
        root := ⟨fun u => 2 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ two_ne_zero h)⟩
        coroot := ⟨fun u => 1 * (u : ℤ),
          fun u v h => Units.ext (mul_left_cancel₀ one_ne_zero h)⟩
        root_coroot_two := fun u => show 2 * (u : ℤ) * (1 * (u : ℤ)) = 2 by
          rcases Int.units_eq_one_or u with rfl | rfl <;> decide
        reflectionPerm := fun _ => Equiv.neg ℤˣ
        reflectionPerm_root := fun u v =>
          show 2 * (v : ℤ) - (2 * (v : ℤ) * (1 * (u : ℤ))) • (2 * (u : ℤ)) =
              2 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide
        reflectionPerm_coroot := fun u v =>
          show 1 * (v : ℤ) - (2 * (u : ℤ) * (1 * (v : ℤ))) • (1 * (u : ℤ)) =
              1 * ((-v : ℤˣ) : ℤ) by
            rcases Int.units_eq_one_or u with rfl | rfl <;>
              rcases Int.units_eq_one_or v with rfl | rfl <;> decide }
    let b : P.Base :=
      { support := {1}
        linearIndepOn_root := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (2 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        linearIndepOn_coroot := by
          rw [Finset.coe_singleton]
          exact LinearIndepOn.singleton (show (1 : ℤ) * ((1 : ℤˣ) : ℤ) ≠ 0 by decide)
        root_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (2 : ℤ) * ((1 : ℤˣ) : ℤ) = -(2 * ((-1 : ℤˣ) : ℤ)) by decide⟩)
        coroot_mem_or_neg_mem := fun u => by
          rcases Int.units_eq_one_or u with rfl | rfl
          · exact Or.inl (AddSubmonoid.subset_closure ⟨1, by simp, rfl⟩)
          · exact Or.inr (AddSubmonoid.subset_closure ⟨1, by simp,
            show (1 : ℤ) * ((1 : ℤˣ) : ℤ) = -(1 * ((-1 : ℤˣ) : ℤ)) by decide⟩) }
    b.wallDefect 3 {-1} 0 = 1 := by
  show sl2Base.wallDefect 3 {-1} 0 = 1
  have hp : sl2Base.orbitProjection 3 {-1} 0 = -1 := orbitProjection_eq_of_unique _
    ⟨Set.mem_singleton _, by
      rw [sl2_mem_dotAlcoveClosure]; intro n; constructor <;> intro h <;> omega⟩
    fun μ h => h.1
  have hb : sl2Base.wallsBelow 3 {-1} 0 = sl2Base.wallsBelow 3 {x : ℤ | x % 6 = 5} 0 := by
    rw [Base.wallsBelow, Base.wallsBelow, hp, sl2_orbitProjection.1]
  have ha : sl2Base.wallsAbove 3 {-1} 0 = sl2Base.wallsAbove 3 {x : ℤ | x % 6 = 5} 0 := by
    rw [Base.wallsAbove, Base.wallsAbove, hp, sl2_orbitProjection.1]
  rw [Base.wallDefect, hb, ha, sl2_hyperplaneCounts.1, sl2_hyperplaneCounts.2.1]
  norm_num

/-- `ℤ` as a free graded `ℤ`-module (trivial grading) with its basis vector in degree `1` has graded
rank `t⁻¹` (AJS §15.11: `rk S(r) = t^{-r}`). Catches Fiebig's convention `Σ t^{deg}`.
Catalogue: rt-def-graded-rank-free-graded-s-k-module. -/
theorem gradedRank_int_explicit :
    (⟨Module.Basis.singleton Unit ℤ, fun _ => 1, fun _ x => by simp⟩ :
      GradedBasis Unit (fun _ : ℤ => (⊤ : AddSubgroup ℤ))
        (fun _ : ℤ => (⊤ : AddSubgroup ℤ))).gradedRank = LaurentPolynomial.T (-1) := by
  simp [GradedBasis.gradedRank]

namespace InvariantsModel

open Polynomial

/-- A nonzero element of `grading 2 n` is a monomial `c X^m` with `c ≠ 0` and `2 m = n`. -/
theorem eq_C_mul_X_pow_of_mem_grading_two {n : ℤ} {p : ℚ[X]} (hp : p ∈ grading 2 n)
    (h0 : p ≠ 0) : ∃ m : ℕ, 2 * (m : ℤ) = n ∧ p.coeff m ≠ 0 ∧ p = C (p.coeff m) * X ^ m := by
  obtain ⟨m, hm⟩ : ∃ m, p.coeff m ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Polynomial.ext fun m => by rw [h m, coeff_zero])
  have hmn : ((2 : ℕ) : ℤ) * m = n := hp m hm
  refine ⟨m, by exact_mod_cast hmn, hm, Polynomial.ext fun k => ?_⟩
  rw [coeff_C_mul_X_pow]
  split_ifs with hk
  · rw [hk]
  · by_contra hne
    have hkn : ((2 : ℕ) : ℤ) * k = n := hp k hne
    push_cast at hkn hmn
    omega

/-- A nonzero element of `grading 4 n` forces `n ∈ 4ℕ`. -/
theorem exists_of_mem_grading_four {n : ℤ} {q : ℚ[X]} (hq : q ∈ grading 4 n) (h0 : q ≠ 0) :
    ∃ k : ℕ, 4 * (k : ℤ) = n := by
  obtain ⟨k, hk⟩ : ∃ k, q.coeff k ≠ 0 := by
    by_contra h
    push Not at h
    exact h0 (Polynomial.ext fun k => by rw [h k, coeff_zero])
  exact ⟨k, by exact_mod_cast hq k hk⟩

/-- `α^ε` is homogeneous of degree `2ε`. -/
theorem X_pow_mem_grading_two (ε : ℕ) : (X ^ ε : ℚ[X]) ∈ grading 2 (2 * ε) := by
  intro m hm
  rw [coeff_X_pow] at hm
  split_ifs at hm with h
  · subst h
    push_cast
    ring
  · exact absurd rfl hm

end InvariantsModel

open Polynomial in
/-- Every vector `e_i` of a graded basis of `S_k` over `S_k^W` lies in `(S_k)_{d_i}`. -/
theorem invariants_basis_mem_gradingSk {κ : Type*}
    (B : GradedBasis κ InvariantsModel.gradingInv InvariantsModel.gradingSk) (i : κ) :
    B.basis i ∈ InvariantsModel.gradingSk (B.degree i) := by
  classical
  rw [B.mem_iff]
  intro j
  rw [Module.Basis.repr_self, Finsupp.single_apply]
  split_ifs with hij
  · subst hij
    rw [sub_self]
    intro m hm
    rw [coeff_one] at hm
    split_ifs at hm with h
    · subst h
      simp
    · exact absurd rfl hm
  · exact zero_mem _

open Polynomial in
/-- In a graded basis of `S_k` over `S_k^W`, the `α^ε`-coordinate (`ε ∈ {0, 1}`) is nonzero only
at basis vectors of degree `2ε`. -/
theorem invariants_degree_eq_of_repr_ne_zero {κ : Type*}
    (B : GradedBasis κ InvariantsModel.gradingInv InvariantsModel.gradingSk) {ε : ℕ}
    (hε : ε < 2) {j : κ} (h : B.basis.repr (X ^ ε : ℚ[X]) j ≠ 0) : B.degree j = 2 * ε := by
  have h1 := (B.mem_iff (2 * (ε : ℤ)) (X ^ ε : ℚ[X])).1
    (InvariantsModel.X_pow_mem_grading_two ε) j
  obtain ⟨k, hk⟩ := InvariantsModel.exists_of_mem_grading_four h1 h
  obtain ⟨m, hm, -⟩ := InvariantsModel.eq_C_mul_X_pow_of_mem_grading_two
    (invariants_basis_mem_gradingSk B j) (B.basis.ne_zero j)
  omega

open Polynomial in
/-- Every vector `e_i = c α^m` of a graded basis of `S_k` over `S_k^W` is `(c α^{2k}) • α^ε`, so
the `α^ε`-coordinates are supported at `i` alone. -/
theorem invariants_repr_X_pow_single {κ : Type*}
    (B : GradedBasis κ InvariantsModel.gradingInv InvariantsModel.gradingSk) (i : κ) :
    ∃ ε < 2, B.basis.repr (X ^ ε : ℚ[X]) i ≠ 0 ∧
      ∀ j, j ≠ i → B.basis.repr (X ^ ε : ℚ[X]) j = 0 := by
  obtain ⟨m, -, hc, hp⟩ := InvariantsModel.eq_C_mul_X_pow_of_mem_grading_two
    (invariants_basis_mem_gradingSk B i) (B.basis.ne_zero i)
  set c := Polynomial.coeff (B.basis i) m
  have hq : (C c * X ^ (m / 2) : ℚ[X]) ≠ 0 := mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ X_ne_zero)
  obtain ⟨x, hx⟩ : ∃ x : InvariantsModel.Sk, x = (X ^ (m % 2) : ℚ[X]) := ⟨_, rfl⟩
  have hsm : B.basis i = (C c * X ^ (m / 2)) • x := by
    subst hx
    have key : expand ℚ 2 (C c * X ^ (m / 2)) * X ^ (m % 2) = (C c * X ^ m : ℚ[X]) := by
      rw [map_mul, expand_C, map_pow, expand_X, mul_assoc, ← pow_mul, ← pow_add,
        Nat.div_add_mod]
    change (B.basis i : ℚ[X]) = expand ℚ 2 (C c * X ^ (m / 2)) * X ^ (m % 2)
    exact hp.trans key.symm
  have hrel := congrArg B.basis.repr hsm
  rw [LinearEquiv.map_smul, Module.Basis.repr_self] at hrel
  subst hx
  refine ⟨m % 2, Nat.mod_lt _ two_pos, fun h => ?_, fun j hj => ?_⟩
  · have := congrArg (· i) hrel
    simp [h] at this
  · have := congrArg (· j) hrel
    have h0 : (Finsupp.single i (1 : ℚ[X])) j = 0 := by
      classical
      simp [hj.symm]
    simp only [Finsupp.smul_apply, smul_eq_mul] at this
    rw [h0] at this
    exact (mul_eq_zero.1 this.symm).resolve_left hq

open Polynomial in
/-- AJS §15.11's first statement at the model: the shifts `r_i` of `M ≅ ⊕ S(r_i)` are determined by
`M`. Every graded basis of `S_k = ℚ[α]` over `S_k^W = ℚ[α²]`, whatever its index type, has exactly
one vector in degree `0` and one in degree `2`, and no other vector. Catches a `GradedBasis` whose
`mem_iff` does not tie the degrees to the grading of `M` (then any degrees would do).
Catalogue: rt-def-graded-rank-free-graded-s-k-module. -/
theorem invariants_gradedBasis_degrees {κ : Type*}
    (B : GradedBasis κ InvariantsModel.gradingInv InvariantsModel.gradingSk) :
    ∃ i₀ i₁ : κ, B.degree i₀ = 0 ∧ B.degree i₁ = 2 ∧ ∀ i, i = i₀ ∨ i = i₁ := by
  have hex : ∀ ε : ℕ, ∃ j, B.basis.repr (X ^ ε : ℚ[X]) j ≠ 0 := fun ε =>
    DFunLike.ne_iff.1 ((LinearEquiv.map_ne_zero_iff _).2 (pow_ne_zero ε X_ne_zero))
  obtain ⟨i₀, h₀⟩ := hex 0
  obtain ⟨i₁, h₁⟩ := hex 1
  refine ⟨i₀, i₁, by simpa using invariants_degree_eq_of_repr_ne_zero B two_pos h₀,
    by simpa using invariants_degree_eq_of_repr_ne_zero B one_lt_two h₁, fun i => ?_⟩
  obtain ⟨ε, hε, -, hz⟩ := invariants_repr_X_pow_single B i
  interval_cases ε
  · exact Or.inl (by_contra fun h => h₀ (hz i₀ (Ne.symm h)))
  · exact Or.inr (by_contra fun h => h₁ (hz i₁ (Ne.symm h)))

/-- AJS §15.11 (2) at the model: EVERY finite graded basis of `S_k` over `S_k^W` has graded rank
`1 + t⁻²`, not only `invariantsGradedBasis_prepWitness`. Catches `Σ t^{deg}` and a rank that
depends on the basis. Catalogue: rt-def-graded-rank-free-graded-s-k-module. -/
theorem invariants_gradedRank_unique {κ : Type*} [Fintype κ]
    (B : GradedBasis κ InvariantsModel.gradingInv InvariantsModel.gradingSk) :
    B.gradedRank = 1 + LaurentPolynomial.T (-2) := by
  classical
  obtain ⟨i₀, i₁, hd₀, hd₁, hall⟩ := invariants_gradedBasis_degrees B
  have hne : i₀ ≠ i₁ := fun h => by rw [h, hd₁] at hd₀; exact two_ne_zero hd₀
  have huniv : (Finset.univ : Finset κ) = {i₀, i₁} := by
    ext i
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact hall i
  rw [GradedBasis.gradedRank, huniv, Finset.sum_pair hne, hd₀, hd₁, neg_zero,
    LaurentPolynomial.T_zero]

/-- The separation `invariantsGradedBasis_prepWitness`'s docstring claims, proved for every graded
basis: `S_k` over `S_k^W` has rank exactly two (neither the zero module nor some `S(r)`).
Catalogue: rt-def-graded-rank-free-graded-s-k-module. -/
theorem invariants_gradedBasis_card {κ : Type*} [Fintype κ]
    (B : GradedBasis κ InvariantsModel.gradingInv InvariantsModel.gradingSk) :
    Fintype.card κ = 2 := by
  classical
  obtain ⟨i₀, i₁, hd₀, hd₁, hall⟩ := invariants_gradedBasis_degrees B
  have hne : i₀ ≠ i₁ := fun h => by rw [h, hd₁] at hd₀; exact two_ne_zero hd₀
  rw [← Finset.card_univ, show (Finset.univ : Finset κ) = {i₀, i₁} from
    Finset.eq_univ_of_forall (fun i => by simpa using hall i) |>.symm,
    Finset.card_pair hne]

end LusztigConjectureSanity
