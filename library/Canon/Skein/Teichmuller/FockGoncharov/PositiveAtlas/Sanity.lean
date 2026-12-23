import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas
import Canon.Skein.Teichmuller.FockGoncharov.PositiveAtlas.TropicalCoordinates.Injective
import Canon.AlgebraicGeometry.Group.CartierDualTorus
import Canon.Lemmas.AlgebraicGeometry.FieldPoint
import Canon.Lemmas.AlgebraicGeometry.LaurentCutPoint
import Canon.Lemmas.AlgebraicGeometry.LaurentRealPoint
import Canon.Lemmas.AlgebraicGeometry.LaurentSign
import Canon.Lemmas.AlgebraicGeometry.PositiveOneChart
import Canon.Lemmas.AlgebraicGeometry.SpecIntAtTwo
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.Algebra.Order.Positive.Field

namespace HighestTermTests

open AddMonoidAlgebra

variable {n : ℕ}

/-- A non-zero monomial `c X^a` is its own highest term. -/
theorem isHighestTerm_single (a : Fin n →₀ ℤ) {c : ℚ} (hc : c ≠ 0) :
    (single a c : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).IsHighestTerm a := by
  classical
  have hs : (single a c : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff.support = {a} := by
    rw [coeff_single, Finsupp.support_single a hc]
  refine ⟨by rw [hs]; exact Finset.mem_singleton_self a, fun b hb => ?_⟩
  rw [hs, Finset.mem_singleton] at hb
  exact hb.le

/-- The zero polynomial has no highest term: a highest term is a monomial that appears. -/
theorem not_isHighestTerm_zero (a : Fin n →₀ ℤ) :
    ¬ (0 : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).IsHighestTerm a := by
  rintro ⟨h, -⟩
  simp at h

/-- A highest term appears with a non-zero coefficient. -/
theorem coeff_ne_zero_of_isHighestTerm {F : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} {a : Fin n →₀ ℤ}
    (h : F.IsHighestTerm a) : F.coeff a ≠ 0 :=
  Finsupp.mem_support_iff.mp h.1

/-- The passage's wording, coordinate by coordinate: `X^a` appears in `F`, and every other
monomial `X^b` of `F` has `b i ≤ a i` for each index `i`. -/
theorem isHighestTerm_iff_forall_apply_le (F : AddMonoidAlgebra ℚ (Fin n →₀ ℤ))
    (a : Fin n →₀ ℤ) :
    F.IsHighestTerm a ↔ F.coeff a ≠ 0 ∧ ∀ b, F.coeff b ≠ 0 → b ≠ a → ∀ i, b i ≤ a i := by
  constructor
  · rintro ⟨ha, h⟩
    exact ⟨Finsupp.mem_support_iff.mp ha, fun b hb _ i => h b (Finsupp.mem_support_iff.mpr hb) i⟩
  · rintro ⟨ha, h⟩
    refine ⟨Finsupp.mem_support_iff.mpr ha, fun b hb => ?_⟩
    by_cases hba : b = a
    · exact hba.le
    · exact fun i => h b (Finsupp.mem_support_iff.mp hb) hba i

/-- A binomial `c X^a + d X^b` with `a < b` and `d ≠ 0` has highest term `X^b`. -/
theorem isHighestTerm_single_add_single {a b : Fin n →₀ ℤ} (hab : a < b) (c : ℚ) {d : ℚ}
    (hd : d ≠ 0) :
    (single a c + single b d : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).IsHighestTerm b := by
  classical
  have key : ∀ m : Fin n →₀ ℤ, (single a c + single b d :
      AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff m =
        (if a = m then c else 0) + (if b = m then d else 0) := fun m => by
    simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply]
  refine ⟨?_, fun m hm => ?_⟩
  · rw [Finsupp.mem_support_iff, key, if_neg hab.ne, if_pos rfl, zero_add]
    exact hd
  · rw [Finsupp.mem_support_iff, key] at hm
    by_cases h1 : b = m
    · exact h1.symm.le
    · by_cases h2 : a = m
      · exact h2 ▸ hab.le
      · simp [h1, h2] at hm

/-- A Laurent example with a negative exponent: `X⁻¹ + X` has highest term `X`. -/
theorem isHighestTerm_X_inv_add_X :
    (single (Finsupp.single 0 (-1)) 1 + single (Finsupp.single 0 1) 1 :
      AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)).IsHighestTerm (Finsupp.single 0 1) :=
  isHighestTerm_single_add_single
    (lt_of_le_of_ne (Finsupp.single_le_single.mpr (by norm_num)) fun h => by
      have h0 := DFunLike.congr_fun h 0
      simp at h0) 1 one_ne_zero

/-- A Laurent polynomial has at most one highest term. -/
theorem isHighestTerm_unique {F : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} {a b : Fin n →₀ ℤ}
    (ha : F.IsHighestTerm a) (hb : F.IsHighestTerm b) : a = b :=
  le_antisymm (hb.2 a ha.1) (ha.2 b hb.1)

/-- Highest terms multiply: if `X^a` is the highest term of `F` and `X^b` that of `G`, then
`X^(a+b)` is the highest term of `F * G`, with coefficient the product of the two. -/
theorem isHighestTerm_mul {F G : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} {a b : Fin n →₀ ℤ}
    (ha : F.IsHighestTerm a) (hb : G.IsHighestTerm b) :
    (F * G).IsHighestTerm (a + b) ∧ (F * G).coeff (a + b) = F.coeff a * G.coeff b := by
  classical
  have hu : UniqueAdd F.coeff.support G.coeff.support a b := by
    intro a' b' ha' hb' e
    have h1 : a' ≤ a := ha.2 a' ha'
    have h2 : b' ≤ b := hb.2 b' hb'
    have h3 : a = a' := by
      refine le_antisymm ?_ h1
      have : a + b ≤ a' + b := by rw [← e]; exact add_le_add_right h2 a'
      exact le_of_add_le_add_right this
    subst h3
    exact ⟨rfl, add_left_cancel e⟩
  have hc : (F * G).coeff (a + b) = F.coeff a * G.coeff b := coeff_mul_add_of_uniqueAdd hu
  refine ⟨⟨?_, fun c hc' => ?_⟩, hc⟩
  · rw [Finsupp.mem_support_iff, hc]
    exact mul_ne_zero (Finsupp.mem_support_iff.mp ha.1) (Finsupp.mem_support_iff.mp hb.1)
  · obtain ⟨a', ha', b', hb', rfl⟩ := Finset.mem_add.mp (support_coeff_mul_subset F G hc')
    exact add_le_add (ha.2 a' ha') (hb.2 b' hb')

/-- In one variable every non-zero Laurent polynomial has a highest term (its top degree). -/
theorem exists_isHighestTerm_of_ne_zero {F : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)} (hF : F ≠ 0) :
    ∃ a, F.IsHighestTerm a := by
  have hne : F.coeff.support.Nonempty := by
    rw [Finsupp.support_nonempty_iff]
    exact fun h => hF (coeff_injective (by rw [h, coeff_zero]))
  obtain ⟨a, ha, hmax⟩ := F.coeff.support.exists_max_image (fun b => b 0) hne
  refine ⟨a, ha, fun b hb i => ?_⟩
  rw [Subsingleton.elim i 0]
  exact hmax b hb

/-- The polynomial `1 + X` in one variable: its highest term is `X`, not the constant `1`. -/
theorem isHighestTerm_one_add_X :
    (single 0 1 + single (Finsupp.single 0 1) 1 :
        AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)).IsHighestTerm (Finsupp.single 0 1) ∧
      ¬ (single 0 1 + single (Finsupp.single 0 1) 1 :
        AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)).IsHighestTerm 0 := by
  classical
  have h01 : (Finsupp.single (0 : Fin 1) (1 : ℤ)) ≠ 0 := by simp
  have hc1 : (single 0 1 + single (Finsupp.single 0 1) 1 :
      AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)).coeff (Finsupp.single 0 1) = 1 := by
    rw [coeff_add, Finsupp.add_apply, coeff_single, coeff_single, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne h01, zero_add]
  constructor
  · refine ⟨Finsupp.mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero), fun b hb i => ?_⟩
    rw [Finsupp.mem_support_iff, coeff_add, Finsupp.add_apply, coeff_single, coeff_single,
      Finsupp.single_apply, Finsupp.single_apply] at hb
    rw [Subsingleton.elim i 0]
    by_cases h0 : (0 : Fin 1 →₀ ℤ) = b
    · rw [← h0]; simp
    · by_cases h1 : Finsupp.single (0 : Fin 1) (1 : ℤ) = b
      · rw [← h1]
      · simp [h0, h1] at hb
  · rintro ⟨-, h⟩
    have := h (Finsupp.single 0 1) (Finsupp.mem_support_iff.mpr (by rw [hc1]; exact one_ne_zero)) 0
    simp at this

/-- The polynomial `1 + X₀ + X₀ X₁` in two variables has highest term `X₀ X₁`. -/
theorem isHighestTerm_one_add_X₀_add_X₀X₁ :
    (single 0 1 + single (Finsupp.single 0 1) 1 +
        single (Finsupp.single 0 1 + Finsupp.single 1 1) 1 :
      AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).IsHighestTerm
        (Finsupp.single 0 1 + Finsupp.single 1 1) := by
  classical
  rw [isHighestTerm_iff_forall_apply_le]
  have key : ∀ b : Fin 2 →₀ ℤ, (single 0 1 + single (Finsupp.single 0 1) 1 +
      single (Finsupp.single 0 1 + Finsupp.single 1 1) 1 :
        AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).coeff b =
      (if (0 : Fin 2 →₀ ℤ) = b then 1 else 0) + (if Finsupp.single 0 1 = b then 1 else 0) +
        (if Finsupp.single 0 1 + Finsupp.single 1 1 = b then 1 else 0) := fun b => by
    simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply]
  have e1 : (0 : Fin 2 →₀ ℤ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h => by
    have := DFunLike.congr_fun h 0
    simp at this
  have e2 : (Finsupp.single 0 1 : Fin 2 →₀ ℤ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 :=
    fun h => by
      have := DFunLike.congr_fun h 1
      simp at this
  refine ⟨by rw [key, if_neg e1, if_neg e2, if_pos rfl]; norm_num, fun b hb _ i => ?_⟩
  rw [key] at hb
  by_cases h0 : (0 : Fin 2 →₀ ℤ) = b
  · rw [← h0]; fin_cases i <;> simp
  · by_cases h1 : Finsupp.single (0 : Fin 2) (1 : ℤ) = b
    · rw [← h1]; fin_cases i <;> simp
    · by_cases h2 : Finsupp.single (0 : Fin 2) (1 : ℤ) + Finsupp.single 1 1 = b
      · rw [← h2]
      · simp [h0, h1, h2] at hb

/-- The polynomial `X₀ + X₁` has no highest term: its two monomials are incomparable. -/
theorem not_exists_isHighestTerm_X₀_add_X₁ :
    ¬ ∃ a, (single (Finsupp.single 0 1) 1 + single (Finsupp.single 1 1) 1 :
      AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).IsHighestTerm a := by
  classical
  rintro ⟨a, ha, h⟩
  have key : ∀ b : Fin 2 →₀ ℤ, (single (Finsupp.single 0 1) 1 + single (Finsupp.single 1 1) 1 :
      AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).coeff b =
      (if Finsupp.single 0 1 = b then 1 else 0) + (if Finsupp.single 1 1 = b then 1 else 0) :=
    fun b => by simp only [coeff_add, Finsupp.add_apply, coeff_single, Finsupp.single_apply]
  have e : (Finsupp.single 0 1 : Fin 2 →₀ ℤ) ≠ Finsupp.single 1 1 := fun h => by
    have := DFunLike.congr_fun h 0
    simp at this
  have m0 : (Finsupp.single 0 1 : Fin 2 →₀ ℤ) ∈ (single (Finsupp.single 0 1) 1 +
      single (Finsupp.single 1 1) 1 : AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).coeff.support := by
    rw [Finsupp.mem_support_iff, key, if_pos rfl, if_neg e.symm]; norm_num
  have m1 : (Finsupp.single 1 1 : Fin 2 →₀ ℤ) ∈ (single (Finsupp.single 0 1) 1 +
      single (Finsupp.single 1 1) 1 : AddMonoidAlgebra ℚ (Fin 2 →₀ ℤ)).coeff.support := by
    rw [Finsupp.mem_support_iff, key, if_neg e, if_pos rfl]; norm_num
  have h0 := h _ m0 0
  have h1 := h _ m1 1
  rw [Finsupp.mem_support_iff, key] at ha
  by_cases c0 : (Finsupp.single 0 1 : Fin 2 →₀ ℤ) = a
  · rw [← c0] at h1; simp at h1
  · by_cases c1 : (Finsupp.single 1 1 : Fin 2 →₀ ℤ) = a
    · rw [← c1] at h0; simp at h0
    · simp [c0, c1] at ha

end HighestTermTests

namespace PositiveAtlasPointTests

open AlgebraicGeometry

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- The constant function `1` is a positive function of every positive atlas. -/
theorem one_mem_positiveSemifield : (1 : X.functionField) ∈ A.positiveSemifield := fun _ =>
  ⟨1, 1, one_ne_zero, one_ne_zero,
    fun m => by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num,
    fun m => by
      rw [AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs <;> norm_num,
    by rw [map_one]; exact isUnit_one, by rw [map_one, mul_one]⟩

/-- A point with values in a semifield (a commutative group under multiplication) takes the
value `1` at the constant function `1`. -/
theorem toFun_one {P : Type*} [Add P] [CommGroup P] (l : A.Point P)
    (h1 : (1 : X.functionField) ∈ A.positiveSemifield) : l.toFun ⟨1, h1⟩ = 1 := by
  have h := l.map_mul' ⟨1, h1⟩ ⟨1, h1⟩ ⟨1, h1⟩ (mul_one 1).symm
  exact mul_left_cancel (a := l.toFun ⟨1, h1⟩) (by rw [mul_one]; exact h.symm)

/-- A point with positive rational values takes the value `2` at the constant function
`1 + 1`: sums go to sums. -/
theorem toFun_one_add_one (l : A.Point {x : ℚ // 0 < x})
    (h1 : (1 : X.functionField) ∈ A.positiveSemifield)
    (h2 : (1 + 1 : X.functionField) ∈ A.positiveSemifield) : (l.toFun ⟨1 + 1, h2⟩ : ℚ) = 2 := by
  rw [l.map_add' ⟨1, h1⟩ ⟨1, h1⟩ ⟨1 + 1, h2⟩ rfl, toFun_one A l h1, Positive.coe_add]
  norm_num

/-- A point with values in a semifield sends mutually inverse positive functions to mutually
inverse values. -/
theorem toFun_mul_toFun_eq_one {P : Type*} [Add P] [CommGroup P] (l : A.Point P)
    (f g : A.positiveSemifield) (hfg : (f : X.functionField) * g = 1) :
    l.toFun f * l.toFun g = 1 := by
  rw [← l.map_mul' f g ⟨1, one_mem_positiveSemifield A⟩ hfg.symm]
  exact toFun_one A l _

/-- No point with positive rational values is constant with value `2`: it would send the
function `1` to `2`. -/
theorem not_exists_forall_toFun_eq_two :
    ¬ ∃ l : A.Point {x : ℚ // 0 < x}, ∀ f, (l.toFun f : ℚ) = 2 := by
  rintro ⟨l, h⟩
  have h1 := h ⟨1, one_mem_positiveSemifield A⟩
  rw [toFun_one A l (one_mem_positiveSemifield A)] at h1
  norm_num at h1

/-- A point with values in the max-plus semifield of an ordered group `R`: the tropical point
all of whose values are the unit of that semifield, the tropical number `0`. -/
def zeroPoint (R : Type*) [AddCommGroup R] [LinearOrder R] : A.Point (Tropical Rᵒᵈ) where
  toFun _ := 1
  map_add' _ _ _ _ := (Tropical.add_self (1 : Tropical Rᵒᵈ)).symm
  map_mul' _ _ _ _ := (one_mul (1 : Tropical Rᵒᵈ)).symm

/-- The tropical point `zeroPoint` takes the tropical value `0` at every positive function. -/
theorem untrop_zeroPoint_toFun (f : A.positiveSemifield) :
    OrderDual.ofDual (Tropical.untrop ((zeroPoint A ℤ).toFun f)) = 0 :=
  rfl

/-- In the max-plus semifield of the integers the constant map with tropical value `5` is not a
point: it does not send the function `1` to the unit. -/
theorem not_exists_forall_toFun_eq_trop_five :
    ¬ ∃ l : A.Point (Tropical ℤᵒᵈ), ∀ f, l.toFun f = Tropical.trop (OrderDual.toDual 5) := by
  rintro ⟨l, h⟩
  have h1 := h ⟨1, one_mem_positiveSemifield A⟩
  rw [toFun_one A l (one_mem_positiveSemifield A)] at h1
  have h5 := congrArg (fun t => OrderDual.ofDual (Tropical.untrop t)) h1
  simp at h5

end PositiveAtlasPointTests

noncomputable section

namespace PositiveAtlasSanity

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.LaurentRealPoint
  AlgebraicGeometry.SpecIntAtTwo

/-!
### Positive atlases, positive schemes, regular atlases and positive parts

The examples are the torus `𝔾_mⁿ` over `ℚ` with the chart `x` (`tautAtlas`), the same torus with
the two charts `x` and `x⁻¹` (`invAtlas`), the torus `𝔾_m¹` with the chart `x` given only on
`{1 + x ≠ 0}` (`shrunkAtlas`), the complement `{1 + x ≠ 0}` of a positive divisor in `𝔾_m¹` with
the chart that is the identity where it is defined (`openAtlas`), the affine line over `ℚ` with
the chart `𝔾_m ⊂ 𝔸¹` (`lineAtlas`), and the generic point of `Spec ℤ₍₂₎` (`atlasZ2`), which is
not a scheme over `ℚ`.
-/

/-! ### The torus -/

/-- On the torus of rank one the coordinate is an invertible function `u` for which `u + 1` is
neither zero nor invertible. On the affine line there is no such function: the invertible
functions are the constants. -/
theorem exists_isUnit_not_isUnit_add_one :
    ∃ u : Γ(AlgebraicGeometry.standardTorus 1, ⊤), IsUnit u ∧ ¬ IsUnit (u + 1) ∧ u + 1 ≠ 0 := by
  let e := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).commRingCatIsoToRingEquiv
  refine ⟨e.symm (AddMonoidAlgebra.single (Finsupp.single 0 1) 1), ?_, ?_, ?_⟩
  · exact (IsUnit.of_mul_eq_one _ (single_mul_single_neg _)).map e.symm
  · intro h
    have h' := (h.map e).map (evalAt fun _ => -1)
    simp [evalAt_x] at h'
  · intro h
    have h' := congrArg (fun z => evalAt (fun _ => 1) (e z)) h
    simp [evalAt_x] at h'

/-- The standard torus of rank `n` is the underlying scheme of the group scheme `Hom(ℤⁿ, 𝔾ₘ)`
over `ℚ`, which carries the group law of the split torus and whose characters are the elements
of `ℤⁿ`. -/
theorem standardTorus_eq_cartierDualTorus (n : ℕ) :
    AlgebraicGeometry.standardTorus n =
      ((cartierDualTorus ℚ).obj (Opposite.op (FGModuleCat.of ℤ (Fin n →₀ ℤ)))).X.left :=
  rfl

/-- The torus lies over `ℚ`: the number `2` is an invertible function on it, as it is not on the
torus over `ℤ`. -/
theorem isUnit_two_standardTorus (n : ℕ) :
    IsUnit (2 : Γ(AlgebraicGeometry.standardTorus n, ⊤)) := by
  let e := (Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))).commRingCatIsoToRingEquiv
  have h : IsUnit (2 : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) := by
    have := IsUnit.map (algebraMap ℚ (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))
      (isUnit_iff_ne_zero.mpr (two_ne_zero (α := ℚ)))
    rwa [map_ofNat] at this
  have h' := h.map e.symm
  rwa [map_ofNat] at h'

/-! ### Atlases on the torus -/

/-- A monomial `x^a` is a positive fraction in any chart. -/
theorem isPositiveFraction_single {n : ℕ} {K : Type*} [CommRing K]
    (ρ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K) (a : Fin n →₀ ℤ) :
    IsPositiveFraction ρ (ρ (AddMonoidAlgebra.single a 1)) :=
  ⟨AddMonoidAlgebra.single a 1, 1, by simp, one_ne_zero, coeff_single_one_nonneg a,
    coeff_one_nonneg n, by rw [map_one]; exact isUnit_one, by rw [map_one, mul_one]⟩

/-- The tautological atlas of the torus `𝔾_mⁿ`: one chart, the identity. -/
def tautAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Unit
  nonempty := inferInstance
  chart _ := .refl _
  isPositiveFraction_coordinates _ _ _ := isPositiveFraction_single _ _
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg n, by
    rw [map_one, Scheme.basicOpen_one]
    exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap⟩

/-- The pullback of Laurent polynomials to the generic point of the torus is the inclusion of
`ℚ[x₁^±¹, …, xₙ^±¹]` into its field of fractions. -/
theorem genericCoordinates (n : ℕ) :
    ((Scheme.ΓSpecIso _).inv ≫ ((standardTorus n).fromSpecStalk (genericPoint _)).appTop ≫
      (Scheme.ΓSpecIso (standardTorus n).functionField).hom).hom =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ := by
  rw [Spec.fromSpecStalk_eq']
  exact congrArg CommRingCat.Hom.hom (ΓSpecIso_inv_appTop_hom _)

/-- In the identity chart of the torus a Laurent polynomial is read as itself. -/
theorem coordinates_refl (n : ℕ) :
    (Scheme.PartialIso.refl (standardTorus n)).coordinates =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ := by
  have h : (Scheme.PartialIso.refl (standardTorus n)).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫ 𝟙 _ ≫
      (⊤ : (standardTorus n).Opens).ι = _
    rw [Category.id_comp]
    exact Scheme.Opens.fromSpecStalkOfMem_ι _ _ _
  rw [Scheme.PartialIso.coordinates, h, genericCoordinates]

/-- In the chart of the torus given by an automorphism `φ`, a Laurent polynomial `a` is read as
the rational function `e a`, where `e` is the ring map of `φ⁻¹`. -/
theorem coordinates_ofIso (n : ℕ) (φ : standardTorus n ≅ standardTorus n)
    (e : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))
    (he : φ.inv = Spec.map (CommRingCat.ofHom e)) :
    (Scheme.PartialIso.ofIso φ).coordinates =
      (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _).comp e := by
  have h : (Scheme.PartialIso.ofIso φ).symm.toRationalMap.fromFunctionField =
      (standardTorus n).fromSpecStalk (genericPoint _) ≫ φ.inv := by
    simp only [Scheme.RationalMap.fromFunctionField_toRationalMap,
      Scheme.PartialMap.fromSpecStalkOfMem]
    change (⊤ : (standardTorus n).Opens).fromSpecStalkOfMem (genericPoint _) _ ≫
      ((standardTorus n).topIso.hom ≫ φ.inv ≫ (standardTorus n).topIso.inv) ≫
      (standardTorus n).topIso.hom = _
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact Scheme.Opens.fromSpecStalkOfMem_ι_assoc _ _ _ _
  have nat : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))).inv ≫
      (Spec.map (CommRingCat.ofHom e)).appTop = CommRingCat.ofHom e ≫ (Scheme.ΓSpecIso _).inv := by
    simp
  rw [Scheme.PartialIso.coordinates, h, he, Scheme.Hom.comp_appTop, Category.assoc,
    reassoc_of% nat, CommRingCat.hom_comp, genericCoordinates]
  rfl

/-- The ring automorphism `x^m ↦ x^(-m)` of the Laurent polynomials. -/
def invEquiv (n : ℕ) :
    AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ) :=
  (AddMonoidAlgebra.domCongr ℚ ℚ (AddEquiv.neg (Fin n →₀ ℤ))).toRingEquiv

theorem invEquiv_single (n : ℕ) (m : Fin n →₀ ℤ) (r : ℚ) :
    invEquiv n (AddMonoidAlgebra.single m r) = AddMonoidAlgebra.single (-m) r :=
  AddMonoidAlgebra.domCongr_single (R := ℚ) _ m r

/-- The inversion `x ↦ x⁻¹` of the torus `𝔾_mⁿ`. -/
def invIso (n : ℕ) : standardTorus n ≅ standardTorus n :=
  Scheme.Spec.mapIso (invEquiv n).symm.toCommRingCatIso.op

theorem invIso_inv (n : ℕ) :
    (invIso n).inv = Spec.map (CommRingCat.ofHom
      (invEquiv n : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ))) :=
  rfl

/-- In the chart `x⁻¹` of the torus the coordinate `xⱼ` is read as the function `xⱼ⁻¹`. -/
theorem coordinates_ofIso_invIso (n : ℕ) (m : Fin n →₀ ℤ) :
    (Scheme.PartialIso.ofIso (invIso n)).coordinates (AddMonoidAlgebra.single m 1) =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ (AddMonoidAlgebra.single (-m) 1) := by
  rw [coordinates_ofIso n _ _ (invIso_inv n), RingHom.comp_apply, RingHom.coe_coe,
    invEquiv_single]

/-- The atlas of the torus `𝔾_mⁿ` with two charts: the identity `x` (index `false`) and the
inversion `x⁻¹` (index `true`). -/
def invAtlas (n : ℕ) : PositiveAtlas (standardTorus n) n where
  Index := Bool
  nonempty := inferInstance
  chart b := cond b (.ofIso (invIso n)) (.refl _)
  isPositiveFraction_coordinates α β j := by
    cases α <;> cases β
    · exact isPositiveFraction_single _ _
    · change IsPositiveFraction (Scheme.PartialIso.refl _).coordinates
        ((Scheme.PartialIso.ofIso (invIso n)).coordinates
          (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)))
      rw [coordinates_ofIso_invIso, ← coordinates_refl]
      exact isPositiveFraction_single _ _
    · change IsPositiveFraction (Scheme.PartialIso.ofIso (invIso n)).coordinates
        ((Scheme.PartialIso.refl _).coordinates
          (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)))
      have h := coordinates_ofIso_invIso n (-Finsupp.single j (1 : ℤ))
      rw [neg_neg, ← coordinates_refl] at h
      rw [← h]
      exact isPositiveFraction_single _ _
    · exact isPositiveFraction_single _ _
  exists_positive_basicOpen_le_domain α := ⟨1, one_ne_zero, coeff_one_nonneg n, by
    rw [map_one, Scheme.basicOpen_one]
    cases α
    · exact (Scheme.PartialIso.refl _).toPartialMap.le_domain_toRationalMap
    · exact (Scheme.PartialIso.ofIso (invIso n)).toPartialMap.le_domain_toRationalMap⟩

/-- The two charts of `invAtlas` differ by a transition that is not the identity: the coordinate
`xⱼ` of the chart `x⁻¹` is the inverse of the coordinate `xⱼ` of the chart `x`. -/
theorem coordinates_invAtlas_mul (n : ℕ) (j : Fin n) :
    ((invAtlas n).chart true).coordinates
        (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) *
      ((invAtlas n).chart false).coordinates
        (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = 1 := by
  change (Scheme.PartialIso.ofIso (invIso n)).coordinates
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) *
    (Scheme.PartialIso.refl _).coordinates
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = 1
  rw [coordinates_ofIso_invIso, coordinates_refl, ← map_mul, mul_comm, single_mul_single_neg,
    map_one]

/-! ### The positive part -/

/-- The evaluation of Laurent polynomials at a real point of the torus. -/
def evalPoint {n : ℕ} (p : Spec (.of ℝ) ⟶ standardTorus n) :
    AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* ℝ :=
  ((Scheme.ΓSpecIso _).inv ≫ p.appTop ≫ (Scheme.ΓSpecIso (.of ℝ)).hom).hom

theorem evalPoint_comp_specMap {n : ℕ} (p : Spec (.of ℝ) ⟶ standardTorus n)
    (e : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    evalPoint (p ≫ Spec.map (CommRingCat.ofHom e)) = (evalPoint p).comp e := by
  have nat : (Scheme.ΓSpecIso (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))).inv ≫
      (Spec.map (CommRingCat.ofHom e)).appTop = CommRingCat.ofHom e ≫ (Scheme.ΓSpecIso _).inv := by
    simp
  rw [evalPoint, Scheme.Hom.comp_appTop, Category.assoc, reassoc_of% nat, CommRingCat.hom_comp]
  rfl

/-- The coordinates of the real point `pointAt u` of the torus are the entries of `u`. -/
theorem coordinateValue_pointAt {n : ℕ} (u : Fin n → ℝˣ) (j : Fin n) :
    standardTorus.coordinateValue (pointAt u) j = u j := by
  rw [standardTorus.coordinateValue, pointAt, ΓSpecIso_inv_appTop_hom]
  exact evalAt_x u j

/-- The coordinates of a real point in a chart do not depend on the partial map chosen to
represent the inverse of the chart. -/
theorem coordinateValue_eq_of_toRationalMap_eq {n : ℕ} {X : Scheme.{0}}
    {g g' : X.PartialMap (standardTorus n)} (h : g.toRationalMap = g'.toRationalMap)
    (q : Spec (.of ℝ) ⟶ g.domain) (q' : Spec (.of ℝ) ⟶ g'.domain)
    (hq : q ≫ g.domain.ι = q' ≫ g'.domain.ι) (j : Fin n) :
    standardTorus.coordinateValue (q ≫ g.hom) j =
      standardTorus.coordinateValue (q' ≫ g'.hom) j := by
  have key := Scheme.PartialMap.appTop_comp_eq_of_equiv
    (Scheme.PartialMap.toRationalMap_eq_iff.mp h) q q' hq
  simp only [standardTorus.coordinateValue, CommRingCat.hom_comp, RingHom.comp_apply]
  exact congrArg (fun t => (Scheme.ΓSpecIso (.of ℝ)).hom.hom t) (key _)

/-- When the inverse of the chart `α` is a morphism `f : X ⟶ 𝔾_mⁿ`, the condition of `positivePart`
in the chart `α` says that the real point `p ≫ f` of the torus has positive coordinates. -/
theorem exists_coordinateValue_pos_iff {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) (α : A.Index) (f : X ⟶ standardTorus n)
    (hf : (A.chart α).symm.toRationalMap = f.toRationalMap) (p : Spec (.of ℝ) ⟶ X) :
    (∃ (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain),
      g.toRationalMap = (A.chart α).symm.toRationalMap ∧ q ≫ g.domain.ι = p ∧
        ∀ j, 0 < standardTorus.coordinateValue (q ≫ g.hom) j) ↔
      ∀ j, 0 < standardTorus.coordinateValue (p ≫ f) j := by
  obtain ⟨q', hq', hq''⟩ := f.exists_lift_toPartialMap p
  constructor
  · rintro ⟨g, q, hg, hq, hpos⟩ j
    have := coordinateValue_eq_of_toRationalMap_eq (hg.trans hf) q q' (hq.trans hq'.symm) j
    rw [hq''] at this
    rw [← this]
    exact hpos j
  · intro h
    refine ⟨f.toPartialMap, q', hf.symm, hq', fun j => ?_⟩
    rw [hq'']
    exact h j

/-- The positive part of the torus `𝔾_mⁿ` with its tautological atlas: the real points all of
whose coordinates are positive. -/
theorem mem_positivePart_tautAtlas_iff {n : ℕ} (p : Spec (.of ℝ) ⟶ standardTorus n) :
    p ∈ (tautAtlas n).positivePart ↔ ∀ j, 0 < standardTorus.coordinateValue p j := by
  have h := exists_coordinateValue_pos_iff (tautAtlas n) () (𝟙 _)
    (Scheme.PartialIso.toRationalMap_refl_symm _) p
  rw [Category.comp_id] at h
  exact ⟨fun hp => h.mp (hp ()), fun hp _ => h.mpr hp⟩

/-- The coordinates of a real point of the torus in the chart `x⁻¹` are the inverses of its
coordinates in the chart `x`. -/
theorem coordinateValue_comp_invIso_inv_mul {n : ℕ} (p : Spec (.of ℝ) ⟶ standardTorus n)
    (j : Fin n) :
    standardTorus.coordinateValue p j * standardTorus.coordinateValue (p ≫ (invIso n).inv) j =
      1 := by
  change evalPoint p (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) *
    evalPoint (p ≫ (invIso n).inv) (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) = 1
  rw [invIso_inv, evalPoint_comp_specMap, RingHom.comp_apply, RingHom.coe_coe, invEquiv_single,
    ← map_mul, single_mul_single_neg, map_one]

/-- The positive part of the torus with the two charts `x` and `x⁻¹` is the same set: a real
point has positive coordinates in the chart `x⁻¹` exactly when it has in the chart `x`. -/
theorem mem_positivePart_invAtlas_iff {n : ℕ} (p : Spec (.of ℝ) ⟶ standardTorus n) :
    p ∈ (invAtlas n).positivePart ↔ ∀ j, 0 < standardTorus.coordinateValue p j := by
  have h₀ := exists_coordinateValue_pos_iff (invAtlas n) false (𝟙 _)
    (Scheme.PartialIso.toRationalMap_refl_symm _) p
  have h₁ := exists_coordinateValue_pos_iff (invAtlas n) true (invIso n).inv
    (Scheme.PartialIso.toRationalMap_ofIso_symm _) p
  rw [Category.comp_id] at h₀
  refine ⟨fun hp => h₀.mp (hp false), fun hp α => ?_⟩
  cases α
  · exact h₀.mpr hp
  · refine h₁.mpr fun j => ?_
    have h1 := coordinateValue_comp_invIso_inv_mul p j
    exact pos_of_mul_pos_right (h1 ▸ one_pos) (hp j).le

/-- A real point of the torus `𝔾_mⁿ` is in the positive part exactly when its coordinates are
positive. -/
theorem pointAt_mem_positivePart_iff {n : ℕ} (u : Fin n → ℝˣ) :
    pointAt u ∈ (tautAtlas n).positivePart ↔ ∀ j, 0 < (u j : ℝ) := by
  simp only [mem_positivePart_tautAtlas_iff, coordinateValue_pointAt]

/-- The real point `x = 2` of `𝔾_m¹` is in the positive part. -/
theorem pointAt_two_mem_positivePart :
    pointAt (fun _ : Fin 1 => Units.mk0 (2 : ℝ) two_ne_zero) ∈ (tautAtlas 1).positivePart :=
  (pointAt_mem_positivePart_iff _).mpr fun _ => by simp

/-- The real point `x = -1` of `𝔾_m¹` is not in the positive part. -/
theorem pointAt_neg_one_notMem_positivePart :
    pointAt (fun _ : Fin 1 => (-1 : ℝˣ)) ∉ (tautAtlas 1).positivePart := fun h => by
  have := (pointAt_mem_positivePart_iff _).mp h 0
  norm_num at this

/-- The real point `(2, -1)` of `𝔾_m²` is not in the positive part: all the coordinates have to
be positive. -/
theorem pointAt_two_neg_one_notMem_positivePart :
    pointAt ![Units.mk0 (2 : ℝ) two_ne_zero, -1] ∉ (tautAtlas 2).positivePart := fun h => by
  have := (pointAt_mem_positivePart_iff _).mp h 1
  norm_num at this

/-- The logarithmic coordinates of a positive point in the chart `α` are the logarithms of its
coordinates, read on any partial map that represents the inverse of the chart. -/
theorem logCoordinates_eq {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)
    (α : A.Index) (p : A.positivePart) (g : X.PartialMap (standardTorus n))
    (q : Spec (.of ℝ) ⟶ g.domain) (hg : g.toRationalMap = (A.chart α).symm.toRationalMap)
    (hq : q ≫ g.domain.ι = p.1) (j : Fin n) :
    A.logCoordinates α p j = Real.log (standardTorus.coordinateValue (q ≫ g.hom) j) := by
  have h := (p.2 α).choose_spec.choose_spec
  exact congrArg Real.log (coordinateValue_eq_of_toRationalMap_eq (h.1.trans hg.symm)
    (p.2 α).choose_spec.choose q (h.2.1.trans hq.symm) j)

/-- The logarithmic coordinates of a positive point of the torus in the identity chart are the
logarithms of its coordinates. -/
theorem logCoordinates_tautAtlas {n : ℕ} (p : (tautAtlas n).positivePart) (j : Fin n) :
    (tautAtlas n).logCoordinates () p j = Real.log (standardTorus.coordinateValue p.1 j) := by
  obtain ⟨q', hq', hq''⟩ := Scheme.Hom.exists_lift_toPartialMap (𝟙 (standardTorus n)) p.1
  rw [logCoordinates_eq (tautAtlas n) () p _ q'
    (Scheme.PartialIso.toRationalMap_refl_symm _).symm hq' j, hq'', Category.comp_id]

/-- The logarithmic coordinates of a positive point of the torus in the chart `x⁻¹` are the
negatives of its logarithmic coordinates in the chart `x`. -/
theorem logCoordinates_invAtlas_true {n : ℕ} (p : (invAtlas n).positivePart) (j : Fin n) :
    (invAtlas n).logCoordinates true p j = -(invAtlas n).logCoordinates false p j := by
  obtain ⟨q₀, hq₀, hq₀'⟩ := Scheme.Hom.exists_lift_toPartialMap (𝟙 (standardTorus n)) p.1
  obtain ⟨q₁, hq₁, hq₁'⟩ := (invIso n).inv.exists_lift_toPartialMap p.1
  rw [logCoordinates_eq (invAtlas n) false p _ q₀
      (Scheme.PartialIso.toRationalMap_refl_symm _).symm hq₀ j,
    logCoordinates_eq (invAtlas n) true p _ q₁
      (Scheme.PartialIso.toRationalMap_ofIso_symm _).symm hq₁ j, hq₀', hq₁', Category.comp_id,
    ← Real.log_inv]
  congr 1
  exact eq_inv_of_mul_eq_one_right (coordinateValue_comp_invIso_inv_mul p.1 j)

/-! ### One chart suffices -/

/-- The coordinates of a chart are the pullbacks of the Laurent polynomials by any partial map
that represents the inverse of the chart. -/
theorem coordinates_eq_of_toRationalMap_eq {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (ψ : (standardTorus n).PartialIso X) (g : X.PartialMap (standardTorus n))
    (hg : g.toRationalMap = ψ.symm.toRationalMap) :
    ψ.coordinates = ((Scheme.ΓSpecIso _).inv ≫ g.fromFunctionField.appTop ≫
      (Scheme.ΓSpecIso X.functionField).hom).hom := by
  unfold Scheme.PartialIso.coordinates
  rw [← hg, Scheme.RationalMap.fromFunctionField_toRationalMap]

/-- **Positivity in one chart gives membership.**  A real point with positive coordinates in one
chart `α` of a positive atlas has positive coordinates in every chart `β`, so it is in the
positive part. The coordinates of the chart `β` are quotients of non-zero Laurent polynomials with
non-negative coefficients in the coordinates of the chart `α`; these are defined and positive at
the point, and they give a partial map that represents the inverse of the chart `β` near the
point. -/
theorem mem_positivePart_of_exists {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) (α : A.Index) (p : Spec (.of ℝ) ⟶ X)
    (h : ∃ (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain),
      g.toRationalMap = (A.chart α).symm.toRationalMap ∧ q ≫ g.domain.ι = p ∧
        ∀ j, 0 < standardTorus.coordinateValue (q ≫ g.hom) j) :
    p ∈ A.positivePart := fun β => by
  obtain ⟨g, q, hg, hq, hpos⟩ := h
  have := PositiveOneChart.isGermInjectiveAt_genericPoint (A.chart α)
  choose a b ha hb hac hbc hab using fun j => A.isPositiveFraction_coordinates α β j
  obtain ⟨g', q', hg', hq', hpos'⟩ := PositiveOneChart.exists_partialMap_pos g
    (A.chart β).symm.toPartialMap q a b ha hb hac hbc (fun j => by
      rw [← coordinates_eq_of_toRationalMap_eq (A.chart β) _ rfl,
        ← coordinates_eq_of_toRationalMap_eq (A.chart α) g hg]
      exact (hab j).2) hpos
  exact ⟨g', q', hg', hq'.trans hq, hpos'⟩

/-- The positive part, defined by positivity in every chart, is the set of the real points that
have positive coordinates in some chart, as the source defines it: the condition does not depend
on the chart. -/
theorem mem_positivePart_iff_exists {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) (p : Spec (.of ℝ) ⟶ X) :
    p ∈ A.positivePart ↔
      ∃ α, ∃ (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain),
        g.toRationalMap = (A.chart α).symm.toRationalMap ∧ q ≫ g.domain.ι = p ∧
          ∀ j, 0 < standardTorus.coordinateValue (q ≫ g.hom) j :=
  ⟨fun hp => ⟨A.nonempty.some, hp _⟩, fun ⟨α, h⟩ => mem_positivePart_of_exists A α p h⟩

/-- Membership in the positive part is decided in any one chart. -/
theorem mem_positivePart_iff {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) (α : A.Index) (p : Spec (.of ℝ) ⟶ X) :
    p ∈ A.positivePart ↔
      ∃ (g : X.PartialMap (standardTorus n)) (q : Spec (.of ℝ) ⟶ g.domain),
        g.toRationalMap = (A.chart α).symm.toRationalMap ∧ q ≫ g.domain.ι = p ∧
          ∀ j, 0 < standardTorus.coordinateValue (q ≫ g.hom) j :=
  ⟨fun hp => hp α, mem_positivePart_of_exists A α p⟩

/-- When the inverse of one chart `α` is a morphism `f : X ⟶ 𝔾_mⁿ`, the positive part is the set
of the real points `p` for which the real point `p ≫ f` of the torus has positive coordinates,
whatever the other charts of the atlas are. -/
theorem mem_positivePart_iff_of_hom {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) (α : A.Index) (f : X ⟶ standardTorus n)
    (hf : (A.chart α).symm.toRationalMap = f.toRationalMap) (p : Spec (.of ℝ) ⟶ X) :
    p ∈ A.positivePart ↔ ∀ j, 0 < standardTorus.coordinateValue (p ≫ f) j :=
  (mem_positivePart_iff A α p).trans (exists_coordinateValue_pos_iff A α f hf p)

/-- The two charts `x` and `x⁻¹` of `invAtlas` give the same condition: the coordinates of a real
point in the chart `x⁻¹` are positive exactly when its coordinates in the chart `x` are. -/
theorem coordinateValue_comp_invIso_inv_pos_iff {n : ℕ} (p : Spec (.of ℝ) ⟶ standardTorus n) :
    (∀ j, 0 < standardTorus.coordinateValue (p ≫ (invIso n).inv) j) ↔
      ∀ j, 0 < standardTorus.coordinateValue p j :=
  (mem_positivePart_iff_of_hom (invAtlas n) true (invIso n).inv
      (Scheme.PartialIso.toRationalMap_ofIso_symm _) p).symm.trans
    (mem_positivePart_invAtlas_iff p)

/-! ### The charts at the positive points -/

/-- Every chart of a positive atlas is defined at the real points of the torus with positive
coordinates: a chart is defined off the zeros of a non-zero Laurent polynomial with non-negative
coefficients, and such a polynomial is positive at these points. -/
theorem mem_domain_chart_of_coordinateValue_pos {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ}
    (A : PositiveAtlas X n) (α : A.Index) (t : Spec (.of ℝ) ⟶ standardTorus n)
    (ht : ∀ j, 0 < standardTorus.coordinateValue t j) (x : Spec (.of ℝ)) :
    t x ∈ (A.chart α).toRationalMap.domain := by
  obtain ⟨g, hg, hgc, hle⟩ := A.exists_positive_basicOpen_le_domain α
  refine hle ?_
  have hpos := PositiveOneChart.pos_of_coeff_nonneg ht hg hgc
  rw [basicOpen_eq_of_affine, ← PositiveOneChart.specMap_appTop t]
  exact fun hmem => x.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hmem hpos.ne'.isUnit)

/-- A birational chart that belongs to no positive atlas: the chart `𝔾_m¹ ⇢ {x ≠ 1}` that is
the identity where it is defined is not defined at the real point `x = 1`, whose coordinate is
positive. -/
theorem not_exists_chart_eq_cutChart :
    ¬ ∃ (A : PositiveAtlas openV.toScheme 1) (α : A.Index), A.chart α = cutChart := by
  rintro ⟨A, α, h⟩
  obtain ⟨x⟩ : Nonempty ↥(Spec (.of ℝ)) := inferInstance
  have hx := mem_domain_chart_of_coordinateValue_pos A α (pointAt fun _ => 1)
    (fun j => by rw [coordinateValue_pointAt]; exact one_pos) x
  rw [h, pointAt_apply] at hx
  exact closedPoint_one_notMem_domain hx

/-! ### Positive transitions -/

/-- In the chart `-x` of the torus of rank one the coordinate `x` is read as the function
`-x`. -/
theorem coordinates_ofIso_negIso :
    (Scheme.PartialIso.ofIso negIso).coordinates
        (AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ)) =
      algebraMap (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) _
        (-AddMonoidAlgebra.single (Finsupp.single 0 (1 : ℤ)) (1 : ℚ)) := by
  rw [coordinates_ofIso 1 _ _ negIso_inv, RingHom.comp_apply, RingHom.coe_coe, negEquiv_x]

/-- A family of charts that is no positive atlas: no positive atlas of `𝔾_m¹` has both the chart
`x` and the chart `-x`. The transition `x ↦ -x` is an isomorphism, and `-x` is not a quotient of
non-zero Laurent polynomials with non-negative coefficients in `x`. -/
theorem not_exists_chart_refl_chart_negIso :
    ¬ ∃ (A : PositiveAtlas (standardTorus 1) 1) (α β : A.Index),
      A.chart α = .refl _ ∧ A.chart β = .ofIso negIso := by
  rintro ⟨A, α, β, hα, hβ⟩
  obtain ⟨a, b, ha, hb, hac, hbc, -, hab⟩ := A.isPositiveFraction_coordinates α β 0
  rw [hα, hβ, coordinates_refl, coordinates_ofIso_negIso, ← map_mul] at hab
  have inj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (standardTorus 1).functionField) :=
    (functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)))).injective
  exact neg_x_mul_ne ha hb hac hbc (inj hab)

/-! ### The logarithmic coordinates of the torus -/

/-- A real point of the torus `𝔾_mⁿ` is determined by its coordinates. -/
theorem hom_ext_coordinateValue {n : ℕ} {p p' : Spec (.of ℝ) ⟶ standardTorus n}
    (h : ∀ j, standardTorus.coordinateValue p j = standardTorus.coordinateValue p' j) :
    p = p' := by
  apply ext_of_isAffine
  have h2 := CommRingCat.hom_ext (PositiveOneChart.ringHom_ext_coordinate h)
  rwa [Iso.cancel_iso_inv_left, Iso.cancel_iso_hom_right] at h2

/-- The logarithmic coordinates in the identity chart are a bijection from the positive part of
the torus `𝔾_mⁿ` onto `ℝⁿ`: the map `φ_α` of the source is one to one and onto, the point with
logarithmic coordinates `y` being the point with coordinates `exp yⱼ`. -/
theorem logCoordinates_tautAtlas_bijective (n : ℕ) :
    Function.Bijective ((tautAtlas n).logCoordinates ()) := by
  refine ⟨fun p p' h => Subtype.ext (hom_ext_coordinateValue fun j => ?_), fun y => ?_⟩
  · have hj := congrFun h j
    rw [logCoordinates_tautAtlas, logCoordinates_tautAtlas] at hj
    exact Real.log_injOn_pos ((mem_positivePart_tautAtlas_iff p.1).mp p.2 j)
      ((mem_positivePart_tautAtlas_iff p'.1).mp p'.2 j) hj
  · let u : Fin n → ℝˣ := fun j => Units.mk0 (Real.exp (y j)) (Real.exp_pos _).ne'
    have hu : pointAt u ∈ (tautAtlas n).positivePart :=
      (pointAt_mem_positivePart_iff u).mpr fun j => Real.exp_pos _
    refine ⟨⟨pointAt u, hu⟩, funext fun j => ?_⟩
    rw [logCoordinates_tautAtlas, coordinateValue_pointAt]
    exact Real.log_exp _

/-! ### Regular atlases -/

/-- The tautological atlas of the torus is regular. -/
theorem tautAtlas_isRegular (n : ℕ) : (tautAtlas n).IsRegular := fun _ =>
  ⟨𝟙 _, inferInstance, (Scheme.PartialIso.toRationalMap_refl _).symm⟩

/-- The atlas of the torus with the charts `x` and `x⁻¹` is regular. -/
theorem invAtlas_isRegular (n : ℕ) : (invAtlas n).IsRegular := fun α => by
  cases α
  · exact ⟨𝟙 _, inferInstance, (Scheme.PartialIso.toRationalMap_refl _).symm⟩
  · exact ⟨(invIso n).hom, inferInstance, (Scheme.PartialIso.toRationalMap_ofIso _).symm⟩

/-- The identity chart of `𝔾_m¹`, given only on the open subset `{1 + x ≠ 0}`. -/
def shrunkAtlas : PositiveAtlas (standardTorus 1) 1 where
  Index := Unit
  nonempty := inferInstance
  chart _ := (Scheme.PartialIso.refl _).restrictSource openU dense_openU le_top
  isPositiveFraction_coordinates _ _ _ := isPositiveFraction_single _ _
  exists_positive_basicOpen_le_domain _ := ⟨onePlusX, onePlusX_ne_zero, coeff_onePlusX_nonneg,
    ((Scheme.PartialIso.refl _).restrictSource openU dense_openU
      le_top).toPartialMap.le_domain_toRationalMap⟩

/-- Regularity concerns the rational map of a chart, not the open subset on which the chart
happens to be given: the chart of `shrunkAtlas` is given on `{1 + x ≠ 0}` only, and it extends
to the identity of `𝔾_m¹`. -/
theorem shrunkAtlas_isRegular : shrunkAtlas.IsRegular := fun _ =>
  ⟨𝟙 _, inferInstance, by
    refine ((Scheme.PartialMap.id _).restrict_toRationalMap openU dense_openU
      le_top).symm.trans ?_
    refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
    change (standardTorus 1).homOfLE _ ≫ (standardTorus 1).topIso.hom ≫ 𝟙 _ = _
    simp only [shrunkAtlas, Scheme.PartialIso.restrictSource, Scheme.PartialIso.refl]
    simp
    exact (Scheme.isoOfEq_hom_ι _ _).symm⟩

/-- The chart of `shrunkAtlas` is not given at the point `x = -1`. -/
theorem shrunkAtlas_source_ne_top : (shrunkAtlas.chart ()).source ≠ ⊤ := fun h =>
  absurd (h ▸ trivial : closedPoint (fun _ => -1) ∈ (shrunkAtlas.chart ()).source)
    (fun h' => (closedPoint_mem_openU_iff _).mp h' rfl)

/-- The complement `{1 + x ≠ 0}` of a positive divisor in `𝔾_m¹`, with the chart
`𝔾_m¹ ⇢ {1 + x ≠ 0}` that is the identity where it is defined. -/
def openAtlas : PositiveAtlas openU.toScheme 1 where
  Index := Unit
  nonempty := inferInstance
  chart _ := (openU.partialIsoOfDense dense_openU).symm
  isPositiveFraction_coordinates _ _ _ := isPositiveFraction_single _ _
  exists_positive_basicOpen_le_domain _ := ⟨onePlusX, onePlusX_ne_zero, coeff_onePlusX_nonneg,
    (openU.partialIsoOfDense dense_openU).symm.toPartialMap.le_domain_toRationalMap⟩

/-- An atlas that is not regular: the chart `𝔾_m¹ ⇢ {1 + x ≠ 0}` is regular only outside the
positive divisor `1 + x = 0`, and does not extend to a morphism at the point `x = -1`. -/
theorem not_isRegular_openAtlas : ¬ openAtlas.IsRegular := by
  intro h
  obtain ⟨φ, -, hφ⟩ := h ()
  obtain ⟨W, hW, hWl, hWr, e⟩ := Scheme.PartialMap.toRationalMap_eq_iff.mp hφ
  have : IsDominant W.ι := Opens.isDominant_ι hW
  have key : φ ≫ openU.ι = 𝟙 _ := by
    apply ext_of_isDominant W.ι
    have hc : (openAtlas.chart ()).toPartialMap.hom = 𝟙 openU.toScheme :=
      (by simp : openU.toScheme.topIso.inv ≫ (⊤ : openU.toScheme.Opens).ι = 𝟙 _)
    have e' : ((standardTorus 1).homOfLE (le_top : W ≤ ⊤) ≫
        (⊤ : (standardTorus 1).Opens).ι ≫ φ) ≫ openU.ι =
        ((standardTorus 1).homOfLE (show W ≤ openU from hWr) ≫ 𝟙 openU.toScheme) ≫
          openU.ι := by
      have := congrArg (· ≫ openU.ι) e
      rwa [Scheme.PartialMap.restrict_hom, Scheme.PartialMap.restrict_hom, hc] at this
    simpa using e'
  have hmem : closedPoint (fun _ => -1) ∈ openU := by
    have h1 : openU.ι (φ (closedPoint fun _ => -1)) = closedPoint fun _ => -1 := by
      rw [← Scheme.Hom.comp_apply, key]
      rfl
    rw [← h1]
    exact (φ (closedPoint fun _ => -1)).2
  exact (closedPoint_mem_openU_iff _).mp hmem rfl

/-- The generic point of `Spec ℤ₍₂₎` as an atlas of rank zero. -/
def atlasZ2 : PositiveAtlas (Spec (.of Z2)) 0 where
  Index := Unit
  nonempty := inferInstance
  chart _ := genericHom.partialIso
  isPositiveFraction_coordinates _ _ j := j.elim0
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg 0, by
    rw [map_one, Scheme.basicOpen_one]
    exact genericHom.partialIso.toPartialMap.le_domain_toRationalMap⟩

/-- A regular atlas whose chart is an open embedding and not an isomorphism; the scheme
`Spec ℤ₍₂₎` is not a scheme over `ℚ`. -/
theorem atlasZ2_isRegular : atlasZ2.IsRegular := fun _ =>
  ⟨genericHom, inferInstance, by
    refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
    simp [atlasZ2, Scheme.Hom.partialIso, Scheme.Opens.partialIsoOfDense,
      Scheme.PartialIso.trans', Scheme.PartialIso.ofIso]
    exact (Scheme.isoOfEq_hom_ι_assoc _ _ _).symm⟩

/-- The Laurent polynomials in one indexed variable are those in one variable. -/
def laurentEquiv : (LaurentPolynomial ℚ) ≃+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  (AddMonoidAlgebra.domCongr ℚ ℚ (Finsupp.uniqueAddEquiv (default : Fin 1)).symm).toRingEquiv

/-- The inclusion `𝔾_m ⊂ 𝔸¹` over `ℚ`. -/
def lineHom : standardTorus 1 ⟶ Spec (.of (Polynomial ℚ)) :=
  Spec.map laurentEquiv.toCommRingCatIso.hom ≫
    Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))

instance : IsOpenImmersion lineHom := by
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (algebraMap (Polynomial ℚ) (LaurentPolynomial ℚ)))) :=
    IsOpenImmersion.of_isLocalization Polynomial.X
  unfold lineHom; infer_instance

instance : IsDominant lineHom := by
  rw [isDominant_iff]
  exact lineHom.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)

/-- The affine line over `ℚ` with the chart `𝔾_m ⊂ 𝔸¹`. -/
def lineAtlas : PositiveAtlas (Spec (.of (Polynomial ℚ))) 1 where
  Index := Unit
  nonempty := inferInstance
  chart _ := lineHom.partialIso
  isPositiveFraction_coordinates _ _ _ := isPositiveFraction_single _ _
  exists_positive_basicOpen_le_domain _ := ⟨1, one_ne_zero, coeff_one_nonneg 1, by
    rw [map_one, Scheme.basicOpen_one]
    exact lineHom.partialIso.toPartialMap.le_domain_toRationalMap⟩

/-- A regular atlas over `ℚ` whose chart is an open embedding onto a proper open subset: the
affine line with the chart `𝔾_m ⊂ 𝔸¹`. -/
theorem lineAtlas_isRegular : lineAtlas.IsRegular := fun _ =>
  ⟨lineHom, inferInstance, by
    refine congrArg Scheme.PartialMap.toRationalMap (Scheme.PartialMap.ext _ _ rfl ?_)
    simp [lineAtlas, Scheme.Hom.partialIso, Scheme.Opens.partialIsoOfDense,
      Scheme.PartialIso.trans', Scheme.PartialIso.ofIso]
    exact (Scheme.isoOfEq_hom_ι_assoc _ _ _).symm⟩

/-- No morphism from the torus to the affine line is an isomorphism, as the only units of
`ℚ[X]` are the constants. -/
theorem not_isIso_hom_line (φ : standardTorus 1 ⟶ Spec (.of (Polynomial ℚ))) : ¬ IsIso φ := by
  intro h
  obtain ⟨f, rfl⟩ := Spec.map_surjective φ
  let e : Polynomial ℚ ≃+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
    RingEquiv.ofBijective f.hom (isIso_SpecMap_iff.mp h)
  have hu : IsUnit (AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) (1 : ℚ)) :=
    IsUnit.of_mul_eq_one _ (single_mul_single_neg _)
  obtain ⟨c, -, hc⟩ := Polynomial.isUnit_iff.mp (hu.map e.symm)
  have h1 : e (Polynomial.C c) = AddMonoidAlgebra.single (Finsupp.single (0 : Fin 1) (1 : ℤ)) 1 := by
    rw [hc, e.apply_symm_apply]
  have h2 : e (Polynomial.C c) = algebraMap ℚ _ c :=
    RingHom.congr_fun (Subsingleton.elim (e.toRingHom.comp Polynomial.C) (algebraMap ℚ _)) c
  rw [h2, AddMonoidAlgebra.coe_algebraMap, Function.comp_apply] at h1
  have := congrArg (fun p => p.coeff (Finsupp.single (0 : Fin 1) (1 : ℤ))) h1
  simp [Finsupp.single_eq_of_ne] at this

/-! ### Positive schemes -/

/-- The torus `𝔾_mⁿ` over `ℚ` with its tautological atlas is a positive scheme. -/
def torus (n : ℕ) : PositiveScheme where
  toScheme := standardTorus n
  rank := n
  atlas := tautAtlas n

/-- The torus `𝔾_mⁿ` over `ℚ` with the two charts `x` and `x⁻¹` is a positive scheme. -/
def torusInv (n : ℕ) : PositiveScheme where
  toScheme := standardTorus n
  rank := n
  atlas := invAtlas n

/-- The complement `{1 + x ≠ 0}` of a positive divisor in `𝔾_m¹` is a positive scheme whose
atlas is not regular. -/
def openScheme : PositiveScheme :=
  @PositiveScheme.mk openU.toScheme inferInstance
    ⟨openU.ι ≫ (standardTorus 1 ↘ Spec (.of ℚ))⟩ 1 openAtlas

/-- The affine line over `ℚ` with `lineAtlas` is a positive scheme. -/
def lineScheme : PositiveScheme :=
  @PositiveScheme.mk (Spec (.of (Polynomial ℚ))) inferInstance
    ⟨Spec.map (CommRingCat.ofHom (algebraMap ℚ (Polynomial ℚ)))⟩ 1 lineAtlas

/-- The affine line with the chart `𝔾_m ⊂ 𝔸¹` is a positive scheme over `ℚ` whose atlas is
regular and whose chart is no isomorphism: the torus and the line are not isomorphic. -/
theorem isRegular_atlas_lineScheme : lineScheme.atlas.IsRegular ∧
    IsEmpty (standardTorus 1 ≅ lineScheme.toScheme) :=
  ⟨lineAtlas_isRegular, ⟨fun e => not_isIso_hom_line e.hom e.isIso_hom⟩⟩

/-- A positive scheme carries its positive coordinate systems: the torus `torus n` has one, the
torus `torusInv n` has two. -/
theorem card_atlas_index (n : ℕ) :
    Nat.card (torus n).atlas.Index = 1 ∧ Nat.card (torusInv n).atlas.Index = 2 :=
  ⟨(by simp : Nat.card Unit = 1), (by simp : Nat.card Bool = 2)⟩

/-- The atlas of the positive scheme `torus n` is regular. -/
theorem isRegular_atlas_torus (n : ℕ) : (torus n).atlas.IsRegular :=
  tautAtlas_isRegular n

/-- The atlas of the positive scheme `openScheme` is not regular. -/
theorem not_isRegular_atlas_openScheme : ¬ openScheme.atlas.IsRegular :=
  not_isRegular_openAtlas

/-- The positive part of the positive scheme `torus n`: the real points with positive
coordinates. -/
theorem mem_positivePart_torus_iff {n : ℕ} (p : Spec (.of ℝ) ⟶ (torus n).toScheme) :
    p ∈ (torus n).atlas.positivePart ↔ ∀ j, 0 < standardTorus.coordinateValue p j :=
  mem_positivePart_tautAtlas_iff p

/-- The atlas is part of a positive scheme: the torus with the chart `x` and the torus with the
charts `x`, `x⁻¹` have the same underlying scheme and are different positive schemes, with one
and with two positive coordinate systems. -/
theorem torus_ne_torusInv (n : ℕ) :
    (torus n).toScheme = (torusInv n).toScheme ∧ torus n ≠ torusInv n :=
  ⟨rfl, fun h => by
    have h1 := (card_atlas_index n).1
    rw [h, (card_atlas_index n).2] at h1
    exact absurd h1 (by norm_num)⟩

/-- The atlas is a datum of a positive scheme and not a property of its scheme: two positive
schemes with the same underlying scheme and the same rank can be different. -/
theorem exists_toScheme_eq_rank_eq_ne :
    ∃ P Q : PositiveScheme, P.toScheme = Q.toScheme ∧ P.rank = Q.rank ∧ P ≠ Q :=
  ⟨torus 0, torusInv 0, rfl, rfl, (torus_ne_torusInv 0).2⟩

/-- The structure morphism to `Spec ℚ` of a positive scheme is no additional datum: a scheme has
at most one. -/
theorem over_eq (P : PositiveScheme) (o : P.toScheme.Over (Spec (.of ℚ))) : o = P.over := by
  obtain ⟨f⟩ := o
  have h : ∀ o' : P.toScheme.Over (Spec (.of ℚ)),
      (⟨f⟩ : P.toScheme.Over (Spec (.of ℚ))) = o' := by
    rintro ⟨g⟩
    rw [hom_spec_rat_ext f g]
  exact h _

/-- No positive scheme has underlying scheme `Spec ℤ₍₂₎`: it carries a regular atlas
(`atlasZ2`) and is not a scheme over `ℚ`. -/
theorem isEmpty_iso_specZ2 (P : PositiveScheme) : IsEmpty (P.toScheme ≅ Spec (.of Z2)) :=
  ⟨fun e => isEmpty_hom_specRat.false (e.inv ≫ (P.toScheme ↘ Spec (.of ℚ)))⟩

/-- No positive scheme has underlying scheme two points `Spec (ℚ × ℚ)`: it is not
irreducible. -/
theorem isEmpty_iso_spec_prod (P : PositiveScheme) :
    IsEmpty (P.toScheme ≅ Spec (.of (ℚ × ℚ))) :=
  ⟨fun e => by
    have h : IrreducibleSpace (PrimeSpectrum (ℚ × ℚ)) :=
      e.hom.homeomorph.irreducibleSpace_iff.mp inferInstance
    rw [PrimeSpectrum.irreducibleSpace_iff_isPrime_nilradical, nilradical_eq_zero] at h
    have h2 := h.mem_or_mem (x := ((1 : ℚ), (0 : ℚ))) (y := ((0 : ℚ), (1 : ℚ))) (by simp)
    rcases h2 with h2 | h2 <;> simp at h2⟩

end PositiveAtlasSanity

end

noncomputable section

namespace PositiveAtlasPointExample

open AlgebraicGeometry AlgebraicGeometry.LaurentRealPoint PositiveAtlasSanity

/-!
### Points of the torus with positive real values

A vector `u` of positive real numbers gives a point of the torus `𝔾_mⁿ`, with its tautological
atlas, with values in the semifield of positive real numbers: a positive function `a / b` goes
to `a(u) / b(u)` (`realPoint`). Every point with positive real values is of this form, so that
these points are the vectors of `n` positive real numbers (`bijective_toFun_coordinate`).
-/

/-- A non-zero Laurent polynomial without negative coefficients takes a positive value at every
vector of positive real numbers. -/
theorem evalAt_pos {n : ℕ} (u : Fin n → ℝˣ) (hu : ∀ j, 0 < (u j : ℝ))
    {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : a ≠ 0) (hnn : ∀ m, 0 ≤ a.coeff m) :
    0 < evalAt u a := by
  classical
  have hchar : ∀ m : Fin n →₀ ℤ, 0 < unitChar u (Multiplicative.ofAdd m) := fun m => by
    change 0 < ((∏ j, u j ^ (m j) : ℝˣ) : ℝ)
    rw [Units.coe_prod]
    exact Finset.prod_pos fun j _ => by
      rw [Units.val_zpow_eq_zpow_val]
      exact zpow_pos (hu j) _
  change 0 < (AddMonoidAlgebra.lift ℚ ℝ (Fin n →₀ ℤ) (unitChar u)) a
  rw [AddMonoidAlgebra.lift_apply, Finsupp.sum]
  obtain ⟨m, hm⟩ : ∃ m, a.coeff m ≠ 0 := by
    by_contra h
    exact ha (AddMonoidAlgebra.coeff_injective
      (Finsupp.ext fun m => not_not.mp (not_exists.mp h m)))
  refine Finset.sum_pos' (fun m _ => ?_) ⟨m, Finsupp.mem_support_iff.mpr hm, ?_⟩
  · rw [Rat.smul_def]
    exact mul_nonneg (by exact_mod_cast hnn m) (hchar m).le
  · rw [Rat.smul_def]
    exact mul_pos (by exact_mod_cast (hnn m).lt_of_ne' hm) (hchar m)

variable {n : ℕ}

/-- A positive function of the torus with its tautological atlas is a quotient `a / b` of two
non-zero Laurent polynomials without negative coefficients. -/
theorem exists_mul_algebraMap_eq (f : (tautAtlas n).positiveSemifield) :
    ∃ a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ), a ≠ 0 ∧ b ≠ 0 ∧ (∀ m, 0 ≤ a.coeff m) ∧
      (∀ m, 0 ≤ b.coeff m) ∧
      (f : (standardTorus n).functionField) *
        algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ b =
        algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ a := by
  have h := f.2 ()
  change IsPositiveFraction (Scheme.PartialIso.refl (standardTorus n)).coordinates _ at h
  rw [coordinates_refl] at h
  obtain ⟨a, b, ha, hb, hac, hbc, -, e⟩ := h
  exact ⟨a, b, ha, hb, hac, hbc, e⟩

/-- The numerator chosen for a positive function of the torus. -/
def num (f : (tautAtlas n).positiveSemifield) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) :=
  (exists_mul_algebraMap_eq f).choose

/-- The denominator chosen for a positive function of the torus. -/
def den (f : (tautAtlas n).positiveSemifield) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) :=
  (exists_mul_algebraMap_eq f).choose_spec.choose

theorem num_den_spec (f : (tautAtlas n).positiveSemifield) :
    num f ≠ 0 ∧ den f ≠ 0 ∧ (∀ m, 0 ≤ (num f).coeff m) ∧ (∀ m, 0 ≤ (den f).coeff m) ∧
      (f : (standardTorus n).functionField) *
        algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ (den f) =
        algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ (num f) :=
  (exists_mul_algebraMap_eq f).choose_spec.choose_spec

variable (u : Fin n → ℝˣ) (hu : ∀ j, 0 < (u j : ℝ))

include hu in
theorem evalAt_num_pos (f : (tautAtlas n).positiveSemifield) : 0 < evalAt u (num f) :=
  evalAt_pos u hu (num_den_spec f).1 (num_den_spec f).2.2.1

include hu in
theorem evalAt_den_pos (f : (tautAtlas n).positiveSemifield) : 0 < evalAt u (den f) :=
  evalAt_pos u hu (num_den_spec f).2.1 (num_den_spec f).2.2.2.1

include hu in
/-- The value `a(u) / b(u)` of a positive function `a / b` at a vector `u` of positive real
numbers does not depend on the numerator and the denominator. -/
theorem evalAt_num_div_evalAt_den (f : (tautAtlas n).positiveSemifield)
    {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (hb : evalAt u b ≠ 0)
    (h : (f : (standardTorus n).functionField) *
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ b =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ a) :
    evalAt u (num f) / evalAt u (den f) = evalAt u a / evalAt u b := by
  have h₀ := (num_den_spec f).2.2.2.2
  have inj : Function.Injective
      (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField) :=
    (functionField_isFractionRing_of_affine (.of (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))).injective
  have key : num f * b = a * den f := by
    apply inj
    rw [map_mul, map_mul, ← h₀, ← h]
    ring
  have key' := congrArg (evalAt u) key
  rw [map_mul, map_mul] at key'
  rw [div_eq_div_iff (evalAt_den_pos u hu f).ne' hb, key']

/-- The point `x = u` of the torus `𝔾_mⁿ`, for a vector `u` of positive real numbers, as a point
of its tautological atlas with values in the semifield of positive real numbers: the positive
function `a / b` goes to `a(u) / b(u)`. -/
def realPoint : (tautAtlas n).Point {x : ℝ // 0 < x} where
  toFun f := ⟨evalAt u (num f) / evalAt u (den f),
    div_pos (evalAt_num_pos u hu f) (evalAt_den_pos u hu f)⟩
  map_add' f g h e := by
    apply Subtype.ext
    rw [Positive.coe_add]
    change evalAt u (num h) / evalAt u (den h) =
      evalAt u (num f) / evalAt u (den f) + evalAt u (num g) / evalAt u (den g)
    have hf := (num_den_spec f).2.2.2.2
    have hg := (num_den_spec g).2.2.2.2
    have hfp := evalAt_den_pos u hu f
    have hgp := evalAt_den_pos u hu g
    rw [evalAt_num_div_evalAt_den u hu h (a := num f * den g + num g * den f)
      (b := den f * den g) (by rw [map_mul]; positivity)
      (by rw [e, map_add, map_mul, map_mul, map_mul, ← hf, ← hg]; ring)]
    rw [map_add, map_mul, map_mul, map_mul]
    field_simp
  map_mul' f g h e := by
    apply Subtype.ext
    rw [Positive.val_mul]
    change evalAt u (num h) / evalAt u (den h) =
      evalAt u (num f) / evalAt u (den f) * (evalAt u (num g) / evalAt u (den g))
    have hf := (num_den_spec f).2.2.2.2
    have hg := (num_den_spec g).2.2.2.2
    have hfp := evalAt_den_pos u hu f
    have hgp := evalAt_den_pos u hu g
    rw [evalAt_num_div_evalAt_den u hu h (a := num f * num g)
      (b := den f * den g) (by rw [map_mul]; positivity)
      (by rw [e, map_mul, map_mul, ← hf, ← hg]; ring)]
    rw [map_mul, map_mul]
    field_simp

/-- The value of the point `x = u` at a positive function `a / b`, for any numerator and
denominator, is `a(u) / b(u)`. -/
theorem realPoint_toFun (f : (tautAtlas n).positiveSemifield)
    {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (hb : evalAt u b ≠ 0)
    (h : (f : (standardTorus n).functionField) *
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ b =
      algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _ a) :
    ((realPoint u hu).toFun f : ℝ) = evalAt u a / evalAt u b :=
  evalAt_num_div_evalAt_den u hu f hb h

/-- A non-zero Laurent polynomial without negative coefficients is a positive function of the
torus. -/
theorem algebraMap_mem_positiveSemifield {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : a ≠ 0)
    (hnn : ∀ m, 0 ≤ a.coeff m) :
    algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField a ∈
      (tautAtlas n).positiveSemifield := fun _ => by
  change IsPositiveFraction (Scheme.PartialIso.refl (standardTorus n)).coordinates _
  rw [coordinates_refl]
  exact ⟨a, 1, ha, one_ne_zero, hnn, coeff_one_nonneg n, by rw [map_one]; exact isUnit_one,
    by rw [map_one, mul_one]⟩

/-- The point `x = u` sends a Laurent polynomial `a` without negative coefficients to its value
`a(u)`. -/
theorem realPoint_algebraMap {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : a ≠ 0)
    (hnn : ∀ m, 0 ≤ a.coeff m) :
    ((realPoint u hu).toFun ⟨_, algebraMap_mem_positiveSemifield ha hnn⟩ : ℝ) = evalAt u a := by
  rw [realPoint_toFun u hu _ (a := a) (b := 1) (by rw [map_one]; exact one_ne_zero)
    (by rw [map_one, mul_one]), map_one, div_one]

/-- The coordinate `xⱼ` is a positive function of the torus. -/
theorem coordinate_mem_positiveSemifield (j : Fin n) :
    algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField
      (AddMonoidAlgebra.single (Finsupp.single j (1 : ℤ)) (1 : ℚ)) ∈
      (tautAtlas n).positiveSemifield :=
  algebraMap_mem_positiveSemifield (by simp) (coeff_single_one_nonneg _)

/-- The point `x = u` takes the value `uⱼ` at the coordinate `xⱼ`. -/
theorem realPoint_coordinate (j : Fin n) :
    ((realPoint u hu).toFun ⟨_, coordinate_mem_positiveSemifield j⟩ : ℝ) = u j :=
  (realPoint_algebraMap u hu (by simp) (coeff_single_one_nonneg _)).trans (evalAt_x u j)

/-- Different vectors of positive real numbers give different points: a point is not determined
by the atlas. -/
theorem realPoint_injective {u v : Fin n → ℝˣ} (hu : ∀ j, 0 < (u j : ℝ))
    (hv : ∀ j, 0 < (v j : ℝ)) (h : realPoint u hu = realPoint v hv) : u = v := by
  funext j
  apply Units.ext
  rw [← realPoint_coordinate u hu j, ← realPoint_coordinate v hv j, h]

/-- The logarithm of the value of the point `x = u` at the coordinate `xⱼ` is the `j`-th
logarithmic coordinate of the positive real point `x = u` of the torus. -/
theorem log_realPoint_coordinate (j : Fin n) :
    Real.log ((realPoint u hu).toFun ⟨_, coordinate_mem_positiveSemifield j⟩ : ℝ) =
      (tautAtlas n).logCoordinates () ⟨pointAt u, (pointAt_mem_positivePart_iff u).mpr hu⟩ j := by
  rw [logCoordinates_tautAtlas, coordinateValue_pointAt, realPoint_coordinate]

/-- The function `1 + x` is a positive function of the torus of rank one. -/
theorem onePlusX_mem_positiveSemifield :
    algebraMap (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ)) (standardTorus 1).functionField onePlusX ∈
      (tautAtlas 1).positiveSemifield :=
  algebraMap_mem_positiveSemifield onePlusX_ne_zero coeff_onePlusX_nonneg

/-- The point `x = 2` of the torus of rank one takes the value `3` at the function `1 + x`. -/
theorem realPoint_two_onePlusX :
    ((realPoint (fun _ : Fin 1 => Units.mk0 (2 : ℝ) two_ne_zero) (fun _ => by simp)).toFun
      ⟨_, onePlusX_mem_positiveSemifield⟩ : ℝ) = 3 :=
  (realPoint_algebraMap _ _ onePlusX_ne_zero coeff_onePlusX_nonneg).trans (by
    rw [evalAt_onePlusX]
    norm_num)

/-- No point of the torus of rank one with positive real values sends the coordinate `x` to `2`
and the function `1 + x` to `4`: sums go to sums. -/
theorem not_exists_toFun_x_eq_two_and_toFun_onePlusX_eq_four :
    ¬ ∃ l : (tautAtlas 1).Point {x : ℝ // 0 < x},
      (l.toFun ⟨_, coordinate_mem_positiveSemifield 0⟩ : ℝ) = 2 ∧
        (l.toFun ⟨_, onePlusX_mem_positiveSemifield⟩ : ℝ) = 4 := by
  rintro ⟨l, hx, h4⟩
  have h1 := PositiveAtlasPointTests.toFun_one (tautAtlas 1) l
    (PositiveAtlasPointTests.one_mem_positiveSemifield _)
  have hadd := l.map_add' ⟨1, PositiveAtlasPointTests.one_mem_positiveSemifield _⟩
    ⟨_, coordinate_mem_positiveSemifield 0⟩ ⟨_, onePlusX_mem_positiveSemifield⟩
    (by simp [onePlusX])
  rw [hadd, h1, Positive.coe_add, hx] at h4
  norm_num at h4

/-! ### Every point with positive real values of the torus is a point `x = u` -/

/-- A point whose value at a positive function is `1` wherever that function is `1`. -/
theorem toFun_eq_one {P : Type*} [Add P] [CommGroup P] (l : (tautAtlas n).Point P)
    (f : (tautAtlas n).positiveSemifield) (hf : (f : (standardTorus n).functionField) = 1) :
    l.toFun f = 1 := by
  have h := l.map_mul' f f f (by rw [hf, mul_one])
  exact mul_left_cancel (a := l.toFun f) (by rw [mul_one]; exact h.symm)

/-- The values of a point at the coordinates `x₁, …, xₙ`, as invertible real numbers. -/
def coords (l : (tautAtlas n).Point {x : ℝ // 0 < x}) : Fin n → ℝˣ := fun j =>
  Units.mk0 (l.toFun ⟨_, coordinate_mem_positiveSemifield j⟩ : ℝ)
    (l.toFun ⟨_, coordinate_mem_positiveSemifield j⟩).2.ne'

theorem coords_pos (l : (tautAtlas n).Point {x : ℝ // 0 < x}) (j : Fin n) :
    0 < (coords l j : ℝ) :=
  (l.toFun ⟨_, coordinate_mem_positiveSemifield j⟩).2

/-- The point `l` takes at the Laurent polynomial `a` the value of `a` at the coordinates of
`l`. -/
def EvalsAt (l : (tautAtlas n).Point {x : ℝ // 0 < x}) (a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    Prop :=
  ∀ hx : algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField a ∈
      (tautAtlas n).positiveSemifield,
    (l.toFun ⟨_, hx⟩ : ℝ) = evalAt (coords l) a

variable (l : (tautAtlas n).Point {x : ℝ // 0 < x})

theorem evalsAt_one : EvalsAt l 1 := fun hx => by
  rw [toFun_eq_one l ⟨_, hx⟩ (map_one _), map_one]
  rfl

theorem evalsAt_mul {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : EvalsAt l a) (hb : EvalsAt l b)
    (hxa : algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField a ∈
      (tautAtlas n).positiveSemifield)
    (hxb : algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField b ∈
      (tautAtlas n).positiveSemifield) : EvalsAt l (a * b) := fun hx => by
  rw [l.map_mul' ⟨_, hxa⟩ ⟨_, hxb⟩ ⟨_, hx⟩ (map_mul _ a b), Positive.val_mul, ha hxa, hb hxb,
    map_mul]

theorem evalsAt_add {a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : EvalsAt l a) (hb : EvalsAt l b)
    (hxa : algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField a ∈
      (tautAtlas n).positiveSemifield)
    (hxb : algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField b ∈
      (tautAtlas n).positiveSemifield) : EvalsAt l (a + b) := fun hx => by
  rw [l.map_add' ⟨_, hxa⟩ ⟨_, hxb⟩ ⟨_, hx⟩ (map_add _ a b), Positive.coe_add, ha hxa, hb hxb,
    map_add]

/-- A monomial with a positive coefficient is a positive function of the torus. -/
theorem single_mem_positiveSemifield (m : Fin n →₀ ℤ) {c : ℚ} (hc : 0 < c) :
    algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) (standardTorus n).functionField
      (AddMonoidAlgebra.single m c) ∈ (tautAtlas n).positiveSemifield :=
  algebraMap_mem_positiveSemifield
    (fun h => hc.ne' (by
      have h' := congrArg (fun a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => a.coeff m) h
      simpa using h'))
    (fun k => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hc.le
      · exact le_rfl)

theorem evalsAt_monomial (m : Fin n →₀ ℤ) : EvalsAt l (AddMonoidAlgebra.single m 1) := by
  let S : AddSubgroup (Fin n →₀ ℤ) :=
    { carrier := {m | EvalsAt l (AddMonoidAlgebra.single m 1)}
      add_mem' := fun {m₁ m₂} h₁ h₂ => by
        change EvalsAt l (AddMonoidAlgebra.single (m₁ + m₂) 1)
        have e : (AddMonoidAlgebra.single (m₁ + m₂) 1 : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) =
            AddMonoidAlgebra.single m₁ 1 * AddMonoidAlgebra.single m₂ 1 := by
          rw [AddMonoidAlgebra.single_mul_single, mul_one]
        rw [e]
        exact evalsAt_mul l h₁ h₂ (single_mem_positiveSemifield m₁ one_pos)
          (single_mem_positiveSemifield m₂ one_pos)
      zero_mem' := by
        change EvalsAt l (AddMonoidAlgebra.single 0 1)
        rw [← AddMonoidAlgebra.one_def]
        exact evalsAt_one l
      neg_mem' := fun {m} hm => by
        change EvalsAt l (AddMonoidAlgebra.single (-m) 1)
        intro hx
        have e : (AddMonoidAlgebra.single (-m) 1 : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) *
            AddMonoidAlgebra.single m 1 = 1 := by
          rw [AddMonoidAlgebra.single_mul_single, neg_add_cancel, mul_one,
            ← AddMonoidAlgebra.one_def]
        have h1 := l.map_mul' ⟨_, hx⟩ ⟨_, single_mem_positiveSemifield m one_pos⟩
          ⟨1, PositiveAtlasPointTests.one_mem_positiveSemifield _⟩
          (by rw [← map_mul, e, map_one])
        rw [PositiveAtlasPointTests.toFun_one] at h1
        have h2 := congrArg Subtype.val h1
        rw [Positive.val_mul, Positive.val_one, hm (single_mem_positiveSemifield m one_pos)]
          at h2
        have h3 := congrArg (evalAt (coords l)) e
        rw [map_mul, map_one] at h3
        have h0 : evalAt (coords l) (AddMonoidAlgebra.single m 1) ≠ 0 := fun h0 => by
          rw [h0, mul_zero] at h3
          exact zero_ne_one h3
        exact mul_right_cancel₀ h0 (h2.symm.trans h3.symm) }
  have hS : ∀ j, Finsupp.single j (1 : ℤ) ∈ S := fun j hx => by
    rw [evalAt_x]
    rfl
  have hm : m ∈ S := by
    induction m using Finsupp.induction_linear with
    | zero => exact S.zero_mem
    | add f g hf hg => exact S.add_mem hf hg
    | single j k =>
      have e : Finsupp.single j k = k • Finsupp.single j (1 : ℤ) := by
        rw [Finsupp.smul_single, smul_eq_mul, mul_one]
      rw [e]
      exact S.zsmul_mem (hS j) k
  exact hm

theorem evalsAt_natCast (k : ℕ) (hk : 1 ≤ k) : EvalsAt l (AddMonoidAlgebra.single 0 (k : ℚ)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    rw [Nat.cast_one, ← AddMonoidAlgebra.one_def]
    exact evalsAt_one l
  | succ k hk ih =>
    have e : (AddMonoidAlgebra.single 0 ((k + 1 : ℕ) : ℚ) :
        AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) =
        AddMonoidAlgebra.single 0 (k : ℚ) + AddMonoidAlgebra.single 0 1 := by
      rw [← AddMonoidAlgebra.single_add, Nat.cast_add, Nat.cast_one]
    rw [e]
    have hone : EvalsAt l (AddMonoidAlgebra.single 0 1) := by
      rw [← AddMonoidAlgebra.one_def]
      exact evalsAt_one l
    exact evalsAt_add l ih hone (single_mem_positiveSemifield 0 (by exact_mod_cast hk))
      (single_mem_positiveSemifield 0 one_pos)

theorem evalsAt_const {c : ℚ} (hc : 0 < c) : EvalsAt l (AddMonoidAlgebra.single 0 c) := fun hx => by
  have hnum : 0 < c.num := Rat.num_pos.mpr hc
  have hp : ((c.num.toNat : ℕ) : ℚ) = c * c.den := by
    rw [Rat.mul_den_eq_num, ← Int.cast_natCast, Int.toNat_of_nonneg hnum.le]
  have hp1 : 1 ≤ c.num.toNat := by omega
  have hq1 : 1 ≤ c.den := Nat.one_le_iff_ne_zero.mpr c.den_nz
  have hp0 : (0 : ℚ) < (c.num.toNat : ℕ) := by exact_mod_cast hp1
  have hq0 : (0 : ℚ) < (c.den : ℕ) := by exact_mod_cast hq1
  have e : (AddMonoidAlgebra.single 0 ((c.num.toNat : ℕ) : ℚ) :
      AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) =
      AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single 0 ((c.den : ℕ) : ℚ) := by
    rw [AddMonoidAlgebra.single_mul_single, add_zero, hp]
  have h1 := l.map_mul' ⟨_, hx⟩ ⟨_, single_mem_positiveSemifield 0 hq0⟩
    ⟨_, single_mem_positiveSemifield 0 hp0⟩ (by rw [← map_mul, ← e])
  have h2 := congrArg Subtype.val h1
  rw [Positive.val_mul, evalsAt_natCast l _ hp1 (single_mem_positiveSemifield 0 hp0),
    evalsAt_natCast l _ hq1 (single_mem_positiveSemifield 0 hq0), e, map_mul] at h2
  have h0 : evalAt (coords l) (AddMonoidAlgebra.single 0 ((c.den : ℕ) : ℚ)) ≠ 0 :=
    (evalAt_pos (coords l) (coords_pos l) (fun h => hq0.ne' (by
      have h' := congrArg (fun a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => a.coeff 0) h
      simp at h')) (fun k => by
      rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hq0.le
      · exact le_rfl)).ne'
  exact (mul_right_cancel₀ h0 h2).symm

theorem evalsAt_single (m : Fin n →₀ ℤ) {c : ℚ} (hc : 0 < c) :
    EvalsAt l (AddMonoidAlgebra.single m c) := by
  have e : (AddMonoidAlgebra.single m c : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) =
      AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m 1 := by
    rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  rw [e]
  exact evalsAt_mul l (evalsAt_const l hc) (evalsAt_monomial l m)
    (single_mem_positiveSemifield 0 hc) (single_mem_positiveSemifield m one_pos)

theorem evalsAt_sum (s : Finset (Fin n →₀ ℤ)) (hs : s.Nonempty) (c : (Fin n →₀ ℤ) → ℚ)
    (hc : ∀ m ∈ s, 0 < c m) :
    (∑ m ∈ s, AddMonoidAlgebra.single m (c m) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) ≠ 0 ∧
      (∀ k, 0 ≤ (∑ m ∈ s, AddMonoidAlgebra.single m (c m) :
        AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff k) ∧
      EvalsAt l (∑ m ∈ s, AddMonoidAlgebra.single m (c m)) := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton m =>
    have hm := hc m (Finset.mem_singleton_self m)
    rw [Finset.sum_singleton]
    refine ⟨fun h => hm.ne' ?_, fun k => ?_, evalsAt_single l m hm⟩
    · have h' := congrArg (fun a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => a.coeff m) h
      simpa using h'
    · rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      split_ifs
      · exact hm.le
      · exact le_rfl
  | cons m s hm hs ih =>
    obtain ⟨h0, hnn, hg⟩ := ih fun m' h' => hc m' (Finset.mem_cons_of_mem h')
    have hm' := hc m (Finset.mem_cons_self m s)
    rw [Finset.sum_cons]
    have hnn' : ∀ k, 0 ≤ (AddMonoidAlgebra.single m (c m) +
        ∑ m ∈ s, AddMonoidAlgebra.single m (c m) : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)).coeff k :=
      fun k => by
        rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
        refine add_nonneg ?_ (hnn k)
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
        split_ifs
        · exact hm'.le
        · exact le_rfl
    refine ⟨fun h => ?_, hnn', evalsAt_add l (evalsAt_single l m hm') hg
      (single_mem_positiveSemifield m hm') (algebraMap_mem_positiveSemifield h0 hnn)⟩
    have h' := congrArg (fun a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) => a.coeff m) h
    simp only [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_single,
      Finsupp.single_eq_same, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at h'
    linarith [hnn m]

/-- A point with positive real values takes at every non-zero Laurent polynomial `a` without
negative coefficients the value of `a` at the coordinates of the point. -/
theorem toFun_algebraMap {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)} (ha : a ≠ 0)
    (hnn : ∀ m, 0 ≤ a.coeff m) :
    (l.toFun ⟨_, algebraMap_mem_positiveSemifield ha hnn⟩ : ℝ) = evalAt (coords l) a := by
  have hs : a.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h0 => ha (AddMonoidAlgebra.coeff_eq_zero.mp h0)
  have key := (evalsAt_sum l a.coeff.support hs a.coeff fun m hm =>
    lt_of_le_of_ne (hnn m) (Ne.symm (Finsupp.mem_support_iff.mp hm))).2.2
  have e : ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) = a :=
    AddMonoidAlgebra.sum_coeff_single a
  rw [e] at key
  exact key _

/-- Two points with the same values are equal. -/
theorem point_ext {P : Type*} [Add P] [Mul P] {l l' : (tautAtlas n).Point P}
    (h : l.toFun = l'.toFun) : l = l' := by
  cases l
  cases l'
  cases h
  rfl

/-- Every point of the torus with positive real values is the point `x = u` for the vector `u`
of its values at the coordinates. -/
theorem eq_realPoint : l = realPoint (coords l) (coords_pos l) := by
  have hfun : l.toFun = (realPoint (coords l) (coords_pos l)).toFun := by
    funext f
    obtain ⟨ha, hb, hna, hnb, e⟩ := num_den_spec f
    have h1 := l.map_mul' f ⟨_, algebraMap_mem_positiveSemifield hb hnb⟩
      ⟨_, algebraMap_mem_positiveSemifield ha hna⟩ e.symm
    have h2 := congrArg Subtype.val h1
    rw [Positive.val_mul, toFun_algebraMap l ha hna, toFun_algebraMap l hb hnb] at h2
    apply Subtype.ext
    change (l.toFun f : ℝ) = evalAt (coords l) (num f) / evalAt (coords l) (den f)
    rw [h2, mul_div_cancel_right₀ _ (evalAt_den_pos (coords l) (coords_pos l) f).ne']
  exact point_ext hfun

/-- The points of the torus `𝔾_mⁿ` with values in the semifield of positive real numbers are
the vectors of `n` positive real numbers: a point is given by its values at the coordinates
`x₁, …, xₙ`, and every vector of positive real numbers occurs. -/
theorem bijective_toFun_coordinate (n : ℕ) :
    Function.Bijective (fun (l : (tautAtlas n).Point {x : ℝ // 0 < x}) (j : Fin n) =>
      l.toFun ⟨_, coordinate_mem_positiveSemifield j⟩) := by
  constructor
  · intro l l' h
    have hc : coords l = coords l' := funext fun j =>
      Units.ext (congrArg Subtype.val (congrFun h j))
    rw [eq_realPoint l, eq_realPoint l']
    congr 1
  · intro v
    exact ⟨realPoint (fun j => Units.mk0 (v j : ℝ) (v j).2.ne') (fun j => (v j).2),
      funext fun j => Subtype.ext (realPoint_coordinate _ _ j)⟩

/-! ### Tropical values and the change of chart -/

/-- A point of the torus of rank one with values in a max-plus semifield takes at the function
`1 + x` the larger of `0` and its value at `x`: sums go to maxima. -/
theorem untrop_toFun_onePlusX {R : Type*} [AddCommGroup R] [LinearOrder R]
    (l : (tautAtlas 1).Point (Tropical Rᵒᵈ)) :
    OrderDual.ofDual (Tropical.untrop (l.toFun ⟨_, onePlusX_mem_positiveSemifield⟩)) =
      max 0 (OrderDual.ofDual
        (Tropical.untrop (l.toFun ⟨_, coordinate_mem_positiveSemifield 0⟩))) := by
  have h1 := PositiveAtlasPointTests.toFun_one (tautAtlas 1) l
    (PositiveAtlasPointTests.one_mem_positiveSemifield _)
  rw [l.map_add' ⟨1, PositiveAtlasPointTests.one_mem_positiveSemifield _⟩
    ⟨_, coordinate_mem_positiveSemifield 0⟩ ⟨_, onePlusX_mem_positiveSemifield⟩
    (by simp [onePlusX]), h1, Tropical.untrop_add]
  rfl

/-- An integral lamination of the torus of rank one takes at `1 + x` the larger of `0` and its
value at `x`: the addition of the tropical semifield is the maximum. -/
theorem laminationSpace_onePlusX (l : (tautAtlas 1).laminationSpace ℤ) :
    OrderDual.ofDual (Tropical.untrop (l.toFun ⟨_, onePlusX_mem_positiveSemifield⟩)) =
      max 0 (OrderDual.ofDual
        (Tropical.untrop (l.toFun ⟨_, coordinate_mem_positiveSemifield 0⟩))) :=
  untrop_toFun_onePlusX l

/-- The coordinates of a point change with the chart by the transition map: on the torus with
the charts `x` and `x⁻¹`, the values of a point, with values in any semifield, at the `j`-th
coordinates of the two charts are inverse to each other. -/
theorem toFun_coordinate_invAtlas_mul {P : Type*} [Add P] [CommGroup P] (m : ℕ)
    (l : (invAtlas m).Point P) (j : Fin m) :
    l.toFun ⟨_, fun β => (invAtlas m).isPositiveFraction_coordinates β true j⟩ *
      l.toFun ⟨_, fun β => (invAtlas m).isPositiveFraction_coordinates β false j⟩ = 1 :=
  PositiveAtlasPointTests.toFun_mul_toFun_eq_one _ l _ _ (coordinates_invAtlas_mul m j)

end PositiveAtlasPointExample

end

noncomputable section

namespace PositiveSemifieldTests

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.LaurentRealPoint PositiveAtlasSanity

variable {X : Scheme.{0}} [IrreducibleSpace X] {n : ℕ} (A : PositiveAtlas X n)

/-- Positive functions are closed under sums, products and inverses. -/
theorem positiveSemifield_closed {f g : X.functionField} (hf : f ∈ A.positiveSemifield)
    (hg : g ∈ A.positiveSemifield) :
    f + g ∈ A.positiveSemifield ∧ f * g ∈ A.positiveSemifield ∧
      ∀ h, f * h = 1 → h ∈ A.positiveSemifield :=
  ⟨A.add_mem_positiveSemifield hf hg, A.mul_mem_positiveSemifield hf hg,
    fun _ e α => (hf α).of_mul_eq_one e⟩

/-- A non-zero sum of monomials with non-negative coefficients is, in any chart, a positive
function. -/
theorem coordinates_mem_positiveSemifield (α : A.Index) {a : AddMonoidAlgebra ℚ (Fin n →₀ ℤ)}
    (ha : a ≠ 0) (ha' : ∀ m, 0 ≤ a.coeff m) :
    (A.chart α).coordinates a ∈ A.positiveSemifield := by
  have key : ∀ s : Finset (Fin n →₀ ℤ), s.Nonempty → ∀ c : (Fin n →₀ ℤ) → ℚ,
      (∀ m ∈ s, 0 < c m) →
      (A.chart α).coordinates (∑ m ∈ s, AddMonoidAlgebra.single m (c m)) ∈
        A.positiveSemifield := by
    intro s hs c hc
    induction hs using Finset.Nonempty.cons_induction with
    | singleton m =>
      rw [Finset.sum_singleton]
      exact A.coordinates_single_mem α m (hc m (Finset.mem_singleton_self m))
    | cons m s hm hs ih =>
      rw [Finset.sum_cons, map_add]
      exact A.add_mem_positiveSemifield
        (A.coordinates_single_mem α m (hc m (Finset.mem_cons_self m s)))
        (ih fun m' h' => hc m' (Finset.mem_cons_of_mem h'))
  have h := key a.coeff.support
    (Finsupp.support_nonempty_iff.mpr fun h0 => ha (AddMonoidAlgebra.coeff_eq_zero.mp h0)) a.coeff
    fun m hm => (ha' m).lt_of_ne (Ne.symm (Finsupp.mem_support_iff.mp hm))
  rwa [show ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) = a from
    AddMonoidAlgebra.sum_coeff_single a] at h

/-- A function that is positive in one chart is positive in every chart. -/
theorem mem_positiveSemifield_iff_exists (f : X.functionField) :
    f ∈ A.positiveSemifield ↔ ∃ α, IsPositiveFraction (A.chart α).coordinates f := by
  refine ⟨fun h => A.nonempty.elim fun α => ⟨α, h α⟩, fun ⟨α, a, b, ha, hb, ha', hb', hu, e⟩ β => ?_⟩
  obtain ⟨r, s, hr, hs, hr', hs', us, ea⟩ := coordinates_mem_positiveSemifield A α ha ha' β
  obtain ⟨p, q, hp, hq, hp', hq', uq, eb⟩ := coordinates_mem_positiveSemifield A α hb hb' β
  refine ⟨r * q, p * s, mul_ne_zero hr hq, mul_ne_zero hp hs,
    latticeTorus.coeff_mul_nonneg_of_nonneg hr' hq',
    latticeTorus.coeff_mul_nonneg_of_nonneg hp' hs',
    by rw [map_mul, ← eb]; exact (hu.mul uq).mul us, ?_⟩
  rw [map_mul, map_mul, ← eb, ← ea, ← e]
  ring

/-- The function `0` is not a positive function of the torus. -/
theorem zero_notMem_positiveSemifield (n : ℕ) :
    (0 : (standardTorus n).functionField) ∉ (tautAtlas n).positiveSemifield := by
  intro h
  obtain ⟨a, b, ha, -, -, -, -, e⟩ := h ()
  change _ * (Scheme.PartialIso.refl (standardTorus n)).coordinates b =
    (Scheme.PartialIso.refl (standardTorus n)).coordinates a at e
  rw [coordinates_refl, zero_mul] at e
  exact ha (IsFractionRing.injective _ (standardTorus n).functionField
    (e.symm.trans (map_zero _).symm))

/-- The function `-1` is not a positive function of the torus. -/
theorem neg_one_notMem_positiveSemifield (n : ℕ) :
    (-1 : (standardTorus n).functionField) ∉ (tautAtlas n).positiveSemifield := by
  intro h
  obtain ⟨a, b, ha, -, ha', hb', -, e⟩ := h ()
  change _ * (Scheme.PartialIso.refl (standardTorus n)).coordinates b =
    (Scheme.PartialIso.refl (standardTorus n)).coordinates a at e
  rw [coordinates_refl, neg_one_mul] at e
  exact add_ne_zero_of_coeff_nonneg ha ha' hb'
    (IsFractionRing.injective _ (standardTorus n).functionField
      (by rw [map_add, map_zero, ← e, neg_add_cancel]))

end PositiveSemifieldTests

end

noncomputable section

namespace PositiveAtlasEquivariantTests
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.LaurentRealPoint PositiveAtlasSanity

theorem coordinates_refl_trans (n : ℕ) (φ : standardTorus n ≅ standardTorus n) :
    ((Scheme.PartialIso.refl _).trans (Scheme.PartialIso.ofIso φ)).coordinates =
      (Scheme.PartialIso.ofIso φ).coordinates := by
  let ψ := (Scheme.PartialIso.refl (standardTorus n)).trans (Scheme.PartialIso.ofIso φ)
  have h : ψ.symm.toRationalMap = (Scheme.PartialIso.ofIso φ).symm.toRationalMap := by
    have e : ψ.symm.toPartialMap =
        (Scheme.PartialIso.ofIso φ).symm.toPartialMap.restrict ψ.target ψ.dense_target le_top := by
      refine Scheme.PartialMap.ext _ _ rfl ?_
      simp [ψ, Scheme.PartialMap.restrict, Scheme.PartialIso.trans, Scheme.PartialIso.trans',
        Scheme.PartialIso.refl, Scheme.PartialIso.restrictSource, Scheme.PartialIso.restrictTarget,
        Scheme.PartialIso.ofIso, Scheme.PartialIso.symm, Scheme.PartialIso.toPartialMap]
      rw [Iso.inv_comp_eq, Iso.inv_comp_eq]
      refine Eq.trans ?_ (congrArg (_ ≫ ·) (congrArg (_ ≫ ·)
        (Scheme.homOfLE_ι_assoc _ _ φ.inv).symm))
      rw [Scheme.Hom.isoImage_hom_ι_assoc, Scheme.Hom.isoImage_hom_ι_assoc]
      simp
    exact (congrArg Scheme.PartialMap.toRationalMap e).trans
      (Scheme.PartialMap.restrict_toRationalMap _ _ _ _)
  change (ψ).coordinates = _
  rw [Scheme.PartialIso.coordinates, h]; rfl

/-- The automorphism of the torus whose inverse pulls functions back by a ring automorphism of
the Laurent polynomials. -/
def torusAut (n : ℕ) :
    (AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) →*
      Aut (standardTorus n) where
  toFun e := Scheme.Spec.mapIso e.symm.toCommRingCatIso.op
  map_one' := Iso.ext (Spec.map_id _)
  map_mul' e f := Iso.ext (Spec.map_comp e.symm.toCommRingCatIso.hom f.symm.toCommRingCatIso.hom)

theorem coordinates_torusAut (n : ℕ)
    (e : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) :
    ((Scheme.PartialIso.refl _).trans (Scheme.PartialIso.ofIso (torusAut n e))).coordinates =
      (algebraMap (AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) _).comp e.toRingHom :=
  (coordinates_refl_trans n (torusAut n e)).trans (coordinates_ofIso n _ _ rfl)

/-- The tautological atlas is equivariant under automorphisms of the character lattice. -/
theorem tautAtlas_isEquivariant_of_lattice (n : ℕ) (Γ : Type) [Group Γ] [MulAction Γ (tautAtlas n).Index]
    (ρ : Γ →* (AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)))
    (h : ∀ γ, ∃ a : (Fin n →₀ ℤ) ≃+ (Fin n →₀ ℤ),
      ∀ x, ρ γ x = AddMonoidAlgebra.domCongr ℚ ℚ a x) :
    (tautAtlas n).IsEquivariant Γ ((torusAut n).comp ρ) := by
  intro γ α
  obtain ⟨a, ha⟩ := h γ
  refine ⟨a, ?_⟩
  change ((Scheme.PartialIso.refl _).trans
    (Scheme.PartialIso.ofIso (torusAut n (ρ γ)))).coordinates =
    (Scheme.PartialIso.refl _).coordinates.comp _
  rw [coordinates_torusAut, coordinates_refl]
  exact congrArg _ (RingHom.ext ha)

/-- The automorphisms of the character lattice act on the Laurent polynomials. -/
def latticeHom (n : ℕ) : Multiplicative (AddAut (Fin n →₀ ℤ)) →*
    (AddMonoidAlgebra ℚ (Fin n →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin n →₀ ℤ)) where
  toFun a := (AddMonoidAlgebra.domCongr ℚ ℚ a.toAdd).toRingEquiv
  map_one' := RingEquiv.ext fun x => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => by
    simp; rfl)
  map_mul' a b := RingEquiv.ext fun x => AddMonoidAlgebra.coeff_injective (Finsupp.ext fun m => by
    simp; rfl)

/-- The automorphisms of the lattice, such as the inversion `x ↦ x⁻¹`, fixing the one index, act
equivariantly on the torus with its tautological atlas. -/
theorem tautAtlas_isEquivariant_inversion (n : ℕ) :
    ∃ (_ : MulAction (Multiplicative (AddAut (Fin n →₀ ℤ))) (tautAtlas n).Index)
      (ρ : Multiplicative (AddAut (Fin n →₀ ℤ)) →* Aut (standardTorus n)),
      (tautAtlas n).IsEquivariant _ ρ ∧
        ρ (Multiplicative.ofAdd (AddEquiv.neg _)) = torusAut n (invEquiv n) :=
  let i : MulAction (Multiplicative (AddAut (Fin n →₀ ℤ))) (tautAtlas n).Index :=
    { smul := fun _ α => α, one_smul := fun _ => rfl, mul_smul := fun _ _ _ => rfl }
  ⟨i, (torusAut n).comp (latticeHom n),
    @tautAtlas_isEquivariant_of_lattice n _ _ i _ fun γ => ⟨γ.toAdd, fun _ => rfl⟩, rfl⟩

/-- The algebra endomorphism of the Laurent polynomials in one variable given by `x ↦ c x`. -/
def scaleHom (c : ℚ) (hc : c ≠ 0) :
    AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →ₐ[ℚ] AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  AddMonoidAlgebra.lift ℚ _ (Fin 1 →₀ ℤ)
    { toFun := fun m => AddMonoidAlgebra.single m.toAdd (c ^ m.toAdd 0)
      map_one' := by simp [AddMonoidAlgebra.one_def]
      map_mul' := fun a b => by
        rw [AddMonoidAlgebra.single_mul_single, toAdd_mul, Finsupp.add_apply, zpow_add₀ hc] }

theorem scaleHom_single (c : ℚ) (hc : c ≠ 0) (m : Fin 1 →₀ ℤ) (r : ℚ) :
    scaleHom c hc (AddMonoidAlgebra.single m r) =
      AddMonoidAlgebra.single m (r * c ^ m 0) := by
  simp [scaleHom]

/-- The scaling `x ↦ 2 x` of the Laurent polynomials in one variable. -/
def scaleTwo : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) ≃+* AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) :=
  (AlgEquiv.ofAlgHom (scaleHom 2 two_ne_zero) (scaleHom 2⁻¹ (inv_ne_zero two_ne_zero))
    (AddMonoidAlgebra.algHom_ext (fun m => by
      rw [AlgHom.comp_apply, scaleHom_single, scaleHom_single, inv_zpow]
      simp [inv_mul_cancel₀ (zpow_ne_zero (m 0) (two_ne_zero (α := ℚ)))]) (Subsingleton.elim _ _))
    (AddMonoidAlgebra.algHom_ext (fun m => by
      rw [AlgHom.comp_apply, scaleHom_single, scaleHom_single, inv_zpow]
      simp [mul_inv_cancel₀ (zpow_ne_zero (m 0) (two_ne_zero (α := ℚ)))]) (Subsingleton.elim _ _))).toRingEquiv

/-- The tautological atlas is not equivariant under the translation by `2`: it is not given by
an automorphism of the character lattice. -/
theorem tautAtlas_not_isEquivariant_scale
    [MulAction (Aut (standardTorus 1)) (tautAtlas 1).Index] :
    ¬ (tautAtlas 1).IsEquivariant (Aut (standardTorus 1)) (MonoidHom.id _) := by
  intro h
  obtain ⟨a, ha⟩ := h (torusAut 1 scaleTwo) ()
  change ((Scheme.PartialIso.refl _).trans
    (Scheme.PartialIso.ofIso (torusAut 1 scaleTwo))).coordinates =
    (Scheme.PartialIso.refl _).coordinates.comp _ at ha
  rw [coordinates_torusAut, coordinates_refl] at ha
  have h1 := IsFractionRing.injective (AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ))
    (standardTorus 1).functionField (RingHom.congr_fun ha (AddMonoidAlgebra.single (Finsupp.single 0 1) 1))
  change scaleHom 2 two_ne_zero _ = AddMonoidAlgebra.domCongr ℚ ℚ a _ at h1
  rw [scaleHom_single, AddMonoidAlgebra.domCongr_single (R := ℚ)] at h1
  have h2 := congrArg (fun p => p.coeff (a (Finsupp.single (0 : Fin 1) (1 : ℤ)))) h1
  simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at h2
  split_ifs at h2 <;> simp at h2

end PositiveAtlasEquivariantTests

end

noncomputable section

namespace PositiveFractionTests

open AlgebraicGeometry

/-- Evaluation of Laurent polynomials in one variable at `x = -1`, with complex values. -/
def atNegOne : AddMonoidAlgebra ℚ (Fin 1 →₀ ℤ) →+* ℂ :=
  (Rat.castHom ℂ).comp
    (AddMonoidAlgebra.lift ℚ ℚ (Fin 1 →₀ ℤ)
      { toFun := fun m => (-1 : ℚ) ^ (Multiplicative.toAdd m 0)
        map_one' := rfl
        map_mul' := fun m k => zpow_add₀ (by norm_num) _ _ }).toRingHom

/-- `x = -1` is a zero of `1 + x`, and a quotient over that zero is no value: `i`, which is not
a quotient of two rational numbers, is not a positive fraction at `-1`. -/
theorem not_isPositiveFraction_atNegOne : ¬ IsPositiveFraction atNegOne Complex.I := by
  rintro ⟨a, b, -, -, -, -, hu, e⟩
  have h := congrArg Complex.im e
  simp [atNegOne] at h
  exact hu.ne_zero (by simp [atNegOne, h])

/-- In a field a positive fraction is a quotient `f₁ / f₂` with `f₂` non-zero. -/
theorem isPositiveFraction_iff_div {n : ℕ} {K : Type*} [Field K]
    (ρ : AddMonoidAlgebra ℚ (Fin n →₀ ℤ) →+* K) (f : K) :
    IsPositiveFraction ρ f ↔ ∃ a b : AddMonoidAlgebra ℚ (Fin n →₀ ℤ), a ≠ 0 ∧ b ≠ 0 ∧
      (∀ m, 0 ≤ a.coeff m) ∧ (∀ m, 0 ≤ b.coeff m) ∧ ρ b ≠ 0 ∧ f = ρ a / ρ b := by
  refine exists₂_congr fun a b => and_congr_right fun _ => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => ?_
  rw [isUnit_iff_ne_zero]
  exact and_congr_right fun h => (eq_div_iff h).symm

end PositiveFractionTests

end
