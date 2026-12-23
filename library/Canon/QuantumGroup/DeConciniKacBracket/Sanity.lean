/-
Tests for the bracket of the specialised De Concini–Kac form.
-/
import Mathlib.Data.Complex.Basic
import Canon.QuantumGroup.DeConciniKacBracket
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecialization

/-!
# Tests for `deConciniKacSpecialization.IsBracket`

* A value exists exactly for commuting elements.  For central ones it is unique and central again,
  so that the relation is a bracket on the centre; it is antisymmetric and obeys the Leibniz rule
  and the Jacobi identity.
* For quantum `sl₂` at `ζ = i` the central elements `K²` and `F²` have the bracket
  `8 i F² K²`, which is not zero, and zero is not a value.
* `E` and `K` have no bracket, and `E`, which is not central, has two brackets with itself.
* If `ζ ^ l = 1` the value is `2 l² / ζ` times the quotient of the commutator by
  `l (v ^ l - v ^ (-l))`, the normalisation of De Concini, Kac and Procesi.
-/

noncomputable section

namespace QuantumGroup.DeConciniKacBracketSanity

open Uq
open Uq.deConciniKacSpecialization (mk)

variable {I : Type*} (k : Type*) [Field k] (C : CartanDatum I) (ζ : kˣ)

/-- A bracket has a value exactly for commuting elements. -/
theorem exists_iff_commute (a b : deConciniKacSpecialization k C ζ) :
    (∃ c, deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b c) ↔ a * b = b * a := by
  have ht : mk k C ζ (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) = 0 := by
    rw [map_sub, deConciniKacSpecialization.mk_parameter, AlgHom.commutes, sub_self]
  constructor
  · rintro ⟨c, x, y, z, rfl, rfl, -, h⟩
    change mk k C ζ x * mk k C ζ y = mk k C ζ y * mk k C ζ x
    rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, map_mul, ht, zero_mul]
  · intro h
    obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) a
    obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) b
    obtain ⟨z, hz⟩ := (deConciniKacSpecialization.mk_eq_mk_iff k C ζ (x * y) (y * x)).mp
      ((map_mul (mk k C ζ) x y).trans (h.trans (map_mul (mk k C ζ) y x).symm))
    exact ⟨mk k C ζ z, x, y, z, rfl, rfl, rfl, hz⟩

/-- On central elements the bracket has at most one value. -/
theorem unique {a b c c' : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k _) (hb : b ∈ Subalgebra.center k _)
    (h : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b c)
    (h' : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b c') : c = c' := by
  obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := h
  obtain ⟨x', y', z', hx, hy, rfl, hz'⟩ := h'
  exact deConciniKacSpecialization.mk_commutatorQuotient_unique k C ζ hx.symm hy.symm
    (fun u => (Subalgebra.mem_center_iff.mp ha u).symm)
    (fun u => (Subalgebra.mem_center_iff.mp hb u).symm) hz hz'

/-- The bracket is antisymmetric, for the form of any lattice datum. -/
theorem symm_neg {Λ : Type*} [AddCommGroup Λ] (R : LatticeDatum C Λ)
    {a b c : RingQuot (deConciniKacSpecializationRel k R ζ)}
    (h : deConciniKacSpecialization.IsBracket k R ζ a b c) :
    deConciniKacSpecialization.IsBracket k R ζ b a (-c) := by
  obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := h
  exact ⟨y, x, -z, rfl, rfl, map_neg _ z, by rw [← neg_sub, hz, mul_neg]⟩

/-- For central elements the bracket obeys the Leibniz rule in its second argument. -/
theorem leibniz {a b b' c c' : deConciniKacSpecialization k C ζ}
    (hb' : b' ∈ Subalgebra.center k _)
    (h : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b c)
    (h' : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b' c') :
    deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a (b * b') (c * b' + b * c') := by
  obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := h
  obtain ⟨x', y', z', hx', rfl, rfl, hz'⟩ := h'
  obtain ⟨u, hu⟩ := (deConciniKacSpecialization.mk_eq_mk_iff k C ζ x x').mp hx'.symm
  set t := deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k) with ht
  refine ⟨x, y * y', z * y' + y * z' + y * (u * y' - y' * u), rfl, map_mul _ _ _, ?_, ?_⟩
  · change mk k C ζ _ = mk k C ζ z * mk k C ζ y' + mk k C ζ y * mk k C ζ z'
    rw [map_add, map_add, map_mul, map_mul, map_mul, map_sub, map_mul, map_mul,
      ← Subalgebra.mem_center_iff.mp (show mk k C ζ y' ∈ Subalgebra.center k _ from hb') (mk k C ζ u), sub_self, mul_zero, add_zero]
  · have e : ∀ v w, t * (v * w) = v * (t * w) := fun v w => by
      rw [← mul_assoc, ht, deConciniKacSpecialization.parameter_sub_mul_comm k C ζ v, mul_assoc]
    rw [mul_add, mul_add, ← mul_assoc t z, ← hz, e y, e y, mul_sub t, ← mul_assoc t u, e y' u,
      ← hz', ← hu]
    noncomm_ring

/-- The bracket of two central elements is central. -/
theorem mem_center {a b c : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k _) (hb : b ∈ Subalgebra.center k _)
    (h : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b c) :
    c ∈ Subalgebra.center k _ := by
  obtain ⟨x, y, z, rfl, rfl, rfl, hz⟩ := h
  refine Subalgebra.mem_center_iff.mpr fun w => ?_
  obtain ⟨w, rfl⟩ :=
    RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) w
  change mk k C ζ w * mk k C ζ z = mk k C ζ z * mk k C ζ w
  have hcx : ∀ v, mk k C ζ v * mk k C ζ x = mk k C ζ x * mk k C ζ v :=
    fun v => Subalgebra.mem_center_iff.mp ha (mk k C ζ v)
  have hcy : ∀ u, mk k C ζ u * mk k C ζ y = mk k C ζ y * mk k C ζ u :=
    fun u => Subalgebra.mem_center_iff.mp hb (mk k C ζ u)
  obtain ⟨u, hu⟩ := (deConciniKacSpecialization.mk_eq_mk_iff k C ζ (w * x) (x * w)).mp
    (by rw [map_mul, map_mul, hcx])
  obtain ⟨v, hv⟩ := (deConciniKacSpecialization.mk_eq_mk_iff k C ζ (w * y) (y * w)).mp
    (by rw [map_mul, map_mul, hcy])
  have hx := deConciniKacSpecialization.parameter_sub_mul_comm k C ζ x
  have hy := deConciniKacSpecialization.parameter_sub_mul_comm k C ζ y
  have hw := deConciniKacSpecialization.parameter_sub_mul_comm k C ζ w
  have hinj := deConciniKacSpecialization.parameter_sub_mul_injective k C ζ
  set t := deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)
  have h : w * z - z * w = (u * y - y * u) + (x * v - v * x) := by
    refine hinj ?_
    change t * _ = t * _
    simp only [mul_add, mul_sub, ← mul_assoc]
    rw [hw, hy, hx, mul_assoc w t, mul_assoc y t, mul_assoc x t, ← hz, ← hu, ← hv]
    noncomm_ring
  rw [← sub_eq_zero, ← map_mul, ← map_mul, ← map_sub, h, map_add, map_sub, map_sub, map_mul,
    map_mul, map_mul, map_mul, hcy, hcx, sub_self, sub_self, add_zero]

/-- For central elements the bracket obeys the Jacobi identity. -/
theorem jacobi {a b c p q r p' q' r' : deConciniKacSpecialization k C ζ}
    (ha : a ∈ Subalgebra.center k _) (hb : b ∈ Subalgebra.center k _)
    (hc : c ∈ Subalgebra.center k _)
    (hp : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ a b p)
    (hq : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ b c q)
    (hr : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ c a r)
    (hp' : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ p c p')
    (hq' : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ q a q')
    (hr' : deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ r b r') :
    p' + q' + r' = 0 := by
  have lift : ∀ {x y : deConciniKacFormBase k (RootDatum.rootLattice C)} {e : _},
      mk k C ζ x ∈ Subalgebra.center k _ → mk k C ζ y ∈ Subalgebra.center k _ →
      deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ (mk k C ζ x) (mk k C ζ y)
        e → ∃ z, mk k C ζ z = e ∧ x * y - y * x =
          (deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)) * z := by
    intro x y e hx hy he
    obtain ⟨z, hz⟩ := (deConciniKacSpecialization.mk_eq_mk_iff k C ζ (x * y) (y * x)).mp
      ((map_mul (mk k C ζ) x y).trans
        ((Subalgebra.mem_center_iff.mp hy (mk k C ζ x)).trans (map_mul (mk k C ζ) y x).symm))
    exact ⟨z, unique k C ζ hx hy ⟨x, y, z, rfl, rfl, rfl, hz⟩ he, hz⟩
  have hpc := mem_center k C ζ ha hb hp
  have hqc := mem_center k C ζ hb hc hq
  have hrc := mem_center k C ζ hc ha hr
  obtain ⟨x, rfl⟩ :=
    RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) a
  obtain ⟨y, rfl⟩ :=
    RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) b
  obtain ⟨w, rfl⟩ :=
    RingQuot.mkAlgHom_surjective k (deConciniKacSpecializationRel k (RootDatum.rootLattice C) ζ) c
  obtain ⟨p, rfl, h₁⟩ := lift ha hb hp
  obtain ⟨q, rfl, h₂⟩ := lift hb hc hq
  obtain ⟨r, rfl, h₃⟩ := lift hc ha hr
  obtain ⟨p', rfl, h₁'⟩ := lift hpc hc hp'
  obtain ⟨q', rfl, h₂'⟩ := lift hqc ha hq'
  obtain ⟨r', rfl, h₃'⟩ := lift hrc hb hr'
  have hx := deConciniKacSpecialization.parameter_sub_mul_comm k C ζ x
  have hy := deConciniKacSpecialization.parameter_sub_mul_comm k C ζ y
  have hw := deConciniKacSpecialization.parameter_sub_mul_comm k C ζ w
  have hinj := deConciniKacSpecialization.parameter_sub_mul_injective k C ζ
  set t := deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k)
  have h : p' + q' + r' = 0 := by
    refine hinj (hinj ?_)
    change t * (t * _) = t * (t * _)
    simp only [mul_add, mul_zero]
    rw [← h₁', ← h₂', ← h₃']
    simp only [mul_sub, ← mul_assoc]
    rw [hw, hx, hy, mul_assoc w t, mul_assoc x t, mul_assoc y t, ← h₁, ← h₂, ← h₃]
    noncomm_ring
  rw [← map_add, ← map_add, h, map_zero]

/-! ### The normalisation of De Concini, Kac and Procesi -/

/-- If `ζ ^ l = 1` and the commutator of lifts of `a` and `b` is `l (v ^ l - v ^ (-l))` times an
element with class `c`, then `2 l² / ζ` times `c` is a value of the bracket: dividing by `v - ζ`
multiplies the bracket of De Concini, Kac and Procesi by this constant. -/
theorem isBracket_of_commutator_eq {l : ℕ} (hl : (ζ : k) ^ l = 1)
    {x y z : deConciniKacFormBase k (RootDatum.rootLattice C)}
    (h : ((x * y - y * x : deConciniKacFormBase k (RootDatum.rootLattice C)) :
          Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C)) =
      ((l : RatFunc k) * (RatFunc.X ^ l - (RatFunc.X ^ l)⁻¹)) •
        (z : Uq (RatFunc k) (genericParameter k) (RootDatum.rootLattice C))) :
    deConciniKacSpecialization.IsBracket k (RootDatum.rootLattice C) ζ
      (mk k C ζ x) (mk k C ζ y) ((2 * (l : k) ^ 2 / (ζ : k)) • mk k C ζ z) := by
  let V : laurentSubalgebra k k :=
    ⟨RatFunc.X, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let W : laurentSubalgebra k k := ⟨_, deConciniKacSpecialization.zpow_mem k (-(l : ℤ))⟩
  let z₀ : laurentSubalgebra k k := algebraMap k _ (ζ : k)
  let P : laurentSubalgebra k k :=
    (l : laurentSubalgebra k k) * W * (V ^ l + 1) *
      ∑ i ∈ Finset.range l, V ^ i * z₀ ^ (l - 1 - i)
  have hVW : V ^ l * W = 1 := by
    refine Subtype.ext ?_
    simp [V, W, zpow_neg, genericParameter, pow_ne_zero l (RatFunc.X_ne_zero (K := k))]
  have hP : (V - z₀) * P = (l : laurentSubalgebra k k) * (V ^ l - W) := by
    have hg : (∑ i ∈ Finset.range l, V ^ i * z₀ ^ (l - 1 - i)) * (V - z₀) = V ^ l - 1 := by
      rw [geom_sum₂_mul, ← map_pow, hl, map_one]
    linear_combination (l : laurentSubalgebra k k) * W * (V ^ l + 1) * hg +
      (l : laurentSubalgebra k k) * V ^ l * hVW
  have hev : deConciniKacSpecialization.evalAt k ζ P = 2 * (l : k) ^ 2 / (ζ : k) := by
    have hV : deConciniKacSpecialization.evalAt k ζ V = ζ :=
      adjoinUnitEval_unit _ RatFunc.transcendental_X ζ
    have hW : deConciniKacSpecialization.evalAt k ζ W = 1 := by
      rw [deConciniKacSpecialization.evalAt_zpow]
      simp [hl]
    have hS : deConciniKacSpecialization.evalAt k ζ
        (∑ i ∈ Finset.range l, V ^ i * z₀ ^ (l - 1 - i)) = (l : k) / (ζ : k) := by
      rw [map_sum, Finset.sum_congr rfl (g := fun _ => (ζ : k)⁻¹) fun i hi => ?_]
      · simp [div_eq_mul_inv]
      · have hz : deConciniKacSpecialization.evalAt k ζ z₀ = ζ :=
          (deConciniKacSpecialization.evalAt k ζ).commutes (ζ : k)
        have hi' : i + (l - 1 - i) + 1 = l := by have := Finset.mem_range.mp hi; omega
        refine eq_inv_of_mul_eq_one_left ?_
        rw [map_mul, map_pow, map_pow, hV, hz, ← pow_add, ← pow_succ, hi', hl]
    simp only [P, map_mul, map_add, map_pow, map_natCast, map_one, hV, hW, hl, hS]
    ring
  refine ⟨x, y, deConciniKacSpecialization.scalar k C P * z, rfl, rfl, ?_, ?_⟩
  · change mk k C ζ _ = _
    rw [map_mul, deConciniKacSpecialization.mk_scalar, hev, ← Algebra.smul_def]
    rfl
  · have ht : deConciniKacParameter k (RootDatum.rootLattice C) - algebraMap k _ (ζ : k) =
        deConciniKacSpecialization.scalar k C (V - z₀) := by
      rw [map_sub, AlgHom.commutes]
      rfl
    rw [ht, ← mul_assoc, ← map_mul, hP]
    refine Subtype.ext (h.trans ?_)
    rw [Algebra.smul_def, Subalgebra.coe_mul]
    refine congrArg (fun t => t * (z : Uq (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C))) ?_
    change _ = algebraMap (RatFunc k) _ _
    refine congrArg (algebraMap (RatFunc k) (Uq (RatFunc k) (genericParameter k)
      (RootDatum.rootLattice C))) ?_
    simp [V, W, zpow_neg]
    rfl

/-! ### Quantum `sl₂` at `ζ = i` -/

/-- The complex number `i` as a value of the parameter. -/
abbrev point : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

/-- At `ζ = i` the elements `K²` and `F²` are central, their bracket is `8 i F² K²`, which is
not zero, and zero is not a value. -/
theorem complex_sl2_bracket :
    deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)) point
        (deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 2))
        (deConciniKacSpecialization.F ℂ (CartanDatum.typeA 1) point 0 ^ 2)
        ((8 * Complex.I) • (deConciniKacSpecialization.F ℂ (CartanDatum.typeA 1) point 0 ^ 2 *
          deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 2))) ∧
      ¬ deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)) point
        (deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 2))
        (deConciniKacSpecialization.F ℂ (CartanDatum.typeA 1) point 0 ^ 2) 0 := by
  have h : ((point : ℂˣ) : ℂ) ^ 2 = -1 := by simp
  obtain ⟨x, y, z, hx, hy, hz, hxy⟩ :=
    deConciniKacSpecialization.exists_sl2_sq_commutatorQuotient ℂ point h
  have h8 : -8 * ((point : ℂˣ) : ℂ) ^ 7 = 8 * Complex.I := by
    simp only [Units.val_mk0, show (7 : ℕ) = 2 + 2 + 2 + 1 from rfl, pow_add, Complex.I_sq]
    ring
  rw [h8] at hz
  refine ⟨⟨x, y, z, hx, hy, hz, hxy⟩, fun h0 => ?_⟩
  obtain ⟨hK, hF⟩ := deConciniKacSpecialization.sl2_sq_central ℂ point h two_ne_zero
  have := unique ℂ (CartanDatum.typeA 1) point (Subalgebra.mem_center_iff.mpr fun u => (hK u).symm)
    (Subalgebra.mem_center_iff.mpr fun u => (hF u).symm) ⟨x, y, z, hx, hy, hz, hxy⟩ h0
  rw [← h8] at this
  exact deConciniKacSpecialization.sl2_sq_value_ne_zero ℂ point two_ne_zero this

/-- At `ζ = i` the elements `E` and `K` do not commute, and their bracket has no value. -/
theorem complex_sl2_no_bracket :
    ∀ c, ¬ deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)) point
      (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0)
      (deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 1)) c := by
  intro c hc
  refine deConciniKacSpecialization.sl2_E_not_central ℂ point ?_
    ((exists_iff_commute ℂ (CartanDatum.typeA 1) point _ _).mp ⟨c, hc⟩).symm
  intro h
  have h1 := congrArg Units.val h
  simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, Units.val_one] at h1
  norm_num at h1

/-- At `ζ = i` the element `E` is not central, and both zero and `E K - K E`, which is not zero,
are values of its bracket with itself. -/
theorem complex_sl2_two_brackets :
    deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)) point
        (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0)
        (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0) 0 ∧
      deConciniKacSpecialization.IsBracket ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)) point
        (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0)
        (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0)
        (deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0 *
            deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 1) -
          deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 1) *
            deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0) ∧
      deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0 *
            deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 1) -
          deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 1) *
            deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0 ≠ 0 := by
  obtain ⟨e, he⟩ : ∃ e, mk ℂ (CartanDatum.typeA 1) point e =
    deConciniKacSpecialization.E ℂ (CartanDatum.typeA 1) point 0 := ⟨_, rfl⟩
  obtain ⟨κ, hκ⟩ : ∃ κ, mk ℂ (CartanDatum.typeA 1) point κ =
    deConciniKacSpecialization.K ℂ (CartanDatum.typeA 1) point (Finsupp.single 0 1) := ⟨_, rfl⟩
  refine ⟨⟨e, e, 0, he, he, map_zero _, by rw [sub_self, mul_zero]⟩,
    ⟨e, e + (deConciniKacParameter ℂ (RootDatum.rootLattice (CartanDatum.typeA 1)) -
      algebraMap ℂ _ (point : ℂ)) * κ, e * κ - κ * e, he, ?_, ?_, ?_⟩, fun h => ?_⟩
  · exact ((deConciniKacSpecialization.mk_eq_mk_iff ℂ (CartanDatum.typeA 1) point _ e).mpr
      ⟨κ, add_sub_cancel_left _ _⟩).trans he
  · change mk ℂ (CartanDatum.typeA 1) point _ = _
    rw [map_sub, map_mul, map_mul, he, hκ]
  · rw [mul_add, add_mul, add_sub_add_left_eq_sub, mul_sub, ← mul_assoc, ← mul_assoc,
      deConciniKacSpecialization.parameter_sub_mul_comm ℂ (CartanDatum.typeA 1) point e,
      ← mul_assoc]
  · refine deConciniKacSpecialization.sl2_E_not_central ℂ point (fun h => ?_) (sub_eq_zero.mp h).symm
    have h1 := congrArg Units.val h
    simp only [Units.val_pow_eq_pow_val, Units.val_mk0, Complex.I_sq, Units.val_one] at h1
    norm_num at h1

end QuantumGroup.DeConciniKacBracketSanity

end
