import Canon.Published3.GroupTheory.NonorientableSurfaceGroup
import Mathlib.Algebra.Group.Int.TypeTags
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Tests for the fundamental groups of closed non-orientable surfaces

The group of the Klein bottle is the semidirect product of two infinite cyclic groups in which a
generator of the second inverts the first, and it is also the group `⟨a, b | a² b²⟩` of the surface
with two crosscaps. For `m = 0` the relator with one crosscap presents the group of order two of the
projective plane, and for `m = 1` it presents the group `⟨x, y, z | x² y² z²⟩` of the surface with
three crosscaps. In general its square letter has order two in the abelianised group.
-/

namespace Published3.NonorientableSurfaceGroup.Sanity

open Multiplicative

open scoped commutatorElement

section Klein

/-- Property: the first generator conjugates the second to its inverse. -/
theorem generator_conj : KleinBottleGroup.generator 0 * KleinBottleGroup.generator 1 *
    (KleinBottleGroup.generator 0)⁻¹ = (KleinBottleGroup.generator 1)⁻¹ := by
  have h : KleinBottleGroup.generator 1 * KleinBottleGroup.generator 0 *
      KleinBottleGroup.generator 1 * (KleinBottleGroup.generator 0)⁻¹ = 1 :=
    PresentedGroup.one_of_mem (rels := {kleinBottleRelator}) rfl
  exact eq_inv_of_mul_eq_one_right (by simpa only [mul_assoc] using h)

/-- Every element of the group is a power of the second generator times a power of the first. -/
theorem exists_eq_zpow_mul_zpow (g : KleinBottleGroup) : ∃ m n : ℤ,
    g = KleinBottleGroup.generator 1 ^ m * KleinBottleGroup.generator 0 ^ n := by
  have hg : g ∈ Subgroup.closure (Set.range (PresentedGroup.of
      (rels := {kleinBottleRelator}))) := by
    rw [PresentedGroup.closure_range_of]
    trivial
  have h1 : ∀ m : ℤ, KleinBottleGroup.generator 0 * KleinBottleGroup.generator 1 ^ m =
      KleinBottleGroup.generator 1 ^ (-m) * KleinBottleGroup.generator 0 := fun m => by
    rw [← mul_inv_eq_iff_eq_mul, ← conj_zpow, generator_conj, inv_zpow, zpow_neg]
  have h2 : ∀ m : ℤ, (KleinBottleGroup.generator 0)⁻¹ * KleinBottleGroup.generator 1 ^ m =
      KleinBottleGroup.generator 1 ^ (-m) * (KleinBottleGroup.generator 0)⁻¹ := fun m => by
    rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, h1, neg_neg, mul_inv_cancel_right]
  induction hg using Subgroup.closure_induction_left with
  | one => exact ⟨0, 0, by simp⟩
  | mul_left x hx y _ ih =>
    obtain ⟨m, n, rfl⟩ := ih
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · refine ⟨-m, 1 + n, ?_⟩
      show KleinBottleGroup.generator 0 * _ = _
      rw [← mul_assoc, h1, mul_assoc, zpow_add, zpow_one]
    · refine ⟨1 + m, n, ?_⟩
      rw [zpow_add, zpow_one, mul_assoc]
      rfl
  | inv_mul_cancel x hx y _ ih =>
    obtain ⟨m, n, rfl⟩ := ih
    obtain ⟨i, rfl⟩ := hx
    fin_cases i
    · refine ⟨-m, -1 + n, ?_⟩
      show (KleinBottleGroup.generator 0)⁻¹ * _ = _
      rw [← mul_assoc, h2, mul_assoc, zpow_add, zpow_neg_one]
    · refine ⟨-1 + m, n, ?_⟩
      rw [zpow_add, zpow_neg_one, mul_assoc]
      rfl

/-- Value: the group of the Klein bottle is the semidirect product of two infinite cyclic groups in
which the generator of the second inverts the first: `y` is the generator of the normal factor and
`x` that of the other one. -/
theorem exists_mulEquiv_semidirectProduct :
    ∃ e : KleinBottleGroup ≃* Multiplicative ℤ ⋊[zpowersHom (MulAut (Multiplicative ℤ))
        (MulEquiv.inv (Multiplicative ℤ))] Multiplicative ℤ,
      e (KleinBottleGroup.generator 0) = SemidirectProduct.inr (ofAdd 1) ∧
        e (KleinBottleGroup.generator 1) = SemidirectProduct.inl (ofAdd 1) := by
  let φ := zpowersHom (MulAut (Multiplicative ℤ)) (MulEquiv.inv (Multiplicative ℤ))
  let f : Fin 2 → Multiplicative ℤ ⋊[φ] Multiplicative ℤ :=
    ![SemidirectProduct.inr (ofAdd 1), SemidirectProduct.inl (ofAdd 1)]
  have hf : ∀ r ∈ ({kleinBottleRelator} : Set (FreeGroup (Fin 2))), FreeGroup.lift f r = 1 := by
    rintro _ rfl
    have h1 : φ (ofAdd 1) (ofAdd 1) = (ofAdd 1)⁻¹ := by simp [φ]
    have h2 := SemidirectProduct.inl_aut (φ := φ) (ofAdd 1) (ofAdd 1)
    rw [h1, map_inv, map_inv] at h2
    simp only [kleinBottleRelator, map_mul, map_inv, FreeGroup.lift_apply_of, f, mul_assoc] at h2 ⊢
    exact mul_eq_one_iff_eq_inv'.2 h2.symm
  have h0 : ∀ i, PresentedGroup.toGroup hf (KleinBottleGroup.generator i) = f i := fun i =>
    PresentedGroup.toGroup.of hf
  refine ⟨MulEquiv.ofBijective (PresentedGroup.toGroup hf) ⟨?_, ?_⟩, h0 0, h0 1⟩
  · refine (injective_iff_map_eq_one _).2 fun g hg => ?_
    obtain ⟨m, n, rfl⟩ := exists_eq_zpow_mul_zpow g
    rw [map_mul, map_zpow, map_zpow, h0, h0] at hg
    have h1 : SemidirectProduct.inl (φ := φ) (ofAdd 1 ^ m) * SemidirectProduct.inr (ofAdd 1 ^ n) =
        1 := by
      rw [map_zpow, map_zpow]
      exact hg
    have h2 := congrArg SemidirectProduct.left h1
    have h3 := congrArg SemidirectProduct.right h1
    simp [← ofAdd_zsmul] at h2 h3
    rw [h2, h3, zpow_zero, zpow_zero, mul_one]
  · intro s
    refine ⟨KleinBottleGroup.generator 1 ^ toAdd s.left *
      KleinBottleGroup.generator 0 ^ toAdd s.right, ?_⟩
    rw [map_mul, map_zpow, map_zpow, h0, h0]
    have h1 : f 1 ^ toAdd s.left = SemidirectProduct.inl s.left := by
      rw [show f 1 = SemidirectProduct.inl (ofAdd 1) from rfl, ← map_zpow, ← ofAdd_zsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd]
    have h2 : f 0 ^ toAdd s.right = SemidirectProduct.inr s.right := by
      rw [show f 0 = SemidirectProduct.inr (ofAdd 1) from rfl, ← map_zpow, ← ofAdd_zsmul,
        smul_eq_mul, mul_one, ofAdd_toAdd]
    rw [h1, h2, SemidirectProduct.inl_left_mul_inr_right]

/-- Value: the group of the Klein bottle is the group `⟨a, b | a² b²⟩` of the surface with two
crosscaps, with `a = x y` and `b = x⁻¹`. -/
theorem exists_mulEquiv_twoCrosscaps :
    ∃ e : PresentedGroup {(FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2 : FreeGroup (Fin 2))} ≃*
        KleinBottleGroup,
      e (PresentedGroup.of 0) = KleinBottleGroup.generator 0 * KleinBottleGroup.generator 1 ∧
        e (PresentedGroup.of 1) = (KleinBottleGroup.generator 0)⁻¹ := by
  set x := KleinBottleGroup.generator 0
  set y := KleinBottleGroup.generator 1
  set r : FreeGroup (Fin 2) := FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2
  set a : PresentedGroup {r} := PresentedGroup.of 0
  set b : PresentedGroup {r} := PresentedGroup.of 1
  have hK : x * y * x⁻¹ = y⁻¹ := generator_conj
  have hr : a ^ 2 * b ^ 2 = 1 := PresentedGroup.one_of_mem (rels := {r}) rfl
  have hf : ∀ w ∈ ({r} : Set _), FreeGroup.lift ![x * y, x⁻¹] w = 1 := by
    rintro _ rfl
    have h : (x * y) ^ 2 * x⁻¹ ^ 2 = x * y * x⁻¹ * (x * (x * y * x⁻¹) * x⁻¹) := by
      simp [pow_two, mul_assoc]
    have h1 : x * y⁻¹ * x⁻¹ = y := by rw [← conj_inv, hK, inv_inv]
    simp only [r, map_mul, map_pow, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [h, hK, h1, inv_mul_cancel]
  have hg : ∀ w ∈ ({kleinBottleRelator} : Set _), FreeGroup.lift ![b⁻¹, b * a] w = 1 := by
    rintro _ rfl
    simp only [kleinBottleRelator, map_mul, map_inv, FreeGroup.lift_apply_of, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have h : b * a * b⁻¹ * (b * a) * b⁻¹⁻¹ = b * (a ^ 2 * b ^ 2) * b⁻¹ := by
      simp [pow_two, mul_assoc]
    rw [h, hr, mul_one, mul_inv_cancel]
  have hf' : ∀ i, PresentedGroup.toGroup hf (PresentedGroup.of i) = ![x * y, x⁻¹] i := fun i =>
    PresentedGroup.toGroup.of hf
  have hg' : ∀ i, PresentedGroup.toGroup hg (KleinBottleGroup.generator i) = ![b⁻¹, b * a] i :=
    fun i => PresentedGroup.toGroup.of hg
  refine ⟨MonoidHom.toMulEquiv (PresentedGroup.toGroup hf) (PresentedGroup.toGroup hg) ?_ ?_, ?_,
    ?_⟩
  · refine PresentedGroup.ext fun i => ?_
    rw [MonoidHom.comp_apply, hf']
    fin_cases i
    · show PresentedGroup.toGroup hg (x * y) = a
      rw [map_mul, hg', hg']
      exact inv_mul_cancel_left b a
    · show PresentedGroup.toGroup hg x⁻¹ = b
      rw [map_inv, hg']
      exact inv_inv b
  · refine PresentedGroup.ext fun i => ?_
    show PresentedGroup.toGroup hf (PresentedGroup.toGroup hg (KleinBottleGroup.generator i)) = _
    rw [hg']
    fin_cases i
    · show PresentedGroup.toGroup hf b⁻¹ = x
      rw [map_inv, hf']
      exact inv_inv x
    · show PresentedGroup.toGroup hf (b * a) = y
      rw [map_mul, hf', hf']
      exact inv_mul_cancel_left x y
  · exact hf' 0
  · exact hf' 1

/-- Property: the group of the Klein bottle is not commutative. -/
theorem not_commute_generator :
    ¬ Commute (KleinBottleGroup.generator 0) (KleinBottleGroup.generator 1) := by
  intro h
  obtain ⟨e, -, he⟩ := exists_mulEquiv_semidirectProduct
  have h1 := generator_conj
  rw [h.eq, mul_inv_cancel_right] at h1
  have h2 := congrArg e h1
  rw [map_inv, he, ← map_inv] at h2
  exact absurd (SemidirectProduct.inl_injective h2) (by decide)

end Klein

section Odd

/-- Value: for `m = 0` the relator is `c²`. -/
theorem oddCrosscapRelator_zero : oddCrosscapRelator 0 = FreeGroup.of none ^ 2 := by
  simp [oddCrosscapRelator, SurfaceGroup.relator]

/-- Value: for `m = 1` the relator is `a b a⁻¹ b⁻¹ c²`. -/
theorem oddCrosscapRelator_one : oddCrosscapRelator 1 =
    FreeGroup.of (some (Sum.inl 0)) * FreeGroup.of (some (Sum.inr 0)) *
      (FreeGroup.of (some (Sum.inl 0)))⁻¹ * (FreeGroup.of (some (Sum.inr 0)))⁻¹ *
        FreeGroup.of none ^ 2 := by
  simp [oddCrosscapRelator, SurfaceGroup.relator, commutatorElement_def]

/-- Property: in the abelianised group the generator `c` has order two, so that the first homology
group of the surface has torsion. -/
theorem orderOf_abelianization_none (m : ℕ) : orderOf (Abelianization.of
    (PresentedGroup.of none : PresentedGroup {oddCrosscapRelator m})) = 2 := by
  refine orderOf_eq_prime ?_ fun h => ?_
  · let φ := Abelianization.of.comp (PresentedGroup.mk {oddCrosscapRelator m})
    have h1 : φ (oddCrosscapRelator m) = 1 := by
      rw [MonoidHom.comp_apply, PresentedGroup.one_of_mem (rels := {oddCrosscapRelator m}) rfl,
        map_one]
    have h2 : (φ.comp (FreeGroup.map some)) (SurfaceGroup.relator m) = 1 := by
      rw [SurfaceGroup.relator, map_list_prod, List.map_ofFn]
      refine List.prod_eq_one fun x hx => ?_
      obtain ⟨i, rfl⟩ := (List.mem_ofFn' _ _).1 hx
      rw [Function.comp_apply, map_commutatorElement, commutatorElement_eq_one_iff_mul_comm,
        mul_comm]
    have h3 : φ (oddCrosscapRelator m) = (φ.comp (FreeGroup.map some)) (SurfaceGroup.relator m) *
        φ (FreeGroup.of none ^ 2) := map_mul φ _ _
    rw [h1, h2, one_mul, map_pow] at h3
    exact h3.symm
  · let f : Option (Fin m ⊕ Fin m) → Multiplicative (ZMod 2) := fun s => s.elim (ofAdd 1) fun _ => 1
    have hf : ∀ r ∈ ({oddCrosscapRelator m} : Set _), FreeGroup.lift f r = 1 := by
      rintro _ rfl
      have h2 : (FreeGroup.lift f).comp (FreeGroup.map some) = 1 :=
        FreeGroup.ext_hom _ _ fun s => by
          simp [f]
      rw [oddCrosscapRelator, map_mul, ← MonoidHom.comp_apply, h2, MonoidHom.one_apply, one_mul,
        map_pow, FreeGroup.lift_apply_of]
      show (ofAdd (1 : ZMod 2)) ^ 2 = 1
      decide
    have h3 := congrArg (Abelianization.lift (PresentedGroup.toGroup hf)) h
    rw [Abelianization.lift_apply_of, PresentedGroup.toGroup.of, map_one] at h3
    have h4 : (ofAdd (1 : ZMod 2)) = 1 := h3
    exact absurd h4 (by decide)

/-- Example: for `m = 1` a change of free generators carries the relator `[a, b] c²` to the relator
`x² y² z²` of the surface with three crosscaps. So the connected sum of a torus and a projective
plane and that of three projective planes have isomorphic groups. -/
theorem exists_mulEquiv_threeCrosscaps :
    ∃ e : FreeGroup (Option (Fin 1 ⊕ Fin 1)) ≃* FreeGroup (Fin 3), e (oddCrosscapRelator 1) =
      FreeGroup.of 0 ^ 2 * FreeGroup.of 1 ^ 2 * FreeGroup.of 2 ^ 2 := by
  let x : FreeGroup (Fin 3) := FreeGroup.of 0
  let y : FreeGroup (Fin 3) := FreeGroup.of 1
  let z : FreeGroup (Fin 3) := FreeGroup.of 2
  let a : FreeGroup (Option (Fin 1 ⊕ Fin 1)) := FreeGroup.of (some (Sum.inl 0))
  let b : FreeGroup (Option (Fin 1 ⊕ Fin 1)) := FreeGroup.of (some (Sum.inr 0))
  let c : FreeGroup (Option (Fin 1 ⊕ Fin 1)) := FreeGroup.of none
  let f : FreeGroup (Option (Fin 1 ⊕ Fin 1)) →* FreeGroup (Fin 3) := FreeGroup.lift fun s =>
    s.elim (x * y * z) (Sum.elim (fun _ => x * x * y * z⁻¹ * y⁻¹ * z⁻¹ * y⁻¹ * x⁻¹)
      fun _ => x * y * z * x⁻¹)
  let g : FreeGroup (Fin 3) →* FreeGroup (Option (Fin 1 ⊕ Fin 1)) := FreeGroup.lift
    ![b⁻¹ * c, c⁻¹ * b * c⁻¹ * b * a * b * c, c⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * c * c]
  have hfa : f a = x * x * y * z⁻¹ * y⁻¹ * z⁻¹ * y⁻¹ * x⁻¹ := FreeGroup.lift_apply_of
  have hfb : f b = x * y * z * x⁻¹ := FreeGroup.lift_apply_of
  have hfc : f c = x * y * z := FreeGroup.lift_apply_of
  have hgx : g x = b⁻¹ * c := FreeGroup.lift_apply_of
  have hgy : g y = c⁻¹ * b * c⁻¹ * b * a * b * c := FreeGroup.lift_apply_of
  have hgz : g z = c⁻¹ * b⁻¹ * a⁻¹ * b⁻¹ * c * c := FreeGroup.lift_apply_of
  refine ⟨MonoidHom.toMulEquiv f g ?_ ?_, ?_⟩
  · refine FreeGroup.ext_hom _ _ fun s => ?_
    rcases s with _ | i | i
    · show g (f c) = c
      simp only [hfc, map_mul, hgx, hgy, hgz]
      group
    · obtain rfl := Subsingleton.elim i 0
      show g (f a) = a
      simp only [hfa, map_mul, map_inv, hgx, hgy, hgz]
      group
    · obtain rfl := Subsingleton.elim i 0
      show g (f b) = b
      simp only [hfb, map_mul, map_inv, hgx, hgy, hgz]
      group
  · refine FreeGroup.ext_hom _ _ fun s => ?_
    fin_cases s
    · show f (g x) = x
      simp only [hgx, map_mul, map_inv, hfb, hfc]
      group
    · show f (g y) = y
      simp only [hgy, map_mul, map_inv, hfa, hfb, hfc]
      group
    · show f (g z) = z
      simp only [hgz, map_mul, map_inv, hfa, hfb, hfc]
      group
  · show f (oddCrosscapRelator 1) = x ^ 2 * y ^ 2 * z ^ 2
    rw [oddCrosscapRelator_one]
    show f (a * b * a⁻¹ * b⁻¹ * c ^ 2) = _
    simp only [pow_two, map_mul, map_inv, hfa, hfb, hfc]
    group

end Odd

end Published3.NonorientableSurfaceGroup.Sanity
