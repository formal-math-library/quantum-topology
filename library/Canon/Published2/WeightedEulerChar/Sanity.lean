import Canon.Published2.WeightedEulerChar
import Canon.Lemmas.SingularHomology.Betti
import Canon.Lemmas.SingularHomology.EulerOpenUnion
import Canon.Lemmas.SingularHomology.EulerUnion
import Canon.Lemmas.TopManifold.FlatModels
import Canon.PlaneCurve.HilbertSeries
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Analysis.Normed.Module.Ball.RadialEquiv

/-!
# Tests for the weighted Euler characteristic

On a finite discrete space the weighted Euler characteristic is the sum of the values of the
function; a constant `a` gives `χ(X) • a`. On the complex line a function that is constant off one
point has its value there as integral, since the punctured line has Euler characteristic `0`. The
coefficients of the generating series of the punctual Hilbert schemes of a plane curve germ are
such integrals.
-/

namespace Published2.WeightedEulerCharTests

open WeightedEulerChar AlgebraicTopology

variable {X A : Type*} [TopologicalSpace X] [AddCommGroup A]

/-- The sum may be taken over any finite set that contains the values of the function. -/
theorem weightedEulerChar_eq_sum (f : X → A) (s : Finset A) (hs : ∀ x, f x ∈ s) :
    weightedEulerChar f = ∑ a ∈ s, eulerCharacteristic (f ⁻¹' {a}) • a := by
  refine finsum_eq_sum_of_support_subset _ fun a ha => ?_
  by_contra h
  have : IsEmpty (f ⁻¹' {a}) := ⟨fun x => h (x.2 ▸ hs x)⟩
  refine ha ?_
  beta_reduce
  rw [eulerCharacteristic_of_isEmpty, zero_smul]

/-- The integral of a constant is the Euler characteristic of the space times the constant. -/
theorem weightedEulerChar_const (a : A) :
    weightedEulerChar (fun _ : X => a) = eulerCharacteristic X • a := by
  rw [weightedEulerChar_eq_sum _ {a} fun _ => Finset.mem_singleton_self a, Finset.sum_singleton,
    Set.preimage_const_of_mem (Set.mem_singleton a),
    eulerCharacteristic_eq_of_homeomorph (Homeomorph.Set.univ X)]

theorem eulerCharacteristic_of_discrete (X : Type*) [TopologicalSpace X] [DiscreteTopology X] :
    eulerCharacteristic X = Nat.card X := by
  rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
    bettiNumber_of_totallyDisconnectedSpace (Nat.one_le_iff_ne_zero.1 hn) X,
    Finset.sum_range_one, toNat_bettiNumber_zero_of_totallyDisconnectedSpace, pow_zero, one_mul]

theorem eulerCharacteristic_of_contractible (X : Type*) [TopologicalSpace X]
    [ContractibleSpace X] : eulerCharacteristic X = 1 := by
  rw [eulerCharacteristic_eq_sum_range 1 fun n hn =>
    bettiNumber_of_contractibleSpace (Nat.one_le_iff_ne_zero.1 hn) X,
    Finset.sum_range_one, bettiNumber_zero_of_pathConnectedSpace, map_one, pow_zero, one_mul,
    Nat.cast_one]

/-- On a finite discrete space the integral is the sum of the values. -/
theorem weightedEulerChar_of_discrete [DiscreteTopology X] [Fintype X] (f : X → A) :
    weightedEulerChar f = ∑ x, f x := by
  classical
  rw [weightedEulerChar_eq_sum f (Finset.univ.image f) fun x =>
    Finset.mem_image_of_mem f (Finset.mem_univ x), ← Finset.sum_fiberwise_of_maps_to
    fun x _ => Finset.mem_image_of_mem f (Finset.mem_univ x)]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_congr rfl fun x hx => (Finset.mem_filter.1 hx).2, Finset.sum_const,
    eulerCharacteristic_of_discrete, natCast_zsmul]
  congr 1
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rfl

/-- A function with two values on complementary sets. -/
theorem weightedEulerChar_ite (p : X → Prop) [DecidablePred p] {a b : A} (hab : a ≠ b) :
    weightedEulerChar (fun x => if p x then a else b) =
      eulerCharacteristic {x | p x} • a + eulerCharacteristic {x | ¬ p x} • b := by
  classical
  have h₁ : (fun x => if p x then a else b) ⁻¹' {a} = {x | p x} := by
    ext x
    by_cases h : p x <;> simp [h, hab.symm]
  have h₂ : (fun x => if p x then a else b) ⁻¹' {b} = {x | ¬ p x} := by
    ext x
    by_cases h : p x <;> simp [h, hab]
  rw [weightedEulerChar_eq_sum _ {a, b} fun x => by split_ifs <;> simp, Finset.sum_pair hab, h₁, h₂]

/-- The sets where the values are taken are weighted with their topological Euler characteristic:
both halves of the real line count once, whether closed or open. -/
theorem weightedEulerChar_halves {a b : A} (hab : a ≠ b) :
    weightedEulerChar (fun x : ℝ => if x ≤ 0 then a else b) = a + b := by
  have h₁ : ContractibleSpace {x : ℝ | x ≤ 0} :=
    (convex_Iic (0 : ℝ)).contractibleSpace Set.nonempty_Iic
  have h₂ : ContractibleSpace {x : ℝ | ¬ x ≤ 0} := by
    rw [show {x : ℝ | ¬ x ≤ 0} = Set.Ioi 0 from Set.ext fun x => not_le]
    exact (convex_Ioi (0 : ℝ)).contractibleSpace Set.nonempty_Ioi
  rw [weightedEulerChar_ite _ hab, eulerCharacteristic_of_contractible,
    eulerCharacteristic_of_contractible, one_smul, one_smul]

/-- The integral over the complex line of a function that is constant off the origin is its value
at the origin. -/
theorem weightedEulerChar_origin {a b : A} (hab : a ≠ b) :
    weightedEulerChar (fun z : ℂ => if z = 0 then a else b) = a := by
  have h₁ : ContractibleSpace {z : ℂ | z = 0} :=
    (convex_singleton (𝕜 := ℝ) (0 : ℂ)).contractibleSpace (Set.singleton_nonempty 0)
  have h₂ : ContractibleSpace (Set.Ioi (0 : ℝ)) :=
    (convex_Ioi (0 : ℝ)).contractibleSpace Set.nonempty_Ioi
  have h₃ : eulerCharacteristic {z : ℂ | ¬ z = 0} = 0 := by
    have e : {z : ℂ | ¬ z = 0} ≃ₜ
        Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 × Set.Ioi (0 : ℝ) :=
      (homeomorphUnitSphereProd ℂ).trans
        (Circle.homeomorphEuclideanSphere.prodCongr (Homeomorph.refl _))
    have h := (isHomologyFinite_of_contractibleSpace (X := PUnit.{1})).prod_sphere 1
    rw [eulerCharacteristic_eq_of_homeomorph e,
      ((isHomologyFinite_sphere 1).prod_of_contractibleSpace (Y := Set.Ioi (0 : ℝ))).2,
      ← eulerCharacteristic_eq_of_homeomorph (Homeomorph.punitProd.{0} _), h.2]
    norm_num
  rw [weightedEulerChar_ite _ hab, eulerCharacteristic_of_contractible, h₃, one_smul, zero_smul,
    add_zero]

/-- On the halves of the real line the values `1` and `2` add up to `3`. -/
theorem weightedEulerChar_halves_int :
    weightedEulerChar (fun x : ℝ => if x ≤ 0 then (1 : ℤ) else 2) = 3 :=
  weightedEulerChar_halves (by norm_num)

/-- On the complex line only the value at the origin counts. -/
theorem weightedEulerChar_origin_int :
    weightedEulerChar (fun z : ℂ => if z = 0 then (1 : ℤ) else 2) = 1 :=
  weightedEulerChar_origin (by norm_num)

/-- A function on the natural numbers that takes infinitely many values gets the value `0`. -/
theorem weightedEulerChar_natCast : weightedEulerChar (fun n : ℕ => (n : ℤ)) = 0 := by
  refine finsum_of_infinite_support (Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ => ((n + 1 : ℕ) : ℤ)) (fun m n h => by simpa using h) fun n => ?_)
  have h : (fun k : ℕ => (k : ℤ)) ⁻¹' {((n + 1 : ℕ) : ℤ)} = {n + 1} := by
    ext k
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Nat.cast_inj]
  rw [Function.mem_support, h, eulerCharacteristic_of_discrete, Nat.card_unique]
  norm_num
  omega

/-- The coefficients of the generating series of the punctual Hilbert schemes of a plane curve germ
are weighted Euler characteristics: that of `q^(2l)` is the integral of `(1 - a²)^m` over the scheme
of `l` points, `m` being the number of generators of the ideal. -/
theorem hilbertSeries_coeff_eq (f : PlaneCurve.convergentSeries) (l : ℕ)
    (F : PlaneCurve.nestedHilbertSpace f l 0 → LaurentPolynomial ℤ)
    (hF : ∀ r, ∀ W ∈ PlaneCurve.generatorStratum f l r, F W = (1 - LaurentPolynomial.T 2) ^ r) :
    (PlaneCurve.hilbertSeries f).coeff ((2 * l : ℕ) : ℤ) = weightedEulerChar F := by
  set v : ℕ → LaurentPolynomial ℤ := fun r => (1 - LaurentPolynomial.T 2) ^ r
  have hv : Function.Injective v := by
    refine Function.Injective.of_comp
      (f := LaurentPolynomial.eval₂ (Int.castRingHom ℚ) (Units.mk0 2⁻¹ (by norm_num))) ?_
    convert pow_right_injective₀ (show (0 : ℚ) < 3 / 4 by norm_num) (by norm_num) using 1
    ext r
    simp only [v, Function.comp_apply, map_pow, map_sub, map_one, LaurentPolynomial.eval₂_T]
    norm_num
  have hmem (W : PlaneCurve.nestedHilbertSpace f l 0) :
      ∃ r, W ∈ PlaneCurve.generatorStratum f l r := by
    obtain ⟨p, hp, h, -⟩ := W.2
    exact ⟨_, p, hp, h, rfl⟩
  have hpre : ∀ r, F ⁻¹' {v r} = PlaneCurve.generatorStratum f l r := by
    intro r
    ext W
    refine ⟨fun h => ?_, hF r W⟩
    obtain ⟨s, hs⟩ := hmem W
    rwa [← hv ((hF s W hs).symm.trans h)]
  have hsupp : Set.univ ∩ Function.support (fun a => eulerCharacteristic (F ⁻¹' {a}) • a) =
      Set.range v ∩ Function.support (fun a => eulerCharacteristic (F ⁻¹' {a}) • a) := by
    refine Set.ext fun a => ⟨fun ha => ⟨?_, ha.2⟩, fun ha => ⟨trivial, ha.2⟩⟩
    by_contra h
    have : IsEmpty (F ⁻¹' {a}) := ⟨fun W => by
      obtain ⟨r, hr⟩ := hmem W.1
      exact h ⟨r, (hF r _ hr).symm.trans W.2⟩⟩
    refine ha.2 ?_
    beta_reduce
    rw [eulerCharacteristic_of_isEmpty, zero_smul]
  rw [weightedEulerChar, ← finsum_mem_univ, finsum_mem_inter_support_eq _ _ _ hsupp,
    finsum_mem_range hv, PlaneCurve.hilbertSeries, HahnSeries.ofPowerSeries_apply_coeff,
    PowerSeries.coeff_mk, if_pos (even_two_mul l), Nat.mul_div_cancel_left l two_pos]
  refine finsum_congr fun r => ?_
  rw [hpre, zsmul_eq_mul]

end Published2.WeightedEulerCharTests
