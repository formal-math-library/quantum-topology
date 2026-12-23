/-
Tests for the homology classes of Humphries' curves and the homology action of Dehn twists.
-/
import Canon.Published2.HumphriesHomology
import Canon.Surface.HumphriesSystem
import Canon.Surface.PositiveDehnTwist.Sanity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Tests for `Published2.HumphriesHomology`

* The form: its formula in coordinates; it is alternating and unimodular.
* The classes: the five curves of genus two; two classes have intersection number `±1` if the
  curves cross and `0` otherwise (`natAbs_intersectionForm_curveClass`); `c₀` is homologous to the
  sum of `c₁` and `c₃`; the curves `c₁, …, c_{2g}` generate the homology.
* The twist: on the torus it is the action of the positive Dehn twist about `Circle × {1}`; it
  preserves the form and does not depend on the orientation of the curve; the braid relation, the
  commutation of disjoint curves, naturality, and the chain relation `(T₁ T₂ T₃)⁴ = T₀²`.
-/

namespace Published2.HumphriesHomology.Sanity

open LinearMap

/-! ### The intersection form -/

theorem intersectionForm_apply {g : ℕ} (x y : Fin g ⊕ Fin g → ℤ) :
    intersectionForm g x y = ∑ i, (x (.inl i) * y (.inr i) - x (.inr i) * y (.inl i)) := by
  rw [Finset.sum_sub_distrib]
  simp [intersectionForm, Matrix.toBilin'_apply', Matrix.J, dotProduct, Matrix.mulVec,
    Matrix.one_apply]
  ring

theorem intersectionForm_isAlt (g : ℕ) : (intersectionForm g).IsAlt := fun x => by
  simp [intersectionForm_apply, mul_comm]

theorem det_intersectionForm (g : ℕ) :
    IsUnit (BilinForm.toMatrix' (intersectionForm g)).det := by
  rw [intersectionForm, BilinForm.toMatrix'_toBilin', Matrix.det_neg]
  exact ((isUnit_one.neg).pow _).mul (Matrix.isUnit_det_J _ _)

/-! ### The classes -/

/-- The classes of the five curves in genus two, in the basis `a₁, a₂, b₁, b₂`. -/
theorem curveClass_two :
    curveClass 2 0 = Sum.elim ![0, 1] ![0, 0] ∧ curveClass 2 1 = Sum.elim ![1, 0] ![0, 0] ∧
      curveClass 2 2 = Sum.elim ![0, 0] ![1, 0] ∧ curveClass 2 3 = Sum.elim ![-1, 1] ![0, 0] ∧
      curveClass 2 4 = Sum.elim ![0, 0] ![0, 1] := by
  decide

private theorem curveClass_even (g : ℕ) {k : ℕ} (hk : 1 ≤ k) : curveClass g (2 * k) =
    (Sum.elim 0 fun j => if j.1 + 1 = k then 1 else 0 : Fin g ⊕ Fin g → ℤ) := by
  simp [curveClass, show k ≠ 0 by omega]

private theorem curveClass_odd (g k : ℕ) : curveClass g (2 * k + 1) = (Sum.elim (fun j =>
    (if j.1 + 1 = k + 1 then 1 else 0) - if j.1 + 1 = k then 1 else 0) 0 : Fin g ⊕ Fin g → ℤ) := by
  have h : (2 * k + 1) / 2 = k := by omega
  ext (j | j) <;> simp [curveClass, h]

/-- The curves `c₁`, `c₃` and `c₀` bound a pair of pants. -/
theorem curveClass_zero (g : ℕ) : curveClass g 0 = curveClass g 1 + curveClass g 3 := by
  rw [show 3 = 2 * 1 + 1 from rfl, show 1 = 2 * 0 + 1 from rfl, curveClass_odd, curveClass_odd]
  ext (j | j) <;> simp [curveClass]

private theorem sum_single {g l : ℕ} (f : ℕ → ℤ) (h1 : 1 ≤ l) (h2 : l ≤ g) :
    ∑ i : Fin g, f (i + 1) * (if i.1 + 1 = l then 1 else 0) = f l := by
  rw [Finset.sum_eq_single_of_mem (⟨l - 1, by omega⟩ : Fin g) (Finset.mem_univ _)]
  · simp [Nat.sub_add_cancel h1]
  · intro i _ hi
    rw [if_neg, mul_zero]
    exact fun h => hi (Fin.ext (by simp; omega))

private theorem pair_odd_even {g k l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ g) :
    intersectionForm g (curveClass g (2 * k + 1)) (curveClass g (2 * l)) =
      (if l = k + 1 then 1 else 0) - if l = k then 1 else 0 := by
  rw [intersectionForm_apply, curveClass_even g h1, curveClass_odd]
  simpa using sum_single (fun i => (if i = k + 1 then 1 else 0) - if i = k then (1 : ℤ) else 0) h1 h2

private theorem pair_even_odd {g k l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ g) :
    intersectionForm g (curveClass g (2 * l)) (curveClass g (2 * k + 1)) =
      (if l = k then 1 else 0) - if l = k + 1 then 1 else 0 := by
  rw [← (intersectionForm_isAlt g).neg_eq, pair_odd_even h1 h2, neg_sub]

/-- Consecutive curves of the chain `c₁, …, c_{2g}` have intersection number `1`. -/
theorem intersectionForm_curveClass_succ {g i : ℕ} (h1 : 1 ≤ i) (h2 : i < 2 * g) :
    intersectionForm g (curveClass g i) (curveClass g (i + 1)) = 1 := by
  obtain ⟨k, rfl | rfl⟩ := i.even_or_odd'
  · simp [pair_even_odd (g := g) (k := k) (l := k) (by omega) (by omega)]
  · rw [show 2 * k + 1 + 1 = 2 * (k + 1) by ring, pair_odd_even (by omega) (by omega)]
    simp

/-- The curve `c₀` has intersection number `1` with `c₄`. -/
theorem intersectionForm_curveClass_zero_four {g : ℕ} (hg : 2 ≤ g) :
    intersectionForm g (curveClass g 0) (curveClass g 4) = 1 := by
  rw [curveClass_zero, map_add, LinearMap.add_apply]
  exact congrArg₂ (· + ·) (pair_odd_even (g := g) (k := 0) (l := 2) (by omega) hg)
    (pair_odd_even (g := g) (k := 1) (l := 2) (by omega) hg)

private theorem pair_odd_odd (g k l : ℕ) :
    intersectionForm g (curveClass g (2 * k + 1)) (curveClass g (2 * l + 1)) = 0 := by
  simp [intersectionForm_apply, curveClass_odd]

private theorem pair_zero {g j : ℕ} (h0 : j ≠ 0) (h4 : j ≠ 4) (hj : j ≤ 2 * g) :
    intersectionForm g (curveClass g 0) (curveClass g j) = 0 := by
  rw [curveClass_zero, map_add, LinearMap.add_apply, show 3 = 2 * 1 + 1 from rfl,
    show 1 = 2 * 0 + 1 from rfl]
  obtain ⟨l, rfl | rfl⟩ := j.even_or_odd'
  · rw [pair_odd_even (by omega) (by omega), pair_odd_even (by omega) (by omega)]
    split_ifs <;> omega
  · rw [pair_odd_odd, pair_odd_odd, add_zero]

/-- Curves that do not cross have intersection number `0`. -/
theorem intersectionForm_curveClass_eq_zero {g i j : ℕ} (hi : i ≤ 2 * g) (hj : j ≤ 2 * g)
    (h : ¬ Surface.humphriesMeets i j) :
    intersectionForm g (curveClass g i) (curveClass g j) = 0 := by
  rw [Surface.humphriesMeets] at h
  rcases eq_or_ne i 0 with rfl | hi0 <;> rcases eq_or_ne j 0 with rfl | hj0
  · exact intersectionForm_isAlt g _
  · exact pair_zero hj0 (by omega) hj
  · rw [← (intersectionForm_isAlt g).neg_eq, pair_zero hi0 (by omega) hi, neg_zero]
  · obtain ⟨k, rfl | rfl⟩ := i.even_or_odd' <;> obtain ⟨l, rfl | rfl⟩ := j.even_or_odd'
    · simp [intersectionForm_apply, curveClass_even g (k := k) (by omega),
        curveClass_even g (k := l) (by omega)]
    · rw [pair_even_odd (by omega) (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
    · rw [pair_odd_even (by omega) (by omega), if_neg (by omega), if_neg (by omega), sub_zero]
    · exact pair_odd_odd g k l

/-- The curves `c₁, …, c_{2g}` of the chain generate the first homology. -/
theorem span_curveClass (g : ℕ) :
    Submodule.span ℤ (Set.range fun i : Fin (2 * g) => curveClass g (i + 1)) = ⊤ := by
  set S := Submodule.span ℤ (Set.range fun i : Fin (2 * g) => curveClass g (i + 1))
  have hc (i : ℕ) (h1 : 1 ≤ i) (h2 : i ≤ 2 * g) : curveClass g i ∈ S :=
    Submodule.subset_span ⟨⟨i - 1, by omega⟩, by simp [Nat.sub_add_cancel h1]⟩
  have hb (j : Fin g) : Pi.single (.inr j) 1 ∈ S := by
    convert hc (2 * (j + 1)) (by omega) (by omega)
    rw [curveClass_even g (by omega)]
    ext (k | k) <;> simp [Pi.single_apply, Fin.ext_iff]
  have ha (n : ℕ) (hn : n < g) : Pi.single (.inl ⟨n, hn⟩) 1 ∈ S := by
    induction n with
    | zero =>
      convert hc (2 * 0 + 1) (by omega) (by omega)
      rw [curveClass_odd]
      ext (k | k) <;> simp [Pi.single_apply, Fin.ext_iff]
    | succ n ih =>
      convert S.add_mem (ih (by omega)) (hc (2 * (n + 1) + 1) (by omega) (by omega))
      rw [curveClass_odd]
      ext (k | k) <;> simp [Pi.single_apply, Fin.ext_iff]
  refine eq_top_iff.2 fun x _ => ?_
  rw [pi_eq_sum_univ x]
  refine S.sum_mem fun s _ => S.smul_mem _ ?_
  convert (show Pi.single s (1 : ℤ) ∈ S by rcases s with s | s; exacts [ha s s.2, hb s]) using 1
  ext t
  simp [Pi.single_apply, eq_comm]

/-! ### The twist -/

section Twist

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {ω : LinearMap.BilinForm R V}
  (hω : ω.IsAlt)

theorem twist_apply (c x : V) : twist hω c x = x + ω x c • c := rfl

/-- A separating curve is null-homologous, and its twist acts trivially. -/
theorem twist_zero : twist hω 0 = LinearEquiv.refl R V := by
  ext x
  simp [twist_apply]

/-- The orientation of the curve does not matter. -/
theorem twist_neg (c : V) : twist hω (-c) = twist hω c := by
  ext x
  simp [twist_apply]

/-- The inverse, the negative Dehn twist, has the other sign. -/
theorem twist_symm_apply (c x : V) : (twist hω c).symm x = x - ω x c • c := by
  rw [LinearEquiv.symm_apply_eq, twist_apply]
  simp [hω.self_eq_zero c]

/-- The twist preserves intersection numbers. -/
theorem form_twist (c x y : V) : ω (twist hω c x) (twist hω c y) = ω x y := by
  simp only [twist_apply, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
    hω.self_eq_zero c, ← hω.neg_eq y c]
  ring

/-- Naturality: an isometry carries the twist about `c` to that about the image of `c`. -/
theorem twist_conj (f : V ≃ₗ[R] V) (hf : ∀ x y, ω (f x) (f y) = ω x y) (c : V) :
    f * twist hω c * f⁻¹ = twist hω (f c) := by
  ext x
  obtain ⟨y, rfl⟩ := f.surjective x
  simp [twist_apply, hf, LinearEquiv.mul_apply]

/-- Twists about curves of intersection number zero commute. -/
theorem twist_commute {c d : V} (h : ω c d = 0) : Commute (twist hω c) (twist hω d) := by
  have h' : ω d c = 0 := by rw [← hω.neg_eq, h, neg_zero]
  ext x
  simp [twist_apply, LinearEquiv.mul_apply, h, h']
  abel

/-- The braid relation of two curves that cross once. -/
theorem twist_braid {c d : V} (h : ω c d = 1) :
    twist hω c * twist hω d * twist hω c = twist hω d * twist hω c * twist hω d := by
  have h' : ω d c = -1 := by rw [← hω.neg_eq, h]
  ext x
  simp [twist_apply, LinearEquiv.mul_apply, h, h', hω.self_eq_zero]
  module

/-- The chain relation `(T₁ T₂ T₃)⁴ = T₀ T₀'` of three curves of a chain: on homology the two
boundary curves of their neighbourhood have the class `c₁ + c₃`. -/
theorem twist_chain {c d e : V} (h : ω c d = 1) (h' : ω d e = 1) (h'' : ω c e = 0) :
    (twist hω c * twist hω d * twist hω e) ^ 4 = twist hω (c + e) ^ 2 := by
  have k : ω d c = -1 := by rw [← hω.neg_eq, h]
  have k' : ω e d = -1 := by rw [← hω.neg_eq, h']
  have k'' : ω e c = 0 := by rw [← hω.neg_eq, h'', neg_zero]
  have h2 (x : V) : ((twist hω c * twist hω d * twist hω e) ^ 2) x = x +
      (ω x c - ω x d + 2 * ω x e) • c + (ω x c - ω x e) • d + (ω x d + ω x e) • e := by
    simp [pow_two, twist_apply, LinearEquiv.mul_apply, h, h', h'', k, k', k'', hω.self_eq_zero]
    module
  ext x
  rw [show 4 = 2 * 2 from rfl, pow_mul, pow_two, LinearEquiv.mul_apply, h2, h2, pow_two,
    LinearEquiv.mul_apply, twist_apply, twist_apply]
  simp [h, h', h'', k, k', k'', hω.self_eq_zero]
  module

end Twist

/-- The chain relation for the first three curves of the chain and `c₀`. -/
theorem twist_curveClass_chain {g : ℕ} (hg : 2 ≤ g) :
    let T i := twist (intersectionForm_isAlt g) (curveClass g i)
    (T 1 * T 2 * T 3) ^ 4 = T 0 ^ 2 := by
  intro T
  rw [show T 0 = twist _ _ from congrArg (twist _) (curveClass_zero g)]
  exact twist_chain _ (intersectionForm_curveClass_succ (by omega) (by omega))
    (intersectionForm_curveClass_succ (by omega) (by omega)) (pair_odd_odd g 0 1)

/-- On the torus `Circle × Circle`, with homology in the basis of the two factors, the positive
Dehn twist about `Circle × {1}` acts by the twist of the class `a₁` of the curve `c₁`. -/
theorem twist_torus {A : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (h : Surface.IsPositiveDehnTwist Surface.torusOrientation (∅ : Set (Circle × Circle))
      (Set.range fun z : Circle => (z, (1 : Circle))) (Torus.modHom Surface.torusOrientation A))
    (x : Fin 1 ⊕ Fin 1 → ℤ) :
    ![twist (intersectionForm_isAlt 1) (curveClass 1 1) x (.inl 0),
      twist (intersectionForm_isAlt 1) (curveClass 1 1) x (.inr 0)] =
      A.1.mulVec ![x (.inl 0), x (.inr 0)] := by
  rw [Surface.PositiveDehnTwistSanity.mulVec_eq_add_intersection_smul_of_isPositiveDehnTwist_torus
    A h]
  ext i
  fin_cases i <;> simp [twist_apply, intersectionForm_apply, curveClass, Matrix.det_fin_two]

end Published2.HumphriesHomology.Sanity
