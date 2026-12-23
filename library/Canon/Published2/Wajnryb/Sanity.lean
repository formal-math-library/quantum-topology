/-
Tests for the relations of Wajnryb's presentation.
-/
import Canon.Published2.HumphriesHomology.Sanity
import Canon.Published2.Wajnryb
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Tests for `Published2.Wajnryb`

* Values of the words in symmetric groups; two families that satisfy all relations but one.
* The actions of the Dehn twists about Humphries' curves on homology satisfy the relations, for
  every genus `g ≥ 2` (`relations_twist`), and the hyperelliptic word acts by `-1`
  (`hyperellipticWord_twist`).
* In a commutative group the elements of a family with the relations are equal, in genus two with
  tenth power one, and from genus three on they are trivial (`eq_of_comm`, `relations_two_const`,
  `eq_one_of_comm`); this is the abelianisation of the mapping class group.
-/

namespace Published2.Wajnryb.Sanity

open HumphriesHomology HumphriesHomology.Sanity
open scoped commutatorElement

/-! ### Values of the words -/

theorem palindrome_three {G : Type*} [Group G] (x : ℕ → G) :
    palindrome x 3 = x 3 * x 2 * x 1 * x 1 * x 2 * x 3 := by
  simp [palindrome, mul_assoc]

/-- A value for seven permutations, each a transposition after the cyclic shift. -/
theorem boundaryTwist_perm :
    ⇑(boundaryTwist (fun i => Equiv.swap 0 (Fin.ofNat 7 i) * finRotate 7) 2) =
      ![5, 4, 3, 6, 0, 2, 1] := by
  decide +kernel

theorem lanternTwist_perm :
    ⇑(lanternTwist (fun i => Equiv.swap 0 (Fin.ofNat 7 i) * finRotate 7) 2) =
      ![3, 0, 6, 5, 2, 4, 1] := by
  decide +kernel

theorem lanternTwist_perm' :
    ⇑(lanternTwist (fun i => Equiv.swap 0 (Fin.ofNat 7 i) * finRotate 7) 1) =
      ![4, 5, 1, 0, 2, 6, 3] := by
  decide +kernel

theorem closingTwist_perm :
    ⇑(closingTwist (fun i => Equiv.swap 0 (Fin.ofNat 7 i) * finRotate 7) 3) =
      ![3, 6, 2, 4, 1, 0, 5] := by
  decide +kernel

theorem hyperellipticWord_perm :
    ⇑(hyperellipticWord (fun i => Equiv.swap 0 (Fin.ofNat 7 i) * finRotate 7) 2) =
      ![0, 4, 6, 2, 1, 3, 5] := by
  decide +kernel

/-- The relator of the two-holed torus for the same permutations. -/
theorem exists_mem_extraRelators_perm :
    ∃ r ∈ extraRelators (fun i => Equiv.swap 0 (Fin.ofNat 7 i) * finRotate 7) 2,
      ⇑r = ![4, 6, 3, 1, 2, 0, 5] :=
  ⟨_, Or.inl rfl, by decide +kernel⟩

/-- In the symmetric group of three letters, transpositions satisfy all relations of genus two but
the commutation of `x₁` and `x₃`. -/
theorem not_relations_of_not_commute :
    ¬ Relations (fun i => if i = 2 then Equiv.swap 1 2 else if i = 3 then Equiv.swap 0 2 else
      (Equiv.swap 0 1 : Equiv.Perm (Fin 3))) 2 := fun h =>
  absurd (h.commute 1 (by decide) 3 (by decide) (by unfold Surface.humphriesMeets; omega)).eq
    (by decide)

/-- In the cyclic group of order four, a generator and four trivial elements satisfy all relations
of genus two but one braid relation. -/
theorem not_relations_of_not_braid :
    ¬ Relations (fun i => if i = 1 then Multiplicative.ofAdd (1 : ZMod 4) else 1) 2 := fun h =>
  absurd (h.braid 1 (by decide) 2 (by decide) (by unfold Surface.humphriesMeets; omega))
    (by decide)

/-! ### The action on homology -/

section Vectors

variable {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V] {ω : LinearMap.BilinForm R V}
  (hω : ω.IsAlt)

/-- The isometries of the form. -/
private def isometries (ω : LinearMap.BilinForm R V) : Subgroup (V ≃ₗ[R] V) where
  carrier := {f | ∀ x y, ω (f x) (f y) = ω x y}
  mul_mem' hf hh x y := (hf _ _).trans (hh x y)
  one_mem' _ _ := rfl
  inv_mem' {f} hf x y := by
    rw [← hf]
    exact congrArg₂ (fun a b => ω a b) (f.apply_symm_apply x) (f.apply_symm_apply y)

private theorem twist_inv_apply (c x : V) : (twist hω c)⁻¹ x = x - ω x c • c :=
  twist_symm_apply hω c x

private theorem twist_mem (c : V) : twist hω c ∈ isometries ω := form_twist hω c

private theorem conj_eq {f : V ≃ₗ[R] V} (hf : f ∈ isometries ω) {c d : V} (h : f c = d) :
    f * twist hω c * f⁻¹ = twist hω d := by
  rw [twist_conj hω f hf, h]

private theorem conj_eq_symm {f : V ≃ₗ[R] V} (hf : f ∈ isometries ω) {c d : V}
    (h : f⁻¹ c = d) :
    f⁻¹ * twist hω c * f = twist hω d := by
  simpa using conj_eq hω (inv_mem hf) h

private theorem conj_eq' {f : V ≃ₗ[R] V} (hf : f ∈ isometries ω) {c d : V} (h : f d = c) :
    f⁻¹ * twist hω c * f = twist hω d := by
  rw [← conj_eq hω hf h]
  group

private theorem step {a a' a'' b b' : V} (h : ω a b = 1) (h' : ω a' b' = 1) (h1 : ω a b' = 0)
    (h2 : ω a' b = 0) (h3 : ω a'' b = 0) (h4 : ω a'' b' = 0) (h5 : ω a a' = 0) (h6 : ω a a'' = 0)
    (h7 : ω a' a'' = 0) (h8 : ω b b' = 0) :
    ((twist hω (a - a'') * twist hω b * twist hω (a' - a) * twist hω b')⁻¹ *
      twist hω (a' - a'') * (twist hω b' * twist hω (a' - a) * twist hω b)) a = a' := by
  have e (x y : V) {r : R} (h : ω x y = r) : ω y x = -r := by rw [← hω.neg_eq, h]
  simp [mul_inv_rev, LinearEquiv.mul_apply, twist_apply, twist_inv_apply, hω.self_eq_zero, h, h',
    h1, h2, h3, h4, h5, h6, h7, h8, e _ _ h, e _ _ h', e _ _ h1, e _ _ h2, e _ _ h3, e _ _ h4,
    e _ _ h5, e _ _ h6, e _ _ h7, e _ _ h8]
  abel

private theorem step' {a a' a'' a₃ b b' : V} (h : ω a b = 1) (h' : ω a' b' = 1) (h1 : ω a b' = 0)
    (h2 : ω a' b = 0) (h3 : ω a'' b = 0) (h4 : ω a'' b' = 0) (h5 : ω a a' = 0) (h6 : ω a a'' = 0)
    (h7 : ω a' a'' = 0) (h8 : ω b b' = 0) (h9 : ω a₃ b = 0) (h10 : ω a₃ b' = 0) (h11 : ω a a₃ = 0)
    (h12 : ω a' a₃ = 0) (h13 : ω a'' a₃ = 0) :
    ((twist hω b' * twist hω (a₃ - a') * twist hω (a' - a) * twist hω b') *
      (twist hω b * twist hω (a' - a) * twist hω (a - a'') * twist hω b))⁻¹ (a' - a'') =
      a₃ - a := by
  have e (x y : V) {r : R} (h : ω x y = r) : ω y x = -r := by rw [← hω.neg_eq, h]
  simp [mul_inv_rev, LinearEquiv.mul_apply, twist_inv_apply, hω.self_eq_zero, h, h', h1, h2, h3,
    h4, h5, h6, h7, e _ _ h, e _ _ h', e _ _ h1, e _ _ h2, e _ _ h3, e _ _ h4, e _ _ h5, e _ _ h6,
    e _ _ h7, e _ _ h8, h9, h10, h12, h13, e _ _ h10, e _ _ h11, e _ _ h12, e _ _ h13]
  abel

section Lantern

variable {a b : Fin 3 → V} (hab : ∀ i j, ω (a i) (b j) = if i = j then 1 else 0)
  (haa : ∀ i j, ω (a i) (a j) = 0) (hbb : ∀ i j, ω (b i) (b j) = 0)

include hab haa hbb

private theorem lantern_zero : (twist hω (b 1) * twist hω (a 1 - a 0) * twist hω (a 2 - a 1) *
    twist hω (b 1)) (a 2 - a 1 + a 0) = a 1 := by
  have hba (i j) : ω (b i) (a j) = - if j = i then 1 else 0 := by rw [← hω.neg_eq, hab]
  simp [LinearEquiv.mul_apply, twist_apply, hab, haa, hbb, hba]
  abel

private theorem lantern_one : (twist hω (b 0) * twist hω (a 0) * twist hω (a 1 - a 0) *
    twist hω (b 0)) (a 2 - a 0) = a 2 - a 1 + a 0 := by
  have hba (i j) : ω (b i) (a j) = - if j = i then 1 else 0 := by rw [← hω.neg_eq, hab]
  simp [LinearEquiv.mul_apply, twist_apply, hab, haa, hbb, hba]
  abel

private theorem lantern_two : (twist hω (b 2) * twist hω (a 2 - a 1)) (a 0 - b 2) =
    a 2 - a 1 + a 0 := by
  have hba (i j) : ω (b i) (a j) = - if j = i then 1 else 0 := by rw [← hω.neg_eq, hab]
  simp [LinearEquiv.mul_apply, twist_apply, hab, haa, hbb, hba]
  abel

private theorem lantern_three : (twist hω (b 2) * twist hω (a 2 - a 1) * twist hω (b 1) *
    twist hω (a 1 - a 0) * twist hω (b 0) * twist hω (a 0 - b 2) * (twist hω (b 1) *
    twist hω (a 1 - a 0) * twist hω (b 0) * twist hω (a 0))⁻¹) (a 1) = a 2 := by
  have hba (i j) : ω (b i) (a j) = - if j = i then 1 else 0 := by rw [← hω.neg_eq, hab]
  simp [mul_inv_rev, LinearEquiv.mul_apply, twist_apply, twist_inv_apply, hab, haa, hbb, hba]
  abel

private theorem lantern {x : ℕ → V ≃ₗ[R] V}
    (x0 : x 0 = twist hω (a 1)) (x1 : x 1 = twist hω (a 0)) (x2 : x 2 = twist hω (b 0))
    (x3 : x 3 = twist hω (a 1 - a 0)) (x4 : x 4 = twist hω (b 1))
    (x5 : x 5 = twist hω (a 2 - a 1)) (x6 : x 6 = twist hω (b 2)) :
    x 1 * x 3 * x 5 * lanternTwist x 2 = lanternTwist x 1 * lanternTwist x 0 * x 0 := by
  have h1 : x 1 ∈ isometries ω := x1 ▸ twist_mem hω _
  have h2 : x 2 ∈ isometries ω := x2 ▸ twist_mem hω _
  have h3 : x 3 ∈ isometries ω := x3 ▸ twist_mem hω _
  have h4 : x 4 ∈ isometries ω := x4 ▸ twist_mem hω _
  have h5 : x 5 ∈ isometries ω := x5 ▸ twist_mem hω _
  have h6 : x 6 ∈ isometries ω := x6 ▸ twist_mem hω _
  have ht := mul_mem (mul_mem (mul_mem h4 h3) h5) h4
  have l0 : lanternTwist x 0 = twist hω (a 2 - a 1 + a 0) := by
    change (x 4 * x 3 * x 5 * x 4)⁻¹ * x 0 * (x 4 * x 3 * x 5 * x 4) = _
    rw [x0]
    refine conj_eq' hω ht ?_
    rw [x3, x4, x5, lantern_zero hω hab haa hbb]
  have l1 : lanternTwist x 1 = twist hω (a 2 - a 0) := by
    change (x 4 * x 3 * x 5 * x 4 * (x 2 * x 1 * x 3 * x 2))⁻¹ * x 0 *
      (x 4 * x 3 * x 5 * x 4 * (x 2 * x 1 * x 3 * x 2)) = _
    rw [x0]
    refine conj_eq' hω (mul_mem ht (mul_mem (mul_mem (mul_mem h2 h1) h3) h2)) ?_
    rw [LinearEquiv.mul_apply, x1, x2, x3, lantern_one hω hab haa hbb, x4, x5,
      lantern_zero hω hab haa hbb]
  have l2 : lanternTwist x 2 = twist hω (a 2) := by
    have hs : (x 4 * x 3 * x 5 * x 4 * x 6 * x 5)⁻¹ * x 0 * (x 4 * x 3 * x 5 * x 4 * x 6 * x 5) =
        twist hω (a 0 - b 2) := by
      rw [x0]
      refine conj_eq' hω (mul_mem (mul_mem ht h6) h5) ?_
      rw [mul_assoc, LinearEquiv.mul_apply, x6, x5, lantern_two hω hab haa hbb, x3, x4,
        lantern_zero hω hab haa hbb]
    have hw : x 6 * x 5 * x 4 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4 * x 6 * x 5)⁻¹ * x 0 *
        (x 4 * x 3 * x 5 * x 4 * x 6 * x 5) * (x 4 * x 3 * x 2 * x 1)⁻¹ =
        x 6 * x 5 * x 4 * x 3 * x 2 * twist hω (a 0 - b 2) * (x 4 * x 3 * x 2 * x 1)⁻¹ := by
      rw [← hs]
      group
    change (x 6 * x 5 * x 4 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4 * x 6 * x 5)⁻¹ * x 0 *
        (x 4 * x 3 * x 5 * x 4 * x 6 * x 5) * (x 4 * x 3 * x 2 * x 1)⁻¹) * x 0 *
      (x 6 * x 5 * x 4 * x 3 * x 2 * (x 4 * x 3 * x 5 * x 4 * x 6 * x 5)⁻¹ * x 0 *
        (x 4 * x 3 * x 5 * x 4 * x 6 * x 5) * (x 4 * x 3 * x 2 * x 1)⁻¹)⁻¹ = _
    rw [hw, x0]
    refine conj_eq hω (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem (mul_mem h6 h5) h4) h3) h2)
      (twist_mem hω _)) (inv_mem (mul_mem (mul_mem (mul_mem h4 h3) h2) h1))) ?_
    rw [x1, x2, x3, x4, x5, x6, lantern_three hω hab haa hbb]
  rw [l0, l1, l2, x0, x1, x3, x5]
  ext v
  simp [LinearEquiv.mul_apply, twist_apply, haa]
  module

end Lantern


variable {g : ℕ} {a b c : ℕ → V}

/-- The vectors `c` are the classes of Humphries' curves in the symplectic basis `a`, `b`. -/
private structure IsChain (ω : LinearMap.BilinForm R V) (g : ℕ) (a b c : ℕ → V) : Prop where
  a_zero : a 0 = 0
  aa : ∀ k l, ω (a k) (a l) = 0
  bb : ∀ k l, ω (b k) (b l) = 0
  ab : ∀ k {l}, 1 ≤ l → l ≤ g → ω (a k) (b l) = if k = l then 1 else 0
  c_zero : c 0 = a 2
  c_even : ∀ {k}, 1 ≤ k → c (2 * k) = b k
  c_odd : ∀ k, c (2 * k + 1) = a (k + 1) - a k

include hω in
private theorem IsChain.ba (H : IsChain ω g a b c) (k : ℕ) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ g) :
    ω (b l) (a k) = -if k = l then 1 else 0 := by
  rw [← hω.neg_eq, H.ab k h1 h2]

/-- The action of the Dehn twist about the curve `i`. -/
private abbrev T (c : ℕ → V) (i : ℕ) : V ≃ₗ[R] V := twist hω (c i)

private theorem T_mem (i : ℕ) : T hω c i ∈ isometries ω := twist_mem hω _

private theorem palindrome_mem (n : ℕ) :
    palindrome (T hω c) n ∈ isometries ω := by
  induction n with
  | zero => exact one_mem _
  | succ n ih => exact mul_mem (mul_mem (T_mem hω _) ih) (T_mem hω _)

private theorem palindrome_fix {n : ℕ} {v : V}
    (h : ∀ i, 1 ≤ i → i ≤ n → ω v (c i) = 0) :
    palindrome (T hω c) n v = v := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h' : T hω c (n + 1) v = v := by
      rw [twist_apply, h _ (by omega) le_rfl, zero_smul, add_zero]
    rw [palindrome, LinearEquiv.mul_apply, h', LinearEquiv.mul_apply,
      ih fun i h1 h2 => h i h1 (by omega), h']

private theorem palindrome_succ (k : ℕ) (v : V) :
    palindrome (T hω c) (2 * (k + 1)) v = T hω c (2 * (k + 1)) (T hω c (2 * k + 1)
      (palindrome (T hω c) (2 * k) (T hω c (2 * k + 1) (T hω c (2 * (k + 1)) v)))) := rfl

variable (H : IsChain ω g a b c)

include H

private theorem palindrome_b_fix {k j : ℕ} (h : k < j) (hj : j ≤ g) :
    palindrome (T hω c) (2 * k) (b j) = b j := by
  refine palindrome_fix hω fun i h1 h2 => ?_
  obtain ⟨l, rfl | rfl⟩ := i.even_or_odd'
  · rw [H.c_even (by omega), H.bb]
  · rw [H.c_odd, map_sub, H.ba hω _ (by omega) hj, H.ba hω _ (by omega) hj, if_neg (by omega),
      if_neg (by omega), sub_self]

private theorem palindrome_a_fix {k j : ℕ} (h : k < j) (hk : k ≤ g) :
    palindrome (T hω c) (2 * k) (a j) = a j := by
  refine palindrome_fix hω fun i h1 h2 => ?_
  obtain ⟨l, rfl | rfl⟩ := i.even_or_odd'
  · rw [H.c_even (by omega), H.ab _ (by omega) (by omega), if_neg (by omega)]
  · rw [H.c_odd, map_sub, H.aa, H.aa, sub_self]

private theorem T_even_apply {k : ℕ} (hk : 1 ≤ k) (v : V) :
    T hω c (2 * k) v = v + ω v (b k) • b k := by
  rw [twist_apply, H.c_even hk]

private theorem T_odd_apply (k : ℕ) (v : V) : T hω c (2 * k + 1) v =
    v + ω v (a (k + 1) - a k) • (a (k + 1) - a k) := by
  rw [twist_apply, H.c_odd]

private theorem palindrome_a' {k j : ℕ} (hj : j ≤ k) (hk : k ≤ g) :
    palindrome (T hω c) (2 * k) (a j) = -a j := by
  induction k generalizing j with
  | zero => simp [H.a_zero, show j = 0 by omega]
  | succ k ih =>
    rcases hj.lt_or_eq with hj | rfl
    · have h1 : T hω c (2 * (k + 1)) (a j) = a j := by
        simp [T_even_apply hω H, H.ab j (show 1 ≤ k + 1 by omega) hk, show j ≠ k + 1 by omega]
      have h2 : T hω c (2 * k + 1) (a j) = a j := by simp [T_odd_apply hω H, H.aa]
      rw [palindrome_succ hω, h1, h2, ih (by omega) (by omega), map_neg, h2, map_neg, h1]
    · have h1 : T hω c (2 * k + 1) (T hω c (2 * (k + 1)) (a (k + 1))) = b (k + 1) + a k := by
        simp [T_odd_apply hω H, T_even_apply hω H, H.aa, H.ab _ (show 1 ≤ k + 1 by omega) hk,
          H.ba hω _ (show 1 ≤ k + 1 by omega) hk]
        abel
      rw [palindrome_succ hω, h1, map_add, palindrome_b_fix hω H (by omega) hk,
        ih le_rfl (by omega)]
      simp [T_odd_apply hω H, T_even_apply hω H, H.aa, H.bb, H.ab _ (show 1 ≤ k + 1 by omega) hk,
        H.ba hω _ (show 1 ≤ k + 1 by omega) hk]
      abel

private theorem palindrome_a {k : ℕ} (hk : k ≤ g) : palindrome (T hω c) (2 * k) (a k) = -a k :=
  palindrome_a' hω H le_rfl hk

private theorem palindrome_b_self {k : ℕ} (h1 : 1 ≤ k) (hk : k ≤ g) :
    palindrome (T hω c) (2 * k) (b k) = -b k - (2 : ℤ) • a k := by
  obtain ⟨k, rfl⟩ : ∃ l, k = l + 1 := ⟨k - 1, by omega⟩
  have h2 : T hω c (2 * k + 1) (T hω c (2 * (k + 1)) (b (k + 1))) =
      b (k + 1) - a (k + 1) + a k := by
    simp [-zsmul_eq_mul, T_odd_apply hω H, T_even_apply hω H, H.bb, H.ba hω _ h1 hk]
    abel
  rw [palindrome_succ hω, h2, map_add, map_sub, palindrome_b_fix hω H (by omega) hk,
    palindrome_a_fix hω H (by omega) (by omega), palindrome_a hω H (by omega)]
  simp [-zsmul_eq_mul, T_odd_apply hω H, T_even_apply hω H, H.aa, H.bb, H.ab _ h1 hk,
    H.ba hω _ h1 hk]
  module

private theorem palindrome_b {k j : ℕ} (h1 : 1 ≤ j) (hj : j < k) (hk : k ≤ g) :
    palindrome (T hω c) (2 * k) (b j) = -b j := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h2 : T hω c (2 * (k + 1)) (b j) = b j := by
      simp [-zsmul_eq_mul, T_even_apply hω H, H.bb]
    rcases (Nat.lt_succ_iff.1 hj).lt_or_eq with hj | rfl
    · have h3 : T hω c (2 * k + 1) (b j) = b j := by
        simp [-zsmul_eq_mul, T_odd_apply hω H, H.ba hω _ h1 (by omega : j ≤ g), show k ≠ j by omega,
          show k + 1 ≠ j by omega]
      rw [palindrome_succ hω, h2, h3, ih hj (by omega), map_neg, h3, map_neg, h2]
    · have h3 : T hω c (2 * j + 1) (b j) = b j + a (j + 1) - a j := by
        simp [-zsmul_eq_mul, T_odd_apply hω H, H.ba hω _ h1 (by omega : j ≤ g)]
        abel
      rw [palindrome_succ hω, h2, h3, map_sub, map_add, palindrome_b_self hω H h1 (by omega),
        palindrome_a hω H (by omega), palindrome_a_fix hω H (by omega) (by omega)]
      simp [-zsmul_eq_mul, T_odd_apply hω H, T_even_apply hω H, H.aa, H.bb,
        H.ba hω _ h1 (by omega : j ≤ g), H.ab _ (show 1 ≤ j + 1 by omega) hk]
      module

private theorem palindrome_four (hg : 2 ≤ g) : palindrome (T hω c) 4 (c 0) = -a 2 := by
  rw [H.c_zero]
  exact palindrome_a hω H hg

private theorem T_even {k : ℕ} (hk : 1 ≤ k) :
    T hω c (2 * k) = twist hω (b k) := by
  rw [T, H.c_even hk]

private theorem T_odd (k : ℕ) :
    T hω c (2 * k + 1) = twist hω (a (k + 1) - a k) := by
  rw [T, H.c_odd]

private theorem boundaryTwist_T {i : ℕ} (hi : i + 1 < g) :
    boundaryTwist (T hω c) (i + 1) = twist hω (a (i + 2) - a i) := by
  induction i with
  | zero =>
    rw [H.a_zero, sub_zero, ← twist_neg]
    exact conj_eq _ (palindrome_mem hω 4) (palindrome_four hω H (by omega))
  | succ i ih =>
    have h := step' hω (a := a (i + 1)) (a' := a (i + 2)) (a'' := a i)
      (a₃ := a (i + 3)) (b := b (i + 1)) (b' := b (i + 2))
      (by rw [H.ab _ (by omega) (by omega), if_pos rfl])
      (by rw [H.ab _ (by omega) (by omega), if_pos rfl])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (H.aa _ _) (H.aa _ _) (H.aa _ _) (H.bb _ _)
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (H.aa _ _) (H.aa _ _) (H.aa _ _)
    let w (i j k l : ℕ) := T hω c i * T hω c j * T hω c k * T hω c l
    have hm (i j k l : ℕ) : w i j k l ∈ isometries ω :=
      mul_mem (mul_mem (mul_mem (T_mem hω i) (T_mem hω j)) (T_mem hω k)) (T_mem hω l)
    change (w (2 * (i + 2)) (2 * (i + 2) + 1) (2 * (i + 1) + 1) (2 * (i + 2)) *
        w (2 * (i + 1)) (2 * (i + 1) + 1) (2 * i + 1) (2 * (i + 1)))⁻¹ *
      boundaryTwist (T hω c) (i + 1) *
      (w (2 * (i + 2)) (2 * (i + 2) + 1) (2 * (i + 1) + 1) (2 * (i + 2)) *
        w (2 * (i + 1)) (2 * (i + 1) + 1) (2 * i + 1) (2 * (i + 1))) = _
    rw [ih (by omega)]
    refine conj_eq_symm _ (mul_mem (hm _ _ _ _) (hm _ _ _ _)) ?_
    simp only [w]
    rw [T_even hω H (k := i + 1) (by omega), T_even hω H (k := i + 2) (by omega), T_odd hω H i,
      T_odd hω H (i + 1), T_odd hω H (i + 2)]
    convert h using 2

private theorem closingTwist_T {k : ℕ} (hk : k < g) :
    closingTwist (T hω c) (k + 1) = twist hω (a (k + 1)) := by
  induction k with
  | zero =>
    change T hω c (2 * 0 + 1) = _
    rw [T_odd hω H, H.a_zero, sub_zero]
  | succ k ih =>
    have h := step hω (a := a (k + 1)) (a' := a (k + 2)) (a'' := a k) (b := b (k + 1))
      (b' := b (k + 2))
      (by rw [H.ab _ (by omega) (by omega), if_pos rfl])
      (by rw [H.ab _ (by omega) (by omega), if_pos rfl])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (by rw [H.ab _ (by omega) (by omega), if_neg (by omega)])
      (H.aa _ _) (H.aa _ _) (H.aa _ _) (H.bb _ _)
    let u (v : V ≃ₗ[R] V) := (T hω c (2 * k + 1) * T hω c (2 * (k + 1)) *
      T hω c (2 * (k + 1) + 1) * T hω c (2 * (k + 2)))⁻¹ * v *
      (T hω c (2 * (k + 2)) * T hω c (2 * (k + 1) + 1) * T hω c (2 * (k + 1)))
    change u (boundaryTwist (T hω c) (k + 1)) * closingTwist (T hω c) (k + 1) *
      (u (boundaryTwist (T hω c) (k + 1)))⁻¹ = _
    rw [ih (by omega), boundaryTwist_T hω H hk]
    refine conj_eq _ (mul_mem (mul_mem (inv_mem ?_) (twist_mem _ _)) ?_) ?_
    · exact mul_mem (mul_mem (mul_mem (T_mem hω _) (T_mem hω _)) (T_mem hω _)) (T_mem hω _)
    · exact mul_mem (mul_mem (T_mem hω _) (T_mem hω _)) (T_mem hω _)
    rw [T_even hω H (k := k + 1) (by omega), T_even hω H (k := k + 2) (by omega), T_odd hω H k,
      T_odd hω H (k + 1)]
    convert h using 2

private theorem boundaryTwist_one (hg : 2 ≤ g) :
    boundaryTwist (T hω c) 1 * T hω c 0 = T hω c 0 ^ 2 := by
  rw [boundaryTwist_T hω H (i := 0) hg, H.a_zero, sub_zero, zero_add, ← H.c_zero, pow_two]

private theorem lantern_T (hg : 3 ≤ g) : T hω c 1 * T hω c 3 * T hω c 5 * lanternTwist (T hω c) 2 =
    lanternTwist (T hω c) 1 * lanternTwist (T hω c) 0 * T hω c 0 := by
  refine lantern hω (a := fun i => a (i + 1)) (b := fun i => b (i + 1)) (fun i j => ?_)
    (fun i j => H.aa _ _) (fun i j => H.bb _ _) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [H.ab _ (by omega) (by omega)]
    simp [Fin.ext_iff]
  · rw [T, H.c_zero]; rfl
  · exact (T_odd hω H 0).trans (by rw [H.a_zero, sub_zero]; rfl)
  · exact T_even hω H (k := 1) le_rfl
  · exact T_odd hω H 1
  · exact T_even hω H (k := 2) (by omega)
  · exact T_odd hω H 2
  · exact T_even hω H (k := 3) (by omega)

private theorem closingTwist_eq (hg : 1 ≤ g) : closingTwist (T hω c) g = twist hω (a g) := by
  obtain ⟨k, hk⟩ : ∃ k, g = k + 1 := ⟨g - 1, by omega⟩
  rw [hk]
  exact closingTwist_T hω H (by omega)

private theorem commute_closingTwist (hg : 1 ≤ g) :
    Commute (closingTwist (T hω c) g) (palindrome (T hω c) (2 * g)) := by
  rw [closingTwist_eq hω H hg, commute_iff_eq, eq_comm, ← mul_inv_eq_iff_eq_mul,
    conj_eq _ (palindrome_mem hω _) (palindrome_a hω H le_rfl), twist_neg]

private theorem hyperellipticWord_a {j : ℕ} (hg : 1 ≤ g) (hj : j ≤ g) :
    hyperellipticWord (T hω c) g (a j) = -a j := by
  change closingTwist (T hω c) g (palindrome (T hω c) (2 * g) (closingTwist (T hω c) g (a j))) = _
  rw [closingTwist_eq hω H hg, twist_apply _ _ (a j), H.aa, zero_smul, add_zero,
    palindrome_a' hω H hj le_rfl]
  simp [twist_apply, H.aa]

private theorem hyperellipticWord_b {j : ℕ} (h1 : 1 ≤ j) (hj : j ≤ g) :
    hyperellipticWord (T hω c) g (b j) = -b j := by
  change closingTwist (T hω c) g (palindrome (T hω c) (2 * g) (closingTwist (T hω c) g (b j))) = _
  rw [closingTwist_eq hω H (h1.trans hj), twist_apply _ _ (b j), H.ba hω _ h1 hj]
  rcases hj.eq_or_lt with rfl | h
  · rw [if_pos rfl, map_add, map_smul, palindrome_b_self hω H h1 le_rfl, palindrome_a hω H le_rfl]
    simp [-zsmul_eq_mul, twist_apply, H.aa, H.ba hω j h1 le_rfl]
    module
  · rw [if_neg h.ne', neg_zero, zero_smul, add_zero, palindrome_b hω H h1 h le_rfl]
    simp [twist_apply, H.ba hω g h1 hj, h.ne']

end Vectors

section Homology

variable {g : ℕ}

private theorem isChain (g : ℕ) : IsChain (intersectionForm g) g
    (fun k => Sum.elim (fun j => if j.1 + 1 = k then 1 else 0) 0)
    (fun k => Sum.elim 0 fun j => if j.1 + 1 = k then 1 else 0) (curveClass g) where
  a_zero := by ext (j | j) <;> simp
  aa k l := by simp [intersectionForm_apply]
  bb k l := by simp [intersectionForm_apply]
  ab k l h1 h2 := by
    have h (j : Fin g) : (if j.1 + 1 = l then if j.1 + 1 = k then (1 : ℤ) else 0 else 0) =
        if j = ⟨l - 1, by omega⟩ then if k = l then 1 else 0 else 0 := by
      simp only [Fin.ext_iff]
      split_ifs <;> first | rfl | omega
    simp [intersectionForm_apply, h]
  c_zero := rfl
  c_even {k} hk := by simp [curveClass, show k ≠ 0 by omega]
  c_odd k := by simp [curveClass, show (2 * k + 1) / 2 = k by omega]

/-- The actions on homology of the Dehn twists about Humphries' curves satisfy the relations. -/
theorem relations_twist (hg : 2 ≤ g) :
    Relations (fun i => twist (intersectionForm_isAlt g) (curveClass g i)) g where
  braid i hi j hj h := by
    rw [Surface.humphriesIndices, if_pos hg, Finset.mem_range] at hi hj
    rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact twist_braid _ (intersectionForm_curveClass_succ h (by omega))
    · exact (twist_braid _ (intersectionForm_curveClass_succ h (by omega))).symm
    · exact twist_braid _ (intersectionForm_curveClass_zero_four hg)
    · exact (twist_braid _ (intersectionForm_curveClass_zero_four hg)).symm
  commute i hi j hj h := by
    rw [Surface.humphriesIndices, if_pos hg, Finset.mem_range] at hi hj
    exact twist_commute _ (intersectionForm_curveClass_eq_zero (by omega) (by omega) h)
  extra r hr := by
    rcases hr with rfl | ⟨h, rfl⟩ | rfl
    · rw [mul_inv_eq_one]
      exact (twist_curveClass_chain hg).trans (boundaryTwist_one _ (isChain g) hg).symm
    · rw [mul_inv_eq_one]
      exact lantern_T _ (isChain g) (by omega)
    · exact commutatorElement_eq_one_iff_commute.2 (commute_closingTwist _ (isChain g) (by omega))

/-- The hyperelliptic involution acts on homology by `-1`. -/
theorem hyperellipticWord_twist (hg : 1 ≤ g) (v : Fin g ⊕ Fin g → ℤ) :
    hyperellipticWord (fun i => twist (intersectionForm_isAlt g) (curveClass g i)) g v = -v := by
  have ha (j : Fin g) : (Pi.single (.inl j) 1 : Fin g ⊕ Fin g → ℤ) =
      Sum.elim (fun k => if k.1 + 1 = j.1 + 1 then 1 else 0) 0 := by
    ext (k | k) <;> simp [Pi.single_apply, Fin.ext_iff]
  have hb (j : Fin g) : (Pi.single (.inr j) 1 : Fin g ⊕ Fin g → ℤ) =
      (Sum.elim 0 fun k => if k.1 + 1 = j.1 + 1 then 1 else 0 : Fin g ⊕ Fin g → ℤ) := by
    ext (k | k) <;> simp [Pi.single_apply, Fin.ext_iff]
  refine LinearMap.congr_fun (f := (hyperellipticWord (fun i => twist (intersectionForm_isAlt g)
    (curveClass g i)) g).toLinearMap) (g := -LinearMap.id) ?_ v
  refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
  change hyperellipticWord (fun i => twist (intersectionForm_isAlt g) (curveClass g i)) g
    (Pi.single s 1) = -Pi.single s 1
  rcases s with j | j
  · rw [ha]
    exact hyperellipticWord_a _ (isChain g) hg j.2
  · rw [hb]
    exact hyperellipticWord_b _ (isChain g) j.1.succ_pos j.2

end Homology

/-! ### Commutative groups -/

section Comm

variable {A : Type*} [CommGroup A]

/-- In a commutative group the elements of a family with the relations are all equal. -/
theorem eq_of_comm {x : ℕ → A} {g : ℕ} (hg : 2 ≤ g) (h : Relations x g) {i : ℕ} (hi : i ≤ 2 * g) :
    x i = x 1 := by
  have hb {i j : ℕ} (hi : i ≤ 2 * g) (hj : j ≤ 2 * g) (hij : Surface.humphriesMeets i j) :
      x i = x j := by
    have := h.braid i (by rw [Surface.humphriesIndices, if_pos hg]; simp; omega) j
      (by rw [Surface.humphriesIndices, if_pos hg]; simp; omega) hij
    rw [mul_comm (x j) (x i)] at this
    exact mul_left_cancel this
  have hs (n : ℕ) (hn : n < 2 * g) : x (n + 1) = x 1 := by
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (hb (i := n + 1 + 1) (j := n + 1) hn (by omega) (Or.inr (Or.inl ⟨by omega, rfl⟩))).trans
        (ih (by omega))
  rcases i with _ | i
  · exact (hb hi (by omega) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))).trans (hs 3 (by omega))
  · exact hs i (by omega)

/-- The abelianisation of the mapping class group of the surface of genus two has order ten. -/
theorem relations_two_const {t : A} : Relations (fun _ => t) 2 ↔ t ^ 10 = 1 := by
  have h : (t * t * t) ^ 4 * (boundaryTwist (fun _ => t) 1 * t)⁻¹ = t ^ 10 := by
    rw [boundaryTwist, mul_inv_cancel_comm, mul_inv_eq_iff_eq_mul, ← pow_two, ← pow_succ, ← pow_mul,
      ← pow_add]
  refine ⟨fun H => h ▸ H.extra _ (Or.inl rfl), fun H => ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ _ =>
    Commute.refl t, ?_⟩⟩
  rintro r (rfl | ⟨h2, -⟩ | rfl)
  · exact h.trans H
  · exact absurd rfl h2
  · exact commutatorElement_eq_one_iff_mul_comm.2 (mul_comm _ _)

/-- From genus three on the mapping class group is perfect: families in commutative groups with
the relations are trivial. -/
theorem eq_one_of_comm {x : ℕ → A} {g : ℕ} (hg : 3 ≤ g) (h : Relations x g) {i : ℕ}
    (hi : i ≤ 2 * g) : x i = 1 := by
  have hx (i : ℕ) (hi : i ≤ 2 * g) : x i = x 1 := eq_of_comm (by omega) h hi
  have hD := h.extra _ (Or.inr (Or.inl ⟨by omega, rfl⟩))
  have h0 : lanternTwist x 0 = x 0 := inv_mul_cancel_comm _ _
  have h1 : lanternTwist x 1 = x 0 := inv_mul_cancel_comm _ _
  have h2 : lanternTwist x 2 = x 0 := mul_inv_cancel_comm _ _
  rw [h0, h1, h2, hx 0 (by omega), hx 3 (by omega), hx 5 (by omega), mul_inv_eq_one,
    mul_eq_left] at hD
  rw [hx i hi, hD]

end Comm

end Published2.Wajnryb.Sanity
