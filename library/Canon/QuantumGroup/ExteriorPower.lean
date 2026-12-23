/-
The quantum exterior powers of the natural module of `U_q(sl_n)`, with merge, split and pairing.
-/
import Canon.Hopf.FDRep.Dual
import Canon.QuantumGroup.Hopf
import Canon.QuantumGroup.RootLattice
import Canon.Lemmas.QuantumGroup.B2SpinModule
import Canon.QuantumGroup.GlCartan
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Basic
import Canon.Lemmas.QuantumGroup.RootLatticePresentation
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Quantum exterior powers

The quantum exterior algebra of the natural module of `U_q(sl_n)` has in degree `k` a basis `x_S`
indexed by the `k`-element sets `S` of the letters `0, …, n - 1`, the wedge of the letters of `S`
in decreasing order.  `E_i` replaces the letter `i + 1` by `i`, `F_i` the letter `i` by `i + 1`,
with coefficient `1`, and `K_i` scales `x_S` by `q` to the power `[i ∈ S] - [i + 1 ∈ S]`.

## Main definitions

* `QuantumGroup.exteriorPower n q k`: the representation in degree `k`.
* `QuantumGroup.exteriorPower.wedge`: the multiplication, from degrees `k` and `l` to `k + l`.
* `QuantumGroup.exteriorPower.comultiply`: the splitting in the other direction.
* `QuantumGroup.exteriorPower.complementPairing`: the map to the dual in complementary degree.
* `QuantumGroup.exteriorPower.pivotPairing`, `pivotCopairing`: the pairing and copairing with the
  dual on the side that needs the pivotal structure.
-/

namespace QuantumGroup

open TensorProduct

noncomputable section

namespace exteriorPower

/-- The `k`-element sets of the letters `0, …, n - 1`. -/
abbrev Subsets (n k : ℕ) : Type :=
  {S : Finset (Fin n) // S.card = k}

/-- The letter `i` of the node `i`. -/
def lower {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1, by omega⟩

/-- The letter `i + 1` of the node `i`. -/
def upper {n : ℕ} (i : Fin (n - 1)) : Fin n :=
  ⟨i.1 + 1, by omega⟩

/-- The two letters of a node differ. -/
theorem lower_ne_upper {n : ℕ} (i : Fin (n - 1)) : lower i ≠ upper i := fun h => by
  simpa [lower, upper] using congrArg Fin.val h

variable {K : Type*} [Field K] {n : ℕ} (k : ℕ)

/-- The basis vector of a set with the letter `y` replaced by `x`, or zero. -/
def moved (x y : Fin n) (S : Subsets n k) : Subsets n k →₀ K :=
  if h : y ∈ S.1 ∧ x ∉ S.1 then
    Finsupp.single ⟨insert x (S.1.erase y), by
      rw [Finset.card_insert_of_notMem (by simp [h.2]), Finset.card_erase_of_mem h.1, S.2]
      have := Finset.card_pos.2 ⟨y, h.1⟩
      have := S.2
      omega⟩ 1
  else 0

/-- The operator that replaces the letter `y` by the letter `x`. -/
def move (x y : Fin n) : Module.End K (Subsets n k →₀ K) :=
  Finsupp.linearCombination K (moved k x y)

/-- The exponent of `K_i` at a set: `[i ∈ S] - [i + 1 ∈ S]`. -/
def torusExponent (i : Fin (n - 1)) (S : Finset (Fin n)) : ℤ :=
  (if lower i ∈ S then 1 else 0) - (if upper i ∈ S then 1 else 0)

variable (q : Kˣ)

/-- The diagonal operator with the values `q` to the powers `e S`. -/
def diagonal (e : Subsets n k → ℤ) : Module.End K (Subsets n k →₀ K) :=
  Finsupp.linearCombination K fun S => Finsupp.single S ((q ^ e S : Kˣ) : K)

/-- A diagonal operator on a basis vector. -/
theorem diagonal_single (e : Subsets n k → ℤ) (S : Subsets n k) (c : K) :
    diagonal k q e (Finsupp.single S c) = Finsupp.single S (c * ((q ^ e S : Kˣ) : K)) := by
  simp [diagonal]

/-- The invertible operator of `K_i`. -/
def torusUnit (i : Fin (n - 1)) : (Module.End K (Subsets n k →₀ K))ˣ where
  val := diagonal k q fun S => torusExponent i S.1
  inv := diagonal k q fun S => -torusExponent i S.1
  val_inv := Finsupp.lhom_ext fun S c => by
    simp [diagonal_single, Module.End.mul_apply, zpow_ne_zero]
  inv_val := Finsupp.lhom_ext fun S c => by
    simp [diagonal_single, Module.End.mul_apply, zpow_ne_zero]

/-- A moved basis vector. -/
theorem move_single (x y : Fin n) (S : Subsets n k) (c : K) :
    move k x y (Finsupp.single S c) = c • moved k x y S := by
  simp [move]

/-- A moved basis vector, when the move is possible. -/
theorem moved_of {x y : Fin n} {S : Subsets n k} (h : y ∈ S.1 ∧ x ∉ S.1) :
    ∃ T : Subsets n k, T.1 = insert x (S.1.erase y) ∧
      (moved k x y S : Subsets n k →₀ K) = Finsupp.single T 1 := by
  simp only [moved, dif_pos h]
  exact ⟨_, rfl, rfl⟩

/-- A move that is not possible gives zero. -/
theorem moved_of_not {x y : Fin n} {S : Subsets n k} (h : ¬(y ∈ S.1 ∧ x ∉ S.1)) :
    (moved k x y S : Subsets n k →₀ K) = 0 :=
  dif_neg h

/-- The torus operators conjugate a move to a multiple of it. -/
theorem torus_conj_move (i : Fin (n - 1)) (x y : Fin n) (hxy : x ≠ y) :
    (torusUnit k q i : Module.End K (Subsets n k →₀ K)) * move k x y *
        (((torusUnit k q i)⁻¹ : (Module.End K (Subsets n k →₀ K))ˣ) :
          Module.End K (Subsets n k →₀ K)) =
      ((q ^ ((if lower i = x then 1 else 0) - (if upper i = x then 1 else 0) -
          (if lower i = y then 1 else 0) + (if upper i = y then 1 else 0) : ℤ) : Kˣ) : K) •
        move k x y := by
  refine Finsupp.lhom_ext fun S c => ?_
  change diagonal k q _ (move k x y (diagonal k q _ (Finsupp.single S c))) =
    (_ : K) • move k x y (Finsupp.single S c)
  rw [diagonal_single, move_single, move_single]
  by_cases h : y ∈ S.1 ∧ x ∉ S.1
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k h
    rw [e, map_smul, diagonal_single, Finsupp.smul_single, Finsupp.smul_single,
      Finsupp.smul_single]
    congr 1
    simp only [smul_eq_mul, mul_one, one_mul]
    rw [mul_assoc, ← Units.val_mul, ← zpow_add, mul_comm]
    congr 3
    have hw : ∀ z : Fin n, (if z ∈ T.1 then (1 : ℤ) else 0) =
        (if z ∈ S.1 then 1 else 0) + (if z = x then 1 else 0) - (if z = y then 1 else 0) := by
      intro z
      rw [hT]
      by_cases hzx : z = x
      · subst hzx; simp [hxy, h.2]
      · by_cases hzy : z = y
        · subst hzy; simp [Ne.symm hxy, h.1]
        · simp [hzx, hzy]
    simp only [torusExponent, hw]
    ring
  · simp [moved_of_not (K := K) k h]

/-- Raising and lowering operators of one node: their commutator. -/
theorem move_commutator (hq : ((q : K) - ((q⁻¹ : Kˣ) : K)) ≠ 0) (i : Fin (n - 1)) :
    move k (lower i) (upper i) * move k (upper i) (lower i) -
        move k (upper i) (lower i) * move k (lower i) (upper i) =
      ((q : K) - ((q⁻¹ : Kˣ) : K))⁻¹ •
        ((torusUnit k q i : Module.End K (Subsets n k →₀ K)) -
          (((torusUnit k q i)⁻¹ : (Module.End K (Subsets n k →₀ K))ˣ) :
            Module.End K (Subsets n k →₀ K))) := by
  refine Finsupp.lhom_ext fun S c => ?_
  have hne := lower_ne_upper i
  change move k _ _ (move k _ _ (Finsupp.single S c)) -
      move k _ _ (move k _ _ (Finsupp.single S c)) =
    (_ : K) • (diagonal k q _ (Finsupp.single S c) - diagonal k q _ (Finsupp.single S c))
  rw [diagonal_single, diagonal_single, move_single, move_single]
  by_cases hl : lower i ∈ S.1 <;> by_cases hu : upper i ∈ S.1
  · simp [moved_of_not (K := K) k (x := lower i) (y := upper i) (S := S) (by simp [hl]),
      moved_of_not (K := K) k (x := upper i) (y := lower i) (S := S) (by simp [hu]),
      torusExponent, hl, hu]
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k (x := upper i) (y := lower i) (S := S) ⟨hl, hu⟩
    obtain ⟨T', hT', e'⟩ := moved_of (K := K) k (x := lower i) (y := upper i) (S := T)
      (by simp [hT, hne])
    have hTS : T' = S := by
      apply Subtype.ext
      rw [hT', hT, Finset.erase_insert (by simp [hu]), Finset.insert_erase hl]
    rw [e, moved_of_not (K := K) k (x := lower i) (y := upper i) (S := S) (by simp [hl])]
    simp only [move_single, e', hTS, Finsupp.smul_single, smul_eq_mul, smul_zero,
      map_zero, sub_zero, mul_one, torusExponent, hl, hu, if_true, if_false, zpow_one, zpow_neg,
      ← Finsupp.single_sub]
    congr 1
    rw [← mul_sub, ← mul_assoc, mul_comm _ c, mul_assoc, inv_mul_cancel₀ hq, mul_one]
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k (x := lower i) (y := upper i) (S := S) ⟨hu, hl⟩
    obtain ⟨T', hT', e'⟩ := moved_of (K := K) k (x := upper i) (y := lower i) (S := T)
      (by simp [hT, hne.symm])
    have hTS : T' = S := by
      apply Subtype.ext
      rw [hT', hT, Finset.erase_insert (by simp [hl]), Finset.insert_erase hu]
    rw [e, moved_of_not (K := K) k (x := upper i) (y := lower i) (S := S) (by simp [hu])]
    simp only [move_single, e', hTS, Finsupp.smul_single, smul_eq_mul, smul_zero,
      map_zero, zero_sub, mul_one, torusExponent, hl, hu, if_true, if_false, zpow_one, zpow_neg,
      inv_inv, ← Finsupp.single_sub, ← Finsupp.single_neg]
    congr 1
    rw [← mul_sub, ← neg_sub ((q : K)) _, mul_neg, mul_neg, ← mul_assoc, mul_comm _ c,
      mul_assoc, inv_mul_cancel₀ hq, mul_one]
  · simp [moved_of_not (K := K) k (x := lower i) (y := upper i) (S := S) (by simp [hu]),
      moved_of_not (K := K) k (x := upper i) (y := lower i) (S := S) (by simp [hl]),
      torusExponent, hl, hu]

/-- Two moves of which neither puts in the letter that the other takes out commute. -/
theorem move_comm {x y x' y' : Fin n} (h₁ : x ≠ y') (h₂ : x' ≠ y) :
    (move k x y * move k x' y' : Module.End K (Subsets n k →₀ K)) =
      move k x' y' * move k x y := by
  refine Finsupp.lhom_ext fun S c => ?_
  simp only [Module.End.mul_apply, move_single, map_smul]
  congr 1
  by_cases h : y ∈ S.1 ∧ x ∉ S.1 <;> by_cases h' : y' ∈ S.1 ∧ x' ∉ S.1
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k h
    obtain ⟨T', hT', e'⟩ := moved_of (K := K) k h'
    rw [e, e', move_single, move_single]
    by_cases hd : x = x' ∨ y = y'
    · rw [moved_of_not (K := K) k (x := x) (y := y) (S := T') (by rw [hT']; simp; grind),
        moved_of_not (K := K) k (x := x') (y := y') (S := T) (by rw [hT]; simp; grind)]
    · rw [not_or] at hd
      obtain ⟨U, hU, f⟩ := moved_of (K := K) k (x := x) (y := y) (S := T')
        (by simp [hT', h.1, h.2, hd.1, hd.2, Ne.symm h₂])
      obtain ⟨U', hU', f'⟩ := moved_of (K := K) k (x := x') (y := y') (S := T)
        (by simp [hT, h'.1, h'.2, Ne.symm hd.1, Ne.symm hd.2, Ne.symm h₁])
      rw [f, f', show U = U' from Subtype.ext (by rw [hU, hU', hT, hT']; ext z; simp; grind)]
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k h
    rw [e, moved_of_not (K := K) k h', map_zero, move_single,
      moved_of_not (K := K) k (x := x') (y := y') (S := T) (by rw [hT]; simp; grind), smul_zero]
  · obtain ⟨T', hT', e'⟩ := moved_of (K := K) k h'
    rw [e', moved_of_not (K := K) k h, map_zero, move_single,
      moved_of_not (K := K) k (x := x) (y := y) (S := T') (by rw [hT']; simp; grind), smul_zero]
  · rw [moved_of_not (K := K) k h, moved_of_not (K := K) k h', map_zero, map_zero]

/-- A move is nilpotent of order two. -/
theorem move_mul_self (x y : Fin n) :
    (move k x y * move k x y : Module.End K (Subsets n k →₀ K)) = 0 := by
  refine Finsupp.lhom_ext fun S c => ?_
  simp only [Module.End.mul_apply, move_single, map_smul, LinearMap.zero_apply]
  by_cases h : y ∈ S.1 ∧ x ∉ S.1
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k h
    rw [e, move_single, moved_of_not (K := K) k (x := x) (y := y) (S := T) (by simp [hT]),
      smul_zero, smul_zero]
  · rw [moved_of_not (K := K) k h, map_zero, smul_zero]

/-- A move, then one through a neighbouring letter, then the first again, gives zero. -/
theorem move_sandwich {x y x' y' : Fin n} (hxy : x ≠ y)
    (h : x' = y ∧ y' ≠ x ∨ y' = x ∧ x' ≠ y) :
    (move k x y * move k x' y' * move k x y : Module.End K (Subsets n k →₀ K)) = 0 := by
  refine Finsupp.lhom_ext fun S c => ?_
  simp only [Module.End.mul_apply, move_single, map_smul, LinearMap.zero_apply]
  by_cases h0 : y ∈ S.1 ∧ x ∉ S.1
  · obtain ⟨T, hT, e⟩ := moved_of (K := K) k h0
    rw [e, move_single]
    by_cases h1 : y' ∈ T.1 ∧ x' ∉ T.1
    · obtain ⟨U, hU, e'⟩ := moved_of (K := K) k h1
      rw [e', map_smul, move_single,
        moved_of_not (K := K) k (x := x) (y := y) (S := U) (by rw [hU, hT]; simp; grind),
        smul_zero, smul_zero, smul_zero]
    · rw [moved_of_not (K := K) k h1, smul_zero, map_zero, smul_zero]
  · rw [moved_of_not (K := K) k h0, map_zero, map_zero, smul_zero]

/-- The Cartan matrix of type `A` in terms of the letters of the nodes. -/
theorem cartan_eq_letters (i j : Fin (n - 1)) :
    (glCartan n).cartan i j =
      (if lower i = lower j then 1 else 0) - (if upper i = lower j then 1 else 0) -
        (if lower i = upper j then 1 else 0) + (if upper i = upper j then 1 else 0) := by
  change CartanMatrix.A (n - 1) i j = _
  simp only [CartanMatrix.A, Matrix.of_apply, lower, upper, Fin.ext_iff]
  grind

/-- Distinct nodes are neighbours with exponent `2` or commute with exponent `1`. -/
theorem serreExp_cases {i j : Fin (n - 1)} (h : i ≠ j) :
    (glCartan n).serreExp i j = 2 ∧ (upper i = lower j ∨ upper j = lower i) ∨
      (glCartan n).serreExp i j = 1 ∧ upper i ≠ lower j ∧ upper j ≠ lower i := by
  have hc : (glCartan n).cartan i j = _ := rfl
  simp only [CartanDatum.serreExp]
  change ((1 - CartanMatrix.A (n - 1) i j).toNat = 2 ∧ _) ∨
    (1 - CartanMatrix.A (n - 1) i j).toNat = 1 ∧ _
  simp only [CartanMatrix.A, Matrix.of_apply, lower, upper, Fin.ext_iff, ne_eq]
  have h' : i.1 ≠ j.1 := Fin.val_ne_of_ne h
  split_ifs <;> omega

/-- The Serre relation of exponent `1` is commutation. -/
theorem qSerre_one {A : Type*} [Ring A] [Algebra K A] (v : Kˣ) (x y : A) :
    qSerre K v 1 x y = x * y - y * x := by
  simp [qSerre, Finset.sum_range_succ, qBinomial, sub_eq_add_neg]

variable (n)

/-- The action of `U_q(sl_n)` in degree `k` of the quantum exterior algebra. -/
def rep (hq : ∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1) :
    Uq K q (RootDatum.rootLattice (glCartan n)) →ₐ[K]
      Module.End K (Subsets n k →₀ K) :=
  Uq.liftRootLattice (k := K) (q := q) (C := glCartan n)
    (B := Module.End K (Subsets n k →₀ K))
    (fun i => move k (lower i) (upper i)) (fun i => move k (upper i) (lower i))
    (torusUnit k q)
    (fun i j => Units.ext <| Finsupp.lhom_ext fun S c => by
      simp [torusUnit, Module.End.mul_apply, diagonal_single, mul_comm, mul_left_comm, mul_assoc])
    (fun i j => by
      rw [torus_conj_move k q i _ _ (lower_ne_upper j), cartan_eq_letters,
        show (glCartan n).d i = 1 from rfl, pow_one])
    (fun i j => by
      rw [torus_conj_move k q i _ _ (lower_ne_upper j).symm, cartan_eq_letters,
        show (glCartan n).d i = 1 from rfl, pow_one]
      congr 3
      ring)
    (fun i => by
      rw [show (glCartan n).d i = 1 from rfl, pow_one]
      refine move_commutator k q (fun h => hq 2 two_ne_zero (Units.ext ?_)) i
      have h' : (q : K) = ((q⁻¹ : Kˣ) : K) := sub_eq_zero.1 h
      rw [pow_two, Units.val_mul]
      nth_rw 2 [h']
      rw [Units.mul_inv, Units.val_one])
    (fun i j h => move_comm k (fun e => h (Fin.ext (congrArg (fun z : Fin n => z.1) e)))
      (fun e => h (Fin.ext (by simpa [upper] using (congrArg Fin.val e).symm))))
    (fun i j h => by
      rcases serreExp_cases h with ⟨e, ha⟩ | ⟨e, ha, hb⟩
      · refine qSerre_eq_zero_of_mul_self_eq_zero _ e.ge _ _ (move_mul_self k _ _) fun _ => ?_
        refine move_sandwich k (lower_ne_upper i) ?_
        simp only [lower, upper, Fin.ext_iff, ne_eq] at ha h ⊢
        omega
      · rw [e, qSerre_one, sub_eq_zero]
        exact move_comm k (Ne.symm hb) (Ne.symm ha))
    (fun i j h => by
      rcases serreExp_cases h with ⟨e, ha⟩ | ⟨e, ha, hb⟩
      · refine qSerre_eq_zero_of_mul_self_eq_zero _ e.ge _ _ (move_mul_self k _ _) fun _ => ?_
        refine move_sandwich k (lower_ne_upper i).symm ?_
        simp only [lower, upper, Fin.ext_iff, ne_eq] at ha h ⊢
        omega
      · rw [e, qSerre_one, sub_eq_zero]
        exact move_comm k ha hb)

end exteriorPower


/-- The `k`-th quantum exterior power of the natural module of `U_q(sl_n)`, as a
finite-dimensional representation: the basis `x_S` indexed by the `k`-element sets of letters,
`E_i` replacing `i + 1` by `i`, `F_i` replacing `i` by `i + 1`, and `K_i` acting by
`q ^ ([i ∈ S] - [i + 1 ∈ S])`.

See more: ckm-webs-quantum-skew p.10
Convention: the degree-`k` part of the quantum exterior algebra by its basis `x_S`, `S` decreasing; letters and nodes are numbered from `0`; any field and any `q` that is not a root of unity; for `k > n` the module is zero. -/
def exteriorPower {K : Type} [Field K] (n : ℕ) (q : Kˣ)
    [hq : Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)] (k : ℕ) :
    Hopf.FDRep K (Uq K q (RootDatum.rootLattice (glCartan n))) where
  V := exteriorPower.Subsets n k →₀ K
  ρ := exteriorPower.rep n k q hq.out

namespace exteriorPower

variable {K : Type} [Field K] {n : ℕ} (q : Kˣ) (k l : ℕ)

/-- The multiplication of the quantum exterior algebra: `x_S ⊗ x_T` goes to
`(-q) ^ ℓ(S, T) x_(S ∪ T)` for disjoint `S`, `T` and to zero otherwise.

See more: ckm-webs-quantum-skew p.10 -/
def wedge : (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K) →ₗ[K] (Subsets n (k + l) →₀ K) :=
  TensorProduct.lift <| Finsupp.linearCombination K fun S =>
    Finsupp.linearCombination K fun T =>
      if h : Disjoint S.1 T.1 then
        Finsupp.single ⟨S.1 ∪ T.1, by rw [Finset.card_union_of_disjoint h, S.2, T.2]⟩
          ((-(q : K)) ^ ExteriorWebs.cross S.1 T.1)
      else 0

/-- The splitting of the quantum exterior algebra: `x_S` goes to `(-1) ^ (k l)` times the sum,
over the `k`-element subsets `T` of `S`, of `(-q) ^ (-ℓ(S ∖ T, T)) x_T ⊗ x_(S ∖ T)`.

See more: ckm-webs-quantum-skew p.10 -/
def comultiply :
    (Subsets n (k + l) →₀ K) →ₗ[K] (Subsets n k →₀ K) ⊗[K] (Subsets n l →₀ K) :=
  Finsupp.linearCombination K fun S =>
    (-1 : K) ^ (k * l) • ∑ T : Subsets n k,
      if h : T.1 ⊆ S.1 then
        ((-(q : K))⁻¹ ^ ExteriorWebs.cross (S.1 \ T.1) T.1) •
          (Finsupp.single T 1 ⊗ₜ[K]
            Finsupp.single (⟨S.1 \ T.1, by
              rw [Finset.card_sdiff_of_subset h, S.2, T.2, Nat.add_sub_cancel_left]⟩ :
                Subsets n l) 1)
      else 0

/-- The map `D_k` from degree `k` to the dual of degree `l`, used for `k + l = n`: the value of
`x_S` at `x_T` is `(-q) ^ ℓ(S, T)` for disjoint `S`, `T` and zero otherwise.

See more: ckm-webs-quantum-skew p.10
Convention: the source has `l = n - k`, where it is the pairing into the trivial module of top degree; any pair of degrees here. -/
def complementPairing : (Subsets n k →₀ K) →ₗ[K] Module.Dual K (Subsets n l →₀ K) :=
  Finsupp.linearCombination K fun S =>
    Finsupp.linearCombination K fun T =>
      if Disjoint S.1 T.1 then (-(q : K)) ^ ExteriorWebs.cross S.1 T.1 else 0

/-- The value `q ^ (2 ℓ(S, Sᶜ) - k (n - k))` of `K_{2ρ}` on `x_S`. -/
def pivotValue (S : Subsets n k) : Kˣ :=
  q ^ (2 * (ExteriorWebs.cross S.1 S.1ᶜ : ℤ) - k * ((n : ℤ) - k))

/-- The right cap `V ⊗ V* → K` of the pivotal structure `K_{2ρ}`, for `V` the degree `k`: the
pivotal automorphism `x_S ↦ q ^ (2 ℓ(S, Sᶜ) - k (n - k)) x_S`, then the evaluation. The left cap
`V* ⊗ V → K` is the plain evaluation, and this one is the zigzag partner of `pivotCopairing`.

See more: ckm-webs-quantum-skew p.12
Convention: of the two caps the source displays the one on `V* ⊗ V`, plain evaluation, which needs no definition; this is the other, on `V ⊗ V*`, which a pivotal functor with the source's cup has to use: the pivotal isomorphism `K_{2ρ}` (inverse to the cup's scalars), then evaluation. -/
def pivotPairing : (Subsets n k →₀ K) ⊗[K] Module.Dual K (Subsets n k →₀ K) →ₗ[K] K :=
  TensorProduct.lift <| Finsupp.linearCombination K fun S =>
    (pivotValue q k S : K) • Module.Dual.eval K (Subsets n k →₀ K) (Finsupp.single S 1)

/-- The copairing with the dual on the left, through the inverse of `K_{2ρ}`: `1` goes to the sum
of `q ^ (k (n - k) - 2 ℓ(S, Sᶜ)) x*_S ⊗ x_S`.

See more: ckm-webs-quantum-skew p.11 -/
def pivotCopairing : K →ₗ[K] Module.Dual K (Subsets n k →₀ K) ⊗[K] (Subsets n k →₀ K) :=
  LinearMap.toSpanSingleton K _ (∑ S : Subsets n k,
    (((pivotValue q k S)⁻¹ : Kˣ) : K) • (Finsupp.lapply S ⊗ₜ[K] Finsupp.single S 1))

end exteriorPower

end

end QuantumGroup
