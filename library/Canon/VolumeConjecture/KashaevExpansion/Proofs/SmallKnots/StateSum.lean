/-
The cut state sum of a braid word at a root of unity.
-/
import Canon.Lemmas.ColoredJones.Invariance
import Canon.Lemmas.ColoredJones.OfLink
import Canon.Other.Proofs.Lemmas.KnotPolynomial.Kashaev.RootSums
import Canon.Other.Proofs.Lemmas.KnotPolynomial.VolumeConjecture.RootOfUnity

/-!
# The cut state sum of a braid word at a root of unity

Let a knot of the 3-sphere be presented by a braid word `w` on `n + 1` strands and let
`q = exp (2π i / N)`, `v = exp (π i / N)`.  The value at `T = exp (-2π i / (4N))` of its coloured
Jones polynomial of colour `N` is `(-v) ^ (n - e)`, `e` the exponent sum, times a sum over the
labels `aⱼ` of the closed strands and one jump `k` at each letter.  A summand is `q ^ (∑ aⱼ)`
times one weight for each letter: a sign, powers of `v` and `q`, and q-Pochhammer symbols of the
labels at the crossing.  The labels are affine in the variables, so the sum of a given word is a
sum over the integral points of a polytope, in as many variables as the closing equations leave
free.

## Main definitions

* `VolumeConjecture.Expansion.crossingWeight`: the weight of a crossing.
* `VolumeConjecture.Expansion.preState`, `VolumeConjecture.Expansion.IsPath`: the labels along a
  word.
* `VolumeConjecture.Expansion.stateSum`: the sum.

## Main results

* `VolumeConjecture.Expansion.eval₂_ofLink_eq_stateSum`: the value of the coloured Jones
  polynomial is the sum.
* `VolumeConjecture.Expansion.stateSum_eq_sum_param`: the sum in free variables.
-/

noncomputable section

open scoped Manifold
open Real Finset LaurentPolynomial

namespace VolumeConjecture.Expansion

open Canon (qPochhammer)
open Canon.QuantumDilog (root isPrimitiveRoot_root)

/-- The root `v = exp (π i / N)`, whose square is `q = exp (2π i / N)`. -/
def halfRoot (N : ℕ) : ℂ := Complex.exp (π * Complex.I / N)

/-- The root `T = exp (2π i / (4N))`. -/
def quarterUnit (N : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * π * Complex.I / N / 4)) (Complex.exp_ne_zero _)

/-- The q-Pochhammer symbol `(q; q)ₙ` at `q = exp (2π i / N)`, of an integer index. -/
def rootPoch (N : ℕ) (n : ℤ) : ℂ := qPochhammer (root N) n.toNat

/-- The q-Pochhammer symbol `(q⁻¹; q⁻¹)ₙ` at `q = exp (2π i / N)`, of an integer index. -/
def rootPochBar (N : ℕ) (n : ℤ) : ℂ := qPochhammer (root N)⁻¹ n.toNat

/-- The weight of a crossing whose strands carry `a`, `b` on the side that acts first and `c`, `d`
on the other side. -/
def crossingWeight (N : ℕ) (pos : Bool) (a b c d : ℤ) : ℂ :=
  bif pos then
    (-1) ^ (a + c) * halfRoot N ^ ((c - a) * (1 - (c - b))) * root N ^ (-(b * (a + 1))) *
      (rootPoch N c / (rootPoch N b * rootPoch N (c - b))) *
      (rootPochBar N a / rootPochBar N d)
  else
    (-1) ^ (a + c) * halfRoot N ^ ((c - a) * (1 + (b - c))) * root N ^ (a * (c + 1)) *
      (rootPoch N d / (rootPoch N a * rootPoch N (b - c))) * (rootPoch N b / rootPoch N c)

/-- The weights of the letters of the quarter root. -/
theorem quarterUnit_zpow_two_mul (N : ℕ) (x : ℤ) :
    (quarterUnit N : ℂ) ^ (2 * x) = halfRoot N ^ x := by
  rw [zpow_mul, quarterUnit, Units.val_mk0, halfRoot, zpow_ofNat, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- Four steps of the quarter root make one step of the root. -/
theorem quarterUnit_zpow_four_mul (N : ℕ) (x : ℤ) :
    (quarterUnit N : ℂ) ^ (4 * x) = root N ^ x := by
  rw [zpow_mul, quarterUnit, Units.val_mk0, root, zpow_ofNat, ← Complex.exp_nat_mul]
  congr 2
  push_cast
  ring

/-- A half turn of the quarter root is a sign. -/
theorem quarterUnit_zpow_two_mul_natCast {N : ℕ} (hN : N ≠ 0) (x : ℤ) :
    (quarterUnit N : ℂ) ^ (2 * (N : ℤ) * x) = (-1) ^ x := by
  rw [mul_assoc, quarterUnit_zpow_two_mul, zpow_mul, zpow_natCast, halfRoot,
    ← Complex.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.2 hN), Complex.exp_pi_mul_I]

/-- The value of a monomial at the quarter root. -/
theorem eval₂_quarterUnit_T (N : ℕ) (x : ℤ) :
    eval₂ (Int.castRingHom ℂ) (quarterUnit N) (T x) = (quarterUnit N : ℂ) ^ x := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val]

/-- The Gaussian coefficient at the root is a quotient of q-Pochhammer symbols. -/
theorem gaussBinom_root {N : ℕ} [NeZero N] {n k : ℕ} (hk : k ≤ n) (hn : n < N) :
    MelvinMorton.gaussBinom (root N) n k =
      qPochhammer (root N) n / (qPochhammer (root N) k * qPochhammer (root N) (n - k)) := by
  have hq := isPrimitiveRoot_root (NeZero.ne N)
  have e : ∀ n k : ℕ, MelvinMorton.gaussBinom (root N) n k =
      Canon.MelvinMorton.gaussian (root N) n k := by
    intro n
    induction n with
    | zero => intro k; cases k <;> rfl
    | succ n ih =>
      intro k
      cases k with
      | zero => rfl
      | succ k => rw [MelvinMorton.gaussBinom, Canon.MelvinMorton.gaussian, ih, ih]
  rw [e, eq_div_iff (mul_ne_zero (Canon.Kashaev.qPochhammer_ne_zero hq (by omega))
    (Canon.Kashaev.qPochhammer_ne_zero hq (by omega))),
    Canon.Kashaev.gaussian_mul_qPochhammer _ _ _ hk]

/-- The upper factors of a q-Pochhammer symbol. -/
theorem prod_one_sub_pow {R : Type*} [CommRing R] (x : R) {a k : ℕ} (hk : k ≤ a) :
    qPochhammer x (a - k) * ∏ j ∈ range k, (1 - x ^ (a - j)) = qPochhammer x a := by
  conv_rhs => rw [show a = (a - k) + k by omega, Canon.Kashaev.qPochhammer_add]
  congr 1
  rw [← prod_range_reflect]
  refine prod_congr rfl fun j hj => ?_
  rw [mem_range] at hj
  congr 2
  omega

/-- The building block `f₊` at the quarter root. -/
theorem eval₂_fPlus {N a b k : ℕ} [NeZero N] (hk : k ≤ a) (ha : a < N) (hb : b + k < N) :
    eval₂ (Int.castRingHom ℂ) (quarterUnit N) (ColoredJones.fPlus N N a b k) =
      (quarterUnit N : ℂ) ^ (-((N : ℤ) - 1) ^ 2) *
        crossingWeight N true a b (b + k) (a - k) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hq := isPrimitiveRoot_root hN
  have hz : (quarterUnit N : ℂ) ≠ 0 := (quarterUnit N).ne_zero
  have hbar : qPochhammer (root N)⁻¹ (a - k) ≠ 0 :=
    Canon.Kashaev.qPochhammer_ne_zero hq.inv (by omega)
  have e4 : (quarterUnit N : ℂ) ^ (4 * (N : ℤ)) = 1 := by
    rw [quarterUnit_zpow_four_mul, zpow_natCast, hq.pow_eq_one]
  have er : (quarterUnit N : ℂ) ^ (4 : ℤ) = root N := by
    simpa using quarterUnit_zpow_four_mul N 1
  have er' : (quarterUnit N : ℂ) ^ (-4 : ℤ) = (root N)⁻¹ := by rw [zpow_neg, er]
  rw [ColoredJones.fPlus_eq N a b k hk, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    MelvinMorton.map_gaussBinom, map_prod]
  simp only [map_sub, map_mul, map_pow, map_one, eval₂_quarterUnit_T, e4, er, er', one_pow,
    one_mul, gaussBinom_root (Nat.le_add_left k b) hb, Nat.add_sub_cancel]
  have hp : ∏ j ∈ range k, (1 - (root N)⁻¹ ^ (a - j)) =
      qPochhammer (root N)⁻¹ a / qPochhammer (root N)⁻¹ (a - k) := by
    rw [eq_div_iff hbar, mul_comm, prod_one_sub_pow _ hk]
  rw [hp]
  simp only [crossingWeight, cond_true, rootPoch, rootPochBar]
  rw [show ((b : ℤ) + k).toNat = b + k by omega, show ((b : ℤ) + k - b).toNat = k by omega,
    show ((a : ℤ) - k).toNat = a - k by omega, Int.toNat_natCast, Int.toNat_natCast,
    mul_comm (qPochhammer (root N) b), inv_pow, ← zpow_natCast (root N), ← zpow_neg,
    ← quarterUnit_zpow_two_mul_natCast hN, ← quarterUnit_zpow_two_mul,
    ← quarterUnit_zpow_four_mul, ← quarterUnit_zpow_four_mul]
  simp only [← mul_assoc, ← zpow_add₀ hz]
  congr 2
  have he : 2 * ((N : ℤ) - 1) * ((a : ℤ) - b - k) - 2 * k * (k + b - a) +
      4 * -((b * (a + 1) : ℕ) : ℤ) = 2 * N * ((a : ℤ) + (b + k)) +
      2 * (((b : ℤ) + k - a) * (1 - (b + k - b))) + 4 * -((b : ℤ) * (a + 1)) +
      4 * N * (-(b : ℤ) - k) := by
    push_cast
    ring
  rw [show -((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b - k) -
      2 * k * (k + b - a) + 4 * -((b * (a + 1) : ℕ) : ℤ) = -((N : ℤ) - 1) ^ 2 +
      (2 * ((N : ℤ) - 1) * ((a : ℤ) - b - k) - 2 * k * (k + b - a) +
        4 * -((b * (a + 1) : ℕ) : ℤ)) by ring, he, ← add_assoc _ _ (4 * (N : ℤ) * _),
    zpow_add₀ hz _ (4 * (N : ℤ) * _), zpow_mul _ (4 * (N : ℤ)), e4, one_zpow, mul_one]
  ring_nf

/-- The building block `f₋` at the quarter root. -/
theorem eval₂_fMinus {N a b k : ℕ} [NeZero N] (hk : k ≤ b) (hb : b < N) (ha : a + k < N) :
    eval₂ (Int.castRingHom ℂ) (quarterUnit N) (ColoredJones.fMinus N N a b k) =
      (quarterUnit N : ℂ) ^ (((N : ℤ) - 1) ^ 2) *
        crossingWeight N false a b (b - k) (a + k) := by
  have hN : N ≠ 0 := NeZero.ne N
  have hq := isPrimitiveRoot_root hN
  have hz : (quarterUnit N : ℂ) ≠ 0 := (quarterUnit N).ne_zero
  have hp : qPochhammer (root N) (b - k) ≠ 0 :=
    Canon.Kashaev.qPochhammer_ne_zero hq (by omega)
  have e4 : (quarterUnit N : ℂ) ^ (4 * (N : ℤ)) = 1 := by
    rw [quarterUnit_zpow_four_mul, zpow_natCast, hq.pow_eq_one]
  have e4' : (quarterUnit N : ℂ) ^ (-(4 * (N : ℤ))) = 1 := by rw [zpow_neg, e4, inv_one]
  have er : (quarterUnit N : ℂ) ^ (4 : ℤ) = root N := by
    simpa using quarterUnit_zpow_four_mul N 1
  rw [ColoredJones.fMinus_eq N a b k hk, map_mul, map_mul, map_mul, map_mul, map_pow, map_pow,
    MelvinMorton.map_gaussBinom, map_prod]
  simp only [map_sub, map_mul, map_pow, map_one, eval₂_quarterUnit_T, e4', er, one_pow, one_mul,
    gaussBinom_root (Nat.le_add_left k a) ha, Nat.add_sub_cancel]
  have hP : ∏ j ∈ range k, (1 - root N ^ (b - j)) =
      qPochhammer (root N) b / qPochhammer (root N) (b - k) := by
    rw [eq_div_iff hp, mul_comm, prod_one_sub_pow _ hk]
  rw [hP]
  simp only [crossingWeight, cond_false, rootPoch]
  rw [show ((a : ℤ) + k).toNat = a + k by omega, show ((b : ℤ) - ((b : ℤ) - k)).toNat = k by omega,
    show ((b : ℤ) - k).toNat = b - k by omega, Int.toNat_natCast, Int.toNat_natCast,
    mul_comm (qPochhammer (root N) a), ← zpow_natCast (root N),
    ← quarterUnit_zpow_two_mul_natCast hN, ← quarterUnit_zpow_two_mul,
    ← quarterUnit_zpow_four_mul, ← quarterUnit_zpow_four_mul]
  simp only [← mul_assoc, ← zpow_add₀ hz]
  congr 2
  have he : ((N : ℤ) - 1) ^ 2 + 2 * ((N : ℤ) - 1) * ((a : ℤ) - b + k) -
      2 * k * (k + a - b) + 4 * ((a * (b - k + 1) : ℕ) : ℤ) = ((N : ℤ) - 1) ^ 2 +
      2 * N * ((a : ℤ) + (b - k)) + 2 * (((b : ℤ) - k - a) * (1 + (b - (b - k)))) +
      4 * ((a : ℤ) * ((b : ℤ) - k + 1)) + 4 * N * ((k : ℤ) - b) := by
    push_cast [Nat.cast_sub hk]
    ring
  rw [he, zpow_add₀ hz _ (4 * (N : ℤ) * _), zpow_mul _ (4 * (N : ℤ)), e4, one_zpow, mul_one]
  ring_nf

variable {m : ℕ}

/-- The sign of a letter. -/
def letterSign (x : Fin (m - 1) × Bool) : ℤ := bif x.2 then 1 else -1

/-- The labels on the side of a letter that acts first, from those on the other side and the jump
`k` at the letter. -/
def preState (x : Fin (m - 1) × Bool) (k : ℤ) (b : Fin m → ℤ) : Fin m → ℤ := fun j =>
  if j.val = x.1.val then b ⟨x.1.val + 1, by omega⟩ + letterSign x * k
  else if j.val = x.1.val + 1 then b ⟨x.1.val, by omega⟩ - letterSign x * k
  else b j

/-- The labels `b` lie in the colours of dimension `N`. -/
def InRange (N : ℕ) (b : Fin m → ℤ) : Prop := ∀ j, 0 ≤ b j ∧ b j < N

/-- The jumps `k` lead from the labels `b` through labels in range to the labels `a`. -/
def IsPath (N : ℕ) : (w : List (Fin (m - 1) × Bool)) → (Fin w.length → ℤ) → (Fin m → ℤ) →
    (Fin m → ℤ) → Prop
  | [], _, b, a => b = a
  | x :: w, k, b, a => InRange N (preState x (k 0) b) ∧
      IsPath N w (fun i => k i.succ) (preState x (k 0) b) a

/-- The product of the weights along a path. -/
def pathWeight (N : ℕ) : (w : List (Fin (m - 1) × Bool)) → (Fin w.length → ℤ) →
    (Fin m → ℤ) → ℂ
  | [], _, _ => 1
  | x :: w, k, b =>
      crossingWeight N x.2 (preState x (k 0) b ⟨x.1.val, by omega⟩)
          (preState x (k 0) b ⟨x.1.val + 1, by omega⟩) (b ⟨x.1.val, by omega⟩)
          (b ⟨x.1.val + 1, by omega⟩) *
        pathWeight N w (fun i => k i.succ) (preState x (k 0) b)

/-- The integer labels of a labelling. -/
def intLabels {ι : Type*} {N : ℕ} (a : ι → Fin N) : ι → ℤ := fun j => ((a j : ℕ) : ℤ)

open Classical in
/-- An entry of the matrix of a letter at the quarter root. -/
theorem eval₂_letterMatrix {N : ℕ} [NeZero N] (x : Fin (m - 1) × Bool) (b h : Fin m → Fin N) :
    eval₂ (Int.castRingHom ℂ) (quarterUnit N)
        (YangBaxter.letterMatrix (ColoredJones.rPlus N) (ColoredJones.rMinus N) m x b h) =
      ∑ k : Fin N, if intLabels h = preState x (k : ℕ) (intLabels b) then
        (quarterUnit N : ℂ) ^ (-((N : ℤ) - 1) ^ 2 * letterSign x) *
          crossingWeight N x.2 (intLabels h ⟨x.1.val, by omega⟩)
            (intLabels h ⟨x.1.val + 1, by omega⟩) (intLabels b ⟨x.1.val, by omega⟩)
            (intLabels b ⟨x.1.val + 1, by omega⟩)
      else 0 := by
  obtain ⟨i, s⟩ := x
  set p : Fin m := ⟨i.val, by omega⟩ with hp
  set r : Fin m := ⟨i.val + 1, by omega⟩ with hr
  have hpre : ∀ k : ℤ, intLabels h = preState (i, s) k (intLabels b) ↔
      (∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = h j) ∧
        ((h p : ℕ) : ℤ) = (b r : ℕ) + letterSign (i, s) * k ∧
        ((h r : ℕ) : ℤ) = (b p : ℕ) - letterSign (i, s) * k := by
    intro k
    constructor
    · intro e
      refine ⟨fun j hj hj' => Fin.ext ?_, ?_, ?_⟩
      · have := congrFun e j
        simp only [preState, hj, hj', if_false, intLabels] at this
        exact_mod_cast this.symm
      · simpa [preState, intLabels, hp] using congrFun e p
      · simpa [preState, intLabels, hr] using congrFun e r
    · rintro ⟨h0, h1, h2⟩
      funext j
      by_cases hj : j.val = i.val
      · obtain rfl : j = p := Fin.ext hj
        simpa [preState, intLabels, hp] using h1
      by_cases hj' : j.val = i.val + 1
      · obtain rfl : j = r := Fin.ext hj'
        simpa [preState, intLabels, hr] using h2
      simp [preState, intLabels, hj, hj', h0 j hj hj']
  simp only [hpre, YangBaxter.letterMatrix]
  by_cases h0 : ∀ j : Fin m, j.val ≠ i.val → j.val ≠ i.val + 1 → b j = h j
  swap
  · rw [if_neg h0, map_zero]
    exact (sum_eq_zero fun k _ => if_neg fun e => h0 e.1).symm
  rw [if_pos h0]
  have hbp := (b p).isLt
  have hbr := (b r).isLt
  have hhp := (h p).isLt
  have hhr := (h r).isLt
  cases s
  · simp only [cond_false, ColoredJones.rMinus, ColoredJones.bMinus, apply_ite, map_zero,
      letterSign, neg_mul, one_mul, intLabels, ← hp, ← hr]
    by_cases hc : (b p : ℕ) ≤ h r ∧ (b p : ℕ) + b r = h p + h r
    · rw [if_pos hc, sum_eq_single_of_mem ⟨(h r : ℕ) - b p, by omega⟩ (mem_univ _)
        fun k _ hk => if_neg fun e => hk (Fin.ext (by have := e.2.2; simp only; omega)),
        if_pos ⟨h0, by simp only; omega, by simp only; omega⟩,
        eval₂_fMinus (by omega) hhr (by omega), mul_neg_one, neg_neg]
      congr 2 <;> omega
    · rw [if_neg hc]
      exact (sum_eq_zero fun k _ => if_neg fun e => hc ⟨by omega, by omega⟩).symm
  · simp only [cond_true, ColoredJones.rPlus, ColoredJones.bPlus, apply_ite, map_zero, letterSign,
      one_mul, intLabels, ← hp, ← hr]
    by_cases hc : (h r : ℕ) ≤ b p ∧ (b p : ℕ) + b r = h p + h r
    · rw [if_pos hc, sum_eq_single_of_mem ⟨(b p : ℕ) - h r, by omega⟩ (mem_univ _)
        fun k _ hk => if_neg fun e => hk (Fin.ext (by have := e.2.2; simp only; omega)),
        if_pos ⟨h0, by simp only; omega, by simp only; omega⟩,
        eval₂_fPlus (by omega) hhp (by omega), mul_one]
      congr 2 <;> omega
    · rw [if_neg hc]
      exact (sum_eq_zero fun k _ => if_neg fun e => hc ⟨by omega, by omega⟩).symm

/-- The integer labels of a labelling are in range. -/
theorem inRange_intLabels {N j : ℕ} (a : Fin j → Fin N) : InRange N (intLabels a) :=
  fun i => ⟨by simp [intLabels], by simp [intLabels]⟩

open Classical in
/-- An entry of the matrix of a word at the quarter root is a sum over the jumps at its
letters. -/
theorem eval₂_braidMatrix {N : ℕ} [NeZero N] (w : List (Fin (m - 1) × Bool))
    (b a : Fin m → Fin N) :
    eval₂ (Int.castRingHom ℂ) (quarterUnit N) (ColoredJones.braidMatrix N m w b a) =
      (quarterUnit N : ℂ) ^ (-((N : ℤ) - 1) ^ 2 * ColoredJones.wordExponent w) *
        ∑ k : Fin w.length → Fin N, if IsPath N w (intLabels k) (intLabels b) (intLabels a)
          then pathWeight N w (intLabels k) (intLabels b) else 0 := by
  have hinj : ∀ u u' : Fin m → Fin N, intLabels u = intLabels u' ↔ u = u' := fun u u' =>
    ⟨fun e => funext fun j => Fin.ext (by simpa [intLabels] using congrFun e j), fun e => e ▸ rfl⟩
  induction w generalizing b with
  | nil =>
    simp only [ColoredJones.braidMatrix, YangBaxter.wordMatrix, List.map_nil, List.prod_nil,
      ColoredJones.wordExponent, List.sum_nil, mul_zero, zpow_zero, one_mul, IsPath, pathWeight,
      hinj, Matrix.one_apply, apply_ite, map_one, map_zero]
    simp
  | cons x w ih =>
    have hcons : ColoredJones.braidMatrix N m (x :: w) =
        YangBaxter.letterMatrix (ColoredJones.rPlus N) (ColoredJones.rMinus N) m x *
          ColoredJones.braidMatrix N m w := by
      simp [ColoredJones.braidMatrix, YangBaxter.wordMatrix]
    have hexp : ColoredJones.wordExponent (x :: w) =
        letterSign x + ColoredJones.wordExponent w := by
      simp [ColoredJones.wordExponent, letterSign]
    have hR : ∀ F : (Fin (x :: w).length → Fin N) → ℂ,
        ∑ k, F k = ∑ k₀ : Fin N, ∑ k : Fin w.length → Fin N, F (Fin.cons k₀ k) := fun F => by
      refine Eq.trans ?_ (Fintype.sum_prod_type'
        (fun (k₀ : Fin N) (k : Fin w.length → Fin N) => F (Fin.cons k₀ k)))
      exact (Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (w.length + 1) => Fin N)
        (fun p => F (Fin.cons p.1 p.2)) F fun _ => rfl).symm
    rw [hcons, Matrix.mul_apply, map_sum, hexp, mul_add, zpow_add₀ (quarterUnit N).ne_zero,
      hR, mul_sum]
    simp only [map_mul, eval₂_letterMatrix, sum_mul, ih]
    rw [sum_comm]
    refine sum_congr rfl fun k₀ _ => ?_
    by_cases hr : InRange N (preState x (k₀ : ℕ) (intLabels b))
    · obtain ⟨h, hh⟩ : ∃ h : Fin m → Fin N, intLabels h = preState x (k₀ : ℕ) (intLabels b) :=
        ⟨fun j => ⟨(preState x (k₀ : ℕ) (intLabels b) j).toNat, by
          have := hr j; omega⟩, funext fun j => Int.toNat_of_nonneg (hr j).1⟩
      refine (sum_eq_single_of_mem h (mem_univ _) fun u _ hu => ?_).trans ?_
      · rw [if_neg fun e => hu ((hinj _ _).1 (e.trans hh.symm)), zero_mul]
      rw [if_pos hh, mul_sum, mul_sum, mul_sum]
      refine sum_congr rfl fun k _ => ?_
      have hk : intLabels (Fin.cons k₀ k : Fin (x :: w).length → Fin N) =
          Fin.cons ((k₀ : ℕ) : ℤ) (intLabels k) := funext fun i => by
        refine Fin.cases ?_ (fun i => ?_) i <;> simp [intLabels]
      rw [hk]
      have hr' : InRange N (intLabels h) := hh ▸ hr
      have he : (fun i => intLabels k i) = intLabels k := rfl
      simp only [IsPath, pathWeight, Fin.cons_zero, Fin.cons_succ, ← hh, hr', true_and, he]
      split_ifs <;> ring
    · rw [sum_eq_zero fun u _ => ?_, mul_sum, sum_eq_zero fun k _ => ?_]
      · rw [if_neg fun e => hr.elim ?_, mul_zero]
        have := e.1
        simpa [IsPath, intLabels] using this
      · rw [if_neg fun e => hr ?_, zero_mul]
        rw [← e]
        exact inRange_intLabels u

section Closure

variable {n : ℕ}

open Classical in
/-- The summand of the state sum at the labels `a` of the closed strands and the jumps `k`. -/
def stateTerm (N : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) (a : Fin n → ℤ)
    (k : Fin w.length → ℤ) : ℂ :=
  if InRange N a ∧ InRange N k ∧ IsPath N w k (Fin.cons 0 a) (Fin.cons 0 a) then
    root N ^ (∑ j, a j) * pathWeight N w k (Fin.cons 0 a) else 0

/-- The cut state sum of a word on `n + 1` strands at the root of unity. -/
def stateSum (N : ℕ) (w : List (Fin (n + 1 - 1) × Bool)) : ℂ :=
  (-halfRoot N) ^ ((n : ℤ) - ColoredJones.wordExponent w) *
    ∑ a : Fin n → Fin N, ∑ k : Fin w.length → Fin N, stateTerm N w (intLabels a) (intLabels k)

open Classical in
/-- The normalised polynomial of a word at the quarter root is its state sum. -/
theorem eval₂_normalized_eq_stateSum {N : ℕ} [NeZero N] (w : List (Fin (n + 1 - 1) × Bool)) :
    eval₂ (Int.castRingHom ℂ) (quarterUnit N) (ColoredJones.normalized N (n + 1) w) =
      stateSum N w := by
  have hN : N ≠ 0 := NeZero.ne N
  have hz : (quarterUnit N : ℂ) ≠ 0 := (quarterUnit N).ne_zero
  set e := ColoredJones.wordExponent w
  rw [ColoredJones.normalized_eq_brokenTrace N n.succ_ne_zero, ColoredJones.brokenTrace, map_mul,
    map_sum, stateSum, mul_sum, ← (Fin.consEquiv fun _ => Fin N).sum_comp, Fintype.sum_prod_type,
    mul_sum, sum_eq_single_of_mem (0 : Fin N) (mem_univ _) fun z _ hz0 => sum_eq_zero fun a _ => by
      rw [if_neg fun h => hz0 (Fin.ext (by simpa [Fin.consEquiv] using h 0 rfl)), map_zero,
        mul_zero]]
  refine sum_congr rfl fun a _ => ?_
  have hlab : intLabels (Fin.consEquiv (fun _ => Fin N) ((0 : Fin N), a)) =
      Fin.cons 0 (intLabels a) := funext fun i => by
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [intLabels, Fin.consEquiv]
  rw [if_pos fun j hj => by obtain rfl : j = 0 := Fin.ext hj; simp [Fin.consEquiv], map_mul,
    eval₂_braidMatrix, eval₂_quarterUnit_T, eval₂_quarterUnit_T, hlab,
    show ∑ j, ((Fin.consEquiv (fun _ => Fin N) ((0 : Fin N), a) j : ℕ) : ℤ) =
      ∑ j, intLabels a j by simp [Fin.sum_univ_succ, Fin.consEquiv, intLabels]]
  set S := ∑ j, intLabels a j
  have hsum : ∑ k : Fin w.length → Fin N, stateTerm N w (intLabels a) (intLabels k) =
      root N ^ S * ∑ k : Fin w.length → Fin N,
        if IsPath N w (intLabels k) (Fin.cons 0 (intLabels a)) (Fin.cons 0 (intLabels a))
          then pathWeight N w (intLabels k) (Fin.cons 0 (intLabels a)) else 0 := by
    rw [mul_sum]
    refine sum_congr rfl fun k _ => ?_
    simp only [stateTerm, inRange_intLabels, true_and, mul_ite, mul_zero, S]
  have hsign : ((-1 : ℂ)) ^ ((n : ℤ) - e) = (-1) ^ (e - (n : ℤ)) := by
    rw [← neg_sub, zpow_neg, ← inv_zpow, inv_neg, inv_one]
  rw [hsum, ← neg_one_mul (halfRoot N), mul_zpow, hsign, ← quarterUnit_zpow_two_mul_natCast hN,
    ← quarterUnit_zpow_two_mul, ← quarterUnit_zpow_four_mul]
  simp only [← mul_assoc, ← zpow_add₀ hz]
  rw [mul_right_comm, ← zpow_add₀ hz]
  congr 2
  push_cast
  ring

/-- **The cut state sum.** The value at `T = exp (-2π i / (4N))` of the coloured Jones polynomial
of a knot presented by a word is the state sum of the word. -/
theorem eval₂_ofLink_eq_stateSum
    {K : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}
    {L₀ : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} {w : List (Fin (n + 1 - 1) × Bool)}
    (h : Braid.IsClosure (Braid.BraidGroup.mk (n + 1) (FreeGroup.mk w)) L₀)
    (hL : L₀.toSphere.IsotopicB K) {N : ℕ} (hN : N ≠ 0) :
    eval₂ (Int.castRingHom ℂ)
        (Units.mk0 (Complex.exp (-(2 * π * Complex.I) / N / 4)) (Complex.exp_ne_zero _))
        (ColoredJones.ofLink K N) = stateSum N w := by
  have : NeZero N := ⟨hN⟩
  rw [ColoredJones.eval₂_ofLink h hL, ← eval₂_normalized_eq_stateSum]
  congr 2
  refine Units.ext ?_
  simp [quarterUnit, ← Complex.exp_neg, neg_div]

/-- **The state sum in free variables.** If every path is the value of `φ` at some of its own
coordinates, and these coordinates of `φ x` are `x`, the sum runs over the free variables. -/
theorem stateSum_eq_sum_param {d : ℕ} {N : ℕ} (w : List (Fin (n + 1 - 1) × Bool))
    (sel : Fin d → Fin n ⊕ Fin w.length)
    (φ : (Fin d → ℤ) → (Fin n → ℤ) × (Fin w.length → ℤ))
    (hφ : ∀ a k, InRange N a → InRange N k → IsPath N w k (Fin.cons 0 a) (Fin.cons 0 a) →
      φ (fun i => Sum.elim a k (sel i)) = (a, k))
    (hsel : ∀ x, (fun i => Sum.elim (φ x).1 (φ x).2 (sel i)) = x) :
    stateSum N w = (-halfRoot N) ^ ((n : ℤ) - ColoredJones.wordExponent w) *
      ∑ x : Fin d → Fin N, stateTerm N w (φ (intLabels x)).1 (φ (intLabels x)).2 := by
  classical
  rw [stateSum]
  congr 1
  have hsupp : ∀ a k, stateTerm N w a k ≠ 0 →
      InRange N a ∧ InRange N k ∧ IsPath N w k (Fin.cons 0 a) (Fin.cons 0 a) := fun a k h => by
    by_contra hc
    exact h (if_neg hc)
  have hs : ∀ p : (Fin n → Fin N) × (Fin w.length → Fin N),
      intLabels (fun i => Sum.elim p.1 p.2 (sel i)) =
        fun i => Sum.elim (intLabels p.1) (intLabels p.2) (sel i) := fun p => funext fun i => by
    cases h : sel i <;> simp [intLabels, h]
  rw [← Fintype.sum_prod_type']
  refine sum_bij_ne_zero (fun p _ _ => fun i => Sum.elim p.1 p.2 (sel i))
    (fun _ _ _ => mem_univ _) (fun p₁ _ hp₁ p₂ _ hp₂ h => ?_) (fun x _ hx => ?_) fun p _ hp => ?_
  · obtain ⟨ha₁, hk₁, hw₁⟩ := hsupp _ _ hp₁
    obtain ⟨ha₂, hk₂, hw₂⟩ := hsupp _ _ hp₂
    have e₁ := hφ _ _ ha₁ hk₁ hw₁
    have e₂ := hφ _ _ ha₂ hk₂ hw₂
    rw [← hs] at e₁ e₂
    rw [h, e₂] at e₁
    exact Prod.ext
      (funext fun j => Fin.ext (by
        simpa [intLabels] using (congrFun (congrArg Prod.fst e₁) j).symm))
      (funext fun j => Fin.ext (by
        simpa [intLabels] using (congrFun (congrArg Prod.snd e₁) j).symm))
  · obtain ⟨h1, h2, -⟩ := hsupp _ _ hx
    refine ⟨(fun j => ⟨((φ (intLabels x)).1 j).toNat, by have := h1 j; omega⟩,
      fun j => ⟨((φ (intLabels x)).2 j).toNat, by have := h2 j; omega⟩), mem_univ _, ?_, ?_⟩
    · have e1 : intLabels (fun j => (⟨((φ (intLabels x)).1 j).toNat,
          by have := h1 j; omega⟩ : Fin N)) = (φ (intLabels x)).1 :=
        funext fun j => Int.toNat_of_nonneg (h1 j).1
      have e2 : intLabels (fun j => (⟨((φ (intLabels x)).2 j).toNat,
          by have := h2 j; omega⟩ : Fin N)) = (φ (intLabels x)).2 :=
        funext fun j => Int.toNat_of_nonneg (h2 j).1
      rwa [e1, e2]
    · funext i
      refine Fin.ext ?_
      have := congrFun (hsel (intLabels x)) i
      cases h : sel i <;> simp [h, intLabels] at this ⊢ <;> omega
  · obtain ⟨ha, hk, hw⟩ := hsupp _ _ hp
    rw [hs, hφ _ _ ha hk hw]

end Closure

end VolumeConjecture.Expansion

end
