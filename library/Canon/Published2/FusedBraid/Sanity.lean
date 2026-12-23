/-
Tests for the eigenvalues of the braiding on the tensor square of a symmetric power.
-/
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.QuantumSl2.BraidingChannel
import Canon.Published2.FusedBraid
import Mathlib.Tactic.LinearCombination

/-!
# Tests for `Published2.FusedBraid.eigenvalue`

* Values: for single strands the eigenvalues `q` and `-q⁻¹` of the Hecke algebra, and for bundles of
  two strands the three roots `q⁴`, `-1`, `q⁻²` of the cubic equation of the source.
* They are eigenvalues of the R-matrix: on every copy of the simple module `V_(2l)` in the tensor
  square of the module `V_k` of quantum `sl₂` the braiding acts by the `l`-th of them, up to the
  factor `q ^ (k² / 2)` between the R-matrices of `gl₂` and `sl₂`.
* The square of an eigenvalue is a ratio of twists, which are powers of `q` with the sums of the
  contents of the cells as exponents.
* The closure of a crossing is a curl: the sum of the eigenvalues, weighted by the quantum
  dimensions of the summands, is the twist of the bundle times its quantum dimension.
* At `q = 1` the eigenvalues are the signs of the summands of the symmetric and exterior squares.
-/

namespace Published2.FusedBraid.Sanity

open CategoryTheory MonoidalCategory Published2.FusedBraid QuantumGroup QuantumSl2 WeightModuleB

/-- For single strands the eigenvalues are `-q⁻¹` and `q`. -/
theorem eigenvalue_one {R : Type*} [CommRing R] (q : Rˣ) :
    eigenvalue q 1 0 = -q⁻¹ ∧ eigenvalue q 1 1 = q := by
  constructor <;> simp [eigenvalue]

/-- For bundles of two strands the eigenvalues are the roots of the cubic of the source. -/
theorem eigenvalue_two {R : Type*} [CommRing R] (q : Rˣ) (x : R) :
    (∏ l, (x - eigenvalue q 2 l)) =
      x ^ 3 - ((q : R) ^ 4 - 1 + ((q⁻¹ : Rˣ) : R) ^ 2) * x ^ 2 -
        ((q : R) ^ 4 - (q : R) ^ 2 + ((q⁻¹ : Rˣ) : R) ^ 2) * x + (q : R) ^ 2 := by
  have h : (q : R) * ((q⁻¹ : Rˣ) : R) = 1 := q.mul_inv
  have h0 : eigenvalue q 2 0 = q⁻¹ ^ 2 := by
    simp [eigenvalue]
  have h1 : eigenvalue q 2 1 = -1 := by
    have e : ((1 : Fin 3) : ℤ) * ((1 : Fin 3) + 1) - (2 : ℕ) = 0 := by simp
    rw [eigenvalue, e]
    simp
    norm_num
  have h2 : eigenvalue q 2 2 = q ^ 4 := by
    have e : ((2 : Fin 3) : ℤ) * ((2 : Fin 3) + 1) - (2 : ℕ) = (4 : ℕ) := by simp
    rw [eigenvalue, e]
    simp
    norm_num
  rw [Fin.prod_univ_three, h0, h1, h2]
  push_cast
  linear_combination (x * (q : R) ^ 2 + (q : R) ^ 2) * ((q : R) * ((q⁻¹ : Rˣ) : R) + 1) * h

/-- A vector of `V_a ⊗ V_a` killed by `E` vanishes if its coefficients at the `v₀ ⊗ v_y` do. -/
private theorem eq_zero_of_E_mul {K : Type*} [Field K] {q : Kˣ} {a : ℕ}
    (hne : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt q (i : ℤ) ≠ 0)
    (u : (weylModule q a ⊗ weylModule q a).ι → K)
    (hE : ∀ p, ∑ r, (weylModule q a ⊗ weylModule q a).E p r * u r = 0)
    (h0 : ∀ y : Fin (a + 1), u ((0 : Fin (a + 1)), y) = 0)
    (p : (weylModule q a ⊗ weylModule q a).ι) : u p = 0 := by
  have hK0 : ∀ i j : (weylModule q a).ι, i ≠ j → (weylModule q a).K i j = 0 := fun i j h => by
    rw [K_apply, if_neg h]
  have hK1 : ∀ i : (weylModule q a).ι, (weylModule q a).K i i ≠ 0 := fun i => by
    rw [K_apply, if_pos rfl]
    exact Units.ne_zero _
  have key : ∀ (n : ℕ) (hn : n < a + 1) (y : (weylModule q a).ι),
      u ((⟨n, hn⟩ : Fin (a + 1)), y) = 0 := by
    intro n
    induction n with
    | zero => exact fun _ y => h0 y
    | succ n ih =>
      intro hn y
      have hn' : n < a + 1 := by omega
      let x₀ : (weylModule q a).ι := (⟨n, hn'⟩ : Fin (a + 1))
      let x₁ : (weylModule q a).ι := (⟨n + 1, hn⟩ : Fin (a + 1))
      let P : (weylModule q a ⊗ weylModule q a).ι := (x₁, y)
      have hT : ∀ r s : (weylModule q a).ι,
          (weylModule q a ⊗ weylModule q a).E (x₀, y) (r, s) =
            (weylModule q a).E x₀ r * (weylModule q a).K y s +
              (1 : Matrix (weylModule q a).ι (weylModule q a).ι K) x₀ r *
                (weylModule q a).E y s := fun r s => by
        first
        | exact rfl
        | exact add_comm ((1 : Matrix (weylModule q a).ι (weylModule q a).ι K) x₀ r *
            (weylModule q a).E y s) ((weylModule q a).E x₀ r * (weylModule q a).K y s)
      have hz : ∀ r s : (weylModule q a).ι, (r, s) ≠ (x₁, y) →
          (weylModule q a ⊗ weylModule q a).E (x₀, y) (r, s) * u (r, s) = 0 := fun r s hrs => by
        by_cases hr : r = x₀
        · have hu : u (r, s) = 0 := by
            rw [hr]
            exact ih hn' s
          exact mul_eq_zero_of_right _ hu
        · have h1 : (1 : Matrix (weylModule q a).ι (weylModule q a).ι K) x₀ r = 0 :=
            Matrix.one_apply_ne (Ne.symm hr)
          have h2 : (weylModule q a).E x₀ r * (weylModule q a).K y s = 0 := by
            by_cases hr' : r = x₁
            · have h3 : (weylModule q a).K y s = 0 :=
                hK0 y s fun e => hrs (Prod.ext hr' e.symm)
              rw [h3, mul_zero]
            · have h3 : (weylModule q a).E x₀ r = 0 := if_neg fun e => hr' (Fin.ext e)
              rw [h3, zero_mul]
          refine mul_eq_zero_of_left ((hT r s).trans ?_) _
          rw [h2, h1, zero_mul, add_zero]
      have h1 : (1 : Matrix (weylModule q a).ι (weylModule q a).ι K) x₀ x₁ = 0 :=
        Matrix.one_apply_ne fun e => by
          have e' : n = n + 1 := congrArg Fin.val e
          omega
      have h2 : (weylModule q a).E x₀ x₁ = qInt q ((a : ℤ) - n) := if_pos rfl
      have h3 : (weylModule q a ⊗ weylModule q a).E (x₀, y) (x₁, y) =
          qInt q ((a : ℤ) - n) * (weylModule q a).K y y :=
        (hT x₁ y).trans (by rw [h1, h2, zero_mul, add_zero])
      have hq : qInt q ((a : ℤ) - n) ≠ 0 := by
        rw [← Nat.cast_sub (by omega : n ≤ a)]
        exact hne _ (by omega) (by omega)
      have hs : ∑ r, (weylModule q a ⊗ weylModule q a).E (x₀, y) r * u r =
          (weylModule q a ⊗ weylModule q a).E (x₀, y) P * u P :=
        Finset.sum_eq_single P
          (fun b _ hb => by
            obtain ⟨r, s⟩ := b
            exact hz r s hb)
          (fun e => absurd (Finset.mem_univ P) e)
      have h := hs.symm.trans (hE (x₀, y))
      exact (mul_eq_zero.mp h).resolve_left fun e => mul_ne_zero hq (hK1 y) (h3.symm.trans e)
  obtain ⟨⟨x, hx⟩, y⟩ := p
  exact key x hx y

/-- Morphisms `V_(2 l) ⟶ V_a ⊗ V_a` agree if their coefficients at `v₀ ⊗ v_(a-l)` do, when
`[1], …, [a]` do not vanish. -/
private theorem hom_ext_of_apply {K : Type*} [Field K] {q : Kˣ} {a l : ℕ} (hl : l ≤ a)
    (hne : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt q (i : ℤ) ≠ 0)
    {f g : weylModule q (2 * l) ⟶ weylModule q a ⊗ weylModule q a}
    (h : f.1 ((0 : Fin (a + 1)), (⟨a - l, by omega⟩ : Fin (a + 1))) (0 : Fin (2 * l + 1)) =
      g.1 ((0 : Fin (a + 1)), (⟨a - l, by omega⟩ : Fin (a + 1))) (0 : Fin (2 * l + 1))) :
    f = g := by
  have hw : ∀ (u : weylModule q (2 * l) ⟶ weylModule q a ⊗ weylModule q a) (y : Fin (a + 1))
      (i : Fin (2 * l + 1)), (y : ℕ) + l ≠ a + i → u.1 ((0 : Fin (a + 1)), y) i = 0 :=
    fun u y i hy => by
      by_contra hu
      have e : ((a : ℤ) - 2 * ((0 : ℕ) : ℤ)) + ((a : ℤ) - 2 * (y.val : ℤ)) =
          ((2 * l : ℕ) : ℤ) - 2 * (i.val : ℤ) := hom_wt u hu
      omega
  have col : ∀ i : (weylModule q (2 * l)).ι,
      (∀ p, ∑ r, f.1 p r * (weylModule q (2 * l)).E r i =
        ∑ r, g.1 p r * (weylModule q (2 * l)).E r i) →
      (∀ y : Fin (a + 1), f.1 ((0 : Fin (a + 1)), y) i = g.1 ((0 : Fin (a + 1)), y) i) →
      ∀ p, f.1 p i = g.1 p i := fun i hE h0 p =>
    sub_eq_zero.mp (eq_zero_of_E_mul hne (fun p => f.1 p i - g.1 p i) (fun p => by
      have hf := congrFun (congrFun (hom_mul_E f) p) i
      have hg := congrFun (congrFun (hom_mul_E g) p) i
      rw [Matrix.mul_apply, Matrix.mul_apply] at hf hg
      simp only [mul_sub, Finset.sum_sub_distrib]
      exact sub_eq_zero.mpr (hf.symm.trans ((hE p).trans hg)))
      (fun y => sub_eq_zero.mpr (h0 y)) p)
  have key : ∀ (n : ℕ) (hn : n < 2 * l + 1) (p : (weylModule q a ⊗ weylModule q a).ι),
      f.1 p (⟨n, hn⟩ : Fin (2 * l + 1)) = g.1 p (⟨n, hn⟩ : Fin (2 * l + 1)) := by
    intro n
    induction n with
    | zero =>
      intro hn
      refine col (⟨0, hn⟩ : Fin (2 * l + 1)) (fun p => Finset.sum_congr rfl fun r _ => ?_)
        fun y => ?_
      · have e : (weylModule q (2 * l)).E r (⟨0, hn⟩ : Fin (2 * l + 1)) = 0 :=
          weylModule_E_apply_zero q (2 * l) r
        exact (mul_eq_zero_of_right _ e).trans (mul_eq_zero_of_right _ e).symm
      · by_cases hy : (y : ℕ) + l = a + 0
        · obtain rfl : y = ⟨a - l, Nat.lt_succ_of_le (Nat.sub_le a l)⟩ :=
            Fin.ext (show (y : ℕ) = a - l by omega)
          exact h
        · exact (hw f y ⟨0, hn⟩ hy).trans (hw g y ⟨0, hn⟩ hy).symm
    | succ n ih =>
      intro hn
      have hn' : n < 2 * l + 1 := by omega
      by_cases hnl : n + 1 ≤ l
      · intro p
        have keyF : ∀ u : weylModule q (2 * l) ⟶ weylModule q a ⊗ weylModule q a,
            u.1 p (⟨n + 1, hn⟩ : Fin (2 * l + 1)) * qInt q ((n : ℤ) + 1) =
              ∑ r, (weylModule q a ⊗ weylModule q a).F p r *
                u.1 r (⟨n, hn'⟩ : Fin (2 * l + 1)) := fun u => by
          let i₀ : (weylModule q (2 * l)).ι := (⟨n, hn'⟩ : Fin (2 * l + 1))
          have hF := congrFun (congrFun (hom_mul_F u) p) i₀
          rw [Matrix.mul_apply, Matrix.mul_apply,
            Finset.sum_eq_single
              (show (weylModule q (2 * l)).ι from (⟨n + 1, hn⟩ : Fin (2 * l + 1)))
              (fun r _ hr => by
              have hz : (weylModule q (2 * l)).F r i₀ = 0 :=
                if_neg fun e => hr (Fin.ext e)
              rw [hz, mul_zero]) (fun e => absurd (Finset.mem_univ _) e)] at hF
          have h1 : (weylModule q (2 * l)).F
              (show (weylModule q (2 * l)).ι from (⟨n + 1, hn⟩ : Fin (2 * l + 1)))
              i₀ = qInt q ((n : ℤ) + 1) := if_pos rfl
          rw [h1] at hF
          exact hF
        have h0 := hne (n + 1) (by omega) (by omega)
        rw [Nat.cast_succ] at h0
        refine mul_right_cancel₀ h0 ((keyF f).trans (Eq.trans ?_ (keyF g).symm))
        exact Finset.sum_congr rfl fun r _ => by rw [ih hn' r]
      · refine col (⟨n + 1, hn⟩ : Fin (2 * l + 1))
          (fun p => Finset.sum_congr rfl fun r _ => ?_) fun y => ?_
        · by_cases hr : r = (⟨n, hn'⟩ : Fin (2 * l + 1))
          · rw [hr, ih hn' p]
          · have e : (weylModule q (2 * l)).E r (⟨n + 1, hn⟩ : Fin (2 * l + 1)) = 0 :=
              if_neg fun e => hr (Fin.ext (by
                have e' : n + 1 = Fin.val r + 1 := e
                show Fin.val r = n
                omega))
            exact (mul_eq_zero_of_right _ e).trans (mul_eq_zero_of_right _ e).symm
        · have hy : (y : ℕ) + l ≠ a + (n + 1) := by
            have := y.isLt
            omega
          exact (hw f y ⟨n + 1, hn⟩ hy).trans (hw g y ⟨n + 1, hn⟩ hy).symm
  refine Subtype.ext (Matrix.ext fun p i => ?_)
  obtain ⟨i, hi⟩ := i
  exact key i hi p

/-- The braiding on the channel `V_(2 l)` of `V_a ⊗ V_a`, when only `[1], …, [a]` are known not to
vanish. -/
private theorem eq_channelScalar_smul {K : Type*} [Field K] {s : Kˣ} {a l : ℕ} (hl : l ≤ a)
    (hne : ∀ i : ℕ, 1 ≤ i → i ≤ a → qInt (s ^ 2) (i : ℤ) ≠ 0)
    (f g : weylModule (s ^ 2) (2 * l) ⟶ weylModule (s ^ 2) a ⊗ weylModule (s ^ 2) a)
    (hg : g.1 = braidingMatrix (weylModule (s ^ 2) a) (weylModule (s ^ 2) a) * f.1) :
    g = channelScalar s a (a - l) • f := by
  have hc : ((2 * l : ℕ) : ℤ) = 2 * (a : ℤ) - 2 * ((a - l : ℕ) : ℤ) := by omega
  have e : ∀ j : ℕ, ((s ^ (((a : ℤ) - 2 * j) * a) : Kˣ) : K) *
      ((-1) ^ j * (((s ^ 2) ^ (-((j : ℤ) * ((a : ℤ) - j + 1))) : Kˣ) : K)) =
        channelScalar s a j := fun j => by
    rw [channelScalar, mul_left_comm _ ((-1 : K) ^ j), ← Units.val_mul, ← zpow_natCast s 2,
      ← zpow_mul, ← zpow_add]
    congr 3
    push_cast
    ring
  have h1 := braidingMatrix_mul_apply_zero hc (Nat.sub_le a l) f
  rw [channel_last hc (Nat.sub_le a l) hne f, ← mul_assoc, e] at h1
  refine hom_ext_of_apply hl hne ?_
  show g.1 _ _ = (channelScalar s a (a - l) • f.1) _ _
  refine Eq.trans ?_ (Matrix.smul_apply _ _ _ _).symm
  rw [smul_eq_mul]
  exact (congrFun (congrFun hg _) _).trans h1

/-- The eigenvalues are those of the R-matrix: the braiding of the module `V_k` of quantum `sl₂`
with itself, multiplied by the factor `q ^ (k² / 2)` between the R-matrices of `gl₂` and `sl₂`, acts
on every copy of the simple module `V_(2l)` in `V_k ⊗ V_k` by the `l`-th eigenvalue. -/
theorem braidingMatrix_mul {K : Type*} [Field K] (s : Kˣ) (k : ℕ) (l : Fin (k + 1))
    (hk : ∀ i : ℕ, 1 ≤ i → i ≤ k → qInt (s ^ 2) (i : ℤ) ≠ 0)
    (f : weylModule (s ^ 2) (2 * l) ⟶ weylModule (s ^ 2) k ⊗ weylModule (s ^ 2) k) :
    ((s ^ k ^ 2 : Kˣ) : K) •
        (braidingMatrix (weylModule (s ^ 2) k) (weylModule (s ^ 2) k) * f.1) =
      ((eigenvalue (s ^ 2) k l : Kˣ) : K) • f.1 := by
  have hl := l.isLt
  have hX : IsRestricted (weylModule (s ^ 2) k) :=
    ((TiltingCat.toFundamental (s ^ 2)).obj
      ⟨LusztigModule.weyl (s ^ 2) k, isTilting_weyl_of_qInt_ne_zero hk⟩).2.isRestricted
  have h := eq_channelScalar_smul (l := (l : ℕ)) (by omega) hk
    f (f ≫ (braidingIso _ _ hX hX).hom) rfl
  have h1 : braidingMatrix (weylModule (s ^ 2) k) (weylModule (s ^ 2) k) * f.1 =
      channelScalar s k (k - l) • f.1 := congrArg Subtype.val h
  have h2 : ((s ^ k ^ 2 : Kˣ) : K) * channelScalar s k (k - l) = (eigenvalue (s ^ 2) k l : Kˣ) := by
    rw [channelScalar, mul_left_comm, ← Units.val_mul, ← zpow_natCast s, ← zpow_add, eigenvalue,
      Units.val_mul, ← zpow_natCast s 2, ← zpow_mul]
    congr 1
    · rw [show k + (l : ℕ) = k - l + 2 * l by omega, pow_add, pow_mul]
      simp
    · congr 2
      push_cast [Nat.cast_sub (by omega : (l : ℕ) ≤ k)]
      ring
  rw [h1, smul_smul, h2]

/-- The sum of the contents of a row: twice it is a quadratic polynomial in the length. -/
private theorem two_mul_sum (n : ℕ) (c : ℤ) :
    2 * ∑ j ∈ Finset.range n, ((j : ℤ) - c) = n * (n - 1 - 2 * c) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- The square of an eigenvalue is the twist of the summand divided by the twists of the two
bundles, where the twist of a Young diagram is the power of `q ^ 2` with the sum of the contents of
its cells as exponent. -/
theorem eigenvalue_sq {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) (l : Fin (k + 1)) :
    eigenvalue q k l ^ 2 * (q ^ (2 * ∑ j ∈ Finset.range k, ((j : ℤ) - 0))) ^ 2 =
      q ^ (2 * ∑ j ∈ Finset.range (k + l), ((j : ℤ) - 0) +
        2 * ∑ j ∈ Finset.range (k - l), ((j : ℤ) - 1)) := by
  have hl := l.isLt
  rw [two_mul_sum, two_mul_sum, two_mul_sum, eigenvalue, mul_pow, ← pow_mul, mul_comm _ 2, pow_mul,
    neg_one_sq, one_pow, one_mul, ← mul_pow, ← zpow_add, ← zpow_natCast, ← zpow_mul]
  congr 1
  push_cast [Nat.cast_sub (by omega : (l : ℕ) ≤ k)]
  ring

/-- The closure of a crossing of two bundles is a bundle with a curl: the eigenvalues weighted by
the quantum dimensions `[2 l + 1]` of the summands add up to the twist `q ^ (k (k + 1))` times the
quantum dimension `[k + 1]`. -/
theorem sum_eigenvalue_mul {R : Type*} [CommRing R] (q : Rˣ) (k : ℕ) :
    ∑ l : Fin (k + 1), (eigenvalue q k l : R) * qInt q (2 * (l : ℤ) + 1) =
      ((q ^ ((k : ℤ) * (k + 1)) : Rˣ) : R) * qInt q ((k : ℤ) + 1) := by
  have key : ∀ n : ℕ, ∑ l ∈ Finset.range (n + 1),
      (-1 : R) ^ l * ((q ^ ((l : ℤ) * (l + 1)) : Rˣ) : R) * qInt q (2 * (l : ℤ) + 1) =
        (-1) ^ n * ((q ^ ((n : ℤ) * (n + 2)) : Rˣ) : R) * qInt q ((n : ℤ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      have h := qInt_add q ((n : ℤ) + 2) ((n : ℤ) + 1)
      have e1 : ((q ^ (((n : ℤ) + 1) * (n + 2)) : Rˣ) : R) * ((q ^ ((n : ℤ) + 1) : Rˣ) : R) =
          ((q ^ (((n : ℤ) + 1) * (n + 3)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
      have e2 : ((q ^ (((n : ℤ) + 1) * (n + 2)) : Rˣ) : R) * ((q ^ (-((n : ℤ) + 2)) : Rˣ) : R) =
          ((q ^ ((n : ℤ) * (n + 2)) : Rˣ) : R) := by
        rw [← Units.val_mul, ← zpow_add]
        congr 2
        ring
      rw [show ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 1) = ((n : ℤ) + 1) * (n + 2) by push_cast; ring,
        show 2 * ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 + (n + 1) by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) * ((n + 1 : ℕ) + 2) = ((n : ℤ) + 1) * (n + 3) by push_cast; ring,
        show ((n + 1 : ℕ) : ℤ) + 1 = (n : ℤ) + 2 by push_cast; ring, h, ← e1, ← e2]
      ring
  have h1 : ∀ l : Fin (k + 1), (eigenvalue q k l : R) * qInt q (2 * (l : ℤ) + 1) =
      (-1) ^ k * ((q ^ (-(k : ℤ)) : Rˣ) : R) * ((-1 : R) ^ (l : ℕ) *
        ((q ^ ((l : ℤ) * (l + 1)) : Rˣ) : R) * qInt q (2 * (l : ℤ) + 1)) := fun l => by
    rw [eigenvalue, sub_eq_add_neg, zpow_add, pow_add]
    push_cast
    ring
  rw [Finset.sum_congr rfl fun l _ => h1 l, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun l : ℕ => (-1 : R) ^ l * ((q ^ ((l : ℤ) * (l + 1)) : Rˣ) : R) *
      qInt q (2 * (l : ℤ) + 1)), key,
    show (k : ℤ) * (k + 1) = -k + k * (k + 2) by ring, zpow_add]
  have h2 : (-1 : R) ^ k * (-1) ^ k = 1 := by rw [← mul_pow]; simp
  push_cast
  linear_combination ((q ^ (-(k : ℤ)) : Rˣ) : R) * ((q ^ ((k : ℤ) * (k + 2)) : Rˣ) : R) *
    qInt q ((k : ℤ) + 1) * h2

/-- At `q = 1` the braid is the exchange of the factors: it is `1` on the summands of the symmetric
square and `-1` on those of the exterior square. -/
theorem eigenvalue_of_one (R : Type*) [CommRing R] (k : ℕ) (l : Fin (k + 1)) :
    eigenvalue (1 : Rˣ) k l = if Even (k - l : ℕ) then 1 else -1 := by
  have hl := l.isLt
  rw [eigenvalue, one_zpow, mul_one, show k + (l : ℕ) = k - l + 2 * l by omega, pow_add, pow_mul]
  split_ifs with h
  · simp [h.neg_one_pow]
  · simp [(Nat.not_even_iff_odd.1 h).neg_one_pow]

end Published2.FusedBraid.Sanity
