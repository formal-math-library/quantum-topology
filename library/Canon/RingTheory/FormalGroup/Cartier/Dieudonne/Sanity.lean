import Canon.RingTheory.FormalGroup.Cartier.Dieudonne
import Mathlib.RingTheory.WittVector.Truncated

noncomputable section

open MvPowerSeries
open scoped MvFormalGroup

namespace LocalizedDieudonneRing

variable (p : ℕ) [Fact p.Prime] (κ : Type*) [CommRing κ] [CharP κ p] [PerfectRing κ p]

/-- The multiplication rule `xV = Vσ(x)` of `D_V(κ)`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
theorem ι_mul_V (c : WittVector p κ) :
    ι p κ c * (V p κ : LocalizedDieudonneRing p κ) = V p κ * ι p κ (WittVector.frobenius c) := by
  have h := congrArg (ofDieudonneRing p κ) (DieudonneRing.ι_mul_V (p := p) (κ := κ) c)
  simpa only [map_mul, ofDieudonneRing, DieudonneRing.lift_ι_apply,
    DieudonneRing.lift_V_apply] using h

/-- `D(κ) → D_V(κ)` restricts to the identity of `W(κ)`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
theorem ofDieudonneRing_ι (c : WittVector p κ) :
    ofDieudonneRing p κ (DieudonneRing.ι c) = ι p κ c := by
  simp only [ofDieudonneRing, DieudonneRing.lift_ι_apply]

/-- `D(κ) → D_V(κ)` sends `F` to `V⁻¹p`, so `F · V = p` in `D_V(κ)`.
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
theorem ofDieudonneRing_F_mul_V :
    ofDieudonneRing p κ (DieudonneRing.F p κ) * (V p κ : LocalizedDieudonneRing p κ) = p := by
  simp only [ofDieudonneRing, DieudonneRing.lift_F_apply]
  rw [mul_assoc, (Nat.cast_commute p _).eq, ← mul_assoc, Units.inv_mul, one_mul]

/-- `W(κ) → D_V(κ)` is injective (`D_V(κ)` is not degenerate).
See more: hazewinkel-formal-groups, (28.3.6) The 'localized' Dieudonné ring D_V(k), p. 193.
Catalogue: ht-def-dieudonn-ring-localized-at-v. -/
theorem ι_injective : Function.Injective (ι p κ) := fun a b h ↦ by
  have := congrArg (fun x : LocalizedDieudonneRing p κ ↦ (x.1.coeff 0) 1) h
  simpa [ι] using this

end LocalizedDieudonneRing

namespace WittVector

variable (p : ℕ) [Fact p.Prime]

/-- `W_p(X; Y) = X + Y`: the one-dimensional Witt vector formal group law is additive.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
theorem formalGroupLaw_one (A : Type*) [CommRing A] :
    formalGroupLaw p 1 A 0 = X (0, 0) + X (1, 0) := by
  simp [formalGroupLaw, truncatedWittAdd, wittAdd_zero]

/-- The components of `W_{p^n}` evaluated at two truncated Witt vectors give their sum in Mathlib's
`TruncatedWittVector p n R`.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
theorem aeval_truncatedWittAdd {R : Type*} [CommRing R] {n : ℕ}
    (x y : TruncatedWittVector p n R) (i : Fin n) :
    MvPolynomial.aeval (fun v : Fin 2 × Fin n ↦ (![x, y] v.1).coeff v.2) (truncatedWittAdd p n i) =
      (x + y).coeff i := by
  change _ = (truncateFun n (x.out + y.out)).coeff i
  rw [coeff_truncateFun, add_coeff, peval, truncatedWittAdd,
    MvPolynomial.aeval_eq_bind₁, MvPolynomial.aeval_bind₁]
  refine congrArg (fun f ↦ MvPolynomial.aeval f (wittAdd p i)) (funext fun v ↦ ?_)
  obtain ⟨c, j⟩ := v
  by_cases hj : j < n
  · rw [dif_pos hj, MvPolynomial.aeval_X]
    fin_cases c <;> simp [← TruncatedWittVector.coeff_out _ ⟨j, hj⟩]
  · rw [dif_neg hj, map_zero]
    fin_cases c <;> simp [TruncatedWittVector.out, hj]

/-- Over `ℤ`, the components of `W_{p^n}` are the polynomials `S_i` themselves.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
theorem formalGroupLaw_int (n : ℕ) (i : Fin n) :
    formalGroupLaw p n ℤ i = ↑(truncatedWittAdd p n i) := by
  simp [formalGroupLaw, MvPolynomial.map_id]

/-- `S_0 = X_0 + Y_0` in `W_{p²}`.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
theorem truncatedWittAdd_two_zero :
    truncatedWittAdd p 2 0 = MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0) := by
  simp [truncatedWittAdd, wittAdd_zero]

/-- The ghost identity `S_0^p + pS_1 = (X_0^p + pX_1) + (Y_0^p + pY_1)` of `W_{p²}`.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
theorem C_mul_truncatedWittAdd_two_one :
    MvPolynomial.C (p : ℤ) * truncatedWittAdd p 2 1 +
        (MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0)) ^ p =
      MvPolynomial.C (p : ℤ) * MvPolynomial.X (0, 1) + MvPolynomial.X (0, 0) ^ p +
        (MvPolynomial.C (p : ℤ) * MvPolynomial.X (1, 1) + MvPolynomial.X (1, 0) ^ p) := by
  have h := congrArg (MvPolynomial.aeval fun x : Fin 2 × ℕ ↦
    if h : x.2 < 2 then (MvPolynomial.X (x.1, ⟨x.2, h⟩) : MvPolynomial (Fin 2 × Fin 2) ℤ) else 0)
    (wittStructureInt_prop p (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) 1)
  rw [← truncatedWittAdd_two_zero p]
  simpa [truncatedWittAdd, wittPolynomial_one, wittAdd] using h

/-- `W_{p^n}(a, b) = a + b` for truncated Witt vectors `a, b` over a polynomial ring over `ℤ`,
their components read as power series.
See more: hazewinkel-formal-groups, (28.5.3) Construction of some formal group laws, p. 198.
Catalogue: ht-con-witt-vector-formal-group-law. -/
theorem subst₂_formalGroupLaw {τ : Type*} {n : ℕ}
    (a b : TruncatedWittVector p n (MvPolynomial τ ℤ)) :
    MvFormalGroup.subst₂ (formalGroupLaw p n ℤ)
      (fun j ↦ ((a.coeff j : MvPolynomial τ ℤ) : MvPowerSeries τ ℤ))
      (fun j ↦ ((b.coeff j : MvPolynomial τ ℤ) : MvPowerSeries τ ℤ)) =
      fun i ↦ ↑((a + b).coeff i) := by
  have hcoe (g : Fin 2 × Fin n → MvPolynomial τ ℤ) (P : MvPolynomial (Fin 2 × Fin n) ℤ) :
      MvPolynomial.aeval (fun s ↦ (g s : MvPowerSeries τ ℤ)) P = ↑(MvPolynomial.aeval g P) := by
    induction P using MvPolynomial.induction_on with
    | C c =>
      rw [MvPolynomial.aeval_C, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.coe_C]
      rfl
    | add P Q hP hQ => simp [hP, hQ]
    | mul_X P s hP => simp [hP]
  funext i
  rw [MvFormalGroup.subst₂, formalGroupLaw_int, subst_coe, ← aeval_truncatedWittAdd]
  refine Eq.trans ?_ (hcoe _ _)
  congr 2
  funext v
  obtain ⟨c, j⟩ := v
  fin_cases c <;> rfl

end WittVector

namespace MvFormalGroup

variable (p : ℕ)

/-- `G_{1,0}` is the `p`-typical `Ĝ_m`: its logarithm is `Σ_k p⁻ᵏ X^{p^k}`.
See more: hazewinkel-formal-groups, Remark (28.5.10), p. 198.
Catalogue: ht-not-manin-s-g-n-m-notation. -/
theorem maninLogCoeff_one_zero (k : ℕ) : maninLogCoeff p 1 0 k = ((p : ℚ)⁻¹ ^ k) • 1 := by
  have hN : maninShift 1 = 0 := by ext a b; fin_cases a; fin_cases b; simp [maninShift]
  have hE : maninCorner 1 = 1 := by ext a b; fin_cases a; fin_cases b; simp [maninCorner]
  induction k with
  | zero => simp [maninLogCoeff]
  | succ k ih => rw [maninLogCoeff]; simp [hN, hE, ih, pow_succ', smul_smul]

/-- `G_{1,1}` (height `2`): the logarithm is `X + p⁻¹X^{p²} + ⋯`, i.e. `a_1 = 0` and `a_2 = p⁻¹`.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
theorem maninLogCoeff_one_one : maninLogCoeff p 1 1 1 = 0 ∧
    maninLogCoeff p 1 1 2 = (p : ℚ)⁻¹ • 1 := by
  have hN : maninShift 1 = 0 := by ext a b; fin_cases a; fin_cases b; simp [maninShift]
  have hE : maninCorner 1 = 1 := by ext a b; fin_cases a; fin_cases b; simp [maninCorner]
  have h1 : maninLogCoeff p 1 1 1 = 0 := by rw [maninLogCoeff]; simp [hN]
  refine ⟨h1, ?_⟩
  rw [maninLogCoeff, h1]
  simp [hN, hE, maninLogCoeff]

/-- The logarithm of `G_{1,1}` has coefficient `p⁻¹` at `X^{p²}`.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
theorem coeff_maninLog_one_one [hp : Fact p.Prime] :
    coeff (Finsupp.single 0 (p ^ 2)) (maninLog p 1 1 0) = (p : ℚ)⁻¹ := by
  show (∑ j : Fin 1, if Finsupp.single 0 (p ^ 2) = Finsupp.single j (p ^ Nat.log p
    (Finsupp.single 0 (p ^ 2) j)) then maninLogCoeff p 1 1 (Nat.log p
      (Finsupp.single 0 (p ^ 2) j)) 0 j else (0 : ℚ)) = _
  rw [Fin.sum_univ_one]
  simp [Nat.log_pow hp.out.one_lt, (maninLogCoeff_one_one p).2]

/-- `G_{2,∞} = W_{p²}`: the second component of its logarithm is `X_1 + p⁻¹X_0^p`, with coefficient
`p⁻¹` at `X_0^p` (the Witt orientation).
See more: hazewinkel-formal-groups, Remark (28.5.10), p. 198.
Catalogue: ht-not-manin-s-g-n-m-notation. -/
theorem coeff_maninLog_two_top [hp : Fact p.Prime] :
    coeff (Finsupp.single 0 p) (maninLog p 2 ⊤ 1) = (p : ℚ)⁻¹ := by
  show (∑ j : Fin 2, if Finsupp.single 0 p = Finsupp.single j (p ^ Nat.log p
    (Finsupp.single 0 p j)) then maninLogCoeff p 2 ⊤ (Nat.log p
      (Finsupp.single 0 p j)) 1 j else (0 : ℚ)) = _
  rw [Fin.sum_univ_two]
  have ha : maninLogCoeff p 2 ⊤ 1 = (p : ℚ)⁻¹ • maninShift 2 := by
    rw [maninLogCoeff]; simp [maninLogCoeff]
  have h1 : Nat.log p p = 1 := by simpa using Nat.log_pow hp.out.one_lt 1
  have hne : Finsupp.single (0 : Fin 2) p ≠ Finsupp.single 1 1 := by
    intro h
    have := congrArg (· 0) h
    simp at this
    exact hp.out.ne_zero this
  simp [h1, hne, ha, maninShift]

/-- `G_{1,∞}` is `Ĝ_a`: the additive law `X + Y` satisfies the defining identity of `G_{1,∞}`.
See more: hazewinkel-formal-groups, Remark (28.5.10), p. 198.
Catalogue: ht-not-manin-s-g-n-m-notation. -/
theorem nonempty_manin_one_top : Nonempty (𝒢[p] 1 ⊤) := by
  have hN : maninShift 1 = 0 := by ext a b; fin_cases a; fin_cases b; simp [maninShift]
  have hsucc (k : ℕ) : maninLogCoeff p 1 ⊤ (k + 1) = 0 := by rw [maninLogCoeff]; simp [hN]
  have hlog : maninLog p 1 ⊤ 0 = X 0 := by
    ext e
    rw [coeff_X]
    show (∑ j : Fin 1, if e = Finsupp.single j (p ^ Nat.log p (e j)) then
      maninLogCoeff p 1 ⊤ (Nat.log p (e j)) 0 j else (0 : ℚ)) = _
    rw [Fin.sum_univ_one]
    by_cases he : e = Finsupp.single 0 1
    · subst he
      simp [maninLogCoeff]
    · rw [if_neg he]
      split_ifs with h
      · by_cases hL : Nat.log p (e 0) = 0
        · rw [hL, pow_zero] at h
          exact absurd h he
        · obtain ⟨L, hL'⟩ : ∃ L, Nat.log p (e 0) = L + 1 :=
            ⟨_, (Nat.succ_pred_eq_of_ne_zero hL).symm⟩
          rw [hL', hsucc]
          rfl
      · rfl
  refine ⟨{ MvFormalGroup.additive ℤ 1 with log_add := fun i ↦ ?_ }⟩
  obtain rfl : i = 0 := Subsingleton.elim _ _
  rw [hlog, ← MvPolynomial.coe_X]
  simp only [MvPowerSeries.subst_coe, MvPolynomial.aeval_X, MvFormalGroup.additive, map_add,
    MvPowerSeries.map_X]

/-- The logarithm coefficients of `G_{2,∞}`: `a_0 = 1`, `a_1 = p⁻¹N` and `a_k = 0` for `k ≥ 2`.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
theorem maninLogCoeff_two_top (k : ℕ) (i j : Fin 2) :
    maninLogCoeff p 2 ⊤ k i j =
      if k = 0 then (if i = j then 1 else 0)
      else if k = 1 ∧ i = 1 ∧ j = 0 then (p : ℚ)⁻¹ else 0 := by
  have h1 : maninLogCoeff p 2 ⊤ 1 = (p : ℚ)⁻¹ • maninShift 2 := by
    rw [maninLogCoeff]; simp [maninLogCoeff]
  have hNN : maninShift 2 * maninShift 2 = 0 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [maninShift, Matrix.mul_apply, Fin.sum_univ_two]
  rcases k with _ | _ | k
  · fin_cases i <;> fin_cases j <;> simp [maninLogCoeff]
  · rw [h1]; fin_cases i <;> fin_cases j <;> simp [maninShift]
  · have h2 : maninLogCoeff p 2 ⊤ (k + 2) = 0 := by
      rw [maninLogCoeff, maninLogCoeff]
      simp [← mul_assoc, hNN]
    simp [h2]

/-- The logarithm of `G_{2,∞} = W_{p²}`: `f_0 = X_0` and `f_1 = X_1 + p⁻¹X_0^p`.
See more: hazewinkel-formal-groups, (28.5.3)-(28.5.7), construction of G_{n,m}(X,Y), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
theorem maninLog_two_top [hp : Fact p.Prime] :
    maninLog p 2 ⊤ 0 = ↑(MvPolynomial.X 0 : MvPolynomial (Fin 2) ℚ) ∧
      maninLog p 2 ⊤ 1 = ↑(MvPolynomial.X 1 + MvPolynomial.C (p : ℚ)⁻¹ * MvPolynomial.X 0 ^ p :
        MvPolynomial (Fin 2) ℚ) := by
  have hterm (j : Fin 2) (e : Fin 2 →₀ ℕ) (g : ℕ → ℚ) (hg : ∀ k, 2 ≤ k → g k = 0) :
      (if e = Finsupp.single j (p ^ Nat.log p (e j)) then g (Nat.log p (e j)) else 0) =
        (if e = Finsupp.single j 1 then g 0 else 0) +
          (if e = Finsupp.single j p then g 1 else 0) := by
    have hne : Finsupp.single j 1 ≠ Finsupp.single j p := fun h ↦
      hp.out.one_lt.ne (Finsupp.single_injective j h)
    by_cases h1 : e = Finsupp.single j 1
    · subst h1; simp [hne]
    by_cases h2 : e = Finsupp.single j p
    · have hlog : Nat.log p p = 1 := by simpa using Nat.log_pow hp.out.one_lt 1
      subst h2; simp [hlog, hne.symm]
    rw [if_neg h1, if_neg h2, add_zero]
    split_ifs with h
    · refine hg _ ?_
      by_contra hlt
      interval_cases hL : Nat.log p (e j)
      · exact h1 (by simpa using h)
      · exact h2 (by simpa using h)
    · rfl
  have hg (i j : Fin 2) (k : ℕ) (hk : 2 ≤ k) : maninLogCoeff p 2 ⊤ k i j = 0 := by
    rw [maninLogCoeff_two_top, if_neg (by omega), if_neg (by omega)]
  have hsum (i : Fin 2) (e : Fin 2 →₀ ℕ) : coeff e (maninLog p 2 ⊤ i) =
      ∑ j : Fin 2, ((if e = Finsupp.single j 1 then maninLogCoeff p 2 ⊤ 0 i j else 0) +
        (if e = Finsupp.single j p then maninLogCoeff p 2 ⊤ 1 i j else 0)) :=
    (Finset.sum_congr rfl fun j _ ↦ hterm j e (maninLogCoeff p 2 ⊤ · i j) (hg i j) :
      (∑ j : Fin 2, if e = Finsupp.single j (p ^ Nat.log p (e j)) then
        maninLogCoeff p 2 ⊤ (Nat.log p (e j)) i j else 0) = _)
  constructor <;> ext e <;> rw [MvPolynomial.coeff_coe, hsum, Fin.sum_univ_two]
  · simp [maninLogCoeff_two_top, MvPolynomial.coeff_X, eq_comm]
  · simp [maninLogCoeff_two_top, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul,
      MvPolynomial.coeff_X_pow, eq_comm, add_comm]

/-- `G_{2,∞} = W_{p²}`: the Witt vector law `W_{p²}` (components `S_0`, `S_1`) satisfies the
defining identity of `𝒢[p] 2 ∞`, whose logarithm `f = (X_0, X_1 + p⁻¹X_0^p)` is not the identity.
See more: hazewinkel-formal-groups, Remark (28.5.10), p. 198.
Catalogue: ht-con-construction-of-the-formal-group-law-g-n-m-x-y-and-its-dieud. -/
def maninWittTwo [hp : Fact p.Prime] : 𝒢[p] 2 ⊤ :=
  have h0 : WittVector.formalGroupLaw p 2 ℤ 0 = X (0, 0) + X (1, 0) := by
    rw [WittVector.formalGroupLaw_int, WittVector.truncatedWittAdd_two_zero]; simp
  { toFun := WittVector.formalGroupLaw p 2 ℤ
    truncTotal_two := fun i ↦ by
      fin_cases i
      · exact congrArg _ h0
      · ext d
        have hg := congrArg (MvPolynomial.coeff d) (WittVector.C_mul_truncatedWittAdd_two_one p)
        rw [coeff_truncTotal_eq_ite, coeff_truncTotal_eq_ite]
        split_ifs with hd
        · have hp2 := hp.out.two_le
          have hX (c : Fin 2) : (MvPolynomial.X (c, (0 : Fin 2)) ^ p :
              MvPolynomial (Fin 2 × Fin 2) ℤ).coeff d = 0 :=
            ((MvPolynomial.isHomogeneous_X ℤ _).pow p).coeff_eq_zero (by omega)
          have hS : ((MvPolynomial.X (0, 0) + MvPolynomial.X (1, 0)) ^ p :
              MvPolynomial (Fin 2 × Fin 2) ℤ).coeff d = 0 :=
            (((MvPolynomial.isHomogeneous_X ℤ _).add (MvPolynomial.isHomogeneous_X ℤ _)).pow
              p).coeff_eq_zero (by omega)
          simp only [MvPolynomial.coeff_add, MvPolynomial.coeff_C_mul, hX, hS, add_zero] at hg
          rw [WittVector.formalGroupLaw_int, MvPolynomial.coeff_coe, ← MvPolynomial.coe_X,
            ← MvPolynomial.coe_X, ← MvPolynomial.coe_add, MvPolynomial.coeff_coe,
            MvPolynomial.coeff_add]
          have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
          exact mul_left_cancel₀ hp0 (by simpa [mul_add] using hg)
        · rfl
    assoc := by
      let x : TruncatedWittVector p 2 (MvPolynomial (Fin 3 × Fin 2) ℤ) :=
        TruncatedWittVector.mk p fun j ↦ MvPolynomial.X (0, j)
      let y : TruncatedWittVector p 2 (MvPolynomial (Fin 3 × Fin 2) ℤ) :=
        TruncatedWittVector.mk p fun j ↦ MvPolynomial.X (1, j)
      let z : TruncatedWittVector p 2 (MvPolynomial (Fin 3 × Fin 2) ℤ) :=
        TruncatedWittVector.mk p fun j ↦ MvPolynomial.X (2, j)
      have hx : (fun j ↦ (X (0, j) : MvPowerSeries (Fin 3 × Fin 2) ℤ)) =
          fun j ↦ ((x.coeff j : MvPolynomial _ ℤ) : MvPowerSeries _ ℤ) := by
        funext j; simp [x]
      have hy : (fun j ↦ (X (1, j) : MvPowerSeries (Fin 3 × Fin 2) ℤ)) =
          fun j ↦ ((y.coeff j : MvPolynomial _ ℤ) : MvPowerSeries _ ℤ) := by
        funext j; simp [y]
      have hz : (fun j ↦ (X (2, j) : MvPowerSeries (Fin 3 × Fin 2) ℤ)) =
          fun j ↦ ((z.coeff j : MvPolynomial _ ℤ) : MvPowerSeries _ ℤ) := by
        funext j; simp [z]
      rw [hx, hy, hz, WittVector.subst₂_formalGroupLaw, WittVector.subst₂_formalGroupLaw,
        WittVector.subst₂_formalGroupLaw, WittVector.subst₂_formalGroupLaw, add_assoc]
    log_add := fun i ↦ by
      obtain rfl | rfl : i = 0 ∨ i = 1 := by fin_cases i <;> simp
      · rw [(maninLog_two_top p).1, subst_coe, subst_coe, subst_coe]
        simp [h0]
      · rw [(maninLog_two_top p).2, subst_coe, subst_coe, subst_coe]
        have hg := congrArg (fun φ : MvPolynomial (Fin 2 × Fin 2) ℤ ↦
          MvPowerSeries.map (Int.castRingHom ℚ) (φ : MvPowerSeries (Fin 2 × Fin 2) ℤ))
          (WittVector.C_mul_truncatedWittAdd_two_one p)
        simp only [MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_pow,
          MvPolynomial.coe_X, MvPolynomial.coe_C, map_add, map_mul, map_pow, MvPowerSeries.map_X,
          MvPowerSeries.map_C, ← WittVector.formalGroupLaw_int] at hg
        simp [h0]
        have hc : algebraMap ℚ (MvPowerSeries (Fin 2 × Fin 2) ℚ) (p : ℚ)⁻¹ *
            C ((Int.castRingHom ℚ) p) = 1 := by
          rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply,
            ← map_mul]
          simp [hp.out.ne_zero]
        linear_combination algebraMap ℚ (MvPowerSeries (Fin 2 × Fin 2) ℚ) (p : ℚ)⁻¹ * hg -
          ((MvPowerSeries.map (Int.castRingHom ℚ)) (WittVector.formalGroupLaw p 2 ℤ 1) -
            X (0, 1) - X (1, 1)) * hc }

end MvFormalGroup
