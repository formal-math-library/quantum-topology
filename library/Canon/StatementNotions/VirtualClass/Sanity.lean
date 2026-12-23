/-
Tests for the virtual integrals over the stable maps to the resolved conifold.
-/
import Canon.AlgebraicGeometry.GromovWitten.ToricInvariant.Sanity
import Canon.Lemmas.StatementNotions.GromovWitten.ConifoldNumber
import Canon.Lemmas.StatementNotions.GromovWitten.MarkedPoints
import Canon.StatementNotions.VirtualClass

/-!
# Tests for the virtual integrals over the stable maps to the resolved conifold

* The weights that fix the volume form of the threefold give its equivariant invariants.
* Without marked points the class under the integral is the Euler class of the obstruction bundle
  `R¹π_* f^* (O(-1) ⊕ O(-1))` over that of the virtual normal bundle for the maps to the line.  For
  small genus and degree its integral is the same for all weights.  In degree one it is given by the
  formula of Faber and Pandharipande.
* The string, the divisor and the dilaton equation, marked points on a line, and constant maps.
-/

noncomputable section

open Finset GromovWitten MvPolynomial FurtherNotions
open GromovWitten.ToricInvariantSanity (endFactor lineSum)

namespace StatementNotions.GromovWitten.VirtualClassSanity

/-! ### The class under the integral -/

/-- **A contracted curve** gives the inverse of the Euler class of the virtual normal bundle for the
maps to the line, times the Euler classes of its parts in the two bundles `R¹π_* f^* O(-1)`. -/
theorem vertexClass_eq (g : ℕ) (t a b : ℂ) (z : List ℂ) :
    FixedLocus.vertexClass g ![t, a, b] z [] = FixedLocus.vertexClass g ![t] z [] *
      (FixedLocus.mapClass g ![a] z [] * FixedLocus.mapClass g ![b] z []) := by
  simp only [FixedLocus.vertexClass, FixedLocus.mapClass, Fin.prod_univ_three, Fin.prod_univ_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zpow, map_mul]
  ring

/-- **A cover** `z ↦ z ^ d` of the line gives the same, and the torus acts on `H¹(f^* O(-1))` with
the weights `a + j t / d` for `0 < j < d`. -/
theorem coverClass_eq (t a b : ℂ) {d : ℕ} (hd : 0 < d) :
    coverClass t ![t, a, b] ![2, -1, -1] d = coverClass t ![t] ![2] d *
      ((∏ j ∈ Ico 1 d, (a + j * t / d)) * ∏ j ∈ Ico 1 d, (b + j * t / d)) := by
  have h (a : ℂ) : coverClass t ![a] ![-1] d = ∏ j ∈ Ico 1 d, (a + j * t / d) := by
    classical
    rw [← EdgeWeights.det_tautological, coverClass, Fin.prod_univ_one, Matrix.cons_val_zero,
      Matrix.cons_val_zero, neg_one_mul, EdgeWeights.movingDet_globalAction,
      Icc_eq_empty (by omega), filter_empty, prod_empty, div_one]
  rw [← h, ← h, ← mul_assoc]
  simp only [coverClass, Fin.prod_univ_three, Fin.prod_univ_one]
  rfl

/-! ### Values -/

/-- **The integral is a polynomial** in the weights `a` and `b`, in units of `t`.  So the lifts with
a weight `0` on a fibre are no exception. -/
theorem exists_integral_eq_aeval (g : ℕ) {d : ℕ} (hd : 0 < d) :
    ∃ P : MvPolynomial (Fin 2) ℚ, ∀ {t : ℂ}, t ≠ 0 → ∀ a b : ℂ,
      virtualIntegral t g d a b = aeval ![a / t, b / t] P := by
  obtain ⟨P, hP⟩ := exists_aeval_eq_conifoldSum g d
  exact ⟨P, fun ht a b => (virtualIntegral_eq_conifoldSum ht g hd a b).trans (hP ℂ ht a b)⟩

/-- A property of the values for the tori that move the line holds for all tori. -/
theorem integral_induction {g d : ℕ} {P : ℂ → Prop}
    (h : ∀ t : ℂ, t ≠ 0 → ∀ a b, P (virtualIntegral t g d a b)) (t a b : ℂ) :
    P (virtualIntegral t g d a b) := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [virtualIntegral_zero]
    exact h 1 one_ne_zero 0 (-1)
  · exact h t ht a b

/-- **The maps of degree one from a line are its isomorphisms**: up to isomorphism there is one, so
the moduli space is a point, and the pull back of `O(-1)` has no cohomology. -/
theorem integral_isomorphism (t a b : ℂ) : virtualIntegral t 0 1 a b = 1 :=
  integral_induction (P := (· = 1)) (fun _ ht a b => by
    rw [virtualIntegral_eq_conifoldSum ht 0 one_pos, conifoldSum_isomorphism ht]) t a b

/-- **In genus one the lines count `1 / 12`**, for any weights. -/
theorem integral_elliptic (t a b : ℂ) : virtualIntegral t 1 1 a b = 1 / 12 :=
  integral_induction (P := (· = 1 / 12)) (fun _ ht a b => by
    rw [virtualIntegral_eq_conifoldSum ht 1 one_pos, conifoldSum_elliptic ht]) t a b

/-- **The double covers of a line by lines count `1 / 8`**, for any weights. -/
theorem integral_doubleCovers (t a b : ℂ) : virtualIntegral t 0 2 a b = 1 / 8 :=
  integral_induction (P := (· = 1 / 8)) (fun _ ht a b => by
    rw [virtualIntegral_eq_conifoldSum ht 0 two_pos, conifoldSum_doubleCovers ht]) t a b

/-- **The integral has degree zero**: the rank `2g - 2 + 2d` of the obstruction bundle is the
dimension of the virtual class. -/
theorem integral_smul {c : ℂ} (hc : c ≠ 0) (t : ℂ) (g : ℕ) {d : ℕ} (hd : 0 < d) (a b : ℂ) :
    virtualIntegral (c * t) g d (c * a) (c * b) = virtualIntegral t g d a b := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [mul_zero, virtualIntegral_zero, virtualIntegral_zero]
  rw [virtualIntegral_eq_conifoldSum ht g hd,
    virtualIntegral_eq_conifoldSum (mul_ne_zero hc ht) g hd]
  exact finsum_congr fun Γ => conifoldTerm_smul hc a b Γ.1

/-- **The two fixed points may be exchanged.** -/
theorem integral_exchange (t : ℂ) (g : ℕ) {d : ℕ} (hd : 0 < d) (a b : ℂ) :
    virtualIntegral (-t) g d (a + t) (b + t) = virtualIntegral t g d a b := by
  obtain rfl | ht := eq_or_ne t 0
  · rw [neg_zero, add_zero, add_zero]
  rw [virtualIntegral_eq_conifoldSum ht g hd,
    virtualIntegral_eq_conifoldSum (neg_ne_zero.2 ht) g hd, conifoldSum_exchange]

/-- **The formula of Faber and Pandharipande** for the covers of a line, where the torus fixes the
volume form.  The hypothesis `H` is proved in `GromovWitten.hasHodgeNumbers`. -/
theorem integral_covers {g : ℕ} (H : HasHodgeNumbers g) (hg : 0 < g) {d : ℕ} (hd : 0 < d)
    {t a b : ℂ} (h : t + a + b = 0) :
    virtualIntegral t g d a b =
      |bernoulli (2 * g)| * (d : ℂ) ^ (2 * (g : ℤ) - 3) / (2 * g * (2 * g - 2).factorial) := by
  rw [virtualIntegral_eq_conifoldNumber H hd h, GopakumarVafa.conifoldNumber_of_pos hg.ne']
  push_cast
  rfl

/-- **The formula of Aspinwall and Morrison** for the covers of a line by lines, where the torus
fixes the volume form. -/
theorem integral_genus_zero {t a b : ℂ} (h : t + a + b = 0) {d : ℕ} (hd : 0 < d) :
    virtualIntegral t 0 d a b = 1 / (d : ℂ) ^ 3 := by
  rw [virtualIntegral_eq_conifoldNumber (hasHodgeNumbers_one.mono zero_le_one) hd h,
    GopakumarVafa.conifoldNumber_zero]
  simp

/-- In genus one the covers of degree `d` count `1 / (12 d)`. -/
theorem integral_genus_one {t a b : ℂ} (h : t + a + b = 0) {d : ℕ} (hd : 0 < d) :
    virtualIntegral t 1 d a b = 1 / (12 * (d : ℂ)) := by
  rw [integral_covers hasHodgeNumbers_one one_pos hd h]
  norm_num [bernoulli_two]
  ring

/-! ### Maps of degree one -/

/-- The class `H(k) = ∑ k^i λ_(g-i)` of a curve of genus `g`. -/
def hodgeClass (g : ℕ) (k : ℂ) : MvPolynomial ℕ ℂ :=
  ∑ i ∈ range (g + 1), C (k ^ i) * X (g - i)

/-- The class `Λ^∨(w)` in terms of `H(-w)`. -/
theorem dualHodgePolynomial_eq (g : ℕ) (w : ℂ) :
    dualHodgePolynomial g w = C ((-1) ^ g) * hodgeClass g (-w) := by
  rw [dualHodgePolynomial, hodgeClass, ← sum_range_reflect, mul_sum]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (mem_range_succ_iff.1 hi)
  rw [show i + j + 1 - 1 - i = j by omega, show i + j - j = i by omega, ← mul_assoc, ← C_mul,
    show i + j - i = j by omega, neg_pow w, ← mul_assoc, ← pow_add,
    show i + j + i = j + 2 * i by ring, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]

/-- The integral `∫ H(-1) H(x) H(y) / (1 - ψ)` over `M̄_(g,1)`; here `M̄_(0,1)` is a point. -/
def tripleIntegral (g : ℕ) (x y : ℂ) : ℂ :=
  if g = 0 then 1 else ∑ k ∈ range (3 * g + 2),
    hodgeIntegral g {k} (hodgeClass g (-1) * hodgeClass g x * hodgeClass g y)

/-- The end of a line, in terms of `H`. -/
theorem vertex_end (g : ℕ) (a b : ℂ) :
    markedVertexContribution g ![1, a, b] (fun _ : Fin 1 => 1) 0 =
      (-1) ^ g * tripleIntegral g (-a) (-b) := by
  by_cases hg : g = 0
  · subst hg
    simp [vertex_zero_one, tripleIntegral]
  have h : ∏ i, dualHodgePolynomial g ((![1, a, b] : Fin 3 → ℂ) i) =
      C ((-1) ^ g) * (hodgeClass g (-1) * hodgeClass g (-a) * hodgeClass g (-b)) := by
    have hs : (C ((-1) ^ g) * C ((-1) ^ g) : MvPolynomial ℕ ℂ) = 1 := by
      rw [← C_mul, ← mul_pow, neg_one_mul, neg_neg, one_pow, C_1]
    simp only [Fin.prod_univ_three, dualHodgePolynomial_eq, Matrix.cons_val]
    linear_combination C ((-1) ^ g) * hodgeClass g (-1) * hodgeClass g (-a) * hodgeClass g (-b) * hs
  rw [vertex_eq_sum _ _ _ fun h => absurd h hg, tripleIntegral, if_neg hg, Nat.cast_one, sub_self,
    zpow_zero, one_mul, ← (Equiv.funUnique (Fin 1) _).symm.sum_comp, mul_sum,
    ← Fin.sum_univ_eq_sum_range (fun k => (-1) ^ g * hodgeIntegral g {k} _)]
  refine sum_congr rfl fun k _ => ?_
  rw [h, hodgeIntegral_C_mul, Fin.prod_univ_one, inv_one, one_pow, one_mul]
  rfl

/-- **The formula of Faber and Pandharipande** for the maps of degree one and the linearisations
`[a, a + 1]` and `[b, b + 1]` of the two copies of `O(-1)`. -/
theorem integral_degree_one (g : ℕ) (a b : ℂ) :
    virtualIntegral 1 g 1 a b = (-1) ^ g * ∑ q ∈ antidiagonal g,
      tripleIntegral q.1 (-a) (-b) * tripleIntegral q.2 (a + 1) (b + 1) := by
  rw [virtualIntegral_eq_conifoldSum one_ne_zero g one_pos, conifoldSum_degree_one, mul_sum,
    mul_sum]
  refine sum_congr rfl fun q hq => ?_
  have h := vertex_smul q.2 ![1, -(a + 1), -(b + 1)] (fun _ : Fin 1 => 1)
    (neg_ne_zero.2 (one_ne_zero' ℂ))
  rw [vertex_end, pow_one, neg_neg, neg_neg] at h
  rw [vertex_end, ← mem_antidiagonal.1 hq, pow_add]
  have h' : markedVertexContribution q.2 ![-1, a + 1, b + 1] (fun _ : Fin 1 => (-1 : ℂ)) 0 =
      -1 * ((-1) ^ q.2 * tripleIntegral q.2 (a + 1) (b + 1)) := by
    rw [← h]
    congr 1
    · funext i
      fin_cases i <;> simp
    · simp
  rw [h']
  ring

/-! ### Marked points -/

/-- The integral over the fixed maps with marked points, for the torus with these weights. -/
abbrev markedIntegral (t : ℂ) (g d : ℕ) (a b : ℂ) {n : ℕ} (k : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) : ℂ :=
  resolvedConifold.fixedIntegral ![a, b, a + b + t] g (conifoldClass d) k γ

section Marked

variable {t : ℂ} (ht : t ≠ 0) (a b : ℂ)
include ht

/-- **The dilaton equation** in every genus and degree. -/
theorem integral_dilaton (g : ℕ) {d : ℕ} (hd : 0 < d) {n : ℕ} (k : Fin n → ℕ)
    (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) :
    markedIntegral t g d a b (Fin.cons 1 k : Fin (n + 1) → ℕ) (Fin.cons 1 γ) =
      (2 * g - 2 + n) * markedIntegral t g d a b k γ :=
  fixedIntegral_one_cons a b ht g hd k γ

/-- **The string and the divisor equation** in every genus and degree: a marked point with a class
`D` and without its cotangent line class gives the integral of `D` over the curve, and the terms in
which it lies on another marked point. -/
theorem integral_divisor (g : ℕ) {d : ℕ} (hd : 0 < d) (D : Fin resolvedConifold.numTriangles → ℂ)
    {n : ℕ} (k : Fin n → ℕ) (γ : Fin n → Fin resolvedConifold.numTriangles → ℂ) :
    markedIntegral t g d a b (Fin.cons 0 k : Fin (n + 1) → ℕ) (Fin.cons D γ) =
      d * ((D ⟨0, Nat.two_pos⟩ - D ⟨1, Nat.one_lt_two⟩) / t) * markedIntegral t g d a b k γ +
        ∑ i, if k i = 0 then 0 else markedIntegral t g d a b
          (Function.update k i (k i - 1)) (Function.update γ i (D * γ i)) :=
  fixedIntegral_zero_cons a b ht g hd D k γ

/-- The class `H` of Fang–Zong, with the values `0` and `-t`, is that of a point of the line: on a
curve of degree `d` it gives `d`. -/
theorem integral_hyperplane (g : ℕ) {d : ℕ} (hd : 0 < d) :
    markedIntegral t g d a b ![0] ![Pi.single ⟨1, Nat.one_lt_two⟩ (-t)] =
      d * virtualIntegral t g d a b := by
  have h := integral_divisor ht a b g hd (Pi.single ⟨1, Nat.one_lt_two⟩ (-t)) ![] ![]
  rw [Pi.single_eq_same, Pi.single_eq_of_ne (by decide), zero_sub, neg_neg, div_self ht, mul_one,
    univ_eq_empty, sum_empty, add_zero] at h
  rw [virtualIntegral_eq_fixedIntegral ht]
  refine Eq.trans ?_ (h.trans ?_)
  · congr 1
  · congr 2 <;> exact Subsingleton.elim _ _

/-- **One marked point on a line**: a class is integrated over the line by Bott's formula, and the
cotangent line at an end has the opposite weight of the tangent line. -/
theorem integral_one_point (k : ℕ) (γ : Fin resolvedConifold.numTriangles → ℂ) :
    markedIntegral t 0 1 a b ![k] ![γ] =
      ((-t) ^ k * γ ⟨0, Nat.two_pos⟩ - t ^ k * γ ⟨1, Nat.one_lt_two⟩) / t := by
  rw [markedIntegral, ToricInvariantSanity.fixedIntegral_degree_one (by
    rw [torusWeight_resolvedConifold]; exact ht), torusWeight_resolvedConifold, lineSum,
    ← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bool).symm, Fintype.sum_bool]
  simp [endFactor, markedVertexContribution, vertexContribution]
  field_simp
  ring

/-- **Three marked points on a constant map** give the product of the classes, integrated over the
threefold by Bott's formula. -/
theorem integral_triple (γ : Fin 3 → Fin resolvedConifold.numTriangles → ℂ) :
    markedIntegral t 0 0 a b ![0, 0, 0] γ =
      (∏ j, γ j ⟨0, Nat.two_pos⟩) / (t * a * b) -
        (∏ j, γ j ⟨1, Nat.one_lt_two⟩) / (t * (a + t) * (b + t)) := by
  have h : (univ : Finset (Fin resolvedConifold.numTriangles)) =
      {⟨0, Nat.two_pos⟩, ⟨1, Nat.one_lt_two⟩} := rfl
  rw [markedIntegral, conifoldClass, zero_nsmul,
    ToricInvariantSanity.fixedIntegral_triple, torusWeight_resolvedConifold, h,
    sum_pair (by decide)]
  simp only [Fin.prod_univ_three, if_true, one_ne_zero, if_false, Matrix.cons_val]
  rw [show (a + t) * -t * (b + t) = -(t * (a + t) * (b + t)) by ring, div_neg, ← sub_eq_add_neg,
    show b * t * a = t * a * b by ring]

end Marked

/-- A cotangent line class vanishes on the rational curves with three marked points. -/
theorem integral_psi_three (t a b : ℂ) (γ : Fin 3 → Fin resolvedConifold.numTriangles → ℂ) :
    markedIntegral t 0 0 a b ![1, 0, 0] γ = 0 := by
  rw [markedIntegral, conifoldClass, zero_nsmul, ToricInvariantSanity.fixedIntegral_psi_three]

/-- **The equivariant Poincaré pairing** of Fang–Zong for the classes `φ_0` and `φ_1`, each of which
is `1` at one fixed point and `0` at the other. -/
theorem integral_pairing {p q v : ℂ} (h : (p + q) * v ≠ 0)
    (α β : Fin resolvedConifold.numTriangles) :
    markedIntegral (-((p + q) * v)) 0 0 (p * v) (q * v) ![0, 0, 0]
        ![Pi.single α 1, Pi.single β 1, 1] =
      if α = β then (-1) ^ (α.val + 1) / ((p + q) * p * q * v ^ 3) else 0 := by
  rw [integral_triple (neg_ne_zero.2 h), show p * v + -((p + q) * v) = -(q * v) by ring,
    show q * v + -((p + q) * v) = -(p * v) by ring]
  have h2 (σ : Fin resolvedConifold.numTriangles) :
      σ = ⟨0, Nat.two_pos⟩ ∨ σ = ⟨1, Nat.one_lt_two⟩ := by
    obtain ⟨_ | _ | _, hσ⟩ := σ
    exacts [.inl rfl, .inr rfl, absurd hσ (by simp [resolvedConifold])]
  have h0 : (⟨0, Nat.two_pos⟩ : Fin resolvedConifold.numTriangles) ≠ ⟨1, Nat.one_lt_two⟩ := by
    decide
  generalize p + q = r
  rcases h2 α with rfl | rfl <;> rcases h2 β with rfl | rfl <;>
    simp [Fin.prod_univ_three, h0, h0.symm] <;> ring

/-- **Constant maps of elliptic curves** with one marked point: `⟨τ₁(1)⟩` is the Euler number of the
threefold over `24`. -/
theorem integral_elliptic_constant {t a b : ℂ} (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0)
    (ha' : a + t ≠ 0) (hb' : b + t ≠ 0) : markedIntegral t 1 0 a b ![1] ![fun _ => 1] = 2 / 24 := by
  rw [markedIntegral, conifoldClass, zero_nsmul,
    (ToricInvariantSanity.fixedIntegral_elliptic _ (fun σ i => ?_) _).2, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div]
  · rfl
  · rw [torusWeight_resolvedConifold]
    beta_reduce
    split_ifs <;> fin_cases i <;> simp [ht, ha, hb, ha', hb']

/-- In degree `0` the value is the default `0`, if the torus acts with the weight `0` on one of the
summands at each of the two fixed points: the formula divides by `0` there. -/
theorem integral_constant_of_weight_zero (t : ℂ) (g : ℕ) : virtualIntegral t g 0 0 (-t) = 0 := by
  wlog ht : t ≠ 0 generalizing t
  · rw [not_not.1 ht, virtualIntegral_zero]
    exact this 1 one_ne_zero
  rw [virtualIntegral_eq_fixedIntegral ht, conifoldClass, zero_nsmul,
    ToricInvariantSanity.fixedIntegral_constant, torusWeight_resolvedConifold]
  refine sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_
  have h : ∏ i, (if σ.1 = 0 then ![-t, t, 0] else ![0 + t, -t, -t + t]) i = 0 := by
    split_ifs <;> simp [Fin.prod_univ_three]
  rw [univ_eq_empty, empty_val, Multiset.map_zero, vertex_eq_ite, h]
  simp

/-! ### The equivariant invariants of the resolved conifold -/

/-- **The torus of Fang–Zong** acts on the fibres of the two summands with the weights `P`, `-Q` and
`Q`, `-P` at the two fixed points, and with `-(P + Q)`, `P + Q` on the tangent lines of `ℙ¹`.  Their
invariants are the virtual integrals for these weights. -/
theorem integral_fangZong {p q v : ℂ} (h : (p + q) * v ≠ 0) (g d : ℕ) :
    (resolvedConifold.torusWeight ![p * v, q * v, 0] = fun σ => if σ.val = 0
      then ![q * v, -((p + q) * v), p * v] else ![-(q * v), (p + q) * v, -(p * v)]) ∧
    virtualIntegral (-((p + q) * v)) g d (p * v) (q * v) =
      resolvedConifold.fixedIntegral ![p * v, q * v, 0] g (conifoldClass d) (n := 0) (fun _ => 0)
        fun _ _ => 1 := by
  have h0 : p * v + q * v + -((p + q) * v) = 0 := by ring
  have hw := torusWeight_resolvedConifold (-((p + q) * v)) (p * v) (q * v)
  rw [h0, neg_neg, show p * v + -((p + q) * v) = -(q * v) by ring,
    show q * v + -((p + q) * v) = -(p * v) by ring] at hw
  exact ⟨hw, by rw [virtualIntegral_eq_fixedIntegral (neg_ne_zero.2 h), h0]⟩

/-- **The equivariant invariants of the resolved conifold** for the torus that fixes the volume
form: their values are the integrals over the fixed maps, the parameters being the weights of the
two summands. -/
theorem integral_eq_descendantInvariant (φ : EquivariantField →+* ℂ) (g d : ℕ) {n : ℕ}
    (k : Fin n → ℕ) (γ : Fin n → Fin resolvedConifold.numTriangles → EquivariantField) :
    markedIntegral (-φ (equivariantParameter 0) - φ (equivariantParameter 1)) g d
        (φ (equivariantParameter 0)) (φ (equivariantParameter 1)) k (fun j => φ ∘ γ j) =
      φ (resolvedConifold.descendantInvariant g (conifoldClass d) k γ) := by
  rw [ToricTriangulation.map_descendantInvariant, markedIntegral]
  congr 1
  funext i
  fin_cases i <;> simp

end StatementNotions.GromovWitten.VirtualClassSanity

end
