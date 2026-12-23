import Canon.RepresentationTheory.Smooth.SLTwo.UnramifiedPrincipalSeries
import Mathlib.NumberTheory.Padics.PadicNumbers

open MeasureTheory Matrix Matrix.SpecialLinearGroup
open scoped MatrixGroups

noncomputable section

namespace UnramifiedPrincipalSeriesSanity

/-- `p` as a unit of `ℚ_[p]`. -/
def pUnit (p : ℕ) [Fact p.Prime] : ℚ_[p]ˣ :=
  Units.mk0 (p : ℚ_[p]) (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)

theorem norm_pUnit (p : ℕ) [Fact p.Prime] : ‖((pUnit p : ℚ_[p]ˣ) : ℚ_[p])‖ = (p : ℝ)⁻¹ := by
  simp [pUnit, Padic.norm_p]

theorem one_lt_prime_real (p : ℕ) [Fact p.Prime] : (1 : ℝ) < p := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

/-- `|ℚ_[p]^×| = |p|^ℤ`. -/
theorem exists_norm_eq_norm_pUnit_zpow (p : ℕ) [Fact p.Prime] (x : ℚ_[p]ˣ) :
    ∃ n : ℤ, ‖(x : ℚ_[p])‖ = ‖((pUnit p : ℚ_[p]ˣ) : ℚ_[p])‖ ^ n :=
  ⟨(x : ℚ_[p]).valuation, by
    rw [Padic.norm_eq_zpow_neg_valuation x.ne_zero, norm_pUnit, _root_.inv_zpow, _root_.zpow_neg]⟩

variable {k : Type*} [NormedField k]

/-- `diag(a, a⁻¹)` as a matrix. Catches swapped diagonal entries.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem coe_diagUnits (a : kˣ) :
    ((diagUnits k a : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] :=
  rfl

/-- `diagUnits` is the monoid-hom form of Mathlib's `diag2`: `diagUnits k a = diag2 a`. Catches a
`diagUnits` disagreeing with Mathlib's `diag2`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem diagUnits_eq_diag2 (a : kˣ) : diagUnits k a = diag2 (a : k) a.ne_zero := by
  refine Subtype.ext ?_
  change !![(a : k), 0; 0, ((a⁻¹ : kˣ) : k)] = _
  rw [diag2_coe', Units.val_inv_eq_inv_val]

/-- `n(x) = (1 x; 0 1)` as a matrix. Catches the lower unipotent `(1 0; x 1)` in place of `n(x)`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem coe_upperUnipotentHom (x : k) :
    ((upperUnipotentHom k (.ofAdd x) : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = !![1, x; 0, 1] := rfl

/-- `w = (0 1; -1 0)` as a matrix. Catches a wrong Weyl representative, e.g. `1`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem coe_casselmanWeylElement :
    ((casselmanWeylElement k : SL(2, k)) : Matrix (Fin 2) (Fin 2) k) = !![0, 1; -1, 0] := rfl

/-- An element of `P` has diagonal entries `a`, `a⁻¹`. Catches a `P` not contained in the
upper-triangular matrices.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem borel_mul_diag {g : SL(2, k)} (hg : g ∈ borelSubgroup k) : g 0 0 * g 1 1 = 1 := by
  have h : g 1 0 = 0 := hg
  have := g.2; rw [det_fin_two, h, mul_zero, sub_zero] at this; exact this

/-- `diag(a, a⁻¹) ∈ P`. Catches a `P` not containing the torus `A`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem diagUnits_mem_borelSubgroup (a : kˣ) : diagUnits k a ∈ borelSubgroup k := by
  show (diagUnits k a) 1 0 = 0; simp [coe_diagUnits]

/-- `n(x) ∈ P`. Catches `N` dropped from `P = AN`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem upperUnipotentHom_mem_borelSubgroup (x : k) :
    upperUnipotentHom k (.ofAdd x) ∈ borelSubgroup k := by
  show (upperUnipotentHom k (.ofAdd x)) 1 0 = 0; simp [coe_upperUnipotentHom]

/-- The upper-right entry of `n(x)` is `x`. Catches `n(x)` not carrying `x` above the diagonal.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem upperUnipotentHom_apply_zero_one (x : k) : upperUnipotentHom k (.ofAdd x) 0 1 = x := by
  simp [coe_upperUnipotentHom]

/-- `w ∉ P`. Catches a Weyl element lying in `P`, e.g. `w = 1`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem casselmanWeylElement_not_mem_borelSubgroup : casselmanWeylElement k ∉ borelSubgroup k := by
  intro h; have h' : casselmanWeylElement k 1 0 = 0 := h; simp [coe_casselmanWeylElement] at h'

/-- Conjugation by `w` sends `diag(a, a⁻¹)` to `diag(a⁻¹, a)`. Catches a `w` that does not invert
the torus.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem casselmanWeylElement_conj_diagUnits (a : kˣ) :
    casselmanWeylElement k * diagUnits k a * (casselmanWeylElement k)⁻¹ = diagUnits k a⁻¹ := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [coe_casselmanWeylElement, coe_diagUnits, adjugate_fin_two, Matrix.mul_apply,
      Fin.sum_univ_two]

/-- Over `ℚ_[p]`, `diag(p, p⁻¹)` has lower-right entry `p⁻¹`. Catches swapped diagonal entries, seen
at `a = p` over `ℚ_[p]`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem diagUnits_pUnit_apply (p : ℕ) [Fact p.Prime] :
    diagUnits ℚ_[p] (pUnit p) 1 1 = (p : ℚ_[p])⁻¹ := by
  simp [coe_diagUnits, pUnit]

/-- `diag(p, p⁻¹) ∈ A^-` over `ℚ_[p]`. Catches `A^-` taken as the dominant chamber `|a| ≥ 1`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem diagUnits_mem_antidominantTorus (p : ℕ) [Fact p.Prime] :
    diagUnits ℚ_[p] (pUnit p) ∈ antidominantTorus ℚ_[p] :=
  ⟨pUnit p, by
    show ‖_‖ ≤ 1; rw [norm_pUnit]; exact inv_le_one_of_one_le₀ (one_lt_prime_real p).le, rfl⟩

/-- `diag(p⁻¹, p) ∉ A^-` over `ℚ_[p]`. Catches `A^-` as `|a| ≥ 1`, or all of `A`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem diagUnits_inv_not_mem_antidominantTorus (p : ℕ) [Fact p.Prime] :
    diagUnits ℚ_[p] (pUnit p)⁻¹ ∉ antidominantTorus ℚ_[p] := by
  rintro ⟨b, hb, he⟩
  have h0 := congrArg (fun g : SL(2, ℚ_[p]) => g 0 0) he
  have hb' : ‖(b : ℚ_[p])‖ ≤ 1 := hb
  have hbn : ‖(b : ℚ_[p])‖ = p := by
    simp [coe_diagUnits] at h0
    simp [h0, norm_pUnit]
  rw [hbn] at hb'; exact absurd hb' (not_le.2 (one_lt_prime_real p))

/-- `w ∈ K`. Catches a `K` that misses the Weyl element.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem casselmanWeylElement_mem_integralSubgroup [IsUltrametricDist k] :
    casselmanWeylElement k ∈ integralSubgroup k := by
  show ∀ i j, ‖casselmanWeylElement k i j‖ ≤ 1
  intro i j; fin_cases i <;> fin_cases j <;> simp [coe_casselmanWeylElement]

/-- `diag(p, p⁻¹) ∉ K` over `ℚ_[p]`. Catches integrality dropped from `K`.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem diagUnits_pUnit_not_mem_integralSubgroup (p : ℕ) [Fact p.Prime] :
    diagUnits ℚ_[p] (pUnit p) ∉ integralSubgroup ℚ_[p] := by
  intro h
  have h' : ‖diagUnits ℚ_[p] (pUnit p) 1 1‖ ≤ 1 := h 1 1
  rw [diagUnits_pUnit_apply, norm_inv, Padic.norm_p, inv_inv] at h'
  exact absurd h' (not_le.2 (one_lt_prime_real p))

/-- The bottom row `(c, d)` of `κ ∈ K = SL₂(O)` is primitive: `max(|c|, |d|) = 1`. Catches
integrality dropped from `K`: primitive bottom rows.
Catalogue: nt-con-standard-subgroups-of-sl2-k-for-the-unramified-principal-ser. -/
theorem integralSubgroup_max_norm [IsUltrametricDist k] {κ : SL(2, k)}
    (hκ : κ ∈ integralSubgroup k) :
    max ‖κ 1 0‖ ‖κ 1 1‖ = 1 := by
  have h : ∀ i j, ‖κ i j‖ ≤ 1 := hκ
  refine le_antisymm (max_le (h 1 0) (h 1 1)) ?_
  have hdet : κ 0 0 * κ 1 1 + -(κ 0 1 * κ 1 0) = 1 := by
    rw [← sub_eq_add_neg, ← det_fin_two]; exact κ.2
  calc (1 : ℝ) = ‖κ 0 0 * κ 1 1 + -(κ 0 1 * κ 1 0)‖ := by rw [hdet, norm_one]
    _ ≤ max ‖κ 0 0 * κ 1 1‖ ‖-(κ 0 1 * κ 1 0)‖ := IsUltrametricDist.norm_add_le_max _ _
    _ ≤ max ‖κ 1 0‖ ‖κ 1 1‖ := by
      rw [norm_neg, norm_mul, norm_mul, max_comm]
      exact max_le_max (mul_le_of_le_one_left (norm_nonneg _) (h 0 1))
        (mul_le_of_le_one_left (norm_nonneg _) (h 0 0))

/-- `w ∉ B`. Catches `B = K`, the condition `|c| < 1` dropped.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem casselmanWeylElement_not_mem_iwahoriSubgroup [IsUltrametricDist k] :
    casselmanWeylElement k ∉ iwahoriSubgroup k := by
  intro h; have h' : ‖casselmanWeylElement k 1 0‖ < 1 := h.2; simp [coe_casselmanWeylElement] at h'

/-- `n(1) ∈ B`. Catches an Iwahori subgroup missing `N(O)`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem upperUnipotentHom_one_mem_iwahoriSubgroup [IsUltrametricDist k] :
    upperUnipotentHom k (.ofAdd 1) ∈ iwahoriSubgroup k :=
  ⟨fun i j => by fin_cases i <;> fin_cases j <;> simp [coe_upperUnipotentHom],
    by simp [coe_upperUnipotentHom]⟩

/-- `ν^t(u) = |u|^t`. Catches a sign or normalisation change of the exponent.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
theorem modulusPow_apply (t : ℂ) (u : kˣ) :
    (modulusPow k t u : ℂ) = ((‖(u : k)‖ : ℝ) : ℂ) ^ t := rfl

/-- `ν(p) = |p| = p⁻¹` over `ℚ_[p]`. Catches `|x|^{-s}` in place of `|x|^s`: `ν(p) = p⁻¹`.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
theorem modulusPow_pUnit (p : ℕ) [Fact p.Prime] :
    (modulusPow ℚ_[p] 1 (pUnit p) : ℂ) = (p : ℂ)⁻¹ := by
  simp [modulusPow, norm_pUnit]

/-- `ν^{s+t} = ν^s ν^t`. Catches a map `s ↦ ν^s` that is not a homomorphism in `s`.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
theorem modulusPow_add (s t : ℂ) : modulusPow k (s + t) = modulusPow k s * modulusPow k t := by
  ext x
  have hx : ((‖(x : k)‖ : ℝ) : ℂ) ≠ 0 := by simp
  simp [modulusPow, Complex.cpow_add _ _ hx]

/-- The torus part of `b ∈ P` is its upper-left entry. Catches the torus part read from the
lower-right entry `a⁻¹`.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
theorem borelTorusPart_apply (b : borelSubgroup k) :
    ((borelTorusPart k b : kˣ) : k) = (b : SL(2, k)) 0 0 := rfl

/-- The torus part of `diag(a, a⁻¹)` is `a`. Catches the torus part `a⁻¹` instead of `a`.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
theorem borelTorusPart_diagUnits (a : kˣ) :
    borelTorusPart k ⟨diagUnits k a, diagUnits_mem_borelSubgroup a⟩ = a := by
  ext; simp [borelTorusPart_apply, coe_diagUnits]

/-- The torus part of `n(x)` is `1`. Catches a torus part that is not trivial on `N`.
Catalogue: nt-con-the-modulus-character-and-the-unramified-characters-of-a-for. -/
theorem borelTorusPart_upperUnipotentHom (x : k) :
    borelTorusPart k ⟨_, upperUnipotentHom_mem_borelSubgroup x⟩ = 1 := by
  ext; simp [borelTorusPart_apply, coe_upperUnipotentHom]

/-- `sgn_nr(η) = -1` for `η` with `|η| < 1`. Catches the exponent `2πi/log q` (the trivial
character).
Catalogue: nt-not-unramified-quadratic-character. -/
theorem unramifiedQuadraticCharacter_self (η : kˣ) (hη : ‖(η : k)‖ < 1) :
    (unramifiedQuadraticCharacter k η η : ℂ) = -1 := by
  have hr : 0 < ‖(η : k)‖ := norm_pos_iff.2 η.ne_zero
  have hl : (Real.log ‖(η : k)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_neg hr hη).ne
  rw [unramifiedQuadraticCharacter, modulusPow_apply, Real.log_inv, Complex.ofReal_neg,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hr.ne'), ← Complex.ofReal_log hr.le]
  have h2 : (Real.log ‖(η : k)‖ : ℂ) * (↑Real.pi * Complex.I / -(Real.log ‖(η : k)‖ : ℂ)) =
      -(↑Real.pi * Complex.I) := by
    field_simp
  rw [h2, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num

/-- `sgn_nr(p) = -1` over `ℚ_[p]` with `η = p`. Catches the trivial character in place of `sgn_nr`.
Catalogue: nt-not-unramified-quadratic-character. -/
theorem unramifiedQuadraticCharacter_pUnit (p : ℕ) [Fact p.Prime] :
    (unramifiedQuadraticCharacter ℚ_[p] (pUnit p) (pUnit p) : ℂ) = -1 := by
  refine unramifiedQuadraticCharacter_self _ ?_
  rw [norm_pUnit]; exact inv_lt_one_of_one_lt₀ (one_lt_prime_real p)

/-- `sgn_nr` is Weyl-fixed: `sgn_nr = ν^{s₀} = ν^{-s₀}` at `s₀ = πi/log|η|⁻¹`, for `0 < |η| < 1`
generating the value group, `|k^×| = |η|^ℤ` (`η` a uniformiser). Catches an exponent that is not
Weyl-fixed mod the period.
Catalogue: nt-not-unramified-quadratic-character. -/
theorem unramifiedQuadraticCharacter_eq_modulusPow_neg (η : kˣ) (hη : ‖(η : k)‖ < 1)
    (hv : ∀ x : kˣ, ∃ n : ℤ, ‖(x : k)‖ = ‖(η : k)‖ ^ n) :
    unramifiedQuadraticCharacter k η =
      modulusPow k (-(Real.pi * Complex.I / (Real.log ‖(η : k)‖⁻¹ : ℂ))) := by
  ext x
  obtain ⟨n, hn⟩ := hv x
  have hr : 0 < ‖(η : k)‖ := norm_pos_iff.2 η.ne_zero
  have hL : (Real.log ‖(η : k)‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (Real.log_neg hr hη).ne
  have hx : 0 < ‖(η : k)‖ ^ n := zpow_pos hr n
  rw [unramifiedQuadraticCharacter, modulusPow_apply, modulusPow_apply, hn,
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.2 hx.ne'), ← Complex.ofReal_log hx.le,
    Real.log_zpow, Real.log_inv, Complex.exp_eq_exp_iff_exists_int]
  refine ⟨-n, ?_⟩
  push_cast
  field_simp
  ring

/-- Over `ℚ_[p]` with `η = p`: `sgn_nr = ν^{-s₀}`, `s₀ = πi/log p`. Catches the trivial character,
at `ℚ_[p]`.
Catalogue: nt-not-unramified-quadratic-character. -/
theorem unramifiedQuadraticCharacter_pUnit_eq_modulusPow_neg (p : ℕ) [Fact p.Prime] :
    unramifiedQuadraticCharacter ℚ_[p] (pUnit p) = modulusPow ℚ_[p]
      (-(Real.pi * Complex.I / (Real.log ‖((pUnit p : ℚ_[p]ˣ) : ℚ_[p])‖⁻¹ : ℂ))) :=
  unramifiedQuadraticCharacter_eq_modulusPow_neg _
    (by rw [norm_pUnit]; exact inv_lt_one_of_one_lt₀ (one_lt_prime_real p))
    (exists_norm_eq_norm_pUnit_zpow p)

/-- `f ∈ I_s` satisfies `f(bg) = ν^{s+1}(a) f(g)` for `b ∈ P` with torus part `a`. Catches the
unnormalised law `ν^s` instead of `ν^{s+1}`.
Catalogue: nt-not-unramified-principal-series-representation. -/
theorem principalSeriesSpace_apply_mul {s : ℂ} {f : SL(2, k) → ℂ}
    (hf : f ∈ principalSeriesSpace k s) (b : borelSubgroup k) (g : SL(2, k)) :
    f (b * g) = (modulusPow k (s + 1) (borelTorusPart k b) : ℂ) * f g := by
  refine Submodule.iSup_induction _ (motive := fun f : SL(2, k) → ℂ =>
    f (b * g) = (modulusPow k (s + 1) (borelTorusPart k b) : ℂ) * f g) hf (fun K f hf => ?_)
    (by simp) (fun f₁ f₂ h₁ h₂ => by simp [h₁, h₂, mul_add])
  simpa [Representation.twist, Representation.trivial_apply] using hf.1 b g

/-- The constant function `1` is not in `I_0` over `ℚ_[p]` (`ν(p) ≠ 1`). Catches the unnormalised
induction `Ind ν^s`, or no law.
Catalogue: nt-not-unramified-principal-series-representation. -/
theorem const_one_not_mem_principalSeriesSpace (p : ℕ) [Fact p.Prime] :
    (fun _ => (1 : ℂ)) ∉ principalSeriesSpace ℚ_[p] 0 := by
  intro h
  have := principalSeriesSpace_apply_mul h ⟨_, diagUnits_mem_borelSubgroup (pUnit p)⟩ 1
  simp only [borelTorusPart_diagUnits, zero_add, modulusPow_pUnit, mul_one] at this
  have hp : (p : ℂ) = 1 := by rw [← inv_inv (p : ℂ), ← this, inv_one]
  exact (Fact.out : p.Prime).ne_one (by exact_mod_cast hp)

/-- `G` acts on `I_s` by right translation. Catches the trivial action, or left instead of right
translation.
Catalogue: nt-not-unramified-principal-series-representation. -/
theorem principalSeries_apply (s : ℂ) (g x : SL(2, k)) (f : principalSeriesSpace k s) :
    (principalSeries k s g f : SL(2, k) → ℂ) x = (f : SL(2, k) → ℂ) (x * g) := rfl

/-- `(I_s(w) f)(1) = f(w)`. Catches the trivial action.
Catalogue: nt-not-unramified-principal-series-representation. -/
theorem principalSeries_casselmanWeylElement_apply_one (s : ℂ) (f : principalSeriesSpace k s) :
    (principalSeries k s (casselmanWeylElement k) f : SL(2, k) → ℂ) 1 =
      (f : SL(2, k) → ℂ) (casselmanWeylElement k) := by
  rw [principalSeries_apply, one_mul]

/-- The defining property `φ_K(b κ) = ν^{s+1}(a)` for `b ∈ P` with torus part `a`, `κ ∈ K`. Catches
the exponent `s + 1` instead of `-(s + 1)`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem sphericalVector_mul [IsUltrametricDist k] (s : ℂ) (b : borelSubgroup k) {κ : SL(2, k)}
    (hκ : κ ∈ integralSubgroup k) :
    sphericalVector k s (b * κ) = modulusPow k (s + 1) (borelTorusPart k b) := by
  have hb : (b : SL(2, k)) ∈ borelSubgroup k := b.2
  have h10 : (b : SL(2, k)) 1 0 = 0 := hb
  have hn : ‖(b : SL(2, k)) 1 1‖ = ‖(b : SL(2, k)) 0 0‖⁻¹ :=
    eq_inv_of_mul_eq_one_right (by rw [← norm_mul, borel_mul_diag hb, norm_one])
  have e10 : ((b : SL(2, k)) * κ) 1 0 = (b : SL(2, k)) 1 1 * κ 1 0 := by
    simp [mul_apply, Fin.sum_univ_two, h10]
  have e11 : ((b : SL(2, k)) * κ) 1 1 = (b : SL(2, k)) 1 1 * κ 1 1 := by
    simp [mul_apply, Fin.sum_univ_two, h10]
  rw [sphericalVector, modulusPow_apply, borelTorusPart_apply, e10, e11, norm_mul, norm_mul,
    ← mul_max_of_nonneg _ _ (norm_nonneg _), integralSubgroup_max_norm hκ, mul_one, hn,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (norm_nonneg _), Complex.cpow_neg, inv_inv]

/-- `φ_K(diag(p, p⁻¹)) = ν(p) = p⁻¹` at `s = 0` over `ℚ_[p]`. Catches the exponent `s + 1` instead
of `-(s + 1)`, at `ℚ_[p]`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem sphericalVector_diagUnits_pUnit (p : ℕ) [Fact p.Prime] :
    sphericalVector ℚ_[p] 0 (diagUnits ℚ_[p] (pUnit p)) = (p : ℂ)⁻¹ := by
  have := sphericalVector_mul 0 ⟨_, diagUnits_mem_borelSubgroup (pUnit p)⟩
    (one_mem (integralSubgroup ℚ_[p]))
  simpa [borelTorusPart_diagUnits, modulusPow_pUnit] using this

/-- `φ_K = φ_1 + φ_w` (`K = B ⊔ BwB`). Catches `φ_1`, `φ_w` supports not partitioning `K = B ⊔ BwB`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem sphericalVector_eq_add (s : ℂ) (g : SL(2, k)) :
    sphericalVector k s g = iwahoriVectorOne k s g + iwahoriVectorW k s g := by
  unfold sphericalVector iwahoriVectorOne iwahoriVectorW
  split_ifs with h₁ h₂ h₂
  · exact absurd h₂ (not_le.2 h₁)
  · rw [max_eq_right h₁.le, add_zero]
  · rw [max_eq_left h₂, zero_add]
  · exact absurd (not_lt.1 h₁) h₂

/-- `φ_1(1) = 1`. Catches `φ_1` supported on the big cell instead of `B`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem iwahoriVectorOne_one (s : ℂ) : iwahoriVectorOne k s 1 = 1 := by
  simp [iwahoriVectorOne]

/-- `φ_1(w) = 0`. Catches `φ_1` supported on the big cell.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem iwahoriVectorOne_casselmanWeylElement (s : ℂ) :
    iwahoriVectorOne k s (casselmanWeylElement k) = 0 := by
  simp [iwahoriVectorOne, casselmanWeylElement]

/-- `φ_w(w) = 1`. Catches `φ_w` not supported at `w`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem iwahoriVectorW_casselmanWeylElement (s : ℂ) :
    iwahoriVectorW k s (casselmanWeylElement k) = 1 := by
  simp [iwahoriVectorW, casselmanWeylElement]

/-- `φ_w(1) = 0`. Catches `φ_w` supported on `B`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem iwahoriVectorW_one (s : ℂ) : iwahoriVectorW k s 1 = 0 := by
  simp [iwahoriVectorW]

/-- `P_s f(x)` for `dp = δ_{diag(a, a⁻¹)}` is `ν^{-s+1}(a) f(diag(a, a⁻¹) x)`. Catches the weight
`ν^{s+1}` instead of `ν^{-s+1}`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem principalSeriesProjection_dirac [MeasurableSpace SL(2, k)]
    [MeasurableSingletonClass SL(2, k)] (s : ℂ) (a : kˣ) (f : SL(2, k) → ℂ) (x : SL(2, k)) :
    principalSeriesProjection k (Measure.dirac ⟨diagUnits k a, diagUnits_mem_borelSubgroup a⟩)
      s f x = (modulusPow k (-s + 1) a : ℂ) * f (diagUnits k a * x) := by
  rw [principalSeriesProjection, integral_dirac, borelTorusPart_diagUnits]

/-- `P_s f(x)` for `dp = δ_{n(x₀)}` is `f(n(x₀) x)`: `N` carries no character. Catches a weight not
trivial on `N`, or `f(xp)` for `f(px)`.
Catalogue: nt-con-explicit-bases-k-1-w-of-isk-and-isb-and-the-projection-ps. -/
theorem principalSeriesProjection_dirac_upperUnipotentHom [MeasurableSpace SL(2, k)]
    [MeasurableSingletonClass SL(2, k)] (s : ℂ) (x₀ : k) (f : SL(2, k) → ℂ) (x : SL(2, k)) :
    principalSeriesProjection k (Measure.dirac ⟨_, upperUnipotentHom_mem_borelSubgroup x₀⟩)
      s f x = f (upperUnipotentHom k (.ofAdd x₀) * x) := by
  rw [principalSeriesProjection, integral_dirac, borelTorusPart_upperUnipotentHom, map_one,
    Units.val_one, one_mul]

/-- `P ∩ PwP = ∅`: an element of `P` is not in the big cell. Catches a Weyl element lying in `P`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem notMem_doubleCoset_casselmanWeylElement_of_mem_borelSubgroup {g : SL(2, k)}
    (hg : g ∈ borelSubgroup k) :
    g ∉ DoubleCoset.doubleCoset (casselmanWeylElement k) (borelSubgroup k) (borelSubgroup k) := by
  intro h
  obtain ⟨b, hb, c, hc, e⟩ := DoubleCoset.mem_doubleCoset.1 h
  refine casselmanWeylElement_not_mem_borelSubgroup (k := k) ?_
  have hw : casselmanWeylElement k = b⁻¹ * g * c⁻¹ := by rw [e]; group
  rw [hw]
  exact mul_mem (mul_mem (inv_mem hb) hg) (inv_mem hc)

/-- `g` with bottom row `(c, d)`, `c ≠ 0`, lies in `PwP`: `g = (-c⁻¹ -a; 0 -c) w n(d/c)`. Catches a
big cell smaller than `{c ≠ 0}`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem mem_doubleCoset_casselmanWeylElement_of_ne_zero {g : SL(2, k)} (hg : g 1 0 ≠ 0) :
    g ∈ DoubleCoset.doubleCoset (casselmanWeylElement k) (borelSubgroup k) (borelSubgroup k) := by
  have hdet : g 0 0 * g 1 1 - g 0 1 * g 1 0 = 1 := by rw [← det_fin_two]; exact g.2
  let p : SL(2, k) := ⟨!![-(g 1 0)⁻¹, -g 0 0; 0, -g 1 0], by simp [det_fin_two, hg]⟩
  refine DoubleCoset.mem_doubleCoset.2 ⟨p, (show p 1 0 = 0 by simp [p]), _,
    upperUnipotentHom_mem_borelSubgroup (g 1 1 / g 1 0), ?_⟩
  refine Subtype.ext ?_
  rw [coe_mul, coe_mul, coe_casselmanWeylElement, coe_upperUnipotentHom]
  ext i j; fin_cases i <;> fin_cases j <;> simp [p, mul_apply, Fin.sum_univ_two]
  all_goals first | (field_simp; done) | (field_simp; linear_combination -hdet)

/-- `f ∈ I_{w,s}` iff `f` vanishes where `c = 0` (`PwP = {c ≠ 0}`). Catches `I_{w,s}` supported in
`P` instead of `PwP`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem mem_bigCellSubspace_iff (s : ℂ) (f : principalSeriesSpace k s) :
    f ∈ bigCellSubspace k s ↔ ∀ g : SL(2, k), g 1 0 = 0 → (f : SL(2, k) → ℂ) g = 0 := by
  constructor
  · intro hf g hg
    by_contra h
    have hf' : Function.support (f : SL(2, k) → ℂ) ⊆
        DoubleCoset.doubleCoset (casselmanWeylElement k) (borelSubgroup k) (borelSubgroup k) := hf
    exact notMem_doubleCoset_casselmanWeylElement_of_mem_borelSubgroup hg (hf' h)
  · intro hf g hg
    exact mem_doubleCoset_casselmanWeylElement_of_ne_zero fun h => hg (hf g h)

/-- Elements of `I_{w,s}` vanish at `1 ∉ PwP`. Catches `I_{w,s}` supported in `P` instead of `PwP`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellSubspace_apply_one (s : ℂ) {f : principalSeriesSpace k s}
    (hf : f ∈ bigCellSubspace k s) : (f : SL(2, k) → ℂ) 1 = 0 := by
  by_contra h
  have hf' : Function.support (f : SL(2, k) → ℂ) ⊆
      DoubleCoset.doubleCoset (casselmanWeylElement k) (borelSubgroup k) (borelSubgroup k) := hf
  obtain ⟨b, hb, c, hc, e⟩ := DoubleCoset.mem_doubleCoset.1 (hf' h)
  have e10 := congrArg (fun g : SL(2, k) => g 1 0) e
  have hb10 : b 1 0 = 0 := hb
  have hc10 : c 1 0 = 0 := hc
  have hb1 := borel_mul_diag hb
  have hc1 := borel_mul_diag hc
  simp [mul_apply, Fin.sum_univ_two, coe_casselmanWeylElement, hb10, hc10] at e10
  rcases e10 with h' | h'
  · simp [h'] at hb1
  · simp [h'] at hc1

/-- `Λ_{w,s}` for `dx = δ_{x₀}` is `f ↦ f(w n(x₀))`. Catches integrating `f(n w)` instead of `f(w
n)`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellFunctional_dirac [MeasurableSpace k] [MeasurableSingletonClass k] (x₀ : k)
    (f : SL(2, k) → ℂ) :
    bigCellFunctional k (Measure.dirac x₀) f =
      f (casselmanWeylElement k * upperUnipotentHom k (.ofAdd x₀)) := by
  rw [bigCellFunctional, integral_dirac]

/-- `Λ_{w,s}(φ_w) = meas N(O)`: `φ_w(w n(x))` is `1` for `|x| ≤ 1` and `0` otherwise. Catches
integrating `f(n w)`; `Λ_w(φ_w) ≠ meas N(O)`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellFunctional_iwahoriVectorW [MeasurableSpace k] [OpensMeasurableSpace k]
    (μ : Measure k) (s : ℂ) :
    bigCellFunctional k μ (iwahoriVectorW k s) = (μ.real (Metric.closedBall 0 1) : ℂ) := by
  have h : (fun x : k =>
      iwahoriVectorW k s (casselmanWeylElement k * upperUnipotentHom k (.ofAdd x))) =
      (Metric.closedBall (0 : k) 1).indicator (fun _ => (1 : ℂ)) := by
    ext x
    simp [iwahoriVectorW, Set.indicator, mul_apply, Fin.sum_univ_two, coe_casselmanWeylElement,
      coe_upperUnipotentHom]
  rw [bigCellFunctional, h, integral_indicator_const _ Metric.isClosed_closedBall.measurableSet,
    Complex.real_smul, mul_one]

/-- `Φ(n(x) diag(a, a⁻¹) w n(y)) = ν^{1-s}(a)`. Catches `|c|^{1-s}` instead of `|c|^{s-1}`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellKernel_nawn (s : ℂ) (x y : k) (a : kˣ) :
    bigCellKernel k s (upperUnipotentHom k (.ofAdd x) * diagUnits k a * casselmanWeylElement k *
      upperUnipotentHom k (.ofAdd y)) = modulusPow k (1 - s) a := by
  have e : (upperUnipotentHom k (.ofAdd x) * diagUnits k a * casselmanWeylElement k *
      upperUnipotentHom k (.ofAdd y)) 1 0 = -(a : k)⁻¹ := by
    simp [mul_apply, Fin.sum_univ_two, coe_upperUnipotentHom, coe_diagUnits,
      coe_casselmanWeylElement]
  unfold bigCellKernel
  rw [e, if_neg (by simp : ¬‖-(a : k)⁻¹‖ = 0), norm_neg, norm_inv, modulusPow_apply,
    Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg (norm_nonneg _), ← Complex.cpow_neg,
    neg_sub]

/-- `Φ(1) = 0` (`1 ∉ PwP`). Catches a kernel not vanishing off `PwP`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellKernel_one (s : ℂ) : bigCellKernel k s 1 = 0 := by
  simp [bigCellKernel]

/-- `D_{w,s} f` for `dp = δ_{diag(a, a⁻¹)}`, `dx = δ_{x₀}`: `ν^{1-s}(a) f(diag(a, a⁻¹) w n(x₀))`.
Catches `Λ ∘ P_{-s}` instead of `Λ ∘ P_s`.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellOperator_dirac [MeasurableSpace SL(2, k)] [MeasurableSingletonClass SL(2, k)]
    [MeasurableSpace k] [MeasurableSingletonClass k] (s : ℂ) (a : kˣ) (x₀ : k)
    (f : SL(2, k) → ℂ) :
    bigCellOperator k (Measure.dirac ⟨diagUnits k a, diagUnits_mem_borelSubgroup a⟩)
      (Measure.dirac x₀) s f = (modulusPow k (-s + 1) a : ℂ) *
        f (diagUnits k a * (casselmanWeylElement k * upperUnipotentHom k (.ofAdd x₀))) := by
  rw [bigCellOperator, bigCellFunctional_dirac, principalSeriesProjection_dirac]

/-- `D_{w,s} f = Φ(g) f(g)` at `g = diag(a, a⁻¹) w n(x₀)` for `dp = δ_{diag(a, a⁻¹)}` and `dx =
δ_{x₀}`: the point-mass form of `D_{w,s} f = ∫ Φ f`. Catches `D_{w,s}` disagreeing with `∫ Φ f`
on point masses.
Catalogue: nt-con-the-subspace-iw-s-the-functional-w-s-and-the-operator-dw-s. -/
theorem bigCellOperator_dirac_eq_bigCellKernel_mul [MeasurableSpace SL(2, k)]
    [MeasurableSingletonClass SL(2, k)] [MeasurableSpace k] [MeasurableSingletonClass k] (s : ℂ)
    (a : kˣ) (x₀ : k) (f : SL(2, k) → ℂ) :
    bigCellOperator k (Measure.dirac ⟨diagUnits k a, diagUnits_mem_borelSubgroup a⟩)
      (Measure.dirac x₀) s f =
        bigCellKernel k s
            (diagUnits k a * casselmanWeylElement k * upperUnipotentHom k (.ofAdd x₀)) *
          f (diagUnits k a * casselmanWeylElement k * upperUnipotentHom k (.ofAdd x₀)) := by
  have h := bigCellKernel_nawn s 0 x₀ a
  rw [ofAdd_zero, map_one, one_mul] at h
  rw [bigCellOperator_dirac, h, neg_add_eq_sub, mul_assoc (diagUnits k a)]

/-- There is no `T_{w,0}`: `s = 0` is not regular. Catches the regularity condition dropped.
Catalogue: nt-con-standard-intertwining-operator-2. -/
theorem standardIntertwiningOperator_isEmpty_zero [MeasurableSpace k] (μ : Measure k) :
    IsEmpty (StandardIntertwiningOperator k μ 0) :=
  ⟨fun T => T.regular (by rw [neg_zero])⟩

/-- `T_{w,s} f(g) = Λ_{w,s}(R_g f)` whenever `R_g f ∈ I_{w,s}`. Catches `T f(1) = Λ f` not
propagating to `T f(g)`.
Catalogue: nt-con-standard-intertwining-operator-2. -/
theorem standardIntertwiningOperator_apply_eq [MeasurableSpace k] {μ : Measure k} {s : ℂ}
    (T : StandardIntertwiningOperator k μ s) (f : principalSeriesSpace k s) (g : SL(2, k))
    (hg : principalSeries k s g f ∈ bigCellSubspace k s) :
    (T.toIntertwiningMap f : SL(2, k) → ℂ) g =
      bigCellFunctional k μ (fun x => (f : SL(2, k) → ℂ) (x * g)) := by
  have h := T.apply_one _ hg
  rw [T.toIntertwiningMap.isIntertwining, principalSeries_apply, one_mul] at h
  exact h

/-- `T_{w,s} f ∈ I_{-s}`: `T_{w,s} f(bg) = ν^{-s+1}(a) T_{w,s} f(g)`.
Catalogue: nt-con-standard-intertwining-operator-2. -/
theorem standardIntertwiningOperator_apply_mul [MeasurableSpace k] {μ : Measure k} {s : ℂ}
    (T : StandardIntertwiningOperator k μ s) (f : principalSeriesSpace k s)
    (b : borelSubgroup k) (g : SL(2, k)) :
    (T.toIntertwiningMap f : SL(2, k) → ℂ) (b * g) =
      (modulusPow k (-s + 1) (borelTorusPart k b) : ℂ) * (T.toIntertwiningMap f : SL(2, k) → ℂ) g :=
  principalSeriesSpace_apply_mul (T.toIntertwiningMap f).2 b g

/-- The coordinates of `c₁ f_{1,s} + c_w f_{w,s}` in the dual basis are `(c₁, c_w)`. Catches a
duality law with `Λ_1(f_w) = 1`, or any wrong law.
Catalogue: nt-con-the-dual-basis-f1-s-fw-s-of-isb-for-sl2-k. -/
theorem iwahoriDualBasis_coords [IsUltrametricDist k] [MeasurableSpace k] {μ : Measure k} {s : ℂ}
    {T : StandardIntertwiningOperator k μ s} (D : IwahoriDualBasis k T) (c₁ c_w : ℂ) :
    ((c₁ • D.fOne + c_w • D.fW : principalSeriesSpace k s) : SL(2, k) → ℂ) 1 = c₁ ∧
      (T.toIntertwiningMap (c₁ • D.fOne + c_w • D.fW) : SL(2, k) → ℂ) 1 = c_w := by
  constructor
  · simp [D.fOne_one, D.fW_one]
  · simp [map_add, map_smul, D.intertwining_fOne, D.intertwining_fW]

/-- `f_{1,s}, f_{w,s}` are linearly independent. Catches duality laws too weak to force
independence.
Catalogue: nt-con-the-dual-basis-f1-s-fw-s-of-isb-for-sl2-k. -/
theorem iwahoriDualBasis_linearIndependent [IsUltrametricDist k] [MeasurableSpace k]
    {μ : Measure k} {s : ℂ} {T : StandardIntertwiningOperator k μ s} (D : IwahoriDualBasis k T) :
    LinearIndependent ℂ ![D.fOne, D.fW] := by
  rw [LinearIndependent.pair_iff]
  intro c₁ c_w h
  have h' := iwahoriDualBasis_coords D c₁ c_w
  rw [h] at h'
  exact ⟨(by simpa using h'.1 : (0 : ℂ) = c₁).symm, (by simpa using h'.2 : (0 : ℂ) = c_w).symm⟩

end UnramifiedPrincipalSeriesSanity
