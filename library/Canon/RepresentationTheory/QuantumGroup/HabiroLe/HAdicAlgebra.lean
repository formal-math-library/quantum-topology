import Canon.RepresentationTheory.QuantumGroup.Forms
import Canon.RepresentationTheory.QuantumGroup.SmallQuantumGroup
import Mathlib.Data.Complex.Basic

noncomputable section

open FreeAlgebra PowerSeries
open RingQuot (liftAlgHom mkAlgHom mkAlgHom_rel liftAlgHom_mkAlgHom_apply)

namespace QuantumGroup

/-- `q^c = e^{hc}` as a unit of `ℂ[[h]]`, with inverse `e^{-hc}`.
See more: lyubashenko-invariants-mcg p.4
Convention: `q = e^h`, so `q^c = e^{hc}`; the exponent is a natural number, as the multipliers `d_i` of that page are, and `q_i = q^{d_i}` is `qPow (d i)`. -/
def qPow (c : ℕ) : ℂ⟦X⟧ˣ where
  val := rescale (c : ℂ) (exp ℂ)
  inv := rescale (-(c : ℂ)) (exp ℂ)
  val_inv := by
    rw [exp_mul_exp_eq_exp_add, add_neg_cancel, rescale_zero]
    simp only [RingHom.coe_comp, Function.comp_apply, constantCoeff_exp, map_one]
  inv_val := by
    rw [exp_mul_exp_eq_exp_add, neg_add_cancel, rescale_zero]
    simp only [RingHom.coe_comp, Function.comp_apply, constantCoeff_exp, map_one]

/-- `sinh(h c x)/sinh(h c)` as a series in `h` with polynomial coefficients in `x`: numerator and
denominator are divided by `h c` first, `∑_{m even} (c^m/(m+1)!) h^m x^{m+1}` over
`∑_{m even} (c^m/(m+1)!) h^m` (constant term `1`). At `c = 0` it is `x`, the limit.
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
def sinhQuotient (c : ℕ) : PowerSeries (Polynomial ℂ) :=
  mk (fun m => if Even m then
      Polynomial.C ((c : ℂ) ^ m / ((m + 1).factorial : ℂ)) * Polynomial.X ^ (m + 1) else 0) *
    map Polynomial.C (mk fun m => if Even m then (c : ℂ) ^ m / ((m + 1).factorial : ℂ) else 0)⁻¹

namespace Uh

/-- The topological generators `H_i, E_i, F_i` of `U_h(g)`.
See more: lyubashenko-invariants-mcg p.4
Convention: the topological generators of that page, one `H_i`, `E_i`, `F_i` for each simple root: the Lie algebra is semisimple there, so the `H_i` span the Cartan subalgebra. -/
inductive Gen (I : Type) | H (i : I) | E (i : I) | F (i : I)

variable {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-- The relations of `U_h(g)` modulo `hⁿ`: `hⁿ = 0`, `[H_i, H_j] = 0`, `[H_i, E_j] = a_ij E_j`,
`[H_i, F_j] = -a_ij F_j`, `[E_i, F_i] = sinh(h d_i H_i)/sinh(h d_i)` (truncated below `hⁿ`),
`[E_i, F_j] = 0` for `i ≠ j`, and the quantum Serre relations at `q_i = e^{h d_i}`.
`A` and `d` are arbitrary, wider than Lyubashenko §1.1: that `A` is the Cartan matrix of a complex
semisimple `g` (`I` finite), that `d` symmetrises it (`Uh.IsSymmetriser A d`), that
`d i ∈ {1, 2, 3}` and that `d` is minimal (coprime on each component) are hypotheses of
statements. At `d i = 0`, `[E_i, F_i] = H_i`.
See more: lyubashenko-invariants-mcg p.4
Convention: Drinfeld–Jimbo relations at the page's `K_i = e^{h d_i H_i}`, `q_i = e^{h d_i}`: `[H_i,E_j] = a_ij E_j`, `[E_i,F_i] = (K_i-K_i⁻¹)/(q_i-q_i⁻¹)`; read modulo `hⁿ`; any `a`, `d` (wider). -/
inductive Rel (n : ℕ) : FreeAlgebra ℂ⟦X⟧ (Gen I) → FreeAlgebra ℂ⟦X⟧ (Gen I) → Prop
  | hPow : Rel n ((X ^ n : ℂ⟦X⟧) • 1) 0
  | H_H (i j : I) : Rel n (ι ℂ⟦X⟧ (Gen.H i) * ι ℂ⟦X⟧ (Gen.H j))
      (ι ℂ⟦X⟧ (Gen.H j) * ι ℂ⟦X⟧ (Gen.H i))
  | H_E (i j : I) : Rel n (ι ℂ⟦X⟧ (Gen.H i) * ι ℂ⟦X⟧ (Gen.E j) -
        ι ℂ⟦X⟧ (Gen.E j) * ι ℂ⟦X⟧ (Gen.H i))
      ((A i j : ℂ⟦X⟧) • ι ℂ⟦X⟧ (Gen.E j))
  | H_F (i j : I) : Rel n (ι ℂ⟦X⟧ (Gen.H i) * ι ℂ⟦X⟧ (Gen.F j) -
        ι ℂ⟦X⟧ (Gen.F j) * ι ℂ⟦X⟧ (Gen.H i))
      ((-A i j : ℂ⟦X⟧) • ι ℂ⟦X⟧ (Gen.F j))
  | E_F (i : I) : Rel n (ι ℂ⟦X⟧ (Gen.E i) * ι ℂ⟦X⟧ (Gen.F i) - ι ℂ⟦X⟧ (Gen.F i) * ι ℂ⟦X⟧ (Gen.E i))
      (∑ m ∈ Finset.range n, (X ^ m : ℂ⟦X⟧) •
        Polynomial.aeval (ι ℂ⟦X⟧ (Gen.H i)) (coeff m (sinhQuotient (d i))))
  | E_F_ne (i j : I) (h : i ≠ j) : Rel n (ι ℂ⟦X⟧ (Gen.E i) * ι ℂ⟦X⟧ (Gen.F j))
      (ι ℂ⟦X⟧ (Gen.F j) * ι ℂ⟦X⟧ (Gen.E i))
  | serre_E (i j : I) (h : i ≠ j) :
      Rel n (serreSum (qPow (d i)) (A i j) (ι ℂ⟦X⟧ (Gen.E i)) (ι ℂ⟦X⟧ (Gen.E j))) 0
  | serre_F (i j : I) (h : i ≠ j) :
      Rel n (serreSum (qPow (d i)) (A i j) (ι ℂ⟦X⟧ (Gen.F i)) (ι ℂ⟦X⟧ (Gen.F j))) 0

/-- The truncation `U_h(g)/hⁿ`, presented by `Rel A d n`. `A` and `d` are arbitrary, wider than
Lyubashenko §1.1: that `A` is the Cartan matrix of a complex semisimple `g` (`I` finite), that `d`
symmetrises it (`Uh.IsSymmetriser A d`), that `d i ∈ {1, 2, 3}` and that `d` is minimal
(coprime on each component) are hypotheses of statements.
See more: lyubashenko-invariants-mcg p.4
Convention: an auxiliary quotient of that page's algebra: `U_h(g)` divided by `hⁿ`, presented by the same generators and relations; the algebra itself is the limit `Uh`. Any matrix and multipliers (wider). -/
abbrev Level (n : ℕ) : Type := RingQuot (Rel A d n)

/-- The reduction `U_h(g)/hⁿ⁺¹ → U_h(g)/hⁿ`, the identity on generators: the relations at `n + 1`
differ from those at `n` by multiples of `hⁿ`.
See more: lyubashenko-invariants-mcg p.4
Convention: the canonical projection between two truncations of that page's `U_h(g)`; an auxiliary map for forming the limit `Uh`. -/
def Level.map (n : ℕ) : Level A d (n + 1) →ₐ[ℂ⟦X⟧] Level A d n :=
  liftAlgHom ℂ⟦X⟧ ⟨mkAlgHom ℂ⟦X⟧ (Rel A d n), fun ⦃_ _⦄ h => by
    have hX : ∀ y : Level A d n, (X ^ n : ℂ⟦X⟧) • y = 0 := fun y => by
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ⟦X⟧ _ y
      rw [← map_smul, ← one_mul y, ← smul_mul_assoc, map_mul, mkAlgHom_rel _ Rel.hPow, map_zero,
        zero_mul]
    cases h with
    | hPow => rw [map_smul, map_zero, pow_succ, mul_smul, hX]
    | H_H i j => exact mkAlgHom_rel _ (Rel.H_H i j)
    | H_E i j => exact mkAlgHom_rel _ (Rel.H_E i j)
    | H_F i j => exact mkAlgHom_rel _ (Rel.H_F i j)
    | E_F i =>
      rw [mkAlgHom_rel _ (Rel.E_F i), Finset.sum_range_succ, map_add, map_smul, hX, add_zero]
    | E_F_ne i j h => exact mkAlgHom_rel _ (Rel.E_F_ne i j h)
    | serre_E i j h => exact mkAlgHom_rel _ (Rel.serre_E i j h)
    | serre_F i j h => exact mkAlgHom_rel _ (Rel.serre_F i j h)⟩

end Uh

/-- The h-adic Drinfeld–Jimbo algebra `U_h(g)` over `ℂ[[h]]` for arbitrary `A` and
`d`: the inverse limit of the truncations `U_h(g)/hⁿ`, as the subalgebra of compatible sequences
of `∏ₙ U_h(g)/hⁿ`. `A` and `d` are arbitrary, wider than Lyubashenko §1.1: that `A` is the Cartan
matrix of a complex semisimple `g` (`I` finite), that `d` symmetrises it (`Uh.IsSymmetriser A d`),
that `d i ∈ {1, 2, 3}` and that `d` is minimal (coprime on each component) are hypotheses of
statements.

See more: lyubashenko-invariants-mcg p.4
Convention: the algebra of that page: `K_i = e^{h d_i H_i}`, `q = e^h`; completed `h`-adically as the limit of its quotients by `hⁿ`; wider, any integer matrix and natural multipliers; the page's case is a Cartan matrix of semisimple type symmetrised by `d`. The coproduct is separate. -/
def Uh {I : Type} (A : Matrix I I ℤ) (d : I → ℕ) : Subalgebra ℂ⟦X⟧ (∀ n, Uh.Level A d n) where
  carrier := {x | ∀ n, Uh.Level.map A d n (x (n + 1)) = x n}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    intro n
    rw [Pi.mul_apply, map_mul, hx n, hy n, Pi.mul_apply]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    intro n
    rw [Pi.add_apply, map_add, hx n, hy n, Pi.add_apply]
  algebraMap_mem' r := by
    simp only [Set.mem_ofPred_eq]
    intro n
    rw [Pi.algebraMap_apply, AlgHom.commutes, Pi.algebraMap_apply]

namespace Uh

variable {I : Type} (A : Matrix I I ℤ) (d : I → ℕ)

/-- `U_h(g)` is a ring, negation being `(-1) •` of its `ℂ[[h]]`-algebra structure (the ring
structure of `FreeAlgebra` does not unify with its semiring at instance transparency, so the
subalgebra's own ring instance is not found).
See more: lyubashenko-invariants-mcg, §1.1, unnumbered.
Catalogue: qt-con-h-adic-drinfeld-jimbo-algebra. -/
instance instRing : Ring (Uh A d) := Algebra.semiringToRing ℂ⟦X⟧

/-- The generator `H_i` of `U_h(g)`.
See more: lyubashenko-invariants-mcg p.4
Convention: the standard generator `H_i` of that page: the compatible sequence of the classes of the letter `H_i` in the truncations. -/
def H (i : I) : Uh A d :=
  ⟨fun n => mkAlgHom ℂ⟦X⟧ (Rel A d n) (ι ℂ⟦X⟧ (Gen.H i)),
    fun _ => liftAlgHom_mkAlgHom_apply _ _ _ _⟩

/-- The generator `E_i` of `U_h(g)`.
See more: lyubashenko-invariants-mcg p.4
Convention: the standard generator `E_i` of that page: the compatible sequence of the classes of the letter `E_i` in the truncations. -/
def E (i : I) : Uh A d :=
  ⟨fun n => mkAlgHom ℂ⟦X⟧ (Rel A d n) (ι ℂ⟦X⟧ (Gen.E i)),
    fun _ => liftAlgHom_mkAlgHom_apply _ _ _ _⟩

/-- The generator `F_i` of `U_h(g)`.
See more: lyubashenko-invariants-mcg p.4
Convention: the standard generator `F_i` of that page: the compatible sequence of the classes of the letter `F_i` in the truncations. -/
def F (i : I) : Uh A d :=
  ⟨fun n => mkAlgHom ℂ⟦X⟧ (Rel A d n) (ι ℂ⟦X⟧ (Gen.F i)),
    fun _ => liftAlgHom_mkAlgHom_apply _ _ _ _⟩

/-- `K_i = e^{h d_i H_i}`: modulo `hⁿ` the truncated exponential `∑_{m<n} (h d_i H_i)^m / m!`.
See more: lyubashenko-invariants-mcg p.4
Convention: `K_i = e^{h d_i H_i}` as printed there, with no factor one half, the exponential being its partial sums modulo `hⁿ`. -/
def K (i : I) : Uh A d :=
  ⟨fun n => ∑ m ∈ Finset.range n, (C ((m.factorial : ℂ)⁻¹) * X ^ m) •
      ((d i : ℂ⟦X⟧) • mkAlgHom ℂ⟦X⟧ (Rel A d n) (ι ℂ⟦X⟧ (Gen.H i))) ^ m, fun n => by
    have hX : ∀ y : Level A d n, (X ^ n : ℂ⟦X⟧) • y = 0 := fun y => by
      obtain ⟨y, rfl⟩ := RingQuot.mkAlgHom_surjective ℂ⟦X⟧ _ y
      rw [← map_smul, ← one_mul y, ← smul_mul_assoc, map_mul, mkAlgHom_rel _ Rel.hPow, map_zero,
        zero_mul]
    simp only [Finset.sum_range_succ, map_add, map_sum, map_smul, map_pow, Level.map,
      liftAlgHom_mkAlgHom_apply]
    rw [mul_smul, hX, smul_zero, add_zero]⟩

end Uh

end QuantumGroup
