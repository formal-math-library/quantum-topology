import Mathlib.RingTheory.LaurentSeries
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors

noncomputable section

/-- Formal power series in two-sided powers `R[[z_i^{±1}]]_{i ∈ σ}`: arbitrary families of
coefficients `A_m`, indexed by exponent vectors `m : σ →₀ ℤ` unbounded above and below, for any
coefficient type `R` (the source takes a `ℂ`-algebra and finitely many variables).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
def MvFormalDistribution (R : Type*) (σ : Type*) : Type _ := (σ →₀ ℤ) → R

namespace MvFormalDistribution

variable {R σ τ : Type*}

/-- Two-sided series are added coefficientwise: `(f + g)_m = f_m + g_m`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
instance [AddCommMonoid R] : AddCommMonoid (MvFormalDistribution R σ) :=
  inferInstanceAs (AddCommMonoid ((σ →₀ ℤ) → R))

/-- Two-sided series over an additive group form an additive group, coefficientwise.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
instance [AddCommGroup R] : AddCommGroup (MvFormalDistribution R σ) :=
  inferInstanceAs (AddCommGroup ((σ →₀ ℤ) → R))

/-- Scalars act on two-sided series coefficientwise: `(s • f)_m = s • f_m` (for `S = R`, the
`R`-module of series over the algebra `R`).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
instance {S : Type*} [Semiring S] [AddCommMonoid R] [Module S R] :
    Module S (MvFormalDistribution R σ) :=
  inferInstanceAs (Module S ((σ →₀ ℤ) → R))

/-- Multiplication of a two-sided series by a Laurent polynomial `p = ∑_k p_k z^k`:
`(p · f)_m = ∑_k p_k f_{m - k}`, a finite sum; this makes the series a module over the Laurent
polynomials `R[z_i^{±1}]`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
instance [Semiring R] : Module (AddMonoidAlgebra R (σ →₀ ℤ)) (MvFormalDistribution R σ) where
  smul p f m := p.coeff.sum fun k a => a * f (m - k)
  one_smul f := funext fun m => by
    change Finsupp.sum (Finsupp.single 0 1) _ = f m
    simp only [zero_mul, Finsupp.sum_single_index, one_mul, sub_zero]
  mul_smul p q f := funext fun m => by
    change (p * q).coeff.sum _ = p.coeff.sum fun k a => a * (q.coeff.sum fun l b => b * f _)
    rw [AddMonoidAlgebra.mul_def, AddMonoidAlgebra.coeff_finsuppSum,
      Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
    refine Finsupp.sum_congr fun k _ => ?_
    rw [AddMonoidAlgebra.coeff_finsuppSum,
      Finsupp.sum_sum_index (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
      Finsupp.mul_sum]
    refine Finsupp.sum_congr fun l _ => ?_
    rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (zero_mul _), mul_assoc,
      sub_add_eq_sub_sub]
  smul_zero p := funext fun m => by
    change p.coeff.sum (fun k a => a * 0) = 0
    simp only [mul_zero, Finsupp.sum, Finset.sum_const_zero]
  smul_add p f g := funext fun m => by
    change p.coeff.sum (fun k a => a * (f (m - k) + g (m - k))) =
      p.coeff.sum (fun k a => a * f (m - k)) + p.coeff.sum (fun k a => a * g (m - k))
    simp only [mul_add, Finsupp.sum_add]
  add_smul p q f := funext fun m => by
    change (p + q).coeff.sum (fun k a => a * f (m - k)) =
      p.coeff.sum (fun k a => a * f (m - k)) + q.coeff.sum (fun k a => a * f (m - k))
    rw [AddMonoidAlgebra.coeff_add,
      Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)]
  zero_smul f := funext fun m => by
    change (0 : AddMonoidAlgebra R (σ →₀ ℤ)).coeff.sum _ = 0
    rw [AddMonoidAlgebra.coeff_zero, Finsupp.sum_zero_index]

/-- The coefficient embedding of Laurent series `R((z))` (powers bounded below) into the two-sided
series `R[[z^{±1}]]` in one variable: `f ↦ (m ↦ f_m)`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
def ofLaurentSeries (R : Type*) [Semiring R] :
    LaurentSeries R →ₗ[R] MvFormalDistribution R Unit where
  toFun f m := f.coeff (m ())
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The coefficient embedding of Taylor power series `R[[z]]` into the two-sided series
`R[[z^{±1}]]`, through Mathlib's `R[[z]] ⊂ R((z))` (`HahnSeries.ofPowerSeries`).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
def ofPowerSeries (R : Type*) [Semiring R] : PowerSeries R →ₗ[R] MvFormalDistribution R Unit where
  toFun f := ofLaurentSeries R (HahnSeries.ofPowerSeries ℤ R f)
  map_add' f g := by simp only [map_add]
  map_smul' r f := by
    simp only [PowerSeries.smul_eq_C_mul, map_mul, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_mul_eq_smul, map_smul, RingHom.id_apply]

/-- The product `f(z) g(w)` of series in disjoint sets of variables `σ` and `τ`, a series in the
variables `σ ⊕ τ` with coefficients `f_a g_b` (in this order).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-ring-formal-power-series-two-sided-powers. -/
def extMul [Mul R] (f : MvFormalDistribution R σ) (g : MvFormalDistribution R τ) :
    MvFormalDistribution R (σ ⊕ τ) :=
  fun m => f (Finsupp.sumFinsuppEquivProdFinsupp m).1 * g (Finsupp.sumFinsuppEquivProdFinsupp m).2

open scoped Classical in
/-- The formal residue in the variable `z_i`: `Res_{z_i = 0} f` is the coefficient of `z_i^{-1}`,
a series in the remaining variables.
See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.5, footnote accompanying
Lemma 1.3.2.
Catalogue: rt-not-formal-residue. -/
def residue (S : Type*) [Semiring S] [AddCommMonoid R] [Module S R] (i : σ) :
    MvFormalDistribution R σ →ₗ[S] MvFormalDistribution R {j // j ≠ i} where
  toFun f m := f (m.extendDomain + Finsupp.single i (-1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

end MvFormalDistribution

/-- The formal residue `Res_{t=0} a(t) dt = a_{-1}` of a formal Laurent series
`a(t) = ∑_n a_n t^n` with coefficients in an `R`-module `V`; purely formal, no convergence.
See more: Frenkel, *Langlands correspondence for loop groups*, §1.3.5, footnote accompanying
Lemma 1.3.2.
Catalogue: rt-not-formal-residue. -/
def LaurentSeries.residue (R : Type*) {V : Type*} [Semiring R] [AddCommMonoid V] [Module R V] :
    LaurentSeries V →ₗ[R] V :=
  HahnSeries.coeff.linearMap (-1)

/-- The formal delta function `δ(z - w) = ∑_{n ∈ ℤ} z^n w^{-n-1}` in `R[[z^{±1}, w^{±1}]]`,
with `z` the variable `0` and `w` the variable `1`: the coefficient of `z^a w^b` is `1` when
`a + b = -1` and `0` otherwise.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.1, p. 39, prose.
Catalogue: rt-def-formal-delta-function. -/
def formalDelta (R : Type*) [Zero R] [One R] : MvFormalDistribution R (Fin 2) :=
  fun m => if m 0 + m 1 = -1 then 1 else 0

/-- The iterated Laurent series field `K((z))((w))`: Laurent series in `w` whose coefficients are
Laurent series in `z` (powers of `w` bounded below, powers of `z` not uniformly bounded). With the
variables exchanged the same field is `K((w))((z))`; the two differ as subspaces of
`K[[z^{±1}, w^{±1}]]`, see `IteratedLaurentSeries.expand`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.3, formula (2.2-3), p. 42-43.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
abbrev IteratedLaurentSeries (K : Type*) [Zero K] : Type _ := LaurentSeries (LaurentSeries K)

namespace IteratedLaurentSeries

variable {K : Type*}

/-- An iterated Laurent series as a series in `z = 0`, `w = 1`, when the outer variable is
`outer : Fin 2`: `expand 1` embeds `K((z))((w))`, `expand 0` embeds `K((w))((z))`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.3, formula (2.2-3), p. 42-43.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
def expand [Zero K] (outer : Fin 2) (f : IteratedLaurentSeries K) :
    MvFormalDistribution K (Fin 2) :=
  fun m => (f.coeff (m outer)).coeff (m (outer + 1))

/-- The expansion of `K[[z,w]]` (`z = X 0`, `w = X 1`) into the iterated Laurent series field
whose outer variable is `outer` (so `outer = 1` gives `K[[z,w]] ⊂ K((z))((w))`).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.3, formula (2.2-3), p. 42-43.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
def ofMvPowerSeries [CommRing K] (outer : Fin 2) :
    MvPowerSeries (Fin 2) K →+* IteratedLaurentSeries K :=
  (HahnSeries.ofPowerSeries ℤ (LaurentSeries K)).comp <|
    (PowerSeries.map (HahnSeries.ofPowerSeries ℤ K)).comp <|
      (MvPowerSeries.optionEquivLeft Unit K).toRingHom.comp <|
        (MvPowerSeries.renameEquiv K ((Equiv.swap 0 outer).trans <| (finSuccEquiv 1).trans <|
          Equiv.optionCongr (Equiv.ofUnique (Fin 1) Unit))).toRingHom

end IteratedLaurentSeries

namespace MvPowerSeries

/-- Power series in several variables over a domain form a domain; needed for the fraction field
`K((z,w))`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.3, formula (2.2-3), p. 42-43.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
instance instIsDomain {σ R : Type*} [Ring R] [IsDomain R] : IsDomain (MvPowerSeries σ R) :=
  NoZeroDivisors.to_isDomain _

end MvPowerSeries

/-- The field `K((z,w))`: the fraction field of `K[[z,w]]` (equivalently of
`K[[z,w]][z^{-1}, w^{-1}]`), with `z = X 0`, `w = X 1`.
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.3, formula (2.2-3), p. 42-43.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
abbrev BivariateLaurentField (K : Type*) [Field K] : Type _ :=
  FractionRing (MvPowerSeries (Fin 2) K)

/-- The two embeddings of `K((z,w))` into the iterated Laurent series fields: `toIterated 1` into
`K((z))((w))` (expansion in `w/z` small), `toIterated 0` into `K((w))((z))` (`z/w` small).
See more: Frenkel, *Langlands correspondence for loop groups*, §2.2.3, formula (2.2-3), p. 42-43.
Catalogue: rt-def-rings-iterated-laurent-series-c-c. -/
def BivariateLaurentField.toIterated {K : Type*} [Field K] (outer : Fin 2) :
    BivariateLaurentField K →+* IteratedLaurentSeries K :=
  IsFractionRing.lift (g := IteratedLaurentSeries.ofMvPowerSeries outer) <| by
    simp only [IteratedLaurentSeries.ofMvPowerSeries, RingHom.coe_comp]
    exact HahnSeries.ofPowerSeries_injective.comp <|
      (PowerSeries.map_injective _ HahnSeries.ofPowerSeries_injective).comp <|
        (MvPowerSeries.optionEquivLeft Unit K).toRingEquiv.injective.comp
          (MvPowerSeries.renameEquiv K _).toRingEquiv.injective
