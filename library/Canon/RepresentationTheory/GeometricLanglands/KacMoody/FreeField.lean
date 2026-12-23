import Canon.RepresentationTheory.GeometricLanglands.KacMoody.FreeField.WeylAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Algebra.Monoid

noncomputable section

open MvPolynomial Filter Topology
open scoped IsMulCommutative

namespace FreeField

variable (k : Type*) [CommRing k]

/-- The Fock representation `π_0 = k[b_{-1}, b_{-2}, …]` of the Heisenberg algebra; the variable
`j` stands for `b_{-j-1}`.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
abbrev HeisenbergFock : Type _ := MvPolynomial ℕ k

variable [Algebra ℚ k]

/-- The exponent `Σ_{m>0} (b_{-m}/m) z^m ∈ π_0[[z]]` of (7.3-6).
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
def screeningExponent : PowerSeries (HeisenbergFock k) :=
  PowerSeries.mk fun m => if m = 0 then 0 else algebraMap ℚ _ (1 / (m : ℚ)) * X (m - 1)

/-- The generating series `Σ_{n≥0} V[n] zⁿ = exp(Σ_{m>0} (b_{-m}/m) z^m)` of (7.3-6).
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
def screeningSeries : PowerSeries (HeisenbergFock k) :=
  (PowerSeries.exp (HeisenbergFock k)).subst (screeningExponent k)

/-- The element `V[n] ∈ π_0`, the coefficient of `zⁿ` in `exp(Σ_{m>0} (b_{-m}/m) z^m)`.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
def screeningCoeff (n : ℕ) : HeisenbergFock k := PowerSeries.coeff n (screeningSeries k)

/-- The operator `V[n]`, `n ≥ 0`, on `π_0`: multiplication by `screeningCoeff k n`.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
def screeningOp (n : ℕ) : Module.End k (HeisenbergFock k) :=
  LinearMap.mulLeft k (screeningCoeff k n)

/-- The truncation `Σ_{0 ≤ m < N} V[m] ∂f/∂b_{-m-n}` of `Σ_{m ≥ 0} V[m] ∂f/∂b_{-m-n}` (the
variable of `b_{-m-n}` is `m + n - 1`; the term `m + n = 0`, i.e. `∂/∂b_0`, is `0`).
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
def screeningDaggerSum (n N : ℕ) (f : HeisenbergFock k) : HeisenbergFock k :=
  ∑ m ∈ Finset.range N, if m + n = 0 then 0 else screeningCoeff k m * pderiv (m + n - 1) f

/-- The operator `V[n]† = -2 Σ_{m ≥ 0} V[m] ∂/∂b_{-m-n}` on `π_0` (7.3-7), `n > 0` in the source.
The sum is locally finite: on `f` only the `m` with `m + n - 1 ∈ f.vars` contribute, so it is
`screeningDaggerSum` up to `N = max f.vars + 2`.
See more: Frenkel, *Langlands correspondence for loop groups*, §7.3.4, p. 215, formulas (7.3-6),
(7.3-7).
Catalogue: rt-con-operators-v-n-v-n-dagger-fock-representation. -/
def screeningDagger (n : ℕ) : Module.End k (HeisenbergFock k) :=
  have stab : ∀ (f : HeisenbergFock k) (N : ℕ), f.vars.sup id + 2 ≤ N →
      screeningDaggerSum k n N f = screeningDaggerSum k n (f.vars.sup id + 2) f := by
    intro f N hN
    refine (Finset.sum_subset (Finset.range_subset_range.mpr hN) fun m hm hm' => ?_).symm
    have hv : m + n - 1 ∉ f.vars := fun hv => by
      have := Finset.le_sup (f := id) hv
      simp only [Finset.mem_range, not_lt] at hm'
      simp only [id] at this
      omega
    rw [pderiv_eq_zero_of_notMem_vars hv, mul_zero, ite_self]
  { toFun := fun f => (-2 : k) • screeningDaggerSum k n (f.vars.sup id + 2) f
    map_add' := fun f g => by
      set N := max (f.vars.sup id + 2) (max (g.vars.sup id + 2) ((f + g).vars.sup id + 2))
      rw [← stab f N (by omega), ← stab g N (by omega), ← stab (f + g) N (by omega), ← smul_add]
      simp only [screeningDaggerSum, map_add, mul_add, ← Finset.sum_add_distrib]
      refine congrArg _ (Finset.sum_congr rfl fun m _ => ?_)
      split_ifs <;> simp
    map_smul' := fun c f => by
      set N := max (f.vars.sup id + 2) ((c • f).vars.sup id + 2)
      rw [← stab f N (by omega), ← stab (c • f) N (by omega), RingHom.id_apply, smul_comm]
      simp only [screeningDaggerSum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp }

end FreeField

namespace FeiginFrenkel

variable {k : Type*} [CommRing k] {U : Type*} [AddCommGroup U] [Module k U] [TopologicalSpace U]
  [ContinuousAdd U] [ContinuousConstSMul k U]

/-- `W_n = {Σ_{i ∈ ℤ} aᵢ ζⁱ | aᵢ ∈ U'_n, aᵢ → 0 as i → -∞}` for a filtration `F n = U'_n` of a
topological module `U'`; `a i` is the coefficient of `ζⁱ`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§2.9.6, (33).
Catalogue: rt-con-spaces-wk-w-operator. -/
def wSpace (F : ℕ → Submodule k U) (n : ℕ) : Submodule k (ℤ → U) where
  carrier := {a | (∀ i, a i ∈ F n) ∧ Tendsto a atBot (𝓝 0)}
  add_mem' ha hb := ⟨fun i => add_mem (ha.1 i) (hb.1 i), by
    have h := ha.2.add hb.2; rwa [add_zero] at h⟩
  zero_mem' := ⟨fun _ => zero_mem _, tendsto_const_nhds⟩
  smul_mem' c _ ha := ⟨fun i => Submodule.smul_mem _ c (ha.1 i), by
    have h := ha.2.const_smul c; rwa [smul_zero] at h⟩

/-- `W = ⋃ₙ W_n`, the union (supremum) of the spaces `W_n`.
See more: Beilinson–Drinfeld, *Quantization of Hitchin's integrable system and Hecke eigensheaves*,
§2.9.6, (33).
Catalogue: rt-con-spaces-wk-w-operator. -/
def wUnion (F : ℕ → Submodule k U) : Submodule k (ℤ → U) := ⨆ n, wSpace F n

end FeiginFrenkel

namespace FreeField

variable (K : Type*) [Field K] (σ : Type*)

/-- The modes `a*_{α,n}`, `n ≤ 0`, of the Weyl algebra `A_𝔤`; `(α, j)` gives `a*_{α,-j}`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.2, p. 149, prose.
Catalogue: rt-not-notation-y-fields-spanning-preimage-tloc. -/
def aStarModes : Set (LoopWeylAlgebra K σ) :=
  Set.range fun p : σ × ℕ => LoopWeylAlgebra.gen K (.inr (p.1, -(p.2 : ℤ)))

/-- `P(a*_{α,n})` for a polynomial `P` whose variable `(α, j)` is `a*_{α,-j}`: the `a*`-modes
commute pairwise (relation `same`), so `P` is evaluated in the commutative subalgebra they generate.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.2, p. 149, prose.
Catalogue: rt-not-notation-y-fields-spanning-preimage-tloc. -/
def aStarEval (P : MvPolynomial (σ × ℕ) K) : LoopWeylAlgebra K σ :=
  have hcomm : ∀ a ∈ aStarModes K σ, ∀ b ∈ aStarModes K σ, a * b = b * a := by
    rintro _ ⟨p, rfl⟩ _ ⟨q, rfl⟩
    simp only [LoopWeylAlgebra.gen, ← map_mul]
    exact RingQuot.mkAlgHom_rel K (LoopWeylAlgebra.Rel.same _ _ rfl)
  have := Algebra.isMulCommutative_adjoin K hcomm
  (aeval (R := K) (S₁ := Algebra.adjoin K (aStarModes K σ))
    (fun p => ⟨_, Algebra.subset_adjoin ⟨p, rfl⟩⟩) P : LoopWeylAlgebra K σ)

variable {K σ}

/-- The state `P(a*_{α,n}) a_{β,-1}|0⟩ ∈ M_𝔤` (`n ≤ 0`) whose field `Y(Pa_{β,-1}, z)` is
`:R(a*(z), ∂a*(z), …) a_β(z):`; the variable `(α, j)` of `P` is `a*_{α,-j}`, i.e.
`∂_z^j a*_α(z)/j!`. `M_𝔤` is the Canon's `LoopWeylAlgebra.FockModule K σ`.
See more: Frenkel, *Langlands correspondence for loop groups*, §5.5.2, p. 149, prose.
Catalogue: rt-not-notation-y-fields-spanning-preimage-tloc. -/
def vectorFieldState (P : MvPolynomial (σ × ℕ) K) (β : σ) : LoopWeylAlgebra.FockModule K σ :=
  Submodule.Quotient.mk (aStarEval K σ P * LoopWeylAlgebra.gen K (.inl (β, -1)))

end FreeField
