import Canon.NumberTheory.MultipleZeta.Basic
import Canon.Algebra.Lie.BakerCampbellHausdorff
import Canon.Topology.Knot.Kontsevich.KZ
import Canon.Topology.Knot.Kontsevich.QTangle
import Canon.CategoryTheory.Monoidal.Braided.Coboundary
import Mathlib.Algebra.SkewMonoidAlgebra.Basic
import Mathlib.Algebra.Lie.Solvable

noncomputable section

open Filter Topology

section LieInstance

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FreeLieAlgebra

variable (R : Type*) [CommRing R] (X : Type*)

/-- The second commutant `L'' = [[L, L], [L, L]]` of the completed free Lie algebra: the series
each of whose homogeneous parts lies in the image, under the canonical map into the free
associative algebra, of the second derived ideal of the free Lie algebra. It is a Lie subalgebra
of `Â`.
See more: cdm-vassiliev-book, §10.2.21, unnumbered (p. 298).
Catalogue: qt-def-the-second-commutant-l-of-the-free-lie-algebra-l. -/
def secondCommutant : LieSubalgebra R (FreeAlgebra.powerSeriesCompletion R X) where
  carrier := {f | ∀ n, PowerSeries.coeff n (f : PowerSeries (FreeAlgebra R X)) ∈
    (LieAlgebra.derivedSeries R (FreeLieAlgebra R X) 2 : LieSubalgebra R (FreeLieAlgebra R X)).map
      (lift R (FreeAlgebra.ι R) : FreeLieAlgebra R X →ₗ⁅R⁆ FreeAlgebra R X)}
  add_mem' {f g} hf hg n := by
    simpa only [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      AddMemClass.coe_add, map_add, LieSubalgebra.mem_map, LieIdeal.mem_toLieSubalgebra] using
      add_mem (hf n) (hg n)
  zero_mem' n := by
    simp only [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      ZeroMemClass.coe_zero, map_zero, zero_mem]
  smul_mem' r f hf n := by
    simpa only [LieAlgebra.derivedSeriesOfIdeal_succ, LieAlgebra.derivedSeriesOfIdeal_zero,
      SetLike.val_smul, LinearMap.map_smul_of_tower, LieSubalgebra.mem_map,
      LieIdeal.mem_toLieSubalgebra] using LieSubalgebra.smul_mem _ r (hf n)
  lie_mem' {f g} hf hg n := by
    rw [LieRing.of_associative_ring_bracket, Subalgebra.coe_sub, Subalgebra.coe_mul,
      Subalgebra.coe_mul, map_sub, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      ← Finset.Nat.sum_antidiagonal_swap (f := fun p => PowerSeries.coeff p.1
        (g : PowerSeries (FreeAlgebra R X)) * PowerSeries.coeff p.2 (f : PowerSeries _)),
      ← Finset.sum_sub_distrib]
    refine sum_mem fun p _ => ?_
    simpa only [Prod.fst_swap, Prod.snd_swap, LieRing.of_associative_ring_bracket] using
      LieSubalgebra.lie_mem _ (hf p.1) (hg p.2)

/-- The iterated bracket `C^l_k = ad_B^{k-1} ad_A^{l-1} [A, B]` in the completed free Lie algebra
`L` on `A = ι 0`, `B = ι 1`, for `k, l ≥ 1`.
See more: cdm-vassiliev-book, §10.2.21, unnumbered (p. 298).
Catalogue: qt-not-shorthand-n-and-c-l-k-for-the-degree-7-log-associator-formul. -/
def iteratedAdBracket (l k : ℕ+) : completion ℂ (Fin 2) :=
  let g : Fin 2 → completion ℂ (Fin 2) := fun i =>
    ⟨FreeAlgebra.toCompletion ℂ (Fin 2) (FreeAlgebra.ι ℂ i), fun n => by
      rw [FreeAlgebra.toCompletion_ι, PowerSeries.coeff_monomial]
      split_ifs
      · exact ⟨of ℂ i, lift_of_apply _ _⟩
      · exact zero_mem _⟩
  (LieAlgebra.ad ℂ _ (g 1) ^ ((k : ℕ) - 1)) ((LieAlgebra.ad ℂ _ (g 0) ^ ((l : ℕ) - 1)) ⁅g 0, g 1⁆)

end FreeLieAlgebra

end LieInstance

namespace NoncommPowerSeries

/-- A monomial in `A = 0`, `B = 1` is convergent when it is `1` or starts with `A` and ends with
`B`; otherwise (`¬ IsConvergentMonomial w`) it is divergent.
See more: cdm-vassiliev-book, Definition 10.2.2.
Catalogue: qt-def-convergent-divergent-monomial-in-the-drinfeld-associator-exp. -/
def IsConvergentMonomial (w : FreeMonoid (Fin 2)) : Prop :=
  w = 1 ∨ (w.toList.head? = some 0 ∧ w.toList.getLast? = some 1)

/-- `Â_conv`: the series of `ℂ⟨⟨A, B⟩⟩` whose coefficient vanishes on every divergent monomial
(the degreewise span of the convergent monomials).
See more: cdm-vassiliev-book, §10.2.5, unnumbered Definition.
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
def convergentSubspace : Submodule ℂ (FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) where
  carrier := {f | ∀ w, ¬ IsConvergentMonomial w → (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (PowerSeries.coeff w.length (f : PowerSeries (FreeAlgebra ℂ (Fin 2))))).coeff w = 0}
  add_mem' hf hg w hw := by
    simp only [AddMemClass.coe_add, map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, hf w hw, hg w hw, add_zero]
  zero_mem' w _ := by
    simp only [ZeroMemClass.coe_zero, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
  smul_mem' c f hf w hw := by
    simp only [SetLike.val_smul, LinearMap.map_smul_of_tower, map_smul, MonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, hf w hw, smul_eq_mul, mul_zero]

/-- `Â_div`: the series of `ℂ⟨⟨A, B⟩⟩` whose coefficient vanishes on every convergent monomial
(the degreewise span of the divergent monomials).
See more: cdm-vassiliev-book, §10.2.5, unnumbered Definition.
Catalogue: qt-def-the-subspaces-conv-and-div-of-convergent-and-divergent-monom. -/
def divergentSubspace : Submodule ℂ (FreeAlgebra.powerSeriesCompletion ℂ (Fin 2)) where
  carrier := {f | ∀ w, IsConvergentMonomial w → (FreeAlgebra.equivMonoidAlgebraFreeMonoid
    (PowerSeries.coeff w.length (f : PowerSeries (FreeAlgebra ℂ (Fin 2))))).coeff w = 0}
  add_mem' hf hg w hw := by
    simp only [AddMemClass.coe_add, map_add, MonoidAlgebra.coeff_add, Finsupp.coe_add,
      Pi.add_apply, hf w hw, hg w hw, add_zero]
  zero_mem' w _ := by
    simp only [ZeroMemClass.coe_zero, map_zero, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply]
  smul_mem' c f hf w hw := by
    simp only [SetLike.val_smul, LinearMap.map_smul_of_tower, map_smul, MonoidAlgebra.coeff_smul,
      Finsupp.coe_smul, Pi.smul_apply, hf w hw, smul_eq_mul, mul_zero]

/-- The linear map `j : Â₀[α, β] → Â₀`, `j (β^p M α^q) = B^p M A^q`, on `(Â₀[β])[α]`.
See more: cdm-vassiliev-book, 10.2.6, Definition of the linear map f.
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
def sandwich : Polynomial (Polynomial (FreeAlgebra ℂ (Fin 2))) →ₗ[ℂ] FreeAlgebra ℂ (Fin 2) :=
  Polynomial.lsum fun q => (LinearMap.mulRight ℂ (FreeAlgebra.ι ℂ 0 ^ q)).comp
    (Polynomial.lsum fun p => LinearMap.mulLeft ℂ (FreeAlgebra.ι ℂ 1 ^ p))

/-- The regularization map `f(Γ) = j(Γ(A - α, B - β))`, applied to each homogeneous part.
See more: cdm-vassiliev-book, 10.2.6, Definition of the linear map f.
Catalogue: qt-def-the-regularization-map-f-on-chha-bii. -/
def regularization :
    PowerSeries (FreeAlgebra ℂ (Fin 2)) →ₗ[ℂ] PowerSeries (FreeAlgebra ℂ (Fin 2)) :=
  let F := sandwich.comp (FreeAlgebra.lift ℂ ![Polynomial.C (Polynomial.C (FreeAlgebra.ι ℂ 0)) -
    Polynomial.X, Polynomial.C (Polynomial.C (FreeAlgebra.ι ℂ 1) - Polynomial.X)]).toLinearMap
  { toFun := fun Γ => PowerSeries.mk fun n => F (PowerSeries.coeff n Γ)
    map_add' := fun Γ Δ => by
      ext n; simp only [Nat.succ_eq_add_one, Nat.reduceAdd, map_add, PowerSeries.coeff_mk]
    map_smul' := fun c Γ => by
      ext n
      simp only [Nat.succ_eq_add_one, Nat.reduceAdd, LinearMap.map_smul_of_tower, map_smul,
        PowerSeries.coeff_mk, RingHom.id_apply] }

/-- `(A, B)^{(p, q)} = A^{p₁} B^{q₁} ⋯ A^{p_k} B^{q_k}` for multi-indices of length `k`.
See more: le-murakami-ohtsuki, §1.2, unnumbered.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
def multiIndexWord {k : ℕ} (p q : Fin k → ℕ) : FreeAlgebra ℂ (Fin 2) :=
  (List.ofFn fun i => FreeAlgebra.ι ℂ 0 ^ p i * FreeAlgebra.ι ℂ 1 ^ q i).prod

/-- `(p choose q) = ∏ᵢ (pᵢ choose qᵢ)` for multi-indices of length `k`.
See more: le-murakami-ohtsuki, §1.2, unnumbered.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
def multiIndexChoose {k : ℕ} (p q : Fin k → ℕ) : ℕ :=
  ∏ i, (p i).choose (q i)

end NoncommPowerSeries

namespace MultipleZeta

/-- `η(p; q) = ζ(1^{p₁-1}, q₁+1, …, 1^{p_k-1}, q_k+1)` for multi-indices of length `k`, and `0`
when some `pᵢ` or `qᵢ` is `0`.
See more: le-murakami-ohtsuki, §1.2, unnumbered.
Catalogue: qt-def-multi-index-notation-and-p-q-used-to-define-the-associator. -/
def eta {k : ℕ} (p q : Fin k → ℕ) : ℝ :=
  if (∃ i, p i = 0) ∨ (∃ i, q i = 0) then 0 else
    multipleZeta (List.ofFn fun i => List.replicate (p i - 1) 1 ++ [q i + 1]).flatten

/-- CDM's `η(p, q) = ζ(1^{q_l-1}, p_l+1, …, 1^{q₁-1}, p₁+1)`, i.e. LMO's `η` of the reversed and
swapped multi-indices (`0` when an entry is `0`).
See more: cdm-vassiliev-book, Proposition 10.2.13, formula (10.2.13.1).
Catalogue: qt-not-the-quantity-p-q. -/
def etaRev {k : ℕ} (p q : Fin k → ℕ) : ℝ :=
  eta (q ∘ Fin.rev) (p ∘ Fin.rev)

end MultipleZeta

namespace Asymptotics

/-- `x ∼ y` as `ε → 0⁺` with respect to the coefficient functionals `c i` (the coefficients of
the diagrams of a fixed basis): for each `i`, the coefficient `c i (x ε - y ε)` is `O(ε logᴺ ε)`
for some `N` depending on `i`.
See more: cdm-vassiliev-book, §10.3.8, unnumbered notation.
Catalogue: qt-not-asymptotic-equivalence-as-0. -/
def IsEquivalentUpToEpsLog {ι V : Type*} [AddCommGroup V] [Module ℂ V] (c : ι → V →ₗ[ℂ] ℂ)
    (x y : ℝ → V) : Prop :=
  ∀ i, ∃ N : ℕ, (fun ε => c i (x ε - y ε)) =O[𝓝[>] 0] fun ε => ε * Real.log ε ^ N

end Asymptotics

end
