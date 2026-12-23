import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.MixedCompletion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SimpleLie.CentralWeight.EvenExpansion

/-!
# Approximants on the completed core with the mixed form

An element of the completion, in one leg, of the core that keeps track of a second lattice `U` is
a sum over `k` of combinations of the even monomials with coefficients divisible by `(q; q)_k`.
When elements of `U` have coefficients divisible by `(q; q)_κ` at the `(0, κ, 0)`, as those of the
mixed form have, its Cartan part has approximants. This is the part of Habiro and Lê, Sections
8.7 and 8.17, that the comparison of twist forms uses.

## Main statements

* `Canon.FormalQuantumGroup.exists_expansion_of_mem_mixedCompletion`: the expansion.
* `Canon.FormalQuantumGroup.exists_approximant_of_mem_mixedCompletion`: the approximants.
-/

noncomputable section

open PowerSeries
open scoped LaurentPolynomial
open LaurentPolynomial (T)

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {D : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [DecidableEq I] in
/-- In one leg a transmuted tensor has no tail. -/
theorem braidedBasis_one {ι : Type*} (e : ι → FormalQuantumGroup D.a d) (wt : ι → I →₀ ℤ)
    (J : Fin 1 → ι) : braidedBasis e wt J = rootLeg D.a d (0 : Fin 1) (e (J 0)) := by
  classical
  simp [braidedBasis, transmutedTensor_apply, legTensor_apply, weightTail, K_zero_eq_one,
    rootPlace_rootLeg]

/-- An element of the integral lattice is a combination with coefficients in `ℤ[v, v⁻¹]`. -/
theorem exists_eq_sum_of_mem_parameterSpan {M ι : Type*} [AddCommGroup M]
    [Module (PowerSeries ℂ) M] {e : ι → M} {x : M} (hx : x ∈ parameterSpan e) :
    ∃ b : ι →₀ ℤ[T;T⁻¹], x = b.sum fun i r ↦ parameterHom r • e i := by
  classical
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact ⟨Finsupp.single i 1, by simp⟩
  | zero => exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨b', rfl⟩ := hz
    exact ⟨b + b', (Finsupp.sum_add_index' (fun i ↦ by simp)
      fun i r r' ↦ by rw [map_add, add_smul]).symm⟩
  | smul c y _ hy =>
    obtain ⟨b, rfl⟩ := hy
    obtain ⟨_, c, rfl⟩ := c
    refine ⟨c • b, ?_⟩
    rw [Finsupp.sum_smul_index' fun i ↦ by simp, Subring.smul_def, Finsupp.smul_sum]
    simp [smul_smul]

omit [DecidableEq I] in
/-- An element of the completion in one leg is a sum over `k` of combinations of the family
whose coefficients are divisible by `(q; q)_k`, the partial sums lying in `U`. -/
theorem exists_expansion_of_mem_mixedCompletion {ι : Type*} {e : ι → FormalQuantumGroup D.a d}
    {wt : ι → I →₀ ℤ} {s : ι → PowerSeries ℂ} {U : AddSubgroup (RootPower D.a d 1)}
    {y : RootPower D.a d 1} (hy : y ∈ mixedCompletion (braidedCore e wt s 1) U) :
    ∃ a : ℕ → ι →₀ ℤ[T;T⁻¹],
      HasAdicSum (X : PowerSeries ℂ)
        (fun k ↦ (a k).sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (e J)) y ∧
      (∀ k J, qPochhammer (T 2) k ∣ a k J) ∧
      ∀ k, ((a k).sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (e J)) ∈ U := by
  classical
  obtain ⟨f, hf, hy⟩ := hy
  choose u hu huf using fun k ↦ (mem_mixedStep.1 (hf k)).1
  choose b hb using fun k ↦ exists_eq_sum_of_mem_parameterSpan (hu k).2
  let a : ℕ → ι →₀ ℤ[T;T⁻¹] := fun k ↦
    qPochhammer (T 2 : ℤ[T;T⁻¹]) k • (b k).equivMapDomain (Equiv.funUnique (Fin 1) ι)
  have ha : ∀ k, ((a k).sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (e J)) = f k :=
    fun k ↦ by
    rw [← huf k, hb k, rootPochhammer_eq_parameterHom, Finsupp.smul_sum,
      Finsupp.sum_smul_index' fun i ↦ by simp, Finsupp.sum_equivMapDomain]
    exact Finsupp.sum_congr fun J _ ↦ by
      simp [smul_smul, braidedBasis_one, Equiv.funUnique_apply]
  refine ⟨a, by simpa only [ha] using hy, fun k J ↦ ?_, fun k ↦ ha k ▸ (mem_mixedStep.1 (hf k)).2⟩
  simp [a]

open HabiroRing in
/-- **Approximants on the completed core**: `y` lies in the completion of the core in one leg
with the lattice `U`, whose elements have coefficients divisible by `(q; q)_κ`. -/
theorem exists_approximant_of_mem_mixedCompletion (h : IsStandardData D d w) {v : (HabiroRing ℤ)ˣ}
    (hv : (v : HabiroRing ℤ) = HabiroRing.q ℤ) {U : AddSubgroup (RootPower D.a d 1)}
    (hU : ∀ a : PBWIndex w →₀ ℤ[T;T⁻¹],
      (a.sum fun J r ↦ parameterHom r • rootLeg D.a d (0 : Fin 1) (evenMonomial D d w J)) ∈ U →
        ∀ κ, pbwScale D ((0, κ, 0) : PBWIndex w) ∣ a (0, κ, 0))
    {wt : PBWIndex w → I →₀ ℤ} {c : (Fin 1 → PBWIndex w) → PowerSeries ℂ}
    (hc : IsAdicNull (X : PowerSeries ℂ) c) {y : RootPower D.a d 1}
    (hyc : HasAdicSum (X : PowerSeries ℂ) (fun J ↦ c J • coreTensorBasis D d w h J) y)
    (hy : y ∈ mixedCompletion (braidedCore (evenMonomial D d w) wt (pbwScaleRoot D) 1) U) :
    ∃ g : ℕ → AddMonoidAlgebra (HabiroRing ℤ) (I →₀ ℤ),
      (∀ M, ∀ᶠ n in Filter.atTop, g (n + 1) - g n ∈ D.rootPochhammerIdeal (v ^ 2) M) ∧
      (∀ M, ∀ᶠ n in Filter.atTop, (X : PowerSeries (MvPolynomial I ℂ)) ^ M ∣
        cartanPart (fun J ↦ c fun _ ↦ J) - D.cartanSeries ℂ
          (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
            (seriesValue (constantCoeff_parameterHom_T 1)) (g n))) ∧
      ∀ x M, ∀ᶠ n in Filter.atTop, (X : PowerSeries ℂ) ^ M ∣
        cartanEval (fun i ↦ ((D.d i * (x - D.weylVector) i : ℤ) : ℂ))
            (cartanPart fun J ↦ c fun _ ↦ J) -
          D.weightValue (rootParameter ℂ) x
            (AddMonoidAlgebra.mapRingHom (I →₀ ℤ)
              (seriesValue (constantCoeff_parameterHom_T 1)) (g n)) := by
  obtain ⟨a, ha, h1, haU⟩ := exists_expansion_of_mem_mixedCompletion hy
  exact exists_approximant_cartanPart h hv hc hyc ha (fun k κ ↦ h1 k _) fun k κ ↦ by
    rw [← pbwScale_cartan (w := w)]
    exact hU (a k) (haU k) κ

end Canon.FormalQuantumGroup

end
