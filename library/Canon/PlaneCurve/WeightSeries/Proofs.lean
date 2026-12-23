/-
Proof of the Euler-characteristic level of the Oblomkov–Rasmussen–Shende conjecture.
-/
import Canon.Lemmas.Braid.SphereClosure
import Canon.Lemmas.FurtherTheory.CompactSupportWeights.Basic
import Canon.Lemmas.PlaneCurve.LinkExists
import Canon.Lemmas.PlaneCurve.Multiplicity
import Canon.Lemmas.PlaneCurve.SmoothGerm
import Canon.Lemmas.PlaneCurve.WeightSeriesEval
import Canon.Lemmas.FurtherNotions.WeightFiltration.ComplexVariety.Agreement
import Canon.Lemmas.Soergel.InternalDegreeBound
import Canon.Lemmas.Soergel.Yified.ReducedEuler
import Canon.Lemmas.StatementNotions.CompactSupport.ProperPoints
import Canon.Lemmas.StatementNotions.CompactSupport.VarietyEuler
import Canon.Lemmas.StatementNotions.CompactSupport.WeightLevel
import Canon.PlaneCurve.WeightSeries.Proofs.CuspLink
import Canon.PlaneCurve.WeightSeries.Statements

/-!
# Proof of the Euler-characteristic level of the Oblomkov–Rasmussen–Shende conjecture

## Main results

* `Soergel.coeff_reducedPoincareSeries`: the coefficients of the Poincaré series of a word.
* `Soergel.eval_neg_one_coeff_reducedPoincareSeries`: at `t = -1` it is the reduced HOMFLY-PT
  series.
* `IncreasingFiltration.weightPolynomial_of_pure`: the weight polynomial of pure filtrations.
* `PlaneCurve.oblomkovShende_of_oblomkovRasmussenShende_proved`.
-/

open scoped Manifold
open LaurentPolynomial (T C)

namespace Soergel

/-- The series of a braid word is formed from the ranks: no default value is taken. -/
theorem coeff_reducedPoincareSeries {s : ℕ} (w : List (Fin (s - 1) × Bool)) (r : Fin s) (j : ℤ) :
    (reducedPoincareSeries ℚ s w r).coeff j = ∑ᶠ x : ℤ × ℤ,
      Module.finrank ℚ (reducedPiece ℚ s w r x.1 j x.2) •
        (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ)) := by
  rw [reducedPoincareSeries, HahnSeries.coeff_ofSuppBddBelow]

/-- At `t = -1` the Poincaré series of the reduced homology of a braid word at a base point is
the reduced HOMFLY-PT series of the closure of the braid. -/
theorem eval_neg_one_coeff_reducedPoincareSeries {s m : ℕ} (w : List (Fin (s - 1) × Bool))
    (r : Fin s)
    {K : Knot.Link 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3)) m.succ}
    {L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m.succ}
    (h : Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K)
    (hL : K.toSphere.Equivalent L) (j : ℤ) :
    LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((reducedPoincareSeries ℚ s w r).coeff j) = (Homfly.reducedSeries L).coeff j := by
  have hfin : (Function.support fun x : ℤ × ℤ =>
      Module.finrank ℚ (reducedPiece ℚ s w r x.1 j x.2) •
        (C (T x.1) * T x.2 : LaurentPolynomial (LaurentPolynomial ℤ))).Finite :=
    (finite_reducedPiece_support (k := ℚ) w r j).subset fun x hx hb => hx (by
      show Module.finrank ℚ (reducedPiece ℚ s w r x.1 j x.2) • _ = _
      rw [hb, finrank_bot, zero_smul])
  rw [← finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries w r h hL j,
    coeff_reducedPoincareSeries, map_finsum _ hfin]
  refine finsum_congr fun x => ?_
  rw [map_nsmul, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T, RingHom.id_apply]
  rcases Int.even_or_odd x.2 with he | he
  · rw [he.neg_one_zpow, Int.negOnePow_even _ he]
    simp
  · rw [he.neg_one_zpow, Int.negOnePow_odd _ he]
    simp

end Soergel

namespace IncreasingFiltration

/-- If the filtration of degree `i` jumps only at `i`, for every `i`, the weight polynomial is the
sum of the dimensions of the degrees `k` times `t^k`. -/
theorem weightPolynomial_of_pure {K : Type*} [Field K] {V : ℕ → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module K (V i)] (W : ∀ i, IncreasingFiltration K (V i))
    (h : ∀ i k, W i k = if k < i then ⊥ else ⊤) :
    weightPolynomial W = ∑ᶠ k : ℕ, (Module.finrank K (V k) : ℤ) • T (k : ℤ) := by
  have hd : ∀ i, Module.finrank K ((W i).gr i) = Module.finrank K (V i) := fun i => by
    have hb : (W i).below i = ⊥ := by
      rcases i with _ | j
      · rfl
      · exact (h (j + 1) j).trans (if_pos (Nat.lt_succ_self j))
    have hz : ((W i).below i).comap ((W i) i).subtype = ⊥ := by
      rw [hb, Submodule.comap_bot, Submodule.ker_subtype]
    exact ((Submodule.quotEquivOfEqBot _ hz).trans
      (LinearEquiv.ofTop _ ((h i i).trans (if_neg (lt_irrefl i))))).finrank_eq
  have ho : ∀ i k, k ≠ i → Module.finrank K ((W i).gr k) = 0 := fun i k hk => by
    refine @Module.finrank_zero_of_subsingleton _ _ _ _ _ _ ?_
    refine Submodule.Quotient.subsingleton_iff.2 ?_
    rcases Nat.lt_or_gt_of_ne hk with hlt | hgt
    · have h0 : W i k = ⊥ := (h i k).trans (if_pos hlt)
      refine eq_top_iff.2 fun x _ => ?_
      have hx : (x : V i) = 0 := (Submodule.mem_bot K).1 (h0.le x.2)
      rw [Submodule.mem_comap, Submodule.subtype_apply, hx]
      exact zero_mem _
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_lt (Nat.zero_lt_of_lt hgt)
      refine eq_top_iff.2 fun x _ => ?_
      show (x : V i) ∈ W i _
      rw [h, if_neg (by omega)]
      trivial
  let g : ℕ → ℕ × ℕ := fun k => (k, k)
  rw [weightPolynomial, ← finsum_mem_univ, finsum_mem_inter_support_eq' _ Set.univ (Set.range g)
    fun x hx => iff_of_true (Set.mem_univ x) ?_,
    finsum_mem_range (fun a b hab => congrArg Prod.fst hab)]
  · refine finsum_congr fun k => ?_
    rw [hd, Int.negOnePow_even _ ⟨(k : ℤ), by simp [g]⟩, Units.val_one, one_mul]
  · refine ⟨x.1, Prod.ext rfl ?_⟩
    by_contra hne
    refine hx ?_
    dsimp only
    rw [ho x.1 x.2 (Ne.symm hne), Nat.cast_zero, mul_zero, zero_smul]

end IncreasingFiltration

namespace PlaneCurve

open AlgebraicTopology

attribute [local instance] Module.Grassmannian.classicalTopology in
/-- The weights of `H^i` of a projective variety are at most `i`. -/
theorem _root_.Module.Grassmannian.weightFiltration_eq_top {V : Type} [AddCommGroup V]
    [Module ℂ V] [FiniteDimensional ℂ V] {a b : ℕ}
    (Z : Set (Module.Grassmannian ℂ V a × Module.Grassmannian ℂ V b))
    {hZ : Module.Grassmannian.IsZariskiClosedPair Z}
    {i k : ℕ} (h : i ≤ k) : Module.Grassmannian.weightFiltration Z hZ i k = ⊤ := by
  rw [FurtherNotions.weightFiltration_ofPair hZ]
  refine eq_top_iff.2 fun c _ => ?_
  change c ∈ ⨅ _, _
  simp only [Submodule.mem_iInf, LinearMap.mem_ker]
  intro r hr D
  obtain rfl : r = 0 := by omega
  have : IsEmpty D.Realisation := ⟨Quot.ind fun u => u.1.elim0⟩
  exact @Subsingleton.elim _
    ((isHomologyFinite_of_isEmpty (X := D.Realisation)).subsingleton_singularCohomologyB_rat
      (Nat.zero_le i)) _ _

/-- The prefactor `(a/q) (1 - q²)` of the series is `(a/q)^μ (1 - q²)` on the plain sum. -/
theorem single_mul_nestedWeightSeries (f : convergentSeries) :
    HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) * nestedWeightSeries f =
      HahnSeries.single (-(milnorNumber f : ℤ)) (C (T (milnorNumber f : ℤ))) *
        (1 - HahnSeries.single 2 1) * nestedWeightSum f (nestedWeightFiltration f) := by
  set A := HahnSeries.single (-1 : ℤ) (C (T 1) : LaurentPolynomial (LaurentPolynomial ℤ)) with hA
  set B := (1 - HahnSeries.single 2 1 : LaurentSeries (LaurentPolynomial (LaurentPolynomial ℤ)))
  rw [nestedWeightSeries, ← mul_assoc, mul_right_comm A B, hA, HahnSeries.single_mul_single,
    ← map_mul, ← LaurentPolynomial.T_add,
    show (-1 : ℤ) + (1 - (milnorNumber f : ℤ)) = -(milnorNumber f : ℤ) by ring,
    show (1 : ℤ) + ((milnorNumber f : ℤ) - 1) = milnorNumber f by ring]

/-- **The Euler-characteristic level of the Oblomkov–Rasmussen–Shende conjecture.**  Let
`f ∈ ℂ{x, y}` be reduced with `f(0) = 0` and `μ` its Milnor number, and let `𝔴` be the weight
polynomial of Deligne's weight filtration.  Let `R(a, q, t)` be
`(a/q)^μ (1 - q²) ∑ q^(2l) a^(2m) t^(m²) 𝔴(C^{[l ≤ l+m]})(t)` and `R₋(a, q)` be
`(a/q)^μ (1 - q²) ∑ q^(2l) (-a²)^m χ(C^{[l ≤ l+m]})`.

* `C^{[l ≤ l+m]}` is projective, and empty when `m` exceeds the multiplicity.
* Every complex variety `X`, a separated scheme of finite type over `ℂ`, has compactly supported
  cohomology and homology of finite type in the classical topology, with `χ_c(X) = χ(X)`; for
  Deligne's weight filtration of `H_c^*(X)`, `𝔴(-1) = χ_c(X) = χ(X)`, and `𝔴(t) = ∑ t^k b_k(X)`
  when `X` is proper and its cohomology is pure.
* For a projective variety with Deligne's filtration `𝔴(-1) = χ`, and `𝔴(t) = ∑ t^k b_k` when it
  is pure.
* `R(a, q, -1)` is `R₋(a, q)` coefficient by coefficient; for a smooth germ `R = 1 + a² t`, so
  that `W = R/(1 + a² t)` is `1`; the link of `y² = x³` is the right-handed trefoil, with
  `P̄ = a² q² + a² q⁻² - a⁴`.
* The link `L` of the singularity exists and is the closure of some braid word; for every such
  word and base point, the Poincaré series `P̄(a, q, t)` of the reduced triply graded homology has
  finite coefficients, bounded below in `q`, and `P̄(a, q, -1)` is the reduced HOMFLY-PT invariant
  of `L`; and if `(1 + a² t) P̄(a, q, t) = R(a, q, t)`, the conjecture, then
  `(1 - a²) P̄(L) = R₋(a, q)`, the identity of Oblomkov and Shende.

Route: the schemes are empty beyond the multiplicity by
`PlaneCurve.nestedPairs_eq_empty_of_order_lt`, they are projective by
`PlaneCurve.isZariskiClosedPair_nestedHilbertImage`, and a pure filtration leaves one term in each
degree. The evaluation of weight polynomials at `t = -1` is
`IncreasingFiltration.eval_neg_one_weightPolynomial`, with the finite type of the cohomology of a
Zariski closed set in a product of Grassmannians; of Deligne's theory of weights it uses only that
`H_c^i` has weights at most `i`, `FurtherTheory.compactSupportWeightFiltration_eq_top` and
`Module.Grassmannian.weightFiltration_eq_top`. The theorem `χ_c = χ` for varieties is
`StatementNotions.hasEulerCharacteristic_analyticPoints`: for an affine variety by the vanishing
Euler characteristic of the link at infinity, by Noether normalisation and induction, in place of
Sullivan's theorem on links; in general by inclusion and exclusion over affine opens. A proper
variety has compact space of points, so its `H_c` is its cohomology. A smooth germ has one ideal of
each colength, by `PlaneCurve.rank_quotient_maximalIdeal_pow_of_order_eq_one`; at every radius the
cusp cuts out a torus knot `T(3, 2)`, the right-handed trefoil; the link exists by
`PlaneCurve.exists_isSingularityLink` and is a closed braid by Alexander's theorem
`Braid.exists_isClosure_toSphere_equivalent`. The specialisation of the homology is the Euler
characteristic theorem for triply graded homology,
`Soergel.eulerCharacteristic_rouquierEH_mul_eq_homflyPT`, divided by the factor of the unknot: the
base point variable is injective and the exterior generator of the base point splits off, so
`Soergel.finsum_negOnePow_finrank_reducedPiece_eq_reducedSeries` holds for links and every base
point. The identity of Oblomkov and Shende is then the value at `t = -1` of the hypothesis. -/
theorem oblomkovShende_of_oblomkovRasmussenShende_proved (f : convergentSeries)
    (hf0 : MvPowerSeries.constantCoeff (f : MvPowerSeries (Fin 2) ℂ) = 0) (hf : Squarefree f) :
    (∀ l m : ℕ, (f : MvPowerSeries (Fin 2) ℂ).order < m → nestedPairs f l m = ∅) ∧
    (∀ l m : ℕ, Module.Grassmannian.IsZariskiClosedPair (nestedHilbertImage f l m (l + m))) ∧
    (∀ (X : AlgebraicGeometry.Scheme.{0}) (π : X ⟶ AlgebraicGeometry.Spec (.of ℂ))
        [AlgebraicGeometry.IsSeparated π] [AlgebraicGeometry.LocallyOfFiniteType π]
        [AlgebraicGeometry.QuasiCompact π],
      let M := AlgebraicGeometry.analyticPoints (CategoryTheory.Over.mk π)
      let Hc := fun i : ℕ => AlgebraicTopology.compactSupportCohomology ℚ M ℚ i
      (∀ i, FiniteDimensional ℚ (Hc i) ∧
        AlgebraicTopology.bettiNumber i M < Cardinal.aleph0) ∧
      (∃ N, ∀ i, N ≤ i → Subsingleton (Hc i) ∧ AlgebraicTopology.bettiNumber i M = 0) ∧
      (∑ᶠ i : ℕ, (-1) ^ i * (Module.finrank ℚ (Hc i) : ℤ) =
        AlgebraicTopology.eulerCharacteristic M) ∧
      let W := fun i : ℕ => FurtherTheory.compactSupportWeightFiltration π i
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1) (IncreasingFiltration.weightPolynomial W) =
          ∑ᶠ i : ℕ, (-1) ^ i * (Module.finrank ℚ (Hc i) : ℤ) ∧
        (AlgebraicGeometry.IsProper π → (∀ i k : ℕ, W i k = if k < i then ⊥ else ⊤) →
          IncreasingFiltration.weightPolynomial W =
            ∑ᶠ k : ℕ, ((AlgebraicTopology.bettiNumber k M).toNat : ℤ) • T (k : ℤ))) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (a b : ℕ)
        (Z : Set (Module.Grassmannian ℂ V a × Module.Grassmannian ℂ V b))
        (hZ : Module.Grassmannian.IsZariskiClosedPair Z),
      letI := Module.Grassmannian.classicalTopology ℂ V a
      letI := Module.Grassmannian.classicalTopology ℂ V b
      LaurentPolynomial.eval₂ (RingHom.id ℤ) (-1)
          (IncreasingFiltration.weightPolynomial (Module.Grassmannian.weightFiltration Z hZ)) =
          AlgebraicTopology.eulerCharacteristic Z ∧
        ((∀ i k : ℕ, Module.Grassmannian.weightFiltration Z hZ i k = if k < i then ⊥ else ⊤) →
          IncreasingFiltration.weightPolynomial (Module.Grassmannian.weightFiltration Z hZ) =
            ∑ᶠ k : ℕ, (Module.finrank ℚ (AlgebraicTopology.singularCohomologyB ℚ Z ℚ k) : ℤ) •
              T (k : ℤ))) ∧
    (∀ j : ℤ, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
        ((HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
          nestedWeightSeries f).coeff j) =
      (HahnSeries.single (-(milnorNumber f : ℤ)) (T (milnorNumber f : ℤ)) *
        (1 - HahnSeries.single 2 1) * nestedHilbertSeries f).coeff j) ∧
    ((f : MvPowerSeries (Fin 2) ℂ).order = 1 →
      HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) * nestedWeightSeries f =
        HahnSeries.C (1 + C (T 2) * T 1)) ∧
    (IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) Knot.rightTrefoil.toSphere ∧
      ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
        IsSingularityLink (X 1 ^ 2 - X 0 ^ 3) L → Homfly.reducedSeries L =
          HahnSeries.C (T 2) * (HahnSeries.single 2 1 + HahnSeries.single (-2) 1) -
            HahnSeries.C (T 4)) ∧
    (∃ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L) ∧
    ∀ (n : ℕ) (L : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) n.succ),
      IsSingularityLink f L →
      (∃ (s : ℕ) (w : List (Fin (s - 1) × Bool))
          (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ),
        Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K ∧ K.toSphere.Equivalent L) ∧
      ∀ (s : ℕ) (w : List (Fin (s - 1) × Bool))
          (K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n.succ) (r : Fin s),
        Braid.IsClosure (Braid.BraidGroup.mk s (FreeGroup.mk w)) K → K.toSphere.Equivalent L →
        (∀ j : ℤ, {x : ℤ × ℤ | Soergel.reducedPiece ℚ s w r x.1 j x.2 ≠ ⊥}.Finite) ∧
        (∀ a j t : ℤ, Module.Finite ℚ (Soergel.reducedPiece ℚ s w r a j t)) ∧
        BddBelow {j : ℤ | ∃ a t, Soergel.reducedPiece ℚ s w r a j t ≠ ⊥} ∧
        (∀ j : ℤ, LaurentPolynomial.eval₂ (RingHom.id (LaurentPolynomial ℤ)) (-1)
            ((Soergel.reducedPoincareSeries ℚ s w r).coeff j) =
          (Homfly.reducedSeries L).coeff j) ∧
        (HahnSeries.C (1 + C (T 2) * T 1) * Soergel.reducedPoincareSeries ℚ s w r =
            HahnSeries.single (-1 : ℤ) (C (T 1)) * (1 - HahnSeries.single 2 1) *
              nestedWeightSeries f →
          HahnSeries.C (1 - T 2) * Homfly.reducedSeries L =
            HahnSeries.single (-(milnorNumber f : ℤ)) (T (milnorNumber f : ℤ)) *
              (1 - HahnSeries.single 2 1) * nestedHilbertSeries f) := by
  have hW : ∀ l m i, ∃ k, nestedWeightFiltration f l m i k = ⊤ := fun l m i =>
    haveI := finite_truncation f (l + m)
    ⟨i, Module.Grassmannian.weightFiltration_eq_top (nestedHilbertImage f l m (l + m)) le_rfl⟩
  refine ⟨fun l m h => nestedPairs_eq_empty_of_order_lt h,
    fun l m => isZariskiClosedPair_nestedHilbertImage le_rfl,
    fun X π hs hf hq => ?_,
    fun V _ _ _ a b Z hZ => ⟨?_, IncreasingFiltration.weightPolynomial_of_pure _⟩,
    fun j => ?_, fun h => ?_,
    ⟨isSingularityLink_cusp_rightTrefoil, fun n L => reducedSeries_of_isSingularityLink_cusp⟩,
    exists_isSingularityLink hf.ne_zero hf0, fun n L _ => ⟨?_, fun s w K r hK hKL => ?_⟩⟩
  · have : AlgebraicGeometry.IsSeparated (CategoryTheory.Over.mk π).hom := hs
    have : AlgebraicGeometry.LocallyOfFiniteType (CategoryTheory.Over.mk π).hom := hf
    have : AlgebraicGeometry.QuasiCompact (CategoryTheory.Over.mk π).hom := hq
    obtain ⟨⟨N, hN⟩, hE⟩ := StatementNotions.hasEulerCharacteristic_analyticPoints
      (CategoryTheory.Over.mk π)
    obtain ⟨Nc, hNc, -⟩ := hE.2
    refine ⟨fun i => ⟨hE.1 i, (StatementNotions.bettiNumber_lt_aleph0_and_eq_zero hN i).1⟩,
      ⟨max N Nc, fun i hi => ⟨hNc i ((le_max_right _ _).trans hi),
        (StatementNotions.bettiNumber_lt_aleph0_and_eq_zero hN i).2
          ((le_max_left _ _).trans hi)⟩⟩,
      StatementNotions.finsum_finrank_eq_of_hasEulerCharacteristic hE,
      ⟨StatementNotions.eval_neg_one_weightPolynomial_of_hasEulerCharacteristic hE
          (fun i => FurtherTheory.compactSupportWeightFiltration π i)
          fun i => ⟨i, FurtherTheory.compactSupportWeightFiltration_eq_top π le_rfl⟩,
        fun hπ hpure => ?_⟩⟩
    have : AlgebraicGeometry.IsProper (CategoryTheory.Over.mk π).hom := hπ
    have := StatementNotions.SchemePoints.compactSpace_analyticPoints
      (X := CategoryTheory.Over.mk π)
    rw [IncreasingFiltration.weightPolynomial_of_pure _ hpure]
    exact finsum_congr fun k => by
      rw [StatementNotions.finrank_compactSupportCohomology_eq_bettiNumber hN k]
  · let _ := Module.Grassmannian.classicalTopology ℂ V a
    let _ := Module.Grassmannian.classicalTopology ℂ V b
    obtain ⟨N, hN⟩ := hZ.exists_isHomologyFinite
    have := fun i => hN.finite_singularCohomologyB_rat i
    rw [hN.eulerCharacteristic_eq_sum_finrank_rat,
      IncreasingFiltration.eval_neg_one_weightPolynomial _ N
        (fun i hi => hN.subsingleton_singularCohomologyB_rat hi)
        fun i => ⟨i, Module.Grassmannian.weightFiltration_eq_top Z le_rfl⟩]
  · rw [single_mul_nestedWeightSeries]
    exact eval_neg_one_nestedWeightSum_normalized _ hW _ j
  · rw [single_mul_nestedWeightSeries, milnorNumber_eq_zero_of_order_eq_one h, mul_assoc,
      one_sub_sq_mul_nestedWeightSum_of_order_eq_one h (nestedWeightFiltration f) fun l m k =>
        haveI := finite_truncation f (l + m)
        Module.Grassmannian.weightFiltration_eq_top _ (Nat.zero_le k)]
    simp
  · exact Braid.exists_isClosure_toSphere_equivalent L
  · refine ⟨Soergel.finite_reducedPiece_support w r,
      fun a j t => Soergel.moduleFinite_reducedPiece w r a j t,
      Soergel.bddBelow_reducedPiece_ne_bot w r,
      Soergel.eval_neg_one_coeff_reducedPoincareSeries w r hK hKL, fun h => ?_⟩
    rw [single_mul_nestedWeightSeries] at h
    refine oblomkovShende_identity_of_eval _ hW _ _ _
      (Soergel.eval_neg_one_coeff_reducedPoincareSeries w r hK hKL) fun j => ?_
    rw [← h, HahnSeries.C_apply, HahnSeries.coeff_single_zero_mul]

end PlaneCurve
