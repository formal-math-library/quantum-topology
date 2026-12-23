import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Detection
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Picture.Pairing
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LoopOperator.Spanning
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.SignTwist
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Existence

/-!
# Skeins of the handlebody with zero pairings have zero traces at `A = -1`

A generic skein of the open standard handlebody whose bracket with every outer link is zero is, up
to every power of `T + 1`, a combination of loop monomials with fixed constant part. These pair to
zero with strands through the holes and squares among them, so by the detection for loop words the
trace of the skein at `A = -1` vanishes on all representations of the fundamental group.

## Main results

* `Canon.LoopOperator.exists_combinations`;
* `Canon.LoopOperator.traceForm_eq_zero_of_spaceBracket_eq_zero`.
-/

noncomputable section

open scoped Manifold ContDiff LaurentPolynomial MatrixGroups

namespace Canon.LoopOperator

open Skein Skein.SpaceBracket SkeinAlgebra Picture

variable {g : ℕ}

/-- Laurent polynomials at the formal parameter. -/
def toSeries : ℂ[T;T⁻¹] →+* PowerSeries ℂ :=
  LaurentPolynomial.eval₂ PowerSeries.C seriesParameter

lemma toSeries_T_add_one : toSeries (LaurentPolynomial.T 1 + 1) = PowerSeries.X := by
  simp [toSeries, coe_seriesParameter]

lemma constantCoeff_toSeries (p : ℂ[T;T⁻¹]) : PowerSeries.constantCoeff (toSeries p) =
    LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ) p := by
  have hu : Units.map (PowerSeries.constantCoeff (R := ℂ)).toMonoidHom seriesParameter = -1 :=
    Units.ext (by simp [coe_seriesParameter])
  induction p using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | C_mul_T n a =>
    simp only [toSeries, map_mul, LaurentPolynomial.eval₂_C, LaurentPolynomial.eval₂_T,
      PowerSeries.constantCoeff_C, RingHom.id_apply]
    rw [← hu, ← map_zpow]
    rfl

/-- The positive squares on given strands, as signed squares. -/
lemma strandSquares_eq {N k : ℕ} (l : List ℕ) (hl : ∀ p ∈ l, p + 1 < N) :
    strandSquares N k l hl = signedSquareWord k
      (l.pmap (fun p (h : p + 1 < N) => ((⟨N - 2 - p, by omega⟩ : Fin (N - 1)), true)) hl) := by
  refine (List.map_injective_iff (f := Prod.map Fin.val id)).2
    (Function.Injective.prodMap Fin.val_injective fun _ _ => id) ?_
  rw [strandSquares_map_val, signedSquareWord_map_val, outerSquares, squareLevels,
    Picture.signedSquareLevels]
  clear k
  induction l with
  | nil => rfl
  | cons p l ih => simp [ih fun q hq => hl q (List.mem_cons_of_mem _ hq)]

/-- Inverse elements have equal traces. -/
lemma slTrace_map_inv {G : Type*} [Group G] (ρ : G →* SL(2, ℂ)) (x : G) :
    slTrace (ρ x⁻¹) = slTrace (ρ x) := by
  simp only [slTrace, map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two,
    Matrix.trace_fin_two]
  simp [add_comm]

/-- A generic skein of the handlebody with zero outer brackets gives combinations of loop words
pairing to zero to every order whose constant terms are fixed and give its trace at `A = -1`. -/
theorem exists_combinations
    {w : SkeinModule (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹] genericParameter}
    (hw : ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image
        (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
      spaceBracket _ (SkeinModule.unionMap _ _
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])
        K hK w) = 0) :
    ∃ (J : Type) (_ : Fintype J) (k : J → ℕ) (S : ∀ j, Fin (k j) → Finset (Fin g)) (c₀ : J → ℂ),
      (∀ M : ℕ, ∃ (I : Type) (_ : Fintype I) (k' : I → ℕ)
        (S' : ∀ i, Fin (k' i) → Finset (Fin g)) (c : J → PowerSeries ℂ) (c' : I → PowerSeries ℂ),
        (∀ j, PowerSeries.constantCoeff (c j) = c₀ j) ∧
          (∀ i, PowerSeries.constantCoeff (c' i) = 0) ∧
          ∀ n l hl, PowerSeries.X ^ M ∣
            ∑ j, c j * squarePairing (S j) n l hl + ∑ i, c' i * squarePairing (S' i) n l hl) ∧
      ∀ rep : FundamentalGroup (standardHandlebodyUnion [g]) (HandlebodyGates.mark g 0) →*
          SL(2, ℂ),
        traceForm rep (standardHandlebodyOrientation [g])
          (SkeinModule.coeffMap (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ))
            (map_eval₂_genericParameter _ (-1 : ℂˣ)) w) =
          ∑ j, c₀ j * ∏ a, -slTrace (rep (((S j a).sort (· ≤ ·)).map generator).prod) := by
  set f : ℂ[T;T⁻¹] →+* ℂ := LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ)
  set h : ℂ[T;T⁻¹] := LaurentPolynomial.T 1 + 1 with hh
  obtain ⟨y, hy, r, hr, rfl⟩ := Submodule.mem_sup.1
    (top_le_span_mk_loopLink_sup (g := g) 1 (Submodule.mem_top (x := w)))
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy
  rw [pow_one, Submodule.ideal_span_singleton_smul,
    Submodule.mem_smul_pointwise_iff_exists] at hr
  obtain ⟨w₁, -, rfl⟩ := hr
  refine ⟨c.support, inferInstance, fun j => j.1.1, fun j => j.1.2, fun j => f (c j.1),
    fun M => ?_, fun rep => ?_⟩
  · obtain ⟨y₁, hy₁, r₁, hr₁, rfl⟩ := Submodule.mem_sup.1
      (top_le_span_mk_loopLink_sup (g := g) M (Submodule.mem_top (x := w₁)))
    obtain ⟨c₁, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hy₁
    refine ⟨c₁.support, inferInstance, fun i => i.1.1, fun i => i.1.2,
      fun j => toSeries (c j.1), fun i => PowerSeries.X * toSeries (c₁ i.1),
      fun j => constantCoeff_toSeries _, fun i => by simp, fun n l hl => ?_⟩
    set bs := l.pmap (fun p (h : p + 1 < ∑ i, n i) =>
      ((⟨(∑ i, n i) - 2 - p, by omega⟩ : Fin ((∑ i, n i) - 1)), true)) hl with hbs
    set Φ := (spaceBracket (genericParameter : ℂ[T;T⁻¹]ˣ)).comp (SkeinModule.unionMap _ _
      (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
      Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])
      (outerLink n bs) (disjoint_outerLink n bs)) with hΦ
    have hmk : ∀ x : Σ k, Fin k → Finset (Fin g), toSeries (Φ (SkeinModule.mk
        (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹] genericParameter (loopLink x.2))) =
        squarePairing x.2 n l hl := fun x => by
      simp only [hΦ, LinearMap.comp_apply]
      rw [pairing_loopLink x.2 n genericParameter bs, ClosureTrace.map_axisTrace,
        ClosureTrace.map_bracketMatrix, squarePairing, strandSquares_eq,
        show Units.map (toSeries : ℂ[T;T⁻¹] →* PowerSeries ℂ) genericParameter = seriesParameter
          from map_eval₂_genericParameter _ seriesParameter]
    have hr' : h ^ M ∣ Φ r₁ := by
      have h' := Submodule.mem_map_of_mem (f := Φ) hr₁
      rw [Submodule.map_smul'', Ideal.span_singleton_pow] at h'
      exact Ideal.mem_span_singleton.1 (Submodule.smul_le.2 (fun a ha b _ => by
        rw [smul_eq_mul]; exact Ideal.mul_mem_right _ _ ha) h')
    have h0 := hw (outerLink n bs) (disjoint_outerLink n bs)
    rw [← LinearMap.comp_apply, ← hΦ, map_add, map_smul, map_add, smul_eq_mul] at h0
    have h1 := congrArg toSeries h0
    simp only [map_add, map_mul, map_zero, Finsupp.sum, map_sum, map_smul, smul_eq_mul, hmk]
      at h1
    have hX : toSeries (LaurentPolynomial.T 1) + toSeries 1 = PowerSeries.X := by
      rw [← map_add, toSeries_T_add_one]
    have h2 : PowerSeries.X ^ M ∣ PowerSeries.X * toSeries (Φ r₁) := by
      have h3 := map_dvd toSeries hr'
      rw [map_pow, hh, toSeries_T_add_one] at h3
      exact dvd_mul_of_dvd_right h3 _
    have e : (∑ j : c.support, toSeries (c j.1) * squarePairing j.1.2 n l hl) +
        ∑ i : c₁.support, PowerSeries.X * toSeries (c₁ i.1) * squarePairing i.1.2 n l hl =
        -(PowerSeries.X * toSeries (Φ r₁)) := by
      rw [Finset.sum_coe_sort c.support fun x => toSeries (c x) * squarePairing x.2 n l hl,
        Finset.sum_coe_sort c₁.support fun x =>
          PowerSeries.X * toSeries (c₁ x) * squarePairing x.2 n l hl]
      simp only [mul_assoc, ← Finset.mul_sum]
      linear_combination h1 - (∑ i ∈ c₁.support, toSeries (c₁ i) * squarePairing i.2 n l hl +
        toSeries (Φ r₁)) * hX
    rw [e]
    exact dvd_neg.2 h2
  · rw [map_add, map_smulₛₗ _ h, show f h = 0 by simp [f, h], zero_smul, add_zero, Finsupp.sum,
      ← Finset.sum_coe_sort c.support, map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smulₛₗ, SkeinModule.coeffMap_mk, map_smul, traceForm_mk, smul_eq_mul]
    congr 1
    obtain ⟨h', hS⟩ := loopRepresents_loopLink j.1.2
    rw [linkTrace_eq_prod _ _ hS]
    simp only [slTrace_map_inv]
    exact Fintype.prod_equiv (finCongr h') _ _ fun i => rfl

/-- The ordered list of a subset of an initial segment, as a filter. -/
lemma sort_eq_filter_finRange (s : Finset (Fin g)) :
    s.sort (· ≤ ·) = (List.finRange g).filter fun e => e ∈ s := by
  refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Finset.pairwise_sort _ _)
    ((List.pairwise_le_finRange g).filter _) ?_
  refine (List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)
    ((List.nodup_finRange g).filter _)).2 fun x => by simp

/-- A generic skein of the open standard handlebody whose brackets with all outer links vanish
has zero trace at `A = -1` on every representation of the fundamental group. -/
theorem traceForm_eq_zero_of_spaceBracket_eq_zero
    (w : SkeinModule (standardHandlebodyOrientation [g]) ℂ[T;T⁻¹] genericParameter)
    (hw : ∀ (K : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (hK : Disjoint K.image
        (Set.range (Subtype.val : standardHandlebodyUnion [g] → EuclideanSpace ℝ (Fin 3)))),
      spaceBracket _ (SkeinModule.unionMap _ _
        (contMDiff_subtype_val (I := 𝓡 3) (U := standardHandlebodyUnion [g]))
        Subtype.val_injective (isOrientationPreserving_standardHandlebodyOrientation [g])
        K hK w) = 0)
    (y : standardHandlebodyUnion [g])
    (rep : FundamentalGroup (standardHandlebodyUnion [g]) y →* SL(2, ℂ)) :
    traceForm rep (standardHandlebodyOrientation [g])
      (SkeinModule.coeffMap (LaurentPolynomial.eval₂ (RingHom.id ℂ) (-1 : ℂˣ))
        (map_eval₂_genericParameter _ (-1 : ℂˣ)) w) = 0 := by
  have hbase : ∀ u : SkeinModule (standardHandlebodyOrientation [g]) ℂ (-1),
      traceForm rep (standardHandlebodyOrientation [g]) u = traceForm
        (rep.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
          (PathConnectedSpace.somePath (HandlebodyGates.mark g 0) y)).toMonoidHom)
        (standardHandlebodyOrientation [g]) u := fun u => by
    induction u using SkeinModule.induction_on with
    | h0 => simp
    | hadd a b ha hb => simp only [map_add, ha, hb]
    | hmk r L =>
      obtain ⟨γ, hγ⟩ := exists_loopRepresents_curve L (HandlebodyGates.mark g 0)
      rw [map_smul, map_smul, traceForm_mk, traceForm_mk, linkTrace_eq_prod _ _ hγ,
        linkTrace_eq_prod _ _ fun i => (hγ i).mulEquivOfPath
          (PathConnectedSpace.somePath (HandlebodyGates.mark g 0) y)]
      rfl
  rw [hbase]
  generalize rep.comp (FundamentalGroup.fundamentalGroupMulEquivOfPath
    (PathConnectedSpace.somePath (HandlebodyGates.mark g 0) y)).toMonoidHom = ρ
  obtain ⟨J, hJ, k, S, c₀, hpair, htr⟩ := exists_combinations hw
  rw [htr]
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · -- without holes the loops are circles, paired with no strands
    obtain ⟨I, hI, k', S', c, c', hc, hc', hdvd⟩ := hpair 1
    have h1 := PowerSeries.X_dvd_iff.1 (by simpa using hdvd (fun e => e.elim0) [] (by simp))
    simp only [map_add, map_sum, map_mul, hc, hc', zero_mul, Finset.sum_const_zero,
      add_zero] at h1
    refine Eq.trans (Finset.sum_congr rfl fun j _ => congrArg (c₀ j * ·) ?_) h1
    have hgen : ∀ a : Fin (k j), ((S j a).sort (· ≤ ·)).map generator = [] := fun a => by
      simp [Finset.eq_empty_of_isEmpty (S j a)]
    simp only [hgen, List.prod_nil, map_one]
    have hword : loopWord (S j) (fun e : Fin 0 => e.elim0) ++
        strandSquares (∑ i, Fin.elim0 i) (k j) [] (by simp) = [] := by
      simp [loopWord, loopLevels, strandSquares, outerSquares, squareLevels]
    have hv : PowerSeries.constantCoeff (seriesParameter : PowerSeries ℂ) = -1 := by
      simp [coe_seriesParameter]
    have hv' : PowerSeries.constantCoeff (↑seriesParameter⁻¹ : PowerSeries ℂ) = -1 := by
      have h := congrArg PowerSeries.constantCoeff seriesParameter.inv_mul
      rw [map_mul, hv, map_one] at h
      linear_combination -h
    rw [squarePairing, hword, ClosureTrace.axisTrace]
    simp only [ClosureTrace.bracketMatrix, MelvinMorton.wordMatrix, List.map_nil, List.prod_nil,
      Matrix.one_apply_eq, mul_one]
    rw [← Fintype.sum_pow
        (fun u => (QHolonomicity.Loops.turnWeight seriesParameter u : PowerSeries ℂ)),
      Fintype.sum_bool, map_pow, map_add]
    simp [QHolonomicity.Loops.turnWeight, slTrace, hv, hv']
    norm_num
  · have h := traceCombination_eq_zero_of_squarePairing k S c₀ hg
      (fun M => by
        obtain ⟨I, hI, k', S', c, c', hc, hc', hdvd⟩ := hpair M
        exact ⟨I, hI, k', S', c, c', hc, hc', fun n l hl _ => hdvd n l hl⟩)
      (fun e => Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv
        (ρ (generator e) : Matrix (Fin 2) (Fin 2) ℂ))
      fun e => by
        rw [Matrix.coe_reindexAlgEquiv, Matrix.det_reindex_self]
        exact (ρ (generator e)).2
    rw [← h, traceCombination]
    refine Finset.sum_congr rfl fun j _ => congrArg (c₀ j * ·)
      (Finset.prod_congr rfl fun a _ => congrArg Neg.neg ?_)
    have e : (((List.finRange g).filter fun e => e ∈ S j a).map fun e =>
        Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv
          (ρ (generator e) : Matrix (Fin 2) (Fin 2) ℂ)).prod =
        Matrix.reindexAlgEquiv ℂ ℂ finTwoEquiv
          (ρ (((S j a).sort (· ≤ ·)).map generator).prod : Matrix (Fin 2) (Fin 2) ℂ) := by
      rw [sort_eq_filter_finRange, map_list_prod ρ, List.map_map,
        show ∀ L : List (SL(2, ℂ)), ((L.prod : SL(2, ℂ)) : Matrix (Fin 2) (Fin 2) ℂ) =
          (L.map fun A : SL(2, ℂ) => (A : Matrix (Fin 2) (Fin 2) ℂ)).prod from fun L => by
          induction L with
          | nil => simp
          | cons A L ih => simp [ih],
        List.map_map, map_list_prod, List.map_map]
      rfl
    rw [e, slTrace, Matrix.coe_reindexAlgEquiv]
    simp [Matrix.trace, Matrix.reindex_apply, Fin.sum_univ_two, add_comm,
      show finTwoEquiv.symm false = 0 from rfl, show finTwoEquiv.symm true = 1 from rfl]

end Canon.LoopOperator
