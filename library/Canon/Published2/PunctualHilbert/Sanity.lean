import Canon.PlaneCurve.HilbertSeries.Sanity
import Canon.Published2.PunctualHilbert
import Mathlib.Algebra.Module.SpanRankOperations

/-!
# Tests for the strata of the punctual Hilbert schemes

The strata are those of the generating series of the library, which count the generators of an
ideal `I` by the dimension of `I/𝔪I`, and each point lies in exactly one of them.  On a smooth germ
every ideal of finite colength has one generator; the maximal ideal of a node needs two.
-/

namespace Published2.PunctualHilbert.Tests

open Module PlaneCurve

/-- The ring structure of the local ring of a germ, named for a shorter instance search. -/
noncomputable local instance (f : convergentSeries) : CommRing (LocalRing f) :=
  Ideal.Quotient.commRing _

variable {f : convergentSeries} {l : ℕ} {I : Ideal (LocalRing f)}

/-- The ideals of finite colength are finitely generated. -/
theorem fg_of_rank_eq (hI : Module.rank ℂ (LocalRing f ⧸ I) = l) : I.FG := by
  have hle : maximalIdeal f ^ l ≤ I := maximalIdeal_pow_le_of_rank_eq hI
  have := finite_truncation f l
  have h0 : Module.Free ℂ (LocalRing f ⧸ maximalIdeal f ^ l) := Module.Free.of_divisionRing ℂ _
  have h1 : Module.Finite ℂ (LocalRing f ⧸ maximalIdeal f ^ l) := by
    rw [← Module.rank_lt_aleph0_iff, ← rank_quotient_truncate le_rfl]
    exact Module.rank_lt_aleph0 ℂ _
  have h2 : IsNoetherian (LocalRing f) (LocalRing f ⧸ maximalIdeal f ^ l) :=
    isNoetherian_of_tower ℂ inferInstance
  refine Submodule.fg_of_fg_map_of_fg_inf_ker (Submodule.mkQ (maximalIdeal f ^ l))
    (IsNoetherian.noetherian _) ?_
  rw [Submodule.ker_mkQ, inf_eq_right.2 hle]
  exact Ideal.FG.pow (Ideal.FG.map (Submodule.fg_span (Set.toFinite {X 0, X 1})) _)

/-- By Nakayama's lemma the minimal number of generators of `I` is the dimension of `I/𝔪I`. -/
theorem spanFinrank_eq (hI : I.FG) : I.spanFinrank = generatorCount f I := by
  by_cases hf : PlaneCurve.Sanity.constant f = 0
  · obtain ⟨hloc, hmax⟩ := PlaneCurve.Sanity.isLocalRing_localRing hf
    have h1 : finrank ℂ (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)) = 1 := by
      rw [← hmax, finrank, NestedHilbertSanity.rank_quotient_maximalIdeal hf, Cardinal.one_toNat]
    let _ : Field (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)) :=
      Ideal.Quotient.field _
    have h2 : Module.Free (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f))
        (I ⧸ (IsLocalRing.maximalIdeal (LocalRing f) • ⊤ : Submodule (LocalRing f) I)) :=
      Module.Free.of_divisionRing _ _
    have h3 : Module.Free ℂ (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)) :=
      Module.Free.of_divisionRing ℂ _
    rw [IsLocalRing.spanFinrank_eq_finrank_quotient I hI, generatorCount, hmax,
      ← finrank_mul_finrank ℂ (LocalRing f ⧸ IsLocalRing.maximalIdeal (LocalRing f)), h1, one_mul]
  · have := HilbertSeriesSanity.subsingleton_localRing hf
    rw [Submodule.spanFinrank_subsingleton, generatorCount]
    exact finrank_zero_of_subsingleton.symm

/-- The strata are those over which the series of the germ sums Euler characteristics. -/
theorem generatorStratum_eq (f : convergentSeries) (l k : ℕ) :
    generatorStratum f l k = PlaneCurve.generatorStratum f l k := by
  ext W
  constructor
  · rintro ⟨I, hI, hW, hk⟩
    refine ⟨(I, I), ⟨le_rfl, Ideal.mul_le_right, hI, hI⟩, hW, ?_⟩
    rw [← spanFinrank_eq (fg_of_rank_eq hI), Submodule.spanFinrank, hk, Cardinal.toNat_natCast]
  · rintro ⟨p, hp, hW, hk⟩
    have hI := hp.2.2.1
    refine ⟨p.1, hI, hW, ?_⟩
    rw [Submodule.FG.spanRank_eq_spanFinrank (fg_of_rank_eq hI),
      spanFinrank_eq (fg_of_rank_eq hI), hk]

/-- Each point of the Hilbert scheme lies in exactly one stratum. -/
theorem existsUnique_mem (W : nestedHilbertSpace f l 0) : ∃! k, W ∈ generatorStratum f l k := by
  simp only [generatorStratum_eq]
  exact HilbertSeriesSanity.existsUnique_generatorStratum W

/-- On the smooth germ `y = 0` every ideal of finite colength has one generator. -/
theorem generatorStratum_smooth (l : ℕ) : generatorStratum (X 1) l 1 = Set.univ := by
  refine (generatorStratum_eq _ _ _).trans (Set.eq_univ_of_forall fun W => ?_)
  obtain ⟨p, hp, hW, -⟩ := W.2
  refine ⟨p, hp, hW, ?_⟩
  rw [HilbertSeriesSanity.eq_smoothIdeal_of_rank hp.2.2.1,
    HilbertSeriesSanity.generatorCount_smoothIdeal]

/-- The maximal ideal of the node `x y = 0` needs two generators. -/
theorem generatorStratum_node : generatorStratum (X 0 * X 1) 1 2 = Set.univ := by
  refine (generatorStratum_eq _ _ _).trans (Set.eq_univ_of_forall fun W => ?_)
  obtain ⟨p, hp, hW, -⟩ := W.2
  refine ⟨p, hp, hW, ?_⟩
  rw [HilbertSeriesSanity.nestedPairs_one_zero HilbertSeriesSanity.constantCoeff_node] at hp
  rw [hp]
  exact HilbertSeriesSanity.generatorCount_node

/-- A germ through the origin has a point of colength `1`, its maximal ideal. -/
theorem nonempty_colength_one (hf : MvPowerSeries.constantCoeff f.1 = 0) :
    Nonempty (nestedHilbertSpace f 1 0) := by
  have h : Ideal.span {f} ⊔ Ideal.span {X 0, X 1} ^ (1 + 0) ≤ Ideal.span {X 0, X 1} :=
    sup_le (NestedHilbertSanity.span_le_maximal hf) (by rw [add_zero, pow_one])
  refine (NestedHilbertSanity.nestedHilbertImage_nonempty f h h ?_).to_subtype
  rw [HilbertSeriesSanity.nestedPairs_one_zero hf]
  exact rfl

end Published2.PunctualHilbert.Tests
