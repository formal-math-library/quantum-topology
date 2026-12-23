import Canon.TangleGeneral.Local.Proofs.Trimming

/-!
# Margins of trimmed simplices

A subdiagram has margins when, if a simplex at one parameter trimmed by a number lies in it, so
do, near this parameter, its trimmings by smaller scales.  With margins robustness of some order
is decided at single parameters, so the robust simplices form Kan complexes, and they include
locally as soon as every simplex with robust boundary deforms to a robust one relative to it.

This generalises the margins of `CobordismLow.Structured.Proofs.Tower.Robust` from bordisms with
fields to any diagram with trimmings.

## Main definitions

* `TangleGeneral.Local.Trimming.IsLocalInParameter`, `HasMargin`.

## Main results

* `TangleGeneral.Local.Trimming.mem_robustUnion_iff`: robustness at single parameters.
* `TangleGeneral.Local.Trimming.isLocal_robustUnion_ι`.
-/

open CategoryTheory Simplicial Opposite Set Canon
open CobordismLow.Tower (Scale)

noncomputable section

namespace TangleGeneral.Local.Trimming

variable {N : ℕ} {F : Diagram N} (T : Trimming F) (Y : Sub F)

/-- Membership in `Y` is decided near each parameter. -/
def IsLocalInParameter : Prop :=
  ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌),
    (∀ s : TopologicalSimplex l, ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ {l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)), range u ⊆ O →
        Y.Mem ((T.pullbacks K).pull u x)) → Y.Mem x

/-- The margin property: if the simplex at one parameter, trimmed by `c`, lies in `Y`, then near
this parameter trimmings by scales which are below `c` there lie in `Y`. -/
def HasMargin : Prop :=
  ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌) (r : Scale l)
    (s : TopologicalSimplex l) (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
    Y.Mem (T.trim (Scale.const 0 c hc)
      ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) →
    r.1 s < c → ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ {l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)), range u ⊆ O →
        Y.Mem ((T.pullbacks K).pull u (T.trim r x))

variable {T Y}

/-- With margins trimmings below one keep `Y`. -/
theorem mem_trim_of_hasMargin
    (hpull : ∀ {K : (Fin N → SimplexCategory)ᵒᵖ} {l l' : ℕ}
      (u : C(TopologicalSimplex l', TopologicalSimplex l)) {x : (F.obj K) _⦋l⦌},
        Y.Mem x → Y.Mem ((T.pullbacks K).pull u x))
    (hloc : T.IsLocalInParameter Y) (hmargin : T.HasMargin Y)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (r : Scale l) {x : (F.obj K) _⦋l⦌}
    (hr : ∀ s, r.1 s < 1) (h : Y.Mem x) : Y.Mem (T.trim r x) :=
  hloc _ fun s ↦ hmargin x r s 1 ⟨one_pos, le_rfl⟩
    ((congrArg Y.Mem (T.trim_one _)).mpr (hpull _ h)) (hr s)

/-- With margins a simplex is robust of some order exactly when at each parameter some trimming
of it lies in `Y`. -/
theorem mem_robustUnion_iff (hloc : T.IsLocalInParameter Y) (hmargin : T.HasMargin Y)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} {x : (F.obj K) _⦋l⦌} :
    (T.robustUnion Y).Mem x ↔ ∀ s : TopologicalSimplex l, ∃ (c : ℝ) (hc : c ∈ Ioc (0 : ℝ) 1),
      Y.Mem (T.trim (Scale.const 0 c hc)
        ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x)) := by
  refine ⟨fun ⟨j, hj⟩ s ↦ ⟨(1 / 2) ^ j, ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩,
    hj _ _ fun _ ↦ le_rfl⟩, fun h ↦ ?_⟩
  choose c hc hmem using h
  have near : ∀ s, ∃ O, IsOpen O ∧ s ∈ O ∧ ∀ t ∈ O,
      Y.Mem (T.trim
        (Scale.const 0 (c s / 2) ⟨half_pos (hc s).1, by linarith [(hc s).2, (hc s).1]⟩)
        ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) t) x)) := by
    intro s
    obtain ⟨O, hO, hs, hu⟩ := hmargin x
      (Scale.const l (c s / 2) ⟨half_pos (hc s).1, by linarith [(hc s).2, (hc s).1]⟩) s (c s)
      (hc s) (hmem s) (half_lt_self (hc s).1)
    refine ⟨O, hO, hs, fun t ht ↦ ?_⟩
    refine (congrArg Y.Mem ?_).mp (hu (ContinuousMap.const (TopologicalSimplex 0) t) ?_)
    · exact T.pull_trim _ _ x
    · rintro _ ⟨_, rfl⟩
      exact ht
  choose O hO hs hmem' using near
  obtain ⟨G, hG⟩ := isCompact_univ.elim_finite_subcover O hO fun s _ ↦ mem_iUnion.2 ⟨s, hs s⟩
  choose j hj using fun s ↦ exists_pow_lt_of_lt_one (half_pos (hc s).1)
    (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨G.sup j, fun {l'} u r hr ↦ hloc _ fun t ↦ ?_⟩
  obtain ⟨i, hiG, hi⟩ := mem_iUnion₂.1 (hG (mem_univ (u t)))
  refine hmargin _ r t (c i / 2) ⟨half_pos (hc i).1, by linarith [(hc i).2, (hc i).1]⟩ ?_
    ((hr t).trans_lt (lt_of_le_of_lt
      (pow_le_pow_of_le_one (by norm_num) (by norm_num) (Finset.le_sup hiG)) (hj i)))
  rw [(T.pullbacks K).pull_pull]
  exact hmem' i (u t) hi

/-- With margins, robustness is decided at single parameters. -/
theorem mem_robustUnion_iff_forall (hloc : T.IsLocalInParameter Y) (hmargin : T.HasMargin Y)
    {K : (Fin N → SimplexCategory)ᵒᵖ} {l : ℕ} (x : (F.obj K) _⦋l⦌) :
    (T.robustUnion Y).Mem x ↔ ∀ s : TopologicalSimplex l, (T.robustUnion Y).Mem
      ((T.pullbacks K).pull (ContinuousMap.const (TopologicalSimplex 0) s) x) := by
  refine ⟨fun h s ↦ (mem_robustUnion_iff hloc hmargin).2 fun t ↦ ?_,
    fun h ↦ (mem_robustUnion_iff hloc hmargin).2 fun s ↦ ?_⟩
  · rw [(T.pullbacks K).pull_pull]
    exact (mem_robustUnion_iff hloc hmargin).1 h s
  · have hs := (mem_robustUnion_iff hloc hmargin).1 (h s) (stdSimplex.vertex 0)
    rwa [(T.pullbacks K).pull_pull] at hs

/-- With margins, the robust simplices include locally when every simplex with robust boundary
deforms to a robust one relative to the boundary. -/
theorem isLocal_robustUnion_ι (hF : ∀ K, SSet.KanComplex (F.obj K))
    (hloc : T.IsLocalInParameter Y) (hmargin : T.HasMargin Y)
    (h : ∀ {K} {l : ℕ} (x : (F.obj K) _⦋l⦌),
      (∀ {a : ℕ} (α : ⦋a⦌ ⟶ ⦋l⦌), ¬ Function.Surjective α.toOrderHom →
        (T.robustUnion Y).Mem ((F.obj K).map α.op x)) →
      (T.pullbacks K).Deforms ((T.robustUnion Y).set K) x) :
    IsLocal (T.robustUnion Y).ι :=
  Sub.isLocal_ι_of_deformations (T.robustUnion Y) T.pullbacks hF
    (fun x ↦ mem_robustUnion_iff_forall hloc hmargin x) h

end TangleGeneral.Local.Trimming
