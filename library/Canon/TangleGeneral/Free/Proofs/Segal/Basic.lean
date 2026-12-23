import Canon.Bridge.Proofs.HigherBord.Comparison.Criterion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.NormalGrid
import Canon.TangleGeneral.Continuous.Proofs.Model
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Levels of continuous families of labelled tangles

Every level of the diagram of continuous families of labelled members is a Kan complex.  A member
of a family is determined by its intervals and its labels, since it has a label exactly at its
points.  For the Segal condition in a direction at a marked interval we fix the normal intervals,
standard in the other directions and `[0, 1]` at the marked one, the narrowing of a member to
intervals pulled in by parts of their lengths, and what it is for new intervals to lie inside
those of a family over a region of times.

## Main definitions

* `TangleGeneral.Segal.narrow u μ`: a member cut to intervals pulled in by `u / 4`.
* `TangleGeneral.Segal.IsNormalAt i t μ`: normal intervals.
* `TangleGeneral.Segal.RefinesOn J v U`: intervals inside those of a family over a region.

## Main results

* `TangleGeneral.Segal.kanComplex_diagram`: the levels are Kan complexes.
* `TangleGeneral.Segal.mem_union_iff_isSome`, `eq_of_label_eq`: labels determine members.
* `TangleGeneral.Segal.isTangFamily_narrow`: narrowing keeps families.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision
open TangleGeneral.Labels (labelModel regridLabels)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Segal

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ} {P : Type} [TopologicalSpace P]

variable (π) in
/-- The levels of the diagram of continuous families of labelled members are Kan complexes. -/
theorem kanComplex_diagram (d : (Fin (k + n) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex ((labelModel π).diagram.obj d) :=
  FamilyModel.kanComplex_cont (tangModel π fun i ↦ (d.unop i).len)

/-- In a family there are labels exactly at the points of the members. -/
theorem mem_union_iff_isSome {v : P → TangMember π K} (hv : IsTangFamily v) {s : P}
    {e : Canon.Bordism.Ambient (k + n)} :
    e ∈ (v s).base.union ↔ ((v s).label e).isSome := by
  refine ⟨fun he ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨w, -, hw⟩ := hv.exists_label
    rw [(hw ⟨(e, s), he⟩).1]
    rfl
  · obtain ⟨z, hz⟩ := Option.isSome_iff_exists.1 h
    exact hv.mem_union hz

/-- A member of one part has the points of this part. -/
theorem union_eq_part (μ : FamilyMember (k + n) 1 K) : μ.union = μ.part 0 :=
  (iUnion_congr fun β ↦ by rw [Subsingleton.elim β 0]).trans (iUnion_const _)

/-- Members of families with the same intervals and the same labels inside them are equal. -/
theorem eq_of_label_eq {P' : Type} [TopologicalSpace P'] {v : P → TangMember π K}
    {v' : P' → TangMember π K} (hv : IsTangFamily v) (hv' : IsTangFamily v') {s : P} {s' : P'}
    (hlo : (v s).base.lo = (v' s').base.lo) (hhi : (v s).base.hi = (v' s').base.hi)
    (h : ∀ e ∈ timesInside (v s).base.lo (v s).base.hi, (v s).label e = (v' s').label e) :
    v s = v' s' := by
  have hl : (v s).label = (v' s').label := funext fun e ↦ by
    by_cases he : e ∈ timesInside (v s).base.lo (v s).base.hi
    · exact h e he
    · have he' : e ∉ timesInside (v' s').base.lo (v' s').base.hi := hlo ▸ hhi ▸ he
      rw [hv.label_eq_none s e fun hu ↦
          he (Labels.union_subset_timesInside hv.isMemberFamily s hu),
        hv'.label_eq_none s' e fun hu ↦
          he' (Labels.union_subset_timesInside hv'.isMemberFamily s' hu)]
  have hu : (v s).base.union = (v' s').base.union := Set.ext fun e ↦ by
    rw [mem_union_iff_isSome hv, mem_union_iff_isSome hv', hl]
  refine TangMember.ext (FamilyMember.ext hlo hhi (funext fun β ↦ ?_)) hl
  rw [Subsingleton.elim β 0, ← union_eq_part, ← union_eq_part, hu]

/-- The intervals of a family which selects intervals of another along a change of parameters are
the selected ones of that family. -/
theorem intervals_eq_reindex {L L' : SimplexCategoryᵒᵖ} {v : ((labelModel π).level K).obj L}
    {g : ∀ j, Fin (K' j + 1) →o Fin (K j + 1)} {f : L'.unop ⟶ L.unop}
    {v' : ((labelModel π).level K').obj L'}
    (hv' : ∀ s, v'.1 s = (labelModel π).select g (v.1 (Canon.TopologicalSimplex.map f s))) :
    (CutModel.intervals v' : IntervalGrid K' L'.unop.len) =
      IntervalGrid.reindex (CutModel.intervals v) g f := by
  funext j
  ext e x <;> simp [CutModel.intervals, hv', CutModel.select, (labelModel π).base_regrid,
    regridMember, IntervalGrid.reindex, IntervalFamily.reindex]

/-- A member cut to its intervals pulled in at both ends by `u / 4` of their lengths. -/
def narrow (u : ℝ) (μ : TangMember π K) : TangMember π K :=
  regridLabels (fun i j ↦ (1 - u / 4) * μ.base.lo i j + u / 4 * μ.base.hi i j)
    (fun i j ↦ (1 - u / 4) * μ.base.hi i j + u / 4 * μ.base.lo i j) μ

/-- Narrowing keeps families. -/
theorem isTangFamily_narrow {v : P → TangMember π K} (hv : IsTangFamily v)
    (u : C(P, unitInterval)) : IsTangFamily fun s ↦ narrow (u s : ℝ) (v s) := by
  obtain ⟨F, hF⟩ := hv.isMemberFamily
  have hlo : ∀ i j s, F.grid.lo i j s = (v s).base.lo i j := fun i j s ↦
    congrArg (fun μ ↦ FamilyMember.lo μ i j) (congrFun hF s)
  have hhi : ∀ i j s, F.grid.hi i j s = (v s).base.hi i j := fun i j s ↦
    congrArg (fun μ ↦ FamilyMember.hi μ i j) (congrFun hF s)
  let J : ParamGrid K P :=
    { lo := fun i j ↦ ⟨fun s ↦ (1 - (u s : ℝ) / 4) * F.grid.lo i j s +
        (u s : ℝ) / 4 * F.grid.hi i j s, by fun_prop⟩
      hi := fun i j ↦ ⟨fun s ↦ (1 - (u s : ℝ) / 4) * F.grid.hi i j s +
        (u s : ℝ) / 4 * F.grid.lo i j s, by fun_prop⟩
      lo_lt_hi := fun i j s ↦ by
        show (1 - (u s : ℝ) / 4) * _ + _ < (1 - (u s : ℝ) / 4) * _ + _
        nlinarith [F.grid.lo_lt_hi i j s, (u s).2.1, (u s).2.2]
      monotone_lo := fun i s j j' h ↦ add_le_add
        (mul_le_mul_of_nonneg_left (F.grid.monotone_lo i s h) (by linarith [(u s).2.2]))
        (mul_le_mul_of_nonneg_left (F.grid.monotone_hi i s h) (by linarith [(u s).2.1]))
      monotone_hi := fun i s j j' h ↦ add_le_add
        (mul_le_mul_of_nonneg_left (F.grid.monotone_hi i s h) (by linarith [(u s).2.2]))
        (mul_le_mul_of_nonneg_left (F.grid.monotone_lo i s h) (by linarith [(u s).2.1])) }
  have hin : ∀ i j s, F.grid.lo i j s ≤ J.lo i j s ∧ J.hi i j s ≤ F.grid.hi i j s :=
    fun i j s ↦ by
    constructor <;>
      (simp only [J, ContinuousMap.coe_mk]
       nlinarith [F.grid.lo_lt_hi i j s, (u s).2.1, (u s).2.2])
  have h := isMemberFamily_regridMember hv.isMemberFamily J
    (fun i s ↦ ⟨(hlo i _ s).symm.le.trans (hin i _ s).1, (hin i _ s).2.trans (hhi i _ s).le⟩)
    fun s β e he _ i j hj ↦ by
      obtain ⟨N, hN⟩ := F.isFamily β
      have he' : (e, s) ∈ F.part β := by rw [← congrFun hF s] at he; exact he
      have := hN.submersive (e, s) he' i j ⟨(hin i j s).1.trans hj.1, hj.2.trans (hin i j s).2⟩
      rw [← congrFun hF s]
      exact this
  refine (labelModel π).isFamily_regrid hv ?_
  simpa only [J, ContinuousMap.coe_mk, hlo, hhi] using! h

/-- Normal intervals at the `t`-th interval in the direction `i`: this is `[0, 1]`, and the
other directions carry the standard intervals. -/
def IsNormalAt (i : Fin (k + n)) (t : Fin (K i + 1)) (μ : FamilyMember (k + n) 1 K) : Prop :=
  (∀ j, j ≠ i → ∀ e : Fin (K j + 1), μ.lo j e = ((2 * e : ℕ) : ℝ) / ((2 * K j : ℕ) + 1) ∧
    μ.hi j e = ((2 * e + 1 : ℕ) : ℝ) / ((2 * K j : ℕ) + 1)) ∧ μ.lo i t = 0 ∧ μ.hi i t = 1

/-- Over the region `U` of times and parameters the new intervals lie inside those of a family. -/
def RefinesOn (J : ParamGrid K P) (v : P → TangMember π K')
    (U : Set ((Fin (k + n) → ℝ) × P)) : Prop :=
  ∀ q ∈ J.box, q ∈ U →
    (∀ i, q.1 i ∈ Ioo ((v q.2).base.lo i 0) ((v q.2).base.hi i (Fin.last _))) ∧
    ∀ i j, q.1 i ∈ Icc (J.lo i j q.2) (J.hi i j q.2) →
      ∃ j', q.1 i ∈ Icc ((v q.2).base.lo i j') ((v q.2).base.hi i j')

end TangleGeneral.Segal
