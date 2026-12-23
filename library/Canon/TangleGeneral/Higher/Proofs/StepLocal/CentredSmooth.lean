import Canon.TangleGeneral.Higher.Proofs.Cap.MemberPoints
import Canon.TangleGeneral.Higher.Proofs.Charts.NewPoints
import Canon.TangleGeneral.Higher.Proofs.Morse.ChartLemmas
import Canon.TangleGeneral.Higher.Proofs.Morse.OffHorizontal
import Canon.TangleGeneral.Higher.Proofs.StepLocal.CentredPatch

/-!
# The class of a step, read member by member

The class of the step of Morse points of index `j` asks, of the tangles in the middle of the
step, one new point in each member, continuously, and patches between the centres of the outer
intervals.  A chart has at most one horizontal point in a member and the new points of the middle
of a step persist, so this says that each member is old or patched between the centres.

## Main results

* `TangleGeneral.Higher.isPoint_newMarking_iff`: the marked points are the new points.
* `TangleGeneral.Higher.mem_morseChartSub_iff`: the class member by member.
-/

open CategoryTheory Simplicial Opposite Set Canon.Bordism HigherBord HigherTangle
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n j : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

/-- When the older condition is good away from the horizontal points, its new points are the
marked points. -/
theorem isPoint_newMarking_iff {V : Type} [TopologicalSpace V] {G₀ : MarkCondition k (n + 1) V}
    (h₀ : IsGoodOffHorizontal π G₀) (z : ((markedTangles π V).obj K).obj L)
    {y : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex L.unop.len} :
    (newMarking π G₀).IsPoint z y s ↔
      IsNewPointIn G₀ (simplexMembers (z : LabelledSimplex _ _ _) s) (0, y) := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (K.unop i).len) _ := z
  refine ⟨fun h ↦ ?_, fun ⟨w, hw, hbad⟩ ↦
    ⟨by_contra fun hh ↦ hbad (h₀ z y s hh w hw),
      fun w' hw' ↦ Option.some_injective _ (hw.symm.trans hw') ▸ hbad⟩⟩
  have hlab := label_simplexMembers_of_mem σ (mem_union_simplexMembers σ h.1.1)
  exact ⟨_, hlab, h.2 _ hlab⟩

variable {G : MarkCondition k (n + 1) (Mark k n)}
  (hmid : ∀ {U e w}, G.Good U e w → (middleCondition k n j).Good U e w)
include hmid

/-- **The class of a step member by member:** its tangles are those each member of which is old
or patched between the centres of its outer intervals. -/
theorem mem_morseChartSub_iff (hj : j ≤ n + 1) {z : ((markedTangles π (Mark k n)).obj K).obj L}
    (hz : (markedSub G π).Mem z) :
    (morseChartSub π G (filtrationCondition k n j) j).Mem z ↔
      ∀ s, IsOldOrCentred (filtrationCondition k n j) j
        (simplexMembers (z : LabelledSimplex _ _ _) s).base
        (markValue (simplexMembers (z : LabelledSimplex _ _ _) s)) := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (K.unop i).len) _ := z
  let M := newMarking π (filtrationCondition k n j)
  have hv : IsMarkedFamily G (simplexMembers σ) :=
    isMarkedFamily_iff.2 ⟨isTangFamily_simplexMembers σ, hz⟩
  have hiff : ∀ {y s}, M.IsPoint z y s ↔ IsNewPointIn (filtrationCondition k n j)
      (simplexMembers σ s) (0, y) :=
    isPoint_newMarking_iff (isGoodOffHorizontal_classCondition _ _) z
  have hpart : ∀ {s e}, IsNewPointIn (filtrationCondition k n j) (simplexMembers σ s) e →
      e ∈ (simplexMembers σ s).base.part 0 ∧ e = ((0 : ℕ → ℝ), e.2) := fun {s e} ⟨w, hw, _⟩ ↦ by
    have he := hv.isTangFamily.mem_union hw
    obtain ⟨β, hβ⟩ := mem_iUnion.1 he
    exact ⟨Subsingleton.elim β 0 ▸ hβ, Prod.ext (hv.isTangFamily.fst_eq_zero s e he) rfl⟩
  have htimes : ∀ s, timesSlice σ.toPBordSimplex.M s =
      timesOfMember (simplexMembers σ s).base := fun s ↦ Set.ext fun y ↦
    ((mem_part_stableTuple_iff σ.toPBordSimplex s (e := ((0 : ℕ → ℝ), y))).trans
      (and_iff_right rfl)).symm
  constructor
  · rintro ⟨-, h⟩ s
    refine isOldOrCentred_iff.2 ?_
    rcases h with h | ⟨-, hR⟩
    · exact Or.inl fun e he hnew ↦ h e.2 s (hiff.2 ((hpart hnew).2 ▸ hnew))
    · exact Or.inr (htimes s ▸ hR s)
  · intro h
    refine ⟨hz, or_iff_not_imp_left.2 fun hold ↦ ?_⟩
    obtain ⟨y₀, s₀, h₀⟩ := M.exists_isPoint hold
    have hpatch : ∀ {y s}, M.IsPoint z y s → HasMorsePatchOn j
        (timesOfMember (simplexMembers σ s).base)
        (centredBox (simplexMembers σ s).base.lo (simplexMembers σ s).base.hi) := fun {y s} hp ↦
      (isOldOrCentred_iff.1 (h s)).resolve_left fun hno ↦
        hno _ (hpart (hiff.1 hp)).1 (hiff.1 hp)
    have hone : ∀ y y' s, M.IsPoint z y s → M.IsPoint z y' s → y = y' := fun y y' s hy hy' ↦ by
      obtain ⟨W, dom, φ, F, -, hW, hc⟩ := hpatch hy
      have hin : ∀ {y}, M.IsPoint z y s → y ∈ timesOfMember (simplexMembers σ s).base ∩ W :=
        fun {y} hp ↦ ⟨(hpart (hiff.1 hp)).1, hW ⟨(hpart (hiff.1 hp)).1,
          mem_centredBox_of_new hv.isTangFamily (hpart (hiff.1 hp)).1 (hiff.1 hp)⟩⟩
      obtain ⟨p, hp, rfl⟩ := (hc.mem_iff y () trivial).1 (hin hy)
      obtain ⟨p', hp', rfl⟩ := (hc.mem_iff y' () trivial).1 (hin hy')
      have he : p' = p := hc.eq_of_horizontal σ.toPBordSimplex (s := s) (q := (p, ()))
        (fun x hx ↦ (Set.ext_iff.1 (htimes s) x).2 hx.1) hj hp hp' hy.1.2 hy'.1.2
      rw [he]
    have hcent : M.HasCentre z :=
      hasCentre_newMarking_middle z (markedSub_mono hmid z hz) hone h₀
    refine ⟨hcent, fun s ↦ ?_⟩
    obtain ⟨c, -, hc⟩ := hcent
    exact (htimes s).symm ▸ hpatch ((hc (c s) s).2 rfl)

end TangleGeneral.Higher
