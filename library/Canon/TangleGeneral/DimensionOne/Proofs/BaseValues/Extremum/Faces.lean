import Canon.TangleGeneral.DimensionOne.Proofs.BaseValues.Minimum.Labels
import Canon.TangleGeneral.Generation.Proofs.Members.ExtremumCells

/-!
# The boundary faces of a marked extremum

A selection of intervals of the cell which misses an index in some direction keeps of an extremum
nothing unless it reaches the interval of the time on the side of the extremum, and then its two
vertical ends, framed by the labels of its turn, with zero marks.

## Main definitions

* `TangleGeneral.DimensionOne.ReachesSide up g`: a selection reaches the interval of the time on a
  side.

## Main results

* `TangleGeneral.DimensionOne.mem_extremumMember_reindex_iff`: the points of a boundary face.
* `TangleGeneral.DimensionOne.mark_extremumMember_reindex`: its marks vanish.
* `TangleGeneral.DimensionOne.framing_turnExtremum_reindex`: its framing.
-/

open Set Metric HigherBord HigherTangle
open TangleGeneral.Generation (Member Turn extremumMember cellExtremum turnExtremum turnMember
  cellLengths)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.DimensionOne

variable {k l : ℕ} {kk kk' : Fin (k + 1) → ℕ}

/-- A selection reaches the interval of the time on the side `up`. -/
def ReachesSide (up : Bool) (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)) : Prop :=
  bif up then (g (Fin.last k) (Fin.last _) : ℕ) = 1 else (g (Fin.last k) 0 : ℕ) = 0

/-- A map into two values which misses one is constant. -/
theorem eq_const_of_not_surjective {a : ℕ} {f : Fin (a + 1) →o Fin 2}
    (hf : ¬ Function.Surjective f) : f 0 = 1 ∨ f (Fin.last a) = 0 := by
  by_contra e
  rw [not_or] at e
  refine hf fun y ↦ ?_
  have h0 : f 0 = 0 := by omega
  have h1 : f (Fin.last a) = 1 := by omega
  match y with
  | 0 => exact ⟨0, h0⟩
  | 1 => exact ⟨Fin.last a, h1⟩

variable {M : Member k l} {up : Bool} {h : ∀ (s : ExtSimplex l) i, |M.dir s.1 i| ≤ 1}
  {hk : ∀ i, kk i = 1} {b : C(ExtSimplex l, Bool)}
  {g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)}

/-- On a boundary face with points the selection is the outer one on the side of the extremum. -/
theorem isOuter_of_mem {g : ∀ i, Fin (kk' i + 1) →o Fin 2}
    (hg : ∃ i, ¬ Function.Surjective (g i)) {x : Total 0 (k + 1) l}
    (hx : x ∈ ((extremum M up h).reindex g).M) : IsOuter g up := by
  obtain ⟨i, hi⟩ := hg
  by_contra hup
  refine (Set.eq_empty_iff_forall_notMem.1 (extremum_reindex_M_eq_empty M up h g ?_) x) hx
  cases i using Fin.lastCases with
  | cast i => exact Or.inl ⟨i, eq_const_of_not_surjective hi⟩
  | last =>
    refine Or.inr ?_
    rcases eq_const_of_not_surjective hi with e | e <;> cases up
    · exact e
    · exact (hup e).elim
    · exact (hup e).elim
    · exact e

/-- **The points of a boundary face of an extremum**: those over the boxes on the two ends, when
it reaches the side of the extremum. -/
theorem mem_extremumMember_reindex_iff (hg : ∃ i, ¬ Function.Surjective (g i))
    (x : Total 0 (k + 1) l) :
    x ∈ ((extremumMember M up h hk b).reindex g).M ↔ ReachesSide up g ∧
      x.2 ∈ boxFamily (fun i ↦ (standardIntervals (kk i) l).reindex (g i)) ∧
        ∃ c : Bool, ∀ i : Fin k, x.2.1 i.castSucc = signOf c / 2 * M.dir x.2.2.1 i := by
  obtain rfl : kk = fun _ ↦ 1 := funext hk
  change ∀ i, Fin (kk' i + 1) →o Fin 2 at g
  change x ∈ ((extremum M up h).reindex g).M ↔ _
  constructor
  · intro hx
    have hup := isOuter_of_mem hg hx
    refine ⟨?_, (mem_extremum_reindex_iff M up h g hup x).1 hx⟩
    have := (g (Fin.last k)).monotone (Fin.zero_le (Fin.last _))
    cases up
    · have e : g (Fin.last k) (Fin.last _) = 0 := hup
      change ((g (Fin.last k) 0 : Fin 2) : ℕ) = 0
      omega
    · have e : g (Fin.last k) 0 = 1 := hup
      change ((g (Fin.last k) (Fin.last _) : Fin 2) : ℕ) = 1
      omega
  · rintro ⟨ht, hbox, c, hc⟩
    refine (mem_extremum_reindex_iff M up h g ?_ x).2 ⟨hbox, c, hc⟩
    obtain ⟨i, hi⟩ := hg
    have hb := mem_box_reindex g (x := x.2.1) (s := x.2.2) hbox
    cases i using Fin.lastCases with
    | cast i =>
      exfalso
      have hu : |x.2.1 i.castSucc| ≤ 1 / 2 := by
        rw [hc i, abs_mul]
        refine (mul_le_mul le_rfl (h x.2.2 i) (abs_nonneg _) (abs_nonneg _)).trans_eq ?_
        cases c <;> norm_num [signOf]
      obtain ⟨h₁, h₂⟩ := abs_le.1 hu
      rcases eq_const_of_not_surjective hi with e | e
      · have := (hb i.castSucc).1
        rw [e] at this
        norm_num at this
        linarith
      · have := (hb i.castSucc).2
        rw [e] at this
        norm_num at this
        linarith
    | last =>
      have := (g (Fin.last k)).monotone (Fin.zero_le (Fin.last _))
      cases up
      · have ht' : ((g (Fin.last k) 0 : Fin 2) : ℕ) = 0 := ht
        change g (Fin.last k) (Fin.last _) = 0
        rcases eq_const_of_not_surjective hi with e | e
        · omega
        · exact e
      · have ht' : ((g (Fin.last k) (Fin.last _) : Fin 2) : ℕ) = 1 := ht
        change g (Fin.last k) 0 = 1
        rcases eq_const_of_not_surjective hi with e | e
        · exact e
        · omega

/-- **The marks of a boundary face of an extremum vanish.** -/
theorem mark_extremumMember_reindex (hg : ∃ i, ¬ Function.Surjective (g i))
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)) × ExtSimplex l)
    (hq : q.1 ∈ fibre ((extremumMember M up h hk b).reindex g).M q.2) :
    ((extremumMember M up h hk b).reindex g).mark ⟨q, hq⟩ = 0 := by
  obtain ⟨-, -, c, hc⟩ := (mem_extremumMember_reindex_iff hg _).1 hq
  change (Generation.endCutoff M (fun j ↦ q.1 (Sum.inr j)) q.2 * signOf (b q.2)) •
    startVector M q.2 = 0
  rw [Generation.endCutoff_eq_zero M (c := signOf c / 2)
    (by cases c <;> norm_num [signOf]) hc, zero_mul, zero_smul]

/-- **The framing of a boundary face of the extremum of turns**: at the end on the side `c` it is
that of the label of the turn on the side `c == up`. -/
theorem framing_turnExtremum_reindex {B : C(ExtSimplex l, Turn 0 k)}
    {hB : ExtSimplex.IsSmooth fun s ↦ Generation.startVector (B s)}
    {g : ∀ i, Fin (kk' i + 1) →o Fin (cellLengths k i + 1)}
    (hg : ∃ i, ¬ Function.Surjective (g i)) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + 1)))
    (hv : v ∈ fibre ((turnExtremum B hB up b).reindex g).M s) (c : Bool)
    (hc : ∀ i : Fin k, v (Sum.inr i.castSucc) = signOf c / 2 * (turnMember B hB).dir s.1 i)
    (t : unitInterval) :
    ((((turnExtremum B hB up b).reindex g).toTangSimplex).framing s).toFun ⟨v, hv⟩ t =
      Generation.Curve.normalPlane (endLine_ne_zero ((B s, c == up), t)) := by
  have key : ∀ (kk : Fin (k + 1) → ℕ) (hk : ∀ i, kk i = 1)
      (g : ∀ i, Fin (kk' i + 1) →o Fin (kk i + 1)), (∃ i, ¬ Function.Surjective (g i)) →
      ∀ hv : v ∈ fibre ((extremumMember (turnMember B hB) up
          (Generation.abs_turnMember_dir_le B hB) hk b).reindex g).M s,
        ((((extremumMember (turnMember B hB) up
            (Generation.abs_turnMember_dir_le B hB) hk b).reindex g).toTangSimplex).framing
              s).toFun ⟨v, hv⟩ t =
          Generation.Curve.normalPlane (endLine_ne_zero ((B s, c == up), t)) := by
    intro kk hk g hg hv
    obtain rfl : kk = fun _ ↦ 1 := funext hk
    obtain ⟨c', hc', he⟩ := framing_extremum_reindex_label (B := B)
      (hB := Generation.start_turnMember B hB) (ht := fun _ ↦ 0)
      (hu := (turnMember B hB).smooth_dir) (hh := contDiff_const) g up
      (Generation.abs_turnMember_dir_le B hB)
      (isOuter_of_mem (M := turnMember B hB) (h := Generation.abs_turnMember_dir_le B hB) hg hv)
      s t ⟨v, hv⟩
    obtain rfl : c' = c := by
      obtain ⟨i, hi⟩ : ∃ i, (turnMember B hB).dir s.1 i ≠ 0 := by
        by_contra e
        push Not at e
        exact (turnMember B hB).dotProduct_dir_ne_zero s (by simp [dotProduct, e])
      have h2 := mul_right_cancel₀ hi ((hc i).symm.trans (hc' i))
      revert h2
      cases c <;> cases c' <;> norm_num [signOf]
    exact he.trans (endLabel_path _ t)
  exact key _ Generation.cellLengths_eq g hg hv

end TangleGeneral.DimensionOne
