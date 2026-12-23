import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMemberChart
import Canon.TangleGeneral.Higher.Proofs.Birth.NewMiddleKeep

/-!
# Contracting along the axis keeps stars and their classes

A member contracted along its axis has the contracted chart, whose axis runs over the chord of the
old one and has the old values.  So when the chords are in the boxes exactly where the axes are,
the folds of the contracted families and their values are those of the family cut down to the
boxes.  Then the families are stars, old, and new in the middle exactly when that family is.

## Main definitions

* `TangleGeneral.Higher.chordPoint σ ζ T z`: the point of the contracted axis over a value.
* `TangleGeneral.Higher.ChordKeepsBox σ J ζ T`: over the spans the chords are in the boxes exactly
  where the axes are.

## Main results

* `TangleGeneral.Higher.foldPoints_alongSet_iff`: the fold of a contracted member.
* `TangleGeneral.Higher.isStarMember_alongSet_iff`: **stars are kept.**
* `TangleGeneral.Higher.isOld_alongSet_iff`, `new_middle_alongSet_iff`,
  `mem_newPart_of_alongSet`: **so are the classes.**
-/

open CategoryTheory Opposite Set Filter HigherBord HigherTangle
open CobordismGeneral.Generation
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' : Fin (k + (n + 1)) → ℕ}

section Chord

variable (σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l) (J : ∀ i, IntSimplex (K' i) l)
  (ζ T : (Fin (l + 1) → ℝ) → ℝ)

/-- **The point of the contracted axis over a value**: the chord of the horizontal positions of
the fold, at the value of the fold there. -/
def chordPoint (z : ℝ × ExtSimplex l) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (axisChord (fun Y ↦ horizontal k n (foldPoint σ (Y, z.2))) (ζ z.2.1) (T z.2.1) z.1)
    (foldPoint σ z (Fin.last (k + n)))

/-- **The chords keep the boxes**: over the spans of the axis direction they are in the boxes
exactly where the axes are. -/
def ChordKeepsBox : Prop :=
  ∀ s : ExtSimplex l, ∀ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s),
    (chordPoint σ ζ T (X, s), s) ∈ boxFamily J ↔ (foldPoint σ (X, s), s) ∈ boxFamily J

variable {σ J ζ T}

/-- At scale `1` the chord is the axis. -/
theorem chordPoint_of_eq_one {z : ℝ × ExtSimplex l} (ht : T z.2.1 = 1) :
    chordPoint σ ζ T z = foldPoint σ z := by
  rw [chordPoint, ht, axisChord_one]
  refine funext fun i ↦ ?_
  induction i using Fin.lastCases with
  | last => simp
  | cast i => simp [horizontal]

/-- So it keeps the boxes. -/
theorem chordKeepsBox_of_eq_one (ht : ∀ s : ExtSimplex l, T s.1 = 1) :
    ChordKeepsBox σ J ζ T := fun s X _ ↦ by
  rw [chordPoint_of_eq_one (z := (X, s)) (ht s)]

variable {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) (hn : 1 ≤ n)
include g hn

/-- Near a point of the axis in a chart the horizontal positions of the fold are its axis. -/
theorem IsBirthChart.axisCurve_eventuallyEq {Y : ℝ}
    (hY : ((Pi.single p Y : Fin (n + 1) → ℝ), pointParam) ∈ D) :
    axisCurve p ψ pointParam =ᶠ[𝓝 Y] fun Z ↦ horizontal k n (foldPoint σ (Z, s)) := by
  filter_upwards [(g.isOpen.preimage ((continuous_single (A := fun _ : Fin (n + 1) ↦ ℝ) p).prodMk
    (continuous_const (y := pointParam)))).eventually_mem hY] with Z hZ
  rw [(foldPoint_axisDir hn g hZ).1]
  rfl

/-- A chart gives the point of the contracted axis. -/
theorem IsBirthChart.alongPoint_single_eq_chordPoint {X : ℝ}
    (hX : HoldsAxis p D pointParam (ζ s.1) (T s.1) X) :
    alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p X, pointParam) =
      chordPoint σ ζ T (X, s) := by
  rw [alongPoint_single, chordPoint, axisChord_congr (g.axisCurve_eventuallyEq hn hX.centre)
    (g.axisCurve_eventuallyEq hn hX.shrunk).eq_of_nhds, (foldPoint_axisDir hn g hX.1).1,
    g.last_eq _ hX.1]

end Chord

section Member

variable {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {J : ∀ i, IntSimplex (K' i) l}
  {ζ T : (Fin (l + 1) → ℝ) → ℝ} {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  (hn : 1 ≤ n) (hν : ν.M = alongSet p σ.M ζ T J)
include hn hν

/-- The contracted members have charts. -/
theorem hasMemberCharts_alongSet (hc : HasMemberCharts σ p) : HasMemberCharts ν p := fun s ↦ by
  obtain ⟨D, ψ, G, sg, g⟩ := hc s
  exact ⟨_, _, _, _, by rw [hν]; exact g.alongMember hn⟩

variable (hroom : IsAlongRoom p σ J ζ) (hT : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
include hroom hT

/-- **The fold of a contracted member** is the part of the contracted axis in the boxes. -/
theorem foldPoints_alongSet_iff {s : ExtSimplex l} {X : ℝ} {y : Fin (k + (n + 1)) → ℝ} :
    y ∈ foldPoints ν (X, s) ↔
      X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ∧
        y = chordPoint σ ζ T (X, s) ∧ (y, s) ∈ boxFamily J := by
  obtain ⟨D, ψ, G, sg, g, hax, -⟩ := hroom.exists_chart s
  have g' := g.alongMember (J := J) (ζ := ζ) (T := T) hn
  rw [← hν] at g'
  rw [mem_foldPoints_iff hn g']
  constructor
  · rintro ⟨⟨hd, hb⟩, rfl⟩
    have hX : HoldsAxis p D pointParam (ζ s.1) (T s.1) X := by simpa [alongDom] using hd
    have e : alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p X, pointParam) (axisDir k n) = X :=
      (g.alongPoint_axisDir hn (q := (Pi.single p X, pointParam)) (by simpa using hX)).trans
        (by simp)
    change (alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p X, pointParam), s) ∈ boxFamily J at hb
    have hm := mem_Ioo.2 (hb (axisDir k n))
    exact ⟨by simpa only [e] using hm, g.alongPoint_single_eq_chordPoint hn hX, hb⟩
  · rintro ⟨hX, rfl, hb⟩
    have hX' := hroom.holdsAxis hax (hT s) hX
    have e := g.alongPoint_single_eq_chordPoint hn hX'
    refine ⟨⟨?_, ?_⟩, e⟩
    · simpa [alongDom] using hX'
    · change (alongPoint p ψ G (ζ s.1) (T s.1) (Pi.single p X, pointParam), s) ∈ boxFamily J
      rwa [e]

variable (hbox : ChordKeepsBox σ J ζ T)
include hbox

/-- With chords which keep the boxes the fold is the part of the span over which the axis is in
them. -/
theorem mem_foldSet_alongSet_iff {s : ExtSimplex l} {X : ℝ} :
    X ∈ foldSet ν s ↔ X ∈ Ioo ((J (axisDir k n)).a 0 s) ((J (axisDir k n)).b (Fin.last _) s) ∧
      (foldPoint σ (X, s), s) ∈ boxFamily J := by
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨hX, hb⟩ ↦
    ⟨_, (foldPoints_alongSet_iff hn hν hroom hT).2 ⟨hX, rfl, (hbox s X hX).2 hb⟩⟩⟩
  obtain ⟨hX, rfl, hb⟩ := (foldPoints_alongSet_iff hn hν hroom hT).1 hy
  exact ⟨hX, (hbox s X hX).1 hb⟩

omit hbox in
/-- Its values are those of the family. -/
theorem foldValue_alongSet {s : ExtSimplex l} {X : ℝ} (hX : X ∈ foldSet ν s) :
    foldValue ν (X, s) = foldPoint σ (X, s) (Fin.last (k + n)) := by
  obtain ⟨y, hy⟩ := hX
  rw [(hasMemberCharts_alongSet hn hν hroom.hasMemberCharts).foldValue_eq_last hn hy,
    ((foldPoints_alongSet_iff hn hν hroom hT).1 hy).2.1]
  simp [chordPoint]

variable {T' : (Fin (l + 1) → ℝ) → ℝ} {ν' : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  (hν' : ν'.M = alongSet p σ.M ζ T' J) (hT' : ∀ s : ExtSimplex l, T' s.1 ∈ Icc (0 : ℝ) 1)
  (hbox' : ChordKeepsBox σ J ζ T')
include hν' hT' hbox'

/-- **The fold does not depend on the scales.** -/
theorem foldSet_alongSet_eq : foldSet ν = foldSet ν' := funext fun _ ↦ Set.ext fun _ ↦
  (mem_foldSet_alongSet_iff hn hν hroom hT hbox).trans
    (mem_foldSet_alongSet_iff hn hν' hroom hT' hbox').symm

/-- **Nor do the values on it.** -/
theorem foldValue_alongSet_eq (hI : ν.I = ν'.I) : foldValue ν = foldValue ν' := by
  have e := foldSet_alongSet_eq hn hν hroom hT hbox hν' hT' hbox'
  refine funext fun z ↦ ?_
  by_cases hz : z.1 ∈ foldSet ν z.2
  · exact (foldValue_alongSet hn hν hroom hT hz).trans
      (foldValue_alongSet hn hν' hroom hT' (e ▸ hz)).symm
  · have hz' : z.1 ∉ foldSet ν' z.2 := e ▸ hz
    simp only [foldValue, dif_neg hz, dif_neg hz', hI]

end Member

section Family

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {ζ T : (Fin (l + 1) → ℝ) → ℝ}
  {μ τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K' l}
  {J : ∀ i, IntSimplex (K' i) l}
  (hn : 1 ≤ n) (hroom : IsAlongRoom p σ J ζ) (hT : ∀ s : ExtSimplex l, T s.1 ∈ Icc (0 : ℝ) 1)
  (hbox : ChordKeepsBox σ J ζ T) (hμ : μ.toPBordSimplex.M = alongSet p σ.M ζ T J)
  (hμI : μ.I = J) (hI : τ.I = J) (hM : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J)
include hn hroom hM

/-- The family cut down has charts. -/
theorem hasMemberCharts_cut_of_alongRoom : HasMemberCharts τ.toPBordSimplex p :=
  hasMemberCharts_alongSet (T := fun _ ↦ 1) (ν := τ.toPBordSimplex) hn
    (hM.trans (hroom.alongSet_of_eq_one hn fun _ ↦ rfl).symm) hroom.hasMemberCharts

include hT hbox hμ hμI hI

/-- **The fold and its values are those of the family cut down.** -/
theorem fold_alongSet_eq : foldSet μ.toPBordSimplex = foldSet τ.toPBordSimplex ∧
    foldValue μ.toPBordSimplex = foldValue τ.toPBordSimplex := by
  have hτ : τ.toPBordSimplex.M = alongSet p σ.M ζ (fun _ ↦ 1) J :=
    hM.trans (hroom.alongSet_of_eq_one hn fun _ ↦ rfl).symm
  have h₁ : ∀ s : ExtSimplex l, (fun _ : Fin (l + 1) → ℝ ↦ (1 : ℝ)) s.1 ∈ Icc (0 : ℝ) 1 :=
    fun _ ↦ right_mem_Icc.2 zero_le_one
  have hb₁ : ChordKeepsBox σ J ζ fun _ ↦ 1 := chordKeepsBox_of_eq_one fun _ ↦ rfl
  exact ⟨foldSet_alongSet_eq hn hμ hroom hT hbox hτ h₁ hb₁,
    foldValue_alongSet_eq hn hμ hroom hT hbox hτ h₁ hb₁ (hμI.trans hI.symm)⟩

/-- They are stars at a parameter together. -/
theorem isStarAt_alongSet_iff (s : ExtSimplex l) :
    IsStarAt μ.toPBordSimplex s ↔ IsStarAt τ.toPBordSimplex s := by
  obtain ⟨e₁, e₂⟩ := fold_alongSet_eq hn hroom hT hbox hμ hμI hI hM
  simp only [IsStarAt, RisesAt, e₁, e₂]
  rw [show τ.toPBordSimplex.I = _ from hI, show μ.toPBordSimplex.I = _ from hμI]

/-- **Contracting along the axis keeps stars**, and makes no others so. -/
theorem isStarMember_alongSet_iff (s : ExtSimplex l) :
    IsStarMember (simplexMembers μ s) ↔ IsStarMember (simplexMembers τ s) := by
  rw [isStarMember_simplexMembers_iff μ μ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ μ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
      (fun _ _ ↦ rfl) hn (hasMemberCharts_alongSet hn hμ hroom.hasMemberCharts) s,
    isStarMember_simplexMembers_iff τ τ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl)
      (fun _ _ ↦ rfl) hn (hasMemberCharts_cut_of_alongRoom hn hroom hM) s]
  exact isStarAt_alongSet_iff hn hroom hT hbox hμ hμI hI hM s

variable (hstar : ∀ s, IsStarMember (simplexMembers τ s))
  (hallμ : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers μ s))
  (hall : ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 2)) (simplexMembers τ s))
include hstar hallμ hall

omit hallμ hall in
/-- Both are stars at all parameters. -/
theorem forall_isStarAt_alongSet :
    (∀ s, IsStarAt μ.toPBordSimplex s) ∧ ∀ s, IsStarAt τ.toPBordSimplex s := by
  have hcτ := hasMemberCharts_cut_of_alongRoom hn hroom hM
  have hsτ : ∀ s, IsStarAt τ.toPBordSimplex s := fun s ↦
    (isStarMember_simplexMembers_iff τ τ.toPBordSimplex
      (inter_eq_left.2 fun x hx ↦ τ.subset_box x hx).symm (fun _ _ _ ↦ le_rfl)
      (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hcτ s).1 (hstar s)
  exact ⟨fun s ↦ (isStarAt_alongSet_iff hn hroom hT hbox hμ hμI hI hM s).2 (hsτ s), hsτ⟩

/-- **It keeps the old families**, and makes no others so. -/
theorem isOld_alongSet_iff :
    (∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers μ s)) ↔
      ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers τ s) := by
  obtain ⟨hsμ, hsτ⟩ := forall_isStarAt_alongSet hn hroom hT hbox hμ hμI hI hM hstar
  obtain ⟨e₁, e₂⟩ := fold_alongSet_eq hn hroom hT hbox hμ hμI hI hM
  rw [forall_isMarkedAt_old_iff μ hn (hasMemberCharts_alongSet hn hμ hroom.hasMemberCharts) hallμ
      hsμ,
    forall_isMarkedAt_old_iff τ hn (hasMemberCharts_cut_of_alongRoom hn hroom hM) hall hsτ, e₁, e₂]

/-- **So the families new in the middle.** -/
theorem new_middle_alongSet_iff :
    ((∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers μ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers μ s)) ↔
    (∀ s, IsMarkedAt (middleCondition k n ((p : ℕ) + 1)) (simplexMembers τ s)) ∧
      ¬ ∀ s, IsMarkedAt (filtrationCondition k n ((p : ℕ) + 1)) (simplexMembers τ s) := by
  obtain ⟨hsμ, hsτ⟩ := forall_isStarAt_alongSet hn hroom hT hbox hμ hμI hI hM hstar
  obtain ⟨e₁, e₂⟩ := fold_alongSet_eq hn hroom hT hbox hμ hμI hI hM
  rw [new_middle_iff μ hn (hasMemberCharts_alongSet hn hμ hroom.hasMemberCharts) hallμ hsμ,
    new_middle_iff τ hn (hasMemberCharts_cut_of_alongRoom hn hroom hM) hall hsτ, e₁, e₂]

end Family

section Part

variable {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {Q : CobordismGeneral.CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  {μ τ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K L.unop.len}
  {J : ∀ i, IntSimplex (d.unop i).len L.unop.len} {ζ T : (Fin (L.unop.len + 1) → ℝ) → ℝ}
include hn hBP hall

/-- **It keeps the new middle** of the part at the births. -/
theorem mem_newPart_of_alongSet (hroom : IsAlongRoom p σ J ζ)
    (hT : ∀ s : ExtSimplex L.unop.len, T s.1 ∈ Icc (0 : ℝ) 1) (hbox : ChordKeepsBox σ J ζ T)
    (hμ : μ.toPBordSimplex.M = alongSet p σ.M ζ T J) (hμI : μ.I = J) (hI : τ.I = J)
    (hM : τ.M = σ.M ∩ Prod.snd ⁻¹' boxFamily J)
    (hμmem : μ ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hτmem : τ ∈ (birthPart π p Q B IsStarMember d).obj L)
    (hnew : τ ∈ (newPart h.mem_of_simplicial d).obj L) :
    μ ∈ (newPart h.mem_of_simplicial d).obj L :=
  (mem_newPart_iff_new_middle h hBP hμmem).2
    ((new_middle_alongSet_iff hn hroom hT hbox hμ hμI hI hM hτmem.2 (hall _ hμmem.1.2)
      (hall _ hτmem.1.2)).2 ((mem_newPart_iff_new_middle h hBP hτmem).1 hnew))

end Part

end TangleGeneral.Higher
