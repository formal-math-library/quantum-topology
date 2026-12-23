import Canon.TangleGeneral.Higher.Proofs.Birth.FrameReadings
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomProducerEnd

/-!
# The zoom of the straight moves at inflections

The points of the fold at the inflections move smoothly, the straight moves of data there end at
cubics descending at their inflections, with the end of the axis along it, and the halves of the
weights of the data give factors under which the zoomed sources lose their weights.  Their planes
are lifts along the slopes of the values, so the zoomed graphs stay in the new middle of the part at
the births where the second derivatives at the time one are allowed for the data.

## Main definitions

* `TangleGeneral.Higher.inflectionBase`: the positions of the source points.
* `TangleGeneral.Higher.CoordinateFactors.ofFrameData`: **the factors of the weights of data.**

## Main results

* `TangleGeneral.Higher.inflectionSource_eq_euclidVectorL`: the points have these positions.
* `TangleGeneral.Higher.FrameChoice.ofFrameData_end`: **what the numbers at the end ask.**
* `TangleGeneral.Higher.CoordinateFactors.factor_ofFrameData`: the factors at the sources.
* `TangleGeneral.Higher.FrameChoice.ofFrameData_weightedZoom_mem`: **the zoom keeps the part.**
-/

open CategoryTheory Opposite Matrix Set HigherBord HigherTangle
open CobordismGeneral (IsOpenCondition)
open TangleGeneral.Continuous
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in spaces of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n i : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

section Base

variable {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
  {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l}

/-- **The positions of the points of the fold at the inflections**, off the simplex those of its
projection. -/
def inflectionBase
    (σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
    (u : Fin (l + 1) → ℝ) : Fin (k + (n + 1)) → ℝ :=
  foldPoint σ.toPBordSimplex (foldInflection σ.toPBordSimplex (toSimplex u), toSimplex u)

variable (hn : 1 ≤ n) (hc : HasMemberCharts σ.toPBordSimplex p)
  (hex : ∀ s, ∃ Y, IsFoldInflection σ.toPBordSimplex s Y)
include hn hc hex

/-- They are smooth. -/
theorem contDiff_inflectionBase : ContDiff ℝ ∞ (inflectionBase σ) :=
  contDiff_toSimplex_of_isSmooth (hc.isSmooth_foldPoint_inflection hn hex)

/-- **The sources at the inflections have these positions.** -/
theorem inflectionSource_eq_euclidVectorL (s : ExtSimplex l) :
    inflectionSource hn hc hex s = euclidVectorL (k + (n + 1)) (inflectionBase σ s.1) := by
  rw [inflectionBase, toSimplex_val]
  ext (j | j)
  · exact j.elim0
  · rfl

end Base

variable {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {ι : Type} [Fintype ι]

section Data

variable {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  (S : SimplexData (Z : SSet))
  (r : (Z : SSet) ⟶ (Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d)
  {b : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → C(ExtSimplex L.unop.len, Mark k n)}
  {ax : Fin (k + n)} {hi : i + 1 ≤ n} {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {D : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
  {g : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
  {μ : ∀ {L : SimplexCategoryᵒᵖ}, (Z : SSet).obj L → ExtSimplex L.unop.len → ℝ}
  (h : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
  (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') (z : (Z : SSet).obj L)
    (s : ExtSimplex L'.unop.len),
    D ((Z : SSet).map f z) s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
      (∀ Y, g ((Z : SSet).map f z) (Y, s.1) =
        g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
      μ ((Z : SSet).map f z) s = μ z (ExtSimplex.map f.unop.toOrderHom s))

/-- **The factors of the halves of the weights of the data.** -/
def CoordinateFactors.ofFrameData : CoordinateFactors k n S :=
  CoordinateFactors.ofHalfWeights (fun E s ↦ (D (S.toSimplex E) s).mark.2.2)
    (fun E ↦ by
      choose G hG hGe using (h (S.toSimplex E)).isSmoothFamily.weight
      exact ⟨fun u r ↦ G r u, contDiff_pi.2 hG, fun s ↦ funext fun r ↦ hGe r s⟩)
    (fun e ↦ by rw [e]) fun f E s ↦ by
      rw [S.toSimplex_comap, (hnat f (S.toSimplex E) s).1]

omit [Fintype ι] in
/-- **At the sources they are those of the moved marks.** -/
theorem CoordinateFactors.factor_ofFrameData (hn : 1 ≤ n) {L : SimplexCategoryᵒᵖ} (E : S.Data L)
    (s : ExtSimplex L.unop.len) :
    (CoordinateFactors.ofFrameData S r h hnat).factor E s.1 = halfWeightFactor
      ((markedFamily r b (S.toSimplex E)).label
        ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
            (h (S.toSimplex E)).exists_inflection s, s),
          inflectionSource_mem hn (h (S.toSimplex E)).hasMemberCharts
            (h (S.toSimplex E)).exists_inflection s⟩).1.1.2.2.2 := by
  refine Eq.trans ?_ (congrArg (fun v : Mark k n ↦ halfWeightFactor v.2.2)
    (value_moveSource_one (b (S.toSimplex E)) (r.app L (S.toSimplex E))
      ⟨(inflectionSource hn (h (S.toSimplex E)).hasMemberCharts
      (h (S.toSimplex E)).exists_inflection s, s), inflectionSource_mem hn
        (h (S.toSimplex E)).hasMemberCharts (h (S.toSimplex E)).exists_inflection s⟩)).symm
  refine (congrArg (fun t ↦ halfWeightFactor (D (S.toSimplex E) t).mark.2.2)
    (toSimplex_val s)).trans ?_
  exact congrArg halfWeightFactor ((h (S.toSimplex E)).weight_eq s).symm

include h in
/-- **The straight moves end at cubics descending at their inflections**, the end of the axis
along it. -/
theorem FrameChoice.ofFrameData_end (hn : 1 ≤ n) (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι}
    (hA : A a₀ = 1) {L : SimplexCategoryᵒᵖ} (E : S.Data L) (u : Fin (L.unop.len + 1) → ℝ) :
    let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L (S.toSimplex E)))
      (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E))
    F.lift u (dualRow (F.rows u) (Fin.last i)) ax ≠ 0 ∧ F.endSlope u < 0 ∧
      ∀ Y, F.model (Y, u) = inflectionCubic (F.endInflection u) (F.endValue u) (F.endSlope u) Y :=
  ⟨(h (S.toSimplex E)).endAxis_ne_zero hn hax hA u,
    (h (S.toSimplex E)).endNumbers_spec hn u⟩

end Data

variable {B : Sub (markedTangles π (Mark k n))}
  {A : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hQ : IsOpenCondition (IsPairClass A i)) (hn : 1 ≤ n)
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass A i)) (fun g _ h ↦ h.restrict g) ≤ B)
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (hs : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (S : SimplexData ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
    newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet))
  (r : ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet) ⟶
    (Labelled (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))).obj d)
include hπ hQ hB hBP hall

/-- **The zoom keeps the part**: the zoomed graphs of the magnified frames of data stay in the new
middle of the part at the births where, over the magnification, the second derivatives at the time
one are allowed for the data. -/
theorem FrameChoice.ofFrameData_weightedZoom_mem
    (b : ∀ {L : SimplexCategoryᵒᵖ}, ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex) :
        SSet).obj L → C(ExtSimplex L.unop.len, Mark k n))
    (hb : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') z (s : ExtSimplex L'.unop.len),
      b (((birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).map f z) s =
          b z (ExtSimplex.map f.unop.toOrderHom s))
    (I : ∀ {L : SimplexCategoryᵒᵖ}, ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex) :
        SSet).obj L → ∀ a, IntSimplex (d.unop a).len L.unop.len)
    (hI : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') z,
      I (((birthPart π p (IsPairClass A i) B IsStarMember d ⊓ newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).map f z) =
          fun a ↦ (I z a).spatial f.unop.toOrderHom)
    {ax : Fin (k + n)} {hi : i + 1 ≤ n}
    {D : ∀ {L : SimplexCategoryᵒᵖ}, ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex) :
        SSet).obj L → ExtSimplex L.unop.len → BirthPoint k n}
    {g : ∀ {L : SimplexCategoryᵒᵖ}, ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex) :
        SSet).obj L → ℝ × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {μ : ∀ {L : SimplexCategoryᵒᵖ}, ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
      newPart hs.mem_of_simplicial d : ((markedTangles π (Mark k n)).obj d).Subcomplex) :
        SSet).obj L → ExtSimplex L.unop.len → ℝ}
    (h : ∀ {L : SimplexCategoryᵒᵖ} z, IsFrameData ax hi A p (r.app L z) (b z) (D z) (g z) (μ z))
    (hnat : ∀ {L L' : SimplexCategoryᵒᵖ} (f : L ⟶ L') z (s : ExtSimplex L'.unop.len),
      let z' := ((birthPart π p (IsPairClass A i) B IsStarMember d ⊓
        newPart hs.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).map f z
      D z' s = D z (ExtSimplex.map f.unop.toOrderHom s) ∧
        (∀ Y, g z' (Y, s.1) = g z (Y, (ExtSimplex.map f.unop.toOrderHom s).1)) ∧
        μ z' s = μ z (ExtSimplex.map f.unop.toOrderHom s))
    (hax : (ax : ℕ) + 1 = k + n) {a₀ : ι} (hA : A a₀ = 1) (hp : (p : ℕ) = i)
    (hplaced : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) z,
      let F := inflectionFrame ax hi A (LabelledSimplex.toPBordSimplex (r.app L z)) (D z) (g z)
        (μ z)
      IsPlanePlaced F.centre F.plane (F.timedHeight ax w) (I z))
    (hmem : ∀ {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) z,
      frameGraph ((h z).isStraightFrame hn) (hplaced w z) (markTwistAction k n) (markedFamily r b z)
        (inflectionSource hn (h z).hasMemberCharts (h z).exists_inflection)
        (inflectionSource_mem hn (h z).hasMemberCharts (h z).exists_inflection)
        ((h z).isSource hn hax) ∈
          (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
            newPart hs.mem_of_simplicial d).obj L) :
    let C := FrameChoice.ofFrameData S r hn b hb I hI (markTwistAction k n) h hnat hax hplaced hmem
    ∀ (N : NormalNumbers S) (K : CoordinateFactors k n S)
      {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (E : S.Data L),
      (∀ (s : ExtSimplex L.unop.len) (Y : ℝ),
        let τ := StraightFrame.moveTime (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ)) s.1
        ((C.frame E).axisPoint ax τ Y s.1, s) ∈ boxFamily (C.intervals E) →
          ∀ c ∈ uIcc 0 (deriv (deriv fun W ↦ (C.frame E).profileAt τ W s.1) Y),
            (s, c / μ (S.toSimplex E) s) ∈
              (birthFrame ax hi (D (S.toSimplex E)) (birthSlopeAt ax hi (D (S.toSimplex E)) A)
                (C.frame E).centre (g (S.toSimplex E))).boundSet ax A
                  (fun t ↦ (D (S.toSimplex E) t).covectorRead ax hi)
                  fun t ↦ (D (S.toSimplex E) t).mark.2.2) →
      (N.weightedZoom K C.toGraphChoice (fun E ↦ inflectionBase (r.app _ (S.toSimplex E)))
        (fun E ↦ contDiff_inflectionBase hn (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection)
        fun E s ↦ inflectionSource_eq_euclidVectorL hn (h (S.toSimplex E)).hasMemberCharts
          (h (S.toSimplex E)).exists_inflection s).labelled w E ∈
        (birthPart π p (IsPairClass A i) B IsStarMember d ⊓
          newPart hs.mem_of_simplicial d).obj L := by
  intro C N K L w E hbd
  refine N.labelled_weightedZoom_mem hπ hQ hn hB hs hBP hall K C.toGraphChoice _ _ _ hax rfl w E
    (fun _ ↦ rfl) (fun s ↦ ?_) fun s ↦ ?_
  · exact ⟨_, fun v ↦ (h (S.toSimplex E)).toIsInflectionData.source_lift hn hax
      (inflectionFrame_plane ax hi A (LabelledSimplex.toPBordSimplex (r.app _ (S.toSimplex E)))
        (D (S.toSimplex E)) (g (S.toSimplex E)) (μ (S.toSimplex E)) s) v⟩
  · exact (h (S.toSimplex E)).exists_hasMemberAxisData hn hax hA hp
      (hplaced (fun _ ↦ 1) (S.toSimplex E)) s (hbd s)

end TangleGeneral.Higher

end
