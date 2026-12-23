import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossShrunk
import Canon.TangleGeneral.Higher.Proofs.Birth.HalveStage
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegAcross
import Canon.TangleGeneral.Higher.Proofs.Birth.NewLegRows

/-!
# The cuts of the contraction across the axis in the chain of the new leg

The new leg flattens and shrinks from the squeeze, squeezes again, halves the intervals, narrows
the rows about the centres of the leg at its rate and passes to the inner intervals.  Each of these
after the shrink cuts down, so the family is a part of the shrunk one with rows in the narrowed
intervals, and its contraction into the boxes squeezed again has its cuts.

## Main results

* `TangleGeneral.Higher.ends_le_of_boxFamily_subset`: the ends of smaller boxes.
* `TangleGeneral.Higher.narrowed_part`: what narrowing leaves of the shrunk family.
* `TangleGeneral.Higher.hasAcrossCuts_narrowed`: the cuts after any such narrowing.
* `TangleGeneral.Higher.mem_birthHalveStage_iff`: the end of the halving is a part of the shrink.
* `TangleGeneral.Higher.hasAcrossCuts_birthNarrowStage`: **the cuts in the chain.**
-/

open CategoryTheory Simplicial Opposite Set Function HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The third derivative is valued in a space of iterated linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- **The ends of boxes in boxes are inside.** -/
theorem ends_le_of_boxFamily_subset {N l : ℕ} {K K' : Fin N → ℕ} {I : ∀ i, IntSimplex (K i) l}
    {J : ∀ i, IntSimplex (K' i) l} (h : boxFamily J ⊆ boxFamily I) (i : Fin N)
    (s : ExtSimplex l) :
    (I i).a 0 s ≤ (J i).a 0 s ∧ (J i).b (Fin.last _) s ≤ (I i).b (Fin.last _) s := by
  have hlt : ∀ j, (J j).a 0 s < (J j).b (Fin.last _) s := fun j ↦
    ((J j).lt 0 s).trans_le ((J j).b_mono 0 _ (Fin.zero_le _) s)
  refine (Ioo_subset_Ioo_iff (hlt i)).1 fun v hv ↦ ?_
  let q := update (fun j ↦ ((J j).a 0 s + (J j).b (Fin.last _) s) / 2) i v
  have hq : (q, s) ∈ boxFamily J := fun j ↦ by
    rcases eq_or_ne j i with rfl | hj
    · simpa [q] using hv
    · have := hlt j
      simp only [q, update_of_ne hj]
      constructor <;> linarith
  simpa [q] using h hq i

section Leg

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((markedTangles π (Mark k n)).obj d).Subcomplex}
  (r : (Z : SSet) ⟶ (markedTangles π (Mark k n)).obj d)
  (hfold : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    Nonempty (FoldStar (LabelledSimplex.toPBordSimplex (r.app L z))))
  (hn : 0 < n)
  (hcharts : ∀ {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L),
    HasMemberCharts (LabelledSimplex.toPBordSimplex (r.app L z)) p)
  (hdown : ∀ ⦃L : SimplexCategoryᵒᵖ⦄ (z : (Z : SSet).obj L) (s : ExtSimplex L.unop.len),
    ∃ Y ∈ Icc ((innerStart r hfold).value z s) ((innerEnd r hfold).value z s),
      deriv (fun W ↦ foldValue (reachedFamily r z).toPBordSimplex (W, s)) Y < 0)
  (flat : SmoothMargins (Z : SSet) ℝ)
  (hflat : ∀ ⦃L⦄ (z : (Z : SSet).obj L) s, IsUpperSet {Λ | flat.Allows z s Λ})
  (α : TwistAction k (n + 1) (Mark k n))

/-- **A narrowed part of the shrunk family** on the inner intervals is a part of it with rows in
the intervals narrowed about the centres at the rate. -/
theorem narrowed_part {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hM : ∀ x, x ∈ σ.M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
      x.2 ∈ boxFamily σ.I)
    (hbox : boxFamily σ.I ⊆ boxFamily (reachedEnd r hfold z))
    (hrows : ∀ i, i < axisDir k n → ∀ j s, ((reachedFamily r z).I i).a j s ≤ (σ.I i).a j s ∧
      (σ.I i).b j s ≤ ((reachedFamily r z).I i).b j s)
    {c : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex L.unop.len → ℝ}
    (h : IsNarrowing p σ.toPBordSimplex c g R) (hcs : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
    (hRs : ExtSimplex.IsSmooth R) (hc : c = legCentre r hfold hn hcharts hdown z)
    (hR : ∀ s, R s = (legRate r hfold hn hcharts).value z s) :
    let τ := innerCut (h.narrowed hcs hRs) fun _ ↦ 1
    (∀ x, x ∈ τ.M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
      x.2 ∈ boxFamily τ.I) ∧
    (∀ i, axisDir k n ≤ i → ∀ s, (reachedEnd r hfold z i).a 0 s ≤ (τ.I i).a 0 s ∧
      (τ.I i).b (Fin.last _) s ≤ (reachedEnd r hfold z i).b (Fin.last _) s) ∧
    ∀ i, i < axisDir k n → ∀ j s,
      (narrowIntervals p (reachedFamily r z).I (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).a j s ≤ (τ.I i).a j s ∧
        (τ.I i).b j s ≤ (narrowIntervals p (reachedFamily r z).I
          (isSmooth_legCentre r hfold hn hcharts hdown z)
          (isSmooth_legRate r hfold hn hcharts z)
          (fun s ↦ (legRate_spec r hfold hn hcharts z s).1.1) i).b j s := by
  intro τ
  have hin : boxFamily (innerRamp (h.intervals hcs hRs) fun _ ↦ 1) ⊆
      boxFamily (h.intervals hcs hRs) := boxFamily_innerRamp_subset _ _
  have hnar : boxFamily (h.intervals hcs hRs) ⊆ boxFamily σ.I := h.boxFamily_subset hcs hRs
  refine ⟨fun x ↦ ?_, fun i _ s ↦ ends_le_of_boxFamily_subset ((hin.trans hnar).trans hbox) i s,
    fun i hi j s ↦ ?_⟩
  · change (x ∈ σ.M ∧ x.2 ∈ boxFamily (h.intervals hcs hRs)) ∧
      x.2 ∈ boxFamily (innerRamp (h.intervals hcs hRs) fun _ ↦ 1) ↔
        _ ∧ x.2 ∈ boxFamily (innerRamp (h.intervals hcs hRs) fun _ ↦ 1)
    rw [hM]
    exact ⟨fun e ↦ ⟨e.1.1.1, e.2⟩, fun e ↦ ⟨⟨⟨e.1, hnar (hin e.2)⟩, hin e.2⟩, e.2⟩⟩
  · have hil : i ≠ Fin.last (k + n) := (hi.trans_le (Fin.le_last _)).ne
    change _ ≤ (innerRamp (h.intervals hcs hRs) (fun _ ↦ 1) i).a j s ∧
      (innerRamp (h.intervals hcs hRs) (fun _ ↦ 1) i).b j s ≤ _
    rw [innerRamp_of_ne _ _ hil]
    have h₁ := (hrows i hi j s).1
    have h₂ := (hrows i hi j s).2
    by_cases hr : IsNarrowRow k n p i
    · have hpos : 0 < (legRate r hfold hn hcharts).value z s :=
        (legRate_spec r hfold hn hcharts z s).1.1
      simp only [IsNarrowing.intervals, narrowIntervals_of_mem p _ _ _ _ hr, hc, hR]
      constructor <;> nlinarith
    · simp only [IsNarrowing.intervals, narrowIntervals_of_not_mem p _ _ _ _ hr]
      exact ⟨h₁, h₂⟩

/-- **The cuts after narrowing** a part of the shrunk family about the centres at the rate and
passing to the inner intervals. -/
theorem hasAcrossCuts_narrowed {L : SimplexCategoryᵒᵖ} (z : (Z : SSet).obj L)
    {σ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
      (fun i ↦ (d.unop i).len) L.unop.len}
    (hM : ∀ x, x ∈ σ.M ↔ x ∈ (shrinkImage r hfold hn hcharts hdown flat hflat α (fun _ ↦ 1) z).M ∧
      x.2 ∈ boxFamily σ.I)
    (hbox : boxFamily σ.I ⊆ boxFamily (reachedEnd r hfold z))
    (hrows : ∀ i, i < axisDir k n → ∀ j s, ((reachedFamily r z).I i).a j s ≤ (σ.I i).a j s ∧
      (σ.I i).b j s ≤ ((reachedFamily r z).I i).b j s)
    {c : ExtSimplex L.unop.len → Fin (k + (n + 1)) → ℝ} {g R : ExtSimplex L.unop.len → ℝ}
    (h : IsNarrowing p σ.toPBordSimplex c g R) (hcs : ∀ i, ExtSimplex.IsSmooth fun s ↦ c s i)
    (hRs : ExtSimplex.IsSmooth R) (hc : c = legCentre r hfold hn hcharts hdown z)
    (hR : ∀ s, R s = (legRate r hfold hn hcharts).value z s)
    (hcτ : HasMemberCharts (innerCut (h.narrowed hcs hRs) fun _ ↦ 1).toPBordSimplex p)
    (D : FoldStar (innerCut (h.narrowed hcs hRs) fun _ ↦ 1).toPBordSimplex)
    {T : (Fin (L.unop.len + 1) → ℝ) → ℝ} (hT : ContDiff ℝ ∞ T)
    (hT01 : ∀ s : ExtSimplex L.unop.len, T s.1 ∈ Icc (0 : ℝ) 1) :
    HasAcrossCuts p (innerCut (h.narrowed hcs hRs) fun _ ↦ 1).toPBordSimplex T
      (foldIntervals D.toProfile D.isSmooth fun _ ↦ 1) := by
  obtain ⟨hM', hends, hI⟩ := narrowed_part r hfold hn hcharts hdown flat hflat α z hM hbox hrows h
    hcs hRs hc hR
  exact hasAcrossCuts_shrinkImage r hfold hn hcharts hdown flat hflat α z hcτ D hM' hends
    (fun i hi j s ↦ ⟨j, hI i hi j s⟩) hT hT01

end Leg

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {ι : Type*} [Finite ι]
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {j : ℕ} {B : Sub (markedTangles π (Mark k n))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hn : 1 ≤ n) (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)
  (T : SimplexData (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet)
  (flat : SmoothMargins (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet ℝ)
  (hflat : ∀ ⦃L⦄ (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s,
      IsUpperSet {Λ | flat.Allows z s Λ})

/-- **The end of the halving is a part of the shrunk family**, inside the squeezed boxes and in
the intervals of the first map before the axis. -/
theorem mem_birthHalveStage_iff {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    let r := birthNewMap (d := d) h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _)
    let σ := reachedFamily (stageEnd T (birthHalveStage h hn hπ hB hBP hall T flat hflat)) z
    (∀ x, x ∈ σ.M ↔ x ∈ (shrinkImage r
        (nonempty_foldStar_birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB _)
        (descends_birthNewMap h hn hBP hπ (isOpenCondition_isPairClass g j) hB _ hall) flat hflat
        (markTwistAction k n) (fun _ ↦ 1) z).M ∧ x.2 ∈ boxFamily σ.I) ∧
      boxFamily σ.I ⊆ boxFamily (reachedEnd r
        (nonempty_foldStar_birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB _) z) ∧
        ∀ i, i < axisDir k n → ∀ j s, ((reachedFamily r z).I i).a j s ≤ (σ.I i).a j s ∧
          (σ.I i).b j s ≤ ((reachedFamily r z).I i).b j s := by
  intro r σ
  let τ := shrinkImage r
    (nonempty_foldStar_birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB _) hn
    (hasMemberCharts_birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB _)
    (descends_birthNewMap h hn hBP hπ (isOpenCondition_isPairClass g j) hB _ hall) flat hflat
    (markTwistAction k n) (fun _ ↦ 1) z
  let D₀ := T.choose z
  have hz : T.toSimplex D₀ = z := T.toSimplex_choose z
  let last := birthShrinkStage h hn hπ hB hBP hall T flat hflat
  let ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n)))
    (fun i ↦ (d.unop i).len) L.unop.len := (squeezeAgainMap T last).app L (T.toSimplex D₀)
  have hρ : ρ = innerCut τ fun _ ↦ 1 := by
    refine (trimmedInnerMap_app T last D₀).trans (congrArg (fun v ↦ innerCut v fun _ ↦ 1) ?_)
    exact (toSimplex_shrinkStage _ _ hn _ _ flat hflat (markTwistAction k n) T
      (fun w z ↦
        shrinkImage_birthNewMap_mem h hn hBP hall hπ hB (SimplexData.self _) flat hflat w z)
      _ D₀).trans
      (by rw [hz])
  obtain ⟨C⟩ := nonempty_foldStar_squeezeAgainMap (isBirthSubpart_inf_newPart h hBP) T hn last
    (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) (T.toSimplex D₀)
  have hσ : σ = halvedTangle (squeezeFold ρ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1)
      fun _ ↦ 1 := by
    show (stageEnd T _).app L z = _
    rw [← hz, stageEnd_app]
    exact (toSimplex_halveStage T hB hn (isBirthSubpart_inf_newPart h hBP) _ _).trans
      (congrArg (fun v ↦ halvedTangle v fun _ ↦ 1)
        (toSimplex_squeezeAgainStage hB (isBirthSubpart_inf_newPart h hBP) T hn last
          (hasBirthForm_birthShrinkStage h hn hπ hB hBP hall T flat hflat) _ D₀ C))
  have hhalf : boxFamily σ.I ⊆ boxFamily (foldIntervals C.toProfile C.isSmooth fun _ ↦ 1) := by
    rw [hσ]
    exact fun q hq i ↦ ⟨(halvedTangle_I _ _ i 0 q.2).1.trans_lt (hq i).1,
      (hq i).2.trans_le (halvedTangle_I _ _ i (Fin.last _) q.2).2.1⟩
  have hfI : boxFamily σ.I ⊆ boxFamily ρ.I :=
    hhalf.trans (boxFamily_foldIntervals_subset _ _ _ hn)
  have hmem : ∀ x, x ∈ σ.M ↔ x ∈ ρ.M ∧ x.2 ∈ boxFamily σ.I := fun x ↦ by
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · have hb := σ.subset_box x hx
      rw [hσ] at hx
      exact ⟨hx.1.1, hb⟩
    · obtain ⟨hx, hb⟩ := hx
      have hb' := hhalf hb
      rw [hσ] at hb ⊢
      exact ⟨⟨hx, hb'⟩, hb⟩
  have hrow : ∀ i, i < axisDir k n → ∀ j s, (ρ.I i).a j s ≤ (σ.I i).a j s ∧
      (σ.I i).b j s ≤ (ρ.I i).b j s := fun i hi j s ↦ by
    have e := foldIntervals_of_ne C.toProfile C.isSmooth (fun _ ↦ 1) hi.ne
      (hi.trans_le (Fin.le_last _)).ne
    obtain ⟨h₁, h₂, -⟩ := halvedTangle_I
      (squeezeFold ρ C.toProfile C.isFold C.isSmooth hn fun _ ↦ 1) (fun _ ↦ 1) i j s
    rw [← hσ] at h₁ h₂
    exact ⟨(congrArg (fun J : IntSimplex _ _ ↦ J.a j s) e).symm.trans_le h₁,
      h₂.trans_eq (congrArg (fun J : IntSimplex _ _ ↦ J.b j s) e)⟩
  have hρI : ρ.I = innerRamp τ.I fun _ ↦ 1 := congrArg (fun v ↦ v.I) hρ
  have hρM : ρ.M = (innerCut τ fun _ ↦ 1).M := congrArg (fun v ↦ v.M) hρ
  refine ⟨fun x ↦ (hmem x).trans ?_,
    (hρI ▸ hfI).trans (boxFamily_innerRamp_subset τ.I _), fun i hi j s ↦ ?_⟩
  · rw [hρM]
    exact ⟨fun e ↦ ⟨e.1.1, e.2⟩, fun e ↦ ⟨⟨e.1, (hρI ▸ hfI) e.2⟩, e.2⟩⟩
  · have hil : i ≠ Fin.last (k + n) := (hi.trans_le (Fin.le_last _)).ne
    have e : ρ.I i = (reachedFamily r z).I i := by
      rw [hρI]
      exact (innerRamp_of_ne τ.I _ hil).trans (foldIntervals_of_ne _ _ _ hi.ne hil)
    rw [← e]
    exact hrow i hi j s

variable (C : NarrowChoice (stageEnd T (birthHalveStage h hn hπ hB hBP hall T flat hflat)) p)

/-- The end of the narrowing on inner intervals. -/
theorem squeezeAgainMap_birthNarrowStage {L : SimplexCategoryᵒᵖ}
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    (squeezeAgainMap T (birthNarrowStage h hn hB hBP _
      (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C)).app L z =
      innerCut (C.image (fun _ ↦ 1) z) fun _ ↦ 1 := by
  rw [← T.toSimplex_choose z]
  refine (trimmedInnerMap_app T _ _).trans (congrArg (fun v ↦ innerCut v fun _ ↦ 1) ?_)
  exact toSimplex_narrowAgainStage T _ hB hn inf_le_left
    (fun hz ↦ (isBirthSubpart_inf_newPart h hBP).mem_of_points hz)
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C _ _

variable
  (hcentre : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L), C.centre z =
      legCentre (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)
        (descends_birthNewMap h hn hBP hπ _ hB _ hall) z)
  (hrate : ∀ {L : SimplexCategoryᵒᵖ} (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
    newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) s, C.rate z s =
      (legRate (birthNewMap h hn hπ (isOpenCondition_isPairClass g j) hB (SimplexData.self _))
        (nonempty_foldStar_birthNewMap h hn hπ _ hB _) hn
        (hasMemberCharts_birthNewMap h hn hπ _ hB _)).value z s)

include hcentre hrate in
/-- **The cuts in the chain of the new leg**: narrowing about the centres of the leg at its rate
leads to families whose contraction into the boxes squeezed again has its cuts. -/
theorem hasAcrossCuts_birthNarrowStage {L : SimplexCategoryᵒᵖ}
    (w : Fin (L.unop.len + 1) → ℝ)
    (z : (birthPart π p (IsPairClass g j) B IsStarMember d ⊓
      newPart h.mem_of_simplicial d : SSet.Subcomplex _).toSSet.obj L) :
    HasAcrossCuts p (LabelledSimplex.toPBordSimplex ((squeezeAgainMap T
        (birthNarrowStage h hn hB hBP _
          (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C)).app L z))
      (acrossScale w)
      (acrossAgainIntervals (isBirthSubpart_inf_newPart h hBP) T hn _
        (hasBirthForm_birthNarrowStage h hn hB hBP _
          (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C) z) := by
  set last := birthNarrowStage h hn hB hBP _
    (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C
  have hval := squeezeAgainMap_birthNarrowStage h hn hπ hB hBP hall T flat hflat C z
  have hcτ := hasMemberCharts_of_hasBirthForm _ (hasBirthForm_squeezeAgainMap T last
    (hasBirthForm_birthNarrowStage h hn hB hBP _
      (hasBirthForm_birthHalveStage h hn hπ hB hBP hall T flat hflat) C) z)
  obtain ⟨hM, hbox, hrows⟩ := mem_birthHalveStage_iff h hn hπ hB hBP hall T flat hflat z
  have key := fun D ↦ hasAcrossCuts_narrowed _ _ hn _ _ flat hflat (markTwistAction k n) z hM hbox
    hrows (C.isNarrowing_rateAt (fun _ ↦ 1) z) (C.isSmooth_centre z)
    (C.isSmooth_rateAt (fun _ ↦ 1) z) (hcentre z)
    (fun s ↦ by simp [NarrowChoice.rateAt, hrate z s, Generation.vertexRamp_one])
    (hval ▸ hcτ) D (contDiff_acrossScale w) (fun s ↦ acrossScale_mem w s.1)
  have hgen : ∀ (τ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len),
      τ = innerCut (C.image (fun _ ↦ 1) z) (fun _ ↦ 1) → ∀ D : FoldStar τ.toPBordSimplex,
        HasAcrossCuts p τ.toPBordSimplex (acrossScale w) (squeezedEnd τ D) := by
    rintro τ rfl D
    exact key D
  exact hgen _ hval _

end TangleGeneral.Higher
