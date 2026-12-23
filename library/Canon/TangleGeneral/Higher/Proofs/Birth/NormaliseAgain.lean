import Canon.TangleGeneral.Higher.Proofs.Birth.FormMember
import Canon.TangleGeneral.Higher.Proofs.Birth.MiddleOrStar
import Canon.TangleGeneral.Higher.Proofs.Birth.NewReach
import Canon.TangleGeneral.Higher.Proofs.Birth.ZoomStar

/-!
# Zooms of births through trimming

Zooms commute with trimming, after which the members of a birth have charts.  So zooms which keep
the forms of members with charts keep the part at the births and its new middle, whatever their
numbers.

## Main results

* `TangleGeneral.Higher.zoomValued_trimTangle`: zooms commute with trimming.
* `TangleGeneral.Higher.zoomValued_mem_birthPart`: zooms keeping the forms keep the part at the
  births.
* `TangleGeneral.Higher.zoomValued_mem_inf_newPart`: **and its new middle.**
-/

open CategoryTheory Opposite Set HigherBord HigherTangle CobordismGeneral
open TangleGeneral.Excision (trimLo trimHi trimLo_trimLo trimHi_trimHi le_trimLo trimHi_le
  trimLo_lt_trimHi)
open TangleGeneral.Labels (LabelledSimplex pathStart labelModel regridLabels)
open TangleGeneral.Generation (AmbientMove)
open TangleGeneral.Local (Sub)
open TangleGeneral.Generation (newPart)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

section Trim

variable {k n l : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k n)} {K : Fin (k + n) → ℕ}
  {b a : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
  (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)

/-- Zoomed intervals shrink to the shrunk ones zoomed. -/
theorem rateTimes_zoomIntervals (I : ∀ i, IntSimplex (K i) l) :
    zoomIntervals hb ha hpos (rateTimes r hr hr' I) =
      rateTimes r hr hr' (zoomIntervals hb ha hpos I) := by
  funext i
  refine IntSimplex.ext (funext₂ fun j s ↦ ?_) (funext₂ fun j s ↦ ?_)
  all_goals
    obtain ⟨e₁, e₂⟩ := zoomIntervals_eq hb ha hpos (rateTimes r hr hr' I) i j s
    obtain ⟨f₁, f₂⟩ := rateTimes_eq r hr hr' (zoomIntervals hb ha hpos I) i j s
    obtain ⟨g₁, g₂⟩ := zoomIntervals_eq hb ha hpos I i j s
    obtain ⟨h₁, h₂⟩ := rateTimes_eq r hr hr' I i j s
    simp only [e₁, e₂, f₁, f₂, h₁, h₂, trimLo, trimHi, g₁, g₂]
    field_simp [(hpos s.1 i).ne']
    ring

/-- **Zooms commute with trimming**, whatever values follow. -/
theorem zoomValued_trimTangle
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l) :
    zoomValued hb ha hpos act (trimTangle ρ r hr hr') =
      trimTangle (zoomValued hb ha hpos act ρ) r hr hr' := by
  have hI := rateTimes_zoomIntervals hb ha hpos r hr hr' ρ.I
  refine LabelledSimplex.ext_label (PBordSimplex.ext hI (Set.ext fun x ↦ ?_)) fun _ _ _ ↦ rfl
  show ((zoomMove hb ha hpos).pullback x ∈ ρ.M ∧
      ((zoomMove hb ha hpos).pullback x).2 ∈ boxFamily (rateTimes r hr hr' ρ.I)) ∧
      x.2 ∈ boxFamily (zoomIntervals hb ha hpos (rateTimes r hr hr' ρ.I)) ↔
    ((zoomMove hb ha hpos).pullback x ∈ ρ.M ∧ x.2 ∈ boxFamily (zoomIntervals hb ha hpos ρ.I)) ∧
      x.2 ∈ boxFamily (rateTimes r hr hr' (zoomIntervals hb ha hpos ρ.I))
  rw [← hI, mem_boxFamily_zoomIntervals, mem_boxFamily_zoomIntervals]
  exact ⟨fun h ↦ ⟨⟨h.1.1, ρ.subset_box _ h.1.1⟩, h.2⟩, fun h ↦ ⟨⟨h.1.1, h.2⟩, h.2⟩⟩

/-- With nothing shifted or rescaled the zoom is the identity. -/
theorem zoomLabelled_eq_self (α : TwistAction k n V)
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (h : ∀ s : ExtSimplex l, b s.1 = 0 ∧ a s.1 = 1) : zoomLabelled hb ha hpos α ρ = ρ :=
  (zoomMove hb ha hpos).moveLabelled_eq_self
    (fun s t v ↦ zoomMove_toFun_of_eq hb ha hpos (h s).1 (h s).2 t v) _ _
    (funext fun i ↦ IntSimplex.ext
      (funext₂ fun j s ↦ by simp [(zoomIntervals_eq hb ha hpos ρ.I i j s).1, (h s).1, (h s).2])
      (funext₂ fun j s ↦ by simp [(zoomIntervals_eq hb ha hpos ρ.I i j s).2, (h s).1, (h s).2]))
    _ _ α

end Trim

variable {k n j : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))}

/-- The form near the centred box after trimming gives it before. -/
theorem hasBirthFormNear_of_trimTangle {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}
    {l : ℕ} {K : Fin (k + (n + 1)) → ℕ}
    (σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) K l)
    (r : ExtSimplex l → ℝ) (hr : ExtSimplex.IsSmooth r) (hr' : ∀ s, r s ∈ Ioc (0 : ℝ) 1)
    (s : ExtSimplex l) (h : HasBirthFormNear p Q (simplexMembers (trimTangle σ r hr hr') s)) :
    HasBirthFormNear p Q (simplexMembers σ s) := by
  obtain ⟨c, hc, hf⟩ := (hasBirthFormNear_simplexMembers_iff _ s).1 h
  refine (hasBirthFormNear_simplexMembers_iff σ s).2
    ⟨r s * c, ⟨mul_pos (hr' s).1 hc.1, (mul_le_of_le_one_left hc.1.le (hr' s).2).trans hc.2⟩, ?_⟩
  rw [simplexMembers_trimTangle] at hf
  refine Eq.subst (motive := HasBirthForm p Q) ?_ hf
  refine ((labelModel (markProj π (Mark k n))).regrid_regrid _ fun i ↦
    ⟨le_trimLo hc.2 (trimLo_lt_trimHi (hr' s).1 ((σ.I i).lt 0 s)).le,
      trimHi_le hc.2 (trimLo_lt_trimHi (hr' s).1 ((σ.I i).lt _ s)).le⟩).trans ?_
  show regridLabels _ _ _ = regridLabels _ _ _
  rw [← trimLo_trimLo, ← trimHi_trimHi]

variable {ι : Type*} {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ}
  {B : Sub (markedTangles π (Mark k n))} {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {L : SimplexCategoryᵒᵖ} {b a : (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
  (hQ : IsOpenCondition (IsPairClass g j)) (hn : 1 ≤ n)
  (hB : memberwiseSub (HasBirthFormNear p (IsPairClass g j)) (fun g _ h ↦ h.restrict g) ≤ B)
  (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)

/-- The axis is the last horizontal direction. -/
private theorem shift_axisDir (s : ExtSimplex L.unop.len) (i : Fin (k + n))
    (hi : (i : ℕ) + 1 = k + n) : b s.1 i.castSucc = b s.1 (axisDir k n) :=
  congrArg (b s.1) (Fin.ext (by simp [axisDir]; omega))

variable (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex L.unop.len) × Mark k n,
    Mark k n))
  (hnear : ∀ (τ : LabelledSimplex (r := 0) (e := k) (n := n + 1)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len)
    (s : ExtSimplex L.unop.len) dom φ F sh,
    IsBirthChart (l := 0) p (memberOverPoint τ.M s) dom φ F sh →
      HasMemberAxisData p (IsPairClass g j) (simplexMembers τ s) dom φ F →
        HasBirthFormNear p (IsPairClass g j) (simplexMembers (zoomValued hb ha hpos act τ) s))

include hπ hQ hn hB hnear in
/-- **Zooms which keep the forms keep the part at the births.**  There is a trimming after which
both families have the forms. -/
theorem zoomValued_mem_birthPart (z : ((markedTangles π (Mark k n)).obj d).obj L)
    (hz : z ∈ (birthPart π p (IsPairClass g j) B IsStarMember d).obj L) :
    zoomValued hb ha hpos act
        (z : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) ∈
        (birthPart π p (IsPairClass g j) B IsStarMember d).obj L ∧
      ∃ (c : ExtSimplex L.unop.len → ℝ) (hc : ExtSimplex.IsSmooth c)
        (hc' : ∀ s, c s ∈ Ioc (0 : ℝ) 1),
        let τ := trimTangle (z : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) c hc hc'
        HasMemberCharts τ.toPBordSimplex p ∧
          τ ∈ (birthPart π p (IsPairClass g j) B IsStarMember d).obj L ∧
          zoomValued hb ha hpos act τ ∈
            (birthPart π p (IsPairClass g j) B IsStarMember d).obj L := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z
  let Y := memberwisePart (π := π) (V := Mark k n) (HasBirthFormNear p (IsPairClass g j)) d
  let u : (Y : SSet).obj L := ⟨z, hz.1.1⟩
  let c := rampRate (fun _ : Fin (L.unop.len + 1) ↦ (1 : ℝ))
    ((formRates hπ hQ (Z := Y) fun w s ↦ w.2 s).choice u)
  have hcs : ExtSimplex.IsSmooth c := isSmooth_rampRate _
    ((formRates hπ hQ (Z := Y) fun w s ↦ w.2 s).isSmooth_choice u)
  have hc' : ∀ s, c s ∈ Ioc (0 : ℝ) 1 := fun s ↦
    rampRate_mem _ (choice_formRates_mem hπ hQ (Z := Y) (fun w s ↦ w.2 s) u s)
  have hform : ∀ s, HasBirthForm p (IsPairClass g j)
      (simplexMembers (trimTangle σ c hcs hc') s) :=
    hasBirthForm_trimmedAt_one hπ hQ (Z := Y) (fun w s ↦ w.2 s) u
  have hτ := mem_birthPart_of_le hB (trimTangle σ c hcs hc')
    (fun s ↦ hasBirthFormNear_of_hasBirthForm _ s (hform s))
    fun s ↦ (isStarMember_trimTangle_iff σ c hcs hc' hn s).2 (hz.2 s)
  have hcharts := hasMemberCharts_of_hasBirthForm _ hform
  have hform' : ∀ s, HasBirthFormNear p (IsPairClass g j) (simplexMembers
      (zoomValued hb ha hpos act (trimTangle σ c hcs hc')) s) := fun s ↦ by
    obtain ⟨dom, φ, F, sh, h, hdata⟩ := exists_memberChart_of_hasBirthForm _ (hform s)
    exact hnear _ s _ _ _ _ h hdata
  have hstar : ∀ s, IsStarMember (simplexMembers
      (zoomValued hb ha hpos act (trimTangle σ c hcs hc')) s) := fun s ↦
    (isStarMember_zoomLabelled_iff hb ha hpos _ _ shift_axisDir hcharts hn).2 (hτ.2 s)
  refine ⟨mem_birthPart_of_le hB _ (fun s ↦ ?_) fun s ↦ ?_, c, hcs, hc', hcharts, hτ,
    mem_birthPart_of_le hB _ hform' hstar⟩
  · have := hform' s
    rw [zoomValued_trimTangle] at this
    exact hasBirthFormNear_of_trimTangle _ _ _ _ s this
  · have := hstar s
    rw [zoomValued_trimTangle] at this
    exact (isStarMember_trimTangle_iff _ c hcs hc' hn s).1 this

variable {P : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
    ((markedTangles π (Mark k n)).obj K).obj L → Prop}
  {hP : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition P}
  (h : IsCentredStep (newMarking π (filtrationCondition k n ((p : ℕ) + 1)))
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hP))
  (hBP : ∀ {d L} (z : ((markedTangles π (Mark k n)).obj d).obj L), B.Mem z → P z)
  (hall : B ≤ markedSub (filtrationCondition k n ((p : ℕ) + 2)) π)

include hπ hQ hn hB hnear hBP hall in
/-- **Zooms which keep the forms keep the new middle of the part at the births.** -/
theorem zoomValued_mem_inf_newPart
    (z : ((birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
      ((markedTangles π (Mark k n)).obj d).Subcomplex) : SSet).obj L) :
    zoomValued hb ha hpos act
        (z.1 : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n)))
          (fun i ↦ (d.unop i).len) L.unop.len) ∈
      (birthPart π p (IsPairClass g j) B IsStarMember d ⊓ newPart h.mem_of_simplicial d :
        ((markedTangles π (Mark k n)).obj d).Subcomplex).obj L := by
  obtain ⟨hZ, c, hc, hc', hcharts, hτ, hZτ⟩ :=
    zoomValued_mem_birthPart hπ hQ hn hB hb ha hpos act hnear z.1 z.2.1
  refine ⟨hZ, (mem_newPart_iff_new_middle h hBP hZ).2 ?_⟩
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z.1
  have he := zoomValued_trimTangle hb ha hpos c hc hc' act σ
  have e₁ := fun {G₀ : MarkCondition k (n + 1) (Mark k n)} (h₀ : IsGoodOffHorizontal π G₀) ↦
    markedSub_trimTangle_iff h₀ z.1 c hc hc'
  have e₂ := fun {G₀ : MarkCondition k (n + 1) (Mark k n)} (h₀ : IsGoodOffHorizontal π G₀) ↦
    (iff_of_eq (congrArg (fun τ ↦ (markedSub G₀ π).Mem (K := d) (l := L) τ) he)).trans
      (markedSub_trimTangle_iff h₀ (zoomValued hb ha hpos act σ) c hc hc')
  obtain ⟨hmid, hold⟩ := (mem_newPart_iff_new_middle h hBP z.2.1).1 z.2.2
  exact ((new_middle_zoomLabelled_iff hb ha hpos _ _ shift_axisDir hcharts hn
    (hall _ hτ.1.2) (hall _ hZτ.1.2) fun s ↦ (isStarMember_simplexMembers_iff _ _
      (inter_eq_left.2 fun x hx ↦ (trimTangle σ c hc hc').toPBordSimplex.subset_box x hx).symm
      (fun _ _ _ ↦ le_rfl) (fun _ _ _ ↦ le_rfl) (fun _ _ ↦ rfl) hn hcharts s).1 (hτ.2 s)).2
    ⟨(e₁ (isGoodOffHorizontal_classCondition _ _)).2 hmid,
      mt (e₁ (isGoodOffHorizontal_classCondition _ _)).1 hold⟩).imp
    (e₂ (isGoodOffHorizontal_classCondition _ _)).1
    (mt (e₂ (isGoodOffHorizontal_classCondition _ _)).2)

end TangleGeneral.Higher
