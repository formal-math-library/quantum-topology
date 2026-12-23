import Canon.CobordismGeneral.Generation.Proofs.Classes.Lifting
import Canon.CobordismLow.Structured.Proofs.Continuous.FieldMember
import Canon.Other.Proofs.Lemmas.HigherCategory.Kan.PrismSimplex
import Canon.TangleGeneral.Continuous.Proofs.Walled.Member
import Canon.TangleGeneral.FramedFunctions.Proofs.FramingLift
import Canon.TangleGeneral.FramedFunctions.Proofs.Reading

/-!
# Deforming families of tangles into framed functions

Let values at the points of tangles be read as frames and labels.  A family over a simplex with
values in the class over the boundary is read as a walled family with frames and labels; a tracked
deformation of that into allowed data carries the members and, through the paths of frames and
labels along the track, the values.  So the family extends to one over the simplex times the
interval which starts at it and is in the class at the end and over the boundary.

## Main definitions

* `TangleGeneral.FramedFunctions.deformedMember`: the members of a deformation of a walled family.
* `TangleGeneral.FramedFunctions.readFamily`: the values of a family read as frames and labels.

## Main results

* `TangleGeneral.FramedFunctions.exists_deformed_family`
-/

open CategoryTheory Simplicial Set Canon Canon.Bordism HigherBord CobordismGeneral
open CobordismLow (totalSet)
open CobordismLow.DimensionOne (pullGrid pullFamily)
open CobordismLow.Generic (atParam IsChartBound Move)
open CobordismLow.Opens (value)
open CobordismLow.Tower (Deformation)
open TangleGeneral.Continuous
open scoped unitInterval

noncomputable section

namespace TangleGeneral.FramedFunctions

section Walled

variable {e n m : ℕ} {k : Fin n → ℕ} {L : Type} [TopologicalSpace L] {a : SimplexCategory}
  {τ : StructuredFamily (fieldStructure (labelType n L)) m k a}

/-- The frames at the points of a family with frames and labels span the tangent spaces. -/
theorem span_frame_eq (p : τ.family.total) :
    Submodule.span ℝ (range (value τ p).1) = verticalTangent τ.family.total p.1 := by
  have h := τ.family.finrank_verticalTangent_total p.2
  have hadm := TangentField.isAdmissible (D := labelType n L) τ.str p
  have := h.2
  exact Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 (range_subset_iff.2 hadm.2))
    ((finrank_span_eq_card hadm.1).trans ((Fintype.card_fin n).trans h.1.symm))

/-- A family without coordinates beyond the first `e` has its frames there. -/
theorem isFrameIn_value (h : ∀ p ∈ τ.family.total, ∀ i, e ≤ i → p.1.1 i = 0)
    (p : τ.family.total) : IsFrameIn e (value τ p).1 := by
  have hadm := TangentField.isAdmissible (D := labelType n L) τ.str p
  refine ⟨hadm.1, fun i j hj ↦ ?_⟩
  let φ : Canon.Bordism.Ambient n →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℝ (ℕ → ℝ) (Fin n → ℝ))
  suffices hle : verticalTangent τ.family.total p.1 ≤ φ.toLinearMap.ker from
    LinearMap.mem_ker.1 (hle (hadm.2 i))
  refine Submodule.span_le.2 fun u hu ↦ ?_
  obtain ⟨α, Fl, hFl, c, y, hy, hyA, hlim⟩ := exists_fun_of_mem_tangentConeAt hu
  have hev : ∀ᶠ t in Fl, φ (c t • y t) = 0 := hyA.mono fun t ht ↦ by
    have h₁ : (p.1.1 + y t).1 j = 0 := h _ ht j hj
    have h₂ : p.1.1.1 j = 0 := h _ p.2 j hj
    change c t * (y t).1 j = 0
    rw [Prod.fst_add, Pi.add_apply, h₂, zero_add] at h₁
    rw [h₁, mul_zero]
  have := hFl
  exact tendsto_nhds_unique ((φ.continuous.tendsto u).comp hlim)
    (tendsto_const_nhds.congr' (hev.mono fun t ht ↦ ht.symm))

/-- The frames of a family span the tangent spaces of its fibres, with the space coordinates read as
times. -/
theorem frameSpan_value_eq {t : TopologicalSimplex a.len} {p : Canon.Bordism.Ambient (e + n)}
    (h : (prependTimesEquiv e n p, t) ∈ τ.family.total) :
    frameSpan e (value τ ⟨_, h⟩).1 = Submodule.span ℝ
      (tangentConeAt ℝ (prependTimesEquiv e n ⁻¹' fibre τ.family.total t) p) := by
  let T := prependTimesEquiv e n
  rw [frameSpan, span_frame_eq]
  change (Submodule.span ℝ (tangentConeAt ℝ (fibre _ _) (T p))).map T.symm.toLinearMap = _
  rw [Submodule.map_span]
  refine congrArg (Submodule.span ℝ) ?_
  rw [show T ⁻¹' fibre τ.family.total t = T.symm '' fibre τ.family.total t from
    (image_eq_preimage_of_inverse T.apply_symm_apply T.symm_apply_apply).symm ▸ rfl]
  have hc := tangentConeAt_image T.symm.toContinuousLinearMap T.toContinuousLinearMap
    T.apply_symm_apply (fibre τ.family.total t) (T p)
  rw [show T.symm.toContinuousLinearMap (T p) = p from T.symm_apply_apply _] at hc
  exact hc.symm

end Walled

section DeformedMember

variable {e n m : ℕ} {K : Fin (e + n) → ℕ} {D : FieldType n} {b : SimplexCategory}
  {x y : StructuredFamily (fieldStructure D) m (fun i ↦ K (Fin.natAdd e i)) b}

/-- The member of a deformation at a parameter and a time, with the intervals of a grid of
space. -/
def deformedMember (J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) b.len)
    (G : Deformation x y) (s : TopologicalSimplex b.len) (r : I) : FamilyMember (e + n) m K :=
  walledMember (pullGrid (ContinuousMap.const (TopologicalSimplex 0) s) J)
    (G.member s r).family.intervals
    (fun β ↦ fibre ((G.member s r).family.part β) (stdSimplex.vertex 0)) (stdSimplex.vertex 0)

variable {J : IntervalGrid (fun i : Fin e ↦ K (Fin.castAdd n i)) b.len} {G : Deformation x y}

/-- The points of the deformed members are those of the members of the deformation. -/
theorem union_deformedMember (s : TopologicalSimplex b.len) (r : I) :
    (deformedMember J G s r).union =
      prependTimesEquiv e n ⁻¹' fibre (G.member s r).family.total (stdSimplex.vertex 0) := by
  rw [deformedMember, union_walledMember, CobordismGeneral.FramedFunctions.fibre_total_eq_iUnion]

variable (J G) in
/-- At time zero the deformed members are those of the family. -/
theorem deformedMember_zero (s : TopologicalSimplex b.len) :
    deformedMember J G s 0 =
      walledMember J x.family.intervals (fun β ↦ fibre (x.family.part β) s) s := by
  simp only [deformedMember, G.member_zero]
  refine FamilyMember.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    rfl
  · induction i using Fin.addCases <;> simp [walledMember, joinGrid] <;> rfl
  · induction i using Fin.addCases <;> simp [walledMember, joinGrid] <;> rfl

/-- A deformation tracked inside the region of the walls of a walled family is walled. -/
theorem isWalled_family_of_isTrack {Φ : Move n e (TopologicalSimplex b.len × I)}
    (hΦ : CobordismGeneral.FramedFunctions.IsTrack G Φ (wallRegion n J))
    (hx : IsWalled J x.family) {a : SimplexCategory}
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : C(TopologicalSimplex a.len, I)) : IsWalled (pullGrid u J) (G.family a u r).family := by
  have hpt : ∀ p ∈ (G.family a u r).family.total, ∃ q ∈ fibre x.family.total (u p.2),
      p.1 = CobordismGeneral.FramedFunctions.trackMap Φ (u p.2) (r p.2) q := fun p hp ↦ by
    have h := ((G.sameFieldMember_member u r p.2).1.mem_total_iff p.1).1 hp
    obtain ⟨β, hβ⟩ := mem_iUnion.1 h
    obtain ⟨q, hq, hqp⟩ := (hΦ.fibre_part (u p.2) (r p.2) β).le hβ
    exact ⟨q, mem_iUnion.2 ⟨β, hq⟩, hqp.symm⟩
  refine .of_zero (fun p hp j hj ↦ ?_) fun p hp ↦ ?_
  · obtain ⟨q, hq, hqp⟩ := hpt p hp
    rw [hqp]
    exact CobordismGeneral.FramedFunctions.zero_trackMap Φ hx.isChartBound _ hq j hj
  · obtain ⟨q, hq, hqp⟩ := hpt p hp
    rw [hqp]
    exact hΦ.mem (u p.2) (r p.2) q hq

variable (hG : ∀ {a : SimplexCategory}
  (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
  (r : C(TopologicalSimplex a.len, I)), IsWalled (pullGrid u J) (G.family a u r).family)

include hG

/-- The deformed members form a family. -/
theorem isMemberFamily_deformedMember :
    IsMemberFamily n fun q : TopologicalSimplex b.len × I ↦ deformedMember J G q.1 q.2 := by
  let u := TopologicalSimplex.prismFst b.len
  let r := TopologicalSimplex.prismSnd b.len
  let a : SimplexCategory := ⦋2 * b.len + 1⦌
  have h := (isMemberFamily_walledMember _ _ (hG (a := a) u r)).1.comp
    (TopologicalSimplex.prismMap b.len)
  refine Eq.mp (congrArg _ (funext fun q ↦ ?_)) h
  have hu : u (TopologicalSimplex.prismMap b.len q) = q.1 :=
    TopologicalSimplex.prismFst_prismMap q
  have hr : r (TopologicalSimplex.prismMap b.len q) = q.2 :=
    TopologicalSimplex.prismSnd_prismMap q
  have hsame := (G.sameFieldMember_member (a := a) u r (TopologicalSimplex.prismMap b.len q)).1
  rw [hu, hr] at hsame
  refine FamilyMember.ext (funext fun i ↦ funext fun j ↦ ?_) (funext fun i ↦ funext fun j ↦ ?_)
    (funext fun β ↦ Set.ext fun p ↦ hsame.2 (prependTimesEquiv e n p) β)
  · induction i using Fin.addCases with
    | left i => simp [deformedMember, walledMember, joinGrid, pullGrid, hu]
    | right i => simpa [deformedMember, walledMember, joinGrid] using (hsame.1 i j).1
  · induction i using Fin.addCases with
    | left i => simp [deformedMember, walledMember, joinGrid, pullGrid, hu]
    | right i => simpa [deformedMember, walledMember, joinGrid] using (hsame.1 i j).2

/-- The deformed members have no heights. -/
theorem eq_zero_deformedMember {s : TopologicalSimplex b.len} {r : I}
    {p : Canon.Bordism.Ambient (e + n)} (hp : p ∈ (deformedMember J G s r).union) : p.1 = 0 :=
  (isMemberFamily_walledMember _ _
    (hG (a := ⦋0⦌) (ContinuousMap.const _ s) (ContinuousMap.const _ r))).2 _ p hp

end DeformedMember

variable {e n : ℕ} {L Val : Type} [TopologicalSpace L] [TopologicalSpace Val]
  {Adm : Submodule ℝ (Canon.Bordism.Ambient (e + (n + 1))) → Val → Prop}
  {Good : Set (Canon.Bordism.Ambient (e + (n + 1))) → Canon.Bordism.Ambient (e + (n + 1)) →
    Val → Prop}
  {Q : CriticalData (n + 1) L → Prop} {K : Fin (e + (n + 1)) → ℕ} {b : SimplexCategory}

/-- The tangent spaces of the members of families of tangles have the dimension of the tangles. -/
theorem finrank_span_tangentConeAt {v : TopologicalSimplex b.len → FamilyMember (e + (n + 1)) 1 K}
    (hv : IsMemberFamily (n + 1) v) (p : totalSet v) :
    Module.finrank ℝ (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).union p.1.1)) = n + 1 := by
  obtain ⟨F, rfl⟩ := hv
  have hmem : (prependTimesEquiv e (n + 1) p.1.1, p.1.2) ∈ (walledOf F).total :=
    ((fibre_total_walledOf F p.1.2).ge ⟨_, p.2, rfl⟩ :)
  have h := ((walledOf F).finrank_verticalTangent_total hmem).1
  rw [verticalTangent_walledOf] at h
  exact ((prependTimesEquiv e (n + 1)).toLinearEquiv.finrank_map_eq _).symm.trans h

section ReadFamily

variable {F : ParamFamily (n + 1) (e + (n + 1)) 1 K (TopologicalSimplex b.len)}

/-- The point of a family of members at a point of its walled family. -/
def memberPoint (q : (walledOf F).total) : totalSet F.member :=
  ⟨((prependTimesEquiv e (n + 1)).symm q.1.1, q.1.2), by
    obtain ⟨p, hp, hpq⟩ := ((fibre_total_walledOf F q.1.2).le q.2 :)
    change (prependTimesEquiv e (n + 1)).symm q.1.1 ∈ (F.member q.1.2).union
    rwa [← hpq, ContinuousLinearEquiv.symm_apply_apply]⟩

/-- Points of the walled family map to the family of members continuously. -/
theorem continuous_memberPoint : Continuous (memberPoint (F := F)) := by
  unfold memberPoint
  fun_prop

variable (R : FramedReading e n L Val Adm Good Q) {w : totalSet F.member → Val}
  (hw : Continuous w)
  (hadm : ∀ p : totalSet F.member,
    Adm (Submodule.span ℝ (tangentConeAt ℝ (F.member p.1.2).union p.1.1)) (w p))

/-- **A family with values read as a walled family with frames and labels.** -/
def readFamily : StructuredFamily (fieldStructure (labelType (n + 1) L)) 1
    (fun i ↦ K (Fin.natAdd e i)) b :=
  ⟨walledOf F, ({
    value := fun q ↦ R.read (w (memberPoint q))
    continuous_value := R.continuous_read (hw.comp continuous_memberPoint)
      fun q ↦ ⟨_, hadm _, finrank_span_tangentConeAt ⟨F, rfl⟩ _⟩
    isAdmissible := fun q ↦ by
      have h := R.isAdmissible_read (hadm (memberPoint q))
        (finrank_span_tangentConeAt ⟨F, rfl⟩ _)
      rw [← verticalTangent_walledOf] at h
      simpa [memberPoint, labelType] using h } : TangentField (labelType (n + 1) L) _)⟩

/-- Values in the class over the boundary read as allowed data there. -/
theorem hasCriticalPointsIn_atParam_readFamily (h0 : ∀ s, ∀ p ∈ (F.member s).union, p.1 = 0)
    (hbd : ∀ p : totalSet F.member, (∃ i, p.1.2 i = 0) →
      Good (F.member p.1.2).union p.1.1 (w p))
    {s : TopologicalSimplex b.len} (hs : ∃ i, s i = 0) :
    HasCriticalPointsIn Q (atParam (readFamily R hw hadm) s) := fun q c hc hcrit ↦ by
  let T := prependTimesEquiv e (n + 1)
  have hfib : fibre (atParam (readFamily R hw hadm) s).family.total q.1.2 =
      T '' (F.member s).union :=
    (CobordismLow.DimensionOne.fibre_total_pullFamily _ _ _).trans (fibre_total_walledOf F s)
  obtain ⟨p, hp, hpq⟩ := (hfib.le q.2 :)
  have hval : value (atParam (readFamily R hw hadm) s) q = R.read (w ⟨(p, s), hp⟩) := by
    change R.read (w (memberPoint _)) = _
    refine congrArg (fun z ↦ R.read (w z)) (Subtype.ext (Prod.ext ?_ rfl))
    change T.symm q.1.1 = p
    rw [← hpq, T.symm_apply_apply]
  rw [hval, hfib, ← hpq] at hc
  rw [hval]
  exact R.good_read (IsMemberFamily.comp ⟨F, rfl⟩ (ContinuousMap.const _ s)) (h0 s) hp
    (hadm ⟨(p, s), hp⟩) (hbd ⟨(p, s), hp⟩ hs) c hc hcrit

end ReadFamily

/-- **Deforming into framed functions.** A family of tangles with values in the class over the
boundary extends to one over the simplex times the interval which starts at it and has its values
in the class at the end and over the boundary. -/
theorem exists_deformed_family (R : FramedReading e n L Val Adm Good Q)
    (hQ : HasTrackedDeformations e Q)
    {v : TopologicalSimplex b.len → FamilyMember (e + (n + 1)) 1 K}
    (hv : IsMemberFamily (n + 1) v) (h0 : ∀ s, ∀ p ∈ (v s).union, p.1 = 0)
    {w : totalSet v → Val} (hw : Continuous w)
    (hadm : ∀ p : totalSet v,
      Adm (Submodule.span ℝ (tangentConeAt ℝ (v p.1.2).union p.1.1)) (w p))
    (hbd : ∀ p : totalSet v, (∃ i, p.1.2 i = 0) → Good (v p.1.2).union p.1.1 (w p)) :
    ∃ (B : TopologicalSimplex b.len × I → FamilyMember (e + (n + 1)) 1 K)
      (w' : totalSet B → Val), IsMemberFamily (n + 1) B ∧ (∀ q, ∀ p ∈ (B q).union, p.1 = 0) ∧
        Continuous w' ∧
        (∀ p : totalSet B, Adm (Submodule.span ℝ (tangentConeAt ℝ (B p.1.2).union p.1.1)) (w' p)) ∧
        (∀ s, B (s, 0) = v s) ∧
        (∀ p : totalSet B, p.1.2.2 = 0 → ∀ hp : p.1.1 ∈ (v p.1.2.1).union,
          w' p = w ⟨(p.1.1, p.1.2.1), hp⟩) ∧
        ∀ p : totalSet B, (p.1.2.2 = 1 ∨ ∃ i, p.1.2.1 i = 0) →
          Good (B p.1.2).union p.1.1 (w' p) := by
  have hrank := finrank_span_tangentConeAt hv
  obtain ⟨F, rfl⟩ := hv
  let T := prependTimesEquiv e (n + 1)
  let x := readFamily R hw hadm
  have hwall : IsWalled (spaceGridOf F) x.family := isWalled_walledOf F h0
  have hxU : ∀ q, inclPoint e q ∈ x.family.total → q ∈ wallRegion (n + 1) (spaceGridOf F) :=
    fun q hq ↦ by
      have h := hwall.mem_region _ hq
      rwa [show (projLinear (n + 1) e (inclPoint e q).1, (inclPoint e q).2) = q from
        Prod.ext (Prod.ext (funext fun j ↦ dif_pos j.isLt) rfl) rfl] at h
  obtain ⟨z, G, hkeep, ⟨Φ, hΦ⟩, hz⟩ := hQ x _ hwall.isChartBound (isOpen_wallRegion _ _) hxU
    fun s hs ↦ hasCriticalPointsIn_atParam_readFamily R hw hadm h0 hbd hs
  have hG := isMovedBy_of_isTrack hΦ
  have hwG := fun {a : SimplexCategory}
    (u : C(TopologicalSimplex a.len, TopologicalSimplex b.len))
    (r : C(TopologicalSimplex a.len, I)) ↦ isWalled_family_of_isTrack hΦ hwall u r
  let B : TopologicalSimplex b.len × I → FamilyMember (e + (n + 1)) 1 K :=
    fun q ↦ deformedMember (spaceGridOf F) G q.1 q.2
  have hB : IsMemberFamily (n + 1) B := isMemberFamily_deformedMember hwG
  have hunion : ∀ q, (B q).union =
      T ⁻¹' fibre (G.member q.1 q.2).family.total (stdSimplex.vertex 0) :=
    fun q ↦ union_deformedMember q.1 q.2
  have hstart : ∀ s, B (s, 0) = F.member s := fun s ↦
    (deformedMember_zero _ G s).trans (walledMember_walledOf F s)
  have hback : ∀ p : totalSet B,
      oldPoint Φ (T p.1.1) p.1.2.1 p.1.2.2 ∈ x.family.total := fun p ↦
    (hG _ _ _).1 ((hunion _).le p.2)
  let ρ : totalSet B → x.family.total := fun p ↦ ⟨_, hback p⟩
  have hρ : Continuous ρ := Continuous.subtype_mk ((continuous_fst.comp
    (Φ.homeo.symm.continuous.comp (by fun_prop : Continuous fun p : totalSet B ↦
      (T p.1.1, (p.1.2.1, p.1.2.2))))).prodMk (by fun_prop)) _
  -- the frames and labels along the track
  let f : totalSet B → I → (Fin (n + 1) → Canon.Bordism.Ambient (n + 1)) × L :=
    fun p ↦ trackedValue hG (ρ p)
  have hf : Continuous ↿f :=
    (continuous_trackedValue hG).comp ((hρ.comp continuous_fst).prodMk continuous_snd)
  have hf0 : ∀ p, f p 0 = R.read (w (memberPoint (ρ p))) := fun p ↦
    trackedValue_zero hG hΦ.change_zero (ρ p)
  have hfin : ∀ p t, IsFrameIn e (f p t).1 := fun p t ↦
    isFrameIn_value (hwG _ _).zero _
  have hfr : ∀ (p : totalSet B) (h : (T p.1.1, stdSimplex.vertex 0) ∈
      (G.member p.1.2.1 p.1.2.2).family.total),
      f p p.1.2.2 = value (G.member p.1.2.1 p.1.2.2) ⟨_, h⟩ := fun p h ↦
    TangentField.value_congr (D := labelType (n + 1) L) (G.member p.1.2.1 p.1.2.2).str
      (p := ((Φ.apply ((ρ p).1.1, ((ρ p).1.2, p.1.2.2))).1, stdSimplex.vertex 0))
      (q := (T p.1.1, stdSimplex.vertex 0))
      (Prod.ext (show (Φ.homeo (Φ.homeo.symm (T p.1.1, (p.1.2.1, p.1.2.2)))).1 = T p.1.1 by
        rw [Φ.homeo.apply_symm_apply]) rfl)
      _ h
  let w' : totalSet B → Val := fun p ↦ R.write (w (memberPoint (ρ p))) (f p) p.1.2.2
  have hspan : ∀ p : totalSet B, frameSpan e (f p p.1.2.2).1 =
      Submodule.span ℝ (tangentConeAt ℝ (B p.1.2).union p.1.1) := fun p ↦ by
    have h := (hunion _).le p.2
    rw [hfr p h, hunion]
    exact frameSpan_value_eq _
  refine ⟨B, w', hB, fun q p hp ↦ eq_zero_deformedMember hwG hp,
    R.continuous_write (hw.comp (continuous_memberPoint.comp hρ)) hf (by fun_prop)
      (fun p ↦ ⟨_, hadm _, hrank _⟩) hfin hf0, fun p ↦ ?_, hstart, fun p hp hpv ↦ ?_, fun p hp ↦ ?_⟩
  · rw [← hspan p]
    exact R.adm_write _ (hadm _) (hrank _) (by fun_prop) (hfin p) (hf0 p)
  · change R.write _ (f p) p.1.2.2 = _
    rw [hp, R.write_zero (hadm _) (hrank _) (hf0 p)]
    refine congrArg w (Subtype.ext (Prod.ext ?_ rfl))
    change T.symm (oldPoint Φ (T p.1.1) p.1.2.1 p.1.2.2).1 = p.1.1
    have e' : Φ.homeo (T p.1.1, (p.1.2.1, (0 : I))) = (T p.1.1, (p.1.2.1, (0 : I))) :=
      Prod.ext (by simp [Move.homeo, Move.apply, hΦ.change_zero]) rfl
    rw [hp, oldPoint, Φ.homeo.symm_apply_eq.2 e'.symm, T.symm_apply_apply]
  · have hm := (hunion _).le p.2
    refine R.good_write p.1.2.2 (hB.comp (ContinuousMap.const _ p.1.2))
      (fun q hq ↦ eq_zero_deformedMember hwG hq) p.2 (hadm _) (hrank _)
      (by fun_prop) (hfin p) (hf0 p) (hspan p) ?_
    have hQ' : HasCriticalPointsIn Q (G.member p.1.2.1 p.1.2.2) := by
      rcases hp with hp | hp
      · rw [hp, G.member_one]
        exact HasCriticalPointsIn.piece hz (CobordismLow.Stage.isPiece_pullField 0 z _)
      · exact hkeep _ hp _
    intro c hc hcrit
    rw [hfr p hm] at hc ⊢
    refine hQ' ⟨_, hm⟩ c ?_ hcrit
    have himg : T '' (B p.1.2).union =
        fibre (G.member p.1.2.1 p.1.2.2).family.total (stdSimplex.vertex 0) := by
      rw [hunion]
      exact image_preimage_eq _ T.surjective
    rwa [himg] at hc

end TangleGeneral.FramedFunctions
