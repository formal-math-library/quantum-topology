import Canon.TangleGeneral.Higher.Proofs.Birth.StarMarks
import Canon.TangleGeneral.Higher.Proofs.Birth.TrimStage
import Canon.TangleGeneral.Higher.Proofs.Charts.NewPoints

/-!
# Formed tangles in the middle have one new point

In an aligned birth chart a new point of the middle of a step is a maximum of the profile, and as
the second derivative of the profile increases a profile has at most one.  The horizontal points
of a member lie in each trimmed box, so a formed tangle all whose members are middle has at most
one new point in each member, hence none or one in each, continuously.

## Main results

* `TangleGeneral.Higher.eq_of_isPoint_newMarking_chart`: at most one new point in a chart.
* `TangleGeneral.Higher.mem_oneNewSub_of_formed`: **formed tangles in the middle.**
-/

open CategoryTheory Opposite Set Filter Canon.Bordism HigherBord HigherTangle
open CobordismGeneral (CriticalData IsAxisFunction axisRestriction)
open TangleGeneral.Labels (LabelledSimplex pathStart labelModel)
open TangleGeneral.Continuous
open TangleGeneral.Local (Sub)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

/-- A function whose second derivative increases has at most one critical point with negative
second derivative. -/
theorem eq_of_two_maxima {g : ℝ → ℝ} (hg : Differentiable ℝ (deriv g))
    (hmono : StrictMono (deriv (deriv g))) {X Y : ℝ} (hX : deriv g X = 0) (hY : deriv g Y = 0)
    (hX₂ : deriv (deriv g) X < 0) (hY₂ : deriv (deriv g) Y < 0) : X = Y := by
  wlog h : X ≤ Y generalizing X Y
  · exact (this hY hX hY₂ hX₂ (le_of_not_ge h)).symm
  exact (strictAntiOn_of_deriv_neg (convex_Icc X Y) hg.continuous.continuousOn fun Z hZ ↦
    (hmono.monotone (interior_subset hZ).2).trans_lt hY₂).injOn (left_mem_Icc.2 h)
      (right_mem_Icc.2 h) (hX.trans hY.symm)

variable {k n : ℕ} {p : Fin (n + 1)} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}
  (z : ((markedTangles π (Mark k n)).obj d).obj L)

/-- **At most one new point in a chart**, in the middle of the step. -/
theorem eq_of_isPoint_newMarking_chart
    (hz : (markedSub (middleCondition k n ((p : ℕ) + 1)) π).Mem z)
    {M : Set (Total 0 (k + (n + 1)) L.unop.len)}
    {dom : Set ((Fin (n + 1) → ℝ) × (Fin (L.unop.len + 1) → ℝ))}
    {φ : (Fin (n + 1) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
    {F : (Fin (n + 1) → ℝ) × (Fin (L.unop.len + 1) → ℝ) → ℝ}
    {sh : ℝ × (Fin (L.unop.len + 1) → ℝ) → Fin (n + 1) → ℝ}
    (h : IsBirthChart p M dom φ F sh)
    (hM : M ⊆ (LabelledSimplex.toPBordSimplex (z : LabelledSimplex _ _ _)).M)
    {y y' : Fin (k + (n + 1)) → ℝ} {s : ExtSimplex L.unop.len}
    (hy : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z y s)
    (hy' : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z y' s)
    (hyM : ((0 : Fin 0 → ℝ), y, s) ∈ M) (hyM' : ((0 : Fin 0 → ℝ), y', s) ∈ M) : y = y' := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z
  set g := axisRestriction (fun u ↦ F (u, s.1)) p
  have hFs : ContDiff ℝ ∞ fun u ↦ F (u, s.1) :=
    h.contDiff_height.comp (contDiff_id.prodMk contDiff_const)
  have hgd : Differentiable ℝ (deriv g) :=
    (contDiff_succ_iff_deriv.1 ((CobordismGeneral.contDiff_axisRestriction hFs).of_le
      (show (1 + 1 : WithTop ℕ∞) ≤ ∞ from WithTop.coe_le_coe.2 le_top))).2.2.differentiable
        one_ne_zero
  have key : ∀ {u : Fin (k + (n + 1)) → ℝ},
      (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z u s →
      ((0 : Fin 0 → ℝ), u, s) ∈ M →
      ∃ Z, φ (Pi.single p Z, s.1) = u ∧ deriv g Z = 0 ∧ deriv (deriv g) Z < 0 := by
    rintro u ⟨⟨huM, hor⟩, hbad⟩ hu
    obtain ⟨x, hx, rfl⟩ := (h.mem_iff u s).1 hu
    have hcrit : fderiv ℝ (fun w ↦ F (w, s.1)) x = 0 := ContinuousLinearMap.ext fun v ↦ by
      obtain ⟨w, hw, ew⟩ : fderiv ℝ (fun x ↦ φ (x, s.1)) x v ∈
          verticalCoords σ.toPBordSimplex.M ((0 : Fin 0 → ℝ), φ (x, s.1), s) := by
        rw [h.verticalCoords_eq_range hM hx]
        exact ⟨_, rfl⟩
      have := hor w hw
      rw [show w.2 = _ from ew, h.fderiv_coord hx _ fun x hx ↦ h.last_eq _ hx] at this
      simpa using this
    obtain ⟨hax, hg⟩ := (h.critical_iff s.1).1 hcrit
    have hlab := label_simplexMembers_of_mem σ (e := ((0 : ℕ → ℝ), φ (x, s.1)))
      (mem_union_simplexMembers σ huM)
    have hmid := hz s _ _ hlab
    have ha := HasFrameData.mono (fun J hJ ↦ hJ.isAllowed) hmid
    have hU := fun e ↦ mem_union_simplexMembers_iff σ (s := s) (e := e)
    have h₁ := (h.hasFrameData_middle_iff hM hx hU hax hg ha).1 hmid
    have h₂ : ¬ 0 < deriv (deriv g) (x p) := fun h₂ ↦
      hbad _ hlab ((h.hasFrameData_old_iff hM hx hU hax hg ha).2 h₂)
    exact ⟨x p, by rw [← hax], hg, lt_of_le_of_ne (not_lt.1 h₂) h₁⟩
  obtain ⟨Z, rfl, hZ, hZ₂⟩ := key hy hyM
  obtain ⟨Z', rfl, hZ', hZ₂'⟩ := key hy' hyM'
  rw [eq_of_two_maxima hgd (h.strictMono_deriv_deriv s.1) hZ hZ' hZ₂ hZ₂']

variable {Q : CriticalData (n + 1) (FramedLabel (k + n) n) → Prop}

/-- **At most one new point in a member with the form near the centred box.** -/
theorem eq_of_isPoint_newMarking_formed
    (hz : (markedSub (middleCondition k n ((p : ℕ) + 1)) π).Mem z) {s : ExtSimplex L.unop.len}
    (hf : HasBirthFormNear p Q (simplexMembers (z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s))
    {y y' : Fin (k + (n + 1)) → ℝ}
    (hy : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z y s)
    (hy' : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z y' s) : y = y' := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len)
    L.unop.len := z
  obtain ⟨-, c, hc, hform⟩ := hf
  let τ := trimTangle σ (fun _ ↦ c) (ExtSimplex.isSmooth_const c) fun _ ↦ hc
  obtain ⟨dom₀, φ₀, F₀, sh₀, h₀⟩ := exists_isBirthChart_member (p := p) (Q := Q) τ (s := s)
    (by rw [simplexMembers_trimTangle]; exact hform)
  have hin : ∀ {u}, (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z u s →
      ((0 : Fin 0 → ℝ), u, s) ∈ τ.toPBordSimplex.M := fun hu ↦
    ((isPoint_trimTangle_iff z (fun _ ↦ c) (ExtSimplex.isSmooth_const c) (fun _ ↦ hc) _ s).2
      hu).1.1
  have h₀' : IsBirthChart p (memberOverPoint τ.toPBordSimplex.M s ∩ {v | v.2.1 ∈ univ})
      dom₀ φ₀ F₀ sh₀ := by simpa using h₀
  obtain ⟨V, dom, φ, F, sh, -, hCV, -, hch, -, -, -, -⟩ :=
    exists_isBirthChart_near τ.toPBordSimplex isOpen_univ h₀' (C := {y, y'})
      ((finite_singleton y').insert y).isCompact (subset_univ _) fun u hu ↦ by
        rcases hu with rfl | rfl
        exacts [hin hy, hin hy']
  exact eq_of_isPoint_newMarking_chart z hz hch (fun v hv ↦ hv.1.1) hy hy'
    ⟨hin hy, hCV y (mem_insert _ _)⟩ ⟨hin hy', hCV y' (mem_insert_of_mem _ rfl)⟩

/-- **Formed tangles in the middle lie in the middle of the step**: they have no new point or one
in each member, continuously, so they are there for every property which they have. -/
theorem mem_oneNewSub_of_formed
    (hf : ∀ s, HasBirthFormNear p Q (simplexMembers (z : LabelledSimplex (r := 0)
      (pathStart (markProj π (Mark k n))) (fun i ↦ (d.unop i).len) L.unop.len) s))
    (hz : (markedSub (middleCondition k n ((p : ℕ) + 1)) π).Mem z)
    {R : ∀ {K : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ},
      ((markedTangles π (Mark k n)).obj K).obj L → Prop}
    (hR : (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsCentreCondition R)
    (hRz : R z) :
    (oneNewSub π (middleCondition k n ((p : ℕ) + 1)) hR).Mem z := by
  refine ⟨hz, ?_⟩
  by_cases h : ∃ y s, (newMarking π (filtrationCondition k n ((p : ℕ) + 1))).IsPoint z y s
  · obtain ⟨y, s, hy⟩ := h
    exact Or.inr ⟨hasCentre_newMarking_middle z hz
      (fun _ _ t h h' ↦ eq_of_isPoint_newMarking_formed z hz (hf t) h h') hy, hRz⟩
  · exact Or.inl fun y s hy ↦ h ⟨y, s, hy⟩

end TangleGeneral.Higher

end
