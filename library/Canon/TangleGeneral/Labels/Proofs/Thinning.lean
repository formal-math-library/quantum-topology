import Canon.CobordismLow.Structured.Proofs.Generic.Thinning
import Canon.TangleGeneral.Continuous.Proofs.MovedMember
import Canon.TangleGeneral.Continuous.Proofs.TimeBump
import Canon.TangleGeneral.Excision.Proofs.Existence
import Canon.TangleGeneral.Generic.Proofs.TimeThin
import Canon.TangleGeneral.Labels.Proofs.LabelModel

/-!
# Moving families of labelled tangles to thin position

A family of labelled tangles over a simplex moves, fixed over the boundary, until at every
parameter its member has a given property, when that property is open in the parameter, holds
over the boundary and holds for the members which are thin over their boxes trimmed by one half.
A second property of the members is kept all the time when it is kept by small moves: only
families and members with it enter the hypotheses.
The move is a small perturbation of the times with generic parameters, cut off inside the boxes;
the labels follow it.

## Main results

* `TangleGeneral.Labels.isThinWindow_movedMember`: generic moved members are thin.
* `TangleGeneral.Labels.exists_thinning_motion`: the motion.
-/

open CategoryTheory Simplicial Opposite Set Filter Canon Canon.Bordism HigherBord
open TangleGeneral.Continuous TangleGeneral.Excision TangleGeneral.Excision.CutModel
open TangleGeneral.Generic (IsTimeThinImage exists_dense_isTimeThinImage)
open CobordismLow.Generic (Move exists_surjective_simplex_prod)
open scoped Topology ContDiff unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Labels

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k n)}
  {K : Fin (k + n) → ℕ}

/-- A move which is near a point a perturbation of the times has its derivative there. -/
private theorem fibreDeriv_change_of_eventuallyEq {C : Type} [TopologicalSpace C]
    (F : Move (k + n) 0 C) {p : C} {x : (Fin 0 → ℝ) × (Fin (k + n) → ℝ)}
    {f : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ}
    (hev : (fun y ↦ F.change (y, p)) =ᶠ[𝓝 x] fun y ↦ (0, f y.2)) (hf : DifferentiableAt ℝ f x.2)
    (u : (Fin 0 → ℝ) × (Fin (k + n) → ℝ)) :
    fibreDeriv F.change (x, p) u = (0, fderiv ℝ f x.2 u.2) := by
  have h : HasFDerivAt (fun y : (Fin 0 → ℝ) × (Fin (k + n) → ℝ) ↦ ((0 : Fin 0 → ℝ), f y.2))
      ((0 : (Fin 0 → ℝ) × (Fin (k + n) → ℝ) →L[ℝ] Fin 0 → ℝ).prod
        ((fderiv ℝ f x.2).comp (ContinuousLinearMap.snd ℝ _ _))) x :=
    (hasFDerivAt_const 0 x).prodMk (hf.hasFDerivAt.comp x hasFDerivAt_snd)
  change fderiv ℝ (fun y ↦ F.change (y, p)) x u = _
  rw [hev.fderiv_eq, h.fderiv]
  rfl

/-- Vectors tangent to the times of a member without heights come from tangent vectors. -/
private theorem inclTimes_mem_span_tangentConeAt {U : Set (Canon.Bordism.Ambient (k + n))}
    (hU : ∀ e ∈ U, e.1 = 0) {e₀ : Canon.Bordism.Ambient (k + n)} (he₀ : e₀ ∈ U)
    {a : Fin (k + n) → ℝ}
    (ha : a ∈ Submodule.span ℝ
      (tangentConeAt ℝ ((fun e : Canon.Bordism.Ambient (k + n) ↦ e.2) '' U) e₀.2)) :
    (inclLinear (k + n) 0).comp (ContinuousLinearMap.inr ℝ _ _) a ∈
      Submodule.span ℝ (tangentConeAt ℝ U e₀) := by
  let ι : (Fin (k + n) → ℝ) →L[ℝ] Canon.Bordism.Ambient (k + n) :=
    (inclLinear (k + n) 0).comp (ContinuousLinearMap.inr ℝ _ _)
  have hι : ∀ e ∈ U, ι e.2 = e := fun e he ↦ by
    refine Prod.ext ?_ rfl
    rw [hU e he]
    funext j
    simp [ι, inclLinear]
  have hmaps : MapsTo ι (tangentConeAt ℝ
      ((fun e : Canon.Bordism.Ambient (k + n) ↦ e.2) '' U) e₀.2) (tangentConeAt ℝ U e₀) := by
    have hst : MapsTo ι ((fun e : Canon.Bordism.Ambient (k + n) ↦ e.2) '' U) U := by
      rintro _ ⟨e, he, rfl⟩
      rwa [hι e he]
    simpa only [hι e₀ he₀] using mapsTo_tangentConeAt ι hst e₀.2
  exact (Submodule.span_mono hmaps.image_subset) (Submodule.apply_mem_span_image_of_mem_span
    (ι : (Fin (k + n) → ℝ) →ₗ[ℝ] Canon.Bordism.Ambient (k + n)) ha)

/-- A member moved by a perturbation of the times near all its points in a window is thin over
the window when the perturbed times are thin. -/
theorem isThinWindow_movedMember {Q C : Type} [TopologicalSpace Q] [NormedAddCommGroup C]
    [NormedSpace ℝ C] (F : Move (k + n) 0 (Q × C)) (hF : ∀ x s, F.change (x, (s, 0)) = 0)
    {v : Q → TangMember π K} (G : ParamFamily n (k + n) 1 K Q)
    (hG : G.member = fun s ↦ (v s).base) (hv : IsTangFamily v)
    {w : ((labelModel π).level K).obj (op ⦋0⦌)} {p : Q × C}
    (hw : ∀ t, w.1 t = movedMember F hF p (v p.1)) (t₀ : TopologicalSimplex 0)
    {lo hi : Fin (k + n) → ℝ} {f : (Fin (k + n) → ℝ) → Fin (k + n) → ℝ}
    (hwin : ∀ x : (Fin 0 → ℝ) × (Fin (k + n) → ℝ), (x + F.change (x, p)).2 ∈ Icc lo hi →
      ∀ᶠ y in 𝓝 x, F.change (y, p) = (0, f y.2))
    (hf : ∀ t, DifferentiableAt ℝ f t)
    (hthin : IsTimeThinImage ((fun e : Canon.Bordism.Ambient (k + n) ↦ e.2) ''
      (v p.1).base.union) f) :
    IsThinWindow w t₀ lo hi := by
  intro i y
  refine subset_empty_iff.1 ((interior_mono ?_).trans (hthin i y).le)
  rintro _ ⟨e, ⟨⟨he, hwe⟩, hey, hcrit⟩, rfl⟩
  change e ∈ (w.1 t₀).base.part 0 at he
  change ¬ SurjectsOntoTimesFrom
    (Submodule.span ℝ (tangentConeAt ℝ ((w.1 t₀).base.part 0) e)) i at hcrit
  rw [hw] at he hcrit
  change e ∈ movedPoint F p '' (v p.1).base.part 0 at he
  change ¬ SurjectsOntoTimesFrom (Submodule.span ℝ
    (tangentConeAt ℝ (movedPoint F p '' (v p.1).base.part 0) e)) i at hcrit
  have hu : (v p.1).base.union = (v p.1).base.part 0 :=
    subset_antisymm (iUnion_subset fun β ↦ by rw [Subsingleton.elim β 0])
      (subset_iUnion (v p.1).base.part 0)
  rw [← hu] at he hcrit
  obtain ⟨e₀, he₀, rfl⟩ := he
  set x := projLinear (k + n) 0 e₀ with hx
  have hmov : (movedPoint F p e₀).2 = (x + F.change (x, p)).2 := F.time_apply (e₀, p)
  have hev : (fun y ↦ F.change (y, p)) =ᶠ[𝓝 x] fun y ↦ (0, f y.2) :=
    hwin x (hmov ▸ hwe)
  have hpt : (movedPoint F p e₀).2 = e₀.2 + f e₀.2 := by
    rw [hmov]
    exact congrArg (fun u : (Fin 0 → ℝ) × (Fin (k + n) → ℝ) ↦ (x + u).2)
      (hev.self_of_nhds : F.change (x, p) = (0, f x.2))
  refine ⟨e₀.2, ⟨⟨e₀, he₀, rfl⟩, fun j hj ↦ ?_, ?_⟩, congrFun hpt.symm i⟩
  · rw [← hey j hj, hpt]
  by_contra hall
  push Not at hall
  refine hcrit fun u ↦ ?_
  obtain ⟨a, ha, hau⟩ := hall u
  let ι : (Fin (k + n) → ℝ) →L[ℝ] Canon.Bordism.Ambient (k + n) :=
    (inclLinear (k + n) 0).comp (ContinuousLinearMap.inr ℝ _ _)
  have hia : ι a ∈ Submodule.span ℝ (tangentConeAt ℝ (v p.1).base.union e₀) :=
    inclTimes_mem_span_tangentConeAt (fun e he ↦ hv.fst_eq_zero _ e he) he₀ ha
  refine ⟨F.tangentMap (e₀, p) (ι a), ?_, fun j hj ↦ ?_⟩
  · rw [span_tangentConeAt_movedPoint F G hG hv he₀]
    exact Submodule.mem_map_of_mem hia
  · rw [← hau j hj]
    change ((ι a).2 + (fibreDeriv F.change (x, p) (projLinear (k + n) 0 (ι a))).2) j = _
    rw [fibreDeriv_change_of_eventuallyEq F hev (hf e₀.2)]
    rfl

variable {d : (Fin (k + n) → SimplexCategory)ᵒᵖ} {l : ℕ}

/-- The times of a member of a family form a submanifold. -/
private theorem isSubmanifold_image_times {P : Type} [TopologicalSpace P]
    {v : P → TangMember π K} (G : ParamFamily n (k + n) 1 K P)
    (hG : G.member = fun s ↦ (v s).base) (hv : IsTangFamily v) (s : P) :
    Canon.IsSubmanifold n ((fun e : Canon.Bordism.Ambient (k + n) ↦ e.2) '' (v s).base.union) := by
  have h₀ := isParamFamilyIn_part G hG hv
  have h := (h₀.isFibrewiseSubmanifold.isSubmanifold_fibre s).image_equiv
    (ContinuousLinearEquiv.uniqueProd ℝ (Fin (k + n) → ℝ) (Fin 0 → ℝ))
  convert h using 1
  simp only [← fibre_part_eq_union G hG s]
  ext t
  constructor
  · rintro ⟨e, he, rfl⟩
    obtain ⟨q, hq⟩ := exists_paramIncl (N := 0) (h₀.eq_zero (e, s) he)
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hq
    refine ⟨q.1, ?_, (congrArg Prod.snd h1 :)⟩
    change paramIncl 0 (q.1, s) ∈ G.part 0
    have h3 : (q.1, s) = q := Prod.ext rfl (Eq.symm h2)
    rw [h3, hq]
    exact he
  · rintro ⟨q, hq, rfl⟩
    exact ⟨(paramIncl 0 (q, s)).1, hq, rfl⟩

variable {L : ℕ} {mv : TopologicalSimplex l × (Fin L → ℝ) → TangMember π fun i ↦ (d.unop i).len}
  (hmv : IsTangFamily mv)

/-- The simplices of a family of members along maps to the parameters. -/
private abbrev familyAlong {a : ℕ}
    (w : C(TopologicalSimplex a, TopologicalSimplex l × (Fin L → ℝ))) :
    ((labelModel π).diagram.obj d) _⦋a⦌ :=
  ⟨mv ∘ w, hmv.comp w⟩

include hmv in
/-- The small parameters at which an open property holds form an open set. -/
private theorem isOpen_setOf_norm_lt_and {ε : ℝ} (hε : 0 < ε)
    {P : TangMember π (fun i ↦ (d.unop i).len) → Prop}
    (R : ((labelModel π).diagram.obj d) _⦋0⦌ → Prop)
    (hopen : ∀ {a : ℕ} (y : ((labelModel π).diagram.obj d) _⦋a⦌), (∀ s, P (y.1 s)) →
      IsOpen (Set.ofPred fun s : TopologicalSimplex a ↦
        R (((trimming (labelModel π)).pullbacks d).pull
          (ContinuousMap.const (TopologicalSimplex 0) s) y)))
    (hP : ∀ s c, ‖c‖ ≤ ε → P (mv (s, c))) :
    IsOpen ({p | ‖p.2‖ < ε ∧
      R (familyAlong hmv (ContinuousMap.const (TopologicalSimplex 0) p))} :
        Set (TopologicalSimplex l × (Fin L → ℝ))) := by
  obtain ⟨m, u, hu, husurj⟩ := exists_surjective_simplex_prod l L hε
  let B : Set (TopologicalSimplex m) :=
    {t | ¬ R (familyAlong hmv (ContinuousMap.const (TopologicalSimplex 0) (u t)))}
  have hB : IsClosed B := ⟨by
    simp only [B, compl_ofPred, not_not]
    exact hopen (familyAlong hmv u) fun t ↦ hP (u t).1 (u t).2 (hu t)⟩
  rw [show ({p | ‖p.2‖ < ε ∧
      R (familyAlong hmv (ContinuousMap.const (TopologicalSimplex 0) p))} :
        Set (TopologicalSimplex l × (Fin L → ℝ))) =
      {p | ‖p.2‖ < ε} \ u '' B from ?_]
  · exact (isOpen_lt (by fun_prop) continuous_const).sdiff
      (hB.isCompact.image u.continuous).isClosed
  ext p
  refine ⟨fun ⟨hp, hR⟩ ↦ ⟨hp, ?_⟩, fun ⟨hp, hn⟩ ↦ ⟨hp, ?_⟩⟩
  · rintro ⟨t, ht, rfl⟩
    exact ht hR
  · obtain ⟨t, ht⟩ := husurj p.1 p.2 (le_of_lt hp)
    by_contra hR
    exact hn ⟨t, fun h ↦ hR (by rw [ht] at h; exact h), ht⟩

/-- Members with the intervals of a family have its box trimmed by one half. -/
private theorem halfLo_eq_and_halfHi_eq {v : TopologicalSimplex l → TangMember π fun i ↦
      (d.unop i).len}
    (G : ParamFamily n (k + n) 1 (fun i ↦ (d.unop i).len) (TopologicalSimplex l))
    (hG : G.member = fun s ↦ (v s).base)
    (hlohi : ∀ p, (mv p).base.lo = (v p.1).base.lo ∧ (mv p).base.hi = (v p.1).base.hi)
    (s : TopologicalSimplex l) (c : Fin L → ℝ) :
    (halfLo (familyAlong hmv (ContinuousMap.const (TopologicalSimplex 0) (s, c))) = fun i ↦
      (1 + (1 / 2 : ℝ)) / 2 * G.grid.lo i 0 s + (1 - (1 / 2 : ℝ)) / 2 * G.grid.hi i 0 s) ∧
    halfHi (familyAlong hmv (ContinuousMap.const (TopologicalSimplex 0) (s, c))) = fun i ↦
      (1 - (1 / 2 : ℝ)) / 2 * G.grid.lo i (Fin.last _) s +
        (1 + (1 / 2 : ℝ)) / 2 * G.grid.hi i (Fin.last _) s := by
  have h₁ : (v s).base = G.member s := (congrFun hG s).symm
  obtain ⟨hl, hh⟩ := hlohi (s, c)
  constructor <;> funext i
  · change (1 + (1 / 2 : ℝ)) / 2 * (mv (s, c)).base.lo i 0 +
      (1 - (1 / 2 : ℝ)) / 2 * (mv (s, c)).base.hi i 0 = _
    rw [hl, hh, h₁]
    rfl
  · change (1 - (1 / 2 : ℝ)) / 2 * (mv (s, c)).base.lo i (Fin.last _) +
      (1 + (1 / 2 : ℝ)) / 2 * (mv (s, c)).base.hi i (Fin.last _) = _
    rw [hl, hh, h₁]
    rfl

/-- **The thinning motion.** A family of labelled tangles with a property at the boundary moves,
fixed over the boundary, to members with that property, when this is open in the parameter and
holds for the members which are thin over their boxes trimmed by one half; all the time its
members keep a second property, when small moves keep it. -/
theorem exists_thinning_motion (x : ((labelModel π).diagram.obj d) _⦋l⦌)
    (P : TangMember π (fun i ↦ (d.unop i).len) → Prop)
    (hkeep : ∀ {L : ℕ} (F : Move (k + n) 0 (TopologicalSimplex l × (Fin L → ℝ)))
      (hF : ∀ y s, F.change (y, (s, 0)) = 0)
      (G : ParamFamily n (k + n) 1 (fun i ↦ (d.unop i).len) (TopologicalSimplex l))
      (_ : G.member = fun s ↦ (x.1 s).base) (_ : IsParamFamilyIn n 0
        (G.grid.pull ContinuousMap.fst) (F.apply '' (Prod.map id Prod.fst ⁻¹' G.part 0)))
      (T : Set ((Fin (k + n) → ℝ) × TopologicalSimplex l)), IsCompact T → T ⊆ G.grid.box →
      (∀ y s c, (y.2, s) ∉ T → F.change (y, (s, c)) = 0) →
      ∃ ε > 0, ∀ s c, ‖c‖ < ε → P (movedMember F hF (s, c) (x.1 s)))
    (R : ((labelModel π).diagram.obj d) _⦋0⦌ → Prop)
    (hopen : ∀ {a : ℕ} (y : ((labelModel π).diagram.obj d) _⦋a⦌), (∀ s, P (y.1 s)) →
      IsOpen (Set.ofPred fun s : TopologicalSimplex a ↦
        R (((trimming (labelModel π)).pullbacks d).pull
          (ContinuousMap.const (TopologicalSimplex 0) s) y)))
    (hthin : ∀ v : ((labelModel π).diagram.obj d) _⦋0⦌, (∀ t, P (v.1 t)) →
      IsThinWindow (L := op ⦋0⦌) v (stdSimplex.vertex 0) (halfLo v) (halfHi v) → R v)
    (hbd : ∀ s : TopologicalSimplex l, (∃ i, s.1 i = 0) →
      R (((trimming (labelModel π)).pullbacks d).pull
        (ContinuousMap.const (TopologicalSimplex 0) s) x)) :
    ∃ Φ : ∀ {a : ℕ}, C(TopologicalSimplex a, I × TopologicalSimplex l) →
        ((labelModel π).diagram.obj d) _⦋a⦌,
      (∀ {a b : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex b))
        (w : C(TopologicalSimplex b, I × TopologicalSimplex l)),
        ((trimming (labelModel π)).pullbacks d).pull u (Φ w) = Φ (w.comp u)) ∧
      (∀ {a : ℕ} (u : C(TopologicalSimplex a, TopologicalSimplex l)),
        Φ ((ContinuousMap.const _ (0 : I)).prodMk u) =
          ((trimming (labelModel π)).pullbacks d).pull u x) ∧
      (∀ {a : ℕ} (w : C(TopologicalSimplex a, I × TopologicalSimplex l)) (t),
        P ((Φ w).1 t)) ∧
      (∀ s : TopologicalSimplex l,
        R (Φ (ContinuousMap.const (TopologicalSimplex 0) ((1 : I), s)))) ∧
      ∀ (t : I) (s : TopologicalSimplex l), (∃ i, s.1 i = 0) →
        Φ (ContinuousMap.const (TopologicalSimplex 0) (t, s)) =
          ((trimming (labelModel π)).pullbacks d).pull
            (ContinuousMap.const (TopologicalSimplex 0) s) x := by
  let v : TopologicalSimplex l → TangMember π fun i ↦ (d.unop i).len := x.1
  have hv : IsTangFamily v := x.2
  obtain ⟨G, hG⟩ := hv.isMemberFamily
  let Gr := G.grid
  -- the window
  let lo : C(TopologicalSimplex l, Fin (k + n) → ℝ) :=
    ⟨fun s i ↦ (1 + (1 / 2 : ℝ)) / 2 * Gr.lo i 0 s + (1 - (1 / 2 : ℝ)) / 2 * Gr.hi i 0 s,
      by fun_prop⟩
  let hi : C(TopologicalSimplex l, Fin (k + n) → ℝ) :=
    ⟨fun s i ↦ (1 - (1 / 2 : ℝ)) / 2 * Gr.lo i (Fin.last _) s +
      (1 + (1 / 2 : ℝ)) / 2 * Gr.hi i (Fin.last _) s, by fun_prop⟩
  have hlo : ∀ s i, Gr.lo i 0 s < lo s i := fun s i ↦ by
    change _ < (1 + (1 / 2 : ℝ)) / 2 * Gr.lo i 0 s + (1 - (1 / 2 : ℝ)) / 2 * Gr.hi i 0 s
    linarith [Gr.lo_lt_hi i 0 s]
  have hhi : ∀ s i, hi s i < Gr.hi i (Fin.last _) s := fun s i ↦ by
    change (1 - (1 / 2 : ℝ)) / 2 * Gr.lo i (Fin.last _) s +
      (1 + (1 / 2 : ℝ)) / 2 * Gr.hi i (Fin.last _) s < _
    linarith [Gr.lo_lt_hi i (Fin.last _) s]
  obtain ⟨L, ev, hev, hgen⟩ := exists_dense_isTimeThinImage k n l
  have h₀ := isParamFamilyIn_part G hG hv
  obtain ⟨ε₀, hε₀, F, hF, hfam, hwin, T, hT, hTbox, hsupp⟩ :=
    exists_timeBumpMove h₀ ev hev lo hi hlo hhi
  obtain ⟨δ, hδ, hkept⟩ := hkeep F hF G hG hfam T hT hTbox hsupp
  set ε := min ε₀ (δ / 2)
  have hε : 0 < ε := lt_min hε₀ (half_pos hδ)
  have hεδ : ε < δ := (min_le_right _ _).trans_lt (half_lt_self hδ)
  have hmoved := isTangFamily_movedMember F hF G hG hv hfam
  let fam : ∀ {a : ℕ}, C(TopologicalSimplex a, TopologicalSimplex l × (Fin L → ℝ)) →
      ((labelModel π).diagram.obj d) _⦋a⦌ :=
    fun w ↦ ⟨(fun p ↦ movedMember F hF p (v p.1)) ∘ w, hmoved.comp w⟩
  -- the good parameters
  let Good : Set (TopologicalSimplex l × (Fin L → ℝ)) :=
    {p | ‖p.2‖ < ε ∧ R (fam (ContinuousMap.const (TopologicalSimplex 0) p))}
  have hGood : IsOpen Good :=
    isOpen_setOf_norm_lt_and hmoved hε R hopen fun s c hc ↦ hkept s c (hc.trans_lt hεδ)
  -- extensions over cubes at one parameter: cones with generic apex
  have hcube : ∀ (s : TopologicalSimplex l) (J : Type) [Fintype J], Fintype.card J ≤ l →
      CobordismLow.CubeExtends Good (ContinuousMap.const (I^J) s) := fun s J _ hJ ↦ by
    let P : Set (Fin (k + n) → ℝ) :=
      (fun e : Canon.Bordism.Ambient (k + n) ↦ e.2) '' (v s).base.union
    have hP : Canon.IsSubmanifold n P := isSubmanifold_image_times G hG hv s
    refine CobordismLow.cubeExtends_const_of_dense hGood hε (fun c hc ↦ hc.1)
      (T := {c | IsTimeThinImage P (ev c)}) (fun c hc hcε ↦ ⟨hcε,
        hthin _ (fun _ ↦ hkept s c (hcε.trans hεδ)) ?_⟩) J fun g hg ↦
        hgen P hP J hJ g hg
    have hhalf : halfLo (fam (ContinuousMap.const (TopologicalSimplex 0) (s, c))) = lo s ∧
        halfHi (fam (ContinuousMap.const (TopologicalSimplex 0) (s, c))) = hi s :=
      halfLo_eq_and_halfHi_eq hmoved G hG (fun _ ↦ ⟨rfl, rfl⟩) s c
    rw [hhalf.1, hhalf.2]
    exact isThinWindow_movedMember F hF G hG hv (p := (s, c)) (fun _ ↦ rfl) _
      (fun y hy ↦ hwin s c y (hcε.le.trans (min_le_left _ _)) hy)
      (fun t ↦ (hev.comp (contDiff_prodMk_right c)).differentiable (by simp) t) hc
  have hzero : ∀ {a : ℕ} (w : C(TopologicalSimplex a, TopologicalSimplex l × (Fin L → ℝ))),
      (∀ t, (w t).2 = 0) → fam w =
        ((trimming (labelModel π)).pullbacks d).pull ((ContinuousMap.fst).comp w) x :=
    fun w hw ↦ Subtype.ext (funext fun t ↦ by
      change movedMember F hF (w t) (v (w t).1) = v (w t).1
      rw [show w t = ((w t).1, 0) from Prod.ext rfl (hw t)]
      exact movedMember_zero F hF _ _)
  obtain ⟨c, hc0, hc⟩ := CobordismLow.exists_extension_stdSimplex hGood hcube
    fun s hs ↦ ⟨by simpa using hε, by
      rw [hzero _ fun _ ↦ rfl]
      exact hbd s hs⟩
  let φ : C(I × TopologicalSimplex l, TopologicalSimplex l × (Fin L → ℝ)) :=
    ⟨fun q ↦ (q.2, (q.1 : ℝ) • c q.2), by fun_prop⟩
  refine ⟨fun w ↦ fam (φ.comp w), fun u w ↦ rfl, fun u ↦ ?_, fun w t ↦ hkept _ _ ?_,
    fun s ↦ ?_, fun t s hs ↦ ?_⟩
  · refine (hzero _ fun t ↦ ?_).trans rfl
    exact zero_smul ℝ (c (u t))
  · show ‖((w t).1 : ℝ) • c (w t).2‖ < δ
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (w t).1.2.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) (w t).1.2.2).trans_lt ((hc _).1.trans hεδ)
  · convert (hc s).2 using 3
    ext q : 1
    exact Prod.ext rfl (one_smul ℝ (c s))
  · refine (hzero _ fun _ ↦ ?_).trans rfl
    change (t : ℝ) • c s = 0
    rw [hc0 s hs]
    exact smul_zero _

end TangleGeneral.Labels
