import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.FrameCut
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.PieceFamily
import Canon.Other.Proofs.Lemmas.Skein.MarkedStrands.Window

/-!
# The pieces of a smoothing at a crossing frame

Given a crossing frame with a cut and a shape in the model square made of two paths between ends
of the axes, the outer intervals of the curves and the two paths in the windows are a family of
pieces: an outer interval stops or starts at an axis segment where a path of the shape starts or
stops, or at the base of its curve, where it is continued by the first or last one of that curve.
Near each such end both pieces are read off one strand through changes of parameter that do not
depend on the time.

## Main definitions

* `Canon.MarkedSurface.CutPiece`, `Canon.MarkedSurface.FrameCut.pieces`.
-/

noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-! ### Ends of the axes -/

/-- The axis of an end of the axes. -/
def axisIndex : Fin 4 → Fin 2 := ![0, 1, 0, 1]

/-- Whether an end of the axes is a positive one. -/
def axisSign : Fin 4 → Bool := ![true, true, false, false]

/-- The end of the axis `m` with the given sign. -/
def axisEnd (m : Fin 2) : Bool → Fin 4
  | true => ![0, 1] m
  | false => ![2, 3] m

lemma axisEnd_axisIndex (e : Fin 4) : axisEnd (axisIndex e) (axisSign e) = e := by
  fin_cases e <;> rfl

lemma axisIndex_axisEnd (m : Fin 2) (b : Bool) : axisIndex (axisEnd m b) = m := by
  fin_cases m <;> cases b <;> rfl

lemma axisSign_axisEnd (m : Fin 2) (b : Bool) : axisSign (axisEnd m b) = b := by
  fin_cases m <;> cases b <;> rfl

lemma smul_axisDirection (p : ℝ) (e : Fin 4) :
    p • axisDirection e = axisPoint (axisIndex e) (signOf (axisSign e) * p) := by
  ext i
  fin_cases e <;> fin_cases i <;> simp [axisDirection, axisPoint, axisIndex, axisSign, signOf]

namespace PairShape

/-- The axis end at which a path of the shape starts or stops. -/
def endAxis (P : PairShape) (x : Fin 2 × Bool) : Fin 4 := bif x.2 then P.stop x.1 else P.start x.1

lemma bijective_endAxis (P : PairShape) : Function.Bijective P.endAxis := by
  refine (Fintype.bijective_iff_surjective_and_card _).2 ⟨fun e => ?_, rfl⟩
  obtain ⟨m, h | h⟩ := P.surjective e
  · exact ⟨(m, false), h⟩
  · exact ⟨(m, true), h⟩

/-- The paths of the shape at the ends of the axes. -/
def endEquiv (P : PairShape) : Fin 2 × Bool ≃ Fin 4 := Equiv.ofBijective _ P.bijective_endAxis

/-- Near an end a path of the shape runs on the axis. -/
lemma piece_eq_axisPoint (P : PairShape) (x : Fin 2 × Bool) {σ : ℝ}
    (hσ : 1 / 2 ≤ signOf x.2 * σ) :
    P.piece x.1 σ =
      axisPoint (axisIndex (P.endAxis x)) (signOf (axisSign (P.endAxis x)) * (signOf x.2 * σ)) := by
  obtain ⟨m, b⟩ := x
  rw [← smul_axisDirection]
  cases b
  · have h : σ ≤ -(1 / 2) := by simp [signOf] at hσ; linarith
    simpa [endAxis, signOf] using P.piece_start m σ h
  · have h : 1 / 2 ≤ σ := by simpa [signOf] using hσ
    simpa [endAxis, signOf] using P.piece_stop m σ h

end PairShape

/-! ### Anchored ends -/

namespace PieceFamily

variable {ι : Type} {n : ℕ}

/-- Near the end `e` the path is the curve `i` read at `c` of the time plus a change of parameter
`g` independent of the time, which has a local inverse and runs in the sense `σ` towards `v`. -/
def IsAnchored (F : PieceFamily S ι) (Φ : Fin n → ℝ → ℝ → S.carrier) (e : ι × Bool) (i : Fin n)
    (c : ℝ → ℝ) (v : ℝ) (σ : Bool) : Prop :=
  ∃ g g' : ℝ → ℝ, (∀ᶠ x in 𝓝 (endParam e.2), ContDiffAt ℝ ∞ g x) ∧ g (endParam e.2) = v ∧
    (∀ᶠ y in 𝓝 v, ContDiffAt ℝ ∞ g' y) ∧ g' v = endParam e.2 ∧
    (∀ᶠ y in 𝓝 v, g (g' y) = y) ∧ 0 < deriv g (endParam e.2) * (signOf e.2 * signOf σ) ∧
    0 < deriv g' v * (signOf e.2 * signOf σ) ∧
    ∀ s₀, ∀ᶠ z in 𝓝 (s₀, endParam e.2), F.path z.1 e.1 z.2 = Φ i z.1 (c z.1 + g z.2)

/-- Two ends anchored at one place in opposite senses are joined by a change of parameter that
does not depend on the time. -/
lemma IsAnchored.exists_germ {F : PieceFamily S ι} {Φ : Fin n → ℝ → ℝ → S.carrier}
    {e e' : ι × Bool} {i : Fin n} {c : ℝ → ℝ} {v : ℝ} {σ : Bool}
    (h : F.IsAnchored Φ e i c v σ) (h' : F.IsAnchored Φ e' i c v (!σ)) :
    ∃ u, F.IsGerm e e' u := by
  obtain ⟨g, -, hg, hgv, -, -, -, hgd, -, hev⟩ := h
  obtain ⟨g₂, g₂', -, -, hg', hgv', hinv, -, hgd', hev'⟩ := h'
  have hc : Tendsto g (𝓝 (endParam e.2)) (𝓝 v) := hgv ▸ hg.self_of_nhds.continuousAt.tendsto
  refine ⟨g₂' ∘ g, ((hc.eventually hg').and hg).mono fun x hx => hx.1.comp x hx.2,
    by simp [hgv, hgv'], ?_, fun s₀ => ?_⟩
  · have hd : HasDerivAt (g₂' ∘ g) (deriv g₂' v * deriv g (endParam e.2)) (endParam e.2) :=
      HasDerivAt.comp _ (hgv.symm ▸ (hg'.self_of_nhds.differentiableAt (by simp)).hasDerivAt)
        (hg.self_of_nhds.differentiableAt (by simp)).hasDerivAt
    rw [hd.deriv]
    have hp := mul_pos hgd hgd'
    rw [signOf_not] at hp
    have h1 := signOf_mul_self σ
    nlinarith
  · have hu : Tendsto (fun z : ℝ × ℝ => (z.1, g₂' (g z.2))) (𝓝 (s₀, endParam e.2))
        (𝓝 (s₀, endParam e'.2)) := by
      refine (continuous_fst.tendsto _).prodMk_nhds ?_
      have := (hg'.self_of_nhds.continuousAt.tendsto.comp hc).comp
        (continuous_snd.tendsto (s₀, endParam e.2))
      simpa [hgv', Function.comp_def] using this
    filter_upwards [hu.eventually (hev' s₀), hev s₀,
      (hc.comp (continuous_snd.tendsto (s₀, endParam e.2))).eventually hinv] with z h1 h2 h3
    simp only [Function.comp_apply] at h3 ⊢
    rw [h1, h2, h3]

end PieceFamily

/-! ### The pieces -/

/-- Outer intervals and the two paths of a shape. -/
abbrev CutPiece (n : ℕ) : Type := (Fin n ⊕ Fin 2) ⊕ Fin 2

namespace CutLayout

variable {n : ℕ} {isArc : Fin n → Bool} {k : Fin 2 → Fin n} (L : CutLayout isArc k)

/-- The outer end at an end of the axes. -/
def exitEnd (e : Fin 4) : CutPiece n × Bool :=
  bif axisSign e then (.inl (.inr (axisIndex e)), false) else (.inl (L.pred (axisIndex e)), true)

/-- The end of a path of the shape at an end of the axes. -/
def shapeEnd (P : PairShape) (e : Fin 4) : CutPiece n × Bool :=
  (.inr (P.endEquiv.symm e).1, (P.endEquiv.symm e).2)

/-- The ends that continue one another. -/
def cutMate (P : PairShape) : CutPiece n × Bool → Option (CutPiece n × Bool)
  | (.inr m, b) => some (L.exitEnd (P.endAxis (m, b)))
  | (.inl (.inr m), false) => some (shapeEnd P (axisEnd m true))
  | (.inl (.inl i), false) => if isArc i then none else some (.inl (L.last i), true)
  | (.inl o, true) => (L.mark o).elim
      (if isArc (curveOf k o) then none else some (.inl (.inl (curveOf k o)), false))
      fun m => some (shapeEnd P (axisEnd m false))

lemma cutMate_exitEnd (P : PairShape) (e : Fin 4) :
    L.cutMate P (L.exitEnd e) = some (shapeEnd P e) := by
  cases he : axisSign e <;> simp only [exitEnd, he, cond_true, cond_false, cutMate]
  · rw [L.mark_pred, Option.elim_some, ← he, axisEnd_axisIndex]
  · rw [← he, axisEnd_axisIndex]

lemma cutMate_shapeEnd (P : PairShape) (e : Fin 4) :
    L.cutMate P (shapeEnd P e) = some (L.exitEnd e) :=
  congrArg (fun x => some (L.exitEnd x)) (P.endEquiv.apply_symm_apply e)

lemma cutMate_cases (P : PairShape) {x y : CutPiece n × Bool} (h : L.cutMate P x = some y) :
    (∃ e, x = L.exitEnd e ∧ y = shapeEnd P e) ∨ (∃ e, x = shapeEnd P e ∧ y = L.exitEnd e) ∨
      (∃ i, isArc i = false ∧ x = (.inl (.inl i), false) ∧ y = (.inl (L.last i), true)) ∨
      (∃ i, isArc i = false ∧ x = (.inl (L.last i), true) ∧ y = (.inl (.inl i), false)) := by
  obtain ⟨(o | m), b⟩ := x
  · cases b
    · rcases o with i | m <;> simp only [cutMate] at h
      · split_ifs at h with hi
        exact .inr (.inr (.inl ⟨i, by simpa using hi, rfl, (Option.some.inj h).symm⟩))
      · exact .inl ⟨axisEnd m true, by simp [exitEnd, axisIndex_axisEnd, axisSign_axisEnd],
          (Option.some.inj h).symm⟩
    · simp only [cutMate] at h
      rcases hm : L.mark o with _ | m <;> rw [hm] at h
      · simp only [Option.elim_none] at h
        split_ifs at h with hi
        exact .inr (.inr (.inr ⟨curveOf k o, by simpa using hi,
          by rw [← L.eq_last_of_mark hm], (Option.some.inj h).symm⟩))
      · exact .inl ⟨axisEnd m false, by
          simp [exitEnd, axisIndex_axisEnd, axisSign_axisEnd, ← L.eq_pred_of_mark hm],
          (Option.some.inj h).symm⟩
  · exact .inr (.inl ⟨P.endAxis (m, b), by simp [shapeEnd, PairShape.endEquiv,
      Equiv.ofBijective_symm_apply_apply], (Option.some.inj h).symm⟩)

lemma cutMate_symm (P : PairShape) {x y : CutPiece n × Bool} (h : L.cutMate P x = some y) :
    L.cutMate P y = some x := by
  rcases L.cutMate_cases P h with ⟨e, rfl, rfl⟩ | ⟨e, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩ | ⟨i, hi,
      rfl, rfl⟩
  · exact L.cutMate_shapeEnd P e
  · exact L.cutMate_exitEnd P e
  · simp [cutMate, (L.mark_last i).1, (L.mark_last i).2, hi]
  · simp [cutMate, hi]

lemma cutMate_ne (P : PairShape) (x : CutPiece n × Bool) : L.cutMate P x ≠ some x := fun h => by
  rcases L.cutMate_cases P h with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩ | ⟨i, -, h1, h2⟩ | ⟨i, -, h1, h2⟩
  all_goals
    rw [h1] at h2
    simp only [exitEnd, shapeEnd, Prod.mk.injEq] at h2
  · rcases Bool.eq_false_or_eq_true (axisSign e) with hs | hs <;> simp [hs] at h2
  · rcases Bool.eq_false_or_eq_true (axisSign e) with hs | hs <;> simp [hs] at h2
  · simp at h2
  · simp at h2

end CutLayout

namespace FrameCut

variable {n : ℕ} {isArc : Fin n → Bool} {k : Fin 2 → Fin n} {a : Fin 2 → ℝ → ℝ} {ρ : ℝ}
  (C : FrameCut isArc k a ρ)

/-- The parameter of the curve at a parameter of an outer interval. -/
def param (s : ℝ) (o : Fin n ⊕ Fin 2) (t : ℝ) : ℝ :=
  Canon.slide ((C.layout 0).start o) ((C.layout 0).stop o) ((C.layout s).start o)
    ((C.layout s).stop o) t

/-- The family of pieces of a shape at a crossing frame with a cut. -/
def pieces (Φ : Fin n → ℝ → ℝ → S.carrier) (φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier)
    (P : PairShape) : PieceFamily S (CutPiece n) where
  path s
    | .inl o => fun t => Φ (CutLayout.curveOf k o) s (C.param s o t)
    | .inr m => piecePath (φ s) P m
  mate := (C.layout 0).cutMate P
  mate_symm := fun _ _ => (C.layout 0).cutMate_symm P
  mate_ne := (C.layout 0).cutMate_ne P

@[simp] lemma pieces_mate (Φ : Fin n → ℝ → ℝ → S.carrier)
    (φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier) (P : PairShape) :
    (C.pieces Φ φ P).mate = (C.layout 0).cutMate P := rfl

lemma strictMono_param (s : ℝ) (o : Fin n ⊕ Fin 2) : StrictMono (C.param s o) :=
  strictMono_of_deriv_pos (C.deriv_slide_pos s o)

@[simp] lemma param_zero (s : ℝ) (o : Fin n ⊕ Fin 2) :
    C.param s o 0 = (C.layout s).start o := slide_zero

@[simp] lemma param_one (s : ℝ) (o : Fin n ⊕ Fin 2) :
    C.param s o 1 = (C.layout s).stop o := slide_one

/-- The parameters of an outer interval at a time fill it. -/
lemma param_image (s : ℝ) (o : Fin n ⊕ Fin 2) :
    C.param s o '' Icc 0 1 = Icc ((C.layout s).start o) ((C.layout s).stop o) := by
  have hc : Continuous (C.param s o) := continuous_iff_continuousAt.2 fun t =>
    (differentiableAt_of_deriv_ne_zero (C.deriv_slide_pos s o t).ne').continuousAt
  refine Subset.antisymm ?_ fun x hx => intermediate_value_Icc zero_le_one hc.continuousOn
    (by rwa [param_zero, param_one])
  rintro _ ⟨t, ht, rfl⟩
  exact ⟨(C.param_zero s o).symm.trans_le ((C.strictMono_param s o).monotone ht.1),
    ((C.strictMono_param s o).monotone ht.2).trans_eq (C.param_one s o)⟩

lemma param_mem (s : ℝ) (o : Fin n ⊕ Fin 2) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    C.param s o t ∈ Icc ((C.layout s).start o) ((C.layout s).stop o) :=
  C.param_image s o ▸ mem_image_of_mem _ ht

lemma layout_start_inr (s : ℝ) (m : Fin 2) :
    (C.layout s).start (.inr m) = a m s + coreWidth ρ := by
  simp [CutLayout.start, C.centre_eq, C.radius_eq]

lemma layout_stop (s : ℝ) (o : Fin n ⊕ Fin 2) :
    (C.layout s).stop o = ((C.layout 0).mark o).elim
      ((C.layout 0).base (CutLayout.curveOf k o) + 1) fun m => a m s - coreWidth ρ := by
  simp [CutLayout.stop, C.mark_eq s, C.base_eq s, C.centre_eq, C.radius_eq]

variable {Φ : Fin n → ℝ → ℝ → S.carrier} {φ : ℝ → EuclideanSpace ℝ (Fin 2) → S.carrier}
  {P : PairShape}

/-- An outer interval is anchored at its start. -/
lemma isAnchored_start (o : Fin n ⊕ Fin 2) {c : ℝ → ℝ} {v : ℝ}
    (hc : ∀ s, (C.layout s).start o = c s + v) :
    (C.pieces Φ φ P).IsAnchored Φ (.inl o, false) (CutLayout.curveOf k o) c v false := by
  set ℓ := (C.layout 0).stop o - (C.layout 0).start o with hℓ
  have hℓ0 : 0 < ℓ := sub_pos.2 ((C.layout 0).start_lt_stop o)
  refine ⟨fun x => v + ℓ * x, fun y => (y - v) / ℓ,
    .of_forall fun x => contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id), by
        simp [endParam],
    .of_forall fun y => (contDiffAt_id.sub contDiffAt_const).div_const ℓ, by simp [endParam],
    .of_forall fun y => by field_simp; ring, ?_, ?_, fun s₀ => ?_⟩
  · rw [((hasDerivAt_const_mul ℓ).const_add v).deriv]
    simpa [signOf] using hℓ0
  · rw [(((hasDerivAt_id' v).sub_const v).div_const ℓ).deriv]
    simpa [signOf] using hℓ0
  · filter_upwards [(continuous_snd.tendsto (s₀, endParam false)).eventually
        (gt_mem_nhds (show endParam false < 1 / 4 by norm_num [endParam]))] with z hz
    show Φ _ z.1 (C.param z.1 o z.2) = _
    rw [param, slide_eq_start hz.le, hc]
    congr 1
    simp only [ℓ]
    ring

/-- An outer interval is anchored at its stop. -/
lemma isAnchored_stop (o : Fin n ⊕ Fin 2) {c : ℝ → ℝ} {v : ℝ}
    (hc : ∀ s, (C.layout s).stop o = c s + v) :
    (C.pieces Φ φ P).IsAnchored Φ (.inl o, true) (CutLayout.curveOf k o) c v true := by
  set ℓ := (C.layout 0).stop o - (C.layout 0).start o with hℓ
  have hℓ0 : 0 < ℓ := sub_pos.2 ((C.layout 0).start_lt_stop o)
  refine ⟨fun x => v + ℓ * (x - 1), fun y => (y - v) / ℓ + 1,
    .of_forall fun x => contDiffAt_const.add (contDiffAt_const.mul
      (contDiffAt_id.sub contDiffAt_const)), by simp [endParam],
    .of_forall fun y => ((contDiffAt_id.sub contDiffAt_const).div_const ℓ).add contDiffAt_const,
    by simp [endParam], .of_forall fun y => by field_simp; ring, ?_, ?_, fun s₀ => ?_⟩
  · simp only [endParam, cond_true]
    rw [((((hasDerivAt_id' (1 : ℝ)).sub_const 1).const_mul ℓ).const_add v).deriv]
    simpa [signOf] using hℓ0
  · rw [((((hasDerivAt_id' v).sub_const v).div_const ℓ).add_const 1).deriv]
    simpa [signOf] using hℓ0
  · filter_upwards [(continuous_snd.tendsto (s₀, endParam true)).eventually
        (lt_mem_nhds (show 3 / 4 < endParam true by norm_num [endParam]))] with z hz
    show Φ _ z.1 (C.param z.1 o z.2) = _
    rw [param, slide_eq_stop hz.le, hc]
    congr 1
    simp only [ℓ]
    ring

end FrameCut

end Canon.MarkedSurface

end
