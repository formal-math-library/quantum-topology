import Canon.TangleGeneral.Targets.Proofs.Reverse
import Canon.TangleGeneral.Values.Proofs.Exchange.Folds.MirroredMark
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.ExchangeExport
import Canon.TangleGeneral.Values.Proofs.Mirror.Shapes

/-!
# The theories of the exchange with the other sign of the first covector

With squares the mirrored mark gives values which allow the models of the exchange as they stand.
Without squares the first axis is one of the plane, so there the models are mirrored too: values
of mirrored models are values in the solid read backwards in its first direction, which has the
same edge plane and is a solid with adjoints when the solid is.  So either way the corner at the
second handle goes to a universal cap of a target.

## Main definitions

* `TangleGeneral.Values.ModelTheory.mirror`: values of mirrored models.

## Main results

* `TangleGeneral.Values.ModelTheory.allows_ofTang_mirroredMark`: with squares.
* `TangleGeneral.Values.ModelTheory.allows_mirror_ofTang`: without squares, mirrored.
* `TangleGeneral.Values.IsSolid.mk_mirroredCorner_comp_mem_capClasses`: **the cap.**
-/

open CategoryTheory Simplicial Opposite Set HigherCat HigherCat.Bridge CobordismGeneral
open CobordismGeneral.Values (consIndex revDirections revMap_self revMap_of_ne)
open TangleGeneral.Local (Sub Diagram)
open TangleGeneral.Higher
open Canon (mapSpace)
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K K' : Fin 3 → SimplexCategory}

/-! ### Mirrored intervals and models -/

namespace SolidGrid

/-- **The intervals with the first direction mirrored.** -/
def mirror (G : SolidGrid E K) : SolidGrid E K where
  lo r y p := if r = 0 then -G.hi r y.rev p else G.lo r y p
  hi r y p := if r = 0 then -G.lo r y.rev p else G.hi r y p
  contDiff_lo r y := by
    split_ifs
    exacts [(G.contDiff_hi r _).neg, G.contDiff_lo r y]
  contDiff_hi r y := by
    split_ifs
    exacts [(G.contDiff_lo r _).neg, G.contDiff_hi r y]
  lo_lt_hi r y p := by
    split_ifs
    exacts [neg_lt_neg (G.lo_lt_hi r _ p), G.lo_lt_hi r y p]
  monotone_lo r p y y' h := by
    dsimp only
    split_ifs
    exacts [neg_le_neg (G.monotone_hi r p (Fin.rev_le_rev.2 h)), G.monotone_lo r p h]
  monotone_hi r p y y' h := by
    dsimp only
    split_ifs
    exacts [neg_le_neg (G.monotone_lo r p (Fin.rev_le_rev.2 h)), G.monotone_hi r p h]

variable (G : SolidGrid E K)

/-- The span of the mirrored direction is the mirrored span. -/
theorem mem_span_mirror_zero {x : ℝ} {p : E} : x ∈ G.mirror.span 0 p ↔ -x ∈ G.span 0 p := by
  simp only [span, mirror, if_true, Fin.rev_zero, Fin.rev_last, mem_Ioo]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith

/-- The other spans are kept. -/
theorem span_mirror_of_ne {r : Fin 3} (hr : r ≠ 0) (p : E) : G.mirror.span r p = G.span r p := by
  simp [span, mirror, hr]

/-- **The mirrored box.** -/
theorem mem_box_mirror {z : Fin 2 → ℝ} {p : E} :
    z ∈ G.mirror.box p ↔ axisFlip 0 z ∈ G.box p := by
  simp only [box, mem_ofPred_eq, Fin.forall_fin_two]
  rw [show ((0 : Fin 2).castSucc) = (0 : Fin 3) from rfl, mem_span_mirror_zero,
    span_mirror_of_ne G (r := (1 : Fin 2).castSucc) (by decide)]
  simp [axisFlip_apply]

/-- Selecting mirrored intervals is mirroring the selected ones. -/
theorem mirror_reindex (θ : K' ⟶ K) :
    G.mirror.reindex ((revDirections (0 : Fin 3)).map θ) = (G.reindex θ).mirror := by
  have key : ∀ {H H' : SolidGrid E K'}, H.lo = H'.lo → H.hi = H'.hi → H = H' := by
    rintro ⟨⟩ ⟨⟩ rfl rfl
    rfl
  have e₀ : ∀ y, (((revDirections (0 : Fin 3)).map θ 0).toOrderHom y).rev =
      (θ 0).toOrderHom y.rev := fun y ↦ by
    show ((CobordismGeneral.Values.revMap 0 θ 0).toOrderHom y).rev = _
    rw [revMap_self]
    exact Fin.rev_rev _
  have e₁ : ∀ {r : Fin 3}, r ≠ 0 → (revDirections (0 : Fin 3)).map θ r = θ r := fun hr ↦
    revMap_of_ne 0 θ hr
  refine key (funext fun r ↦ funext fun y ↦ funext fun p ↦ ?_)
    (funext fun r ↦ funext fun y ↦ funext fun p ↦ ?_)
  · by_cases hr : r = 0
    · subst hr
      simp only [reindex, mirror, if_true]
      exact congrArg (fun y ↦ -G.hi 0 y p) (e₀ y)
    · simp only [reindex, mirror, if_neg hr, e₁ hr]
      rfl
  · by_cases hr : r = 0
    · subst hr
      simp only [reindex, mirror, if_true]
      exact congrArg (fun y ↦ -G.lo 0 y p) (e₀ y)
    · simp only [reindex, mirror, if_neg hr, e₁ hr]
      rfl

end SolidGrid

/-- The function with the first coordinate of the plane mirrored. -/
def mirrorFun (q : (Fin 2 → ℝ) × E → ℝ) : (Fin 2 → ℝ) × E → ℝ :=
  fun x ↦ q (axisFlip 0 x.1, x.2)

variable {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ}

/-- The derivative of a mirrored function along the plane. -/
theorem fderiv_mirrorFun (hq : ContDiff ℝ ∞ q) (z w : Fin 2 → ℝ) (p : E) :
    fderiv ℝ (mirrorFun q) (z, p) (w, 0) = fderiv ℝ q (axisFlip 0 z, p) (axisFlip 0 w, 0) := by
  have h : HasFDerivAt (fun x : (Fin 2 → ℝ) × E ↦ q (axisFlip 0 x.1, x.2)) _ (z, p) :=
    (hq.differentiable (by simp) (axisFlip 0 z, p)).hasFDerivAt.comp (z, p)
      (((axisFlip 0).hasFDerivAt.comp (z, p) hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  show fderiv ℝ (fun x : (Fin 2 → ℝ) × E ↦ q (axisFlip 0 x.1, x.2)) (z, p) (w, 0) = _
  rw [h.fderiv]
  rfl

/-- The critical points of a mirrored function are mirrored. -/
theorem fderiv_mirrorFun_single_eq_zero (hq : ContDiff ℝ ∞ q) {z : Fin 2 → ℝ} {p : E}
    {r : Fin 2} (hd : fderiv ℝ (mirrorFun q) (z, p) (Pi.single r 1, 0) = 0) :
    fderiv ℝ q (axisFlip 0 z, p) (Pi.single r 1, 0) = 0 := by
  rw [fderiv_mirrorFun hq] at hd
  rcases eq_or_ne r 0 with rfl | hr
  · rw [show axisFlip 0 (Pi.single (0 : Fin 2) (1 : ℝ)) = -Pi.single 0 1 from
        funext (Fin.forall_fin_two.2 ⟨by simp [axisFlip_apply], by simp [axisFlip_apply]⟩),
      show ((-Pi.single 0 1, 0) : (Fin 2 → ℝ) × E) = -((Pi.single 0 1, 0) : (Fin 2 → ℝ) × E) by
        simp, map_neg, neg_eq_zero] at hd
    exact hd
  · rwa [axisFlip_single (i := 0) (fun e ↦ hr (Fin.ext e))] at hd

/-- **A mirrored model is a model.** -/
theorem IsSolidModel.mirror (h : IsSolidModel G q) : IsSolidModel G.mirror (mirrorFun q) where
  smooth := h.smooth.comp (((axisFlip 0).contDiff.comp contDiff_fst).prodMk contDiff_snd)
  bound p z hz := h.bound p _ (G.mem_box_mirror.1 hz)
  window p := by simpa [SolidGrid.mirror] using h.window p
  first_plane y p z hz hy hs := by
    refine h.first_plane y.rev p _ (G.mem_box_mirror.1 hz) ?_
      ((G.span_mirror_of_ne (by decide) p).le hs)
    simp only [SolidGrid.interval, SolidGrid.mirror, if_true, mem_Icc] at hy
    simp only [SolidGrid.interval, mem_Icc, axisFlip_apply, Fin.val_zero, if_true]
    constructor <;> linarith [hy.1, hy.2]
  second_plane y p z hz hy hd hs := by
    refine h.second_plane y p _ (G.mem_box_mirror.1 hz) ?_
      (fderiv_mirrorFun_single_eq_zero h.smooth hd) ((G.span_mirror_of_ne (by decide) p).le hs)
    simpa [SolidGrid.interval, SolidGrid.mirror, axisFlip_apply] using hy
  critical y p z hz hd hs := by
    refine h.critical y p _ (G.mem_box_mirror.1 hz)
      (fun r ↦ fderiv_mirrorFun_single_eq_zero h.smooth (hd r)) ?_
    simpa [SolidGrid.interval, SolidGrid.mirror, mirrorFun] using hs

namespace ModelTheory

variable {Z : Local.Diagram 3}

/-- **The values of mirrored models**, in the diagram with the first direction read backwards. -/
def mirror (τ : ModelTheory Z) : ModelTheory (Values.reverse 0 Z) where
  Allowed G q := IsSolidModel G q ∧ τ.Allowed G.mirror (mirrorFun q)
  allowed_reindex := fun {E _ _ K K' G q} ⟨h, ha⟩ θ ↦
    ⟨h.reindex θ, G.mirror_reindex θ ▸ τ.allowed_reindex ha _⟩
  allowed_of_avoids := fun {E _ _ K G q} h hq ↦ ⟨h, τ.allowed_of_avoids h.mirror fun p z hz hs ↦
    hq p _ (G.mem_box_mirror.1 hz) ((G.span_mirror_of_ne (by decide) p).le hs)⟩
  value h ha := τ.value h.mirror ha.2
  value_map := fun {E _ _ K K' G q} h ha θ ↦ by
    refine (τ.value_map h.mirror ha.2 ((revDirections (0 : Fin 3)).map θ)).trans ?_
    have key : ∀ {H H' : SolidGrid E K'} (_ : H = H') (h₁ : IsSolidModel H (mirrorFun q))
        (a₁ : τ.Allowed H (mirrorFun q)) (h₂ : IsSolidModel H' (mirrorFun q))
        (a₂ : τ.Allowed H' (mirrorFun q)), τ.value h₁ a₁ = τ.value h₂ a₂ := by
      intro H H' e h₁ a₁ h₂ a₂
      subst e
      rfl
    exact key (G.mirror_reindex θ) _ _ _ _
  value_congr_along := fun {E F P _ _ _ _ _ _ K G q G' q'} h ha h' ha' φ ψ hlo hhi hq {n} v ↦
    τ.value_congr_along h.mirror ha.2 h'.mirror ha'.2 φ ψ
      (fun r y x ↦ by simp only [SolidGrid.mirror, hlo, hhi])
      (fun r y x ↦ by simp only [SolidGrid.mirror, hlo, hhi]) (fun z x ↦ hq _ x) v

/-- **With squares the mirrored mark allows the models of the exchange.** -/
theorem allows_ofTang_mirroredMark {j p : ℕ} {ε : Fin (p + 1) → ℝ}
    {S : Sub (memberTangles j (p + 1))} {C : Local.Diagram (j + 1 + (p + 1 + 2))}
    (y : S.toDiagram ⟶ C) (hε : ∀ a, |ε a| = 1) (hS : memberStep j (p + 1) 0 ≤ S)
    (hS' : memberStep j (p + 1) (negativeCount ε + 2) ≤ S) :
    (ofTang ε (mirroredMark j ε) S y rfl hε hS).AllowsSheared ∧
      (ofTang ε (mirroredMark j ε) S y rfl hε hS).AllowsFolds := by
  constructor
  · intro E _ _ K G σ h hσ
    refine ⟨h, fun L v ↦ hS' _ (markedMember_mem_mirrored h hε h.smooth
      (fun _ ↦ (squaresHeight_comp_axisFlip ε _).symm) (fun pt x _ _ _ hd J _ hH hl _ ↦ ?_) L v)⟩
    exact (CriticalData.isInFiltration_succ J).2
      (Or.inl ⟨_, le_rfl, isMorse_exchange hε (hσ pt) hd hH hl⟩)
  · intro E _ _ K G q h hm
    refine ⟨h, fun L v ↦ hS' _ (markedMember_mem_mirrored h hε h.smooth
      (fun _ ↦ (squaresHeight_comp_axisFlip ε _).symm) (fun pt x hz hs _ hd' J hJ hH hl hC ↦ ?_)
      L v)⟩
    have e : planeProj (p + 1) (axisFlip 0 x) = planeProj (p + 1) x :=
      funext fun r ↦ by simp [axisFlip_apply]
    obtain ⟨hval, hcrit⟩ := exists_plane_critical ε h hε hd'
    refine isInFiltration_of_folds h.smooth hε (hm pt _ (e ▸ hz) hcrit ?_) hJ hH hl hC
    have hflip := congrFun (squaresHeight_comp_axisFlip ε fun z ↦ q (z, pt)) x
    exact ((hflip.symm.trans hval) ▸ hs :)

/-- **Without squares the mirrored values with the mirrored mark allow them.** -/
theorem allows_mirror_ofTang {j : ℕ} {ε : Fin 0 → ℝ} {S : Sub (memberTangles j 0)}
    {C : Local.Diagram (j + 1 + (0 + 2))} (y : S.toDiagram ⟶ C) (hε : ∀ a, |ε a| = 1)
    (hS : memberStep j 0 0 ≤ S) (hS' : memberStep j 0 (negativeCount ε + 2) ≤ S) :
    (ofTang ε (mirroredMark j ε) S y rfl hε hS).mirror.AllowsSheared ∧
      (ofTang ε (mirroredMark j ε) S y rfl hε hS).mirror.AllowsFolds := by
  have e : ∀ x : Fin (0 + 2) → ℝ, planeProj 0 (axisFlip 0 x) = axisFlip 0 (planeProj 0 x) :=
    fun x ↦ funext fun r ↦ by simp [axisFlip_apply]
  constructor
  · intro E _ _ K G σ h hσ
    refine ⟨h, h.mirror, fun L v ↦ hS' _ (markedMember_mem_mirrored h.mirror hε h.smooth
      (fun pt ↦ (squaresHeight_comp_axisFlip_plane ε fun z ↦ exchangeHeight σ (z, pt)).symm)
      (fun pt x _ _ _ hd J _ hH hl _ ↦ ?_) L v)⟩
    exact (CriticalData.isInFiltration_succ J).2
      (Or.inl ⟨_, le_rfl, isMorse_exchange hε (hσ pt) hd hH hl⟩)
  · intro E _ _ K G q h hm
    refine ⟨h, h.mirror, fun L v ↦ hS' _ (markedMember_mem_mirrored h.mirror hε h.smooth
      (fun pt ↦ (squaresHeight_comp_axisFlip_plane ε fun z ↦ q (z, pt)).symm)
      (fun pt x hz hs _ hd' J hJ hH hl hC ↦ ?_) L v)⟩
    obtain ⟨hval, hcrit⟩ := exists_plane_critical ε h hε hd'
    refine isInFiltration_of_folds h.smooth hε
      (hm pt _ ((e x).symm ▸ G.mem_box_mirror.1 hz) hcrit ?_) hJ hH hl hC
    rw [← hval, ← G.span_mirror_of_ne (r := 2) (by decide)]
    have hflip := congrFun (squaresHeight_comp_axisFlip_plane ε fun z ↦ q (z, pt)) x
    exact (show squaresHeight ε (fun z ↦ q (z, pt)) (axisFlip 0 x) =
      squaresHeight ε (fun z ↦ mirrorFun q (z, pt)) x from hflip) ▸ hs

end ModelTheory

/-! ### The solid read backwards -/

/-- The edges of the first direction read backwards are the edges. -/
theorem consIndex_comp_revDirections_zero :
    consIndex (.mk 1) 2 ⋙ revDirections (0 : Fin 3) = consIndex (.mk 1) 2 := by
  refine CategoryTheory.Functor.hext (fun _ ↦ rfl) fun A B f ↦ heq_of_eq (funext fun r ↦ ?_)
  show CobordismGeneral.Values.revMap (0 : Fin 3) ((consIndex (.mk 1) 2).map f) r = _
  rcases eq_or_ne r 0 with rfl | hr
  · rw [revMap_self]
    exact SimplexCategory.rev.map_id _
  · exact revMap_of_ne 0 _ hr

/-- **The edge plane of the solid read backwards** is that of the solid. -/
theorem edgePlane_reverse_zero (Z : Local.Diagram 3) :
    edgePlane (Values.reverse 0 Z) = edgePlane Z :=
  congrArg (fun F : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) ↦ F.op ⋙ Z)
    consIndex_comp_revDirections_zero

/-- **A solid read backwards in its first direction is a solid.** -/
theorem IsSolid.reverse_zero {Z : Local.Diagram 3} (hZ : IsSolid Z) :
    IsSolid (Values.reverse 0 Z) where
  fibrant := isInjectivelyFibrant_reverse 0 hZ.fibrant
  segal := TangleGeneral.isNFoldSegal_revDirections 0 hZ.segal
  complete i := TangleGeneral.satisfiesCSS_revDirections 0 (hZ.complete i)

/-- Universal caps along equal planes. -/
theorem mk_mem_capClasses_of_eq {Y Y' : Local.Diagram 2} (e : Y = Y') (hY : IsPlane Y)
    (hY' : IsPlane Y') {c : (shape CobordismLow.Local.pairCorner).toDiagram ⟶ Y}
    (h : SSet.π₀.mk (mapSpace.ofHom c) ∈ capClasses hY) :
    SSet.π₀.mk (mapSpace.ofHom (c ≫ eqToHom e)) ∈ capClasses hY' := by
  subst e
  simpa using h

/-- **The mirrored corner goes to a universal cap** in every solid with adjoints. -/
theorem IsSolid.mk_mirroredCorner_comp_mem_capClasses {Z Z' : Local.Diagram 3}
    {τ : ModelTheory (Values.reverse 0 Z)} (hτ : τ.AllowsSheared) (hf : τ.AllowsFolds)
    (hZ : IsSolid Z') (hA₁ : AdmitsAdjoints 1 Z') (hA₂ : AdmitsAdjoints 2 Z') (φ : Z ⟶ Z') :
    SSet.π₀.mk (mapSpace.ofHom (exchangeCorner hτ ≫ eqToHom (edgePlane_reverse_zero Z) ≫
      Functor.whiskerLeft (consIndex (.mk 1) 2).op φ)) ∈ capClasses hZ.isPlane_edgePlane := by
  have hA : ∀ i, 0 < i → (hi : i < 3) → SatisfiesCSS Z' ⟨i, hi⟩ → AdmitsAdjoints i Z' →
      AdmitsAdjoints i (Values.reverse 0 Z') := fun i hi hi' hc hA ↦
    CobordismGeneral.Values.admitsAdjoints_revDirections hZ.segal.1 hi hi' hc hA 0
  have h := mk_mem_capClasses_of_eq (edgePlane_reverse_zero Z') _ hZ.isPlane_edgePlane
    (hZ.reverse_zero.mk_exchangeCorner_comp_mem_capClasses hτ hf
      (hA 1 Nat.one_pos (by decide) (hZ.complete 0) hA₁)
      (hA 2 two_pos (by decide) (hZ.complete 1) hA₂)
      (Functor.whiskerLeft (revDirections (0 : Fin 3)).op φ))
  have key : ∀ {F F' : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)} (e : F = F'),
      eqToHom (congrArg (fun F ↦ F.op ⋙ Z) e) ≫ Functor.whiskerLeft F'.op φ =
        Functor.whiskerLeft F.op φ ≫ eqToHom (congrArg (fun F ↦ F.op ⋙ Z') e) := by
    rintro F F' rfl
    simp
  rw [Category.assoc] at h
  rwa [key consIndex_comp_revDirections_zero]

end TangleGeneral.Values

end
