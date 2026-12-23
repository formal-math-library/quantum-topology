import Canon.CobordismGeneral.Values.Proofs.StepPath.Fold
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.CornerPoint
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.MorseModels

/-!
# Moving corners of saddles among the planar members

Intervals of the corner of a pair moving with a time, and a function on the plane which on them
has only saddles positive along `(1, 2)`, give a shape of allowed models, when the height and the
intervals of the last direction are scaled into the window.  So the two ends of such a movement are
joined among the corners.

## Main definitions

* `TangleGeneral.Values.cornerMotion`: the intervals read at a time and scaled.
* `TangleGeneral.Values.IsScaledCorner`: the conditions.

## Main results

* `TangleGeneral.Values.IsScaledCorner.isShapeModel`: **moving saddles are shapes of models.**
* `TangleGeneral.Values.IsShapeModel.memberMap_congr_faces`: only the faces are seen.
-/

open CategoryTheory Simplicial Opposite Set CobordismLow
open CobordismGeneral.Values (consIndex cornerPlane IsSaddleCorner)
open CobordismLow.Local (pairIndex pairCorner)
open Canon (mapSpace)
open Canon.Bordism (fibreDeriv)
open CobordismGeneral.Generation (Coord)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3} {τ : ModelTheory Z}

/-- **Only the intervals over the faces of a shape are seen.** -/
theorem IsShapeModel.memberMap_congr_faces {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {P : Fin 2 → SimplexCategory}
    {Φ : (Fin 2 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory)} {s : Faces P}
    {G : SolidGrid E (Φ.obj P)} {q : (Fin 2 → ℝ) × E → ℝ} {G' : SolidGrid F (Φ.obj P)}
    {q' : (Fin 2 → ℝ) × F → ℝ} (h : IsShapeModel τ Φ s G q) (h' : IsShapeModel τ Φ s G' q')
    (p : E) (p' : F)
    (hgrid : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op P ⟶ J), labelledFace f ∈ s → ∀ r y,
      (G.reindex (Φ.map f.unop)).lo r y p = (G'.reindex (Φ.map f.unop)).lo r y p' ∧
        (G.reindex (Φ.map f.unop)).hi r y p = (G'.reindex (Φ.map f.unop)).hi r y p')
    (hq : ∀ z, q (z, p) = q' (z, p')) : h.memberMap p = h'.memberMap p' := by
  ext J L x
  obtain ⟨⟨n⟩⟩ := L
  have e := τ.value_congr_along (h x.1 x.2).1 (h x.1 x.2).2 (h' x.1 x.2).1 (h' x.1 x.2).2
    (ContinuousAffineMap.const ℝ ℝ p) (ContinuousAffineMap.const ℝ ℝ p')
    (fun r y _ ↦ (hgrid x.1 x.2 r y).1) (fun r y _ ↦ (hgrid x.1 x.2 r y).2) (fun z _ ↦ hq z)
    fun _ : Fin (n + 1) ↦ (0 : ℝ)
  have := congrArg SSet.yonedaEquiv e
  rw [yonedaEquiv_codiscSimplex_comp, yonedaEquiv_codiscSimplex_comp] at this
  exact this

variable (D : MovingGrid I fun r ↦ (pairIndex r).len) (A : MovingGrid I fun _ : Fin 1 ↦ 1)
  (φ : ℝ → I) (scale : ℝ → ℝ)

/-- The smoothness of moving intervals read at a time. -/
structure IsSmoothMotion : Prop where
  /-- The scale is positive. -/
  pos : ∀ t, 0 < scale t
  /-- It is smooth. -/
  contDiff_scale : ContDiff ℝ ∞ scale
  /-- The intervals of the last two directions are smooth in the time. -/
  contDiff_pair : ∀ r y, ContDiff ℝ ∞ (fun t ↦ D.lo r y (φ t)) ∧
    ContDiff ℝ ∞ (fun t ↦ D.hi r y (φ t))
  /-- So are those of the first direction of the plane. -/
  contDiff_edge : ∀ y, ContDiff ℝ ∞ (fun t ↦ A.lo 0 y (φ t)) ∧
    ContDiff ℝ ∞ (fun t ↦ A.hi 0 y (φ t))

variable {D A φ scale}

/-- **Intervals of a corner read at a time**, those of the last direction scaled. -/
def cornerMotion (h : IsSmoothMotion D A φ scale) :
    SolidGrid ℝ ((consIndex (.mk 1) 2).obj pairIndex) where
  lo := Fin.cases (fun y t ↦ A.lo 0 y (φ t))
    fun r y t ↦ (if r = 1 then scale t else 1) * D.lo r y (φ t)
  hi := Fin.cases (fun y t ↦ A.hi 0 y (φ t))
    fun r y t ↦ (if r = 1 then scale t else 1) * D.hi r y (φ t)
  contDiff_lo := Fin.cases (fun y ↦ (h.contDiff_edge y).1) fun r y ↦ by
    refine ContDiff.mul ?_ (h.contDiff_pair r y).1
    split_ifs
    exacts [h.contDiff_scale, contDiff_const]
  contDiff_hi := Fin.cases (fun y ↦ (h.contDiff_edge y).2) fun r y ↦ by
    refine ContDiff.mul ?_ (h.contDiff_pair r y).2
    split_ifs
    exacts [h.contDiff_scale, contDiff_const]
  lo_lt_hi := Fin.cases (fun y t ↦ A.lo_lt_hi 0 y _) fun r y t ↦ by
    refine mul_lt_mul_of_pos_left (D.lo_lt_hi r y _) ?_
    split_ifs
    exacts [h.pos t, one_pos]
  monotone_lo := Fin.cases (fun t ↦ A.monotone_lo 0 _) fun r t y y' hy ↦ by
    refine mul_le_mul_of_nonneg_left (D.monotone_lo r _ hy) ?_
    split_ifs
    exacts [(h.pos t).le, zero_le_one]
  monotone_hi := Fin.cases (fun t ↦ A.monotone_hi 0 _) fun r t y y' hy ↦ by
    refine mul_le_mul_of_nonneg_left (D.monotone_hi r _ hy) ?_
    split_ifs
    exacts [(h.pos t).le, zero_le_one]

/-- **A moving corner of saddles, scaled into the window.** -/
structure IsScaledCorner (D : MovingGrid I fun r ↦ (pairIndex r).len)
    (A : MovingGrid I fun _ : Fin 1 ↦ 1) (φ : ℝ → I) (scale : ℝ → ℝ)
    (q : Coord 2 × I → ℝ) : Prop extends IsSmoothMotion D A φ scale where
  /-- The function is a corner of saddles. -/
  isSaddleCorner : ∃ X w, IsSaddleCorner D X A q w
  /-- The scaled function is smooth in the point and the time. -/
  smooth : ContDiff ℝ ∞ fun z : (Fin 2 → ℝ) × ℝ ↦ scale z.2 * q (z.1, φ z.2)
  /-- It is bounded on the plane of the corner. -/
  bound : ∀ t, ∀ z ∈ cornerPlane D A (φ t), |scale t * q (z, φ t)| ≤ 400
  /-- The scaled levels are in the window. -/
  window : ∀ t, -1 ≤ scale t * D.lo 1 (0 : Fin 3) (φ t) ∧
    scale t * D.hi 1 (1 : Fin 3) (φ t) ≤ 1
  /-- The saddles are positive along `(1, 2)`. -/
  positive : ∀ p, ∀ z ∈ cornerPlane D A p, fibreDeriv q (z, p) = 0 →
    0 < fderiv ℝ (fderiv ℝ fun z ↦ q (z, p)) z ![1, 2] ![1, 2]

variable {q : Coord 2 × I → ℝ}

/-- **Moving saddles are shapes of models.** -/
theorem IsScaledCorner.isShapeModel (h : IsScaledCorner D A φ scale q) (hτ : τ.AllowsMorse) :
    IsShapeModel τ (consIndex (.mk 1) 2) pairCorner (cornerMotion h.toIsSmoothMotion)
      fun z ↦ scale z.2 * q (z.1, φ z.2) := by
  intro J f hf
  obtain ⟨X, w, hq⟩ := h.isSaddleCorner
  obtain ⟨a, b, rfl⟩ : ∃ a b : ℕ, J = op (DimensionTwo.DualPart.cellIndex a b) :=
    ⟨(J.unop 0).len, (J.unop 1).len,
      Opposite.unop_injective (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨α, β, rfl⟩ : ∃ (α : ⦋a⦌ ⟶ ⦋3⦌) (β : ⦋b⦌ ⟶ ⦋2⦌), f = pairMap α β :=
    ⟨f.unop 0, f.unop 1, Quiver.Hom.unop_inj (funext fun i ↦ by fin_cases i <;> rfl)⟩
  obtain ⟨hα, hβ, hαβ⟩ := pairMap_mem_pairCorner hf
  set θ := (consIndex (.mk 1) 2).map (pairMap α β).unop
  set G := (cornerMotion h.toIsSmoothMotion).reindex θ
  have hspan₀ : ∀ t, G.span 0 t = Ioo (A.lo 0 0 (φ t)) (A.hi 0 1 (φ t)) := fun _ ↦ rfl
  have hspan₁ : ∀ t, G.span 1 t ⊆ Ioo (D.lo 0 (1 : Fin 4) (φ t)) (D.hi 0 (3 : Fin 4) (φ t)) :=
    fun t x hx ↦ by
    have e₁ : G.lo 1 0 t = 1 * D.lo 0 (α.toOrderHom 0) (φ t) := rfl
    have e₂ : G.hi 1 (Fin.last _) t = 1 * D.hi 0 (α.toOrderHom (Fin.last _)) (φ t) := rfl
    have h₁ := D.monotone_lo 0 (φ t)
      (show (1 : Fin 4) ≤ α.toOrderHom 0 from Fin.one_le_of_ne_zero (hα 0))
    have h₂ := D.monotone_hi 0 (φ t) (Fin.le_last (α.toOrderHom (Fin.last _)) :
      α.toOrderHom (Fin.last _) ≤ (3 : Fin 4))
    obtain ⟨hx₁, hx₂⟩ := hx
    rw [e₁, one_mul] at hx₁
    rw [e₂, one_mul] at hx₂
    exact ⟨h₁.trans_lt hx₁, hx₂.trans_le h₂⟩
  have hbox : ∀ t, G.box t ⊆ cornerPlane D A (φ t) := fun t z hz ↦
    ⟨hspan₀ t ▸ hz 0, hspan₁ t (hz 1)⟩
  have htop : ∀ t, scale t * D.lo 1 (0 : Fin 3) (φ t) ≤ G.lo 2 0 t ∧
      G.hi 2 (Fin.last _) t ≤ scale t * D.hi 1 (1 : Fin 3) (φ t) := fun t ↦ by
    have e₁ : G.lo 2 0 t = scale t * D.lo 1 (β.toOrderHom 0) (φ t) := rfl
    have e₂ : G.hi 2 (Fin.last _) t = scale t * D.hi 1 (β.toOrderHom (Fin.last _)) (φ t) := rfl
    rw [e₁, e₂]
    exact ⟨mul_le_mul_of_nonneg_left (D.monotone_lo 1 _ (Fin.zero_le _)) (h.pos t).le,
      mul_le_mul_of_nonneg_left (D.monotone_hi 1 _ ((by decide : ∀ v : Fin 3, v ≠ 2 → v ≤ 1) _
        (hβ _))) (h.pos t).le⟩
  have hfib : ∀ p z, ContDiff ℝ ∞ (fun z ↦ q (z, p)) ∧
      HasFDerivAt (fun z ↦ q (z, p)) (fibreDeriv q (z, p)) z := fun p z ↦ by
    have hc : ContDiff ℝ ∞ fun z ↦ q (z, p) :=
      contDiff_iff_contDiffAt.2 fun z ↦ hq.smooth.1 (z, p) trivial
    exact ⟨hc, ((hc.differentiable (by simp)) z).hasFDerivAt⟩
  have hder : ∀ t z v, fderiv ℝ (fun z : (Fin 2 → ℝ) × ℝ ↦ scale z.2 * q (z.1, φ z.2))
      (z, t) (v, 0) = scale t * fibreDeriv q (z, φ t) v := fun t z v ↦ by
    have h₁ : HasFDerivAt (fun w ↦ scale t * q (w, φ t)) _ z :=
      HasFDerivAt.comp (g := fun z : (Fin 2 → ℝ) × ℝ ↦ scale z.2 * q (z.1, φ z.2))
        (f := fun w : Fin 2 → ℝ ↦ (w, t)) z
        (h.smooth.differentiable (by simp) (z, t)).hasFDerivAt (hasFDerivAt_prodMk_left z t)
    have h₂ := (hfib (φ t) z).2.const_mul (scale t)
    simpa using DFunLike.congr_fun (h₁.unique h₂) v
  have hd : ∀ t z r, fderiv ℝ (fun z : (Fin 2 → ℝ) × ℝ ↦ scale z.2 * q (z.1, φ z.2))
      (z, t) (Pi.single r 1, 0) = 0 → fibreDeriv q (z, φ t) (Pi.single r 1) = 0 :=
    fun t z r e ↦ (mul_eq_zero.1 ((hder t z _).symm.trans e)).resolve_left (h.pos t).ne'
  have hd' : ∀ t z, (∀ r, fderiv ℝ (fun z : (Fin 2 → ℝ) × ℝ ↦ scale z.2 * q (z.1, φ z.2))
      (z, t) (Pi.single r 1, 0) = 0) → fibreDeriv q (z, φ t) = 0 := fun t z e ↦ by
    refine ContinuousLinearMap.coe_inj.1 (LinearMap.pi_ext' fun r ↦ LinearMap.ext_ring ?_)
    simpa using hd t z r (e r)
  have hmodel : IsSolidModel G fun z ↦ scale z.2 * q (z.1, φ z.2) :=
    { smooth := h.smooth
      bound := fun t z hz ↦ h.bound t z (hbox t hz)
      window := fun t ↦ ⟨(h.window t).1.trans (htop t).1, (htop t).2.trans (h.window t).2⟩
      first_plane := fun y t z hz hy hs ↦ by
        have := mul_le_mul_of_nonneg_left (hq.side y (φ t) z (hbox t hz) hy) (h.pos t).le
        exact absurd hs.1 (not_lt.2 (this.trans (htop t).1))
      second_plane := fun y t z hz hy hdz hs ↦ by
        have hy' : z 1 ∈ Icc (D.lo 0 (α.toOrderHom y) (φ t)) (D.hi 0 (α.toOrderHom y) (φ t)) := by
          have : z 1 ∈ Icc (1 * D.lo 0 (α.toOrderHom y) (φ t))
              (1 * D.hi 0 (α.toOrderHom y) (φ t)) := hy
          rwa [one_mul, one_mul] at this
        rcases (by decide : ∀ v : Fin 4, v ≠ 0 → v = 1 ∨ v = 3 ∨ v = 2) _ (hα y)
          with e | e | e
        iterate 2
          have := mul_le_mul_of_nonneg_left (hq.above _ (by simp [e]) (φ t) z (hbox t hz) hy'
            (hd t z 0 hdz)) (h.pos t).le
          exact absurd hs.2 (not_lt.2 ((htop t).2.trans this))
        rw [e] at hy'
        have hlow := mul_le_mul_of_nonneg_left (hq.below (φ t) z (hbox t hz) hy' (hd t z 0 hdz))
          (h.pos t).le
        have hno := (hαβ.resolve_left fun hc ↦ hc y e) 0
        have : scale t * D.lo 1 (1 : Fin 3) (φ t) ≤ scale t * D.lo 1 (β.toOrderHom 0) (φ t) :=
          mul_le_mul_of_nonneg_left (D.monotone_lo 1 _ (Fin.one_le_of_ne_zero hno)) (h.pos t).le
        exact absurd hs.1 (not_lt.2 (hlow.trans this))
      critical := fun y t z hz hdz hy ↦ by
        obtain ⟨hy₁, hy₂⟩ : scale t * D.lo 1 (β.toOrderHom y) (φ t) ≤ scale t * q (z, φ t) ∧
            scale t * q (z, φ t) ≤ scale t * D.hi 1 (β.toOrderHom y) (φ t) := hy
        exact hq.critical _ (hβ y) (φ t) z (hbox t hz) (hd' t z hdz)
          ⟨(mul_le_mul_iff_right₀ (h.pos t)).1 hy₁, (mul_le_mul_iff_right₀ (h.pos t)).1 hy₂⟩ }
  refine ⟨hmodel, hτ hmodel fun t z hz hdz _ ↦ ?_⟩
  have h0 := hd' t z hdz
  obtain ⟨hdet, -⟩ := hq.saddle (φ t) z (hbox t hz) h0
  have hp := h.positive (φ t) z (hbox t hz) h0
  have hH : ∀ u v, fderiv ℝ (fderiv ℝ fun w ↦ scale t * q (w, φ t)) z u v =
      scale t * fderiv ℝ (fderiv ℝ fun w ↦ q (w, φ t)) z u v := fun u v ↦ by
    have e : (fderiv ℝ fun w ↦ scale t * q (w, φ t)) =
        fun w ↦ scale t • fderiv ℝ (fun w ↦ q (w, φ t)) w := funext fun w ↦
      fderiv_const_mul ((hfib (φ t) w).2.differentiableAt) _
    rw [e, fderiv_fun_const_smul
      (((hfib (φ t) z).1.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiable
        (by simp) z)]
    rfl
  refine Or.inr ⟨?_, Or.inl ?_⟩ <;> simp only [hH]
  · have := mul_lt_mul_of_pos_left hdet (mul_pos (h.pos t) (h.pos t))
    linarith
  · exact mul_pos (h.pos t) hp

end TangleGeneral.Values
