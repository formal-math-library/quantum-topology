import Canon.CobordismGeneral.Values.Proofs.LowerUnits.RegularMembers
import Canon.TangleGeneral.Values.Proofs.CapGood.Solid
import Canon.TangleGeneral.Values.Proofs.Exchange.Members.Slides
import Canon.TangleGeneral.Values.Proofs.Exchange.Planes.SolidShapes

/-!
# Regular models in the bottom plane

Intervals in two directions which move straight, with one interval near zero in the last, are
intervals in three directions.  A function of the first coordinate whose graph is transverse to
them gives with them models of tangles without critical points: the second coordinate moves every
value.  So where such models are allowed they give maps out of shapes into the bottom plane.

## Main definitions

* `TangleGeneral.Values.ModelTheory.AllowsRegular`: models without critical points are allowed.
* `TangleGeneral.Values.planeSolid D₀ D₁`: the intervals.

## Main results

* `TangleGeneral.Values.isSolidModel_planeHeight`: transverse graphs give models.
* `TangleGeneral.Values.isShapeModel_plane`: so they give allowed models on shapes.
-/

open CategoryTheory Simplicial Opposite Set HigherCat
open CobordismLow (MovingGrid)
open CobordismGeneral.Values (planeHeight IsTransverse)
open scoped ContDiff unitInterval

noncomputable section

namespace TangleGeneral.Values

variable {Z : Local.Diagram 3}

/-- The models without a critical value in the span of the last direction are allowed. -/
def ModelTheory.AllowsRegular (τ : ModelTheory Z) : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Fin 3 → SimplexCategory}
    {G : SolidGrid E K} {q : (Fin 2 → ℝ) × E → ℝ},
    IsSolidModel G q → (∀ p, ∀ z ∈ G.box p, q (z, p) ∈ G.span 2 p →
      ∃ r, fderiv ℝ q (z, p) (Pi.single r 1, 0) ≠ 0) → τ.Allowed G q

variable {k k' : Fin 2 → SimplexCategory}

/-- The ends of intervals of the plane and of one near zero in the last direction. -/
def planeEnd (f : ∀ r, Fin ((k r).len + 1) → ℝ) (c : ℝ) :
    (r : Fin 3) → Fin (((appendZeroFunctor 2 1).obj k r).len + 1) → ℝ :=
  fun r ↦ match r with
    | 0 => f 0
    | 1 => f 1
    | 2 => fun _ ↦ c

/-- **Constant intervals of the plane**, the last one near zero. -/
def planeConst (D : MovingGrid PUnit fun r ↦ (k r).len) :
    SolidGrid ℝ ((appendZeroFunctor 2 1).obj k) where
  lo r y _ := planeEnd (fun r y ↦ D.lo r y ⟨⟩) (-(1 / 100)) r y
  hi r y _ := planeEnd (fun r y ↦ D.hi r y ⟨⟩) (1 / 100) r y
  contDiff_lo _ _ := contDiff_const
  contDiff_hi _ _ := contDiff_const
  lo_lt_hi
    | 0, y, _ => D.lo_lt_hi 0 y ⟨⟩
    | 1, y, _ => D.lo_lt_hi 1 y ⟨⟩
    | 2, _, _ => show -(1 / 100 : ℝ) < 1 / 100 by norm_num
  monotone_lo
    | 0, _ => fun _ _ h ↦ D.monotone_lo 0 ⟨⟩ h
    | 1, _ => fun _ _ h ↦ D.monotone_lo 1 ⟨⟩ h
    | 2, _ => fun _ _ _ ↦ le_rfl
  monotone_hi
    | 0, _ => fun _ _ h ↦ D.monotone_hi 0 ⟨⟩ h
    | 1, _ => fun _ _ h ↦ D.monotone_hi 1 ⟨⟩ h
    | 2, _ => fun _ _ _ ↦ le_rfl

/-- The smooth time of straight moves, in the interval. -/
def moveTime (x : ℝ) : I :=
  ⟨Real.smoothTransition x, Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

/-- **Intervals of the plane moving straight**, the last one near zero. -/
def planeSolid (D₀ D₁ : MovingGrid PUnit fun r ↦ (k r).len) :
    SolidGrid ℝ ((appendZeroFunctor 2 1).obj k) :=
  (planeConst D₀).mix (planeConst D₁) Real.smoothTransition Real.smoothTransition.contDiff
    fun x ↦ ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩

/-- The straight move of intervals of the plane over the interval. -/
abbrev planeMove (D₀ D₁ : MovingGrid PUnit fun r ↦ (k r).len) :
    MovingGrid I fun r ↦ (k r).len :=
  (D₀.mix D₁).comap ⟨fun t ↦ (⟨⟩, t), by fun_prop⟩

/-- Selected intervals of the plane. -/
theorem planeSolid_reindex (D₀ D₁ : MovingGrid PUnit fun r ↦ (k r).len) (θ : k' ⟶ k) :
    (planeSolid D₀ D₁).reindex ((appendZeroFunctor 2 1).map θ) =
      planeSolid (D₀.reindex fun r ↦ (θ r).toOrderHom) (D₁.reindex fun r ↦ (θ r).toOrderHom) := by
  simp only [planeSolid, planeConst, SolidGrid.mix, SolidGrid.reindex, SolidGrid.mk.injEq]
  refine ⟨?_, ?_⟩ <;> funext r y x <;> fin_cases r <;> rfl

variable {ε : ℝ} {g : ℝ × ℝ → ℝ} {D₀ D₁ : MovingGrid PUnit fun r ↦ (k r).len}

/-- The signed height over a moving graph. -/
abbrev movingHeight (ε : ℝ) (g : ℝ × ℝ → ℝ) : (Fin 2 → ℝ) × ℝ → ℝ :=
  planeHeight ε fun x ↦ g (x.1, Real.smoothTransition x.2)

/-- The second coordinate moves every value. -/
theorem fderiv_movingHeight (hg : ContDiff ℝ ∞ g) (z : Fin 2 → ℝ) (x : ℝ) (w : Fin 2 → ℝ) :
    fderiv ℝ (movingHeight ε g) (z, x) (w, 0) =
      ε * (w 1 - deriv (fun X ↦ g (X, Real.smoothTransition x)) (z 0) * w 0) := by
  let π : Fin 2 → (Fin 2 → ℝ) × ℝ →L[ℝ] ℝ := fun r ↦
    (ContinuousLinearMap.proj r).comp (ContinuousLinearMap.fst ℝ _ _)
  have hs : HasFDerivAt (fun y : ℝ × ℝ ↦ g (y.1, Real.smoothTransition y.2)) _ (z 0, x) :=
    ((hg.comp (contDiff_fst.prodMk
      (Real.smoothTransition.contDiff.comp contDiff_snd))).differentiable (by simp) _).hasFDerivAt
  have h₁ : HasFDerivAt (fun y : (Fin 2 → ℝ) × ℝ ↦ g (y.1 0, Real.smoothTransition y.2)) _ (z, x) :=
    HasFDerivAt.comp (g := fun y : ℝ × ℝ ↦ g (y.1, Real.smoothTransition y.2)) (z, x) hs
      ((π 0).hasFDerivAt.prodMk hasFDerivAt_snd)
  have h : HasFDerivAt (movingHeight ε g) _ (z, x) := ((π 1).hasFDerivAt.sub h₁).const_mul ε
  have e₁ : HasDerivAt (fun X ↦ (X, x)) _ (z 0) :=
    (hasDerivAt_id (z 0)).prodMk (hasDerivAt_const (z 0) x)
  have e : HasDerivAt (fun X ↦ g (X, Real.smoothTransition x)) _ (z 0) :=
    HasFDerivAt.comp_hasDerivAt (l := fun y : ℝ × ℝ ↦ g (y.1, Real.smoothTransition y.2)) (z 0)
      hs e₁
  rw [h.fderiv, e.deriv]
  simp [π]
  left
  rw [mul_comm, ← smul_eq_mul, ← map_smul]
  simp

variable (hg : ContDiff ℝ ∞ g) (hε : |ε| = 1)
  (h : IsTransverse (planeMove D₀ D₁) fun x ↦ g (x.1, (x.2 : ℝ)))

include hg hε h in
/-- **Transverse graphs give models.** -/
theorem isSolidModel_planeHeight : IsSolidModel (planeSolid D₀ D₁) (movingHeight ε g) := by
  have hbox : ∀ x, ∀ z ∈ (planeSolid D₀ D₁).box x, z ∈ (planeMove D₀ D₁).span (moveTime x) :=
    fun x z hz ↦ Fin.forall_fin_two.2 ⟨hz 0, hz 1⟩
  have hlast : ∀ x, (planeSolid D₀ D₁).lo 2 0 x = -(1 / 100) ∧
      (planeSolid D₀ D₁).hi 2 (Fin.last _) x = 1 / 100 := fun x ↦ by
    simp only [planeSolid, planeConst, planeEnd, SolidGrid.mix]
    constructor <;> ring
  have habs : ∀ x (z : Fin 2 → ℝ), |movingHeight ε g (z, x)| =
      |z 1 - g (z 0, Real.smoothTransition x)| := fun x z ↦ by
    simp only [movingHeight, planeHeight, abs_mul, hε, one_mul]
  have hout : ∀ x (z : Fin 2 → ℝ), 1 / 100 ≤ |z 1 - g (z 0, Real.smoothTransition x)| →
      movingHeight ε g (z, x) ∉ (planeSolid D₀ D₁).span 2 x := fun x z hz hI ↦ by
    have := abs_lt.2 (show -(1 / 100) < movingHeight ε g (z, x) ∧ movingHeight ε g (z, x) < 1 / 100
      from ⟨(hlast x).1 ▸ hI.1, (hlast x).2 ▸ hI.2⟩)
    rw [habs] at this
    linarith
  have hε0 : ε ≠ 0 := fun e ↦ by simp [e] at hε
  exact
    { smooth := by
        unfold movingHeight planeHeight
        have : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
        fun_prop
      bound := fun x z hz ↦
        (habs x z).trans_le ((h.bound (moveTime x) z (hbox x z hz)).trans (by norm_num))
      window := fun x ↦ ⟨(hlast x).1.ge.trans' (by norm_num), (hlast x).2.le.trans (by norm_num)⟩
      first_plane := fun y x z hz hy ↦ hout x z (h.first y (moveTime x) z (hbox x z hz) hy)
      second_plane := fun y x z hz hy hd ↦ hout x z
        (h.second y (moveTime x) z (hbox x z hz) hy (by
          rw [fderiv_movingHeight hg] at hd
          simpa [hε0, moveTime] using hd))
      critical := fun y x z _ hd ↦ absurd (hd 1) (by simp [fderiv_movingHeight hg, hε0]) }

include hg hε in
/-- Transverse graphs over the faces of a set give allowed models on them. -/
theorem isShapeModel_plane {τ : ModelTheory Z} (hτ : τ.AllowsRegular) {s : Faces k}
    (hs : ∀ {J : (Fin 2 → SimplexCategory)ᵒᵖ} (f : op k ⟶ J), labelledFace f ∈ s →
      IsTransverse ((planeMove D₀ D₁).reindex fun r ↦ (f.unop r).toOrderHom)
        fun x ↦ g (x.1, (x.2 : ℝ))) :
    IsShapeModel τ (appendZeroFunctor 2 1) s (planeSolid D₀ D₁) (movingHeight ε g) := by
  intro J f hf
  rw [planeSolid_reindex]
  have hm := isSolidModel_planeHeight (D₀ := D₀.reindex fun r ↦ (f.unop r).toOrderHom)
    (D₁ := D₁.reindex fun r ↦ (f.unop r).toOrderHom) hg hε (hs f hf)
  have hε0 : ε ≠ 0 := fun e ↦ by simp [e] at hε
  exact ⟨hm, hτ hm fun x z _ _ ↦ ⟨1, by simp [fderiv_movingHeight hg, hε0]⟩⟩

end TangleGeneral.Values

end
