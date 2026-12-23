import Canon.TangleGeneral.Higher.Proofs.Birth.CoordinateZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.GraphZoom
import Canon.TangleGeneral.Higher.Proofs.Birth.NormaliseReach

/-!
# Zooms with scaled weights

A zoom by sizes whose products with positive factors are equal at the horizontal coordinates keeps
the forms of births when the covectors and the product follow the sizes and the weights the
factors: the recorded vectors are then multiplied by one number.  The last size is free of the
factors, so natural normalising numbers and natural factors give zooms of chosen graphs, the sizes
those of the normalisation over the horizontal factors, which start at the identity and keep the
critical values of normalised profiles.

## Main definitions

* `TangleGeneral.Higher.horizontalFactor`: factors with one at the last time.
* `TangleGeneral.Higher.zoomFollow`: **the map of the values.**
* `TangleGeneral.Higher.NormalNumbers.weightedZoom`: **the zoom of chosen graphs.**

## Main results

* `TangleGeneral.Higher.hasAxisDataAt_zoomFollow`: **the data at a point of the axis.**
* `TangleGeneral.Higher.hasBirthFormNear_zoomFollow`: **the forms are kept.**
* `TangleGeneral.Higher.NormalNumbers.weightedZoom_zero`, `follow_weightedZoom_zero`: the start.
-/

open CategoryTheory Opposite Set Matrix HigherBord HigherTangle
open CobordismGeneral.Generation (Coord)
open TangleGeneral.Generation (vertexRamp vertexRamp_zero vertexRamp_comp AmbientMove)
open TangleGeneral.Labels (LabelledSimplex pathStart Labelled)
open TangleGeneral.Continuous
open scoped ContDiff

attribute [local instance] RealGrassmannian.topology

noncomputable section

-- The forms are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l j : ℕ} {p : Fin (n + 1)} {ι : Type*}
  {g : ι → Matrix (Fin (k + n)) (Fin (k + n)) ℝ} {X : Type} [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {K : Fin (k + (n + 1)) → ℕ}
  {b a c : (Fin (l + 1) → ℝ) → Fin (k + (n + 1)) → ℝ}
  (hb : ContDiff ℝ ∞ b) (ha : ContDiff ℝ ∞ a) (hpos : ∀ w i, 0 < a w i)
  (hc : ContDiff ℝ ∞ c) (hcpos : ∀ w i, 0 < c w i)

/-- The factors at the horizontal coordinates and one at the last time. -/
def horizontalFactor (c : Fin (k + (n + 1)) → ℝ) : Fin (k + (n + 1)) → ℝ :=
  Fin.snoc (fun r : Fin (k + n) ↦ c r.castSucc) 1

/-- At a horizontal coordinate it is the factor. -/
@[simp]
theorem horizontalFactor_castSucc (c : Fin (k + (n + 1)) → ℝ) (r : Fin (k + n)) :
    horizontalFactor c r.castSucc = c r.castSucc :=
  Fin.snoc_castSucc _ _ _

/-- At the last time it is one. -/
@[simp]
theorem horizontalFactor_last (c : Fin (k + (n + 1)) → ℝ) :
    horizontalFactor c (Fin.last (k + n)) = 1 :=
  Fin.snoc_last _ _

/-- **The values following a zoom**: the covectors and the product carried by the inverse sizes,
the weights changed by the factors. -/
def zoomFollow : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n,
    Mark k n) :=
  let A := scaleValue (c := fun w i ↦ (a w i)⁻¹)
    (contDiff_pi.2 fun i ↦ (contDiff_pi.1 ha i).inv fun w ↦ (hpos w i).ne')
    fun w i ↦ inv_pos.2 (hpos w i)
  let B := scaleValue hc hcpos
  ⟨fun q ↦ ((A q).1, (A q).2.1, (B q).2.2),
    A.continuous.fst.prodMk (A.continuous.snd.fst.prodMk B.continuous.snd.snd)⟩

/-- With sizes and factors one the values stay. -/
theorem zoomFollow_eq_self
    (q : (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))) × ExtSimplex l) × Mark k n)
    (ea : a q.1.2.1 = 1) (ec : c q.1.2.1 = 1) : zoomFollow ha hpos hc hcpos q = q.2 := by
  have e : q.2.scale (1 : Fin (k + (n + 1)) → ℝ) = q.2 :=
    (filtrationCondition k n 0).scale_one q.2
  show ((q.2.scale fun i ↦ (a q.1.2.1 i)⁻¹).1, (q.2.scale fun i ↦ (a q.1.2.1 i)⁻¹).2.1,
    (q.2.scale (c q.1.2.1)).2.2) = q.2
  simp only [ea, ec, Pi.one_apply, inv_one, show (fun _ : Fin (k + (n + 1)) ↦ (1 : ℝ)) = 1 from rfl,
    e]

variable
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π (Mark k n))) K l)
  {s : ExtSimplex l} {dom : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {φ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {F : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sh : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}
  (h : IsBirthChart (l := 0) p (memberOverPoint ρ.M s) dom φ F sh) {r : ℝ}
  (hr : ∀ i : Fin (k + n), a s.1 i.castSucc * c s.1 i.castSucc = r)
include h hr

/-- **The data at a point of the axis of the zoomed chart** for a mark following the zoom. -/
theorem hasAxisDataAt_zoomFollow (hn : 1 ≤ n) {x₀ Y : ℝ}
    (hY : zoomCoords p x₀ (zoomRatio p (a s.1))
      (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) ∈ dom)
    (x : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))) {μ : Mark k n}
    (hdata : HasAxisDataAt p (IsPairClass g j) μ
      (sheetVelocity φ (zoomCoords p x₀ (zoomRatio p (a s.1))
        (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1)))
      (fun u ↦ F (u, (ExtSimplex.vertex 0 : ExtSimplex 0).1))
      (x₀ + zoomRatio p (a s.1) p * Y)) :
    let o := (ExtSimplex.vertex 0 : ExtSimplex 0).1
    HasAxisDataAt p (IsPairClass g j) (zoomFollow ha hpos hc hcpos ((x, s), μ))
      (sheetVelocity (fun q ↦ (zoomMove hb ha hpos).invTimesAt s
        (φ (zoomCoords p x₀ (zoomRatio p (a s.1)) q))) (Pi.single p Y, o))
      (fun u ↦ zoomHeight p x₀ (b s.1 (Fin.last (k + n))) (a s.1 (Fin.last (k + n)))
        (zoomRatio p (a s.1)) F (u, o)) Y := by
  have hinv : ∀ i, 0 < (a s.1 i)⁻¹ := fun i ↦ inv_pos.2 (hpos _ i)
  have hD : IsUnit (diagonal fun i ↦ (a s.1 i)⁻¹) :=
    Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun i ↦ isUnit_iff_ne_zero.2 (hinv i).ne')
  have hr0 : 0 < r := by
    rw [← hr ⟨0, by omega⟩]
    exact mul_pos (hpos _ _) (hcpos _ _)
  refine hasAxisDataAt_zoomed hb ha hpos ρ h hY hdata hD
    (fun z ↦ funext fun i ↦ by rw [mulVec_diagonal, div_eq_inv_mul])
    (scale_eq_pushMatrix hinv rfl μ).1 (scale_eq_pushMatrix hinv rfl μ).2 (inv_pos.2 hr0)
    fun i ↦ ?_
  show Real.exp ((μ.2.2 i.castSucc - 2 * Real.log (c s.1 i.castSucc)) / 2) / _ = _
  rw [sub_div, Real.exp_sub, show 2 * Real.log (c s.1 i.castSucc) / 2 =
    Real.log (c s.1 i.castSucc) by ring, Real.exp_log (hcpos _ _), div_div, mul_comm (c _ _),
    hr i, div_eq_inv_mul]

/-- **The member zoomed with such values has the form of a birth near the centred box.** -/
theorem hasBirthFormNear_zoomFollow (hn : 1 ≤ n)
    (hπ : ∀ x, (π x).toSubmodule = basePlane 0 k (n + 1))
    (hdata : HasMemberAxisData p (IsPairClass g j) (simplexMembers ρ s) dom φ F) :
    HasBirthFormNear p (IsPairClass g j)
      (simplexMembers (zoomValued hb ha hpos (zoomFollow ha hpos hc hcpos) ρ) s) := by
  refine hasBirthFormNear_of_memberChart hπ
    (isBirthChart_zoomLabelled (x₀ := b s.1 (axisDir k n)) _ _ _ ρ h
      (fun i hi ↦ congrArg (b s.1) (Fin.ext (by simp [axisDir]; omega))) _)
    fun Y hY z hz ↦ ?_
  obtain ⟨z₀, hz₀, hval⟩ := (zoomMove hb ha hpos).exists_value_moveLabelled ρ _ _ _ _ hz
  simp only [AmbientMove.timesAt_invTimesAt] at hz₀
  rw [hval]
  refine hasAxisDataAt_zoomFollow hb ha hpos hc hcpos ρ h hr hn hY.1 _ ?_
  have hT : zoomCoords p (b s.1 (axisDir k n)) (zoomRatio p (a s.1))
      (Pi.single p Y, (ExtSimplex.vertex 0 : ExtSimplex 0).1) =
      (Pi.single p (b s.1 (axisDir k n) + zoomRatio p (a s.1) p * Y),
        (ExtSimplex.vertex 0 : ExtSimplex 0).1) :=
    Prod.ext (single_add_mul_single _ _ _ Y) rfl
  rw [hT] at hz₀ ⊢
  exact hdata _ (hT ▸ hY.1) z₀ hz₀

end TangleGeneral.Higher

namespace TangleGeneral.Higher.NormalNumbers

variable {k n : ℕ} {X : Type} [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ}
  {Z : ((Labelled (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π (Mark k n)))).obj d).Subcomplex}
  {S : SimplexData (Z : SSet)} (N : NormalNumbers S) (K : CoordinateFactors k n S)
  {r : Fin (k + n)} (C : GraphChoice S r)
  (base : ∀ {L}, S.Data L → (Fin (L.unop.len + 1) → ℝ) → Fin (k + (n + 1)) → ℝ)
  (hbase : ∀ {L} (D : S.Data L), ContDiff ℝ ∞ (base D))
  (hpoint : ∀ {L} (D : S.Data L) (s : ExtSimplex L.unop.len),
    C.point D s = euclidVectorL (k + (n + 1)) (base D s.1))
  {L : SimplexCategoryᵒᵖ} (w : Fin (L.unop.len + 1) → ℝ) (D : S.Data L)

/-- The sizes of the zoom: the normalising ones over the horizontal factors. -/
def weightedSize (u : Fin (L.unop.len + 1) → ℝ) (i : Fin (k + (n + 1))) : ℝ :=
  normalSize k n (N.rampRadius w D) u i / horizontalFactor (K.rampFactor w D u) i

/-- They are positive. -/
theorem weightedSize_pos (u : Fin (L.unop.len + 1) → ℝ) (i : Fin (k + (n + 1))) :
    0 < N.weightedSize K w D u i := by
  refine div_pos (normalSize_pos (N.rampRadius_pos w D) u i) ?_
  cases i using Fin.lastCases <;> simp [K.rampFactor_pos w D]

/-- They are smooth. -/
theorem contDiff_weightedSize : ContDiff ℝ ∞ (N.weightedSize K w D) :=
  contDiff_pi.2 fun i ↦ by
    have h := contDiff_pi.1 (contDiff_normalSize (N.contDiff_rampRadius w D)) i
    cases i using Fin.lastCases with
    | last => simpa [weightedSize] using h
    | cast r =>
      simp only [weightedSize, horizontalFactor_castSucc]
      exact h.div (contDiff_pi.1 (K.contDiff_rampFactor w D) r.castSucc)
        fun u ↦ (K.rampFactor_pos w D u r.castSucc).ne'

/-- **The normalising zoom with scaled weights** of chosen graphs. -/
def weightedZoom : GraphZoom C where
  shift w D := N.shift w D
  size w D := N.weightedSize K w D
  base := base
  follow w D := zoomFollow (N.contDiff_weightedSize K w D) (N.weightedSize_pos K w D)
    (K.contDiff_rampFactor w D) (K.rampFactor_pos w D)
  contDiff_shift w D := N.contDiff_shift w D
  contDiff_size w D := N.contDiff_weightedSize K w D
  size_pos w D := N.weightedSize_pos K w D
  contDiff_base := hbase
  point_eq := hpoint
  congr := fun {L} w {D D'} h ↦ by
    have e := N.numbers_congr w h
    have eK : ∀ s : ExtSimplex L.unop.len, K.rampFactor w D s.1 = K.rampFactor w D' s.1 :=
      fun s ↦ funext fun i ↦ congrArg (fun a ↦ 1 + vertexRamp w s.1 * (a i - 1)) (K.congr h s)
    have es : ∀ s : ExtSimplex L.unop.len,
        N.weightedSize K w D s.1 = N.weightedSize K w D' s.1 := fun s ↦
      funext fun i ↦ congrArg₂ (· / ·) (congrFun (e s).2 i)
        (congrFun (congrArg horizontalFactor (eK s)) i)
    refine ⟨ContinuousMap.ext fun q ↦ ?_, fun s ↦ ⟨(e s).1, es s⟩⟩
    show ((q.2.scale _).1, (q.2.scale _).2.1, (q.2.scale _).2.2) = _
    simp only [es q.1.2, eK q.1.2]
    rfl
  natural := fun {L L'} f w D ↦ by
    have e := N.numbers_natural f w D
    have eK : ∀ s : ExtSimplex L'.unop.len,
        K.rampFactor (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
          K.rampFactor w D (ExtSimplex.map f.unop.toOrderHom s).1 := fun s ↦ funext fun i ↦
      congrArg₂ (fun t a ↦ 1 + t * (a i - 1)) (vertexRamp_comp w _ s.1) (K.natural f D s)
    have es : ∀ s : ExtSimplex L'.unop.len,
        N.weightedSize K (w ∘ f.unop.toOrderHom) (S.comap f D) s.1 =
          N.weightedSize K w D (ExtSimplex.map f.unop.toOrderHom s).1 := fun s ↦
      funext fun i ↦ congrArg₂ (· / ·) (congrFun (e s).2 i)
        (congrFun (congrArg horizontalFactor (eK s)) i)
    refine ⟨fun q ↦ ?_, fun s ↦ ⟨(e s).1, es s⟩⟩
    show ((q.2.scale _).1, (q.2.scale _).2.1, (q.2.scale _).2.2) = _
    simp only [es q.1.2, eK q.1.2]
    rfl

/-- **It starts at the identity.** -/
theorem weightedZoom_zero (s : ExtSimplex L.unop.len) :
    (N.weightedZoom K C base hbase hpoint).shift (fun _ ↦ 0) D s.1 = 0 ∧
      (N.weightedZoom K C base hbase hpoint).size (fun _ ↦ 0) D s.1 = 1 :=
  ⟨(N.numbers_zero D s).1, funext fun i ↦ by
    show normalSize k n _ s.1 i / _ = 1
    rw [show normalSize k n (N.rampRadius (fun _ ↦ 0) D) s.1 = 1 from
      (N.numbers_zero D s).2]
    cases i using Fin.lastCases <;> simp [CoordinateFactors.rampFactor, vertexRamp_zero]⟩

/-- So its values stay there. -/
theorem follow_weightedZoom_zero (q) :
    (N.weightedZoom K C base hbase hpoint).follow (fun _ ↦ 0) D q = q.2 :=
  zoomFollow_eq_self (N.contDiff_weightedSize K (fun _ ↦ 0) D)
    (N.weightedSize_pos K (fun _ ↦ 0) D) (K.contDiff_rampFactor (fun _ ↦ 0) D)
    (K.rampFactor_pos (fun _ ↦ 0) D) q (N.weightedZoom_zero K C base hbase hpoint D q.1.2).2
    (funext fun i ↦ by simp [CoordinateFactors.rampFactor, vertexRamp_zero])

end TangleGeneral.Higher.NormalNumbers

end
