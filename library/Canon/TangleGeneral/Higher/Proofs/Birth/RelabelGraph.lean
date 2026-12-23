import Canon.TangleGeneral.Higher.Proofs.Birth.PlaneGraphLabel
import Canon.TangleGeneral.Higher.Proofs.Birth.RelabelPath

/-!
# Graphs over planes with the labels of models

A graph over planes whose labels follow one source point at each
parameter keeps its points and values while its labels move along the paths of maps of relabelling.
At the share zero they are the labels of the graph.  At the share one the label at a point is the
turn of the source plane onto the horizontal plane, waiting for a share of its time, pushed by the
differential of the height along the plane, as the labels of models are.

## Main definitions

* `TangleGeneral.Higher.planeSlope h P y w`: the differential along a plane, on all vectors.
* `TangleGeneral.Higher.flatTurn r P z`: the turn of a label onto a horizontal plane.
* `TangleGeneral.Higher.relabelLabels`: labels moved along the paths of relabelling.
* `TangleGeneral.Higher.relabelledGraph`: **the graph with the moved labels.**

## Main results

* `TangleGeneral.Higher.relabelledGraph_zero`: it starts at the labelled graph.
* `TangleGeneral.Higher.path_relabelledGraph_one`: **its labels at the share one.**
* `TangleGeneral.Higher.relabelledGraph_spatial`: naturality.
-/

open Set Function HigherBord HigherTangle
open TangleGeneral.Continuous (Plane PlanePath markProj pushPath pushLabel)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open TangleGeneral.Generation (waitTime continuous_waitTime waitTime_zero waitTime_one
  waitTime_of_zero)
open scoped ContDiff InnerProductSpace unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ}

/-- **The differential of a function along a plane**, on all vectors. -/
def planeSlope (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (y : Fin (k + n) → ℝ)
    (w : Fin (l + 1) → ℝ) : StrongDual ℝ (SheetSpace k n) :=
  ((fderiv ℝ h (y, w)).comp (ContinuousLinearMap.inl ℝ _ _)).comp
    (P.comp ((horizontal k n).comp (boxCoords _)))

/-- It vanishes on the vertical. -/
theorem planeSlope_verticalVector (h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ)
    (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (y : Fin (k + n) → ℝ)
    (w : Fin (l + 1) → ℝ) : planeSlope h P y w (verticalVector k n) = 0 := by
  have h0 : horizontal k n (boxCoords _ (verticalVector k n)) = 0 := by
    funext i
    simp [verticalVector, horizontal, boxCoords, euclidVectorL_inr, lastUnit, Fin.castSucc_ne_last]
  simp [planeSlope, h0]
  exact map_zero _

/-- It sees the function at the parameter alone. -/
theorem planeSlope_congr {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {h' : (Fin (k + n) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} (hh : ContDiff ℝ ∞ h) (hh' : ContDiff ℝ ∞ h')
    {w : Fin (l + 1) → ℝ} {w' : Fin (m + 1) → ℝ} (e : ∀ y, h (y, w) = h' (y, w'))
    (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (y : Fin (k + n) → ℝ) :
    planeSlope h P y w = planeSlope h' P y w' := by
  have e₁ : HasFDerivAt (fun x ↦ h (x, w))
      ((fderiv ℝ h (y, w)).comp (ContinuousLinearMap.inl ℝ _ _)) y :=
    HasFDerivAt.comp (g := h) y ((hh.differentiable (by simp) (y, w)).hasFDerivAt)
      (hasFDerivAt_prodMk_left y w)
  have e₂ : HasFDerivAt (fun x ↦ h' (x, w'))
      ((fderiv ℝ h' (y, w')).comp (ContinuousLinearMap.inl ℝ _ _)) y :=
    HasFDerivAt.comp (g := h') y ((hh'.differentiable (by simp) (y, w')).hasFDerivAt)
      (hasFDerivAt_prodMk_left y w')
  rw [show (fun x ↦ h' (x, w')) = fun x ↦ h (x, w) from funext fun x ↦ (e x).symm] at e₂
  rw [planeSlope, planeSlope, e₁.unique e₂]

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k (n + 1))}
  (r : Fin (k + n))

/-- A label whose path waits. -/
def waitLabel (b : ℝ) (z : PathSpace (markProj π V)) : PathSpace (markProj π V) :=
  ⟨(z.1.1, z.1.2.comp ⟨fun t : I ↦ waitTime b t,
      continuous_waitTime.comp (continuous_const.prodMk continuous_subtype_val)⟩),
    (congrArg z.1.2 (waitTime_one b)).trans z.2⟩

/-- **The turn of a label onto the horizontal plane of an idempotent.** -/
def flatTurn (P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) (z : PathSpace (markProj π V))
    (hf : (pathStart (markProj π V) z).1 (horizontalVector r) ≠ horizontalVector r)
    (hP : planeAxis r P r ≠ 0) : PlanePath k (n + 1) :=
  pushPath ⟨fun t ↦ flatPath r P (pathStart (markProj π V) z) t,
      continuous_const.add ((continuous_const.sub continuous_subtype_val).smul continuous_const)⟩
    (fun t _ ↦ (isShearMap_flatPath hf hP t).eq_zero) z.1.2

variable {r}

/-- **It sees the plane alone.** -/
theorem flatTurn_congr {P P' : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hP₁ : ∀ u, P (P u) = P u) (hP₁' : ∀ u, P' (P' u) = P' u)
    (h : LinearMap.range P.toLinearMap = LinearMap.range P'.toLinearMap)
    {z z' : PathSpace (markProj π V)} (hz : z.1.2 = z'.1.2)
    {hf : (pathStart (markProj π V) z).1 (horizontalVector r) ≠ horizontalVector r}
    {hf' : (pathStart (markProj π V) z').1 (horizontalVector r) ≠ horizontalVector r}
    {hP : planeAxis r P r ≠ 0} {hP' : planeAxis r P' r ≠ 0} :
    flatTurn r P z hf hP = flatTurn r P' z' hf' hP' := by
  obtain ⟨⟨v, γ⟩, hv⟩ := z
  obtain ⟨⟨v', γ'⟩, hv'⟩ := z'
  obtain rfl : γ = γ' := hz
  refine ContinuousMap.ext fun t ↦ pushPlane_congr _
    (fun v _ ↦ (isShearMap_flatPath hf hP t).eq_zero)
    (fun v _ ↦ (isShearMap_flatPath hf' hP' t).eq_zero) fun u _ ↦ ?_
  show flatPath r P (γ 0) t u = flatPath r P' (γ 0) t u
  simp only [flatPath, axisProjection, planeAxis_congr r hP₁ hP₁' h]

/-- The plane of a source moves the coordinate left free. -/
theorem IsSourcePlane.planeAxis_ne {P₀ : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {Q : Plane k (n + 1)} (hQ : IsSourcePlane P₀ r Q) (hidem : ∀ u, P₀ (P₀ u) = P₀ u) :
    planeAxis r P₀ r ≠ 0 :=
  let ⟨_, hu, hur⟩ := hQ.axis_mem
  (planeAxis_pos r hidem hu hur).ne'

/-- **At the start the paths of relabelling take the tangent vectors of a source to those over its
plane.** -/
theorem apply_relabelPath_zero {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {P₀ : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} {y₀ : Fin (k + n) → ℝ} {w : Fin (l + 1) → ℝ}
    {Q G : Plane k (n + 1)} (hG : ∀ t : SheetSpace k n, G.1 t = 0 ↔ ∃ u, P₀ u = u ∧
      euclidVectorL (k + (n + 1)) (graphVector h y₀ w u) = t)
    (hQ : IsSourcePlane P₀ r Q)
    (hs : IsShearable (verticalVector k n) (horizontalVector r) Q G)
    (hidem : ∀ u, P₀ (P₀ u) = P₀ u) {b : ℝ} (hb : 0 ≤ b) (a : ℝ) {y : SheetSpace k n}
    (hy : Q.1 y = 0) : G.1 (relabelPath r P₀ Q G (planeSlope h P₀ y₀ w) a b 0 y) = 0 := by
  obtain ⟨hz₀, hz₁⟩ := flatPath_zero_apply hQ.apply_vertical hQ.axis_ne hQ.over hidem hy
  have h₂ : G.1 (flatPath r P₀ Q 0 y + planeSlope h P₀ y₀ w (flatPath r P₀ Q 0 y) •
      verticalVector k n) = 0 := by
    refine (hG _).2 ⟨_, hz₁, ?_⟩
    set z := flatPath r P₀ Q 0 y
    have hsum : euclidVectorL (k + (n + 1)) (horizontalIncl k n (horizontal k n (boxCoords _ z))) =
        z := by
      refine (congrArg _ (funext fun i ↦ ?_)).trans (euclidVectorL_boxCoords z)
      induction i using Fin.lastCases with
      | last =>
        rw [real_inner_comm, inner_verticalVector] at hz₀
        simp [horizontalIncl, boxCoords, hz₀]
      | cast i => simp [horizontalIncl, horizontal, boxCoords]
    rw [graphVector]
    simp only [add_apply, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.comp_apply,
      map_add, map_smul, hsum]
    simp [planeSlope, hz₁, verticalVector]
  have h₁ : G.1 (shearPath (verticalVector k n) (horizontalVector r) Q G 0 y) = 0 := by
    rw [← mem_orthogonal_toSubmodule_iff,
      ← hs.pushPlane_eq norm_verticalVector (inner_verticalVector_horizontalVector r),
      toSubmodule_pushPlane, Submodule.orthogonal_orthogonal]
    exact Submodule.mem_map_of_mem ((mem_orthogonal_toSubmodule_iff Q).2 hy)
  simp only [relabelPath, waitTime_zero hb, Set.Icc.coe_zero, sub_zero, one_smul,
    add_apply, smul_apply, ContinuousLinearMap.comp_apply, one_apply_eq_self,
    ContinuousLinearMap.smulRight_apply, map_add, map_smul, h₁, smul_zero, zero_add]
  rw [← map_smul G.1, ← map_add, h₂, smul_zero]

/-- **The turn starts at the complement of the orthogonal projection onto the horizontal plane**,
when the source lies over the plane. -/
theorem flatTurn_zero {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    (hidem : ∀ u, P (P u) = P u) (hrank : Module.finrank ℝ (LinearMap.range P.toLinearMap) = n + 1)
    {z : PathSpace (markProj π V)} (hz : IsSourcePlane P r (pathStart (markProj π V) z)) :
    (flatTurn r P z hz.axis_ne (hz.planeAxis_ne hidem) 0).1 =
      1 - rangeStarProjection (flatProjection P) := by
  set Q := pathStart (markProj π V) z
  set L := flatPath r P Q 0
  set F := flatProjection (k := k) (n := n) P
  have hF : IsIdempotentElem F := isIdempotentElem_flatProjection hidem
  have hinj : Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun v ↦
    (isShearMap_flatPath hz.axis_ne (hz.planeAxis_ne hidem) 0).eq_zero
  have hle : Q.toSubmoduleᗮ.map L.toLinearMap ≤ LinearMap.range F.toLinearMap := by
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨hz₀, hz₁⟩ := flatPath_zero_apply hz.apply_vertical hz.axis_ne hz.over hidem
      ((mem_orthogonal_toSubmodule_iff Q).1 hy)
    refine ⟨L y, ?_⟩
    show F (L y) = L y
    simp only [F, flatProjection, ContinuousLinearMap.comp_apply]
    rw [hz₁]
    refine (congrArg _ (funext fun i ↦ ?_)).trans (euclidVectorL_boxCoords (L y))
    induction i using Fin.lastCases with
    | last =>
      rw [real_inner_comm, inner_verticalVector] at hz₀
      simp [horizontalIncl, boxCoords, L, hz₀]
    | cast i => simp [horizontalIncl, horizontal, boxCoords, L]
  have hrange : Q.toSubmoduleᗮ.map L.toLinearMap = LinearMap.range F.toLinearMap := by
    refine Submodule.eq_of_le_of_finrank_le hle ?_
    have hQ : Module.finrank ℝ Q.toSubmodule = 0 + k := Q.2.2
    have h₁ := Q.toSubmodule.finrank_add_finrank_orthogonal
    rw [hQ, finrank_euclideanSpace, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h₁
    rw [← (Submodule.equivMapOfInjective _ hinj Q.toSubmoduleᗮ).finrank_eq]
    refine le_trans ?_ (by omega : n + 1 ≤ Module.finrank ℝ Q.toSubmoduleᗮ)
    refine ((Submodule.finrank_mono ?_).trans (Submodule.finrank_map_le
      ((euclidVectorL (k + (n + 1))).comp (horizontalIncl k n)).toLinearMap _)).trans hrank.le
    rintro _ ⟨y, rfl⟩
    exact ⟨_, LinearMap.mem_range_self P.toLinearMap _, rfl⟩
  rw [rangeStarProjection_eq_starProjection hF, ← Submodule.starProjection_orthogonal',
    ContinuousLinearMap.IsStarProjection.ext_iff (flatTurn r P z _ _ 0).2.1
      isStarProjection_starProjection, Submodule.range_starProjection]
  show (flatTurn r P z _ _ 0).toSubmodule = _
  rw [← hrange]
  exact toSubmodule_pushPlane Q fun v _ ↦
    (isShearMap_flatPath hz.axis_ne (hz.planeAxis_ne hidem) 0).eq_zero

/-- It ends where the path of the source does. -/
theorem flatTurn_one {P : (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)} {z : PathSpace (markProj π V)}
    {hf : (pathStart (markProj π V) z).1 (horizontalVector r) ≠ horizontalVector r}
    {hP : planeAxis r P r ≠ 0} : flatTurn r P z hf hP 1 = markProj π V z.1.1 :=
  (Continuous.pushPath_end (flatPath_one ..) _).trans z.2

section Labels

variable {Y : Type*} [TopologicalSpace Y] (z : C(Y, PathSpace (markProj π V)))
  (A : C(Y, (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))) (hA₁ : ∀ y u, A y (A y u) = A y u)
  (hA : ∀ y, planeAxis r (A y) r ≠ 0)
  (G : C(Y, Plane k (n + 1)))
  (hG : ∀ y, IsShearable (verticalVector k n) (horizontalVector r)
    (pathStart (markProj π V) (z y)) (G y))
  (ℓ : C(Y, StrongDual ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))))
  (hℓ : ∀ y, ℓ y (verticalVector k n) = 0) (a b : C(Y, ℝ))

include hG hA₁ hA in
/-- The maps move continuously with the points and times. -/
theorem continuous_labelRelabelPath :
    Continuous fun x : Y × I ↦
      relabelPath r (A x.1) (pathStart (markProj π V) (z x.1)) (G x.1) (ℓ x.1)
      (a x.1) (b x.1) x.2 :=
  continuous_relabelPath (A := fun y ↦ A y) (p := fun y ↦ pathStart (markProj π V) (z y))
    (q := fun y ↦ G y)
    (ℓ := fun y ↦ ℓ y) (a := fun y ↦ a y) (b := fun y ↦ b y)
    ((pathStart (markProj π V)).continuous.comp z.continuous) G.continuous hG A.continuous hA₁ hA
    ℓ.continuous
    a.continuous b.continuous

/-- The paths of maps at the points. -/
def relabelMaps : C(Y, C(I, SheetSpace k n →L[ℝ] SheetSpace k n)) :=
  ContinuousMap.curry ⟨fun x : Y × I ↦
    relabelPath r (A x.1) (pathStart (markProj π V) (z x.1)) (G x.1)
    (ℓ x.1) (a x.1) (b x.1) x.2, continuous_labelRelabelPath z A hA₁ hA G hG ℓ a b⟩

include hℓ in
/-- They are injective. -/
theorem relabelMaps_eq_zero (y : Y) (t : I) (v : SheetSpace k n)
    (hv : relabelMaps z A hA₁ hA G hG ℓ a b y t v = 0) :
    v = 0 :=
  (isShearMap_relabelPath (hG y) (hA y) (hℓ y) _ _ t).eq_zero hv

/-- **The labels moved along the paths of relabelling**, after waiting. -/
def relabelLabels : C(Y, PathSpace (markProj π V)) :=
  ⟨fun y ↦ pushLabel (relabelMaps z A hA₁ hA G hG ℓ a b y)
    (relabelMaps_eq_zero z A hA₁ hA G hG ℓ hℓ a b y)
      (relabelPath_one ..) (waitLabel (b y) (z y)),
    Continuous.continuous_pushLabel (B := relabelMaps z A hA₁ hA G hG ℓ a b)
      (z := fun y ↦ waitLabel (b y) (z y))
      (Continuous.subtype_mk
        ((continuous_fst.comp (continuous_subtype_val.comp z.continuous)).prodMk
        (ContinuousMap.continuous_of_continuous_uncurry
          (fun y : Y ↦ (waitLabel (b y) (z y)).1.2) (continuous_eval.comp
          (((continuous_snd.comp (continuous_subtype_val.comp z.continuous)).comp
            continuous_fst).prodMk (continuous_waitTime.comp
              ((b.continuous.comp continuous_fst).prodMk
                (continuous_subtype_val.comp continuous_snd))))))) _)
      (continuous_eval.comp (((relabelMaps z A hA₁ hA G hG ℓ a b).continuous.comp
        continuous_fst).prodMk
        continuous_snd))
      (relabelMaps_eq_zero z A hA₁ hA G hG ℓ hℓ a b) fun _ ↦ relabelPath_one ..⟩

/-- They start at the planes where the maps take the tangent vectors to theirs. -/
theorem toSubmodule_relabelLabels {y : Y} (hb : 0 ≤ b y)
    (h : ∀ v, (pathStart (markProj π V) (z y)).1 v = 0 →
      (G y).1
        (relabelPath r (A y) (pathStart (markProj π V) (z y)) (G y) (ℓ y) (a y) (b y) 0 v) = 0) :
    (pathStart (markProj π V) (relabelLabels z A hA₁ hA G hG ℓ hℓ a b y)).toSubmodule =
      (G y).toSubmodule := by
  refine toSubmodule_pushPlane_eq
    (relabelMaps_eq_zero z A hA₁ hA G hG ℓ hℓ a b y 0) fun v hv ↦ h v ?_
  rw [show pathStart (markProj π V) (z y) =
    pathStart (markProj π V) (waitLabel (b y) (z y)) from
      (congrArg (z y).1.2 (waitTime_zero hb)).symm]
  exact hv

/-- At the shares zero they are pushed by the shears. -/
theorem relabelLabels_zero {y : Y} (ha : a y = 0) (hb : b y = 0) :
    relabelLabels z A hA₁ hA G hG ℓ hℓ a b y =
      pushLabel (shearPath (verticalVector k n) (horizontalVector r)
          (pathStart (markProj π V) (z y)) (G y))
        ((hG y).eq_zero norm_verticalVector (inner_verticalVector_horizontalVector r))
        (shearPath_one ..) (z y) := by
  refine Subtype.ext (Prod.ext (by simp only [relabelLabels, pushLabel, waitLabel,
    ContinuousMap.coe_mk]) (ContinuousMap.ext fun t ↦ ?_))
  have eA : relabelPath r (A y) (pathStart (markProj π V) (z y)) (G y) (ℓ y) (a y) (b y) t =
      shearPath (verticalVector k n) (horizontalVector r) (pathStart (markProj π V) (z y)) (G y) t
      := by
    rw [ha, hb, relabelPath_zero]
  have et : waitTime (b y) t = t := by rw [hb, waitTime_of_zero]
  have key : ∀ {L L' : SheetSpace k n →L[ℝ] SheetSpace k n} {P P' : Plane k (n + 1)}
      (hL : ∀ v, P.1 v = 0 → L v = 0 → v = 0) (hL' : ∀ v, P'.1 v = 0 → L' v = 0 → v = 0),
      L = L' → P = P' → pushPlane L P hL = pushPlane L' P' hL' := by
    rintro _ _ _ _ _ _ rfl rfl
    rfl
  exact key (fun v _ ↦ relabelMaps_eq_zero z A hA₁ hA G hG ℓ hℓ a b y t v)
    (fun v _ ↦ (hG y).eq_zero norm_verticalVector (inner_verticalVector_horizontalVector r) t v)
    eA (congrArg (z y).1.2 et)

/-- At the share one the paths are the waiting turns, pushed by the shifts. -/
theorem path_relabelLabels_one {y : Y} (ha : a y = 1) (t : I) :
    (relabelLabels z A hA₁ hA G hG ℓ hℓ a b y).1.2 t =
      pushPlane (1 + ((1 - (t : ℝ)) • ℓ y).smulRight (verticalVector k n))
        (flatTurn r (A y) (z y) (hG y).axis_source (hA y) (waitTime (b y) t))
        fun v _ hv ↦ (isShearMap_one_add_smulRight
          ((real_inner_comm _ _).trans (inner_verticalVector_horizontalVector r))
          (by simp [hℓ y])).eq_zero hv := by
  have hsh : ∀ v, (1 + ((1 - (t : ℝ)) • ℓ y).smulRight (verticalVector k n)) v = 0 → v = 0 :=
    fun v hv ↦ (isShearMap_one_add_smulRight (f := horizontalVector r)
      ((real_inner_comm _ _).trans (inner_verticalVector_horizontalVector r))
      (by simp [hℓ y])).eq_zero hv
  refine Eq.trans ?_ (pushPlane_pushPlane _ (fun v _ ↦
    (isShearMap_flatPath (hG y).axis_source (hA y) _).eq_zero)
    ((injective_iff_map_eq_zero _).2 hsh) fun v _ hv ↦
      (isShearMap_flatPath (hG y).axis_source (hA y) _).eq_zero (hsh _ hv)).symm
  refine pushPlane_congr _ (fun v _ ↦ relabelMaps_eq_zero z A hA₁ hA G hG ℓ hℓ a b y t v)
    _ fun v _ ↦ ?_
  show relabelPath r _ _ _ (ℓ y) (a y) (b y) t v = _
  rw [ha, relabelPath_share_one]
  rfl

/-- The labels depend on the data at the point alone. -/
theorem relabelLabels_congr {Y' : Type*} [TopologicalSpace Y']
    {z' : C(Y', PathSpace (markProj π V))}
    {A' : C(Y', (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ))}
    {hA₁' : ∀ y u, A' y (A' y u) = A' y u} {hA' : ∀ y, planeAxis r (A' y) r ≠ 0}
    {G' : C(Y', Plane k (n + 1))}
    {hG' : ∀ y, IsShearable (verticalVector k n) (horizontalVector r)
      (pathStart (markProj π V) (z' y)) (G' y)}
    {ℓ' : C(Y', StrongDual ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))}
    {hℓ' : ∀ y, ℓ' y (verticalVector k n) = 0} {a' b' : C(Y', ℝ)} {y : Y} {y' : Y'}
    (hz : z y = z' y') (hA₀ : A y = A' y') (hG₀ : G y = G' y') (hℓ₀ : ℓ y = ℓ' y')
    (ha : a y = a' y') (hb : b y = b' y') :
    relabelLabels z A hA₁ hA G hG ℓ hℓ a b y =
      relabelLabels z' A' hA₁' hA' G' hG' ℓ' hℓ' a' b' y' := by
  have key : ∀ {B B' : C(I, SheetSpace k n →L[ℝ] SheetSpace k n)} {hB : ∀ t v, B t v = 0 → v = 0}
      {hB' : ∀ t v, B' t v = 0 → v = 0} (h₁ : B 1 = 1) (h₁' : B' 1 = 1)
      {x x' : PathSpace (markProj π V)}, B = B' → x = x' →
        pushLabel B hB h₁ x = pushLabel B' hB' h₁' x' := by
    rintro _ _ _ _ _ _ _ _ rfl rfl
    rfl
  exact key (relabelPath_one ..) (relabelPath_one ..) (ContinuousMap.ext fun t ↦
    show relabelPath r (A y) (pathStart (markProj π V) (z y)) (G y)
    (ℓ y) (a y) (b y) t = relabelPath r (A' y') (pathStart (markProj π V) (z' y')) (G' y') (ℓ' y')
      (a' y') (b' y') t by rw [hz, hA₀, hG₀, hℓ₀, ha, hb]) (by rw [hz, hb])

end Labels

variable (r)

variable {kk kk' : Fin (k + (n + 1)) → ℕ}
  {c : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
  {P : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J : ∀ i, IntSimplex (kk i) l}
  (hP : IsPlaneField P) (hc : ContDiff ℝ ∞ c) (hh : ContDiff ℝ ∞ h) (hJ : IsPlanePlaced c P h J)
  (ρ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l)
  (o : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1)))))
  (ho : ∀ s, o s ∈ fibre ρ.M s)

/-- The label of the source point at a parameter. -/
def sourceLabel : C(ExtSimplex l, PathSpace (markProj π V)) :=
  ρ.label.comp ⟨fun s ↦ ⟨(o s, s), ho s⟩, (o.continuous.prodMk continuous_id).subtype_mk _⟩

/-- It depends on the family and the point alone. -/
theorem sourceLabel_congr
    {ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l}
    {o' : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho : ∀ s, o s ∈ fibre ρ.M s} {ho' : ∀ s, o' s ∈ fibre ρ'.M s} (hρ : ρ = ρ')
    {s : ExtSimplex l} (e : o s = o' s) : sourceLabel ρ o ho s = sourceLabel ρ' o' ho' s := by
  subst hρ
  exact ρ.label_congr (Prod.ext e rfl)

/-- It commutes with maps of vertices. -/
theorem sourceLabel_spatial (f : Fin (m + 1) → Fin (l + 1))
    {ρ₁ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' m}
    {o₁ : C(ExtSimplex m, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho : ∀ s, o s ∈ fibre ρ.M s} {ho₁ : ∀ s, o₁ s ∈ fibre ρ₁.M s} (hρ : ρ₁ = ρ.spatial f)
    {s : ExtSimplex m} (e : o₁ s = o (ExtSimplex.map f s)) :
    sourceLabel ρ₁ o₁ ho₁ s = sourceLabel ρ o ho (ExtSimplex.map f s) := by
  subst hρ
  exact ρ.label_congr (Prod.ext e rfl)

variable (hU : ∀ s, IsSourcePlane (P s.1) r
    (pathStart (markProj π V) (sourceLabel ρ o ho s)))

/-- The differential of the height along the plane at a point of the graph. -/
abbrev graphPlaneSlope (q : points (planeGraphBordism hP hc hh J hJ).M) :
    StrongDual ℝ (SheetSpace k n) :=
  planeSlope h (P q.1.2.1) (horizontal k n fun i ↦ q.1.1 (Sum.inr i)) q.1.2.1

include hU in
/-- The shearability of the graph from the sources. -/
theorem isShearable_source (q : points (planeGraphBordism hP hc hh J hJ).M) :
    IsShearable (verticalVector k n) (horizontalVector r)
      (pathStart (markProj π V) (sourceLabel ρ o ho q.1.2))
      (normalPlanes (planeGraphBordism hP hc hh J hJ) q) :=
  (hU q.1.2).isShearable_planeGraphBordism hP hc hh hJ q

/-- The planes at the points, continuously. -/
def graphPlanes : C(points (planeGraphBordism hP hc hh J hJ).M,
    (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) :=
  ⟨fun q ↦ P q.1.2.1, hP.contDiff.continuous.comp
    (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))⟩

/-- The parameters of the points. -/
def graphParameter : C(points (planeGraphBordism hP hc hh J hJ).M, ExtSimplex l) :=
  ⟨fun q ↦ q.1.2, continuous_snd.comp continuous_subtype_val⟩

/-- The differentials along the planes, continuously. -/
def graphSlopes : C(points (planeGraphBordism hP hc hh J hJ).M, StrongDual ℝ (SheetSpace k n)) :=
  ⟨graphPlaneSlope hP hc hh hJ, by
    have hw : Continuous fun q : points (planeGraphBordism hP hc hh J hJ).M ↦ q.1.2.1 :=
      continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
    have hy : Continuous fun q : points (planeGraphBordism hP hc hh J hJ).M ↦
        horizontal k n fun i ↦ q.1.1 (Sum.inr i) := (horizontal k n).continuous.comp
      (continuous_pi fun i ↦ (EuclideanSpace.proj (Sum.inr i)).continuous.comp
        (continuous_fst.comp continuous_subtype_val))
    exact (((hh.continuous_fderiv (by simp)).comp (hy.prodMk hw)).clm_comp continuous_const
      ).clm_comp ((hP.contDiff.continuous.comp hw).clm_comp continuous_const)⟩

variable (a b : C(ExtSimplex l, ℝ)) (hb : ∀ s, 0 ≤ b s)

/-- **The graph with the labels moved at the shares `a`, waiting for the shares `b`.** -/
def relabelledGraph : LabelledSimplex (r := 0) (e := k) (n := n + 1)
    (pathStart (markProj π V)) kk l where
  toPBordSimplex := planeGraphBordism hP hc hh J hJ
  isSubmanifold _ _ hx := Continuous.exists_isLocalEquationAt_fibre _ hx
  label := relabelLabels ((sourceLabel ρ o ho).comp (graphParameter hP hc hh hJ))
    (graphPlanes hP hc hh hJ) (fun q ↦ hP.idem q.1.2)
    (fun q ↦ (hU q.1.2).planeAxis_ne (hP.idem q.1.2))
    (normalPlanes (planeGraphBordism hP hc hh J hJ))
    (isShearable_source r hP hc hh hJ ρ o ho hU) (graphSlopes hP hc hh hJ)
    (fun _ ↦ planeSlope_verticalVector _ _ _ _) (a.comp (graphParameter hP hc hh hJ))
    (b.comp (graphParameter hP hc hh hJ))
  toSubmodule_label q :=
    (toSubmodule_relabelLabels ((sourceLabel ρ o ho).comp (graphParameter hP hc hh hJ))
      (graphPlanes hP hc hh hJ) (fun q ↦ hP.idem q.1.2)
    (fun q ↦ (hU q.1.2).planeAxis_ne (hP.idem q.1.2))
      (normalPlanes (planeGraphBordism hP hc hh J hJ))
      (isShearable_source r hP hc hh hJ ρ o ho hU) (graphSlopes hP hc hh hJ)
      (fun _ ↦ planeSlope_verticalVector _ _ _ _) (a.comp (graphParameter hP hc hh hJ))
      (b.comp (graphParameter hP hc hh hJ)) (y := q) (hb q.1.2) fun _ hv ↦
      apply_relabelPath_zero (apply_normalPlanes_planeGraphBordism_eq_zero_iff hP hc hh hJ q)
        (hU q.1.2) (isShearable_source r hP hc hh hJ ρ o ho hU q) (hP.idem q.1.2) (hb q.1.2)
        (a q.1.2) hv).trans (toSubmodule_normalPlanes (planeGraphBordism hP hc hh J hJ) q)

/-- The values are those of the source points. -/
theorem value_relabelledGraph (q : points (planeGraphBordism hP hc hh J hJ).M) :
    ((relabelledGraph r hP hc hh hJ ρ o ho hU a b hb).label q).1.1 =
      (sourceLabel ρ o ho q.1.2).1.1 :=
  rfl

/-- **At the shares zero it is the labelled graph** whose values stay. -/
theorem relabelledGraph_zero (α : TwistAction k (n + 1) V) {sh : C(ExtSimplex l, I)}
    (hsh : ∀ s, sh s = 1) (ha0 : ∀ s, a s = 0) (hb0 : ∀ s, b s = 0) :
    relabelledGraph r hP hc hh hJ ρ o ho hU a b hb =
      planeGraphLabelled hP hc hh hJ α sh ρ (sectionPoints _ o ho) fun q ↦ hU q.1.2 := by
  refine Eq.trans ?_ (planeGraphLabelled_one hP hc hh hJ α sh hsh ρ (sectionPoints _ o ho)
    fun q ↦ hU q.1.2).symm
  refine LabelledSimplex.ext_label rfl fun q hq hq' ↦ ?_
  exact relabelLabels_zero ((sourceLabel ρ o ho).comp (graphParameter hP hc hh hJ))
    (graphPlanes hP hc hh hJ) (fun q ↦ hP.idem q.1.2)
    (fun q ↦ (hU q.1.2).planeAxis_ne (hP.idem q.1.2))
    (normalPlanes (planeGraphBordism hP hc hh J hJ))
    (isShearable_source r hP hc hh hJ ρ o ho hU) (graphSlopes hP hc hh hJ)
    (fun _ ↦ planeSlope_verticalVector _ _ _ _) (a.comp (graphParameter hP hc hh hJ))
    (b.comp (graphParameter hP hc hh hJ))
    (y := ⟨q, hq⟩) (ha0 q.2) (hb0 q.2)

/-- **At the share one** the label is the waiting turn onto the horizontal plane, pushed by the
differential of the height. -/
theorem path_relabelledGraph_one {q : points (planeGraphBordism hP hc hh J hJ).M}
    (ha : a q.1.2 = 1) (t : I) :
    ((relabelledGraph r hP hc hh hJ ρ o ho hU a b hb).label q).1.2 t =
      pushPlane (1 + ((1 - (t : ℝ)) • graphPlaneSlope hP hc hh hJ q).smulRight (verticalVector k n))
        (flatTurn r (P q.1.2.1) (sourceLabel ρ o ho q.1.2) (hU q.1.2).axis_ne
        ((hU q.1.2).planeAxis_ne (hP.idem q.1.2)) (waitTime (b q.1.2) t))
        fun v _ hv ↦ (isShearMap_one_add_smulRight
          ((real_inner_comm _ _).trans (inner_verticalVector_horizontalVector r))
          (by simp [planeSlope_verticalVector])).eq_zero hv := by
  exact path_relabelLabels_one ((sourceLabel ρ o ho).comp (graphParameter hP hc hh hJ))
    (graphPlanes hP hc hh hJ) (fun q ↦ hP.idem q.1.2)
    (fun q ↦ (hU q.1.2).planeAxis_ne (hP.idem q.1.2))
    (normalPlanes (planeGraphBordism hP hc hh J hJ))
    (isShearable_source r hP hc hh hJ ρ o ho hU) (graphSlopes hP hc hh hJ)
    (fun _ ↦ planeSlope_verticalVector _ _ _ _) (a.comp (graphParameter hP hc hh hJ))
    (b.comp (graphParameter hP hc hh hJ))
    (y := q) ha t

section Naturality

variable {c₁ : (Fin (m + 1) → ℝ) → Fin (k + n) → ℝ}
  {P₁ : (Fin (m + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
  {h₁ : (Fin (k + n) → ℝ) × (Fin (m + 1) → ℝ) → ℝ} {J₁ : ∀ i, IntSimplex (kk i) m}
  {hP₁ : IsPlaneField P₁} {hc₁ : ContDiff ℝ ∞ c₁} {hh₁ : ContDiff ℝ ∞ h₁}
  {hJ₁ : IsPlanePlaced c₁ P₁ h₁ J₁}
  {ρ₁ : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' m}
  {o₁ : C(ExtSimplex m, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
  {ho₁ : ∀ s, o₁ s ∈ fibre ρ₁.M s}
  {hU₁ : ∀ s, IsSourcePlane (P₁ s.1) r (pathStart (markProj π V) (sourceLabel ρ₁ o₁ ho₁ s))}
  {a₁ b₁ : C(ExtSimplex m, ℝ)} {hb₁ : ∀ s, 0 ≤ b₁ s}

/-- **The relabelled graphs commute with maps of vertices.** -/
theorem relabelledGraph_spatial (f : Fin (m + 1) → Fin (l + 1))
    (hμ : planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁ = (planeGraphBordism hP hc hh J hJ).spatial f)
    (hρ : ρ₁ = ρ.spatial f) (hoo : ∀ s, o₁ s = o (ExtSimplex.map f s))
    (hPP : ∀ s : ExtSimplex m, P₁ s.1 = P (ExtSimplex.map f s).1)
    (hhh : ∀ y (s : ExtSimplex m), h₁ (y, s.1) = h (y, (ExtSimplex.map f s).1))
    (haa : ∀ s, a₁ s = a (ExtSimplex.map f s)) (hbb : ∀ s, b₁ s = b (ExtSimplex.map f s)) :
    relabelledGraph r hP₁ hc₁ hh₁ hJ₁ ρ₁ o₁ ho₁ hU₁ a₁ b₁ hb₁ =
      (relabelledGraph r hP hc hh hJ ρ o ho hU a b hb).spatial f := by
  subst hρ
  refine LabelledSimplex.ext_label hμ fun q hq hq' ↦ ?_
  let q₁ : points (planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁).M := ⟨q, hq⟩
  let q₂ : points (planeGraphBordism hP hc hh J hJ).M := ⟨(q.1, ExtSimplex.map f q.2), hq'⟩
  refine relabelLabels_congr (y := q₁) (y' := q₂) _ _ _ _ _ _ _
    (fun _ ↦ planeSlope_verticalVector _ _ _ _)
    (hℓ' := fun _ ↦ planeSlope_verticalVector _ _ _ _) _ _ ?_ (hPP q.2) ?_ ?_ (haa q.2) (hbb q.2)
  · exact ρ.label_congr (Prod.ext (hoo q.2) rfl)
  · refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlanes _ q₁).2.1
      (normalPlanes _ q₂).2.1).2 ?_)
    refine (toSubmodule_normalPlanes _ q₁).trans (Eq.trans ?_ (toSubmodule_normalPlanes _ q₂).symm)
    show (StableFraming.self _).gaussPlane
        (fibre (planeGraphBordism hP₁ hc₁ hh₁ J₁ hJ₁).M q.2) q.1 = _
    rw [hμ]
    rfl
  · show planeSlope h₁ (P₁ q.2.1) _ q.2.1 = planeSlope h (P (ExtSimplex.map f q.2).1) _ _
    rw [hPP]
    exact planeSlope_congr hh₁ hh (fun y ↦ hhh y q.2) _ _

/-- **They depend on the data over the simplex, the sources and the shares.** -/
theorem relabelledGraph_congr {c' : (Fin (l + 1) → ℝ) → Fin (k + n) → ℝ}
    {P' : (Fin (l + 1) → ℝ) → (Fin (k + n) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)}
    {h' : (Fin (k + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ} {J' : ∀ i, IntSimplex (kk i) l}
    {hP' : IsPlaneField P'} {hc' : ContDiff ℝ ∞ c'} {hh' : ContDiff ℝ ∞ h'}
    {hJ' : IsPlanePlaced c' P' h' J'}
    {ρ' : LabelledSimplex (r := 0) (e := k) (n := n + 1) (pathStart (markProj π V)) kk' l}
    {o' : C(ExtSimplex l, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + (n + 1))))}
    {ho' : ∀ s, o' s ∈ fibre ρ'.M s}
    {hU' : ∀ s, IsSourcePlane (P' s.1) r (pathStart (markProj π V) (sourceLabel ρ' o' ho' s))}
    (hμ : planeGraphBordism hP hc hh J hJ = planeGraphBordism hP' hc' hh' J' hJ') (hρ : ρ = ρ')
    (hoo : ∀ s, o s = o' s) (hPP : ∀ s : ExtSimplex l, P s.1 = P' s.1)
    (hhh : ∀ y (s : ExtSimplex l), h (y, s.1) = h' (y, s.1)) :
    relabelledGraph r hP hc hh hJ ρ o ho hU a b hb =
      relabelledGraph r hP' hc' hh' hJ' ρ' o' ho' hU' a b hb := by
  subst hρ
  refine LabelledSimplex.ext_label hμ fun q hq hq' ↦ ?_
  let q₁ : points (planeGraphBordism hP hc hh J hJ).M := ⟨q, hq⟩
  let q₂ : points (planeGraphBordism hP' hc' hh' J' hJ').M := ⟨q, hq'⟩
  refine relabelLabels_congr (y := q₁) (y' := q₂) _ _ _ _ _ _ _
    (fun _ ↦ planeSlope_verticalVector _ _ _ _)
    (hℓ' := fun _ ↦ planeSlope_verticalVector _ _ _ _) _ _ ?_ (hPP q.2) ?_ ?_ rfl rfl
  · exact ρ.label_congr (Prod.ext (hoo q.2) rfl)
  · refine Subtype.ext ((ContinuousLinearMap.IsStarProjection.ext_iff (normalPlanes _ q₁).2.1
      (normalPlanes _ q₂).2.1).2 ?_)
    refine (toSubmodule_normalPlanes _ q₁).trans (Eq.trans ?_ (toSubmodule_normalPlanes _ q₂).symm)
    show (StableFraming.self _).gaussPlane
        (fibre (planeGraphBordism hP hc hh J hJ).M q.2) q.1 =
      (StableFraming.self _).gaussPlane
        (fibre (planeGraphBordism hP' hc' hh' J' hJ').M q.2) q.1
    rw [hμ]
  · show planeSlope h (P q.2.1) _ q.2.1 = planeSlope h' (P' q.2.1) _ _
    rw [hPP]
    exact planeSlope_congr hh hh' (fun y ↦ hhh y q.2) _ _

end Naturality

end TangleGeneral.Higher

end
