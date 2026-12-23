import Canon.TangleGeneral.Higher.Proofs.Cover.Twist.Point
import Canon.TangleGeneral.Higher.Proofs.ShearLabel

/-!
# Values following the shear between planes

The labels of members which follow source points by the shears between the planes also have values
which may follow these shears by an action of the maps of coordinates, at chosen shares: at the
share zero they follow all of the shear, at the share one they stay.  When two planes lie over
the same horizontal vectors and their components along `e` are multiples of those along `f`, the
shear only moves along `e` and takes each vector of the first plane to that over it in the second.

## Main definitions

* `TangleGeneral.Higher.shearFollowed`: the family with labels and values following the shears.

## Main results

* `TangleGeneral.graphShear_apply_of_proportional`: the shear of proportional planes.
* `TangleGeneral.Higher.label_shearFollowed_of_eq`: where the plane stays so does the label.
* `TangleGeneral.Higher.shearFollowed_one`: at the share one the values stay.
* `TangleGeneral.Higher.shearFollowed_congr`, `shearFollowed_spatial`: naturality.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane pushLabel markProj changeValue)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped InnerProductSpace unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral

variable {E M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [AddCommGroup M] [Module ℝ M] {e f : E} {P Q : E →L[ℝ] E} (he : ‖e‖ = 1) (hef : ⟪e, f⟫_ℝ = 0)
  (hP : IsStarProjection P) (hQ : IsStarProjection Q) (heP : ⟪e, P e⟫_ℝ ≠ 1)
  (heQ : ⟪e, Q e⟫_ℝ ≠ 1) (hfP : ⟪f, P f⟫_ℝ ≠ 0) (hfQ : ⟪f, Q f⟫_ℝ ≠ 0) {V W : M →ₗ[ℝ] E}
  (hPV : ∀ y, P y = y ↔ ∃ u, V u = y) (hQW : ∀ y, Q y = y ↔ ∃ u, W u = y)
  (hover : ∀ u, V u - ⟪e, V u⟫_ℝ • e = W u - ⟪e, W u⟫_ℝ • e) {a b : ℝ}
  (ha : ∀ u, ⟪e, V u⟫_ℝ = a * ⟪f, V u⟫_ℝ) (hb : ∀ u, ⟪e, W u⟫_ℝ = b * ⟪f, W u⟫_ℝ)
include he hef hP hQ hfP hfQ hPV hQW hover ha hb

/-- The lifts along `f` agree. -/
theorem graphLift_eq_of_proportional : graphLift e f Q = graphLift e f P := by
  have hfe : ⟪f, e⟫_ℝ = 0 := by rw [real_inner_comm, hef]
  have hPi : ∀ x, P (P x) = P x := fun x ↦ DFunLike.congr_fun hP.isIdempotentElem.eq x
  have hQi : ∀ x, Q (Q x) = Q x := fun x ↦ DFunLike.congr_fun hQ.isIdempotentElem.eq x
  obtain ⟨u, hu⟩ := (hPV _).1 (hPi f)
  obtain ⟨v, hv⟩ := (hQW _).1 (hQi f)
  set w := (⟪f, Q f⟫_ℝ)⁻¹ • v - (⟪f, P f⟫_ℝ)⁻¹ • u
  set d := graphLift e f Q - graphLift e f P with hd
  have hdw : V w - ⟪e, V w⟫_ℝ • e = d := by
    have h := hover v
    rw [hv] at h
    simp only [w, d, graphLift, ← h, ← hu, map_sub, map_smul, inner_sub_right, inner_smul_right]
    module
  have hfd : ⟪f, d⟫_ℝ = 0 := by
    rw [hd, inner_sub_right, inner_graphLift_right hef hfQ, inner_graphLift_right hef hfP,
      sub_self]
  have hfw : ⟪f, V w⟫_ℝ = 0 := by
    simpa [← hdw, inner_sub_right, inner_smul_right, hfe] using hfd
  have hV : V w = d := by simpa [ha, hfw] using hdw
  have hW : W w = d := by
    have h := hover w
    have hfW : ⟪f, W w⟫_ℝ = 0 := by
      simpa [inner_sub_right, inner_smul_right, hfe, hfw] using
        (congrArg (fun y ↦ ⟪f, y⟫_ℝ) h).symm
    simpa [ha, hb, hfw, hfW, hV, eq_comm, hfd, show ⟪e, d⟫_ℝ = 0 by rw [← hV, ha, hfw, mul_zero]]
      using h
  have hortho : ∀ {A : E →L[ℝ] E}, IsSelfAdjoint A → A d = d → ⟪d, A f⟫_ℝ = 0 := fun hA hd' ↦ by
    rw [← ContinuousLinearMap.adjoint_inner_left, hA.adjoint_eq, hd', real_inner_comm, hfd]
  have hed : ⟪d, e⟫_ℝ = 0 := by
    rw [hd, inner_sub_left, real_inner_comm e, inner_graphLift he, real_inner_comm e,
      inner_graphLift he, sub_zero]
  have h₀ : ⟪d, d⟫_ℝ = 0 := by
    conv_lhs => arg 3; rw [hd]
    simp [graphLift, inner_sub_right, inner_smul_right, hed,
      hortho hP.isSelfAdjoint ((hPV _).2 ⟨w, hV⟩), hortho hQ.isSelfAdjoint ((hQW _).2 ⟨w, hW⟩)]
  exact sub_eq_zero.1 (inner_self_eq_zero.1 h₀)

/-- **The shear of proportional planes moves along `e` alone.** -/
theorem exists_graphShear_apply_eq_add_smul (y : E) :
    ∃ c : ℝ, graphShear e f P Q 1 y = y + c • e := by
  refine ⟨⟪graphSlope e Q - graphSlope e P, y⟫_ℝ, ?_⟩
  simp [graphShear_apply, graphShift_apply, graphLift_eq_of_proportional he hef hP hQ hfP hfQ
    hPV hQW hover ha hb]

include heP heQ in
/-- **It takes each vector of the first plane to that over it in the second.** -/
theorem graphShear_apply_of_proportional (u : M) : graphShear e f P Q 1 (V u) = W u := by
  have hl := graphLift_eq_of_proportional he hef hP hQ hfP hfQ hPV hQW hover ha hb
  have hs : ⟪graphSlope e Q, V u⟫_ℝ = ⟪e, W u⟫_ℝ := by
    rw [← inner_graphSlope_of_apply_eq hQ.isSelfAdjoint heQ ((hQW _).2 ⟨u, rfl⟩)]
    have h := congrArg (fun y ↦ ⟪graphSlope e Q, y⟫_ℝ) (hover u)
    simpa [inner_sub_right, inner_smul_right, real_inner_comm e (graphSlope e Q),
      inner_graphSlope he] using h
  rw [graphShear_apply, graphShift_apply, hl, one_smul, sub_self, smul_zero, zero_add,
    inner_zero_right, zero_mul, add_zero, inner_sub_left, hs,
    inner_graphSlope_of_apply_eq hP.isSelfAdjoint heP ((hPV _).2 ⟨u, rfl⟩)]
  linear_combination (norm := module) hover u

end TangleGeneral

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
  {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ} (he : ‖e‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) (α : TwistAction k n V)

include he hef in
/-- The shears are invertible. -/
theorem IsShearable.isUnit_shearPath {P Q : Plane k n} (h : IsShearable e f P Q) (τ : I) :
    IsUnit (shearPath e f P Q τ) := by
  have hinj : Function.Injective (shearPath e f P Q τ) :=
    (injective_iff_map_eq_zero _).2 fun v hv ↦ h.eq_zero he hef τ v hv
  exact ContinuousLinearMap.isUnit_iff_bijective.2
    ⟨hinj, (LinearMap.injective_iff_surjective
      (f := (shearPath e f P Q τ).toLinearMap)).1 hinj⟩

/-- Labels with values carried by invertible maps move continuously. -/
theorem continuous_changeValue_act {Y : Type} [TopologicalSpace Y]
    {z : Y → PathSpace (markProj π V)} (hz : Continuous z)
    {A : Y → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} (hA : Continuous A) (hA' : ∀ y, IsUnit (A y)) :
    Continuous fun y ↦ changeValue (α.act (A y)) (z y) :=
  have hz' := continuous_subtype_val.comp hz
  ((hz'.fst.fst.prodMk (α.continuous_act hA hA' hz'.fst.snd)).prodMk hz'.snd).subtype_mk _

/-- **A family of members with the labels of its source points, sheared, and values following the
shears.** -/
def shearFollowed (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (μ : PBordSimplex 0 n (k + n) K' l)
    (hμ : ∀ s, ∀ x ∈ fibre μ.M s,
      ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
        IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
          (fibre μ.M s) x F)
    (U : C(points μ.M, points ρ.M)) (G : C(points μ.M, Plane k n))
    (hG : ∀ q, (G q).toSubmodule = (StableFraming.self _).gaussPlane (fibre μ.M q.1.2) q.1.1)
    (hUG : ∀ q, IsShearable e f (pathStart (markProj π V) (ρ.label (U q))) (G q))
    (a : C(points μ.M, I)) :
    LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K' l where
  toPBordSimplex := μ
  isSubmanifold := hμ
  label :=
    { toFun := fun q ↦
        changeValue (α.act (shearPath e f (pathStart (markProj π V) (ρ.label (U q))) (G q) (a q)))
          ((shearLabelled he hef ρ μ hμ U G hG hUG).label q)
      continuous_toFun := continuous_changeValue_act α
        (z := fun q ↦ (shearLabelled he hef ρ μ hμ U G hG hUG).label q)
        (A := fun q ↦ shearPath e f (pathStart (markProj π V) (ρ.label (U q))) (G q) (a q))
        (shearLabelled he hef ρ μ hμ U G hG hUG).label.continuous
        (Continuous.comp (g := fun x : points μ.M × I ↦
            shearPath e f (pathStart (markProj π V) (ρ.label (U x.1))) (G x.1) x.2)
          (f := fun q ↦ (q, a q))
          (continuous_shearPath (p := fun q ↦ pathStart (markProj π V) (ρ.label (U q))) (q := ⇑G)
            he ((pathStart (markProj π V)).comp (ρ.label.comp U)).continuous G.continuous hUG)
          (continuous_id.prodMk a.continuous))
        fun q ↦ (hUG q).isUnit_shearPath he hef (a q) }
  toSubmodule_label q := (shearLabelled he hef ρ μ hμ U G hG hUG).toSubmodule_label q

variable {α} {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
  {μ μ' : PBordSimplex 0 n (k + n) K' l}
  {hμ : ∀ s, ∀ x ∈ fibre μ.M s,
    ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
      IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
        (fibre μ.M s) x F}
  {U : C(points μ.M, points ρ.M)} {G : C(points μ.M, Plane k n)}
  {hG : ∀ q, (G q).toSubmodule = (StableFraming.self _).gaussPlane (fibre μ.M q.1.2) q.1.1}
  {hUG : ∀ q, IsShearable e f (pathStart (markProj π V) (ρ.label (U q))) (G q)}
  {a : C(points μ.M, I)}

/-- **Where the plane stays so does the label.** -/
theorem label_shearFollowed_of_eq (q : points μ.M)
    (h : G q = pathStart (markProj π V) (ρ.label (U q))) :
    (shearFollowed he hef α ρ μ hμ U G hG hUG a).label q = ρ.label (U q) := by
  show changeValue (α.act _) ((shearLabelled he hef ρ μ hμ U G hG hUG).label q) = _
  rw [label_shearLabelled_of_eq he hef q h]
  refine Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  show α.act (shearPath e f (pathStart (markProj π V) (ρ.label (U q))) (G q) (a q)) _ = _
  rw [h, shearPath_self, α.act_one]

/-- **At the share one the values stay.** -/
theorem shearFollowed_one (ha : ∀ q, a q = 1) :
    shearFollowed he hef α ρ μ hμ U G hG hUG a = shearLabelled he hef ρ μ hμ U G hG hUG := by
  refine LabelledSimplex.ext_label rfl fun q hq _ ↦ Subtype.ext (Prod.ext (Prod.ext rfl ?_) rfl)
  show α.act (shearPath e f (pathStart (markProj π V) (ρ.label (U ⟨q, hq⟩))) (G ⟨q, hq⟩)
    (a ⟨q, hq⟩)) (ρ.label (U ⟨q, hq⟩)).1.1.2 = (ρ.label (U ⟨q, hq⟩)).1.1.2
  rw [ha, shearPath_one, α.act_one]

/-- **The family depends on the members, the source points and the shares alone.** -/
theorem shearFollowed_congr
    {hμ' : ∀ s, ∀ x ∈ fibre μ'.M s,
      ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
        IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
          (fibre μ'.M s) x F}
    {U' : C(points μ'.M, points ρ'.M)} {G' : C(points μ'.M, Plane k n)}
    {hG' : ∀ q, (G' q).toSubmodule = (StableFraming.self _).gaussPlane (fibre μ'.M q.1.2) q.1.1}
    {hUG' : ∀ q, IsShearable e f (pathStart (markProj π V) (ρ'.label (U' q))) (G' q)}
    {a' : C(points μ'.M, I)} (hρ : ρ = ρ') (hμμ : μ = μ')
    (hU : ∀ q q', (q : points μ.M).1 = (q' : points μ'.M).1 → (U q).1 = (U' q').1)
    (ha : ∀ q q', (q : points μ.M).1 = (q' : points μ'.M).1 → a q = a' q') :
    shearFollowed he hef α ρ μ hμ U G hG hUG a =
      shearFollowed he hef α ρ' μ' hμ' U' G' hG' hUG' a' := by
  subst hρ hμμ
  obtain rfl : U = U' := ContinuousMap.ext fun q ↦ Subtype.ext (hU q q rfl)
  obtain rfl : a = a' := ContinuousMap.ext fun q ↦ ha q q rfl
  obtain rfl : G = G' := ContinuousMap.ext fun q ↦ Subtype.ext <|
    (ContinuousLinearMap.IsStarProjection.ext_iff (G q).2.1 (G' q).2.1).2
      ((hG q).trans (hG' q).symm)
  rfl

/-- **The family commutes with maps of vertices.** -/
theorem shearFollowed_spatial (φ : Fin (m + 1) → Fin (l + 1))
    {hμ' : ∀ s, ∀ x ∈ fibre (μ.spatial φ).M s,
      ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
        IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
          (fibre (μ.spatial φ).M s) x F}
    {U' : C(points (μ.spatial φ).M, points (ρ.spatial φ).M)}
    {G' : C(points (μ.spatial φ).M, Plane k n)}
    {hG' : ∀ q, (G' q).toSubmodule =
      (StableFraming.self _).gaussPlane (fibre (μ.spatial φ).M q.1.2) q.1.1}
    {hUG' : ∀ q, IsShearable e f (pathStart (markProj π V) ((ρ.spatial φ).label (U' q))) (G' q)}
    (hU : ∀ (q : points (μ.spatial φ).M) (q' : points μ.M),
      (q.1.1, ExtSimplex.map φ q.1.2) = q'.1 →
        ((U' q).1.1, ExtSimplex.map φ (U' q).1.2) = (U q').1)
    {a' : C(points (μ.spatial φ).M, I)}
    (ha : ∀ (q : points (μ.spatial φ).M) (q' : points μ.M),
      (q.1.1, ExtSimplex.map φ q.1.2) = q'.1 → a' q = a q') :
    (shearFollowed he hef α ρ μ hμ U G hG hUG a).spatial φ =
      shearFollowed he hef α (ρ.spatial φ) (μ.spatial φ) hμ' U' G' hG' hUG' a' := by
  refine LabelledSimplex.ext_label rfl fun q hq hq' ↦ ?_
  let q₁ : points (μ.spatial φ).M := ⟨q, hq'⟩
  let q₂ : points μ.M := ⟨(q.1, ExtSimplex.map φ q.2), hq⟩
  have hl : (ρ.spatial φ).label (U' q₁) = ρ.label (U q₂) :=
    ρ.label_congr (hU q₁ q₂ rfl)
  have hp : G' q₁ = G q₂ := Subtype.ext <|
    (ContinuousLinearMap.IsStarProjection.ext_iff (G' q₁).2.1 (G q₂).2.1).2
      ((hG' q₁).trans (hG q₂).symm)
  show changeValue (α.act (shearPath e f (pathStart (markProj π V) (ρ.label (U q₂))) (G q₂) (a q₂)))
      (pushLabel (shearPath e f (pathStart (markProj π V) (ρ.label (U q₂))) (G q₂))
        ((hUG q₂).eq_zero he hef) (shearPath_one ..) (ρ.label (U q₂))) =
    changeValue
      (α.act (shearPath e f (pathStart (markProj π V) ((ρ.spatial φ).label (U' q₁))) (G' q₁)
        (a' q₁)))
      (pushLabel (shearPath e f (pathStart (markProj π V) ((ρ.spatial φ).label (U' q₁))) (G' q₁))
        ((hUG' q₁).eq_zero he hef) (shearPath_one ..) ((ρ.spatial φ).label (U' q₁)))
  simp only [hl, hp, ha q₁ q₂ rfl]

end TangleGeneral.Higher
