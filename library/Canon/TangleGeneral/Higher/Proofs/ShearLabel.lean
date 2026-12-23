import Canon.Lemmas.TangleGeneral.GraphShear
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Labels following members by the shear between their planes

When a new family of members comes with a continuous map of its points to the points of a labelled
one, such that at each point the tangent plane there and the tangent plane of the source point lie
over the same vectors beyond one direction `f` and contain no vector along `e`, the labels follow:
the path of planes of the source point is pushed by the canonical shear between the two planes run
back to the identity, the value stays.  This needs no isotopy of the space, so it passes through
limits of isotopies at which the source map is no longer injective, as the scale `0` of a zoom.

## Main definitions

* `TangleGeneral.Higher.IsShearable e f P Q`: the planes are carried one to the other.
* `TangleGeneral.Higher.shearPath e f P Q`: the shears run back to the identity.
* `TangleGeneral.Higher.shearLabelled`: the new family with its labels.

## Main results

* `TangleGeneral.Higher.label_shearLabelled_of_eq`: where the plane stays so does the label.
* `TangleGeneral.Higher.shearLabelled_congr`, `shearLabelled_spatial`: naturality.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane pushPath pushLabel markProj)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped InnerProductSpace Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n l m : ℕ} {e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}

/-- The complement of a plane is the kernel of its projection. -/
theorem mem_orthogonal_toSubmodule_iff (P : Plane k n)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} : v ∈ P.toSubmoduleᗮ ↔ P.1 v = 0 := by
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 P.2.1
  simp only [RealGrassmannian.toSubmodule, hPK, Submodule.range_starProjection]
  exact (Submodule.starProjection_apply_eq_zero_iff K).symm

/-- **A pushed plane is the plane into whose tangent vectors the map takes the tangent vectors**,
when the map is injective. -/
theorem toSubmodule_pushPlane_eq {L : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {P Q : Plane k n} (hL : ∀ v, L v = 0 → v = 0)
    (h : ∀ y, P.1 y = 0 → Q.1 (L y) = 0) :
    (pushPlane L P fun v _ ↦ hL v).toSubmodule = Q.toSubmodule := by
  rw [toSubmodule_pushPlane]
  have hle : P.toSubmoduleᗮ.map L.toLinearMap ≤ Q.toSubmoduleᗮ := by
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_orthogonal_toSubmodule_iff Q).2 (h y ((mem_orthogonal_toSubmodule_iff P).1 hy))
  rw [Submodule.eq_of_le_of_finrank_eq hle ?_, Submodule.orthogonal_orthogonal]
  rw [← LinearMap.range_domRestrict, LinearMap.finrank_range_of_inj fun v w hvw ↦ Subtype.ext
    (sub_eq_zero.1 (hL _ (by rw [map_sub, sub_eq_zero]; exact hvw)))]
  have hP := P.toSubmodule.finrank_add_finrank_orthogonal
  have hQ := Q.toSubmodule.finrank_add_finrank_orthogonal
  have hP' : Module.finrank ℝ P.toSubmodule = 0 + k := P.2.2
  have hQ' : Module.finrank ℝ Q.toSubmodule = 0 + k := Q.2.2
  omega

/-- **A normal plane is shearable to another**: neither plane is normal to `e`'s complement, the
vector `f` is normal to neither tangent plane, and tangent vectors of the first without component
along `f` lie, up to `e`, over those of the second. -/
structure IsShearable (e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (P Q : Plane k n) : Prop where
  /-- The first tangent plane misses `e`. -/
  apply_source : P.1 e ≠ 0
  /-- The second misses it. -/
  apply_target : Q.1 e ≠ 0
  /-- The first tangent plane is not orthogonal to `f`. -/
  axis_source : P.1 f ≠ f
  /-- Nor is the second. -/
  axis_target : Q.1 f ≠ f
  /-- The tangent vectors without component along `f` lie over such vectors. -/
  over : ∀ t, P.1 t = 0 → ⟪f, t⟫_ℝ = 0 →
    ∃ t', Q.1 t' = 0 ∧ t' - ⟪e, t'⟫_ℝ • e = t - ⟪e, t⟫_ℝ • e

/-- The shears from the tangent plane of the first normal plane to that of the second, run back to
the identity. -/
def shearPath (e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (P Q : Plane k n) :
    C(I, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
  ⟨fun τ ↦ graphShear e f (1 - P.1) (1 - Q.1) (1 - τ),
    continuous_const.add ((continuous_const.sub continuous_subtype_val).smul continuous_const)⟩

/-- They end at the identity. -/
theorem shearPath_one (e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (P Q : Plane k n) :
    shearPath e f P Q 1 = 1 := by
  show graphShear e f _ _ (1 - ((1 : I) : ℝ)) = 1
  simp

/-- An equal plane is not sheared. -/
theorem shearPath_self (e f : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (P : Plane k n) (τ : I) :
    shearPath e f P P τ = 1 :=
  graphShear_self ..

variable (he : ‖e‖ = 1) (hef : ⟪e, f⟫_ℝ = 0) {P Q : Plane k n}

/-- A unit vector whose tangent part has length one is tangent. -/
theorem inner_sub_ne_one (he : ‖e‖ = 1) (h : P.1 e ≠ 0) : ⟪e, (1 - P.1) e⟫_ℝ ≠ 1 := by
  intro h₁
  refine h (norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_))
  rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
    P.2.1.isSelfAdjoint.adjoint_eq,
    show P.1 (P.1 e) = P.1 e from DFunLike.congr_fun P.2.1.isIdempotentElem.eq e]
  simpa [inner_sub_right, he] using h₁

/-- A vector with no tangent part is normal. -/
theorem inner_sub_ne_zero (h : P.1 f ≠ f) : ⟪f, (1 - P.1) f⟫_ℝ ≠ 0 := by
  intro h₁
  have hs := P.2.1.one_sub
  have h₂ : (1 - P.1) f = 0 := by
    refine norm_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 ?_)
    rw [← real_inner_self_eq_norm_sq, ← ContinuousLinearMap.adjoint_inner_right,
      hs.isSelfAdjoint.adjoint_eq, show (1 - P.1) ((1 - P.1) f) = (1 - P.1) f from
        DFunLike.congr_fun hs.isIdempotentElem.eq f]
    exact h₁
  exact h (sub_eq_zero.1 h₂).symm

include he hef

/-- **The shears are injective.** -/
theorem IsShearable.eq_zero (h : IsShearable e f P Q) (τ : I)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (hv : shearPath e f P Q τ v = 0) : v = 0 :=
  eq_zero_of_graphShear_eq_zero he hef
    (by rw [inner_graphLift_right hef (inner_sub_ne_zero h.axis_source),
      inner_graphLift_right hef (inner_sub_ne_zero h.axis_target)]) hv

/-- **The pushed first plane is the second.** -/
theorem IsShearable.pushPlane_eq (h : IsShearable e f P Q) :
    (pushPlane (shearPath e f P Q 0) P fun v _ ↦ h.eq_zero he hef 0 v).toSubmodule =
      Q.toSubmodule := by
  have h₀ : shearPath e f P Q 0 = graphShear e f (1 - P.1) (1 - Q.1) 1 := by
    show graphShear e f _ _ (1 - ((0 : I) : ℝ)) = _
    simp
  refine toSubmodule_pushPlane_eq (h.eq_zero he hef 0) fun y hy ↦ ?_
  have := graphShear_mem_range he hef P.2.1.one_sub Q.2.1.one_sub
    (inner_sub_ne_one he h.apply_source) (inner_sub_ne_one he h.apply_target)
    (inner_sub_ne_zero h.axis_source) (fun t ht hft ↦ by
      obtain ⟨t', ht', e'⟩ := h.over t (by simpa using ht) hft
      exact ⟨t', by simp [ht'], e'⟩) (y := y) (by simp [hy])
  rw [h₀]
  simpa using this

omit hef in
/-- **The shears move continuously with shearable planes.** -/
theorem continuous_shearPath {Y : Type*} [TopologicalSpace Y] {p q : Y → Plane k n}
    (hp : Continuous p) (hq : Continuous q) (h : ∀ y, IsShearable e f (p y) (q y)) :
    Continuous fun x : Y × I ↦ shearPath e f (p x.1) (q x.1) x.2 := by
  have hs : Continuous fun y ↦ graphShift e f (1 - (p y).1) (1 - (q y).1) :=
    continuous_iff_continuousAt.2 fun y ↦
      (continuousAt_graphShift (inner_sub_ne_one he (h y).apply_source)
        (inner_sub_ne_one he (h y).apply_target) (inner_sub_ne_zero (h y).axis_source)
        (inner_sub_ne_zero (h y).axis_target)).comp (f := fun y ↦ (1 - (p y).1, 1 - (q y).1))
          ((continuous_const.sub (continuous_subtype_val.comp hp)).prodMk
            (continuous_const.sub (continuous_subtype_val.comp hq))).continuousAt
  exact continuous_const.add
    ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).smul
      (hs.comp continuous_fst))

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ}

/-- **A family of members with the labels of its source points, sheared.** -/
def shearLabelled (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (μ : PBordSimplex 0 n (k + n) K' l)
    (hμ : ∀ s, ∀ x ∈ fibre μ.M s,
      ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
        IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
          (fibre μ.M s) x F)
    (U : C(points μ.M, points ρ.M)) (G : C(points μ.M, Plane k n))
    (hG : ∀ q, (G q).toSubmodule = (StableFraming.self _).gaussPlane (fibre μ.M q.1.2) q.1.1)
    (hUG : ∀ q, IsShearable e f (pathStart (markProj π V) (ρ.label (U q))) (G q)) :
    LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K' l where
  toPBordSimplex := μ
  isSubmanifold := hμ
  label :=
    { toFun := fun q ↦ pushLabel (shearPath e f (pathStart (markProj π V) (ρ.label (U q))) (G q))
        ((hUG q).eq_zero he hef) (shearPath_one ..) (ρ.label (U q))
      continuous_toFun := Continuous.continuous_pushLabel
        (B := fun q ↦ shearPath e f (pathStart (markProj π V) (ρ.label (U q))) (G q))
        (ρ.label.continuous.comp U.continuous)
        (continuous_shearPath (p := fun q ↦ pathStart (markProj π V) (ρ.label (U q))) (q := ⇑G) he
          ((pathStart (markProj π V)).comp (ρ.label.comp U)).continuous G.continuous hUG)
        (fun q ↦ (hUG q).eq_zero he hef) fun _ ↦ shearPath_one .. }
  toSubmodule_label q := ((hUG q).pushPlane_eq he hef).trans (hG q)

variable {ρ ρ' : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l}
  {μ μ' : PBordSimplex 0 n (k + n) K' l}
  {hμ : ∀ s, ∀ x ∈ fibre μ.M s,
    ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
      IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
        (fibre μ.M s) x F}
  {U : C(points μ.M, points ρ.M)} {G : C(points μ.M, Plane k n)}
  {hG : ∀ q, (G q).toSubmodule = (StableFraming.self _).gaussPlane (fibre μ.M q.1.2) q.1.1}
  {hUG : ∀ q, IsShearable e f (pathStart (markProj π V) (ρ.label (U q))) (G q)}

/-- **Where the plane stays so does the label.** -/
theorem label_shearLabelled_of_eq (q : points μ.M)
    (h : G q = pathStart (markProj π V) (ρ.label (U q))) :
    (shearLabelled he hef ρ μ hμ U G hG hUG).label q = ρ.label (U q) :=
  Continuous.pushLabel_of_fixed (h₁ := shearPath_one ..) (fun τ ↦ by
    rw [h]
    exact shearPath_self ..) _

/-- **The family depends on the members and the source points alone.** -/
theorem shearLabelled_congr
    {hμ' : ∀ s, ∀ x ∈ fibre μ'.M s,
      ∃ F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin (0 + k) → ℝ,
        IsLocalEquationAt (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))))
          (fibre μ'.M s) x F}
    {U' : C(points μ'.M, points ρ'.M)} {G' : C(points μ'.M, Plane k n)}
    {hG' : ∀ q, (G' q).toSubmodule = (StableFraming.self _).gaussPlane (fibre μ'.M q.1.2) q.1.1}
    {hUG' : ∀ q, IsShearable e f (pathStart (markProj π V) (ρ'.label (U' q))) (G' q)}
    (hρ : ρ = ρ') (hμμ : μ = μ')
    (hU : ∀ q q', (q : points μ.M).1 = (q' : points μ'.M).1 → (U q).1 = (U' q').1) :
    shearLabelled he hef ρ μ hμ U G hG hUG = shearLabelled he hef ρ' μ' hμ' U' G' hG' hUG' := by
  subst hρ hμμ
  obtain rfl : U = U' := ContinuousMap.ext fun q ↦ Subtype.ext (hU q q rfl)
  obtain rfl : G = G' := ContinuousMap.ext fun q ↦ Subtype.ext <|
    (ContinuousLinearMap.IsStarProjection.ext_iff (G q).2.1 (G' q).2.1).2
      ((hG q).trans (hG' q).symm)
  rfl

/-- **The family commutes with maps of vertices.** -/
theorem shearLabelled_spatial (φ : Fin (m + 1) → Fin (l + 1))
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
        ((U' q).1.1, ExtSimplex.map φ (U' q).1.2) = (U q').1) :
    (shearLabelled he hef ρ μ hμ U G hG hUG).spatial φ =
      shearLabelled he hef (ρ.spatial φ) (μ.spatial φ) hμ' U' G' hG' hUG' := by
  refine LabelledSimplex.ext_label rfl fun q hq hq' ↦ ?_
  let q₁ : points (μ.spatial φ).M := ⟨q, hq'⟩
  let q₂ : points μ.M := ⟨(q.1, ExtSimplex.map φ q.2), hq⟩
  have hl : (ρ.spatial φ).label (U' q₁) = ρ.label (U q₂) :=
    ρ.label_congr (hU q₁ q₂ rfl)
  have hp : G' q₁ = G q₂ := Subtype.ext <|
    (ContinuousLinearMap.IsStarProjection.ext_iff (G' q₁).2.1 (G q₂).2.1).2
      ((hG' q₁).trans (hG q₂).symm)
  show pushLabel (shearPath e f (pathStart (markProj π V) (ρ.label (U q₂))) (G q₂))
      ((hUG q₂).eq_zero he hef) (shearPath_one ..) (ρ.label (U q₂)) =
    pushLabel (shearPath e f (pathStart (markProj π V) ((ρ.spatial φ).label (U' q₁))) (G' q₁))
      ((hUG' q₁).eq_zero he hef) (shearPath_one ..) ((ρ.spatial φ).label (U' q₁))
  simp only [hl, hp]

end TangleGeneral.Higher
