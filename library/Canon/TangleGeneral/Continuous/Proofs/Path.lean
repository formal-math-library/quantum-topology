import Canon.Lemmas.Bordism.Higher.GaussStructure
import Canon.Lemmas.TangleGeneral.PlanePush
import Canon.Tangle.Higher.Framing
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.InclChart
import Canon.Lemmas.TangleGeneral.PlaneTopology
import Mathlib.Topology.UnitInterval

/-!
# Paths of planes carried by the points of a continuous family of tangles

The label at a point of a member of a continuous family of tangles in `ℝ^k × ℝ^n` contains a
path of `k`-planes from the normal plane, whose end lies over the label.  Such paths follow the
changes of the members and keep their ends: under a rescaling of the coordinates by factors
fading to one along the path, and under a change of the tangent space by an idempotent map,
injective on the old one, by first running backwards along the segment of maps between it and
the identity.

## Main definitions and results

* `TangleGeneral.Continuous.toEuclid d`: times as vectors of the Euclidean space.
* `TangleGeneral.Continuous.Plane k n`, `PlanePath k n`: the planes and their paths.
* `TangleGeneral.Continuous.IsPlanePath W γ`: the paths starting at the plane normal to `W`.
* `TangleGeneral.Continuous.scalePath a γ`: the path rescaled, less and less towards its end.
* `TangleGeneral.Continuous.followPath γ L h`: the path following a map of tangent spaces.
-/

open HigherBord HigherTangle Filter ContinuousLinearMap
open scoped Topology unitInterval

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Continuous

/-- The times of a point of `ℝ^∞ × ℝ^d`, as a vector of the Euclidean space. -/
def toEuclid (d : ℕ) :
    Canon.Bordism.Ambient d →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  (euclid 0 d).toContinuousLinearMap.comp (Canon.Bordism.projLinear d 0)

/-- A vector of the Euclidean space, as a point of `ℝ^∞ × ℝ^d` without heights. -/
def ofEuclid (d : ℕ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] Canon.Bordism.Ambient d :=
  (Canon.Bordism.inclLinear d 0).comp (euclid 0 d).symm.toContinuousLinearMap

/-- The vector of the times of a vector is the vector. -/
theorem toEuclid_ofEuclid {d : ℕ} (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    toEuclid d (ofEuclid d v) = v := by
  change euclid 0 d (Canon.Bordism.projLinear d 0
    (Canon.Bordism.inclLinear d 0 ((euclid 0 d).symm v))) = v
  rw [Canon.Bordism.projLinear_inclLinear, ContinuousLinearEquiv.apply_symm_apply]

/-- A point without heights is determined by the vector of its times. -/
theorem ofEuclid_toEuclid {d : ℕ} {e : Canon.Bordism.Ambient d} (he : e.1 = 0) :
    ofEuclid d (toEuclid d e) = e := by
  change Canon.Bordism.inclLinear d 0 ((euclid 0 d).symm (euclid 0 d
    (Canon.Bordism.projLinear d 0 e))) = e
  rw [ContinuousLinearEquiv.symm_apply_apply]
  refine Prod.ext (funext fun j ↦ ?_) rfl
  simpa [Canon.Bordism.inclLinear] using (congrFun he j).symm

/-- The coordinates of the vector of the times. -/
theorem toEuclid_apply_inr {d : ℕ} (e : Canon.Bordism.Ambient d) (i : Fin d) :
    toEuclid d e (Sum.inr i) = e.2 i :=
  rfl

/-- The coordinates are rescaled: a diagonal map of the Euclidean space. -/
def scaleEuclid {d : ℕ} (a : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin 0 ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin d) :=
  (euclid 0 d).toContinuousLinearMap.comp
    (((ContinuousLinearMap.fst ℝ _ _).prod (ContinuousLinearMap.pi fun i ↦
      a i • (ContinuousLinearMap.proj i).comp (ContinuousLinearMap.snd ℝ _ _))).comp
      (euclid 0 d).symm.toContinuousLinearMap)

/-- The rescaled coordinates. -/
theorem scaleEuclid_apply_inr {d : ℕ} (a : Fin d → ℝ)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) (i : Fin d) :
    scaleEuclid a v (Sum.inr i) = a i * v (Sum.inr i) :=
  rfl

/-- Rescaling by one changes nothing. -/
theorem scaleEuclid_one {d : ℕ} (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)) :
    scaleEuclid 1 v = v := by
  ext (i | i)
  · exact i.elim0
  · rw [scaleEuclid_apply_inr, Pi.one_apply, one_mul]

/-- Rescaling by nonzero factors is injective. -/
theorem eq_zero_of_scaleEuclid_eq_zero {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, a i ≠ 0)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin d)} (hv : scaleEuclid a v = 0) : v = 0 := by
  ext (i | i)
  · exact i.elim0
  · have h := scaleEuclid_apply_inr a v i
    rw [hv] at h
    exact (mul_eq_zero.1 h.symm).resolve_left (ha i)

/-- The rescaling depends continuously on the factors. -/
theorem continuous_scaleEuclid {d : ℕ} : Continuous (scaleEuclid (d := d)) := by
  refine continuous_clm_apply.2 fun v ↦ (euclid 0 d).continuous.comp ?_
  exact continuous_const.prodMk (continuous_pi fun i ↦ (continuous_apply i).mul continuous_const)

variable {k n : ℕ}

/-- The `k`-planes of `ℝ^k × ℝ^n`. -/
abbrev Plane (k n : ℕ) : Type :=
  RealGrassmannian (0 + k) (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))

/-- A path of `k`-planes of `ℝ^k × ℝ^n`. -/
abbrev PlanePath (k n : ℕ) : Type :=
  C(I, Plane k n)

/-- A path of planes is admissible for a tangent space when it starts at the orthogonal complement
of the tangent space. -/
def IsPlanePath (W : Submodule ℝ (Canon.Bordism.Ambient (k + n))) (γ : PlanePath k n) : Prop :=
  (γ 0).toSubmodule = (W.map (toEuclid (k + n)).toLinearMap)ᗮ

/-- The complement of an admissible path at its start is the tangent space. -/
theorem IsPlanePath.start_apply_eq_zero {W : Submodule ℝ (Canon.Bordism.Ambient (k + n))}
    {γ : PlanePath k n} (h : IsPlanePath W γ) {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} :
    (γ 0).1 v = 0 ↔ v ∈ W.map (toEuclid (k + n)).toLinearMap := by
  obtain ⟨K, hK, hPK⟩ := isStarProjection_iff_eq_starProjection.1 (γ 0).2.1
  have hKe : K = (W.map (toEuclid (k + n)).toLinearMap)ᗮ := by
    rw [← h, RealGrassmannian.toSubmodule, hPK, Submodule.range_starProjection]
  rw [hPK, Submodule.starProjection_apply_eq_zero_iff, hKe, Submodule.orthogonal_orthogonal]

/-- The factors of a rescaling, fading to one with the time. -/
def scaleFactors {d : ℕ} (a : Fin d → ℝ) (τ : I) : Fin d → ℝ :=
  fun i ↦ (1 - (τ : ℝ)) * a i + τ

/-- Factors fading from positive ones are not zero. -/
theorem scaleFactors_ne_zero {d : ℕ} {a : Fin d → ℝ} (ha : ∀ i, 0 < a i) (τ : I) (i : Fin d) :
    scaleFactors a τ i ≠ 0 := by
  refine ne_of_gt ?_
  rcases τ.2.1.lt_or_eq with h | h
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 τ.2.2) (ha i).le) h
  · simpa [scaleFactors, ← h] using ha i

/-- A path rescaled by factors fading to one; kept unless all factors are positive. -/
def scalePath (a : Fin (k + n) → ℝ) (γ : PlanePath k n) : PlanePath k n :=
  open scoped Classical in
  if ha : ∀ i, 0 < a i then
    ⟨fun τ ↦ pushPlane (scaleEuclid (scaleFactors a τ)) (γ τ) fun _ _ ↦
        eq_zero_of_scaleEuclid_eq_zero (scaleFactors_ne_zero ha τ),
      continuous_pushPlane (continuous_scaleEuclid.comp (continuous_pi fun _ ↦
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          continuous_subtype_val)) γ.continuous _⟩
  else γ

/-- The rescaled path at a time. -/
theorem scalePath_apply {a : Fin (k + n) → ℝ} (ha : ∀ i, 0 < a i) (γ : PlanePath k n) (τ : I) :
    scalePath a γ τ = pushPlane (scaleEuclid (scaleFactors a τ)) (γ τ) fun _ _ ↦
      eq_zero_of_scaleEuclid_eq_zero (scaleFactors_ne_zero ha τ) := by
  rw [scalePath, dif_pos ha]
  rfl

/-- Rescaling by one changes nothing. -/
theorem scalePath_one (γ : PlanePath k n) : scalePath 1 γ = γ :=
  ContinuousMap.ext fun τ ↦ by
    rw [scalePath_apply (a := 1) fun _ ↦ one_pos]
    refine pushPlane_of_fixed _ _ fun v _ ↦ ?_
    rw [show scaleFactors (1 : Fin (k + n) → ℝ) τ = 1 from funext fun i ↦ by simp [scaleFactors]]
    exact scaleEuclid_one v

/-- Rescaling keeps the end of a path. -/
theorem scalePath_end (a : Fin (k + n) → ℝ) (γ : PlanePath k n) : scalePath a γ 1 = γ 1 := by
  by_cases ha : ∀ i, 0 < a i
  · rw [scalePath_apply ha]
    refine pushPlane_of_fixed _ _ fun v _ ↦ ?_
    rw [show scaleFactors a 1 = 1 from funext fun i ↦ by simp [scaleFactors]]
    exact scaleEuclid_one v
  · rw [scalePath, dif_neg ha]

/-- Rescaled admissible paths are admissible for the rescaled tangent space. -/
theorem IsPlanePath.scalePath {W : Submodule ℝ (Canon.Bordism.Ambient (k + n))}
    {γ : PlanePath k n} (h : IsPlanePath W γ) {a : Fin (k + n) → ℝ} (ha : ∀ i, 0 < a i)
    {T : Canon.Bordism.Ambient (k + n) →ₗ[ℝ] Canon.Bordism.Ambient (k + n)}
    (hT : ∀ v, toEuclid (k + n) (T v) = scaleEuclid a (toEuclid (k + n) v)) :
    IsPlanePath (W.map T) (Continuous.scalePath a γ) := by
  change (Continuous.scalePath a γ 0).toSubmodule = _
  rw [scalePath_apply ha, toSubmodule_pushPlane, h, Submodule.orthogonal_orthogonal,
    ← Submodule.map_comp, ← Submodule.map_comp,
    show scaleFactors a 0 = a from funext fun i ↦ by simp [scaleFactors]]
  congr 2
  exact LinearMap.ext fun v ↦ (hT v).symm

/-- Rescalings of paths are jointly continuous where the factors are positive. -/
theorem continuous_scalePath {X : Type*} [TopologicalSpace X] {a : X → Fin (k + n) → ℝ}
    {γ : X → PlanePath k n} (hac : Continuous a) (ha : ∀ x i, 0 < a x i) (hγ : Continuous γ) :
    Continuous fun x ↦ scalePath (a x) (γ x) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  refine (continuous_pushPlane (L := fun p : X × I ↦ scaleEuclid (scaleFactors (a p.1) p.2))
    (P := fun p : X × I ↦ γ p.1 p.2) (continuous_scaleEuclid.comp (continuous_pi fun i ↦
      ((continuous_const.sub (continuous_subtype_val.comp continuous_snd)).mul
        ((continuous_apply i).comp (hac.comp continuous_fst))).add
          (continuous_subtype_val.comp continuous_snd)))
    (continuous_eval.comp ((hγ.comp continuous_fst).prodMk continuous_snd))
    fun p _ _ ↦ eq_zero_of_scaleEuclid_eq_zero (scaleFactors_ne_zero (ha p.1) p.2)).congr
      fun p ↦ ?_
  exact (scalePath_apply (ha p.1) (γ p.1) p.2).symm

/-! ### Following a map of tangent spaces -/

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- How far a map is from the identity on the complement of a plane. -/
def defect (L : V →L[ℝ] V) (P : V →L[ℝ] V) : V →L[ℝ] V :=
  (L - 1).comp (1 - P)

/-- The share of the defect used at a time. -/
def share (E : V →L[ℝ] V) (τ : I) : ℝ :=
  max 0 (1 - (τ : ℝ) / min (1 / 2) ‖E‖)

/-- The time in the old path. -/
def oldTime (E : V →L[ℝ] V) (τ : I) : I :=
  Set.projIcc 0 1 zero_le_one (((τ : ℝ) - min (1 / 2) ‖E‖) / (1 - min (1 / 2) ‖E‖))

/-- The share lies between zero and one. -/
theorem share_mem (E : V →L[ℝ] V) (τ : I) : share E τ ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _, max_le zero_le_one (sub_le_self _
    (div_nonneg τ.2.1 (le_min (by norm_num) (norm_nonneg _))))⟩

/-- At time zero all the defect is used. -/
theorem share_zero (E : V →L[ℝ] V) : share E 0 = 1 := by
  simp [share]

/-- At time zero the old path has not begun. -/
theorem oldTime_zero (E : V →L[ℝ] V) : oldTime E 0 = 0 :=
  Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg
    (by simp) (by linarith [min_le_left (1 / 2 : ℝ) ‖E‖]))

/-- The used defect vanishes at time one, and the old path has ended. -/
theorem share_smul_one (E : V →L[ℝ] V) : share E 1 • E = 0 ∧ oldTime E 1 = 1 := by
  have h : (0 : ℝ) < 1 - min (1 / 2) ‖E‖ := by linarith [min_le_left (1 / 2 : ℝ) ‖E‖]
  refine ⟨?_, Set.projIcc_of_right_le _ ((le_div_iff₀ h).2 (by simp))⟩
  rcases eq_or_ne E 0 with rfl | hE
  · simp
  · have hpos : 0 < min (1 / 2 : ℝ) ‖E‖ := lt_min (by norm_num) (norm_pos_iff.2 hE)
    rw [share, max_eq_left, zero_smul]
    rw [sub_nonpos, Set.Icc.coe_one, one_le_div hpos]
    linarith [min_le_left (1 / 2 : ℝ) ‖E‖]

/-- While a part of the defect is used the old path has not begun. -/
theorem oldTime_eq_zero {E : V →L[ℝ] V} {τ : I} (h : share E τ • E ≠ 0) : oldTime E τ = 0 := by
  obtain ⟨hs, hE⟩ := smul_ne_zero_iff.1 h
  have hpos : 0 < min (1 / 2 : ℝ) ‖E‖ := lt_min (by norm_num) (norm_pos_iff.2 hE)
  refine Set.projIcc_of_le_left _ (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ?_)
    (by linarith [min_le_left (1 / 2 : ℝ) ‖E‖]))
  by_contra hlt
  exact hs (max_eq_left (sub_nonpos.2 ((one_le_div hpos).2 (not_le.1 hlt).le)))

/-- The used defect is jointly continuous. -/
theorem continuous_share_smul {X : Type*} [TopologicalSpace X] {E : X → V →L[ℝ] V}
    {τ : X → I} (hE : Continuous E) (hτ : Continuous τ) :
    Continuous fun x ↦ share (E x) (τ x) • E x := by
  have hle : ∀ x, ‖share (E x) (τ x) • E x‖ ≤ ‖E x‖ := fun x ↦ by
    rw [norm_smul, Real.norm_of_nonneg (share_mem _ _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (share_mem _ _).2
  refine continuous_iff_continuousAt.2 fun x₀ ↦ ?_
  rcases eq_or_ne (E x₀) 0 with h | h
  · change Tendsto _ _ (𝓝 (share (E x₀) (τ x₀) • E x₀))
    rw [h, smul_zero]
    exact squeeze_zero_norm hle (by simpa [h] using (hE.tendsto x₀).norm)
  · have hpos : 0 < min (1 / 2 : ℝ) ‖E x₀‖ := lt_min (by norm_num) (norm_pos_iff.2 h)
    exact ((continuous_const.max continuous_id).continuousAt.comp (continuousAt_const.sub
      ((continuous_subtype_val.comp hτ).continuousAt.div
        (continuous_const.min hE.norm).continuousAt hpos.ne'))).smul hE.continuousAt

/-- The old time is jointly continuous. -/
theorem continuous_oldTime {X : Type*} [TopologicalSpace X] {E : X → V →L[ℝ] V}
    {τ : X → I} (hE : Continuous E) (hτ : Continuous τ) :
    Continuous fun x ↦ oldTime (E x) (τ x) :=
  continuous_projIcc.comp (((continuous_subtype_val.comp hτ).sub
    (continuous_const.min hE.norm)).div (continuous_const.sub (continuous_const.min hE.norm))
      fun x ↦ by linarith [min_le_left (1 / 2 : ℝ) ‖E x‖])

variable {γ : PlanePath k n} {L : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
  EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}

/-- The maps used along the followed path are injective on the complements of the planes. -/
theorem injective_followMap (hL : IsIdempotentElem L)
    (h : ∀ v, (γ 0).1 v = 0 → L v = 0 → v = 0) (τ : I)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))
    (hv : (γ (oldTime (defect L (γ 0).1) τ)).1 v = 0)
    (h0 : (1 + share (defect L (γ 0).1) τ • defect L (γ 0).1) v = 0) : v = 0 := by
  set E := defect L (γ 0).1
  by_cases hs : share E τ • E = 0
  · rwa [hs, add_zero, one_apply_eq_self] at h0
  · rw [oldTime_eq_zero hs] at hv
    set r := share E τ
    have hEv : E v = L v - v := by
      change (L - 1) ((1 - (γ 0).1) v) = L v - v
      rw [sub_apply, sub_apply, one_apply_eq_self, hv, sub_zero, one_apply_eq_self]
    rw [add_apply, one_apply_eq_self, smul_apply, hEv] at h0
    have h1 := congrArg L h0
    rw [map_add, map_smul, map_sub, show L (L v) = L v from DFunLike.congr_fun hL.eq v, sub_self,
      smul_zero, add_zero, map_zero] at h1
    exact h v hv h1

/-- The path following an idempotent map of tangent spaces that is injective on the complement of
its start: it first runs backwards along the segment from the identity to the map. -/
def followPath (γ : PlanePath k n) (L : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
    EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (hL : IsIdempotentElem L)
    (h : ∀ v, (γ 0).1 v = 0 → L v = 0 → v = 0) : PlanePath k n :=
  ⟨fun τ ↦ pushPlane (1 + share (defect L (γ 0).1) τ • defect L (γ 0).1)
      (γ (oldTime (defect L (γ 0).1) τ)) (injective_followMap hL h τ),
    continuous_pushPlane
      (continuous_const.add (continuous_share_smul continuous_const continuous_id))
      (γ.continuous.comp (continuous_oldTime continuous_const continuous_id))
      (injective_followMap hL h)⟩

/-- Where the map fixes the complement of the start, the followed path is the path. -/
theorem followPath_of_fixed (hL : IsIdempotentElem L)
    (h : ∀ v, (γ 0).1 v = 0 → L v = 0 → v = 0) (hfix : ∀ v, (γ 0).1 v = 0 → L v = v) :
    followPath γ L hL h = γ := by
  have hE : defect L (γ 0).1 = 0 := ContinuousLinearMap.ext fun v ↦ by
    change (L - 1) ((1 - (γ 0).1) v) = 0
    rw [sub_apply, hfix _ (by
      change (γ 0).1 (v - (γ 0).1 v) = 0
      rw [map_sub, show (γ 0).1 ((γ 0).1 v) = (γ 0).1 v from
        DFunLike.congr_fun (γ 0).2.1.isIdempotentElem.eq v, sub_self]), one_apply_eq_self, sub_self]
  refine ContinuousMap.ext fun τ ↦ ?_
  have hτ : oldTime (defect L (γ 0).1) τ = τ := by
    simp [oldTime, hE, Set.projIcc_val]
  change pushPlane (1 + share (defect L (γ 0).1) τ • defect L (γ 0).1)
    (γ (oldTime (defect L (γ 0).1) τ)) (injective_followMap hL h τ) = γ τ
  refine (pushPlane_of_fixed _ _ fun v _ ↦ ?_).trans (congrArg γ hτ)
  rw [hE, smul_zero, add_zero, one_apply_eq_self]

/-- The followed path ends where the path ends. -/
theorem followPath_end (hL : IsIdempotentElem L) (h : ∀ v, (γ 0).1 v = 0 → L v = 0 → v = 0) :
    followPath γ L hL h 1 = γ 1 := by
  obtain ⟨h0, h1⟩ := share_smul_one (defect L (γ 0).1)
  change pushPlane (1 + share (defect L (γ 0).1) 1 • defect L (γ 0).1)
    (γ (oldTime (defect L (γ 0).1) 1)) (injective_followMap hL h 1) = γ 1
  rw [pushPlane_of_fixed _ _ fun v _ ↦ by rw [h0, add_zero, one_apply_eq_self], h1]

/-- The followed path is admissible for the new tangent space. -/
theorem IsPlanePath.followPath {W W' : Submodule ℝ (Canon.Bordism.Ambient (k + n))}
    (hγ : IsPlanePath W γ) (hL : IsIdempotentElem L)
    (h : ∀ v, (γ 0).1 v = 0 → L v = 0 → v = 0)
    (hW : (W.map (toEuclid (k + n)).toLinearMap).map L.toLinearMap =
      W'.map (toEuclid (k + n)).toLinearMap) :
    IsPlanePath W' (Continuous.followPath γ L hL h) := by
  change (pushPlane (1 + share (defect L (γ 0).1) 0 • defect L (γ 0).1)
    (γ (oldTime (defect L (γ 0).1) 0)) (injective_followMap hL h 0)).toSubmodule = _
  rw [toSubmodule_pushPlane, share_zero, one_smul, oldTime_zero, hγ,
    Submodule.orthogonal_orthogonal, ← hW]
  congr 1
  ext w
  have he : ∀ v ∈ W.map (toEuclid (k + n)).toLinearMap,
      (1 + defect L (γ 0).1) v = L v := fun v hv ↦ by
    change v + (L - 1) ((1 - (γ 0).1) v) = L v
    rw [sub_apply, sub_apply, one_apply_eq_self, hγ.start_apply_eq_zero.2 hv,
      sub_zero, one_apply_eq_self, add_sub_cancel]
  exact ⟨fun ⟨v, hv, e⟩ ↦ ⟨v, hv, (he v hv).symm.trans e⟩,
    fun ⟨v, hv, e⟩ ↦ ⟨v, hv, (he v hv).trans e⟩⟩

/-- Followed paths are jointly continuous. -/
theorem continuous_followPath {X : Type*} [TopologicalSpace X] {γ : X → PlanePath k n}
    {L : X → EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ] EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))}
    (hγc : Continuous γ) (hLc : Continuous L) (hL : ∀ x, IsIdempotentElem (L x))
    (h : ∀ x v, (γ x 0).1 v = 0 → L x v = 0 → v = 0) :
    Continuous fun x ↦ followPath (γ x) (L x) (hL x) (h x) := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  have hE : Continuous fun p : X × I ↦ defect (L p.1) (γ p.1 0).1 :=
    ((hLc.sub continuous_const).clm_comp (continuous_const.sub (continuous_subtype_val.comp
      ((continuous_eval_const (0 : I)).comp hγc)))).comp continuous_fst
  exact continuous_pushPlane (continuous_const.add (continuous_share_smul hE continuous_snd))
    (continuous_eval.comp ((hγc.comp continuous_fst).prodMk (continuous_oldTime hE continuous_snd)))
    fun p ↦ injective_followMap (hL p.1) (h p.1) p.2

end TangleGeneral.Continuous
