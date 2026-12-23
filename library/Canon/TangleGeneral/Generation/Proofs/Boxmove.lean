import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.Lemmas.TangleGeneral.VertexHomotopy
import Canon.TangleGeneral.Generation.Proofs.BoxmoveFamily
import Canon.Tangle.Higher.Tang

/-!
# Moving families of framed tangles along the box coordinates

A move of the box coordinates carries a family of framed tangles along: its derivative at a point
is diagonal, so it preserves the base plane and carries every normal plane, at each time of the
framing, by the diagonal positive stretch.

## Main definitions

* `TangleGeneral.Generation.BoxMove.moveTangles`: the family of framed tangles moved.
-/

open CategoryTheory Opposite Simplicial

open scoped ContDiff

noncomputable section

namespace TangleGeneral.Generation

open HigherBord HigherTangle

/-- The diagonal automorphism of a Euclidean space with nonzero entries `w`. -/
def diagEquiv {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, w i ≠ 0) :
    EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => WithLp.toLp 2 fun i => w i * v i
      invFun := fun v => WithLp.toLp 2 fun i => (w i)⁻¹ * v i
      map_add' := fun v u => by
        ext i
        simp [mul_add]
      map_smul' := fun a v => by
        ext i
        simp [mul_left_comm]
      left_inv := fun v => by
        ext i
        simp [hw i]
      right_inv := fun v => by
        ext i
        simp [hw i] }

/-- A diagonal equivalence multiplies the coordinates. -/
@[simp]
theorem diagEquiv_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (v : EuclideanSpace ℝ ι) (i : ι) : diagEquiv w hw v i = w i * v i :=
  rfl

/-- Its inverse divides them. -/
@[simp]
theorem diagEquiv_symm_apply {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (v : EuclideanSpace ℝ ι) (i : ι) : (diagEquiv w hw).symm v i = (w i)⁻¹ * v i :=
  rfl

/-- A diagonal automorphism is the inverse transpose of its inverse. -/
theorem inner_diagEquiv_symm {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, w i ≠ 0)
    (v u : EuclideanSpace ℝ ι) :
    inner ℝ (diagEquiv w hw v) ((diagEquiv w hw).symm u) = inner ℝ v u := by
  simp only [PiLp.inner_apply, diagEquiv_apply, diagEquiv_symm_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [RCLike.inner_apply, RCLike.inner_apply, conj_trivial, conj_trivial]
  field_simp [hw i]

/-- A diagonal automorphism preserves the base plane. -/
theorem map_diagEquiv_basePlane (r e n : ℕ) (w : Fin r ⊕ Fin (e + n) → ℝ) (hw : ∀ i, w i ≠ 0) :
    (basePlane r e n).map (diagEquiv w hw : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) = basePlane r e n := by
  ext v
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩ j
    exact mul_eq_zero_of_right _ (hu j)
  · exact fun hv => ⟨(diagEquiv w hw).symm v, fun j => mul_eq_zero_of_right _ (hv j),
      (diagEquiv w hw).apply_symm_apply v⟩

namespace BoxMove

variable {r n d e l m : ℕ} (φ : BoxMove d l)

/-- The map of `ℝ^r × ℝ^d` along which a move pulls the member over `s` back. -/
def mapV (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    EuclideanSpace ℝ (Fin r ⊕ Fin d) :=
  WithLp.toLp 2
    (Sum.elim (fun i => v (Sum.inl i)) fun j => φ.toFun j s (v (Sum.inr j)))

/-- The entries of the derivative of a move at a point. -/
def stretch (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) : Fin r ⊕ Fin d → ℝ :=
  Sum.elim (fun _ => 1) fun j => deriv (φ.toFun j s) (v (Sum.inr j))

/-- The entries of the derivative of a move are not zero. -/
theorem stretch_ne_zero (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d))
    (i : Fin r ⊕ Fin d) : φ.stretch s v i ≠ 0 := by
  rcases i with i | j
  · exact one_ne_zero
  · exact (φ.deriv_pos j s _).ne'

/-- The fibres of a moved family. -/
theorem fibre_pullback (M : Set (Total r d l)) (s : ExtSimplex l) :
    fibre (φ.pullback ⁻¹' M) s = φ.mapV s ⁻¹' fibre M s :=
  rfl

/-- A move is smooth on each member. -/
theorem contDiff_mapV (s : ExtSimplex l) : ContDiff ℝ ∞ (φ.mapV (r := r) s) := by
  refine contDiff_euclidean.2 fun i => ?_
  rcases i with i | j
  · exact (EuclideanSpace.proj (Sum.inl i) :
      EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] ℝ).contDiff
  · obtain ⟨G, hG, hGφ⟩ := φ.smooth j
    have h : (fun v : EuclideanSpace ℝ (Fin r ⊕ Fin d) => φ.mapV s v (Sum.inr j)) =
        fun v => G (s.1, v (Sum.inr j)) := funext fun v => (hGφ s _).symm
    rw [h]
    exact hG.comp (contDiff_const.prodMk
      (EuclideanSpace.proj (Sum.inr j) : EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] ℝ).contDiff)

/-- The derivative of a move on a member is the diagonal stretch. -/
theorem hasFDerivAt_mapV (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin r ⊕ Fin d)) :
    HasFDerivAt (φ.mapV s) (diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v) :
      EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d)) v := by
  refine hasFDerivWithinAt_univ.1 (hasFDerivWithinAt_euclidean.2 fun i => ?_)
  rw [hasFDerivWithinAt_univ]
  rcases i with i | j
  · exact (EuclideanSpace.proj (Sum.inl i) :
      EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] ℝ).hasFDerivAt.congr_fderiv
        (ContinuousLinearMap.ext fun u => by simp [stretch])
  · exact ((φ.hasDerivAt j s (v (Sum.inr j))).hasFDerivAt.comp v
      (EuclideanSpace.proj (Sum.inr j) :
        EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] ℝ).hasFDerivAt).congr_fderiv
        (ContinuousLinearMap.ext fun u => by simp [stretch, mul_comm])

/-- The tangent space of a moved set is the preimage of the tangent space under the stretch. -/
theorem tangentSpace_preimage_mapV (s : ExtSimplex l) {M : Set (EuclideanSpace ℝ (Fin r ⊕ Fin d))}
    {v : EuclideanSpace ℝ (Fin r ⊕ Fin d)} (hv : φ.mapV s v ∈ M) {c : ℕ}
    {F : EuclideanSpace ℝ (Fin r ⊕ Fin d) → Fin c → ℝ} (hF : IsLocalEquation M (φ.mapV s v) F) :
    tangentSpace (φ.mapV s ⁻¹' M) v = (tangentSpace M (φ.mapV s v)).comap
      (diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v) :
        EuclideanSpace ℝ (Fin r ⊕ Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d)) := by
  have hd := (φ.hasFDerivAt_mapV s v).fderiv
  rw [tangentSpace_preimage_of_transverse (φ.contDiff_mapV s) hv hF, hd]
  · rfl
  · rw [hd, eq_top_iff]
    exact fun u _ =>
      Submodule.mem_sup_left ⟨_, (diagEquiv _ (φ.stretch_ne_zero s v)).apply_symm_apply u⟩

/-- A moved set has local equations. -/
theorem exists_isLocalEquation_preimage_mapV (s : ExtSimplex l)
    {M : Set (EuclideanSpace ℝ (Fin r ⊕ Fin d))} {v : EuclideanSpace ℝ (Fin r ⊕ Fin d)} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin r ⊕ Fin d) → Fin c → ℝ} (hF : IsLocalEquation M (φ.mapV s v) F) :
    IsLocalEquation (φ.mapV s ⁻¹' M) v (F ∘ φ.mapV s) :=
  hF.comp_contDiff (φ.contDiff_mapV s) fun y => by
    obtain ⟨u, hu⟩ := hF.2.1 y
    refine ⟨(diagEquiv _ (φ.stretch_ne_zero s v)).symm u, ?_⟩
    rw [(φ.hasFDerivAt_mapV s v).fderiv, ContinuousLinearEquiv.coe_coe,
      ContinuousLinearEquiv.apply_symm_apply, hu]

/-- A move is continuous in parameter and point together. -/
theorem continuous_mapV {X : Type*} [TopologicalSpace X] {s : X → ExtSimplex l}
    {v : X → EuclideanSpace ℝ (Fin r ⊕ Fin d)} (hs : Continuous s) (hv : Continuous v) :
    Continuous fun x => φ.mapV (s x) (v x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  have hvi : ∀ i, Continuous fun x => v x i := fun i =>
    ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)).comp hv
  rcases i with i | j
  · exact hvi _
  · exact (φ.continuous_toFun j).comp (hs.prodMk (hvi _))

/-- The stretch is continuous in parameter and point together. -/
theorem continuous_stretch {X : Type*} [TopologicalSpace X] {s : X → ExtSimplex l}
    {v : X → EuclideanSpace ℝ (Fin r ⊕ Fin d)} (hs : Continuous s) (hv : Continuous v) :
    Continuous fun x => (diagEquiv (φ.stretch (s x) (v x)) (φ.stretch_ne_zero _ _) :
      EuclideanSpace ℝ (Fin r ⊕ Fin d) →L[ℝ] EuclideanSpace ℝ (Fin r ⊕ Fin d)) := by
  refine continuous_clm_apply.2 fun u => ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => Continuous.mul ?_ continuous_const)
  rcases i with i | j
  · exact continuous_const
  · exact (φ.continuous_deriv j).comp
      (hs.prodMk (((continuous_apply _).comp (PiLp.continuous_ofLp 2 _)).comp hv))

end BoxMove

namespace BoxMove

variable {r n e l m : ℕ} {k k' : Fin (e + n) → ℕ} (φ : BoxMove (e + n) l)

/-- The framing of the member over `s` carried along a move. -/
def moveFraming (σ : TangSimplex r e n k l) (s : ExtSimplex l) :
    Framing (StableFraming.self _) (r + e) (fibre (φ.pullback ⁻¹' σ.M) s) (basePlane r e n) :=
  Framing.ofEuclidean
    (isSubmanifold := fun v hv => by
      obtain ⟨F, hF⟩ := (σ.framing s).exists_isLocalEquation (φ.mapV s v) hv
      exact ⟨_, φ.exists_isLocalEquation_preimage_mapV s hF⟩)
    (toFun := fun v t => RealGrassmannian.mapEquiv
      (diagEquiv (φ.stretch s v.1) (φ.stretch_ne_zero s v.1))
      ((σ.framing s).toFun ⟨φ.mapV s v.1, v.2⟩ t))
    (continuous_toFun := by
      have hv : Continuous fun p : ↥(fibre (φ.pullback ⁻¹' σ.M) s) × unitInterval => p.1.1 :=
        continuous_subtype_val.comp continuous_fst
      exact RealGrassmannian.continuous_mapEquiv_family _
        (φ.continuous_stretch continuous_const hv) ((σ.framing s).continuous_toFun.comp
          (((φ.continuous_mapV continuous_const hv).subtype_mk _).prodMk continuous_snd)))
    (map_zero := fun v => by
      obtain ⟨F, hF⟩ := (σ.framing s).exists_isLocalEquation (φ.mapV s v.1) v.2
      rw [RealGrassmannian.toSubmodule_mapEquiv, (σ.framing s).map_zero_eq]
      change _ = (tangentSpace (φ.mapV s ⁻¹' fibre σ.M s) v.1)ᗮ
      rw [φ.tangentSpace_preimage_mapV s v.2 hF]
      exact (orthogonal_comap_symm (diagEquiv _ (φ.stretch_ne_zero s v.1)).symm _
        (fun x y => inner_diagEquiv_symm _ _ x y) _).symm)
    (map_one := fun v => by
      rw [RealGrassmannian.toSubmodule_mapEquiv, (σ.framing s).map_one,
        map_diagEquiv_basePlane])

/-- The points of a moved family go continuously to those of the family. -/
theorem continuous_mapV_point {M : Set (Total r (e + n) l)} :
    Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
      q.1 ∈ fibre (φ.pullback ⁻¹' M) q.2} × unitInterval =>
        ((⟨(φ.mapV p.1.1.2 p.1.1.1, p.1.1.2), p.1.2⟩ :
          {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l // q.1 ∈ fibre M q.2}),
          p.2) := by
  have hv : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
      q.1 ∈ fibre (φ.pullback ⁻¹' M) q.2} × unitInterval => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact ((((φ.continuous_mapV hv.snd hv.fst).prodMk hv.snd)).subtype_mk _).prodMk continuous_snd

/-- The planes of a moved family depend continuously on point, parameter and time. -/
theorem continuous_moveFraming (σ : TangSimplex r e n k l) :
    Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
      q.1 ∈ fibre (φ.pullback ⁻¹' σ.M) q.2} × unitInterval =>
        RealGrassmannian.mapEquiv
          (diagEquiv (φ.stretch p.1.1.2 p.1.1.1) (φ.stretch_ne_zero p.1.1.2 p.1.1.1))
          ((σ.framing p.1.1.2).toFun ⟨φ.mapV p.1.1.2 p.1.1.1, p.1.2⟩ p.2) := by
  have hv : Continuous fun p : {q : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n)) × ExtSimplex l //
      q.1 ∈ fibre (φ.pullback ⁻¹' σ.M) q.2} × unitInterval => p.1.1 :=
    continuous_subtype_val.comp continuous_fst
  exact RealGrassmannian.continuous_mapEquiv_family _ (φ.continuous_stretch hv.snd hv.fst)
    (σ.continuous_framing.comp φ.continuous_mapV_point)

/-- A family of framed tangles moved along the box coordinates. -/
def moveTangles (σ : TangSimplex r e n k l) : TangSimplex r e n k l where
  toPBordSimplex := φ.moveFamily σ.toPBordSimplex
  framing := φ.moveFraming σ
  continuous_framing := φ.continuous_moveFraming σ

/-- At a point where the stretch is by one factor in all directions, as everywhere for a zoom of
equal sizes without first coordinates, a moved family keeps the planes of the framing. -/
theorem moveTangles_toFun_of_stretch_eq (σ : TangSimplex r e n k l) (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin r ⊕ Fin (e + n))) (hv : φ.mapV s v ∈ fibre σ.M s) {a : ℝ}
    (ha : ∀ i, φ.stretch s v i = a) (t : unitInterval) :
    ((φ.moveTangles σ).framing s).toFun ⟨v, hv⟩ t = (σ.framing s).toFun ⟨φ.mapV s v, hv⟩ t := by
  refine RealGrassmannian.eq_of_toSubmodule_eq ((RealGrassmannian.toSubmodule_mapEquiv
    (diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v)) _).trans (Submodule.ext fun u => ?_))
  have hsc : ∀ w, diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v) w = a • w := fun w => by
    ext i
    simp [ha i]
  rw [Submodule.mem_map]
  constructor
  · rintro ⟨w, hw, rfl⟩
    simpa [hsc] using Submodule.smul_mem _ a hw
  · intro hu
    refine ⟨(diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v)).symm u, ?_,
      (diagEquiv _ (φ.stretch_ne_zero s v)).apply_symm_apply u⟩
    have h2 : (diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v)).symm u = a⁻¹ • u := by
      ext i
      simp [ha i]
    rw [h2]
    exact Submodule.smul_mem _ _ hu

/-- Moves of tangles commute with the spatial structure maps. -/
theorem moveTangles_spatial (f : Fin (m + 1) → Fin (l + 1)) (σ : TangSimplex r e n k l) :
    (φ.moveTangles σ).spatial f = (φ.spatial f).moveTangles (σ.spatial f) :=
  TangSimplex.ext_framing (φ.moveFamily_spatial f σ.toPBordSimplex) fun _ _ _ _ _ => rfl

/-- Moves of tangles commute with the selection of intervals. -/
theorem moveTangles_reindex (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))
    (σ : TangSimplex r e n k l) :
    (φ.moveTangles σ).reindex g = φ.moveTangles (σ.reindex g) :=
  TangSimplex.ext_framing (φ.moveFamily_reindex g σ.toPBordSimplex) fun _ _ _ _ _ => rfl

/-- A move that changes no coordinate changes no family. -/
theorem moveTangles_of_forall_eq (h : ∀ i s t, φ.toFun i s t = t) (σ : TangSimplex r e n k l) :
    φ.moveTangles σ = σ := by
  have hfun : ∀ i s, φ.toFun i s = fun t => t := fun i s => funext (h i s)
  have hinv : ∀ i s u, φ.inv i s u = u := fun i s u => (h i s _).symm.trans (φ.toFun_inv i s u)
  refine TangSimplex.ext_framing (PBordSimplex.ext (funext fun i => IntSimplex.ext
    (funext fun j => funext fun s => hinv i s _) (funext fun j => funext fun s => hinv i s _))
      (Set.ext fun x => ?_)) fun s v hv hv' t => ?_
  · change φ.pullback x ∈ σ.M ↔ x ∈ σ.M
    simp [pullback, h]
  · have h0 : φ.mapV s v = v := by
      ext i
      rcases i with i | j
      · rfl
      · exact h j s _
    have h1 : ∀ u, diagEquiv (φ.stretch s v) (φ.stretch_ne_zero s v) u = u := fun u => by
      ext i
      rcases i with i | j <;> simp [stretch, hfun]
    change RealGrassmannian.mapEquiv _ ((σ.framing s).toFun ⟨φ.mapV s v, _⟩ t) = _
    rw [RealGrassmannian.mapEquiv_of_forall_apply_eq _ h1]
    exact σ.framing_congr_point s h0 _ hv' t

end BoxMove

end TangleGeneral.Generation
