import Canon.Lemmas.Bordism.Higher.TangentPreimage
import Canon.TangleGeneral.Continuous.Proofs.Marked.Member
import Canon.TangleGeneral.Continuous.Proofs.PushLabel
import Canon.TangleGeneral.Generation.Proofs.TurnCells.MoveFraming
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Marked tangles pulled back along isotopies into other boxes

An isotopy of the positions pulls a family of tangles with labels back into any boxes whose moved
points lie in the boxes of the family, as soon as the result is cut submersively.  The paths of
planes follow the differentials of the inverse stages, run back to the identity, and values follow
a continuous map of values chosen at each point.

## Main definitions

* `TangleGeneral.Generation.AmbientMove.moveInto`: the family of bordisms in the new boxes.
* `TangleGeneral.Generation.AmbientMove.backMaps`: the maps of tangent vectors along which labels
  follow.
* `TangleGeneral.Generation.AmbientMove.moveLabelled`: the family with labels.

## Main results

* `TangleGeneral.Generation.AmbientMove.moveLabelled_spatial`: naturality in the simplex.
-/

open Set HigherBord HigherTangle
open TangleGeneral.Continuous (Plane pushPath pushLabel markProj changeValue)
open TangleGeneral.Labels (LabelledSimplex PathSpace pathStart points)
open scoped ContDiff Topology

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Generation.AmbientMove

variable {k n d l m : ℕ}

section Bordism

variable (φ : AmbientMove 0 d l) {K K' : Fin d → ℕ}

/-- The points of a family pulled back by the isotopy are cut submersively by new intervals. -/
def IsCutInto (ρ : PBordSimplex 0 n d K l) (J : ∀ i, IntSimplex (K' i) l) : Prop :=
  ∀ i j, ∀ x : Total 0 d l, φ.pullback x ∈ ρ.M → x.2 ∈ boxFamily J → (J i).a j x.2.2 ≤ x.2.1 i →
    x.2.1 i ≤ (J i).b j x.2.2 →
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (φ.pullback ⁻¹' ρ.M)) (cutProj 0 d l i)
      (Submodule.prod ⊤ (simplexDirection l)) x.toAmbient

/-- A pullback of a family of bordisms is submersive to the simplex. -/
theorem isSubmersiveOnAt_pullback (ρ : PBordSimplex 0 n d K l) {x : Total 0 d l}
    (hx : φ.pullback x ∈ ρ.M) :
    IsSubmersiveOnAt (n + l) (Total.toAmbient '' (φ.pullback ⁻¹' ρ.M)) (simplexProj 0 d l)
      (simplexDirection l) x.toAmbient := by
  obtain ⟨Ψ, Φ, hΨ, hΦ, hΨΦ, hΦΨ, hsimp, hval, himg⟩ := φ.exists_ambient
  have hd : ∀ v, fderiv ℝ Ψ x.toAmbient (fderiv ℝ Φ (Ψ x.toAmbient) v) = v := fun v => by
    have h := fderiv_comp (Ψ x.toAmbient) ((hΨ.differentiable (by simp)) _)
      ((hΦ.differentiable (by simp)) (Ψ x.toAmbient))
    rw [hΦΨ, show Ψ ∘ Φ = id from funext hΨΦ, fderiv_id] at h
    exact (DFunLike.congr_fun h v).symm
  have hp : ∀ v, simplexProj 0 d l (fderiv ℝ Ψ x.toAmbient v) = simplexProj 0 d l v := fun v => by
    let π : HigherBord.Ambient 0 d l →L[ℝ] (Fin (l + 1) → ℝ) :=
      (ContinuousLinearMap.snd ℝ _ _).comp (ContinuousLinearMap.snd ℝ _ _)
    have h : HasFDerivAt (π ∘ Ψ) (π.comp (fderiv ℝ Ψ x.toAmbient)) x.toAmbient :=
      π.hasFDerivAt.comp x.toAmbient (hΨ.differentiable (by simp) _).hasFDerivAt
    rw [show π ∘ Ψ = π from funext hsimp] at h
    exact DFunLike.congr_fun (h.unique π.hasFDerivAt) v
  rw [himg]
  refine IsSubmersiveOnAt.preimage_of_lift hΨ (fun v => ⟨_, hd v, ?_⟩) hp
    (by rw [hval]; exact ρ.submersion _ hx)
  conv_rhs => rw [← hd v]
  exact (hp _).symm

/-- **A family of bordisms pulled back into new boxes.** -/
def moveInto (ρ : PBordSimplex 0 n d K l) (J : ∀ i, IntSimplex (K' i) l)
    (hJ : ∀ x : Total 0 d l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ J) : PBordSimplex 0 n d K' l where
  I := J
  M := φ.pullback ⁻¹' ρ.M ∩ Prod.snd ⁻¹' boxFamily J
  subset_box _ hx := hx.2
  isBounded := (Set.toFinite _).isBounded
  isClosed x hx hbox :=
    ⟨ρ.isClosed _ (φ.continuous_pullback.closure_preimage_subset ρ.M
      (closure_mono inter_subset_left hx)) (hJ x hbox), hbox⟩
  proper _ hK hKc := isCompact_inter_preimage_of_isBounded (Set.toFinite _).isBounded
    (fun x hx hbox => ⟨ρ.isClosed _ (φ.continuous_pullback.closure_preimage_subset ρ.M
      (closure_mono inter_subset_left hx)) (hJ x hbox), hbox⟩) hK hKc
  submersion x hx := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 J
    rw [Total.image_inter_box _ J hW]
    exact (φ.isSubmersiveOnAt_pullback ρ hx.1).inter_open hWo ((hW x).2 hx.2)
  cut_submersive i j x hx h₁ h₂ := by
    obtain ⟨W, hWo, hW⟩ := exists_isOpen_ambient_box 0 J
    rw [Total.image_inter_box _ J hW]
    exact (hcut i j x hx.1 hx.2 h₁ h₂).inter_open hWo ((hW x).2 hx.2)

end Bordism

variable (φ : AmbientMove 0 (k + n) l)

/-- The differential of the inverse of the stage left to run, at a point of the moved family. -/
def backMaps (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :
    C(unitInterval, EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) →L[ℝ]
      EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
  ⟨fun τ => fderiv ℝ (φ.invFun s (1 - τ)) (φ.toFun s (1 - τ) v), by
    obtain ⟨H, hH, hHφ⟩ := φ.smooth_inv
    have hp : Continuous fun τ : unitInterval => (s.1, (1 - τ : ℝ), φ.toFun s (1 - τ) v) :=
      continuous_const.prodMk ((continuous_const.sub continuous_subtype_val).prodMk
        (φ.continuous_toFun.comp (continuous_const.prodMk
          ((continuous_const.sub continuous_subtype_val).prodMk continuous_const))))
    refine (((hH.continuous_fderiv (by simp)).comp hp).clm_comp
      (continuous_const (y := (ContinuousLinearMap.inr ℝ (Fin (l + 1) → ℝ) _).comp
        (ContinuousLinearMap.inr ℝ ℝ _)))).congr fun τ => ?_
    refine (HasFDerivAt.fderiv ?_).symm
    rw [← funext (hHφ s (1 - τ))]
    exact (hH.differentiable (by simp) _).hasFDerivAt.comp _
      ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
      |>.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)⟩

/-- They are injective. -/
theorem eq_zero_of_backMaps_eq_zero (s : ExtSimplex l)
    (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) (τ : unitInterval) (u)
    (h : φ.backMaps s v τ u = 0) :
    u = 0 := by
  have h' := φ.fderiv_apply_fderiv_inv s (1 - (τ : ℝ)) v u
  rw [show fderiv ℝ (φ.invFun s (1 - τ)) (φ.toFun s (1 - τ) v) u = 0 from h, _root_.map_zero] at h'
  exact h'.symm

/-- They end at the identity. -/
theorem backMaps_one (s : ExtSimplex l) (v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :
    φ.backMaps s v 1 = 1 := by
  show fderiv ℝ (φ.invFun s (1 - ((1 : unitInterval) : ℝ))) _ = 1
  rw [Set.Icc.coe_one, sub_self, show φ.invFun s 0 = id from
    funext fun u => by simpa [φ.map_zero] using φ.left_inv s 0 u, fderiv_id]
  rfl

/-- They are continuous in parameter, point and time together. -/
theorem continuous_backMaps :
    Continuous fun p : (ExtSimplex l × EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) × unitInterval =>
      φ.backMaps p.1.1 p.1.2 p.2 := by
  obtain ⟨H, hH, hHφ⟩ := φ.smooth_inv
  have ht : Continuous fun p :
      (ExtSimplex l × EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) × unitInterval =>
      (1 - p.2 : ℝ) := continuous_const.sub (continuous_subtype_val.comp continuous_snd)
  have hp : Continuous fun p :
      (ExtSimplex l × EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) × unitInterval =>
      (p.1.1.1, (1 - p.2 : ℝ), φ.toFun p.1.1 (1 - p.2) p.1.2) :=
    (continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk (ht.prodMk
      (φ.continuous_toFun.comp ((continuous_fst.comp continuous_fst).prodMk
        (ht.prodMk (continuous_snd.comp continuous_fst)))))
  refine (((hH.continuous_fderiv (by simp)).comp hp).clm_comp
    (continuous_const (y := (ContinuousLinearMap.inr ℝ (Fin (l + 1) → ℝ) _).comp
      (ContinuousLinearMap.inr ℝ ℝ _)))).congr fun p => ?_
  refine (HasFDerivAt.fderiv ?_).symm
  rw [← funext (hHφ p.1.1 (1 - p.2))]
  exact (hH.differentiable (by simp) _).hasFDerivAt.comp _
    ((hasFDerivAt_const _ _).prodMk ((hasFDerivAt_const _ _).prodMk (hasFDerivAt_id _)))
    |>.congr_fderiv (ContinuousLinearMap.ext fun _ => rfl)

/-- The members of a pulled back family have local equations. -/
theorem exists_isLocalEquation_pullback {M : Set (Total 0 (k + n) l)} (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin c → ℝ}
    (hF : IsLocalEquation (fibre M s) (φ.toFun s 1 v) F) :
    IsLocalEquation (fibre (φ.pullback ⁻¹' M) s) v (F ∘ φ.toFun s 1) := by
  rw [φ.fibre_pullback]
  exact hF.comp_contDiff (φ.contDiff_stage s 1) fun y => by
    obtain ⟨u, hu⟩ := hF.2.1 y
    exact ⟨_, by rw [φ.fderiv_apply_fderiv_inv s 1 v u, hu]⟩

/-- **The tangent space of a pulled back member** is the image of the tangent space under the
differential of the inverse. -/
theorem tangentSpace_pullback {M : Set (Total 0 (k + n) l)} (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin c → ℝ} (hv : φ.toFun s 1 v ∈ fibre M s)
    (hF : IsLocalEquation (fibre M s) (φ.toFun s 1 v) F) :
    tangentSpace (fibre (φ.pullback ⁻¹' M) s) v =
      (tangentSpace (fibre M s) (φ.toFun s 1 v)).map (φ.backMaps s v 0).toLinearMap := by
  have h₀ : φ.backMaps s v 0 = fderiv ℝ (φ.invFun s 1) (φ.toFun s 1 v) := by
    show fderiv ℝ (φ.invFun s (1 - ((0 : unitInterval) : ℝ))) _ = _
    rw [Set.Icc.coe_zero, sub_zero]
  rw [φ.fibre_pullback, h₀, tangentSpace_preimage_of_transverse (φ.contDiff_stage s 1) hv hF
    (eq_top_iff.2 fun u _ => Submodule.mem_sup_left ⟨_, φ.fderiv_apply_fderiv_inv s 1 v u⟩)]
  ext u
  refine ⟨fun hu => ⟨_, hu, φ.fderiv_inv_apply_fderiv s 1 v u⟩, ?_⟩
  rintro ⟨w, hw, rfl⟩
  show fderiv ℝ (φ.toFun s 1) v (fderiv ℝ (φ.invFun s 1) (φ.toFun s 1 v) w) ∈
    tangentSpace (fibre M s) (φ.toFun s 1 v)
  rwa [φ.fderiv_apply_fderiv_inv]

/-- A path from the normal plane of a member follows the isotopy to one from the normal plane of
the pulled back member in open boxes. -/
theorem toSubmodule_pushPath_backMaps {M : Set (Total 0 (k + n) l)} (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin c → ℝ} (hv : φ.toFun s 1 v ∈ fibre M s)
    (hF : IsLocalEquation (fibre M s) (φ.toFun s 1 v) F)
    {γ : TangleGeneral.Continuous.PlanePath k n}
    (hγ : (γ 0).toSubmodule = (tangentSpace (fibre M s) (φ.toFun s 1 v))ᗮ)
    {U : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))} (hU : IsOpen U) (hvU : v ∈ U) :
    (pushPath (φ.backMaps s v) (φ.eq_zero_of_backMaps_eq_zero s v) γ 0).toSubmodule =
      (tangentSpace (fibre (φ.pullback ⁻¹' M) s ∩ U) v)ᗮ := by
  rw [tangentSpace_inter_of_isOpen hU hvU, φ.tangentSpace_pullback s hv hF]
  refine (toSubmodule_pushPlane (γ 0) fun u _ =>
    φ.eq_zero_of_backMaps_eq_zero s v 0 u).trans ?_
  rw [hγ, Submodule.orthogonal_orthogonal]

section Labelled

variable {V X : Type} [TopologicalSpace V] [TopologicalSpace X] {π : C(X, Plane k n)}
  {K K' : Fin (k + n) → ℕ}

/-- The label at a point carried along. -/
def carriedLabel (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) (z : PathSpace (markProj π V)) :
    PathSpace (markProj π V) :=
  changeValue (fun v => act (q, v))
    (pushLabel (φ.backMaps q.2 q.1) (φ.eq_zero_of_backMaps_eq_zero _ _) (φ.backMaps_one _ _) z)

/-- The path of a carried label starts at the pushed start. -/
theorem pathStart_carriedLabel
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    (q : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) (z : PathSpace (markProj π V)) :
    pathStart (markProj π V) (φ.carriedLabel act q z) =
      pushPath (φ.backMaps q.2 q.1) (φ.eq_zero_of_backMaps_eq_zero _ _) z.1.2 0 :=
  rfl

/-- The normal plane of a pulled back member starts the carried label. -/
theorem toSubmodule_pathStart_carriedLabel
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    {M : Set (Total 0 (k + n) l)} (s : ExtSimplex l)
    {v : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))} {c : ℕ}
    {F : EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) → Fin c → ℝ} (hv : φ.toFun s 1 v ∈ fibre M s)
    (hF : IsLocalEquation (fibre M s) (φ.toFun s 1 v) F) (z : PathSpace (markProj π V))
    (hz : (pathStart (markProj π V) z).toSubmodule =
      (StableFraming.self _).gaussPlane (fibre M s) (φ.toFun s 1 v))
    {U : Set (EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)))} (hU : IsOpen U) (hvU : v ∈ U) :
    (pathStart (markProj π V) (φ.carriedLabel act (v, s) z)).toSubmodule =
      (StableFraming.self _).gaussPlane (fibre (φ.pullback ⁻¹' M) s ∩ U) v := by
  rw [StableFraming.gaussPlane_self, φ.pathStart_carriedLabel]
  rw [StableFraming.gaussPlane_self] at hz
  exact φ.toSubmodule_pushPath_backMaps s hv hF hz hU hvU

/-- **A family with labels pulled back into new boxes**: paths of planes follow the isotopy, the
values a given map at each point. -/
def moveLabelled (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (J : ∀ i, IntSimplex (K' i) l)
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J)
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V)) :
    LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K' l where
  toPBordSimplex := φ.moveInto ρ.toPBordSimplex J hJ hcut
  isSubmanifold s v hv := by
    obtain ⟨F, hF⟩ := ρ.isSubmanifold s _ (φ.mem_fibre_of_pullback hv.1)
    exact ⟨F ∘ φ.toFun s 1,
      (isLocalEquationAt_inter_iff (isOpen_setOf_mem_boxFamily 0 J s) hv.2 _).2
        (isLocalEquationAt_self_iff.2
          (φ.exists_isLocalEquation_pullback s (isLocalEquationAt_self_iff.1 hF)))⟩
  label :=
    { toFun := fun q => φ.carriedLabel act q.1
        (ρ.label ⟨(φ.toFun q.1.2 1 q.1.1, q.1.2), φ.mem_fibre_of_pullback q.2.1⟩)
      continuous_toFun := by
        have hq : Continuous fun q : points (φ.moveInto ρ.toPBordSimplex J hJ hcut).M =>
            ((q.1.2, q.1.1) : ExtSimplex l × EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n))) :=
          (continuous_snd.comp continuous_subtype_val).prodMk
            (continuous_fst.comp continuous_subtype_val)
        have hl : Continuous fun q : points (φ.moveInto ρ.toPBordSimplex J hJ hcut).M =>
            ρ.label ⟨(φ.toFun q.1.2 1 q.1.1, q.1.2), φ.mem_fibre_of_pullback q.2.1⟩ :=
          ρ.label.continuous.comp (((φ.continuous_toFun.comp (hq.fst.prodMk
            (continuous_const.prodMk hq.snd))).prodMk hq.fst).subtype_mk _)
        have hz := Continuous.continuous_pushLabel
          (B := fun q : points (φ.moveInto ρ.toPBordSimplex J hJ hcut).M =>
            φ.backMaps q.1.2 q.1.1) hl
          (φ.continuous_backMaps.comp ((hq.comp continuous_fst).prodMk continuous_snd))
          (fun q => φ.eq_zero_of_backMaps_eq_zero _ _) fun q => φ.backMaps_one _ _
        refine Continuous.subtype_mk ?_ _
        exact ((((continuous_fst.comp (continuous_fst.comp (continuous_subtype_val.comp hz))).prodMk
          (act.continuous.comp (continuous_subtype_val.prodMk (continuous_snd.comp
            (continuous_fst.comp (continuous_subtype_val.comp hz))))))).prodMk
              (continuous_snd.comp (continuous_subtype_val.comp hz))) }
  toSubmodule_label q :=
    φ.toSubmodule_pathStart_carriedLabel act q.1.2 (φ.mem_fibre_of_pullback q.2.1)
      (isLocalEquationAt_self_iff.1
        (ρ.isSubmanifold q.1.2 _ (φ.mem_fibre_of_pullback q.2.1)).choose_spec) _
      (ρ.toSubmodule_label ⟨(φ.toFun q.1.2 1 q.1.1, q.1.2), φ.mem_fibre_of_pullback q.2.1⟩)
      (isOpen_setOf_mem_boxFamily 0 J q.1.2) q.2.2

/-- **Pulling back into new boxes commutes with restriction along maps of vertices.** -/
theorem moveLabelled_spatial
    (ρ : LabelledSimplex (r := 0) (e := k) (n := n) (pathStart (markProj π V)) K l)
    (J : ∀ i, IntSimplex (K' i) l)
    (hJ : ∀ x : Total 0 (k + n) l, x.2 ∈ boxFamily J → (φ.pullback x).2 ∈ boxFamily ρ.I)
    (hcut : φ.IsCutInto ρ.toPBordSimplex J)
    (act : C((EuclideanSpace ℝ (Fin 0 ⊕ Fin (k + n)) × ExtSimplex l) × V, V))
    (f : Fin (m + 1) → Fin (l + 1))
    (hcut' : (φ.spatial f).IsCutInto (ρ.spatial f).toPBordSimplex fun i => (J i).spatial f) :
    (φ.moveLabelled ρ J hJ hcut act).spatial f =
      (φ.spatial f).moveLabelled (ρ.spatial f) (fun i => (J i).spatial f)
        (fun x hx => hJ (Total.map f x) hx) hcut'
        (act.comp ⟨fun p => ((p.1.1, ExtSimplex.map f p.1.2), p.2),
          ((continuous_fst.comp continuous_fst).prodMk ((ExtSimplex.continuous_map f).comp
            (continuous_snd.comp continuous_fst))).prodMk continuous_snd⟩) :=
  LabelledSimplex.ext_label (PBordSimplex.ext rfl rfl) fun _ _ _ => rfl

end Labelled

end TangleGeneral.Generation.AmbientMove
