import Canon.TangleGeneral.Values.Proofs.Hemispheres.Sphere

/-!
# Equations labelled by their gradients

The normal plane of a family cut out by one equation is spanned by the first axes and the gradient
along the plane, so the family is labelled by the sphere: each point carries the unit vector of
this gradient, with the constant path at its normal plane.  Selected intervals give the labelled
family of the selected equation, and the labels depend only on the gradient.

## Main definitions

* `TangleGeneral.Values.Equation.gaussSimplex`: the labelled family.

## Main results

* `TangleGeneral.Values.Equation.reindex_gaussSimplex`: selected intervals.
* `TangleGeneral.Values.Equation.gaussSimplex_congr`: families with one zero set and one gradient.
-/

open Set Metric Module HigherBord HigherTangle TangleGeneral.Labels
open scoped ContDiff

noncomputable section

namespace TangleGeneral.Values

/-- Equations which agree over a parameter have one gradient there. -/
theorem gradient_congr_slice {j n l l' : ℕ} {f : (Fin (j + 1 + n) → ℝ) × (Fin (l + 1) → ℝ) → ℝ}
    {f' : (Fin (j + 1 + n) → ℝ) × (Fin (l' + 1) → ℝ) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf' : ContDiff ℝ ∞ f') {s : ExtSimplex l} {s' : ExtSimplex l'}
    (e : ∀ y, f (y, s.1) = f' (y, s'.1)) (y : Fin (j + 1 + n) → ℝ) (i : Fin (j + 1 + n)) :
    gradient f (y, s) i = gradient f' (y, s') i := by
  have h₁ : HasFDerivAt f (fderiv ℝ f (y, s.1)) (y, s.1) :=
    (hf.differentiable (by simp) _).hasFDerivAt
  have h₂ : HasFDerivAt f' (fderiv ℝ f' (y, s'.1)) (y, s'.1) :=
    (hf'.differentiable (by simp) _).hasFDerivAt
  have h := (HasFDerivAt.comp (g := f) y h₁
    (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s.1)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun z ↦ (e z).symm)
  have h' := HasFDerivAt.comp (g := f') y h₂ (hasFDerivAt_prodMk_left (𝕜 := ℝ) y s'.1)
  exact congrFun (congrArg DFunLike.coe (h.unique h')) (Pi.single i 1)

namespace Equation

variable {c m l n : ℕ} {K K' : Fin (c + 1 + m) → ℕ} (H : Equation c m l K)

/-- The gradient along the plane, in the coordinates of the sphere. -/
def gaussVector (q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l) : EuclideanSpace ℝ (Fin (m + 1)) :=
  WithLp.toLp 2 fun i ↦ gradient H.eqn q (sphereAxis c i)

/-- Its coordinates. -/
@[simp]
theorem gaussVector_apply (q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l) (i : Fin (m + 1)) :
    H.gaussVector q i = gradient H.eqn q (sphereAxis c i) :=
  rfl

/-- It vanishes nowhere on the zeros. -/
theorem gaussVector_ne_zero {q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l}
    (hq : IsZero H.I H.eqn q) : H.gaussVector q ≠ 0 := fun h ↦ by
  obtain ⟨a, hca, ha⟩ := H.exists_gradient_ne_zero q hq
  obtain ⟨i, rfl⟩ := exists_sphereAxis hca
  exact ha (congrArg (fun u ↦ u i) h)

/-- The direction of the gradient. -/
def gaussDirection (q : Labels.points H.carrier) : RadiusSphere m :=
  ⟨‖H.gaussVector (point q.1.1 q.1.2)‖⁻¹ • H.gaussVector (point q.1.1 q.1.2), by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (H.gaussVector_ne_zero q.2))]⟩

/-- It is continuous. -/
theorem continuous_gaussDirection : Continuous H.gaussDirection := by
  have hg : ∀ i, Continuous fun q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l ↦
      gradient H.eqn q (sphereAxis c i) := fun i ↦
    ((H.contDiff_eqn.continuous_fderiv (by simp)).clm_apply continuous_const).comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  have hp : Continuous fun q : Labels.points H.carrier ↦ point q.1.1 q.1.2 :=
    (continuous_pi fun b ↦ (PiLp.continuous_apply 2 (fun _ ↦ ℝ) (Sum.inr b)).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk
        (continuous_snd.comp continuous_subtype_val)
  have hv : Continuous fun q : Labels.points H.carrier ↦ H.gaussVector (point q.1.1 q.1.2) :=
    (PiLp.continuous_toLp 2 fun _ : Fin (m + 1) ↦ ℝ).comp (continuous_pi fun i ↦ (hg i).comp hp)
  exact ((hv.norm.inv₀ fun q ↦ norm_ne_zero_iff.2 (H.gaussVector_ne_zero q.2)).smul hv).subtype_mk _

/-- The gradient along the plane lies in the space of the sphere. -/
theorem radiusEmbed_gaussVector (q : (Fin (c + 1 + m) → ℝ) × ExtSimplex l) :
    radiusEmbed c m (H.gaussVector q) = planeVector (planeGradient H.eqn q) := by
  ext (i | i)
  · exact i.elim0
  rcases lt_or_ge (i : ℕ) c with h | h
  · simp [planeVector, planeGradient, not_le.2 h, radiusEmbed_of_lt c m _ i h]
  · obtain ⟨k, rfl⟩ := exists_sphereAxis h
    rw [show Sum.inr (sphereAxis c k) = radiusIndex c m k from rfl, radiusEmbed_radiusIndex]
    simp [planeVector, planeGradient, radiusIndex, sphereAxis]

/-- The normal plane at a point is the plane of the direction. -/
theorem gaussPlane_gaussDirection (q : Labels.points H.carrier) :
    (spherePlane c m (H.gaussDirection q)).toSubmodule =
      (StableFraming.self (EuclideanSpace ℝ (Fin 0 ⊕ Fin (c + 1 + m)))).gaussPlane
        (fibre H.carrier q.1.2) q.1.1 := by
  obtain ⟨F, -, hT⟩ := H.exists_isLocalEquation_fibre q.1.2 q.2
  rw [StableFraming.gaussPlane_self, hT, Submodule.orthogonal_orthogonal, toSubmodule_spherePlane,
    fixedPlane_eq_firstAxes, ← H.radiusEmbed_gaussVector]
  simp only [gaussDirection, map_smul]
  rw [Submodule.span_singleton_smul_eq
    (IsUnit.mk0 _ (inv_ne_zero (norm_ne_zero_iff.2 (H.gaussVector_ne_zero q.2))))]

/-- **The family labelled by the directions of its gradient**, with constant paths. -/
def gaussSimplex : LabelledSimplex (pathStart (spherePlane c m)) K l where
  toPBordSimplex := H.toBord
  isSubmanifold s v hv := by
    obtain ⟨F, hF, -⟩ := H.exists_isLocalEquation_fibre s hv
    exact ⟨F, isLocalEquationAt_self_iff.2 hF⟩
  label := (sphereLabel c m).comp ⟨H.gaussDirection, H.continuous_gaussDirection⟩
  toSubmodule_label := H.gaussPlane_gaussDirection

/-- **Selected intervals give the family over them.** -/
theorem reindex_gaussSimplex (g : ∀ i, Fin (K' i + 1) →o Fin (K i + 1)) :
    H.gaussSimplex.reindex g = (H.reindex g).gaussSimplex :=
  LabelledSimplex.ext_label (σ := H.gaussSimplex.reindex g) (H.reindex_toBord g)
    (by intro q hq hq'; rfl)

/-- **Pullbacks of families with one zero set and one gradient agree.** -/
theorem gaussSimplex_congr {l' : ℕ} {K : Fin (c + 1 + m) → ℕ} {H : Equation c m l K}
    {H' : Equation c m l' K} (f : Fin (n + 1) → Fin (l + 1)) (f' : Fin (n + 1) → Fin (l' + 1))
    (eI : ∀ i, (H.I i).spatial f = (H'.I i).spatial f')
    (e : ∀ (y : Fin (c + 1 + m) → ℝ) (s : ExtSimplex n),
      H.eqn (y, (ExtSimplex.map f s).1) = H'.eqn (y, (ExtSimplex.map f' s).1)) :
    H.gaussSimplex.spatial f = H'.gaussSimplex.spatial f' := by
  have hb : ∀ (y : Fin (c + 1 + m) → ℝ) (s : ExtSimplex n),
      (y, ExtSimplex.map f s) ∈ boxFamily H.I ↔ (y, ExtSimplex.map f' s) ∈ boxFamily H'.I :=
    fun y s ↦ forall_congr' fun i ↦ by
      change ((H.I i).spatial f).a 0 s < y i ∧ y i < ((H.I i).spatial f).b (Fin.last _) s ↔
        ((H'.I i).spatial f').a 0 s < y i ∧ y i < ((H'.I i).spatial f').b (Fin.last _) s
      rw [eI]
  refine LabelledSimplex.ext_label (PBordSimplex.ext (funext eI) (Set.ext fun x ↦ ?_)) ?_
  · change IsZero H.I H.eqn (x.2.1, ExtSimplex.map f x.2.2) ↔
      IsZero H'.I H'.eqn (x.2.1, ExtSimplex.map f' x.2.2)
    simp only [IsZero, e, hb]
  · intro q hq hq'
    have hg : H.gaussVector (point q.1 (ExtSimplex.map f q.2)) =
        H'.gaussVector (point q.1 (ExtSimplex.map f' q.2)) :=
      WithLp.ofLp_injective 2 (funext fun i ↦
        gradient_congr_slice H.contDiff_eqn H'.contDiff_eqn (fun y ↦ e y q.2) _ _)
    have key : ∀ {d : EuclideanSpace ℝ (Fin (m + 1))} {d' : EuclideanSpace ℝ (Fin (m + 1))}
        (_ : d = d') (h₁ : ‖d‖⁻¹ • d ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1)
        (h₂ : ‖d'‖⁻¹ • d' ∈ sphere (0 : EuclideanSpace ℝ (Fin (m + 1))) 1),
        sphereLabel c m ⟨_, h₁⟩ = sphereLabel c m ⟨_, h₂⟩ := by
      rintro _ _ rfl _ _
      rfl
    exact key hg _ _

end Equation

end TangleGeneral.Values
