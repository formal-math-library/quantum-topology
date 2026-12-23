/-
Tests of the classical trace function: the rules, the link with the holonomy representation and
with the classical trace homomorphism, the square, the sphere with three punctures and the
annulus.
-/
import Canon.Teichmuller.ClassicalTraceValue
import Canon.Teichmuller.ClassicalTrace.Sanity
import Canon.Teichmuller.ShearHolonomy
import Canon.Lemmas.Teichmuller.ShearHolonomy
import Canon.Lemmas.Teichmuller.ShearHolonomyExamples
import Canon.Lemmas.Teichmuller.SquareDoubleLoop

/-!
# Tests of the classical trace function

The first section gives the rules.  The homomorphism of a value is a holonomy representation of
the shear parameters; the value is the trace of the lifted holonomy of the developing map, a
closed curve has at most one value, and the value is, up to sign, the trace of the holonomy of
the covering transformation that closes a lift of the curve.  It does not change when the curve
is reversed or run at another speed, nor when the developing map is followed by an isometry of
the hyperbolic plane, the holonomy representation being conjugated.  It is `-2` on every closed
curve with a closed lift developed onto a simple closed curve, and a constant curve has none.
The values are those computed by the classical trace homomorphism of Bonahon and Wong.

The examples are the square cut by a diagonal, where the loop has the value `-2` and the loop
run twice the value `2`; the sphere with three punctures, with the value `-2` on a circle inside
a face and `2` on a loop round a puncture; and the annulus, where the value on the core is given
by the two shear parameters.
-/

namespace Teichmuller

namespace ClassicalTraceValueSanity

open UpperHalfPlane Topology MulOpposite
open scoped MatrixGroups Manifold ContDiff

universe u

/-! ### Rules -/

section Rules

variable {S X F E G : Type*} [TopologicalSpace S] [TopologicalSpace X] [Group G] [MulAction G X]
  {T : Surface.IdealTriangulation S F E} {π : X → S} {x : E → ℝ} {r : G →* PSL(2, ℝ)}
  {dev : X → ℍ} {γ : ℝ → S} {v v' : ℝ}

/-- Property. The homomorphism relative to which a value is taken is a holonomy representation
of the shear parameters (`Teichmuller.IsShearHolonomy`). -/
theorem isShearHolonomy_of_isClassicalTraceValue (h : IsClassicalTraceValue T π x r dev γ v) :
    IsShearHolonomy T π x r :=
  ⟨h.1, h.2.1, dev, h.2.2.1, h.2.2.2.1⟩

/-- Property. For a developing map on the universal covering space with the shear parameters
`x`, carried to itself by `r`, the values of the classical trace function are the traces of the
lifted holonomies of the developing map along the closed curves. -/
theorem isClassicalTraceValue_iff [SimplyConnectedSpace X] (hπ : IsQuotientCoveringMap π G)
    (hdev : IsShearCoordinates T π dev x)
    (hr : ∀ g : G, ∃ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r g ∧ ∀ c : X, dev (g • c) = A • dev c) :
    IsClassicalTraceValue T π x r dev γ v ↔ IsClassicalTrace.IsTraceAlong π dev γ v :=
  ⟨fun h => h.2.2.2.2, fun h => ⟨inferInstance, hπ, hdev, hr, h⟩⟩

/-- Property. The parameters of a value are positive, with the value `1` on the boundary edges,
and the curve is closed: it has period `1`. -/
theorem parameters_of_isClassicalTraceValue (h : IsClassicalTraceValue T π x r dev γ v) :
    (∀ e, 0 < x e) ∧ (∀ e, T.IsBoundaryEdge e → x e = 1) ∧ Function.Periodic γ 1 := by
  obtain ⟨-, -, hdev, -, M, hM, -⟩ := h
  exact ⟨hdev.2.2.1, hdev.2.2.2.1, hM.2.1⟩

/-- Property. The classical trace function is a function: a closed curve has at most one
value.  The matrix obtained along another lift of the curve is a conjugate. -/
theorem isClassicalTraceValue_unique (h : IsClassicalTraceValue T π x r dev γ v)
    (h' : IsClassicalTraceValue T π x r dev γ v') : v = v' := by
  obtain ⟨-, -, -, -, M, hM, rfl⟩ := h
  obtain ⟨-, -, -, -, M', hM', rfl⟩ := h'
  exact (HolonomyLiftSanity.isHolonomyLift_trace_eq π dev γ M M' hM hM').symm

/-- Property. The value is the trace of a matrix of the holonomy of the curve.  Let `g` be the
covering transformation that carries the start of a lift of the closed curve to its end, the
element of the fundamental group given by the curve.  Then every matrix of the class `r g` has
the trace `v` or `-v`: the function lifts the trace of the holonomy representation, which is
defined only up to sign. -/
theorem exists_trace_eq_of_isClassicalTraceValue (h : IsClassicalTraceValue T π x r dev γ v) :
    ∃ (κ : ℝ → X) (g : G), Continuous κ ∧ (∀ t, π (κ t) = γ t) ∧ κ 1 = g • κ 0 ∧
      ∀ A : SL(2, ℝ), (A : PSL(2, ℝ)) = r g →
        Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = v ∨
          Matrix.trace (A : Matrix (Fin 2) (Fin 2) ℝ) = -v := by
  obtain ⟨-, hπ, hdev, hr, M, hM, rfl⟩ := h
  have := hπ.toContinuousConstSMul
  obtain ⟨-, hper, κ, hκc, hκ, hsm, hreg, hT⟩ := hM
  have h01 : π (κ 1) = π (κ 0) := by
    rw [hκ, hκ]
    simpa using hper 0
  obtain ⟨g, hg⟩ := hπ.apply_eq_iff_mem_orbit.1 h01
  refine ⟨κ, g, hκc, hκ, hg.symm, fun A hA => ?_⟩
  obtain ⟨A₀, hA₀, hAc⟩ := hr g
  have hshift : (fun t => g • κ t) = fun t => κ (t + 1) :=
    hdev.1.2.1.eq_of_comp_eq ((continuous_const_smul g).comp hκc)
      (hκc.comp (continuous_id.add continuous_const))
      (funext fun t => by simp [hπ.map_smul, hκ, hper t]) 0 (by simpa using hg)
  have hAt : ∀ t, A₀ • dev (κ t) = dev (κ (t + 1)) := fun t => by
    rw [← hAc, congrFun hshift t]
  have e₁ : A₀ = M ∨ A₀ = -M :=
    hT.eq_or_eq_neg_of_smul_eq hAt ((hsm.differentiable (by simp)) 0) (hreg 0)
  have e₂ : A = A₀ ∨ A = -A₀ := sl2_mk_eq_mk_iff.1 (hA.trans hA₀.symm)
  rcases e₂ with rfl | rfl <;> rcases e₁ with rfl | rfl <;>
    simp [Matrix.SpecialLinearGroup.coe_neg, Matrix.trace_neg]

/-- Property. The value does not depend on the direction in which the closed curve is run. -/
theorem isClassicalTraceValue_reverse (h : IsClassicalTraceValue T π x r dev γ v) :
    IsClassicalTraceValue T π x r dev (fun t => γ (-t)) v := by
  obtain ⟨hX, hπ, hdev, hr, M, hM, rfl⟩ := h
  have hM' := HolonomyLiftSanity.isHolonomyLift_reverse π dev γ M hM
  exact ⟨hX, hπ, hdev, hr, M⁻¹, hM',
    (HolonomyLiftSanity.isHolonomyLift_trace_reverse π dev γ M M⁻¹ hM hM').symm⟩

/-- Property. The value does not depend on the parametrisation of the closed curve: an
increasing change of parameter `ρ` with `ρ 0 = 0` and `ρ (t + 1) = ρ t + 1` gives the same
value. -/
theorem isClassicalTraceValue_comp (h : IsClassicalTraceValue T π x r dev γ v) (ρ : ℝ → ℝ)
    (hρ : ContDiff ℝ 1 ρ) (hpos : ∀ t, 0 < deriv ρ t) (h0 : ρ 0 = 0)
    (hper : ∀ t, ρ (t + 1) = ρ t + 1) :
    IsClassicalTraceValue T π x r dev (fun t => γ (ρ t)) v := by
  obtain ⟨hX, hπ, hdev, hr, M, hM, rfl⟩ := h
  exact ⟨hX, hπ, hdev, hr, M,
    HolonomyLiftSanity.isHolonomyLift_comp π dev γ M hM ρ hρ hpos h0 hper, rfl⟩

/-- Property. The source's value: on a closed curve that has a closed lift to the universal
covering space whose development is a simple closed curve, as a small circle bounding an
embedded disc has, the value is `-2`. -/
theorem eq_neg_two_of_simple_lift (h : IsClassicalTraceValue T π x r dev γ v) (κ : ℝ → X)
    (hκ : Continuous κ) (hκπ : ∀ t, π (κ t) = γ t) (hper : Function.Periodic κ 1)
    (hinj : Set.InjOn (fun t => dev (κ t)) (Set.Ico 0 1)) : v = -2 := by
  obtain ⟨-, -, -, -, M, hM, rfl⟩ := h
  rw [IsHolonomyLift.eq_neg_one_of_simple_lift hM hκ hκπ hper hinj]
  simp

/-- Non-example. A constant curve is closed but not immersed: it has no value. -/
theorem not_isClassicalTraceValue_const (p : S) :
    ¬ IsClassicalTraceValue T π x r dev (fun _ => p) v := by
  rintro ⟨-, -, -, -, M, ⟨hd, -, κ, hκc, hκ, -, hreg, -⟩, -⟩
  have hconst : κ = fun _ => κ 0 :=
    hd.1.eq_of_comp_eq hκc continuous_const (funext fun t => by simp [hκ]) 0 rfl
  apply hreg 0
  rw [hconst]
  simp

/-- Property. The function depends on the hyperbolic structure only up to an isometry of the
hyperbolic plane: when the developing map is followed by the Möbius transformation of a matrix
`B`, and the holonomy representation is conjugated by the class of `B`, the values do not
change. -/
theorem isClassicalTraceValue_conj (h : IsClassicalTraceValue T π x r dev γ v) (B : SL(2, ℝ)) :
    IsClassicalTraceValue T π x ((MulAut.conj (B : PSL(2, ℝ))).toMonoidHom.comp r)
      (fun c => B • dev c) γ v := by
  obtain ⟨hX, hπ, hdev, hr, M, ⟨hd, hper, κ, hκc, hκ, hsm, hreg, hT⟩, rfl⟩ := h
  have hdiff : Differentiable ℝ fun t => (dev (κ t) : ℂ) := hsm.differentiable (by simp)
  refine ⟨hX, hπ, (ShearSanity.isShearCoordinates_smul T π dev x B).2 hdev, fun g => ?_,
    B * M * B⁻¹, ⟨UniformizationSanity.isDevelopment_smul π dev hd B, hper, κ, hκc, hκ, ?_,
      fun t => ?_, HolonomyLiftSanity.isTangentLift_smul B _ (fun t _ => hdiff t) M hT⟩,
    (sl2_trace_conj B M).symm⟩
  · obtain ⟨A, hA, hAc⟩ := hr g
    refine ⟨B * A * B⁻¹, by simp [← hA], fun c => ?_⟩
    change B • dev (g • c) = (B * A * B⁻¹) • B • dev c
    rw [hAc, mul_smul, mul_smul, inv_smul_smul]
  · have heq : (fun t => ((B • dev (κ t) : ℍ) : ℂ)) = fun t =>
        (((B 0 0 : ℝ) : ℂ) * (dev (κ t) : ℂ) + ((B 0 1 : ℝ) : ℂ)) /
          (((B 1 0 : ℝ) : ℂ) * (dev (κ t) : ℂ) + ((B 1 1 : ℝ) : ℂ)) :=
      funext fun t => sl2_smul_coe B (dev (κ t))
    have k : ∀ a b : ℂ, ContDiff ℝ 1 fun t => a * (dev (κ t) : ℂ) + b := fun a b =>
      (contDiff_const.mul hsm).add contDiff_const
    rw [heq]
    simp only [div_eq_mul_inv]
    exact (k _ _).mul ((k _ _).inv fun t => sl2_denom_ne_zero B (dev (κ t)))
  · rw [deriv_sl2_smul B (fun t => dev (κ t)) t (hdiff t)]
    exact div_ne_zero (hreg t) (pow_ne_zero 2 (sl2_denom_ne_zero B (dev (κ t))))

end Rules

/-! ### The classical trace homomorphism -/

section Homomorphism

variable {S X : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [BoundarylessManifold (𝓡∂ 2) S] [TopologicalSpace X] {F E G : Type*}
  [Fintype F] [Fintype E] [Group G] [MulAction G X]

/-- Property. The values of the classical trace function are those computed by the classical
trace homomorphism of Bonahon and Wong (`Teichmuller.IsClassicalTrace`): for a knot with
vertical framing over the closed curve `γ`, the Laurent polynomial that such a homomorphism
associates with the knot takes, at the square roots of the shear parameters, the value of the
classical trace function on `γ`. -/
theorem shearEval_of_isClassicalTrace (o : Manifold.Orientation (𝓡∂ 2) S)
    (lam : Surface.IdealTriangulation S F E)
    (τ : (Skein.CoarseStatedSkein o ℂ ((1 : ℂˣ)⁻¹ ^ 2))ᵐᵒᵖ →ₐ[ℂ]
      ↥(Skein.ChekhovFock.balanced (1 : ℂˣ) lam.side))
    (hτ : IsClassicalTrace o lam τ) {π : X → S} {x : E → ℝ} {r : G →* PSL(2, ℝ)} {dev : X → ℍ}
    {γ : ℝ → S} {v : ℝ} (h : IsClassicalTraceValue lam π x r dev γ v)
    (K : Skein.StatedSurfaceTangle (𝓡∂ 2) S) (hK : K.IsVerticalKnot γ) :
    shearEval 1 lam.side x
        (τ (op (Skein.CoarseStatedSkein.mk o ℂ _ K)) : Skein.ChekhovFock ℂ 1 lam.side) =
      (v : ℂ) :=
  hτ K X π dev γ hK x v h.2.2.1 h.2.2.2.2

end Homomorphism

/-! ### The square cut by a diagonal -/

section Square

variable {G : Type*} [Group G] [Subsingleton G] [MulAction G (Surface.IdealRealization squareSide)]

/-- Example. The square cut by a diagonal into two ideal triangles is simply connected, and its
group is trivial.  For the structure with the parameter `t > 0` on the diagonal, developed onto
the ideal triangles with vertices `∞, -1, 0` and `∞, 0, t`, the loop of the square, a small
circle inside a face, has the value `-2`, and no other. -/
theorem isClassicalTraceValue_squareLoop (r : G →* PSL(2, ℝ)) (t : ℝ) (ht : 0 < t) (v : ℝ) :
    IsClassicalTraceValue squareTriangulation id ![t, 1, 1, 1, 1] r (squareDev t ht) squareLoop
      v ↔ v = -2 := by
  have h := isHolonomyLift_squareLoop t ht
  constructor
  · rintro ⟨-, -, -, -, M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM]
    simp
  · rintro rfl
    refine ⟨inferInstance, isQuotientCoveringMap_id_of_subsingleton,
      isShearCoordinates_squareDev_id t ht, fun g => ⟨1, ?_, fun c => ?_⟩, -1, h, by simp⟩
    · rw [Subsingleton.elim g 1, map_one]
      rfl
    · rw [Subsingleton.elim g 1, one_smul, one_smul]

/-- Example. The same loop run twice has the value `2`: the sign of the value records the
number of turns of the tangent of the curve, which the class of the holonomy, here the
identity for both curves, does not see. -/
theorem isClassicalTraceValue_squareLoopTwice (r : G →* PSL(2, ℝ)) (t : ℝ) (ht : 0 < t)
    (v : ℝ) :
    IsClassicalTraceValue squareTriangulation id ![t, 1, 1, 1, 1] r (squareDev t ht)
      squareLoopTwice v ↔ v = 2 := by
  have h := isHolonomyLift_squareLoopTwice t ht
  constructor
  · rintro ⟨-, -, -, -, M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM]
    simp
  · rintro rfl
    refine ⟨inferInstance, isQuotientCoveringMap_id_of_subsingleton,
      isShearCoordinates_squareDev_id t ht, fun g => ⟨1, ?_, fun c => ?_⟩, 1, h, by simp⟩
    · rw [Subsingleton.elim g 1, map_one]
      rfl
    · rw [Subsingleton.elim g 1, one_smul, one_smul]

end Square

/-! ### The sphere with three punctures -/

section Sphere

open FareySet.Modular (sanov translation translation_mem)
open Hyperbolic.Pleated

/-- Example. The sphere with three punctures, glued from two ideal triangles, is covered by the
upper half-plane, with the level two group of integral matrices as group of covering
transformations; the identity is a developing map with the shear parameters `1`, `1`, `1`, and
its holonomy representation sends a matrix to its class.  The loop covered by a hyperbolic
circle inside a face, a small circle that bounds a disc, has the value `-2`, and no other. -/
theorem isClassicalTraceValue_sphereLoop (v : ℝ) :
    IsClassicalTraceValue sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1) sanovHolonomy
      (id : ℍ → ℍ) sphereLoop v ↔ v = -2 := by
  constructor
  · rintro ⟨-, -, -, -, M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M isHolonomyLift_sphereLoop hM]
    simp
  · rintro rfl
    exact ⟨inferInstance, isQuotientCoveringMap_sphereProjFun, isShearCoordinates_sphereProj,
      fun g => ⟨_, rfl, fun c => sanov_smul_eq g c⟩, -1, isHolonomyLift_sphereLoop, by simp⟩

/-- Example. A loop round a puncture of the sphere with three punctures has the value `2`, and
no other.  The loop is covered by a curve of the upper half-plane that the translation
`z ↦ z + 2` moves along itself; the holonomy of the loop is the class of the matrix of this
translation, with the entries `1, 2, 0, 1`, and the function takes the trace of this matrix
and not of its opposite. -/
theorem isClassicalTraceValue_cuspLoop (v : ℝ) :
    IsClassicalTraceValue sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1) sanovHolonomy
      (id : ℍ → ℍ) cuspLoop v ↔ v = 2 := by
  constructor
  · rintro ⟨-, -, -, -, M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M isHolonomyLift_cuspLoop hM,
      HolonomyLiftSanity.trace_trans]
  · rintro rfl
    exact ⟨inferInstance, isQuotientCoveringMap_sphereProjFun, isShearCoordinates_sphereProj,
      fun g => ⟨_, rfl, fun c => sanov_smul_eq g c⟩, trans 2, isHolonomyLift_cuspLoop,
      (HolonomyLiftSanity.trace_trans _).symm⟩

/-- Non-example. The function is relative to the holonomy representation: for the identity as
developing map of the sphere with three punctures no closed curve has a value relative to the
trivial homomorphism, which is not the holonomy representation. -/
theorem not_isClassicalTraceValue_sphere_one (γ : ℝ → Surface.IdealRealization sphereSide)
    (v : ℝ) :
    ¬ IsClassicalTraceValue sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) (fun _ => 1)
      (1 : sanov →* PSL(2, ℝ)) (id : ℍ → ℍ) γ v := by
  rintro ⟨-, -, -, hr, -⟩
  obtain ⟨A, hA, hAc⟩ := hr ⟨translation, translation_mem⟩
  apply sanovHolonomy_translation_ne_one
  rw [sanovHolonomy_apply]
  have key : ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) translation : SL(2, ℝ)) :
      PSL(2, ℝ)) = (A : PSL(2, ℝ)) :=
    sl2_mk_eq_mk_of_forall_smul_eq fun z =>
      (sanov_smul_eq ⟨translation, translation_mem⟩ z).symm.trans (hAc z)
  rw [key, hA]
  rfl

/-- Non-example. The function is relative to the shear parameters of the developing map: for
the identity as developing map of the sphere with three punctures, there are values only for
the parameters `1`, `1`, `1`. -/
theorem eq_one_of_isClassicalTraceValue_sphere (x : Fin 3 → ℝ)
    (γ : ℝ → Surface.IdealRealization sphereSide) (v : ℝ)
    (h : IsClassicalTraceValue sphereTriangulation
      (sphereProj : ℍ → Surface.IdealRealization sphereSide) x sanovHolonomy (id : ℍ → ℍ) γ v) :
    x = fun _ => 1 :=
  ShearSanity.isShearCoordinates_unique _ _ _ _ _ h.2.2.1 isShearCoordinates_sphereProj

end Sphere

/-! ### The annulus -/

section Annulus

/-- Example. The annulus with one puncture on each boundary component is cut into two ideal
triangles by two arcs; its universal covering space is a strip of triangles, on which the
integers act by shifts.  For the parameters `a ^ 2` and `b ^ 2` along the two arcs there is a
developing map of the strip, with a holonomy representation that sends the shifts to dilations,
for which the core of the annulus has the value `a b + a⁻¹ b + a⁻¹ b⁻¹`, and no other: the
function depends on the shear parameters. -/
theorem exists_isClassicalTraceValue_annulusLoop {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ ℓ β : ℝ, ∀ v : ℝ,
      IsClassicalTraceValue annulusTriangulation annulusProj ![a ^ 2, b ^ 2, 1, 1]
        (annulusHolonomy ℓ) (annulusDev ℓ β) annulusLoop v ↔
      v = a * b + a⁻¹ * b + a⁻¹ * b⁻¹ := by
  obtain ⟨ℓ, β, hℓ, hv, hx⟩ := exists_isShearCoordinates_annulusDev ha hb
  have h := isHolonomyLift_annulusLoop hℓ β
  refine ⟨ℓ, β, fun v => ⟨?_, ?_⟩⟩
  · rintro ⟨-, -, -, -, M, hM, rfl⟩
    rw [HolonomyLiftSanity.isHolonomyLift_trace_eq _ _ _ _ M h hM,
      HolonomyLiftSanity.trace_dil, hv]
  · rintro rfl
    exact ⟨inferInstance, isQuotientCoveringMap_annulusProj, hx,
      fun n => ⟨dil (ℓ * (Multiplicative.toAdd n : ℤ) / 2), (annulusHolonomy_apply ℓ n).symm,
        fun c => annulusDev_vadd hℓ β _ c⟩,
      dil (ℓ / 2), h, by rw [HolonomyLiftSanity.trace_dil, hv]⟩

end Annulus

end ClassicalTraceValueSanity

end Teichmuller
