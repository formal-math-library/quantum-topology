import Canon.Other.Proofs.Lemmas.Manifold.FlatTorus.Diffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.MapComp
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.SectorTrace.TorusPair
import Canon.Other.Proofs.Lemmas.TQFT.Surface.UnorientedCircles
import Canon.Other.Proofs.Skein.SkeinAlgebra.Map

/-!
# The product of a torus with the circle factored again

A product of a torus `T ≅ S¹ × S¹` with the circle is also the product of the torus formed by
the third circle and the first one with the second circle, preserving orientations after the
first circle is turned round if need be. Polynomials threaded along a circle of the first kind
framed along the third circle and along a straight circle in the third direction become a product
in the skein algebra of that torus, carried in by the times.

## Main definitions

* `Canon.SectorTrace.refactor`: the product of circles factored again.

## Main results

* `Canon.SectorTrace.exists_torusFactor`
-/

noncomputable section

open Set Function Real Polynomial Canon.Skein.Torus
open scoped Manifold ContDiff

namespace Canon.SectorTrace

/-- The circle, turned round or left as it is. -/
def flipCircle : Bool → Circle → Circle
  | true => fun z => z⁻¹
  | false => id

lemma contMDiff_flipCircle (b : Bool) : ContMDiff (𝓡 1) (𝓡 1) ∞ (flipCircle b) := by
  cases b
  · exact contMDiff_id
  · exact contMDiff_id.inv

lemma flipCircle_flipCircle (b : Bool) (z : Circle) : flipCircle b (flipCircle b z) = z := by
  cases b <;> simp [flipCircle]

lemma flipCircle_exp (b : Bool) (y : ℝ) :
    flipCircle b (Circle.exp y) = Circle.exp ((if b then -1 else 1) * y) := by
  cases b <;> simp [flipCircle, Circle.exp_neg]

/-- The product of three circles factored again, one factor perhaps turned round. -/
def permute (b : Bool) :
    (Torus × Circle) ≃ₘ⟮productModel, productModel⟯ ((Circle × Circle) × Circle) where
  toFun x := ((flipCircle b x.1.2, x.2), x.1.1)
  invFun y := ((y.2, flipCircle b y.1.1), y.1.2)
  left_inv x := by simp [flipCircle_flipCircle]
  right_inv y := by simp [flipCircle_flipCircle]
  contMDiff_toFun := ((((contMDiff_flipCircle b).comp (contMDiff_snd.comp contMDiff_fst)).prodMk
    contMDiff_snd)).prodMk (contMDiff_fst.comp contMDiff_fst)
  contMDiff_invFun := ((contMDiff_snd).prodMk ((contMDiff_flipCircle b).comp
    (contMDiff_fst.comp contMDiff_fst))).prodMk (contMDiff_snd.comp contMDiff_fst)

variable {T : ClosedOrientedManifold 2}
  (ψ : T.carrier ≃ₘ^∞⟮𝓡 2, (𝓡 1).prod (𝓡 1)⟯ (Circle × Circle))
  {N : ClosedOrientedManifold 3}
  (d : (T.carrier × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier)

/-- The product of the torus `ψ` with the circle, carried by `d`, factored again. -/
def refactor (b : Bool) : (Torus × Circle) ≃ₘ⟮productModel, 𝓡 3⟯ N.carrier :=
  (permute b).trans ((ψ.symm.prodCongr (Diffeomorph.refl (𝓡 1) Circle ∞)).trans d)

/-- The framed points of the new factors in the old coordinates. -/
lemma framedPoint_refactor (b : Bool) (p ξ : Coords) :
    framedPoint (𝓡 3) (refactor ψ d b) p ξ = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
      ⟨(ψ.symm (angleMap 1 ((if b then -1 else 1) * p.1.2, p.2)), Circle.exp p.1.1),
        (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ψ.symm ∘ angleMap 1)
          ((if b then -1 else 1) * p.1.2, p.2) ((if b then -1 else 1) * ξ.1.2, ξ.2),
          differential 𝓘(ℝ) (𝓡 1) Circle.exp p.1.1 ξ.1.1)⟩ := by
  set s : ℝ := if b then -1 else 1 with hs
  let L : Coords →L[ℝ] ℝ × ℝ :=
    (s • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)).prod
      (ContinuousLinearMap.snd ℝ (ℝ × ℝ) ℝ)
  let M : Coords →L[ℝ] ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ) ℝ)
  let G : Coords → T.carrier × Circle := fun q =>
    ((ψ.symm ∘ angleMap 1) (L q), Circle.exp (M q))
  have hA : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (ψ.symm ∘ angleMap 1) :=
    ψ.symm.contMDiff.comp (contMDiff_angleMap 1)
  have h1 : HasMFDerivAt 𝓘(ℝ, Coords) (𝓡 2) (fun q => (ψ.symm ∘ angleMap 1) (L q)) p
      ((differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) (ψ.symm ∘ angleMap 1) (L p)).comp L) :=
    (hA.mdifferentiable (by simp) (L p)).hasMFDerivAt.comp p (L.hasFDerivAt.hasMFDerivAt)
  have h2 : HasMFDerivAt 𝓘(ℝ, Coords) (𝓡 1) (fun q => Circle.exp (M q)) p
      ((differential 𝓘(ℝ) (𝓡 1) Circle.exp (M p)).comp M) :=
    ((contMDiff_circleExp (m := ∞)).mdifferentiable (by simp) (M p)).hasMFDerivAt.comp p
      (M.hasFDerivAt.hasMFDerivAt)
  have he : refactor ψ d b ∘ cover = d ∘ G := funext fun q => by
    show d (ψ.symm (flipCircle b (1 * Circle.exp q.1.2), Circle.exp q.2), 1 * Circle.exp q.1.1) =
      d (ψ.symm (angleMap 1 (L q)), Circle.exp (M q))
    simp [angleMap, flipCircle_exp, L, M, ← hs]
  have hG : MDifferentiableAt 𝓘(ℝ, Coords) ((𝓡 2).prod (𝓡 1)) G p :=
    (h1.prodMk h2).mdifferentiableAt
  rw [framedPoint, he, tangentMap_comp_at _ (d.contMDiff.mdifferentiableAt (by simp)) hG]
  refine congrArg (tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d) (Bundle.TotalSpace.ext rfl
    (heq_of_eq ?_))
  show mfderiv 𝓘(ℝ, Coords) ((𝓡 2).prod (𝓡 1)) G p ξ = _
  rw [(h1.prodMk h2).mfderiv]
  rfl

/-- An angle in the open period for a point of the circle other than `1`. -/
lemma exists_angle_mem_Ioo {z : Circle} (hz : z ≠ 1) :
    ∃ σ ∈ Ioo 0 (2 * π), Circle.exp σ = z := by
  set w : Circle := z * Circle.exp π with hw
  have he : Circle.exp (Complex.arg (w : ℂ) + π) = z := by
    rw [Circle.exp_add, Circle.exp_arg, hw, mul_assoc, ← Circle.exp_add, ← two_mul,
      Circle.exp_two_pi, mul_one]
  refine ⟨_, ⟨by linarith [Complex.neg_pi_lt_arg (w : ℂ)], lt_of_le_of_ne
    (by linarith [Complex.arg_le_pi (w : ℂ)]) fun h => hz ?_⟩, he⟩
  rw [← he, h, Circle.exp_two_pi]

/-- Turning the second circle of the torus round reverses its orientation. -/
lemma isOrientationPreserving_turnSnd :
    IsOrientationPreserving Skein.Torus.orientation (-Skein.Torus.orientation)
      (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) := fun z => by
  obtain ⟨v, rfl⟩ : ∃ v, angleMap 1 v = z :=
    ⟨(Complex.arg z.1, Complex.arg z.2), by simp [angleMap, Circle.exp_arg]⟩
  let F : (ℝ × ℝ) →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hF : PreservesOrientationAt planeManifoldOrientation (-planeManifoldOrientation) F v := by
    have e : differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) F v = F := by
      show mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) F v = F
      rw [mfderiv_eq_fderiv, F.fderiv]
    refine (preservesOrientationAt_or_neg (o := planeManifoldOrientation)
      (o' := planeManifoldOrientation) ?_).resolve_left fun h => ?_
    · rw [e]
      exact Function.Involutive.bijective fun q => by simp [F]
    · have h' : PreservesOrientation F.toLinearMap planeOrientation planeOrientation := by
        unfold PreservesOrientationAt at h
        rwa [e] at h
      have := (preservesOrientation_self_iff_det_pos _ _).1 h'
      rw [← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ), Matrix.det_fin_two] at this
      simp [LinearMap.toMatrix_apply, F] at this
      linarith
  have hA := (contMDiff_angleMap 1).mdifferentiable (n := ∞) (by simp)
  refine PreservesOrientationAt.of_comp_right (isOrientationPreserving_angleMap v) ?_
    ((mdifferentiable_id.prodMap ((contMDiff_id (n := 1)).inv.mdifferentiable one_ne_zero)) _)
    (hA v)
  rw [show Prod.map (id : Circle → Circle) (fun z : Circle => z⁻¹) ∘ angleMap 1 =
    angleMap 1 ∘ F from funext fun q => by simp [angleMap, F, Circle.exp_neg]]
  exact PreservesOrientationAt.comp
    (show PreservesOrientationAt (-planeManifoldOrientation) (-Skein.Torus.orientation)
      (angleMap 1) (F v) from
      preservesOrientation_neg_iff.2 (isOrientationPreserving_angleMap (F v)))
    hF (hA (F v)) F.differentiableAt.mdifferentiableAt

/-- One of the two ways of factoring again preserves orientations. -/
lemma exists_isOrientationPreserving_refactor :
    ∃ b, IsOrientationPreserving (Skein.Torus.orientation.prod TQFT.circleOrientation)
      N.orientation (refactor ψ d b) := by
  let D := refactor ψ d false
  have hb : ∀ x, Bijective (differential productModel (𝓡 3) D x) := fun x =>
    bijective_differential (D.isLocalDiffeomorph x) (by simp)
  have key : ∀ o : ManifoldOrientation (𝓡 3) N.carrier,
      PreservesOrientationAt (Skein.Torus.orientation.prod TQFT.circleOrientation) o D
        ((1, 1), 1) →
      IsOrientationPreserving (Skein.Torus.orientation.prod TQFT.circleOrientation) o D :=
    fun o h y => h.of_isPreconnected (s := univ) isPreconnected_univ
      (fun z _ => (D.contMDiff.of_le (by simp)) z) (fun z _ => hb z) (mem_univ _) (mem_univ y)
  rcases preservesOrientationAt_or_neg (o := Skein.Torus.orientation.prod TQFT.circleOrientation)
    (o' := N.orientation) (hb ((1, 1), 1)) with h | h
  · exact ⟨false, key _ h⟩
  refine ⟨true, ?_⟩
  have hi : ContMDiff (𝓡 1) (𝓡 1) ∞ fun z : Circle => z⁻¹ := contMDiff_id.inv
  have hr : IsOrientationPreserving (Skein.Torus.orientation.prod TQFT.circleOrientation)
      (-(Skein.Torus.orientation.prod TQFT.circleOrientation))
      (Prod.map (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) (id : Circle → Circle)) :=
    (show -(Skein.Torus.orientation.prod TQFT.circleOrientation) =
      (-Skein.Torus.orientation).prod TQFT.circleOrientation from
        ManifoldOrientation.ext (funext fun x => (prodOrientation_neg_left _ _).symm)) ▸
      isOrientationPreserving_turnSnd.prodMap (isOrientationPreserving_id _)
        (mdifferentiable_id.prodMap (hi.mdifferentiable (by simp))) mdifferentiable_id
  have hD : (refactor ψ d true : Torus × Circle → N.carrier) =
      D ∘ Prod.map (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹)
        (id : Circle → Circle) := rfl
  rw [hD]
  intro x
  refine PreservesOrientationAt.comp
    (show PreservesOrientationAt (-(Skein.Torus.orientation.prod TQFT.circleOrientation))
      N.orientation D _ from ?_) (hr x) (D.contMDiff.mdifferentiableAt (by simp))
    (((mdifferentiable_id.prodMap (hi.mdifferentiable (by simp))).prodMap mdifferentiable_id) x)
  have := preservesOrientation_neg_iff.2 (key _ h
    (Prod.map (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) (id : Circle → Circle) x))
  exact Eq.mp (congrArg (PreservesOrientation _ _)
    (neg_neg (N.orientation.orient (D (Prod.map
      (Prod.map (id : Circle → Circle) fun z : Circle => z⁻¹) (id : Circle → Circle) x))))) this

/-- The circle turned a quarter back preserves its orientation. -/
lemma isOrientationPreserving_mul_exp (c : ℝ) :
    IsOrientationPreserving TQFT.circleOrientation TQFT.circleOrientation
      fun z : Circle => z * Circle.exp c := fun z => by
  obtain ⟨t, rfl⟩ := Circle.exp_surjective z
  have he : MDifferentiable 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp :=
    (contMDiff_circleExp (m := 1)).mdifferentiable one_ne_zero
  refine PreservesOrientationAt.of_comp_right (TQFT.isOrientationPreserving_circleExp t) ?_
    (((contMDiff_id (n := 1)).mul contMDiff_const).mdifferentiable one_ne_zero _) (he _)
  rw [show (fun z : Circle => z * Circle.exp c) ∘ Circle.exp = Circle.exp ∘ fun y : ℝ => y + c from
    funext fun y => (Circle.exp_add y c).symm]
  exact PreservesOrientationAt.comp (TQFT.isOrientationPreserving_circleExp _)
    (preservesOrientationAt_line_of_deriv_pos (by simp)) (he _)
    (differentiableAt_id.add_const c).mdifferentiableAt

/-- The torus of the third and first circles times the second circle, the times a quarter back,
is carried to `N` preserving orientations, and polynomials threaded along a circle of the first
kind framed along the third one and along a straight circle of the third kind are there the
product of their values at the longitude and the meridian. -/
theorem exists_torusFactor (x : T.carrier) (hx : (ψ x).2 ≠ 1) (τ : Circle)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) {v₁ : EuclideanSpace ℝ (Fin 1)} (hv₁ : v₁ ≠ 0) :
    ∃ e : (FlatTorus.Space 2 × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier,
      IsOrientationPreserving (FlatTorus.orientedTorus.orientation.prod TQFT.circleOrientation)
        N.orientation e ∧
      ∀ {R : Type} [CommRing R] {A : Rˣ} {j : FlatTorus.Space 2 × openUnitInterval → N.carrier}
        (hj : ContMDiff ((𝓡 2).prod 𝓘(ℝ)) (𝓡 3) ∞ j) (hji : Injective j)
        (hjo : IsOrientationPreserving
          (Skein.thickeningOrientation FlatTorus.orientedTorus.orientation) N.orientation j),
        (∀ y (h : openUnitInterval), j (y, h) = e (y, Circle.exp (2 * π * h))) →
        ∀ (C : FramedLink (𝓡 3) N.carrier) (h : C.numComponents = 2),
          (∀ t, C.band (Fin.cast h.symm 0) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
            ⟨(ψ.symm (Circle.exp (2 * π * t), 1), τ),
              ((0 : EuclideanSpace ℝ (Fin 2)), v₁)⟩) →
          (∀ t, C.band (Fin.cast h.symm 1) t = tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d
            ⟨(x, Circle.exp (2 * π * t)), (v, (0 : EuclideanSpace ℝ (Fin 1)))⟩) →
          ∀ P Q : Polynomial R,
            SkeinModule.threadEach N.orientation A C (fun i => if (i : ℕ) = 0 then Q else P) =
              SkeinModule.map R A hj hji hjo
                (SkeinAlgebra.inducedMap R A FlatTorus.torusDiffeomorph.symm.contMDiff
                  FlatTorus.torusDiffeomorph.symm.injective
                  FlatTorus.isOrientationPreserving_torusDiffeomorph_symm
                  (aeval (threaded A 1 0) P * aeval (threaded A 0 1) Q :
                    SkeinAlgebra Skein.Torus.orientation R A)) := by
  obtain ⟨b, hb⟩ := exists_isOrientationPreserving_refactor ψ d
  set θ := FlatTorus.torusDiffeomorph
  let back : Circle ≃ₘ⟮𝓡 1, 𝓡 1⟯ Circle :=
    { toEquiv := Equiv.mulRight (Circle.exp (-(π / 2)))
      contMDiff_toFun := contMDiff_id.mul contMDiff_const
      contMDiff_invFun := contMDiff_id.mul contMDiff_const }
  let e : (FlatTorus.Space 2 × Circle) ≃ₘ⟮(𝓡 2).prod (𝓡 1), 𝓡 3⟯ N.carrier :=
    (θ.prodCongr back).trans (refactor ψ d b)
  have hθ : IsOrientationPreserving FlatTorus.orientedTorus.orientation Skein.Torus.orientation θ :=
    ManifoldOrientation.isOrientationPreserving_comap Skein.Torus.orientation θ
      (θ.contMDiff.of_le (by simp)) FlatTorus.bijective_differential_torusDiffeomorph
  refine ⟨e, hb.comp (hθ.prodMap (isOrientationPreserving_mul_exp _)
    (θ.contMDiff.mdifferentiable (by simp)) (back.contMDiff.mdifferentiable (by simp)))
    ((refactor ψ d b).contMDiff.mdifferentiable (by simp))
    ((θ.prodCongr back).contMDiff.mdifferentiable (by simp)), ?_⟩
  intro R _ A j hj hji hjo hje C h h₀ h₁ P Q
  have hcomp : thickTime (refactor ψ d b) = j ∘ Prod.map θ.symm id := funext fun q => by
    show refactor ψ d b (q.1, Circle.exp (2 * π * q.2 - π / 2)) = j (θ.symm q.1, q.2)
    rw [hje]
    show _ = refactor ψ d b (θ (θ.symm q.1), Circle.exp (2 * π * q.2) * Circle.exp (-(π / 2)))
    rw [θ.apply_symm_apply, ← Circle.exp_add, ← sub_eq_add_neg]
  have hθs := Skein.contMDiff_thicken (F := Torus) θ.symm.contMDiff
  have hΨ : ContMDiff thickModel (𝓡 3) ∞ (thickTime (refactor ψ d b)) := hcomp ▸ hj.comp hθs
  have hΨi : Injective (thickTime (refactor ψ d b)) :=
    hcomp ▸ hji.comp (θ.symm.injective.prodMap injective_id)
  have hΨo : IsOrientationPreserving (Skein.thickeningOrientation Skein.Torus.orientation)
      N.orientation (thickTime (refactor ψ d b)) :=
    hcomp ▸ hjo.comp (Skein.isOrientationPreserving_thicken θ.symm.contMDiff
      FlatTorus.isOrientationPreserving_torusDiffeomorph_symm) (hj.mdifferentiable (by simp))
        (hθs.mdifferentiable (by simp))
  set s : ℝ := if b then -1 else 1 with hs
  have hss : ∀ y : ℝ, s * (s * y) = y := fun y => by rw [hs]; cases b <;> simp
  let A₀ : ℝ × ℝ → T.carrier := ψ.symm ∘ angleMap 1
  have hA₀ : ∀ p, Bijective (differential 𝓘(ℝ, ℝ × ℝ) (𝓡 2) A₀ p) := fun p => by
    rw [differential_comp (ψ.symm.contMDiff.mdifferentiableAt (by simp))
      ((contMDiff_angleMap 1).mdifferentiableAt (by simp))]
    refine (bijective_differential (ψ.symm.isLocalDiffeomorph _) (by simp)).comp ?_
    rw [differential_angleMap_eq]
    exact differential_angleMap_bijective _
  obtain ⟨a, ha⟩ := Circle.exp_surjective τ
  obtain ⟨σ, hσ, hσx⟩ := exists_angle_mem_Ioo hx
  obtain ⟨u, hu⟩ := Circle.exp_surjective (ψ x).1
  have hAx : A₀ (u, σ) = x := by
    show ψ.symm (angleMap 1 (u, σ)) = x
    rw [show angleMap 1 (u, σ) = ψ x from Prod.ext (by simp [angleMap, hu]) (by simp [angleMap, hσx]),
      ψ.symm_apply_apply]
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, differential 𝓘(ℝ) (𝓡 1) Circle.exp a κ = v₁ := by
    rw [TQFT.differential_circleExp]
    exact ⟨(TQFT.circleVelocityEquiv _).symm _, (TQFT.circleVelocityEquiv _).apply_symm_apply _⟩
  obtain ⟨w, hw⟩ := (hA₀ (u, σ)).surjective v
  have hκ0 : κ ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hκ
    exact hv₁ hκ.symm
  have hw0 : (s * w.1, w.2) ≠ (0 : ℝ × ℝ) := fun h0 => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
    have h2 : w = 0 := Prod.ext (by simpa [hss] using congrArg (s * ·) h1) h2
    rw [h2, map_zero] at hw
    exact hv hw.symm
  refine (threadEach_pair_eq (R := R) (A := A) (oN := N.orientation)
    (refactor ψ d b).contMDiff (refactor ψ d b).injective
    (fun y => (bijective_differential ((refactor ψ d b).isLocalDiffeomorph y) (by simp)).injective)
    hΨ hΨi hΨo (a := a) (u := s * u) hσ hκ0 hw0 C h b (fun t => ?_) (fun t => ?_) P Q).trans ?_
  · rw [h₀, framedPoint_refactor]
    refine congrArg (tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d) (Bundle.TotalSpace.ext ?_ ?_)
    · cases b <;> simp [direction, angleMap, ha, mul_comm t]
    · refine heq_of_eq (Prod.ext ?_ ?_)
      · simp only [direction, mul_zero, Prod.mk_zero_zero, map_zero]
      · cases b <;> simp [direction, hκ]
  · rw [h₁, framedPoint_refactor]
    refine congrArg (tangentMap ((𝓡 2).prod (𝓡 1)) (𝓡 3) d) (Bundle.TotalSpace.ext ?_ ?_)
    · simp only [direction, ← hs, Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_zero,
        Prod.mk_add_mk, add_zero, zero_add, hss]
      exact Prod.ext hAx.symm (by rw [mul_comm t])
    · refine heq_of_eq (Prod.ext ?_ ?_)
      · simp only [direction, ← hs, Matrix.cons_val_zero, Prod.smul_mk, smul_eq_mul, mul_zero,
          Prod.mk_add_mk, add_zero, zero_add, hss]
        exact hw.symm
      · simp [direction]
  exact (SkeinModule.map_map_apply hcomp hθs (θ.symm.injective.prodMap injective_id)
    (Skein.isOrientationPreserving_thicken θ.symm.contMDiff
      FlatTorus.isOrientationPreserving_torusDiffeomorph_symm) hj hji hjo hΨ hΨi hΨo _).symm

end Canon.SectorTrace

end
