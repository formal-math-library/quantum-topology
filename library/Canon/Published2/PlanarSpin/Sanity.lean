/-
Tests of the spin structure of a surface immersed in the plane.
-/
import Canon.Lemmas.LieGroup.UnitsComplex.Abelian
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Published2.PlanarSpin

/-!
# Tests of the spin structure of a surface immersed in the plane

* Values: the spin structure counts the turns of the images of the tangent vectors, given by the
  degree of their directions or by an angle.  On the field of velocity vectors of a closed curve
  whose image has no double points the value is `-1`.
* The plane has one spin structure, that of the identity.
* The choice of linear coordinates on the plane is immaterial.
* On an open subset of the plane the vectors themselves are counted.
* The inclusion of the punctured plane and the immersion `u ↦ u ^ 2` have two different spin
  structures.
-/

namespace Published2.PlanarSpinSanity

open scoped Manifold ContDiff
open Manifold Manifold.PuncturedTangentBundle PlanarSpin

attribute [local instance] Complex.finrank_real_complex_fact

section General

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]
  {f : S → ℂ} {hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f} {hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p)}
  {v₀ : PuncturedTangentBundle I S}

/-- The spin structure is the winding sign of the lemma library. -/
theorem spinStructure_toMonoidHom :
    (spinStructure f hf hf' v₀).1 = FundamentalGroup.windingSign (planeDirection f hf hf') v₀ :=
  MonoidHom.ext fun _ => congrArg (zpowersHom ℤˣ (-1)) (Circle.ofAdd_round_monodromy_exp _ _)

/-- Value. On an element that represents the loop `c` of nonzero tangent vectors, the spin structure
takes the value `(-1) ^ n`, where `n` is the degree of the map `z ↦ df(c z) / ‖df(c z)‖` of the
circle. -/
theorem spinStructure_of_representsLoop {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    {c : C(Circle, PuncturedTangentBundle I S)} (hg : FundamentalGroup.RepresentsLoop g c) :
    (spinStructure f hf hf' v₀).1 g =
      (-1 : ℤˣ) ^ Circle.degree ((planeDirection f hf hf').comp c) := by
  rw [spinStructure_toMonoidHom, FundamentalGroup.windingSign_of_representsLoop _ hg]

/-- Value, in angles. On an element that represents the loop `c` of nonzero tangent vectors, with
`df(c (exp (i t))) = r(t) exp (i θ(t))` for a positive `r` and a continuous angle `θ` that grows by
`2πn` around the circle, the spin structure takes the value `(-1) ^ n`. -/
theorem spinStructure_of_angle {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    {c : C(Circle, PuncturedTangentBundle I S)} (hg : FundamentalGroup.RepresentsLoop g c)
    {r θ : ℝ → ℝ} (hr : ∀ t, 0 < r t) (hθ : Continuous θ)
    (h : ∀ t, planeVector f (c (Circle.exp t)) = r t * Complex.exp (θ t * Complex.I)) {n : ℤ}
    (hn : θ (2 * Real.pi) = θ 0 + n * (2 * Real.pi)) :
    (spinStructure f hf hf' v₀).1 g = (-1 : ℤˣ) ^ n := by
  rw [spinStructure_of_representsLoop hg, Circle.degree_eq_of_lift hθ (d := n) (t := 0)]
  · intro t
    apply Circle.ext
    show _ = planeVector f (c (Circle.exp t)) / ‖planeVector f (c (Circle.exp t))‖
    rw [h, Circle.coe_exp, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (hr t).le, mul_div_cancel_left₀]
    exact Complex.ofReal_ne_zero.2 (hr t).ne'
  · rw [zero_add, hn]

omit [Fact (Module.finrank ℝ E = 2)] [ConnectedSpace S] in
/-- The vector that the differential of the immersion `f` makes of the velocity of a curve is the
velocity of its image. -/
theorem hasDerivAt_comp (hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f) (γ : Circle → S)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t))
    (hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (γ (Circle.exp t)))
      (planeVector f (tangentLift γ hγ hreg (Circle.exp s))) s := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) s :=
    hγ.mdifferentiableAt (by simp)
  let L : ℝ →L[ℝ] ℂ := (mfderiv I 𝓘(ℝ, ℂ) f (γ (Circle.exp s))).comp
    (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) s)
  have h2 : HasFDerivAt (fun t : ℝ => f (γ (Circle.exp t))) L s :=
    hasMFDerivAt_iff_hasFDerivAt.1 (HasMFDerivAt.comp (f := fun t : ℝ => γ (Circle.exp t)) s
      ((hf _).mdifferentiableAt one_ne_zero).hasMFDerivAt h1.hasMFDerivAt)
  have h3 : planeVector f (tangentLift γ hγ hreg (Circle.exp s)) =
      mfderiv I 𝓘(ℝ, ℂ) f (γ (Circle.exp s))
        (mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) s (1 : ℝ)) :=
    congrArg (mfderiv I 𝓘(ℝ, ℂ) f (γ (Circle.exp s)))
      (mfderiv_circle_mul_exp γ (hγ.of_le (by simp)) s)
  rw [h3]
  exact h2.hasDerivAt

/-- **Value on simple closed curves.**  A smooth regular closed curve of the surface whose image in
the plane has no double points has the value `-1` on its field of velocity vectors: the tangent of a
simple closed curve of the plane turns once. -/
theorem spinStructure_tangentLift {γ : Circle → S} (hinj : Function.Injective fun z => f (γ z))
    {hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ fun t : ℝ => γ (Circle.exp t)}
    {hreg : ∀ t : ℝ, mfderiv 𝓘(ℝ, ℝ) I (fun t : ℝ => γ (Circle.exp t)) t ≠ 0}
    {g : FundamentalGroup (PuncturedTangentBundle I S) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift γ hγ hreg)) :
    (spinStructure f hf hf' v₀).1 g = -1 := by
  rw [spinStructure_of_representsLoop hg]
  exact (Circle.odd_degree_unitDirection_of_hasDerivAt (g := fun z => f (γ z)) hinj
    ((⟨planeVector f, continuous_planeVector hf⟩ : C(PuncturedTangentBundle I S, ℂ)).comp
      (tangentLift γ hγ hreg)) (fun z => planeVector_ne_zero hf' _)
    (hasDerivAt_comp hf γ hγ hreg)).neg_one_zpow

end General

section Plane

/-- The differentials of the identity of the plane are injective. -/
theorem injective_mfderiv_id (p : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (id : ℂ → ℂ) p) := by
  rw [mfderiv_id]
  exact fun _ _ h => h

/-- **The plane.**  The plane has exactly one spin structure, the spin structure of the identity. -/
theorem eq_spinStructure_id {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ}
    (ξ : Surface.SpinStructureB 𝓘(ℝ, ℂ) ℂ v₀) :
    ξ = spinStructure id contMDiff_id injective_mfderiv_id v₀ := by
  refine Surface.SpinStructureB.ext ?_
  rw [Surface.eq_windingSign_direction_of_plane ξ, Surface.eq_windingSign_direction_of_plane
    (spinStructure id contMDiff_id injective_mfderiv_id v₀)]

/-- The differentials of a linear isomorphism of the plane are injective. -/
theorem injective_mfderiv_linear (A : ℂ ≃L[ℝ] ℂ) (p : ℂ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) A p) := by
  rw [mfderiv_eq_fderiv, A.fderiv]
  exact A.injective

end Plane

section Coordinates

universe u

variable {E H : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fact (Module.finrank ℝ E = 2)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S]
  [ChartedSpace H S] [IsManifold I 1 S] [ConnectedSpace S]
  {f : S → ℂ} {hf : ContMDiff I 𝓘(ℝ, ℂ) 1 f} {hf' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) f p)}
  {v₀ : PuncturedTangentBundle I S}

/-- The choice of linear coordinates on the plane is immaterial: an immersion `f` and its
composition `A ∘ f` with a linear isomorphism of the plane, which may reverse the orientation, have
the same spin structure. -/
theorem spinStructure_linear_comp (A : ℂ ≃L[ℝ] ℂ) (hA : ContMDiff I 𝓘(ℝ, ℂ) 1 (A ∘ f))
    (hA' : ∀ p, Function.Injective (mfderiv I 𝓘(ℝ, ℂ) (A ∘ f) p)) :
    spinStructure (A ∘ f) hA hA' v₀ = spinStructure f hf hf' v₀ := by
  let D : C(PuncturedTangentBundle I S, PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ) :=
    ⟨fun v => ⟨⟨f v.1.1, planeVector f v⟩, planeVector_ne_zero hf' v⟩,
      continuous_mk (hf.continuous.comp proj.continuous) (continuous_planeVector hf)
        (planeVector_ne_zero hf')⟩
  have h1 : planeDirection (A ∘ f) hA hA' =
      (planeDirection A A.contDiff.contMDiff (injective_mfderiv_linear A)).comp D := by
    ext v
    have h : planeVector (A ∘ f) v = planeVector A (D v) :=
      DFunLike.congr_fun (mfderiv_comp v.1.1 (A.contDiff.contMDiff.mdifferentiableAt one_ne_zero)
        ((hf v.1.1).mdifferentiableAt one_ne_zero)) v.1.2
    exact congrArg (fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ)) h
  have h2 : planeDirection f hf hf' =
      (planeDirection id contMDiff_id injective_mfderiv_id).comp D := by
    ext v
    have h : planeVector f v = planeVector id (D v) := by
      show _ = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) id (f v.1.1) (planeVector f v)
      rw [mfderiv_id]
      rfl
    exact congrArg (fun w : ℂ => w / ((‖w‖ : ℝ) : ℂ)) h
  have h3 : ∀ (d : C(PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂ, Circle)) (g),
      FundamentalGroup.windingSign (d.comp D) v₀ g =
        FundamentalGroup.windingSign d (D v₀) (FundamentalGroup.map D v₀ g) := fun d g =>
    congrArg (fun γ => (-1 : ℤˣ) ^ Multiplicative.toAdd (Circle.fundamentalGroupEquiv (d (D v₀)) γ))
      (FundamentalGroup.map_comp_apply d D v₀ g)
  refine Surface.SpinStructureB.ext (MonoidHom.ext fun g => ?_)
  rw [spinStructure_toMonoidHom, spinStructure_toMonoidHom, h1, h2, h3, h3,
    ← spinStructure_toMonoidHom, ← spinStructure_toMonoidHom, eq_spinStructure_id (spinStructure A _ _ _)]

end Coordinates

section Domain

variable (U : TopologicalSpace.Opens ℂ)

/-- The differentials of the inclusion of an open subset in the plane are injective. -/
theorem injective_mfderiv_opens (p : U) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (Subtype.val : U → ℂ) p) := by
  rw [mfderiv_opens_subtype_val]
  exact fun _ _ h => h

/-- **Planar domains.**  On a connected open subset of the plane, the spin structure of the
inclusion counts the turns of the vectors themselves: for a loop `c` of nonzero tangent vectors
whose vectors are `r(t) exp (i θ(t))`, with an angle `θ` that grows by `2πn` around the circle, the
value is `(-1) ^ n`. -/
theorem spinStructure_opens [ConnectedSpace U] {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) U}
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) U) v₀}
    {c : C(Circle, PuncturedTangentBundle 𝓘(ℝ, ℂ) U)} (hg : FundamentalGroup.RepresentsLoop g c)
    {r θ : ℝ → ℝ} (hr : ∀ t, 0 < r t) (hθ : Continuous θ)
    (h : ∀ t, vector (c (Circle.exp t)) = r t * Complex.exp (θ t * Complex.I)) {n : ℤ}
    (hn : θ (2 * Real.pi) = θ 0 + n * (2 * Real.pi)) :
    (spinStructure (Subtype.val : U → ℂ) contMDiff_subtype_val (injective_mfderiv_opens U) v₀).1 g =
      (-1 : ℤˣ) ^ n :=
  spinStructure_of_angle hg hr hθ (fun t => by
    rw [← h t, planeVector, mfderiv_opens_subtype_val]
    rfl) hn

end Domain

section PuncturedPlane

attribute [local instance] connectedSpace_units_complex

/-- The inclusion of the punctured plane in the plane is an immersion. -/
theorem injective_mfderiv_val (u : ℂˣ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂˣ => (w : ℂ)) u) := by
  rw [show (fun w : ℂˣ => (w : ℂ)) = Units.val from rfl, LieGroup.UnitsComplex.mfderiv_val]
  exact fun _ _ h => h

/-- Squaring is a smooth map from the punctured plane to the plane. -/
theorem contMDiff_sq : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun u : ℂˣ => (u : ℂ) ^ 2 :=
  (contDiff_id.pow 2).contMDiff.comp Units.contMDiff_val

/-- Squaring is an immersion of the punctured plane in the plane. -/
theorem injective_mfderiv_sq (u : ℂˣ) :
    Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂˣ => (w : ℂ) ^ 2) u) := by
  rw [(LieGroup.UnitsComplex.hasMFDerivAt_comp_val u
    ((hasDerivAt_pow 2 (u : ℂ)).hasFDerivAt.restrictScalars ℝ)).mfderiv]
  exact fun a b h => mul_right_cancel₀ (M₀ := ℂ)
    (mul_ne_zero (Nat.cast_ne_zero.2 two_ne_zero) (pow_ne_zero _ u.ne_zero)) h

/-- **Two immersions of the punctured plane.**  On the field of velocity vectors of the unit circle,
the spin structure of the inclusion in the plane has the value `-1`, and the spin structure of the
immersion `u ↦ u ^ 2`, which wraps the circle twice around the origin, has the value `1`. -/
theorem spinStructure_unitsCircle {v₀ : PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ}
    {g : FundamentalGroup (PuncturedTangentBundle 𝓘(ℝ, ℂ) ℂˣ) v₀}
    (hg : FundamentalGroup.RepresentsLoop g (tangentLift (I := 𝓘(ℝ, ℂ)) (unitsCircleThrough 1)
      (contMDiff_unitsCircleThrough 1) (mfderiv_unitsCircleThrough_ne_zero 1)))
    {h₁ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun u : ℂˣ => (u : ℂ)}
    {h₁' : ∀ u, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂˣ => (u : ℂ)) u)}
    {h₂ : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) 1 fun u : ℂˣ => (u : ℂ) ^ 2}
    {h₂' : ∀ u, Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun u : ℂˣ => (u : ℂ) ^ 2) u)} :
    (spinStructure (fun u : ℂˣ => (u : ℂ)) h₁ h₁' v₀).1 g = -1 ∧
      (spinStructure (fun u : ℂˣ => (u : ℂ) ^ 2) h₂ h₂' v₀).1 g = 1 := by
  refine ⟨spinStructure_tangentLift
    (fun a b hab => unitsCircleThrough_injective 1 (Units.ext hab)) hg, ?_⟩
  rw [spinStructure_of_angle hg (r := fun _ => 2) (θ := fun t => 2 * t + Real.pi / 2) (n := 2)
    (fun _ => two_pos) (by fun_prop) (fun t => ?_) (by push_cast; ring)]
  · rfl
  · have h1 := hasDerivAt_comp contMDiff_sq (unitsCircleThrough 1) (contMDiff_unitsCircleThrough 1)
      (mfderiv_unitsCircleThrough_ne_zero 1) t
    have h2 := (hasDerivAt_unitsCircleThrough 1 t).pow 2
    have h3 : ((unitsCircleThrough 1 (Circle.exp t) : ℂˣ) : ℂ) = Complex.exp (t * Complex.I) := by
      rw [← Circle.coe_exp]
      exact one_mul _
    have h4 : Complex.exp (((2 * t + Real.pi / 2 : ℝ) : ℂ) * Complex.I) =
        Complex.exp (t * Complex.I) ^ 2 * Complex.I := by
      rw [show ((2 * t + Real.pi / 2 : ℝ) : ℂ) * Complex.I =
        (2 : ℕ) * (t * Complex.I) + Real.pi / 2 * Complex.I by push_cast; ring, Complex.exp_add,
        Complex.exp_nat_mul, Complex.exp_pi_div_two_mul_I]
    rw [h1.unique h2, h3, h4, Circle.coe_exp]
    push_cast
    ring

end PuncturedPlane

end Published2.PlanarSpinSanity
