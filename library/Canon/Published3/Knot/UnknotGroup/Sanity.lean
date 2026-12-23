/-
Tests for the isomorphism of the group of the unknot with the integers.
-/
import Canon.Published3.Knot.UnknotGroup
import Canon.Knot.Ambient
import Canon.Lemmas.Knot.GreatCircleLinking

/-!
# Tests for `Published3.unknotGroupEquiv`

* The integer of a loop from the angle of its last two coordinates.  Values: the curve that runs `m`
  times along the unknot and `n` times around it goes to `n`.
* The isomorphism does not depend on the base point.
* The integer of a loop is its linking number with the unknot.
* Every subset of the 3-sphere that a homeomorphism carries onto the unknot has an infinite cyclic
  group.
-/

noncomputable section

namespace Published3.UnknotGroupSanity

open Metric
open scoped Manifold ContDiff unitInterval

/-- The isomorphism is the one of the lemma library. -/
theorem unknotGroupEquiv_eq_groupEquivOfEq (x : ↥(Knot.sphereUnknotᶜ))
    (g : FundamentalGroup ↥(Knot.sphereUnknotᶜ) x) :
    unknotGroupEquiv x g = Sphere3.groupEquivOfEq rfl x g := by
  obtain ⟨γ, rfl⟩ := Path.Homotopic.Quotient.mk_surjective (FundamentalGroup.toPath g)
  exact windingNumber_unknotAngle x _

/-- The integer of a loop from a polar form of its last two coordinates. -/
theorem unknotGroupEquiv_eq_iff {x : ↥(Knot.sphereUnknotᶜ)} (γ : Path x x) (Θ : C(I, ℝ))
    (ρ : I → ℝ) (hρ : ∀ s, 0 < ρ s) (h2 : ∀ s, (γ s).1.1 2 = ρ s * Real.cos (Θ s))
    (h3 : ∀ s, (γ s).1.1 3 = ρ s * Real.sin (Θ s)) (k : ℤ) :
    unknotGroupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd k ↔ Θ 1 = Θ 0 + k * (2 * Real.pi) := by
  rw [unknotGroupEquiv_eq_groupEquivOfEq]
  exact Sphere3.groupEquivOfEq_eq_iff rfl γ Θ ρ hρ h2 h3 k

/-- The point `(a cos θ, a sin θ, b cos φ, b sin φ)` of the 3-sphere, for `a² + b² = 1` and
`b > 0`. -/
def torusPoint (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : 0 < b) (θ φ : ℝ) :
    ↥(Knot.sphereUnknotᶜ) :=
  ⟨⟨!₂[a * Real.cos θ, a * Real.sin θ, b * Real.cos φ, b * Real.sin φ], by
    rw [mem_sphere_zero_iff_norm, ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_four]
    simp
    nlinarith [Real.sin_sq_add_cos_sq θ, Real.sin_sq_add_cos_sq φ]⟩, by
    rintro ⟨h2, h3⟩
    simp [hb.ne'] at h2 h3
    nlinarith [Real.sin_sq_add_cos_sq φ]⟩

/-- The closed curve on a torus around the unknot that runs `m` times along the unknot and `n` times
around it. -/
def torusLoop (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : 0 < b) (m n : ℤ) :
    Path (torusPoint a b hab hb 0 0) (torusPoint a b hab hb 0 0) where
  toFun s := torusPoint a b hab hb (m * (2 * Real.pi * s)) (n * (2 * Real.pi * s))
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    fun_prop
  source' := by simp
  target' := by
    have hs (k : ℤ) : Real.sin (k * (2 * Real.pi)) = 0 := by
      simpa using Real.sin_add_int_mul_two_pi 0 k
    simp [torusPoint, Real.cos_int_mul_two_pi, hs]

/-- Values. The curve that runs `m` times along the unknot and `n` times around it goes to `n`. -/
theorem unknotGroupEquiv_torusLoop (a b : ℝ) (hab : a ^ 2 + b ^ 2 = 1) (hb : 0 < b) (m n : ℤ) :
    unknotGroupEquiv _ (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk
      (torusLoop a b hab hb m n))) = Multiplicative.ofAdd n := by
  refine (unknotGroupEquiv_eq_iff _ ⟨fun s => n * (2 * Real.pi * s), by fun_prop⟩ (fun _ => b)
    (fun _ => hb) (fun s => rfl) (fun s => rfl) n).2 ?_
  simp

/-- The isomorphism does not depend on the base point. -/
theorem unknotGroupEquiv_mulEquivOfPath {x y : ↥(Knot.sphereUnknotᶜ)} (δ : Path x y)
    (g : FundamentalGroup ↥(Knot.sphereUnknotᶜ) x) :
    unknotGroupEquiv y (FundamentalGroup.fundamentalGroupMulEquivOfPath δ g) =
      unknotGroupEquiv x g := by
  rw [unknotGroupEquiv_eq_groupEquivOfEq, unknotGroupEquiv_eq_groupEquivOfEq]
  exact Sphere3.groupEquivOfEq_transport rfl δ g

/-- The integer of a loop is its linking number with the unknot, by the formula of Gauss for the
stereographic images in `ℝ³`: here `K` is a knot of `ℝ³` whose image in the 3-sphere is the unknot,
directed as `(cos t, sin t, 0, 0)`, and `c` is a closed curve off it. -/
theorem unknotGroupEquiv_eq_curveLinkingNumber {K : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1}
    (hK : ∀ t, ((K.toSphere 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    {c : ℝ → EuclideanSpace ℝ (Fin 3)} (hc : ContDiff ℝ 1 c)
    (hp : Function.Periodic c (2 * Real.pi)) (hne : ∀ u t, K 0 u ≠ c t)
    {x : ↥(Knot.sphereUnknotᶜ)} (γ : Path x x)
    (hγ : ∀ s : I, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      Knot.stereoInv (c (2 * Real.pi * s))) :
    unknotGroupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (Knot.curveLinkingNumber (K 0) c) := by
  have hK' : K.toSphere = Knot.SphereTube.greatCircle := Knot.Link.ext fun i t => by
    rw [Subsingleton.elim i 0]
    exact Subtype.ext ((hK t).trans (Knot.SphereTube.coe_greatCircle 0 t).symm)
  let b : ↥(Set.range (K 0))ᶜ := ⟨c 0, fun ⟨u, hu⟩ => hne u 0 hu⟩
  let q : Path b b :=
    { toFun := fun s => ⟨c (2 * Real.pi * s), fun ⟨u, hu⟩ => hne u _ hu⟩
      continuous_toFun := Continuous.subtype_mk (hc.continuous.comp (by fun_prop)) _
      source' := Subtype.ext (by simp [b])
      target' := Subtype.ext (by simpa using hp 0) }
  have h1 := Knot.toAdd_linkingHom_mul ((K.contDiff 0).of_le (by simp)) (K.periodic 0) hc hne q
    fun s => rfl
  rw [Knot.SphereTube.linkingHom_eq_stereoWindingHom hK'] at h1
  have h2 : Knot.SphereTube.stereoWindingHom hK' b
      (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk q)) =
      unknotGroupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) := by
    rw [unknotGroupEquiv_eq_groupEquivOfEq]
    exact Sphere3.groupEquivOfEq_congr (Knot.SphereTube.range_greatCircle 0) rfl
      (q.map (Knot.SphereTube.stereoComplMap hK').continuous) γ fun s => (hγ s).symm
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  rw [h2] at h1
  rw [Knot.curveLinkingNumber, ← h1, mul_div_cancel_right₀ _ hpi, round_intCast]
  rfl

/-- For a link of `ℝ³` with two components, the first of which is the unknot in the 3-sphere, the
second component represents the linking number of the two. -/
theorem unknotGroupEquiv_eq_linkingNumber {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 2}
    (hL : ∀ t, ((L.toSphere 0 t : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
      EuclideanSpace ℝ (Fin 4)) = !₂[Real.cos t, Real.sin t, 0, 0])
    {x : ↥(Knot.sphereUnknotᶜ)} (γ : Path x x)
    (hγ : ∀ s : I, (γ s : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      L.toSphere 1 (2 * Real.pi * s)) :
    unknotGroupEquiv x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
      Multiplicative.ofAdd (L.linkingNumber 0 1) := by
  rw [Knot.Link.linkingNumber, if_neg (by decide)]
  exact unknotGroupEquiv_eq_curveLinkingNumber (K := L.component 0) hL
    ((L.contDiff 1).of_le (by simp)) (L.periodic 1)
    (fun u t h => absurd (L.injective h).1 (by decide)) γ hγ

/-- Every unknotted subset of the 3-sphere, one that a homeomorphism carries onto the unknot, has an
infinite cyclic group. -/
theorem nonempty_mulEquiv_of_coarseEquivalent {K : Set (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (h : Knot.CoarseEquivalent K Knot.sphereUnknot) (x : ↥(Kᶜ)) :
    Nonempty (FundamentalGroup ↥(Kᶜ) x ≃* Multiplicative ℤ) := by
  obtain ⟨f, hf⟩ := h
  let e : ↥(Kᶜ) ≃ₜ ↥(Knot.sphereUnknotᶜ) := f.subtype fun y => by
    rw [Set.mem_compl_iff, Set.mem_compl_iff, ← hf, f.injective.mem_set_image]
  exact ⟨(FundamentalGroup.mulEquivOfHomotopyEquiv e.toHomotopyEquiv x).trans (unknotGroupEquiv _)⟩

end Published3.UnknotGroupSanity

end
