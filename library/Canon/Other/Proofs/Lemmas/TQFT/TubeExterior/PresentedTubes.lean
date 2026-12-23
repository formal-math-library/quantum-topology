import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.FramedSurgery
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.LinkingRelation
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.PresentedValues
import Canon.Other.Proofs.Lemmas.TQFT.TubeExterior.SurgeryPresentation
import Canon.Other.Proofs.Lemmas.Topology.GluedCohomology

/-!
# Values on tubes in a presented manifold

Tubes in a manifold given by surgery on a framed link, their cores coming from space: the values
on their meridians and longitudes of a class of the complement of the cores are among those that
the linking matrix of the link and the cores allows.

## Main results

* `Canon.IsEmbeddedTubeFamily.values_mem_linkingRelation`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff Matrix

namespace Canon

/-- Loops at possibly different base points with the same points have one class. -/
theorem loopCycleClass_congr {X : Type} [TopologicalSpace X] {x y : X} {p : Path x x}
    {q : Path y y} (h : ∀ t, p t = q t) : loopCycleClass p = loopCycleClass q := by
  obtain rfl : x = y := p.source.symm.trans ((h 0).trans q.source)
  rw [Path.ext (funext h)]

/-- The class of a loop that spans a disc vanishes. -/
theorem loopCycleClass_eq_zero_of_disc {X : Type} [TopologicalSpace X] {x : X} (p : Path x x)
    (D : C(ℂ, X)) (h : ∀ t : unitInterval, p t = D (unitPoint t)) : loopCycleClass p = 0 := by
  let c : Path (unitPoint 0) (unitPoint 0) :=
    { toFun := fun t => unitPoint t
      continuous_toFun := contDiff_unitPoint.continuous.comp continuous_subtype_val
      source' := rfl
      target' := by rw [← unitPoint_add_one 0]; simp }
  rw [loopCycleClass_congr (q := c.map D.continuous) h,
    loopCycleClass_homotopic ((SimplyConnectedSpace.paths_homotopic c (Path.refl _)).map D),
    ← loopCycleClass_refl (D (unitPoint 0))]
  exact loopCycleClass_congr fun _ => rfl

namespace IsEmbeddedTubeFamily

section Scaled

variable {ι : Type*} {Z : Type} [TopologicalSpace Z] {θ : ι → Circle × ℂ → Z}
  (hθ : IsEmbeddedTubeFamily θ)

/-- A loop on a torus about a core at some distance has the class of its shadow at distance
one. -/
theorem loopCycleClass_eq_map_torus (i : ι) {c : ℝ} (hc : 0 < c) (v : Fin 2 → ℤ)
    {y : coresExterior θ} (p : Path y y)
    (hp : ∀ t : unitInterval, (p t : Z) =
      θ i (AddCircle.toCircle (FlatTorus.straightLoop v t 1),
        (c : ℂ) * (AddCircle.toCircle (FlatTorus.straightLoop v t 0) : ℂ))) :
    loopCycleClass p = singularHomologyMap 1 (hθ.torus i) (FlatTorus.straightClass v) := by
  have := (hθ.isOpenEmbedding i).continuous
  have := AddCircle.continuous_toCircle (T := (1 : ℝ))
  let T : C(FlatTorus.Space 2, coresExterior θ) :=
    ⟨fun q => ⟨θ i (AddCircle.toCircle (q 1), (c : ℂ) * (AddCircle.toCircle (q 0) : ℂ)),
      hθ.mem_coresExterior_iff.2
        (mul_ne_zero (Complex.ofReal_ne_zero.2 hc.ne') (Circle.coe_ne_zero _))⟩, by fun_prop⟩
  have hT : T.Homotopic (hθ.torus i) := ⟨{
    toFun := fun q => ⟨θ i (AddCircle.toCircle (q.2 1),
        (((1 - (q.1 : ℝ)) * c + (q.1 : ℝ) : ℝ) : ℂ) * (AddCircle.toCircle (q.2 0) : ℂ)),
      hθ.mem_coresExterior_iff.2 (mul_ne_zero (Complex.ofReal_ne_zero.2 (ne_of_gt (by
        rcases eq_or_lt_of_le q.1.2.2 with h | h
        · rw [h]; norm_num
        · nlinarith [q.1.2.1]))) (Circle.coe_ne_zero _))⟩
    continuous_toFun := by fun_prop
    map_zero_left := fun q => Subtype.ext (by simp [T])
    map_one_left := fun q => Subtype.ext (by simp [coe_torus_apply]) }⟩
  rw [← Manifold.CollarGluing.singularHomologyMap_eq_of_homotopic hT]
  show _ = singularHomologyMap 1 T (loopCycleClass (FlatTorus.straightLoop v))
  rw [singularHomologyMap_loopCycleClass]
  exact loopCycleClass_congr fun t => Subtype.ext (hp t)

end Scaled

variable {M : ClosedOrientedManifold 3} {n : ℕ} {θ : Fin n → Circle × ℂ → M.carrier}
  (hθ : IsEmbeddedTubeFamily θ) {F T : SpatialFramedLink}
  (e : Fin F.numComponents ⊕ Fin n ≃ Fin T.numComponents)
  {τ : Fin F.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}
  {τT : Fin T.numComponents → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)} {ψ : SphereThree → M.carrier}
  {σ : Fin F.numComponents → ℝ × ℂ → M.carrier} {δ δ₂ : ℝ}

/-- The values on tubes whose cores come from space off the link of a presentation are among
those the linking matrix of the link and the cores allows. -/
theorem values_mem_linkingRelation (hδ : 0 < δ) (hδ₂ : 0 < δ₂)
    (g : F.toLink.IsSurgeryGluing M.orientation τ ψ σ)
    (hτT : T.toLink.HasTubeFramings τT T.framingNumber)
    (hpos : ∀ a, PreservesOrientationAt SolidTorus.coverManifoldOrientation
      (standardOrientation 3) (τT a) 0)
    (hl : ∀ i p, τT (e (.inl i)) p = τ i (p.1, squeeze δ₂ p.2))
    (hr : ∀ j p, ψ (toSphereThree (τT (e (.inr j)) p)) = θ j (Link.tubeCover (p.1, squeeze δ p.2)))
    (hout : ∀ i (p : ℝ × ℂ), σ i (p.1, squeeze δ₂ p.2) ∉ ⋃ j, coreCircle (θ j))
    (hoff : ∀ q ∉ T.toLink.sphereImage,
      q ∉ F.toLink.sphereImage ∧ ψ q ∉ ⋃ j, coreCircle (θ j))
    (u : RealFirstCohomology (coresExterior θ)) :
    hθ.values u ∈ linkingRelation (T.linkingMatrix.submatrix e e) := by
  classical
  let J : C(↥(T.toLink.sphereImage)ᶜ, coresExterior θ) :=
    ⟨fun q => ⟨ψ q, (hoff q q.2).2⟩, ((continuous_iff_continuousAt
      (f := fun q : ↥(T.toLink.sphereImage)ᶜ => ψ q.1)).2 fun q =>
      ((g.exterior_localDiffeomorph q (hoff q q.2).1).contMDiffAt.continuousAt).comp
        continuous_subtype_val.continuousAt).subtype_mk _⟩
  set u' := RealFirstCohomology.map J u
  have hoffT : ∀ a (t : ℝ) {z : ℂ}, z ≠ 0 →
      toSphereThree (τT a (t, z)) ∈ T.toLink.sphereImageᶜ := fun a t z hz hm => by
    rw [← hτT.1.tubeCores_toSphereThree] at hm
    exact hz (hτT.1.isTubeSystem_toSphereThree.mem_tubeCores_iff.1 hm)
  have hu1 : unitPoint 1 = unitPoint 0 := by rw [← unitPoint_add_one 0]; simp
  let lm : ∀ a, Path (X := ↥(T.toLink.sphereImage)ᶜ)
      ⟨_, hoffT a 0 (z := unitPoint 0) (Circle.coe_ne_zero _)⟩
      ⟨_, hoffT a 0 (z := unitPoint 0) (Circle.coe_ne_zero _)⟩ := fun a =>
    { toFun := fun t => ⟨_, hoffT a 0 (z := unitPoint t) (Circle.coe_ne_zero _)⟩
      continuous_toFun := ((contMDiff_toSphereThree.continuous.comp
        ((hτT.1.smooth a).continuous.comp (continuous_const.prodMk
          (contDiff_unitPoint.continuous.comp continuous_subtype_val)))).subtype_mk _)
      source' := rfl
      target' := Subtype.ext (by simp only [Set.Icc.coe_one, hu1]) }
  let ll : ∀ a, Path (X := ↥(T.toLink.sphereImage)ᶜ)
      ⟨_, hoffT a 0 (z := 1) one_ne_zero⟩ ⟨_, hoffT a 0 (z := 1) one_ne_zero⟩ := fun a =>
    { toFun := fun t => ⟨_, hoffT a t (z := 1) one_ne_zero⟩
      continuous_toFun := ((contMDiff_toSphereThree.continuous.comp
        ((hτT.1.smooth a).continuous.comp
          (continuous_subtype_val.prodMk continuous_const))).subtype_mk _)
      source' := rfl
      target' := Subtype.ext (by
        simpa using congrArg toSphereThree (hτT.1.periodic a 0 1)) }
  set x : Fin T.numComponents → ℝ := fun a => u' (loopCycleClass (lm a)) with hx
  have hrow : ∀ s, (((T.linkingMatrix.submatrix e e).map (Int.cast : ℤ → ℝ)) *ᵥ
      fun k => x (e k)) s = u' (loopCycleClass (ll (e s))) := fun s => by
    rw [T.value_longitude_eq_sum hτT hpos u' lm (fun _ _ => rfl) (e s) (ll (e s)) fun _ => rfl]
    exact e.sum_comp fun k => (T.linkingMatrix (e s) k : ℝ) * x k
  have hJ : ∀ {y : ↥(T.toLink.sphereImage)ᶜ} (p : Path y y),
      u' (loopCycleClass p) = u (loopCycleClass (p.map J.continuous)) := fun p =>
    congrArg u (singularHomologyMap_loopCycleClass J p)
  have hexp : ∀ t : ℝ, AddCircle.toCircle ((t : ℝ) : UnitAddCircle) =
      Circle.exp (2 * Real.pi * t) := fun t => by rw [AddCircle.toCircle_apply_mk, div_one]
  have hsq : ∀ {d : ℝ}, 0 < d → ∀ {z : ℂ}, ‖z‖ = 1 →
      squeeze d z = ((d * (√2)⁻¹ : ℝ) : ℂ) * z := fun hd z hz => by
    rw [squeeze_eq hd, hz, Complex.real_smul]
    norm_num
  have hc : 0 < δ * (√2)⁻¹ := mul_pos hδ (inv_pos.2 (by positivity))
  refine mem_linkingRelation.2 ⟨fun k => x (e k), fun i => ?_, funext fun j => ?_,
    funext fun j => ?_⟩
  · rw [hrow, hJ]
    let D : C(ℂ, coresExterior θ) :=
      ⟨fun v => ⟨σ i (0, squeeze δ₂ v), hout i (0, v)⟩, ((continuous_iff_continuousAt.2 fun p =>
        (g.solid_localDiffeomorph i p).contMDiffAt.continuousAt).comp (continuous_const.prodMk
          (OpenPartialHomeomorph.contDiff_univBall (n := ⊤)).continuous)).subtype_mk _⟩
    rw [loopCycleClass_eq_zero_of_disc _ D fun t => Subtype.ext ?_, map_zero]
    show ψ (toSphereThree (τT (e (.inl i)) (t, 1))) = σ i (0, squeeze δ₂ (unitPoint t))
    have h := g.gluing i 0 t _ (mul_pos hδ₂ (inv_pos.2 (by positivity : (0 : ℝ) < √2)))
    rw [show unitPoint 0 = 1 by simp [unitPoint], mul_one] at h
    rw [hl, hsq hδ₂ norm_one, mul_one, hsq hδ₂ (z := unitPoint t) (Circle.norm_coe _), h]
  · show x (e (.inr j)) = u (hθ.meridianClass j)
    rw [hx]
    show u' _ = _
    rw [hJ]
    refine congrArg u (hθ.loopCycleClass_eq_map_torus j hc (Pi.single 0 1) _ fun t => ?_)
    show ψ (toSphereThree (τT (e (.inr j)) (0, unitPoint t))) = θ j
      (AddCircle.toCircle ((((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle),
        _ * (AddCircle.toCircle
          ((((t : ℝ) * ((Pi.single 0 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ))
    rw [hr, hsq hδ (z := unitPoint t) (Circle.norm_coe _)]
    simp [Link.tubeCover, unitPoint, hexp]
  · show _ = u (hθ.longitudeClass j)
    rw [hrow, hJ]
    refine congrArg u (hθ.loopCycleClass_eq_map_torus j hc (Pi.single 1 1) _ fun t => ?_)
    show ψ (toSphereThree (τT (e (.inr j)) (t, 1))) = θ j
      (AddCircle.toCircle ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 1 : ℤ) : ℝ)) : UnitAddCircle),
        _ * (AddCircle.toCircle
          ((((t : ℝ) * ((Pi.single 1 1 : Fin 2 → ℤ) 0 : ℤ) : ℝ)) : UnitAddCircle) : ℂ))
    rw [hr]
    simp [Link.tubeCover, hsq hδ norm_one, hexp]

end IsEmbeddedTubeFamily

end Canon

end
