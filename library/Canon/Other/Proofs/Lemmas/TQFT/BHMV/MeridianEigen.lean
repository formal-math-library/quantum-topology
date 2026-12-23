import Canon.Other.Proofs.Lemmas.Skein.FramedLink.SpaceKnot
import Canon.Other.Proofs.Lemmas.Skein.SkeinModule.SpaceSpan
import Canon.Other.Proofs.Lemmas.TQFT.BHMV.DiscChart
import Canon.Other.Proofs.Lemmas.TQFT.Collar.Action

/-!
# The operator of a meridian on the vector of the empty link

A curve of the boundary surface that bounds a meridian disc is, pushed into the handlebody, a
trivial circle. So its operator multiplies the vector of the empty link by `-(A² + A⁻²)`.

## Main results

* `Canon.MeridianEigen.mk_planar_knot`
* `Canon.MeridianEigen.isTQFTOperator_apply_empty`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.MeridianEigen

open Skein Skein.PlanarCircle

variable {R : Type*} [CommRing R] (A : Rˣ)

/-- In space a knot in the horizontal plane framed by vectors of that plane is
`-(A² + A⁻²)` times the empty link. -/
theorem mk_planar_knot (L : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
    (h1 : L.numComponents = 1)
    (h2 : ∀ i t, (L.band i t).proj 2 = 0 ∧
      EuclideanSpace.proj (2 : Fin 3) (L.band i t).2 = (0 : ℝ)) :
    SkeinModule.mk (standardOrientation 3) R A L =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  let i₀ : Fin L.numComponents := ⟨0, h1 ▸ Nat.one_pos⟩
  let p : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (L.band i₀ t).proj
  let w : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => (L.band i₀ t).2
  have hp : ContDiff ℝ ∞ p := (L.isFramedLinkBand.contMDiff_proj i₀).contDiff
  have hw : ContDiff ℝ ∞ w := ((contMDiff_snd_tangentBundle_modelSpace (𝕜 := ℝ)
    (EuclideanSpace ℝ (Fin 3)) (𝓡 3) (n := ∞)).comp (L.isFramedLinkBand.smooth i₀)).contDiff
  have hper : ∀ t, p (t + 1) = p t ∧ w (t + 1) = w t := fun t => by
    have h := L.isFramedLinkBand.periodic i₀ t
    exact ⟨congrArg Bundle.TotalSpace.proj h, congrArg
      (fun q : TangentBundle (𝓡 3) (EuclideanSpace ℝ (Fin 3)) =>
          (q.2 : EuclideanSpace ℝ (Fin 3))) h⟩
  have hind : ∀ t, LinearIndependent ℝ ![deriv p t, w t] := fun t => by
    have h : LinearIndependent ℝ (M := EuclideanSpace ℝ (Fin 3))
      ![curveVelocity (𝓡 3) p t, w t] := L.isFramedLinkBand.independent i₀ t
    rwa [curveVelocity_eq_deriv p t] at h
  have hp2 : ∀ t, p t 2 = 0 := fun t => (h2 i₀ t).1
  have hw2 : ∀ t, w t 2 = 0 := fun t => (h2 i₀ t).2
  have hd2 : ∀ t, deriv p t 2 = 0 := fun t => by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
      (hp.differentiable (by simp) t).hasDerivAt
    have hz : HasDerivAt (fun u => p u 2) 0 t := by
      simpa only [hp2] using hasDerivAt_const t (0 : ℝ)
    exact h.unique hz
  have hknot : IsSpaceKnot p w :=
    ⟨hp, hw, hper, fun s t e => (L.isFramedLinkBand.injective i₀ i₀ s t e).2, hind⟩
  let ez : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]
  let P : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => p x.2 + (x.1 / 2) • ez
  let W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun x => (1 - x.1) • w x.2 + x.1 • ez
  have hfam : ∀ u : ℝ, IsSpaceKnot (fun t => P (u, t)) fun t => W (u, t) := fun u => by
    have hdP : ∀ t, deriv (fun t => P (u, t)) t = deriv p t := fun t =>
      ((hp.differentiable (by simp) t).hasDerivAt.add_const ((u / 2) • ez)).deriv
    refine ⟨hp.add (contDiff_const (c := (u / 2) • ez)),
      (hw.const_smul (1 - u)).add (contDiff_const (c := u • ez)),
      fun t => ?_,
      fun s t e => hknot.injective s t (add_right_cancel e), fun t => ?_⟩
    · simp only [P, W, (hper t).1, (hper t).2, and_self]
    rw [hdP]
    refine LinearIndependent.pair_iff.2 fun a b hab => ?_
    have hz := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) hab
    simp [W, ez, hd2, hw2] at hz
    rcases hz with hb | hu
    · refine ⟨?_, hb⟩
      rw [hb, zero_smul, add_zero] at hab
      exact (smul_eq_zero.1 hab).resolve_right ((hind t).ne_zero 0)
    · refine LinearIndependent.pair_iff.1 (hind t) a b ?_
      simpa [W, hu] using hab
  let γ : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
    { toFun := fun t => (p t 0, p t 1)
      contMDiff_toFun := (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hp).prodMk
        ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hp)).contMDiff
      periodic := fun t => by simp only [(hper t).1]
      injective_mod := fun s t e => hknot.injective s t (PiLp.ext fun k => by
        obtain ⟨e0, e1⟩ := Prod.mk.injEq .. ▸ e
        fin_cases k
        · exact e0
        · exact e1
        · simp [hp2])
      immersion := fun t e => by
        have hd := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
          (hp.differentiable (by simp) t).hasDerivAt).prodMk
          ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).hasFDerivAt.comp_hasDerivAt t
            (hp.differentiable (by simp) t).hasDerivAt)
        have e' := e
        erw [hd.hasFDerivAt.hasMFDerivAt.mfderiv] at e'
        replace e' : (1 : ℝ) • ((deriv p t 0, deriv p t 1) : ℝ × ℝ) = 0 := e'
        simp at e'
        refine (hind t).ne_zero 0 (PiLp.ext fun k => ?_)
        fin_cases k <;> simp [e'.1, e'.2, hd2] }
  have hL : SkeinModule.mk (standardOrientation 3) R A L =
      SkeinModule.mk (standardOrientation 3) R A (spaceKnot hknot) :=
    SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (.of_band_eq (finCongr h1) (fun _ => false)
      fun i t => by rw [show i = i₀ from Fin.ext (by have := i.2; omega)]; rfl))
  have hspace : SkeinModule.mk (standardOrientation 3) R A L =
      SkeinModule.mk (standardOrientation 3) R A (γ.flatLift.map PlaneSpin.contMDiff_spaceMap
        PlaneSpin.spaceMap_injective
        WritheForm.isOrientationPreserving_spaceMap.injective_mfderiv) := by
    rw [hL, SkeinModule.mk_eq_mk_of_isIsotopic (isIsotopic_spaceKnot (h := hknot) (h' := hfam 1)
      P W ((hp.comp contDiff_snd).add ((contDiff_fst.div_const 2).smul contDiff_const))
      (((contDiff_const.sub contDiff_fst).smul (hw.comp contDiff_snd)).add
        (contDiff_fst.smul contDiff_const))
      (fun u _ => hfam u) (fun t => by simp [P, W]) fun t => ⟨rfl, rfl⟩)]
    refine SkeinModule.mk_eq_mk_of_isIsotopic (.rel _ _ (.of_band_eq (Equiv.refl _)
      (fun _ => false) fun i t => ?_))
    have hm : PlaneSpin.spaceMap (γ t, middleHeight) = P (1, t) := PiLp.ext fun k => by
      fin_cases k <;> simp [PlaneSpin.spaceMap, P, γ, ez, hp2, middleHeight]
    refine Bundle.TotalSpace.ext hm (heq_of_eq ?_)
    refine (PlaneSpin.mfderiv_spaceMap_vertical _ _).trans ?_
    show !₂[(0 : ℝ), 0, 1] = W (1, t)
    simp [W, ez]
  rw [hspace, ← SkeinModule.map_mk (ho := WritheForm.isOrientationPreserving_spaceMap)]
  have hγ : SkeinModule.mk (thickeningOrientation planeOrientation) R A γ.flatLift =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
    have h := mk_flatLift_eq_algebraMap R A γ
    rw [Algebra.algebraMap_eq_smul_one, SkeinAlgebra.one_eq_mk] at h
    exact h
  rw [hγ, map_smul, SkeinModule.map_mk]
  refine congrArg (_ • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map]
  simp [FramedLink.support, FramedLink.emptyLink]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {oP : ManifoldOrientation (I.prod 𝓘(ℝ)) (F × openUnitInterval)}

/-- A meridian pushed into an open set of space is `-(A² + A⁻²)` times the empty link. -/
theorem mk_map_flatLift {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))}
    {c : F × openUnitInterval → U}
    (hc : IsBoundaryCollar oP ((standardOrientation 3).restrict U) c)
    {γ : SimpleClosedCurve I F} {d : openUnitDisc → U} (hd : IsMeridianDisc hc γ d) :
    SkeinModule.mk ((standardOrientation 3).restrict U) R A
        (γ.flatLift.map hc.contMDiff hc.injective hc.injective_mfderiv) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • SkeinModule.mk _ R A (FramedLink.emptyLink _ _) := by
  obtain ⟨φ, hφ, L₀, himm, h1, h2, hiso⟩ := DiscChart.exists_chart_of_isMeridianDisc hc hd
  rw [SkeinModule.mk_eq_mk_of_isIsotopic hiso,
    ← SkeinModule.map_mk (ho := hφ.isOrientationPreserving), mk_planar_knot A L₀ h1 h2, map_smul,
    SkeinModule.map_mk]
  refine congrArg (_ • ·) (SkeinModule.mk_eq_mk_of_isIsotopic
    (FramedLink.isIsotopic_of_support_eq ?_))
  rw [FramedLink.support_map]
  simp [FramedLink.support, FramedLink.emptyLink]

/-- The operator of a meridian multiplies the vector of the empty link by `-(A² + A⁻²)`. -/
theorem isTQFTOperator_apply_empty {genera : List ℕ}
    {c : F × openUnitInterval → standardHandlebodyUnion genera}
    (hc : IsBoundaryCollar oP (standardHandlebodyOrientation genera) c)
    {γ : SimpleClosedCurve I F} {d : openUnitDisc → standardHandlebodyUnion genera}
    (hd : IsMeridianDisc hc γ d) {T : Module.End R (bhmvStateSpace R A genera)}
    (hT : IsTQFTOperator hc γ.flatLift T) :
    T (bhmvStateSpace.vector R A (FramedLink.emptyLink _ _)) =
      -((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2) • bhmvStateSpace.vector R A (FramedLink.emptyLink _ _) := by
  obtain ⟨a, ha⟩ := γ.flatLift.exists_image_subset_Ioi
  have hempty : (FramedLink.emptyLink (𝓡 3) (standardHandlebodyUnion genera)).image = ∅ := by
    simp [FramedLink.image, FramedLink.support, FramedLink.emptyLink]
  rw [hT a _ ha (by simp [hempty]) (by simp [hempty])]
  refine Eq.trans (congrArg Submodule.Quotient.mk ?_) (Submodule.Quotient.mk_smul ..)
  refine (SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq ?_)).trans
    (mk_map_flatLift A hc hd)
  rw [FramedLink.support_union]
  simp [FramedLink.support, FramedLink.emptyLink]

end Canon.MeridianEigen

end
