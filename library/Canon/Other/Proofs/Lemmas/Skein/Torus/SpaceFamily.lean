import Canon.Other.Proofs.Lemmas.Skein.Homotopy.FamilyClass
import Canon.Other.Proofs.Lemmas.Skein.Torus.PuncturedCrossing
import Canon.Other.Proofs.Lemmas.Skein.Torus.SpaceLift

/-!
# Families of curves in angle coordinates

Lifts to space of embedded closed curves that avoid the puncture, moved smoothly, carry framed
links of the thickened punctured torus whose classes differ only by powers of `-A³`.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Real Set Module

namespace Canon.Skein.Torus

/-- Lifts to space of disjoint embedded closed curves of the thickened torus. -/
structure IsSpaceCurves {n : ℕ} (V : Fin n → ℝ → (ℝ × ℝ) × ℝ) : Prop where
  smooth : ∀ i, ContDiff ℝ ∞ (V i)
  height_mem : ∀ i t, (V i t).2 ∈ Ioo (0 : ℝ) 1
  periodic : ∀ i t, V i (t + 1) - V i t ∈ periods
  injective : ∀ i j s t, V j t - V i s ∈ periods → i = j ∧ ∃ k : ℤ, t = s + k
  immersion : ∀ i t, deriv (V i) t ≠ 0

lemma IsSpaceLink.isSpaceCurves {n : ℕ} {V F : Fin n → ℝ → (ℝ × ℝ) × ℝ} (h : IsSpaceLink V F) :
    IsSpaceCurves V := by
  refine ⟨h.smooth, h.height_mem, fun i t => ?_, h.injective, h.deriv_ne_zero⟩
  obtain ⟨w, hw, hV⟩ := h.periodic i
  rwa [hV, add_sub_cancel_left]

lemma finrank_thickenedTorus :
    finrank ℝ ((EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) × ℝ) = 3 := by
  simp

variable {n : ℕ} {W : Fin n → ℝ × ℝ → (ℝ × ℝ) × ℝ}

lemma IsSpaceCurves.isEmbeddedAt {V : Fin n → ℝ → (ℝ × ℝ) × ℝ} (hV : IsSpaceCurves V)
    {Φ : Fin n → ℝ × ℝ → TangentBundle torusModel (Torus × openUnitInterval)} {s : ℝ}
    (hΦ : ∀ i t, (Φ i (s, t)).proj = (spacePoint (V i t) 0).proj) (i : Fin n) (t : ℝ) :
    IsEmbeddedAt torusModel Φ (i, s, t) := by
  refine ⟨?_, fun j u e => ?_⟩
  · show curveVelocity torusModel (fun u => (Φ i (s, u)).proj) t ≠ 0
    rw [show (fun u => (Φ i (s, u)).proj) = fun u => (spacePoint (V i u) 0).proj from funext (hΦ i),
      curveVelocity_spacePoint (F := fun _ => 0) (hV.smooth i) (hV.height_mem i) t]
    intro h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    rw [differential_angleMap_eq] at h1
    exact hV.immersion i t
      (Prod.ext ((differential_angleMap_bijective _).injective (h1.trans (map_zero _).symm)) h2)
  · simp only [hΦ, spacePoint_proj, Prod.ext_iff, Subtype.ext_iff,
      coe_toHeight (hV.height_mem i t), coe_toHeight (hV.height_mem j u)] at e
    obtain ⟨rfl, hk⟩ := hV.injective i j t u (sub_mem_periods_iff.2 ⟨Prod.ext e.1.1 e.1.2, e.2⟩)
    exact ⟨rfl, hk⟩

variable {R : Type*} [CommRing R] {A : Rˣ}

lemma puncturedInclusion_puncturedPoint {v : ℝ × ℝ} (z : ℝ) (h : angleMap 1 v ∈ punctured) :
    puncturedInclusion (puncturedPoint 0 v z).proj = (spacePoint (v, z) 0).proj :=
  Prod.ext (coe_toPunctured h) rfl

/-- Framed links of the thickened punctured torus over the two ends of a family of embedded
curves avoiding the puncture have classes that differ by a power of `-A³`. -/
theorem mk_isFramingMultiple_of_puncturedFamily (hW : ∀ i, ContDiff ℝ ∞ (W i))
    (hcurves : ∀ u ∈ Icc (0 : ℝ) 1, IsSpaceCurves fun i t => W i (u, t))
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i t, angleMap 1 (W i (u, t)).1 ∈ punctured)
    {L L' : FramedLink torusModel (punctured × openUnitInterval)}
    (e : Fin L.numComponents ≃ Fin n) (e' : Fin L'.numComponents ≃ Fin n)
    (hL : ∀ i t, puncturedInclusion (L.curve i t) = (spacePoint (W (e i) (0, t)) 0).proj)
    (hL' : ∀ i t, puncturedInclusion (L'.curve i t) = (spacePoint (W (e' i) (1, t)) 0).proj) :
    IsFramingMultiple (thickeningOrientation puncturedOrientation) R A
      (SkeinModule.mk (thickeningOrientation puncturedOrientation) R A L)
      (SkeinModule.mk (thickeningOrientation puncturedOrientation) R A L') := by
  let a : ℝ → ℝ := Real.smoothTransition
  have ha : ∀ s, a s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨Real.smoothTransition.nonneg s, Real.smoothTransition.le_one s⟩
  let Φ : Fin n → ℝ × ℝ → TangentBundle torusModel (punctured × openUnitInterval) :=
    fun i p => puncturedPoint 0 (W i (a p.1, p.2)).1 (W i (a p.1, p.2)).2
  have hΦ : ∀ i p, puncturedInclusion (Φ i p).proj = (spacePoint (W i (a p.1, p.2)) 0).proj :=
    fun i p => puncturedInclusion_puncturedPoint _ (havoid _ (ha p.1) i p.2)
  have hsmooth : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) torusModel.tangent ∞ (Φ i) := fun i => by
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => W i (a p.1, p.2) :=
      (hW i).comp ((Real.smoothTransition.contDiff.comp contDiff_fst).prodMk contDiff_snd)
    exact contMDiff_puncturedPoint contMDiff_const hs.fst.contMDiff
      (fun p => havoid _ (ha p.1) i p.2) hs.snd.contMDiff
      fun p => (hcurves _ (ha p.1)).height_mem i p.2
  refine mk_isFramingMultiple_of_forall_isEmbeddedAt (Φ := Φ) (a := 0) (b := 1) _ R
    finrank_thickenedTorus hsmooth (fun i s t => ?_) (fun s _ i t => ?_) ⟨e, fun i t => ?_⟩
    ⟨e', fun i t => ?_⟩
  · refine injective_tangentMap puncturedInclusion_injective
      isOrientationPreserving_puncturedInclusion.injective_mfderiv ?_
    simp only [Φ]
    rw [tangentMap_puncturedPoint _ _ (havoid _ (ha s) i _),
      tangentMap_puncturedPoint _ _ (havoid _ (ha s) i _), ← spacePoint_vertical,
      ← spacePoint_vertical]
    exact spacePoint_congr ((hcurves _ (ha s)).periodic i t)
  · have he := (hcurves _ (ha s)).isEmbeddedAt
      (Φ := fun i p => spacePoint (W i (a p.1, p.2)) 0) (fun _ _ => rfl) i t
    refine ⟨fun h0 => he.1 ?_, fun j u eq => he.2 j u ?_⟩
    · show curveVelocity torusModel (fun u => (spacePoint (W i (a s, u)) 0).proj) t = 0
      rw [show (fun u => (spacePoint (W i (a s, u)) 0).proj) =
        puncturedInclusion ∘ fun u => (Φ i (s, u)).proj from funext fun u => (hΦ i (s, u)).symm]
      have hd : MDifferentiableAt 𝓘(ℝ) torusModel (fun u => (Φ i (s, u)).proj) t :=
        ((Bundle.contMDiff_proj (TangentSpace torusModel :
          punctured × openUnitInterval → Type _)).comp ((hsmooth i).comp
            (contDiff_const.prodMk contDiff_id).contMDiff)).mdifferentiableAt (by simp)
      rw [curveVelocity, mfderiv_comp t
        (contMDiff_puncturedInclusion.mdifferentiableAt (by simp)) hd]
      exact (congrArg (mfderiv torusModel torusModel puncturedInclusion _) h0).trans (map_zero _)
    · exact (hΦ i (s, t)).symm.trans ((congrArg puncturedInclusion eq).trans (hΦ j (s, u)))
  · refine puncturedInclusion_injective ((hL i t).trans ?_)
    rw [hΦ]
    simp [a, Real.smoothTransition.zero]
  · refine puncturedInclusion_injective ((hL' i t).trans ?_)
    rw [hΦ]
    simp [a, Real.smoothTransition.one]

/-- Every framed link of the thickened punctured torus lies over lifts of embedded curves avoiding
the puncture. -/
theorem exists_isSpaceCurves_punctured
    (L : FramedLink torusModel (punctured × openUnitInterval)) :
    ∃ V : Fin L.numComponents → ℝ → (ℝ × ℝ) × ℝ, IsSpaceCurves V ∧
      (∀ i t, angleMap 1 (V i t).1 ∈ punctured) ∧
      ∀ i t, puncturedInclusion (L.curve i t) = (spacePoint (V i t) 0).proj := by
  obtain ⟨V, F, h, he⟩ := exists_isSpaceLink (L.map contMDiff_puncturedInclusion
    puncturedInclusion_injective isOrientationPreserving_puncturedInclusion.injective_mfderiv)
  have hband : ∀ i t, (spacePoint (V i t) (F i t)).proj = puncturedInclusion (L.curve i t) := by
    intro i t
    have hb := (FramedLink.mk.injEq ..).mp he
    rw [congrFun (congrFun (eq_of_heq hb.2) i) t]
    rfl
  exact ⟨V, h.isSpaceCurves, fun i t => by
    rw [show angleMap 1 (V i t).1 = ((L.curve i t).1 : Torus) from congrArg Prod.fst (hband i t)]
    exact (L.curve i t).1.2, fun i t => (hband i t).symm⟩

end Canon.Skein.Torus
