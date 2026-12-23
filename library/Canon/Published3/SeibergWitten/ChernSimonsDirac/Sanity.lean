import Canon.Published3.SeibergWitten.ChernSimonsDirac
import Canon.Lemmas.Manifold.FrameVolumeModel
import Canon.SeibergWitten.Monopole.Sanity
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Tactic

/-!
# Tests for the Chern-Simons-Dirac functional

The density is the classical one on flat space. The critical points of the functional on a closed
manifold are the monopoles.
-/

namespace Published3

open scoped Manifold ContDiff
open Set Quaternion Manifold MeasureTheory SeibergWitten FlatTorus

section Flat

/-- The components of the imaginary quaternion of a vector. -/
theorem components_imQ (v : Fin 3 → ℝ) :
    (imQ v).re = 0 ∧ (imQ v).imI = v 0 ∧ (imQ v).imJ = v 1 ∧ (imQ v).imK = v 2 :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- The direction of the third coordinate field of flat space. -/
theorem direction_stdFrame_two :
    direction isLocalFrameOn_stdFrame (stdFrame 2) = fun _ => Pi.single 2 1 := by
  funext y k
  have hc : ∀ j, isLocalFrameOn_stdFrame.coeff j y (stdFrame 2 y) =
      (Pi.single 2 1 : Fin 3 → ℝ) j := fun j => by
    refine (coeff_stdFrame j y _).trans ?_
    simp [stdFrame, diagFrame]
  simp [direction, hc, Fin.sum_univ_three]

/-- The coordinate frame of flat space has no structure functions. -/
theorem structureFunction_stdFrame_eq_zero (i j k : Fin 3) (x : Fin 3 → ℝ) :
    structureFunction isLocalFrameOn_stdFrame i j k x = 0 := by
  simp [structureFunction, mlieBracket_stdFrame]

/-- The coordinate frame of flat space has no spin connection, and constants have derivative
zero. -/
theorem stdFrame_parallel (x : Fin 3 → ℝ) :
    (∀ i, spinCoeff isLocalFrameOn_stdFrame i x = 0) ∧
      (∀ (i : Fin 3) (w : ℍ[ℝ]), frameDeriv stdFrame i (fun _ : Fin 3 → ℝ => w) x = 0) ∧
      ∀ (i : Fin 3) (w : Fin 3 → ℝ), frameDeriv stdFrame i (fun _ : Fin 3 → ℝ => w) x = 0 :=
  ⟨fun i => by ext <;> simp [spinCoeff, frameLeviCivitaCoeff, structureFunction_stdFrame_eq_zero],
    fun i w => by simp [frameDeriv_stdFrame_apply], fun i w => by simp [frameDeriv_stdFrame_apply]⟩

/-- Value.  On flat space, with the spin-c structure of the third coordinate field, the density is
`(1/2) Re ⟨ψ, D ψ + (1/2) c(i a) ψ⟩ - (1/2) a · curl a` for the classical Dirac operator `D`. -/
theorem chernSimonsDiracDensity_stdFrame (x : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (a : Fin 3 → ℝ)
    (dψ : Fin 3 → ℍ[ℝ]) (da : Fin 3 → Fin 3 → ℝ) :
    chernSimonsDiracDensity isLocalFrameOn_stdFrame (stdFrame 2) x
        ((ψ, a), fun i => (dψ i, da i)) =
      1 / 2 * (ψ * star (∑ i, imQ (Pi.single i 1) * dψ i -
        (1 / 2 : ℝ) • (imQ a * ψ * imQ (Pi.single 2 1)))).re -
      1 / 2 * ∑ k, a k * (da (k + 1) (k + 2) - da (k + 2) (k + 1)) := by
  obtain ⟨hs, hd, hd'⟩ := stdFrame_parallel x
  simp only [chernSimonsDiracDensity, dirac, spinorDeriv, curvature, direction_stdFrame_two, hs,
    hd, hd', structureFunction_stdFrame_eq_zero, spinorInner, clifford]
  simp [Fin.sum_univ_three, components_imQ]
  ring

/-- Property.  The first variation on flat space: along the line `J + t K` of jets the derivative of
the density at `t = 0` is the scalar product of the Seiberg-Witten map at `J` with the values `(φ, b)` of `K`, plus half the divergence of the vector field with the components
`Re ⟨ψ, c (e i) φ⟩ + (a × b) i`.  So the critical points of the integral over a closed flat
manifold are the monopoles. -/
theorem hasDerivAt_chernSimonsDiracDensity_stdFrame (x : Fin 3 → ℝ)
    (J K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    HasDerivAt (fun t : ℝ => chernSimonsDiracDensity isLocalFrameOn_stdFrame (stdFrame 2) x
        (J + t • K))
      ((star K.1.1 * (seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) 0 x J).1).re +
        K.1.2 ⬝ᵥ (seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) 0 x J).2 +
        1 / 2 * ∑ i, ((star (J.2 i).1 * imQ (Pi.single i 1) * K.1.1).re +
          (star J.1.1 * imQ (Pi.single i 1) * (K.2 i).1).re +
          crossProduct (J.2 i).2 K.1.2 i + crossProduct J.1.2 (K.2 i).2 i)) 0 := by
  obtain ⟨hs, hd, hd'⟩ := stdFrame_parallel x
  set L := (star K.1.1 * (seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) 0 x J).1).re +
    K.1.2 ⬝ᵥ (seibergWittenAt isLocalFrameOn_stdFrame (stdFrame 2) 0 x J).2 +
    1 / 2 * ∑ i, ((star (J.2 i).1 * imQ (Pi.single i 1) * K.1.1).re +
      (star J.1.1 * imQ (Pi.single i 1) * (K.2 i).1).re +
      crossProduct (J.2 i).2 K.1.2 i + crossProduct J.1.2 (K.2 i).2 i) with hL
  let f : ℝ → ℝ := fun t => chernSimonsDiracDensity isLocalFrameOn_stdFrame (stdFrame 2) x
    (J + t • K)
  have hf : ∀ t : ℝ, f t = f 0 + t * L + t ^ 2 * ((f 1 + f (-1)) / 2 - f 0) +
      t ^ 3 * ((f 1 - f (-1)) / 2 - L) := fun t => by
    simp only [f, hL, seibergWittenAt, chernSimonsDiracDensity, dirac, spinorDeriv, curvature,
      direction_stdFrame_two, hs, hd, hd', structureFunction_stdFrame_eq_zero, spinorInner,
      clifford, quadratic]
    simp [Fin.sum_univ_three, components_imQ, crossProduct, dotProduct, spinorSMul]
    ring
  have h := ((((hasDerivAt_id (0 : ℝ)).mul_const L).const_add (f 0)).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((f 1 + f (-1)) / 2 - f 0))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const ((f 1 - f (-1)) / 2 - L))
  exact (h.congr_of_eventuallyEq (.of_forall hf)).congr_deriv (by simp)

/-- Value.  On flat space the constant spinor `1` and the constant one-form `s dx₂` have the
density `s / 4`. -/
theorem chernSimonsDiracDensity_stdFrame_one (x : Fin 3 → ℝ) (s : ℝ) :
    chernSimonsDiracDensity isLocalFrameOn_stdFrame (stdFrame 2) x ((1, Pi.single 2 s), 0) =
      s / 4 := by
  refine (chernSimonsDiracDensity_stdFrame x 1 (Pi.single 2 s) 0 0).trans ?_
  simp [components_imQ]
  ring

/-- Value.  The base connection counts: for the field with the components `x₀`, `x₁`, `1` on flat
space, whose direction is not constant, the one-form `s dx₂` has the density `s` at the origin,
where the curvature of the base connection is `-i dx₀ ∧ dx₁`. -/
theorem chernSimonsDiracDensity_tilted (s : ℝ) :
    chernSimonsDiracDensity isLocalFrameOn_stdFrame (fun y => (![y 0, y 1, 1] : Fin 3 → ℝ)) 0
      ((0, Pi.single 2 s), 0) = s := by
  change chernSimonsDiracDensity isLocalFrameOn_stdFrame tiltField 0 ((0, Pi.single 2 s), 0) = s
  simp [chernSimonsDiracDensity, dirac, spinorDeriv, curvature, spinorInner, clifford,
    structureFunction_stdFrame_eq_zero, frameDeriv_direction_tiltField, direction_tiltField,
    crossProduct, Fin.sum_univ_three]
  ring

end Flat

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- Property.  In every frame the density vanishes on the base configuration `(0, A₀)`, and its
first variation there is the scalar product of the Seiberg-Witten map `(0, -∗F_{A₀} / i)` with the
varied one-form. -/
theorem hasDerivAt_chernSimonsDiracDensity_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) (x : M)
    (K : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) :
    chernSimonsDiracDensity he u x 0 = 0 ∧
      HasDerivAt (fun t : ℝ => chernSimonsDiracDensity he u x (t • K))
        (K.1.2 ⬝ᵥ (seibergWittenAt he u 0 x 0).2) 0 := by
  let L := K.1.2 ⬝ᵥ (seibergWittenAt he u 0 x 0).2
  let f : ℝ → ℝ := fun t => chernSimonsDiracDensity he u x (t • K)
  have hf : ∀ t : ℝ, f t = t * L + t ^ 2 * ((f 1 + f (-1)) / 2) +
      t ^ 3 * ((f 1 - f (-1)) / 2 - L) := fun t => by
    simp only [f, L, seibergWittenAt, chernSimonsDiracDensity, dirac, spinorDeriv, curvature,
      spinorInner, clifford, quadratic]
    simp [Fin.sum_univ_three, components_imQ, dotProduct, spinorSMul]
    ring
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const L).add
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const ((f 1 + f (-1)) / 2))).add
    ((hasDerivAt_pow 3 (0 : ℝ)).mul_const ((f 1 - f (-1)) / 2 - L))
  refine ⟨?_, (h.congr_of_eventuallyEq (.of_forall hf)).congr_deriv (by simp [L])⟩
  simpa [f] using hf 0

end General

/-! ### The functional -/

section Functional

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The functional of the tests of monopoles, without perturbation. -/
theorem chernSimonsDirac_eq (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : Configuration he) :
    chernSimonsDirac he u c = SeibergWitten.chernSimonsDirac he u 0 c := by
  rw [chernSimonsDirac, SeibergWitten.chernSimonsDirac, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun x => ?_)
  simp [chernSimonsDiracDensity, mul_sub]

/-- Value.  The functional vanishes at the base configuration `(0, A₀)`. -/
theorem chernSimonsDirac_zero (he : IsLocalFrameOn I E ∞ e univ)
    (u : (x : M) → TangentSpace I x) : chernSimonsDirac he u 0 = 0 := by
  have h : ⇑(0 : Configuration he).1 =ᵐ[frameVolume e] 0 :=
    Lp.coeFn_zero ((ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))) 2 (frameVolume e)
  refine integral_eq_zero_of_ae ?_
  filter_upwards [h] with x hx
  rw [hx]
  exact (hasDerivAt_chernSimonsDiracDensity_zero he u x 0).1

/-- Property.  On a closed manifold the gradient of the functional is the Seiberg-Witten map, so the
monopoles are its critical points. -/
theorem isMonopole_iff_hasDerivAt_chernSimonsDirac [T2Space M] [CompactSpace M]
    {he : IsLocalFrameOn I E ∞ e univ} {u : (x : M) → TangentSpace I x} (hu : ∀ x, u x ≠ 0)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) 1 (direction he u)) {c : Configuration he}
    (hc : c.IsContDiff) :
    (∀ d : Configuration he, d.IsContDiff →
      HasDerivAt (fun t : ℝ => chernSimonsDirac he u (c + t • d))
        (l2Pairing he u (fun x => seibergWittenAt he u 0 x (c.1 x)) fun x => (d.1 x).1) 0) ∧
      (IsMonopole he u 0 c ↔ ∀ d : Configuration he, d.IsContDiff →
        HasDerivAt (fun t : ℝ => chernSimonsDirac he u (c + t • d)) 0 0) := by
  simp only [chernSimonsDirac_eq]
  exact SeibergWitten.isMonopole_iff_hasDerivAt_chernSimonsDirac hu hdir (by simp) hc

end Functional

/-- Value.  On the flat torus, with the spin-c structure of the third coordinate field, the
functional has the value `s / 4` at the configuration with the constant spinor `1` and the constant
one-form `s dx₂`. -/
theorem chernSimonsDirac_torusFrame {s : ℝ}
    {c : Configuration (isLocalFrameOn_torusFrame (d := 3))}
    (hc : ∀ᵐ q ∂haar 3, c.1 q = ((1, Pi.single 2 s), 0)) :
    chernSimonsDirac isLocalFrameOn_torusFrame (torusFrame 2) c = s / 4 := by
  rw [chernSimonsDirac_eq, chernSimonsDirac_torusFrame_two, torusCsd]
  have h : ∀ᵐ q ∂haar 3, csdDensity (fun _ => 0) (c.1 q) = s / 4 := by
    filter_upwards [hc] with q hq
    rw [hq]
    simp only [csdDensity]
    simp [swTorus, Fin.sum_univ_three, Quaternion.inner_def, components_imQ]
    ring
  refine (integral_congr_ae h).trans ?_
  simp

/-- There are such configurations. -/
theorem exists_configuration_one (s : ℝ) :
    ∃ c : Configuration (isLocalFrameOn_torusFrame (d := 3)),
      ∀ᵐ q ∂haar 3, c.1 q = ((1, Pi.single 2 s), 0) := by
  obtain ⟨c, hc⟩ := exists_configuration_torusFrame isLocalFrameOn_torusFrame
    (f := fun _ => ((1 : ℍ[ℝ]), (Pi.single 2 s : Fin 3 → ℝ))) contDiff_const
  refine ⟨c, hc.mono fun q hq => hq.trans (Prod.ext rfl (funext fun i => ?_))⟩
  simp [frameDeriv]
  rfl

end Published3
