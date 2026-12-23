import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.InvariantsMultiplicity
import Canon.Other.Proofs.Lemmas.Manifold.Circle.SphereEulerStructures
import Canon.Other.Proofs.Lemmas.Manifold.CircleSphereTori
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValues
import Canon.Other.Proofs.Lemmas.Skein.LensBasis.TwoCores
import Canon.Other.Proofs.Lemmas.Skein.TorusKnotSurgery.Spanning

/-!
# Two opposite coloured circles in the product of the circle and the sphere

Every skein of the solid torus is its core threaded by a polynomial. The product of the circle and
the sphere is two solid tori, whose cores fuse into one tube. There a meridian is a trivial circle
beside everything, so at a primitive `4r`-th root of unity the colours `1, …, 2r - 4` of one core
vanish and two colours up to `r - 2` of the two cores have the value of the empty link if they are
equal and vanish otherwise.

## Main results

* `Canon.SolidTorus.exists_threadEach_coreLink`
* `Canon.CircleSurgery.threadEach_cores_chebyshev`
* `Canon.CircleSurgery.apply_threadEach_cores_chebyshev`
-/

noncomputable section

open Set Function Polynomial
open scoped Manifold ContDiff

namespace Canon

namespace SolidTorus

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- Every skein of the solid torus is its core threaded by a polynomial. -/
theorem exists_threadEach_coreLink (x : SkeinModule orientation R A) :
    ∃ P : R[X], SkeinModule.threadEach orientation A (coreLink 0) (fun _ => P) = x := by
  obtain ⟨P, rfl⟩ := Skein.surjective_coreSkeinOf R A x
  exact ⟨P, threadEach_coreLink 0 P⟩

/-- The band of the core is the constant direction of the disc along it. -/
lemma coreLink_band (t : ℝ) (i : Fin (coreLink 0).numComponents) :
    (coreLink 0).band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) Link.tubeCover
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  let f : (ℝ × ℂ) →L[ℝ] ℝ × ℂ :=
    ((2 * Real.pi) • ContinuousLinearMap.fst ℝ ℝ ℂ).prod (ContinuousLinearMap.snd ℝ ℝ ℂ)
  rw [show Link.tubeCover = cover ∘ f from funext fun p => rfl,
    tangentMap_comp_at _ (contMDiff_cover.mdifferentiableAt (by simp))
      f.differentiableAt.mdifferentiableAt]
  refine congrArg (tangentMap 𝓘(ℝ, ℝ × ℂ) ((𝓡 1).prod 𝓘(ℝ, ℂ)) cover)
    (Bundle.TotalSpace.ext ?_ (heq_of_eq ?_))
  · show windingCurve 1 0 0 t = f (t, 0)
    simp [f, windingCurve]
  · show windingFraming 0 0 1 t = mfderiv 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) f (t, 0) ((0 : ℝ), (1 : ℂ))
    rw [mfderiv_eq_fderiv, f.fderiv]
    refine Prod.ext ?_ ?_
    · show (0 : ℝ) = 2 * Real.pi * 0
      simp
    · show (1 : ℂ) * turn 0 t = 1
      simp [turn]

end SolidTorus

namespace CircleSurgery

open SolidTorus (coreLink tube shell coverLink coverPoint windingCurve windingFraming
  shearedCurve)

lemma contMDiff_nearTube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ nearTube :=
  isLocalDiffeomorph_nearTube.contMDiff

lemma contMDiff_farTube : ContMDiff ((𝓡 1).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ farTube :=
  isLocalDiffeomorph_farTube.contMDiff

/-- The core of the first solid torus of the product, framed along the disc. -/
def nearCore : FramedLink (𝓡 3) CircleTimesSphere :=
  (coreLink 0).map contMDiff_nearTube nearTube_injective
    isOrientationPreserving_nearTube.injective_mfderiv

/-- The core of the second solid torus of the product, framed along the disc. -/
def farCore : FramedLink (𝓡 3) CircleTimesSphere :=
  (coreLink 0).map contMDiff_farTube farTube_injective
    isOrientationPreserving_farTube.injective_mfderiv

lemma band_nearCore (t : ℝ) (i : Fin nearCore.numComponents) :
    nearCore.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (nearTube ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  rw [tangentMap_comp_at _ (contMDiff_nearTube.mdifferentiableAt (by simp))
    (isLocalDiffeomorph_tubeCover.contMDiff.mdifferentiableAt (by simp)),
    ← SolidTorus.coreLink_band t i]
  rfl

lemma band_farCore (t : ℝ) (i : Fin farCore.numComponents) :
    farCore.band i t = tangentMap 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (farTube ∘ Link.tubeCover)
      ⟨(t, 0), ((0 : ℝ), (1 : ℂ))⟩ := by
  rw [tangentMap_comp_at _ (contMDiff_farTube.mdifferentiableAt (by simp))
    (isLocalDiffeomorph_tubeCover.contMDiff.mdifferentiableAt (by simp)),
    ← SolidTorus.coreLink_band t i]
  rfl

lemma disjoint_image_cores : Disjoint nearCore.image farCore.image := by
  rw [nearCore, farCore, FramedLink.image_map, FramedLink.image_map, disjoint_left]
  rintro _ ⟨x, -, rfl⟩ ⟨y, hy, h⟩
  exact (farTube_eq_nearTube_iff.1 h).1
    (LensSpace.snd_eq_zero_of_mem_image_parallel (w := fun _ => 1) _ hy)

section

variable {R : Type*} [CommRing R] {A : Rˣ}

/-- The skein of the product given by a skein of the torus between its two solid tori. -/
def sphereTorusMap : SkeinAlgebra Skein.Torus.orientation R A →ₗ[R]
    SkeinModule flatOrientation R A :=
  (SkeinModule.map R A contMDiff_fromLens fromLens_injective isOrientationPreserving_fromLens).comp
    (LensSpace.heegaardMap zeroGluing R A)

/-- The two cores threaded by polynomials are the product of the polynomials in the longitude. -/
theorem threadEach_cores (P Q : R[X]) :
    SkeinModule.threadEach flatOrientation A (nearCore.union farCore disjoint_image_cores)
        (Fin.append (fun _ => P) fun _ => Q) =
      sphereTorusMap (aeval (Skein.Torus.threaded A 1 0) (P * Q)) := by
  have h := LensSpace.threadEach_twoCores (G := zeroGluing) (A := A) P Q
  rw [map_mul]
  refine Eq.trans ?_ (congrArg (SkeinModule.map R A contMDiff_fromLens fromLens_injective
    isOrientationPreserving_fromLens) h)
  refine Eq.trans (SkeinModule.threadEach_of_band_eq
    (K := (LensSpace.twoCores zeroGluing).map contMDiff_fromLens fromLens_injective
      isOrientationPreserving_fromLens.injective_mfderiv)
    (K' := nearCore.union farCore disjoint_image_cores) (Equiv.refl _) (fun _ => false)
    (fun (i : Fin 2) t => ?_) (Fin.append (fun _ => P) fun _ => Q))
    (SkeinModule.threadEach_map _ _ contMDiff_fromLens fromLens_injective
      isOrientationPreserving_fromLens)
  fin_cases i
  · show tangentMap _ _ nearTube ((coreLink 0).band (0 : Fin 1) t) = tangentMap _ _ fromLens
      (tangentMap _ _ (LensSpace.right zeroGluing) ((coreLink 0).band (0 : Fin 1) t))
    rw [← tangentMap_comp_at _ (contMDiff_fromLens.mdifferentiableAt (by simp))
      (LensSpace.contMDiff_right.mdifferentiableAt (by simp))]
    rfl
  · show tangentMap _ _ farTube ((coreLink 0).band (0 : Fin 1) t) = tangentMap _ _ fromLens
      (tangentMap _ _ (LensSpace.left zeroGluing) ((coreLink 0).band (0 : Fin 1) t))
    rw [← tangentMap_comp_at _ (contMDiff_fromLens.mdifferentiableAt (by simp))
      (LensSpace.contMDiff_left.mdifferentiableAt (by simp))]
    rfl

/-- The empty skein of the torus gives the empty link. -/
lemma sphereTorusMap_one :
    sphereTorusMap (1 : SkeinAlgebra Skein.Torus.orientation R A) =
      SkeinModule.mk flatOrientation R A (FramedLink.emptyLink _ _) := by
  rw [sphereTorusMap, LinearMap.comp_apply, SkeinAlgebra.one_eq_mk]
  refine (congrArg _ (SkeinModule.map_mk LensSpace.contMDiff_heegaard LensSpace.heegaard_injective
    LensSpace.isOrientationPreserving_heegaard _)).trans ((SkeinModule.map_mk ..).trans ?_)
  exact SkeinModule.mk_eq_mk_of_isIsotopic (FramedLink.isIsotopic_of_support_eq
    ((iUnion_eq_empty.2 fun i => i.elim0).trans (iUnion_eq_empty.2 fun i => i.elim0).symm))

/-- A meridian of one core is a trivial circle, so the colour of a core is killed by the
difference of the eigenvalue of the meridian at it and at zero. -/
lemma smul_sphereTorusMap_chebyshev (k : ℤ) :
    (-((A ^ (2 * k + 2) : Rˣ) : R) - ((A ^ (-(2 * k + 2)) : Rˣ) : R) +
        ((A : R) ^ 2 + (↑A⁻¹ : R) ^ 2)) •
      sphereTorusMap (aeval (Skein.Torus.threaded A 1 0) (Chebyshev.S R k)) = 0 := by
  have h₁ := SolidTorus.shellMap_colour_mul_aeval (R := R) (A := A) k Polynomial.X
  rw [aeval_X, eval_X, LensSpace.shearedCurve_longitude,
    show shearedCurve A 0 (0, 1) = Skein.Torus.threaded (R := R) A 0 1 by simp [shearedCurve]]
    at h₁
  have h₂ := LensSpace.leftShellMap_meridian (G := zeroGluing) (R := R) (A := A)
  rw [show zeroGluing.p = -0 from rfl, show zeroGluing.q = -1 from rfl,
    Skein.Torus.threaded_neg] at h₂
  have e₁ := LensSpace.heegaardMap_mul_left (G := zeroGluing) h₁ 1
  have e₂ := LensSpace.heegaardMap_mul_right (G := zeroGluing) h₂
    (aeval (Skein.Torus.threaded A 1 0) (Chebyshev.S R k))
  rw [mul_one, mul_one] at e₁
  rw [mul_one, e₁] at e₂
  show _ • SkeinModule.map R A contMDiff_fromLens fromLens_injective
    isOrientationPreserving_fromLens (LensSpace.heegaardMap zeroGluing R A _) = 0
  rw [← map_smul, add_smul, e₂, neg_smul, neg_add_cancel, map_zero]

end

variable {r : ℕ} {a : ℂˣ}

/-- At a primitive `4r`-th root of unity the colours `1, …, 2r - 3` of a core vanish. -/
lemma sphereTorusMap_chebyshev_eq_zero (ha : IsPrimitiveRoot (a : ℂ) (4 * r)) {k : ℕ}
    (hk : 0 < k) (hk' : k + 3 ≤ 2 * r) :
    sphereTorusMap (aeval (Skein.Torus.threaded a 1 0) (Chebyshev.S ℂ (k : ℤ))) = 0 := by
  refine (smul_eq_zero.1 (smul_sphereTorusMap_chebyshev (k : ℤ))).resolve_left fun h => ?_
  have h0 : (a : ℂ) ≠ 0 := a.ne_zero
  have hz : ∀ n : ℕ, ((a ^ (-(n : ℤ)) : ℂˣ) : ℂ) = ((a : ℂ) ^ n)⁻¹ := fun n => by simp
  have h' : ((a : ℂ) ^ (2 * k) - 1) * ((a : ℂ) ^ (2 * k + 4) - 1) = 0 := by
    rw [show 2 * (k : ℤ) + 2 = ((2 * k + 2 : ℕ) : ℤ) by push_cast; ring, hz, zpow_natCast,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val, inv_pow] at h
    field_simp at h
    refine (mul_eq_zero.1 (?_ : (a : ℂ) ^ 2 * _ = 0)).resolve_left (pow_ne_zero 2 h0)
    linear_combination -h
  rcases mul_eq_zero.1 h' with h | h
  · exact ha.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.1 h)
  · exact ha.pow_ne_one_of_pos_of_lt (by omega) (by omega) (sub_eq_zero.1 h)

/-- Two colours up to `r - 2` on the two cores have the value of the empty link if they are equal
and vanish otherwise. -/
theorem threadEach_cores_chebyshev (ha : IsPrimitiveRoot (a : ℂ) (4 * r)) {n m : ℕ}
    (hn : n + 2 ≤ r) (hm : m + 2 ≤ r) :
    SkeinModule.threadEach flatOrientation a (nearCore.union farCore disjoint_image_cores)
        (Fin.append (fun _ => Chebyshev.S ℂ (n : ℤ)) fun _ => Chebyshev.S ℂ (m : ℤ)) =
      if n = m then SkeinModule.mk flatOrientation ℂ a (FramedLink.emptyLink _ _) else 0 := by
  have hS : Chebyshev.S ℂ (n : ℤ) * Chebyshev.S ℂ (m : ℤ) = ∑ j ∈ Finset.range (min n m + 1),
      Chebyshev.S ℂ (((n - m) + (m - n) + 2 * j : ℕ) : ℤ) := by
    simpa [Polynomial.map_sum] using
      congrArg (Polynomial.map (Int.castRingHom ℂ)) (TL.chebyshevS_mul_nat n m)
  rw [threadEach_cores, hS, map_sum, map_sum]
  split_ifs with h
  · subst h
    rw [Finset.sum_eq_single 0 (fun j hj h0 => sphereTorusMap_chebyshev_eq_zero ha (by omega)
      (by simp only [Finset.mem_range] at hj; omega)) (by simp)]
    simp [sphereTorusMap_one]
  · exact Finset.sum_eq_zero fun j hj => sphereTorusMap_chebyshev_eq_zero ha (by omega)
      (by simp only [Finset.mem_range] at hj; omega)

/-- A functional reads two colours up to `r - 2` on the cores as the empty link or zero. -/
theorem apply_threadEach_cores_chebyshev (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    (Φ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ) {n m : ℕ}
    (hn : n + 2 ≤ r) (hm : m + 2 ≤ r) :
    Φ (SkeinModule.threadEach circleTimesSphereManifold.orientation a
        (nearCore.union farCore disjoint_image_cores)
        (Fin.append (fun _ => Chebyshev.S ℂ (n : ℤ)) fun _ => Chebyshev.S ℂ (m : ℤ))) =
      if n = m then Φ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a
        (FramedLink.emptyLink _ _)) else 0 := by
  refine (congrArg Φ (threadEach_cores_chebyshev ha hn hm)).trans ?_
  split_ifs
  · rfl
  · exact map_zero Φ

/-- A functional of pair values is one on the empty link. -/
theorem apply_emptyLink_eq_one (hr : 2 ≤ r) (ha : IsPrimitiveRoot (a : ℂ) (4 * r))
    (Φ : SkeinModule circleTimesSphereManifold.orientation ℂ a →ₗ[ℂ] ℂ)
    (hΦ : ∀ (K : FramedLink (𝓡 3) circleTimesSphereManifold.carrier) v,
      circleTimesSphereManifold.IsPairValue (2 * r) a K v →
        v = Φ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a K)) :
    Φ (SkeinModule.mk circleTimesSphereManifold.orientation ℂ a
      (FramedLink.emptyLink _ _)) = 1 :=
  (hΦ _ _ (circleTimesSphereManifold_isPairValue_empty (by omega)
    (by rwa [show 2 * (2 * r) = 4 * r by ring]))).symm

end CircleSurgery

end Canon
