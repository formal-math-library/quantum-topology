/-
Tests for the Hopf pairing of a Heegaard splitting of the 3-sphere.
-/
import Canon.WRT.HopfPairing
import Canon.WRT.BHMVSpace.Sanity
import Canon.Lemmas.WRT.HopfForm
import Canon.Lemmas.WRT.CliffordUpperLongitude
import Canon.Lemmas.Skein.MeridianRecursion

/-!
# Tests for `WRT.IsHopfPairing`

* Existence and uniqueness: for a complex unit `A` whose conjugate is `A⁻¹`, in particular for a
  root of unity, every Heegaard splitting of the 3-sphere has exactly one Hopf pairing.
* Values: the pairing of the two empty links is `1`; the pairing of a link of the first
  handlebody with the empty link is the Kauffman bracket of the link in the sphere.
* The second variable: a crossing in the second handlebody is resolved by the skein relation
  of the sphere, because the orientation is reversed and the coefficients are conjugated.
* The relation to the pairing with values in the skein module of the sphere, and to the space
  of the splitting: a skein of the first handlebody represents the zero vector exactly when its
  Hopf pairing with every skein of the second handlebody vanishes.
* A link of the collar of the first handlebody moves across the Heegaard surface into the
  second handlebody without changing the pairing.
* The Heegaard splitting of genus one along the Clifford torus: the Gram matrix of the empty
  link and the core of each solid torus, with entries `1`, `-(A² + A⁻²)` and
  `(A⁴ + A⁻⁴)(A² + A⁻²)`, the values of the unknot and of the Hopf link; the whole matrix
  `(vᵢ, v_j) = (-1)^(i+j) [(i+1)(j+1)]` of the source, for the cores coloured by the Chebyshev
  polynomials `S_i` and `S_j`; the twisted cores.
* Non-examples: the zero form, the negative of a Hopf pairing.
* Examples: splittings of genus zero and one with their Hopf pairings at every root of unity of
  odd order.
-/

namespace WRT

namespace HopfPairingSanity

open scoped Manifold ContDiff
open Skein Set HeegaardSplittingSanity BHMVSpaceSanity
open BHMVSpace (collarAction)

noncomputable section

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) :=
  ⟨finrank_euclideanSpace_fin⟩

/-! ### Every Heegaard splitting -/

section Splitting

variable {E₀ : Type*} [NormedAddCommGroup E₀] [NormedSpace ℝ E₀] [FiniteDimensional ℝ E₀]
  {G₀ : Type*} [TopologicalSpace G₀] {J : ModelWithCorners ℝ E₀ G₀}
  {F : Type*} [TopologicalSpace F] [ChartedSpace G₀ F] [IsManifold J ∞ F]
  {oF : Manifold.Orientation J F} {g : ℕ} {A : ℂˣ}

/-- **The Hopf pairing exists and is unique** for every Heegaard splitting of the 3-sphere and
every complex unit `A` whose complex conjugate is `A⁻¹`. -/
theorem existsUnique_isHopfPairing (s : HeegaardSplitting oF g) (A : ℂˣ)
    (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) :
    ∃! β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
        SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ, IsHopfPairing s A β := by
  obtain ⟨β, hβ⟩ := s.exists_sesquilinear_union A hA
  exact ⟨β, hβ, fun β' hβ' => s.sesquilinear_union_unique hβ' hβ⟩

/-- **The case of the source**: at a complex root of unity `A` of odd order `N` every Heegaard
splitting of the 3-sphere has exactly one Hopf pairing. -/
theorem existsUnique_isHopfPairing_of_isPrimitiveRoot (s : HeegaardSplitting oF g) (A : ℂˣ)
    {N : ℕ} (hN : Odd N) (hA : IsPrimitiveRoot (A : ℂ) N) :
    ∃! β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
        SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ, IsHopfPairing s A β := by
  refine existsUnique_isHopfPairing s A ?_
  rw [Units.val_inv_eq_inv_val, Complex.inv_eq_conj (hA.norm'_eq_one hN.pos.ne')]

/-- **The Hopf pairing is determined by its values on framed links**: two forms which are Hopf
pairings of the same splitting at the same unit are equal. -/
theorem isHopfPairing_unique {s : HeegaardSplitting oF g}
    {β β' : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) (h' : IsHopfPairing s A β') : β = β' :=
  s.sesquilinear_union_unique h h'

/-- **The pairing of the two empty links is `1`.** -/
theorem apply_mk_empty_mk_empty {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) :
    β (SkeinModule.mk s.lowerOrientation ℂ A ∅) (SkeinModule.mk (-s.upperOrientation) ℂ A ∅) =
      1 := by
  have h0 := h ∅ ∅ ∅ (by simp)
  refine (s.smul_mk_empty_injective A ?_).symm
  simpa using h0

/-- **The Hopf pairing and the pairing with values in the skein module of the sphere**: on the
classes of framed links, the Hopf pairing times the class of the empty link of the sphere is
the pairing from which the space of the splitting is built. -/
theorem smul_mk_empty_eq_hopfPairing {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) (L₁ : FramedLink (𝓡 3) s.lower) (L₂ : FramedLink (𝓡 3) s.upper) :
    β (SkeinModule.mk s.lowerOrientation ℂ A L₁) (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) •
        SkeinModule.mk s.orientation ℂ A ∅ =
      BHMVSpace.hopfPairing s ℂ A (SkeinModule.mk s.lowerOrientation ℂ A L₁)
        (SkeinModule.mk s.upperOrientation ℂ A L₂) := by
  obtain ⟨L, hL⟩ := s.exists_framedLink_union L₁ L₂
  rw [hopfPairing_mk_mk s hL, h L₁ L₂ L hL]

/-- **Linearity in the first variable**: for every skein `x` of the first handlebody and every
framed link `L₂` of the second, the Hopf pairing of `x` with the class of `L₂` times the class
of the empty link of the sphere is the pairing of `x` with `L₂` in the skein module of the
sphere. -/
theorem smul_mk_empty_eq_hopfPairing_apply {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) (x : SkeinModule s.lowerOrientation ℂ A)
    (L₂ : FramedLink (𝓡 3) s.upper) :
    β x (SkeinModule.mk (-s.upperOrientation) ℂ A L₂) • SkeinModule.mk s.orientation ℂ A ∅ =
      BHMVSpace.hopfPairing s ℂ A x (SkeinModule.mk s.upperOrientation ℂ A L₂) := by
  have key : (LinearMap.toSpanSingleton ℂ _ (SkeinModule.mk s.orientation ℂ A ∅)).comp
        (β.flip (SkeinModule.mk (-s.upperOrientation) ℂ A L₂)) =
      (BHMVSpace.hopfPairing s ℂ A).flip (SkeinModule.mk s.upperOrientation ℂ A L₂) :=
    SkeinModule.hom_ext s.lowerOrientation ℂ A fun L₁ => by
      simpa using smul_mk_empty_eq_hopfPairing h L₁ L₂
  simpa using congrArg (fun f => f x) key

/-- **The pairing with the empty link is the Kauffman bracket**: for a framed link `L₁` of the
first handlebody, its class in the skein module of the sphere is the Hopf pairing of `L₁` with
the empty link of the second handlebody times the class of the empty link of the sphere. -/
theorem mk_eq_apply_mk_mk_empty_smul {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) {L₁ : FramedLink (𝓡 3) s.lower}
    {L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Subtype.val '' (L₁ : Set s.lower)) :
    SkeinModule.mk s.orientation ℂ A L =
      β (SkeinModule.mk s.lowerOrientation ℂ A L₁) (SkeinModule.mk (-s.upperOrientation) ℂ A ∅) •
        SkeinModule.mk s.orientation ℂ A ∅ :=
  h L₁ ∅ L (by rw [hL, FramedLink.coe_empty, image_empty, union_empty])

/-- **The skein relation of the sphere holds in the second variable.**  Let `A` be a complex
unit whose conjugate is `A⁻¹`, and let `(L₊, L₀, L∞)` be a skein triple of the second
handlebody for the orientation of the sphere.  For the reversed orientation the skein relation
reads `[L₊] = A [L∞] + A⁻¹ [L₀]`, and the Hopf pairing conjugates the two coefficients: for a
framed link `L₁` of the first handlebody, the class in the sphere of the union of `L₁` and `L₊`
is `A (L₁, L₀) + A⁻¹ (L₁, L∞)` times the class of the empty link, as the skein relation of the
sphere demands. -/
theorem mk_union_skeinTriple {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) (h : IsHopfPairing s A β)
    (L₁ : FramedLink (𝓡 3) s.lower) {Lp L0 Li : FramedLink (𝓡 3) s.upper}
    (ht : IsSkeinTriple s.upperOrientation Lp L0 Li)
    {L : FramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
    (hL : (L : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) =
      Subtype.val '' (L₁ : Set s.lower) ∪ Subtype.val '' (Lp : Set s.upper)) :
    SkeinModule.mk s.orientation ℂ A L =
      ((A : ℂ) * β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
          (SkeinModule.mk (-s.upperOrientation) ℂ A L0) +
        ((A⁻¹ : ℂˣ) : ℂ) * β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
          (SkeinModule.mk (-s.upperOrientation) ℂ A Li)) •
        SkeinModule.mk s.orientation ℂ A ∅ := by
  have key : ∀ b0 bi : ℂ, starRingEnd ℂ (A : ℂ) • bi + starRingEnd ℂ ((A⁻¹ : ℂˣ) : ℂ) • b0 =
      (A : ℂ) * b0 + ((A⁻¹ : ℂˣ) : ℂ) * bi := fun b0 bi => by
    rw [hA, HeegaardSplitting.conj_inv_eq hA, smul_eq_mul, smul_eq_mul, add_comm]
  have e : β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
      (SkeinModule.mk (-s.upperOrientation) ℂ A Lp) =
      (A : ℂ) * β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
          (SkeinModule.mk (-s.upperOrientation) ℂ A L0) +
        ((A⁻¹ : ℂˣ) : ℂ) * β (SkeinModule.mk s.lowerOrientation ℂ A L₁)
          (SkeinModule.mk (-s.upperOrientation) ℂ A Li) :=
    (congrArg (β (SkeinModule.mk s.lowerOrientation ℂ A L₁))
      (SkeinModule.mk_skeinTriple_neg s.upperOrientation ℂ A ht)).trans
      (((β (SkeinModule.mk s.lowerOrientation ℂ A L₁)).map_add _ _).trans
        ((congrArg₂ (· + ·) ((β (SkeinModule.mk s.lowerOrientation ℂ A L₁)).map_smulₛₗ _ _)
          ((β (SkeinModule.mk s.lowerOrientation ℂ A L₁)).map_smulₛₗ _ _)).trans (key _ _)))
  exact (h L₁ Lp L hL).trans (congrArg (fun c : ℂ => c • SkeinModule.mk s.orientation ℂ A ∅) e)

/-- **The Hopf pairing and the space of the splitting**: for a complex unit `A` whose conjugate
is `A⁻¹`, a skein of the first handlebody represents the zero vector of the space of the
splitting exactly when its Hopf pairing with every skein of the second handlebody vanishes.
So the space of the splitting is the skein module of the first handlebody divided by the left
kernel of the Hopf pairing. -/
theorem mk_eq_zero_iff_forall_apply_eq_zero {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (hA : starRingEnd ℂ (A : ℂ) = ((A⁻¹ : ℂˣ) : ℂ)) (h : IsHopfPairing s A β)
    (u : SkeinModule s.lowerOrientation ℂ A) :
    BHMVSpace.mk s ℂ A u = 0 ↔ ∀ y, β u y = 0 := by
  rw [mk_eq_zero_iff]
  have key : ∀ y, BHMVSpace.hopfPairing s ℂ A u (s.upperMirror A hA y) =
      β u y • SkeinModule.mk s.orientation ℂ A ∅ := fun y =>
    s.unionPairing_upperMirror hA (fun _ _ _ hL => hopfPairing_mk_mk s hL) h u y
  constructor
  · intro hu y
    refine s.smul_mk_empty_injective A ?_
    simp only [zero_smul]
    rw [← key y, hu]
  · intro hu v
    obtain ⟨y, rfl⟩ := s.upperMirror_surjective A hA v
    rw [key, hu, zero_smul]

/-- **A link of the collar moves across the Heegaard surface**: for a framed link `L` of the
thickened surface and its copy `K` in the collar of the second handlebody, the Hopf pairing of
`L · u` with the empty link of the second handlebody is the Hopf pairing of `u` with `K`, for
every skein `u` of the first handlebody. -/
theorem apply_collarAction_mk_empty {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) {L : FramedLink (J.prod 𝓘(ℝ, ℝ)) (F × ℝ)}
    {K : FramedLink (𝓡 3) s.upper}
    (hK : Subtype.val '' (K : Set s.upper) =
      (fun q : F × ℝ => s.bicollar (q.1, 1 / (1 + Real.exp (-q.2)))) '' (L : Set (F × ℝ)))
    (u : SkeinModule s.lowerOrientation ℂ A) :
    β (collarAction s ℂ A (SkeinModule.mk _ ℂ A L) u)
        (SkeinModule.mk (-s.upperOrientation) ℂ A ∅) =
      β u (SkeinModule.mk (-s.upperOrientation) ℂ A K) := by
  refine s.smul_mk_empty_injective A ?_
  exact (smul_mk_empty_eq_hopfPairing_apply h _ ∅).trans
    ((hopfPairing_collarAction_mk_empty s hK u).trans
      (smul_mk_empty_eq_hopfPairing_apply h u K).symm)

/-- **The zero form is not a Hopf pairing.** -/
theorem not_isHopfPairing_zero (s : HeegaardSplitting oF g) (A : ℂˣ) :
    ¬ IsHopfPairing s A 0 := by
  intro h
  have h1 := apply_mk_empty_mk_empty h
  simp at h1

/-- **The negative of a Hopf pairing is not a Hopf pairing.** -/
theorem not_isHopfPairing_neg {s : HeegaardSplitting oF g}
    {β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
      SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}
    (h : IsHopfPairing s A β) : ¬ IsHopfPairing s A (-β) := by
  intro h'
  have h1 := apply_mk_empty_mk_empty h
  have h2 := apply_mk_empty_mk_empty h'
  rw [LinearMap.neg_apply, LinearMap.neg_apply, h1] at h2
  norm_num at h2

end Splitting

/-! ### The coloured Hopf link in the Heegaard splitting of genus one

Over every commutative ring: the classes `vᵢ = S_i((1, 0)) · [∅]` of the core of the first solid
torus of the Clifford splitting, coloured by the Chebyshev polynomials, are eigenvectors of the
meridian `(0, 1)`, and the longitude `(1, 0)` bounds a disc in the second solid torus.  These
two facts give the pairing, with values in the skein module of the sphere, of the cores of the
two solid tori coloured by `S_i` and `S_j`. -/

section CliffordRing

variable {R : Type*} [CommRing R]
  {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hoN : (thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar)

/-- **The meridian encircles the coloured core.**  In the first solid torus of the Clifford
splitting, the Chebyshev polynomial `S_n` of the longitude `(1, 0)`, applied to the class of the
empty link, is an eigenvector of the meridian `(0, 1)` with the eigenvalue
`-(A^(2(n+1)) + A^(-2(n+1)))`. -/
theorem collarAction_meridian_chebyshev (A : Rˣ) (n : ℕ) :
    collarAction (cliffordSplitting oN hoN) R A
        (curveClass Surface.torusOrientation R A (torusCurve 0 1))
        (collarAction (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) =
      -((((A : R) ^ 2) ^ (n + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (n + 1)) •
        collarAction (cliffordSplitting oN hoN) R A
          (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
            (Polynomial.Chebyshev.S R n))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)) := by
  have hlong : torusCurve (-1) 0 = torusCurve 1 0 := by
    have e := Torus.range_slopeMap_neg 1 0
    rw [neg_zero] at e
    exact e
  have h₁ : ∀ m : ℤ,
      curveClass Surface.torusOrientation R A (torusCurve m 1) *
          curveClass Surface.torusOrientation R A (torusCurve 1 0) =
        (A : R) • curveClass Surface.torusOrientation R A (torusCurve (m - 1) 1) +
          ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve (m + 1) 1) := by
    intro m
    have hmul := curveClass_torusCurve_mul_of_det_eq_one R A (p := m) (q := 1) (r := -1)
      (s := 0) (by ring)
    have e1 : torusCurve (m + -1) (1 + 0) = torusCurve (m - 1) 1 := by
      rw [add_zero, ← sub_eq_add_neg]
    have e2 : torusCurve (m - -1) (1 - 0) = torusCurve (m + 1) 1 := by
      rw [sub_neg_eq_add, sub_zero]
    rw [hlong, e1, e2] at hmul
    exact hmul
  have h₂ : ∀ m : ℤ,
      curveClass Surface.torusOrientation R A (torusCurve 1 0) *
          curveClass Surface.torusOrientation R A (torusCurve m 1) =
        (A : R) • curveClass Surface.torusOrientation R A (torusCurve (m + 1) 1) +
          ((A⁻¹ : Rˣ) : R) • curveClass Surface.torusOrientation R A (torusCurve (m - 1) 1) := by
    intro m
    have hmul := curveClass_torusCurve_mul_of_det_eq_one R A (p := 1) (q := 0) (r := m)
      (s := 1) (by ring)
    have e1 : torusCurve (1 + m) (0 + 1) = torusCurve (m + 1) 1 := by
      rw [zero_add, add_comm]
    have e2 : torusCurve (1 - m) (0 - 1) = torusCurve (m - 1) 1 := by
      have e := Torus.range_slopeMap_neg (m - 1) 1
      rw [neg_sub] at e
      rw [zero_sub]
      exact e
    rw [e1, e2] at hmul
    exact hmul
  have e2 : (((-(A ^ 3)) ^ (-(1 : ℤ)) : Rˣ) : R) = -((A⁻¹ : Rˣ) : R) ^ 3 := by
    rw [zpow_neg_one, inv_neg, Units.val_neg, ← inv_pow, Units.val_pow_eq_pow_val]
  exact Skein.MeridianRecursion.act_aeval_S_of_unit
    (fun x y u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1)
    (fun u => (collarAction_mul (cliffordSplitting oN hoN) 1 1 u).2) A
    (c := fun m : ℤ => curveClass Surface.torusOrientation R A (torusCurve m 1)) h₁ h₂
    (collarAction_meridian hoN A)
    ((collarAction_torusCurve_one hoN A 1).trans
      ((congrArg (fun r : R => r • _) e2).trans (neg_smul _ _))) n

/-- **The longitude of the first solid torus bounds a disc in the second.**  The pairing of
`(1, 0) · u` with the empty link of the second solid torus is `-(A² + A⁻²)` times the pairing
of `u` with the empty link: the longitude is moved across the torus into the second solid
torus, where it bounds a disc. -/
theorem hopfPairing_longitude_mul (A : Rˣ)
    (u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A) :
    BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
        (collarAction (cliffordSplitting oN hoN) R A
          (curveClass Surface.torusOrientation R A (torusCurve 1 0)) u)
        (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A u
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅)) := by
  have hab : -Real.log (7 / 5) < Real.log 3 := by
    have h1 := Real.log_pos (show (1 : ℝ) < 3 by norm_num)
    have h2 := Real.log_pos (show (1 : ℝ) < 7 / 5 by norm_num)
    linarith
  obtain ⟨K, hK⟩ := exists_coe_eq_upperCollar_torusCurve hoN
    (isCoprime_one_left : IsCoprime 1 (0 : ℤ)) hab
  rw [hopfPairing_collarAction_torusCurve hoN A isCoprime_one_left hab hK u,
    Clifford.mk_upper_longitude (cliffordSplitting oN hoN).upperOrientation A hK, map_neg,
    map_smul]

/-- **The matrix of the coloured Hopf link.**  Let `vᵢ = S_i((1, 0)) · [∅]` be the class of the
core of the first solid torus coloured by the Chebyshev polynomial `S_i`.  The meridian `(0, 1)`
of the first solid torus runs once along the core of the second, so the class `S_j` of the core
of the second solid torus pairs with `vᵢ` as the empty link pairs with `S_j((0, 1)) · vᵢ`.  With
`q = A²`, this pairing times `q - q⁻¹` is `(-1)^(i+j) (q^((i+1)(j+1)) - q^(-(i+1)(j+1)))` times
the class of the empty link of the sphere, for all `i` and `j`. -/
theorem hopfPairing_chebyshev_chebyshev (A : Rˣ) (i j : ℕ) :
    ((A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) •
      BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
          (collarAction (cliffordSplitting oN hoN) R A
            (Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 0 1))
                (Polynomial.Chebyshev.S R j) *
              Polynomial.aeval (curveClass Surface.torusOrientation R A (torusCurve 1 0))
                (Polynomial.Chebyshev.S R i))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅))
          (SkeinModule.mk (cliffordSplitting oN hoN).upperOrientation R A ∅) =
      ((-1) ^ (i + j) *
        ((A : R) ^ (2 * ((i + 1) * (j + 1))) - ((A⁻¹ : Rˣ) : R) ^ (2 * ((i + 1) * (j + 1))))) •
        SkeinModule.mk oN R A ∅ := by
  have hmul : ∀ (x y : SkeinAlgebra Surface.torusOrientation R A)
      (u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A),
      collarAction (cliffordSplitting oN hoN) R A (x * y) u =
        collarAction (cliffordSplitting oN hoN) R A x
          (collarAction (cliffordSplitting oN hoN) R A y u) :=
    fun x y u => (collarAction_mul (cliffordSplitting oN hoN) x y u).1
  have hone : ∀ u : SkeinModule (cliffordSplitting oN hoN).lowerOrientation R A,
      collarAction (cliffordSplitting oN hoN) R A 1 u = u :=
    fun u => (collarAction_mul (cliffordSplitting oN hoN) 1 1 u).2
  have hAB : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := Units.mul_inv A
  have hqp : (A : R) ^ 2 * ((A⁻¹ : Rˣ) : R) ^ 2 = 1 := by rw [← mul_pow, hAB, one_pow]
  have hAA : (A : R) * (A : R) * (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) = 1 := by
    linear_combination (1 + (A : R) * ((A⁻¹ : Rˣ) : R)) * hAB
  have hqp' : ((A : R) ^ 2) ^ (i + 1) * (((A⁻¹ : Rˣ) : R) ^ 2) ^ (i + 1) = 1 := by
    rw [← mul_pow, hqp, one_pow]
  -- the meridian acts on `vᵢ` as a scalar, hence so do its Chebyshev polynomials
  have hmer := Skein.MeridianRecursion.act_aeval_of_act_eq_smul hmul hone
    ((collarAction_meridian_chebyshev hoN A i).trans (neg_smul _ _).symm)
    (Polynomial.Chebyshev.S R j)
  -- the pairing with the empty link turns the longitude into the scalar `-(A² + A⁻²)`
  have hlon := Skein.MeridianRecursion.pairing_act_aeval hmul hone
    (BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A)
    (fun u => (hopfPairing_longitude_mul hoN A u).trans (neg_smul _ _).symm)
    (Polynomial.Chebyshev.S R i)
    (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅)
  have hP0 : BHMVSpace.hopfPairing (cliffordSplitting oN hoN) R A
      (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation R A ∅) (SkeinModule.mk
          (cliffordSplitting oN hoN).upperOrientation R A ∅) = SkeinModule.mk oN R A ∅ :=
    hopfPairing_mk_mk_empty (cliffordSplitting oN hoN) (L := ∅) (by
      rw [FramedLink.coe_empty, FramedLink.coe_empty, image_empty])
  rw [hP0] at hlon
  have hS1 := eval_chebyshev_S_neg_add hAA i
  have hS2 := eval_chebyshev_S_neg_add hqp' j
  have hpow' : ∀ x : R, ((x ^ 2) ^ (i + 1)) ^ (j + 1) = x ^ (2 * ((i + 1) * (j + 1))) :=
    fun x => by rw [← pow_mul, ← pow_mul]
  rw [hpow', hpow'] at hS2
  refine smul_pairing_eq_smul _ ((hmul _ _ _).trans hmer) hlon ?_
  linear_combination (Polynomial.Chebyshev.S R j).eval
      (-(((A : R) ^ 2) ^ (i + 1) + (((A⁻¹ : Rˣ) : R) ^ 2) ^ (i + 1))) * hS1 +
    (-1) ^ i * hS2

end CliffordRing

/-! ### The Heegaard splitting of genus one along the Clifford torus

The first solid torus has the class `v₀ = [∅]` of the empty link and the classes
`vᵢ = S_i((1, 0)) · [∅]` of its core, the longitude of the torus pushed in through the collar,
coloured by the Chebyshev polynomials `S_i`; in particular `v₁ = (1, 0) · [∅]`.  The meridian
`(0, 1)` of the first solid torus runs once along the core of the second one. -/

section Clifford

variable {oN : Manifold.Orientation (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)}
  (hoN : (thickenedOrientation Surface.torusOrientation).Preserves oN Clifford.bicollar)
  {A : ℂˣ}
  {β : SkeinModule (cliffordSplitting oN hoN).lowerOrientation ℂ A →ₗ[ℂ]
    SkeinModule (-(cliffordSplitting oN hoN).upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ}

/-- **The unknot**: the core of the first solid torus bounds a disc in the sphere, and its Hopf
pairing with the empty link of the second solid torus is `-(A² + A⁻²)`. -/
theorem apply_longitude_empty (h : IsHopfPairing (cliffordSplitting oN hoN) A β) :
    β (collarAction (cliffordSplitting oN hoN) ℂ A
          (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅))
        (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A ∅) =
      -((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
  refine (cliffordSplitting oN hoN).smul_mk_empty_injective A ?_
  exact (smul_mk_empty_eq_hopfPairing_apply h _ ∅).trans
    ((hopfPairing_longitude_empty hoN A).trans (neg_smul _ _).symm)

/-- **The core of the second solid torus against the empty link**: the copy in the collar of
the second solid torus of the meridian of the first one pairs with the empty link of the first
solid torus to `-(A² + A⁻²)`. -/
theorem apply_empty_meridian (h : IsHopfPairing (cliffordSplitting oN hoN) A β) {a b : ℝ}
    (hab : a < b) {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 0 1 ×ˢ Icc a b)) :
    β (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅)
        (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A K) =
      -((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
  refine (cliffordSplitting oN hoN).smul_mk_empty_injective A ?_
  exact (smul_mk_empty_eq_hopfPairing_apply h _ K).trans
    ((hopfPairing_empty_meridian hoN A hab hK).trans (neg_smul _ _).symm)

/-- **The Hopf link**: the cores of the two solid tori form a Hopf link of the sphere, and
their Hopf pairing is `(A⁴ + A⁻⁴)(A² + A⁻²)`, the value `(v₁, v₁) = [4]` of the source. -/
theorem apply_longitude_meridian (h : IsHopfPairing (cliffordSplitting oN hoN) A β) {a b : ℝ}
    (hab : a < b) {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 0 1 ×ˢ Icc a b)) :
    β (collarAction (cliffordSplitting oN hoN) ℂ A
          (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅))
        (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A K) =
      ((A : ℂ) ^ 4 + ((A⁻¹ : ℂˣ) : ℂ) ^ 4) *
        ((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
  refine (cliffordSplitting oN hoN).smul_mk_empty_injective A ?_
  exact (smul_mk_empty_eq_hopfPairing_apply h _ K).trans
    (hopfPairing_longitude_meridian hoN A hab hK)

/-- **The longitude of the first solid torus is a meridian of the second**: its copy in the
collar of the second solid torus bounds a disc there, and pairs with the empty link of the
first solid torus to `-(A² + A⁻²)`. -/
theorem apply_empty_longitude (h : IsHopfPairing (cliffordSplitting oN hoN) A β) {a b : ℝ}
    (hab : a < b) {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 1 0 ×ˢ Icc a b)) :
    β (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅)
        (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A K) =
      -((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
  refine (cliffordSplitting oN hoN).smul_mk_empty_injective A ?_
  exact (smul_mk_empty_eq_hopfPairing_apply h _ K).trans
    ((hopfPairing_empty_longitude hoN A hab hK).trans (neg_smul _ _).symm)

/-- **The twisted cores**: the curve of slope `(1, q)` of the torus, pushed into the first
solid torus, is its core with `-q` more twists of the framing, an unknot of the sphere with
this framing, and its Hopf pairing with the empty link is `(-A³)^(-q)` times `-(A² + A⁻²)`.
The mirror image would give `(-A³)^q`. -/
theorem apply_torusCurve_one_empty (h : IsHopfPairing (cliffordSplitting oN hoN) A β) (q : ℤ) :
    β (collarAction (cliffordSplitting oN hoN) ℂ A
          (curveClass Surface.torusOrientation ℂ A (torusCurve 1 q))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅))
        (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A ∅) =
      (((-(A ^ 3)) ^ (-q) : ℂˣ) : ℂ) *
        -((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
  rw [collarAction_torusCurve_one hoN A q, map_smul, LinearMap.smul_apply,
    apply_longitude_empty hoN h, smul_eq_mul]

/-- **The matrix of the source.**  Let `vᵢ = S_i((1, 0)) · [∅]` be the class of the core of the
first solid torus coloured by the Chebyshev polynomial `S_i`.  The meridian `(0, 1)` of the
first solid torus runs once along the core of the second, and the Chebyshev polynomial `S_j` of
this curve is pushed into the first solid torus, around `vᵢ`.  With `q = A²`, the Hopf pairing
of `S_j((0, 1)) · vᵢ` with the empty link of the second solid torus, times `q - q⁻¹`, is
`(-1)^(i+j) (q^((i+1)(j+1)) - q^(-(i+1)(j+1)))` for all `i` and `j`: the value
`(vᵢ, v_j) = (-1)^(i+j) [(i+1)(j+1)]` of the source. -/
theorem apply_chebyshev (h : IsHopfPairing (cliffordSplitting oN hoN) A β) (i j : ℕ) :
    ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) *
      β (collarAction (cliffordSplitting oN hoN) ℂ A
            (Polynomial.aeval (curveClass Surface.torusOrientation ℂ A (torusCurve 0 1))
                (Polynomial.Chebyshev.S ℂ j) *
              Polynomial.aeval (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
                (Polynomial.Chebyshev.S ℂ i))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅))
          (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A ∅) =
      (-1) ^ (i + j) *
        ((A : ℂ) ^ (2 * ((i + 1) * (j + 1))) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * ((i + 1) * (j + 1)))) := by
  refine (cliffordSplitting oN hoN).smul_mk_empty_injective A ?_
  have e := hopfPairing_chebyshev_chebyshev hoN A i j
  rw [← smul_mk_empty_eq_hopfPairing_apply h _ ∅, smul_smul] at e
  exact e

/-- **The matrix of the source in quantum integers.**  At a complex root of unity `A` of odd
order `N ≠ 1`, with `q = A²` and `[n] = (qⁿ - q⁻ⁿ) / (q - q⁻¹)`, the Hopf pairing of
`S_j((0, 1)) · vᵢ` with the empty link of the second solid torus is
`(-1)^(i+j) [(i+1)(j+1)]`, for all `i` and `j`. -/
theorem apply_chebyshev_of_isPrimitiveRoot (h : IsHopfPairing (cliffordSplitting oN hoN) A β)
    {N : ℕ} (hN : Odd N) (hN1 : N ≠ 1) (hA : IsPrimitiveRoot (A : ℂ) N) (i j : ℕ) :
    β (collarAction (cliffordSplitting oN hoN) ℂ A
          (Polynomial.aeval (curveClass Surface.torusOrientation ℂ A (torusCurve 0 1))
              (Polynomial.Chebyshev.S ℂ j) *
            Polynomial.aeval (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
              (Polynomial.Chebyshev.S ℂ i))
          (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅))
        (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A ∅) =
      (-1) ^ (i + j) *
        (((A : ℂ) ^ (2 * ((i + 1) * (j + 1))) - ((A⁻¹ : ℂˣ) : ℂ) ^ (2 * ((i + 1) * (j + 1)))) /
          ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2)) := by
  have hAB : (A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) = 1 := Units.mul_inv A
  have h4 : (A : ℂ) ^ 4 ≠ 1 := by
    intro h1
    have hdvd : N ∣ 4 := (hA.pow_eq_one_iff_dvd 4).1 h1
    have hcop : Nat.Coprime N (2 ^ 2) := Nat.Coprime.pow_right 2 hN.coprime_two_right
    exact hN1 (hcop.eq_one_of_dvd hdvd)
  have hne : (A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2 ≠ 0 := fun h0 =>
    h4 (by linear_combination (A : ℂ) ^ 2 * h0 + ((A : ℂ) * ((A⁻¹ : ℂˣ) : ℂ) + 1) * hAB)
  rw [mul_div_assoc', eq_div_iff hne, mul_comm]
  exact apply_chebyshev hoN h i j

set_option maxHeartbeats 1000000 in
-- unifying the skein modules of the two solid tori with those of the splitting is slow
/-- **The column of the core of the second solid torus.**  The core of the second solid torus,
the copy in its collar of the meridian `(0, 1)` of the first one, pairs with the class
`vᵢ = S_i((1, 0)) · [∅]` of the coloured core of the first solid torus to
`(vᵢ, v₁) = (-1)^(i+1) [2(i+1)]`: with `q = A²`, the Hopf pairing times `q - q⁻¹` is
`(-1)^(i+1) (q^(2(i+1)) - q^(-2(i+1)))`, for every `i`. -/
theorem apply_chebyshev_meridian (h : IsHopfPairing (cliffordSplitting oN hoN) A β) {a b : ℝ}
    (hab : a < b) {K : FramedLink (𝓡 3) Clifford.upper}
    (hK : Subtype.val '' (K : Set Clifford.upper) =
        (fun x : (Circle × Circle) × ℝ => Clifford.bicollar (x.1, 1 / (1 + Real.exp (-x.2)))) ''
            (torusCurve 0 1 ×ˢ Icc a b)) (i : ℕ) :
    ((A : ℂ) ^ 2 - ((A⁻¹ : ℂˣ) : ℂ) ^ 2) *
      β (collarAction (cliffordSplitting oN hoN) ℂ A
            (Polynomial.aeval (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
              (Polynomial.Chebyshev.S ℂ i))
            (SkeinModule.mk (cliffordSplitting oN hoN).lowerOrientation ℂ A ∅))
          (SkeinModule.mk (-(cliffordSplitting oN hoN).upperOrientation) ℂ A K) =
      (-1) ^ (i + 1) * ((A : ℂ) ^ (4 * (i + 1)) - ((A⁻¹ : ℂˣ) : ℂ) ^ (4 * (i + 1))) := by
  refine (cliffordSplitting oN hoN).smul_mk_empty_injective A ?_
  have e := hopfPairing_chebyshev_chebyshev hoN A i 1
  have e4 : 2 * ((i + 1) * (1 + 1)) = 4 * (i + 1) := by ring
  rw [Nat.cast_one, Polynomial.Chebyshev.S_one, Polynomial.aeval_X,
    (collarAction_mul (cliffordSplitting oN hoN) _ _ _).1,
    hopfPairing_collarAction_torusCurve hoN A (isCoprime_zero_left.2 isUnit_one) hab hK,
    e4, ← smul_mk_empty_eq_hopfPairing_apply h _ K, smul_smul] at e
  exact e

end Clifford

/-! ### Heegaard splittings of genus zero and one have Hopf pairings -/

/-- **Examples exist**: at every complex root of unity `A` of odd order there are a Heegaard
splitting of genus zero, into two hemispheres, and a Heegaard splitting of genus one, along the
Clifford torus, each with its Hopf pairing; for the second one the Hopf pairing of the core of
the first solid torus with the empty link is `-(A² + A⁻²)`. -/
theorem exists_isHopfPairing (A : ℂˣ) {N : ℕ} (hN : Odd N) (hA : IsPrimitiveRoot (A : ℂ) N) :
    (∃ (s : HeegaardSplitting (Manifold.sphereOrientation 2) 0)
      (β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
        SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ), IsHopfPairing s A β) ∧
    ∃ (s : HeegaardSplitting Surface.torusOrientation 1)
      (β : SkeinModule s.lowerOrientation ℂ A →ₗ[ℂ]
        SkeinModule (-s.upperOrientation) ℂ A →ₛₗ[starRingEnd ℂ] ℂ), IsHopfPairing s A β ∧
      β (collarAction s ℂ A (curveClass Surface.torusOrientation ℂ A (torusCurve 1 0))
            (SkeinModule.mk s.lowerOrientation ℂ A ∅))
          (SkeinModule.mk (-s.upperOrientation) ℂ A ∅) =
        -((A : ℂ) * (A : ℂ) + ((A⁻¹ : ℂˣ) : ℂ) * ((A⁻¹ : ℂˣ) : ℂ)) := by
  constructor
  · obtain ⟨s, -⟩ := exists_heegaardSplitting_hemispheres
      (⟨EuclideanSpace.single 0 1, by simp⟩ : Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)
    exact ⟨s, (existsUnique_isHopfPairing_of_isPrimitiveRoot s A hN hA).exists⟩
  · obtain ⟨oN, hoN⟩ := Clifford.exists_preserves_bicollar Surface.torusOrientation
    have hex : ∃ β, IsHopfPairing (cliffordSplitting oN hoN) A β :=
      (existsUnique_isHopfPairing_of_isPrimitiveRoot (cliffordSplitting oN hoN) A hN hA).exists
    refine ⟨cliffordSplitting oN hoN, ?_⟩
    obtain ⟨β, hβ⟩ := hex
    exact ⟨β, hβ, apply_longitude_empty hoN hβ⟩

end

end HopfPairingSanity

end WRT
