import Canon.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.Checks.CharacterVariety.ManifoldLiouville
import Canon.Lemmas.Checks.CharacterVariety.SU2Measure
import Canon.Lemmas.SU2Rep.LiouvilleMeasure
import Canon.Lemmas.SU2Rep.Goldman
import Canon.Lemmas.SU2Rep.Invariant
import Canon.Lemmas.SU2Rep.LiouvilleInvariance

/-!
# Tests for the Liouville measure on the representation space of a surface group

The density: `liouvilleDensity` is the density `√|det (ω (τᵢ, τⱼ))|` of the volume of the form
`ω = ω_B / (4π²)`, where `ω_B` is the pairing of Goldman; it is `1` in Darboux coordinates of
`ω`; in the explicit chart of the surface group of genus two it is `16 / (4π²)³`.

The measure: on every group with standard generators, in particular on the surface group of
every genus, a Liouville measure exists and is unique, and `liouvilleMeasure` is this measure;
the condition does not depend on the system of standard generators; the measure of the classes
of a smooth injective family is the integral of its density, and the volume of the set of
parameters when the coordinates are Darboux coordinates of `ω`; two parametrisations of the
same set of classes have the same integral; in genus at least two a parametrised point has
measure zero; the classes of reducible representations, among them the trivial class, have
measure zero.

Genus two: the classes of the explicit chart over a set `W` of parameters have the measure
`16 / (4π²)³` times the volume of `W`; the total mass is positive; the zero measure is not a
Liouville measure and no other multiple of the Liouville measure is one; the Liouville measures
are exactly the measure `liouvilleMeasure 2 GenusTwoGroup`, which is not zero.

Defaults: in genus at most one no class is irreducible and the Liouville measure is zero, as for
the torus group; a group without standard generators, such as the trivial group in genus one or
the surface group of genus two in genus one, has no Liouville measure and the value is zero.

The older relation `SU2Rep.IsSymplecticVolume`, on measures on the irreducible locus and without
the normalisation: its solutions are exactly `(4π²)^(3g-3)` times the restriction of the
Liouville measure.

Automorphisms of the group, and so the mapping class group of the surface, keep the measure.  For
a surface and a Lie group isomorphic to `SU(2)` it is the measure of `Goldman.IsLiouvilleMeasure`
and the volume `ω^m / m!` of the manifold of irreducible classes, a `Manifold.LiouvilleMeasure`.
-/

namespace SU2Rep.LiouvilleMeasureSanity

open Matrix MeasureTheory
open scoped ContDiff

variable {Γ : Type*} [Group Γ] {g : ℕ}

/-! ### The density -/

/-- The normalisation as a form: the density is `√|det (ω (τᵢ, τⱼ))|` for the form
`ω = ω_B / (4π²)`, the pairing of Goldman divided by `4π²`. -/
theorem liouvilleDensity_eq_sqrt_det {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin (6 * g - 6) → cocycles ρ) :
    liouvilleDensity hab ρ τ = Real.sqrt |Matrix.det (Matrix.of fun i j : Fin (6 * g - 6) =>
      goldmanPairing hab ρ (τ i) (τ j) / (4 * Real.pi ^ 2))| := by
  have hK : (0 : ℝ) < 4 * Real.pi ^ 2 := by positivity
  have e : (Matrix.of fun i j : Fin (6 * g - 6) =>
      goldmanPairing hab ρ (τ i) (τ j) / (4 * Real.pi ^ 2)) =
      (4 * Real.pi ^ 2)⁻¹ • Matrix.of fun i j : Fin (6 * g - 6) =>
        goldmanPairing hab ρ (τ i) (τ j) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    rw [div_eq_inv_mul]
  have hp : (4 * Real.pi ^ 2)⁻¹ ^ (6 * g - 6) = ((4 * Real.pi ^ 2)⁻¹ ^ (3 * g - 3)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    omega
  rw [e, Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow, abs_of_pos (inv_pos.2 hK), hp,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity), inv_pow, ← div_eq_inv_mul]
  rfl

/-- The density is not negative. -/
theorem liouvilleDensity_nonneg {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin (6 * g - 6) → cocycles ρ) :
    0 ≤ liouvilleDensity hab ρ τ :=
  div_nonneg (Real.sqrt_nonneg _) (by positivity)

/-- In Darboux coordinates of `ω = ω_B / (4π²)`, that is, when the matrix of the pairings
`ω (τᵢ, τⱼ)` is a diagonal of blocks with rows `(0, 1)` and `(-1, 0)` after a pairing `e` of the
parameters, the density is `1`: the Liouville volume is the coordinate volume. -/
theorem liouvilleDensity_of_darboux {m : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin (6 * g - 6) → cocycles ρ)
    (e : Fin 2 × Fin m ≃ Fin (6 * g - 6))
    (h : ∀ i j : Fin 2 × Fin m,
      goldmanPairing hab ρ (τ (e i)) (τ (e j)) / (4 * Real.pi ^ 2) =
        if i.2 = j.2 then (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i.1 j.1 else 0) :
    liouvilleDensity hab ρ τ = 1 := by
  rw [liouvilleDensity_eq_sqrt_det]
  have hsub : (Matrix.of fun i j : Fin (6 * g - 6) =>
      goldmanPairing hab ρ (τ i) (τ j) / (4 * Real.pi ^ 2)).submatrix e e =
      Matrix.blockDiagonal fun _ : Fin m => (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    rw [Matrix.submatrix_apply, Matrix.of_apply, h i j, Matrix.blockDiagonal_apply]
  have hdet : (Matrix.of fun i j : Fin (6 * g - 6) =>
      goldmanPairing hab ρ (τ i) (τ j) / (4 * Real.pi ^ 2)).det = 1 := by
    rw [← Matrix.det_submatrix_equiv_self e, hsub, Matrix.det_blockDiagonal]
    simp [Matrix.det_fin_two_of]
  rw [hdet, abs_one, Real.sqrt_one]

/-- Value in genus two: on the tangents of the explicit chart of the surface group of genus two,
whose symplectic density is `16`, the Liouville density is `16 / (4π²)³`. -/
theorem liouvilleDensity_genusTwoChart {x : EuclideanSpace ℝ (Fin 6)}
    (hx : x ∈ genusTwoChartDomain) (τ : Fin (6 * 2 - 6) → cocycles (genusTwoChart x))
    (hτ : ∀ i, (τ i : GenusTwoGroup → Matrix (Fin 2) (Fin 2) ℂ) =
      tangentCocycle genusTwoChart x i) :
    liouvilleDensity isStandardGenerators_genusTwo (genusTwoChart x) τ =
      16 / (4 * Real.pi ^ 2) ^ 3 := by
  unfold liouvilleDensity
  rw [symplecticDensity_eq_familyDensity isStandardGenerators_genusTwo genusTwoChart x τ hτ,
    familyDensity_genusTwoChart hx]

/-! ### Existence and uniqueness -/

section Measure

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

/-- Existence: a group with standard generators of genus `g` has a Liouville measure. -/
theorem exists_isLiouvilleMeasure {a b : Fin g → Γ} (hab : IsStandardGenerators a b) :
    ∃ μ : Measure (RepSpace Γ), IsLiouvilleMeasure g μ :=
  hab.exists_isLiouvilleMeasure

/-- Uniqueness: two Liouville measures of genus `g` on the representation space of a group are
equal. -/
theorem isLiouvilleMeasure_unique {μ₁ μ₂ : Measure (RepSpace Γ)}
    (h₁ : IsLiouvilleMeasure g μ₁) (h₂ : IsLiouvilleMeasure g μ₂) : μ₁ = μ₂ :=
  h₁.eq h₂

/-- The choice in `liouvilleMeasure` is harmless: on a group with standard generators of genus
`g` the measure `liouvilleMeasure g Γ` is a Liouville measure, and it is the only one. -/
theorem isLiouvilleMeasure_iff_eq {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (μ : Measure (RepSpace Γ)) : IsLiouvilleMeasure g μ ↔ μ = liouvilleMeasure g Γ :=
  hab.isLiouvilleMeasure_iff_eq μ

omit [BorelSpace (RepSpace Γ)] in
/-- The condition does not depend on the system of standard generators: with one system `a`,
`b` in hand, a measure is a Liouville measure as soon as the classes of reducible representations
have measure zero and the measure has the density of the volume, formed with `a`, `b`, in every
smooth injective parametrisation of classes of irreducible representations. -/
theorem isLiouvilleMeasure_of_isStandardGenerators {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (μ : Measure (RepSpace Γ))
    (h0 : μ (irreducibleLocus Γ)ᶜ = 0)
    (h : ∀ (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
      (ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x)),
      IsOpen V →
      (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
      (∀ x ∈ V, IsIrreducible (ρ x)) →
      Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
      (∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i) →
      ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
        μ {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
          ∫⁻ x in W, ENNReal.ofReal (liouvilleDensity hab (ρ x) (τ x))) :
    IsLiouvilleMeasure g μ := by
  refine (hab.isLiouvilleMeasure_iff μ).2 ⟨h0, ?_⟩
  rw [hasFamilyDensity_iff_symplecticDensity hab]
  intro V ρ τ hV hρ hirr hinj hτ W hWV hW
  rw [h V ρ τ hV hρ hirr hinj hτ W hWV hW]
  simp only [liouvilleDensity_eq_mul]

/-- Example: the surface group of every genus `g`, presented by `2g` generators and the product
of their commutators, carries its Liouville measure. -/
theorem isLiouvilleMeasure_liouvilleMeasure_surfaceGroup (g : ℕ)
    [MeasurableSpace (RepSpace (SurfaceGroup g))] [BorelSpace (RepSpace (SurfaceGroup g))] :
    IsLiouvilleMeasure g (liouvilleMeasure g (SurfaceGroup g)) :=
  isStandardGenerators_surface.isLiouvilleMeasure_liouvilleMeasure

/-! ### Values -/

/-- The volume in coordinates: the Liouville measure of the set of classes parametrised
injectively by a smooth family `ρ` of irreducible representations on an open subset `V` of
`ℝ^(6g-6)`, with parameter in a measurable subset `W` of `V`, is the integral over `W` of
`√|det (ω_B (τᵢ, τⱼ))| / (4π²)^(3g-3)`, where `τᵢ = (∂ρ/∂xᵢ) ρ⁻¹` are the tangents of the family
and `ω_B` is the form of Goldman written with standard generators `a`, `b`. -/
theorem liouvilleMeasure_family {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V) (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {W : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    liouvilleMeasure g Γ {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
      ∫⁻ x in W, ENNReal.ofReal
        (Real.sqrt |Matrix.det (Matrix.of fun i j : Fin (6 * g - 6) =>
          goldmanForm a b (ρ x) (tangentCocycle ρ x i) (tangentCocycle ρ x j))| /
            (4 * Real.pi ^ 2) ^ (3 * g - 3)) :=
  hab.liouvilleMeasure_family hV hρ hirr hinj hWV hW

/-- In Darboux coordinates of `ω = ω_B / (4π²)` the Liouville volume is the coordinate volume:
when, at every parameter of `V`, the matrix of the pairings `ω (τᵢ, τⱼ)` of the tangents `τᵢ` of
a smooth injective family of irreducible representations is a diagonal of blocks with rows
`(0, 1)` and `(-1, 0)` after a pairing `e` of the parameters, the Liouville measure of the set
of classes with parameter in a measurable subset `W` of `V` is the volume of `W`. -/
theorem liouvilleMeasure_of_darboux {m : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x))
    (hV : IsOpen V) (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    (hτ : ∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i)
    (e : Fin 2 × Fin m ≃ Fin (6 * g - 6))
    (h : ∀ x ∈ V, ∀ i j : Fin 2 × Fin m,
      goldmanPairing hab (ρ x) (τ x (e i)) (τ x (e j)) / (4 * Real.pi ^ 2) =
        if i.2 = j.2 then (!![0, 1; -1, 0] : Matrix (Fin 2) (Fin 2) ℝ) i.1 j.1 else 0)
    {W : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hWV : W ⊆ V) (hW : MeasurableSet W) :
    liouvilleMeasure g Γ {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} = volume W := by
  rw [hab.isLiouvilleMeasure_liouvilleMeasure.2.2 a b hab V ρ τ hV hρ hirr hinj hτ W hWV hW,
    setLIntegral_congr_fun hW (g := fun _ => 1) fun x hx => by
      rw [liouvilleDensity_of_darboux hab (ρ x) (τ x) e (h x (hWV hx)), ENNReal.ofReal_one]]
  simp

/-- The measure does not depend on the parametrisation: two smooth injective families of
irreducible representations that parametrise the same set of classes have the same integral of
their densities. -/
theorem lintegral_familyDensity_eq_of_image_eq {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) {V V' : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ ρ' : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V) (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    (hV' : IsOpen V')
    (hρ' : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ' x γ).1 p q) V')
    (hirr' : ∀ x ∈ V', IsIrreducible (ρ' x))
    (hinj' : Set.InjOn (fun x => RepSpace.mk (ρ' x)) V')
    {W W' : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))} (hWV : W ⊆ V) (hW : MeasurableSet W)
    (hWV' : W' ⊆ V') (hW' : MeasurableSet W')
    (himage : {c : RepSpace Γ | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
      {c | ∃ x ∈ W', c = RepSpace.mk (ρ' x)}) :
    ∫⁻ x in W, ENNReal.ofReal (familyDensity a b ρ x) =
      ∫⁻ x in W', ENNReal.ofReal (familyDensity a b ρ' x) := by
  obtain ⟨μ, -, h⟩ := hab.exists_hasFamilyDensity (1 : ℝ)
  have h1 := h V ρ hV hρ hirr hinj W hWV hW
  have h2 := h V' ρ' hV' hρ' hirr' hinj' W' hWV' hW'
  simp only [one_mul] at h1 h2
  rw [← h1, ← h2, himage]

/-- The classes of reducible representations have measure zero. -/
theorem liouvilleMeasure_compl_irreducibleLocus :
    liouvilleMeasure g Γ (irreducibleLocus Γ)ᶜ = 0 :=
  SU2Rep.liouvilleMeasure_compl_irreducibleLocus g Γ

/-- The class of the trivial representation has measure zero. -/
theorem liouvilleMeasure_singleton_mk_one :
    liouvilleMeasure g Γ {RepSpace.mk (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ)} = 0 := by
  refine measure_mono_null ?_ (SU2Rep.liouvilleMeasure_compl_irreducibleLocus g Γ)
  rintro x rfl ⟨ρ, hρ, hirr⟩
  obtain ⟨k, hk⟩ := Quotient.exact hρ
  obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).mp hirr
  have h1 : ∀ γ : Γ, ρ γ = 1 := by
    intro γ
    have h2 : k * ρ γ * k⁻¹ = (1 : Γ →* specialUnitaryGroup (Fin 2) ℂ) γ := by
      rw [← hk]
      rfl
    have h3 : ρ γ = k⁻¹ * (k * ρ γ * k⁻¹) * k := by group
    rw [h3, h2]
    simp
  exact hne (by rw [h1 γ, h1 δ])

/-- In genus at least two the Liouville measure has no atoms on parametrised classes: the class
of `ρ x`, for a parameter `x` of a smooth injective family of irreducible representations, has
measure zero. -/
theorem liouvilleMeasure_singleton_mk (hg : 2 ≤ g) {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) {V : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))}
    {ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ}
    (hV : IsOpen V) (hρ : ∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V)
    (hirr : ∀ x ∈ V, IsIrreducible (ρ x)) (hinj : Set.InjOn (fun x => RepSpace.mk (ρ x)) V)
    {x : EuclideanSpace ℝ (Fin (6 * g - 6))} (hx : x ∈ V) :
    liouvilleMeasure g Γ {RepSpace.mk (ρ x)} = 0 := by
  have : Nonempty (Fin (6 * g - 6)) := ⟨⟨0, by omega⟩⟩
  have h1 := hab.liouvilleMeasure_family hV hρ hirr hinj (Set.singleton_subset_iff.mpr hx)
    (MeasurableSet.singleton x)
  have e : {c : RepSpace Γ | ∃ y ∈ ({x} : Set (EuclideanSpace ℝ (Fin (6 * g - 6)))),
      c = RepSpace.mk (ρ y)} = {RepSpace.mk (ρ x)} := by
    ext c
    simp
  rw [e] at h1
  rw [h1]
  exact setLIntegral_measure_zero _ _ (measure_singleton x)

end Measure

/-! ### Genus two -/

section GenusTwo

variable [MeasurableSpace (RepSpace GenusTwoGroup)] [BorelSpace (RepSpace GenusTwoGroup)]

/-- A value in genus two: the Liouville measure of the surface group of genus two gives the set
of the classes of the explicit chart with parameter in a measurable subset `W` of its domain the
measure `16 / (4π²)³` times the volume of `W`. -/
theorem liouvilleMeasure_genusTwoChart {W : Set (EuclideanSpace ℝ (Fin 6))}
    (hW : W ⊆ genusTwoChartDomain) (hm : MeasurableSet W) :
    liouvilleMeasure 2 GenusTwoGroup {c | ∃ x ∈ W, c = RepSpace.mk (genusTwoChart x)} =
      ENNReal.ofReal (16 / (4 * Real.pi ^ 2) ^ 3) * volume W :=
  SU2Rep.liouvilleMeasure_genusTwoChart hW hm

/-- The symplectic volume of genus two is positive: the total mass of the Liouville measure of
the surface group of genus two is not zero. -/
theorem liouvilleMeasure_genusTwo_univ_pos : 0 < liouvilleMeasure 2 GenusTwoGroup Set.univ :=
  SU2Rep.liouvilleMeasure_genusTwo_univ_pos

/-- The zero measure is not a Liouville measure of the surface group of genus two. -/
theorem not_isLiouvilleMeasure_zero_genusTwo :
    ¬ IsLiouvilleMeasure 2 (0 : Measure (RepSpace GenusTwoGroup)) := by
  intro h
  have h1 := SU2Rep.liouvilleMeasure_genusTwo_univ_pos
  rw [← h.eq_liouvilleMeasure] at h1
  simp at h1

/-- The normalisation is fixed: if `μ` and a multiple `c • μ` are both Liouville measures of the
surface group of genus two, then `c = 1`. -/
theorem eq_one_of_isLiouvilleMeasure_smul {μ : Measure (RepSpace GenusTwoGroup)}
    (hμ : IsLiouvilleMeasure 2 μ) {c : ENNReal} (hc : IsLiouvilleMeasure 2 (c • μ)) : c = 1 := by
  obtain ⟨x, r, -, hsub, hpos, hfin⟩ := exists_ball_subset_genusTwoChartDomain
  have h1 := SU2Rep.liouvilleMeasure_genusTwoChart hsub Metric.isOpen_ball.measurableSet
  have h2 := h1
  rw [← hμ.eq_liouvilleMeasure] at h1
  rw [← hc.eq_liouvilleMeasure, Measure.smul_apply, h1, smul_eq_mul] at h2
  have hk : ENNReal.ofReal (16 / (4 * Real.pi ^ 2) ^ 3) ≠ 0 := by
    simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]
    positivity
  exact (ENNReal.mul_eq_right (mul_ne_zero hk hpos.ne')
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne)).1 h2

/-- The genus matters: the surface group of genus two is not commutative, so it has no standard
generators of genus one, no measure is a Liouville measure of genus one on its representation
space, and the value of `liouvilleMeasure` is the zero measure. -/
theorem liouvilleMeasure_one_genusTwo :
    (∀ μ : Measure (RepSpace GenusTwoGroup), ¬ IsLiouvilleMeasure 1 μ) ∧
      liouvilleMeasure 1 GenusTwoGroup = 0 := by
  have hno : ∀ a b : Fin 1 → GenusTwoGroup, ¬ IsStandardGenerators a b := by
    intro a b hab
    obtain ⟨x, hx⟩ := genusTwoChartDomain_nonempty
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute (genusTwoChart x)).mp
      (isIrreducible_genusTwoChart hx)
    exact hne (by rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one le_rfl])
  exact ⟨fun μ ⟨⟨a, b, hab⟩, _⟩ => hno a b hab, liouvilleMeasure_eq_zero hno⟩

/-- In genus two the condition has exactly one solution and it is not the zero measure: a
measure on the representation space of the surface group of genus two is a Liouville measure
exactly when it is `liouvilleMeasure 2 GenusTwoGroup`, and this measure is not zero. -/
theorem isLiouvilleMeasure_genusTwo_iff (μ : Measure (RepSpace GenusTwoGroup)) :
    IsLiouvilleMeasure 2 μ ↔ μ = liouvilleMeasure 2 GenusTwoGroup ∧ μ ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.eq_liouvilleMeasure, ?_⟩
    rintro rfl
    exact not_isLiouvilleMeasure_zero_genusTwo h
  · rintro ⟨rfl, -⟩
    exact isStandardGenerators_genusTwo.isLiouvilleMeasure_liouvilleMeasure

end GenusTwo

/-! ### Defaults: genus at most one and groups without standard generators -/

section Defaults

variable [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]

omit [BorelSpace (RepSpace Γ)] in
/-- In genus at most one a group with standard generators is commutative and has no irreducible
class: a measure is a Liouville measure exactly when the group has standard generators and the
measure is zero. -/
theorem isLiouvilleMeasure_iff_of_le_one (hg : g ≤ 1) (μ : Measure (RepSpace Γ)) :
    IsLiouvilleMeasure g μ ↔ (∃ a b : Fin g → Γ, IsStandardGenerators a b) ∧ μ = 0 := by
  have hempty : ∀ {a b : Fin g → Γ}, IsStandardGenerators a b → irreducibleLocus Γ = ∅ := by
    intro a b hab
    refine Set.eq_empty_of_forall_notMem ?_
    rintro x ⟨ρ, -, hρ⟩
    obtain ⟨γ, δ, hne⟩ := (forall_invariant_iff_exists_not_commute ρ).mp hρ
    exact hne (by rw [← map_mul, ← map_mul, hab.mul_comm_of_le_one hg])
  constructor
  · rintro ⟨⟨a, b, hab⟩, h0, -⟩
    refine ⟨⟨a, b, hab⟩, ?_⟩
    rw [hempty hab, Set.compl_empty] at h0
    exact Measure.measure_univ_eq_zero.1 h0
  · rintro ⟨⟨a, b, hab⟩, rfl⟩
    refine ⟨⟨a, b, hab⟩, rfl, fun a' b' hab' V ρ τ _ _ hirr _ _ W hWV _ => ?_⟩
    rcases W.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    · exfalso
      have hmem : RepSpace.mk (ρ x) ∈ irreducibleLocus Γ := ⟨ρ x, rfl, hirr x (hWV hx)⟩
      rw [hempty hab] at hmem
      exact hmem

/-- In genus at most one the Liouville measure is the zero measure, for every group. -/
theorem liouvilleMeasure_of_le_one (hg : g ≤ 1) : liouvilleMeasure g Γ = 0 := by
  by_cases h : ∃ a b : Fin g → Γ, IsStandardGenerators a b
  · obtain ⟨a, b, hab⟩ := h
    exact (((isLiouvilleMeasure_iff_of_le_one hg _).1
      hab.isLiouvilleMeasure_liouvilleMeasure).2)
  · exact liouvilleMeasure_eq_zero fun a b hab => h ⟨a, b, hab⟩

end Defaults

/-- The torus: the zero measure is the Liouville measure of genus one of the torus group
`ℤ × ℤ`, which has no irreducible class. -/
theorem isLiouvilleMeasure_zero_torus [MeasurableSpace (RepSpace (Multiplicative (ℤ × ℤ)))]
    [BorelSpace (RepSpace (Multiplicative (ℤ × ℤ)))] :
    IsLiouvilleMeasure 1 (0 : Measure (RepSpace (Multiplicative (ℤ × ℤ)))) :=
  (isLiouvilleMeasure_iff_of_le_one le_rfl _).2 ⟨⟨_, _, torus_presentation⟩, rfl⟩

/-- Something that has no Liouville measure, although it has generators with the surface
relation: in the group with one element the two families with value `1` generate the group and
their commutator is `1`, but the group is not the torus group, it has no standard generators of
genus one, no measure on its representation space is a Liouville measure of genus one, and the
value of `liouvilleMeasure` is the zero measure. -/
theorem not_isLiouvilleMeasure_one_punit
    [MeasurableSpace (RepSpace (Multiplicative PUnit.{1}))]
    [BorelSpace (RepSpace (Multiplicative PUnit.{1}))] :
    (∀ μ : Measure (RepSpace (Multiplicative PUnit.{1})), ¬ IsLiouvilleMeasure 1 μ) ∧
      liouvilleMeasure 1 (Multiplicative PUnit.{1}) = 0 := by
  have hno : ∀ a b : Fin 1 → Multiplicative PUnit.{1}, ¬ IsStandardGenerators a b := by
    intro a b h
    have hmem : FreeGroup.of (Sum.inl 0 : Fin 1 ⊕ Fin 1) ∈
        (FreeGroup.lift (Sum.elim a b)).ker := Subsingleton.elim _ _
    rw [h.2] at hmem
    have hle : Subgroup.normalClosure
        {commutatorProd (fun j : Fin 1 => FreeGroup.of (Sum.inl j : Fin 1 ⊕ Fin 1))
          (fun j : Fin 1 => FreeGroup.of (Sum.inr j)) 1} ≤
        (FreeGroup.lift (Sum.elim (fun _ : Fin 1 => Multiplicative.ofAdd ((1, 0) : ℤ × ℤ))
          (fun _ : Fin 1 => Multiplicative.ofAdd ((0, 1) : ℤ × ℤ)))).ker :=
      torus_presentation.2.ge
    have h1 := hle hmem
    rw [MonoidHom.mem_ker, FreeGroup.lift_apply_of] at h1
    exact absurd (congrArg (fun γ => (Multiplicative.toAdd γ).1) h1) (by simp)
  exact ⟨fun μ ⟨⟨a, b, hab⟩, _⟩ => hno a b hab, liouvilleMeasure_eq_zero hno⟩

/-! ### The older relation on measures on the irreducible locus -/

/-- The relation `IsSymplecticVolume`, on Borel measures on the irreducible locus and for the
pairing of Goldman without normalisation, has exactly one solution on a group with standard
generators: `(4π²)^(3g-3)` times the restriction of the Liouville measure to the irreducible
locus. -/
theorem isSymplecticVolume_iff_eq_comap [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)]
    {a b : Fin g → Γ} (hab : IsStandardGenerators a b) (ν : Measure (irreducibleLocus Γ)) :
    IsSymplecticVolume g ν ↔
      ν = ENNReal.ofReal ((4 * Real.pi ^ 2) ^ (3 * g - 3)) •
        (liouvilleMeasure g Γ).comap (Subtype.val : irreducibleLocus Γ → RepSpace Γ) :=
  hab.isSymplecticVolume_iff_eq_comap ν

end SU2Rep.LiouvilleMeasureSanity

namespace ComplementaryLemmas.LiouvilleMeasureTests

open CharacterVariety (HomConj)
open Goldman LieGroup MeasureTheory SU2Rep
open scoped ContDiff Manifold Matrix.Norms.L2Operator

/-- **Automorphisms keep the Liouville measure.**  An automorphism `α` of a group with standard
generators acts on the classes of representations by the homeomorphism `[ρ] ↦ [ρ ∘ α]`, and the
image of a set has the measure of the set.  So the mapping class group of the surface preserves the
measure. -/
theorem exists_homeomorph_liouvilleMeasure_image {Γ : Type*} [Group Γ] {g : ℕ}
    [MeasurableSpace (RepSpace Γ)] [BorelSpace (RepSpace Γ)] {a b : Fin g → Γ}
    (hab : IsStandardGenerators a b) (α : MulAut Γ) :
    ∃ Φ : RepSpace Γ ≃ₜ RepSpace Γ,
      (∀ ρ, Φ (RepSpace.mk ρ) = RepSpace.mk (ρ.comp α.toMonoidHom)) ∧
        ∀ A, liouvilleMeasure g Γ (Φ '' A) = liouvilleMeasure g Γ A := by
  obtain ⟨Φ, hΦ⟩ := exists_homeomorph_comp α
  exact ⟨Φ, hΦ, hab.measure_image_comp_liouvilleMeasure α hΦ⟩

section Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] (oS : Manifold.Orientation (𝓡 2) S) {x : S} {g : ℕ}
  (hS : Surface.IsOfType S g 0 0) (hg : 1 ≤ g) {E : Type} [NormedAddCommGroup E]
  [NormedSpace ℝ E] [FiniteDimensional ℝ E] {G : Type} [TopologicalSpace G] [ChartedSpace E G]
  [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] (ψ : G ≃ₜ* Matrix.specialUnitaryGroup (Fin 2) ℂ)
  {B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)}
  (hB : ∀ X Y : E, B X Y = -((repDeriv (Checks.SU2Measure.matrixHom ψ) X *
    repDeriv (Checks.SU2Measure.matrixHom ψ) Y).trace).re / (4 * Real.pi ^ 2))
  {c : (FundamentalGroup S x)ᵐᵒᵖ × (FundamentalGroup S x)ᵐᵒᵖ →₀ ℤ}
  (hc : IsFundamentalGroupCycle oS x c)
  [MeasurableSpace (RepSpace (FundamentalGroup S x)ᵐᵒᵖ)]
  [BorelSpace (RepSpace (FundamentalGroup S x)ᵐᵒᵖ)]

include hS hg hB hc

/-- **The Liouville measure of a Lie group.**  `Goldman.IsLiouvilleMeasure` is for any Lie group `G`
and any invariant form.  For the fundamental group of a closed oriented surface of genus `g ≥ 1`,
for a group `G` with an isomorphism `ψ` to `SU(2)` and for the form `-Re tr (X Y) / (4π²)` it holds
exactly of the measure that `ψ` carries to `liouvilleMeasure`. -/
theorem isLiouvilleMeasure_iff_map_eq_liouvilleMeasure
    (ν : letI := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
      @Measure (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) (borel _)) :
    letI := homConjTopology (FundamentalGroup S x)ᵐᵒᵖ G
    letI : MeasurableSpace (HomConj (FundamentalGroup S x)ᵐᵒᵖ G) := borel _
    Goldman.IsLiouvilleMeasure 𝓘(ℝ, E) B c (centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) ν ↔
      Measure.map (Checks.SU2Measure.classHomeomorph (FundamentalGroup S x)ᵐᵒᵖ ψ) ν =
        liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ :=
  Checks.SU2Measure.isLiouvilleMeasure_iff_map_eq oS hS ψ hg hB hc ν

/-- **The Liouville measure of a symplectic manifold.**  Let the manifold `M` be the smooth quotient
`p` of the irreducible representations by conjugation, and let its form `σ` have the value
`ω_B / (4π²)` on the velocities of families of representations.  Then the volume `σ ^ m / m!` of
`M`, a `Manifold.LiouvilleMeasure`, is `liouvilleMeasure` on the classes. -/
theorem map_volume_eq_liouvilleMeasure {m : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanSpace ℝ (Fin (2 * m))) M] [IsManifold (𝓡 (2 * m)) ∞ M]
    [MeasurableSpace M] [BorelSpace M] {p : centralLocus (FundamentalGroup S x)ᵐᵒᵖ G → M}
    (hp : IsSmoothQuotient 𝓘(ℝ, E) (𝓡 (2 * m)) (centralLocus (FundamentalGroup S x)ᵐᵒᵖ G) p)
    {σ : ∀ x : M, TangentSpace (𝓡 (2 * m)) x [⋀^Fin 2]→L[ℝ] ℝ}
    (hσ : ∀ (ρ : EuclideanSpace ℝ (Fin (2 * m)) → centralLocus (FundamentalGroup S x)ᵐᵒᵖ G)
      (y : EuclideanSpace ℝ (Fin (2 * m))),
      (∀ γ, ContMDiffAt (𝓡 (2 * m)) 𝓘(ℝ, E) ∞ (fun z => (ρ z).1 γ) y) →
        ∀ v w : EuclideanSpace ℝ (Fin (2 * m)),
        σ (p (ρ y)) ![mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y v,
          mfderiv (𝓡 (2 * m)) (𝓡 (2 * m)) (fun z => p (ρ z)) y w] =
          cupPairing 𝓘(ℝ, E) B (ρ y).1 c (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • v)).1)
            (velocity 𝓘(ℝ, E) fun t : ℝ => (ρ (y + t • w)).1))
    {Ω : ∀ x : M, TangentSpace (𝓡 (2 * m)) x →L[ℝ] TangentSpace (𝓡 (2 * m)) x →L[ℝ] ℝ}
    (hΩ : ∀ x v w, Ω x v w = σ x ![v, w]) (vol : Manifold.LiouvilleMeasure (𝓡 (2 * m)) Ω)
    {r : M → RepSpace (FundamentalGroup S x)ᵐᵒᵖ} (hr : ∀ φ, r (p φ) =
      RepSpace.mk ((ψ : G →* Matrix.specialUnitaryGroup (Fin 2) ℂ).comp φ.1)) :
    Measure.map r vol.μ = liouvilleMeasure g (FundamentalGroup S x)ᵐᵒᵖ :=
  Checks.ManifoldLiouville.map_eq_su2 oS hS ψ hg hB hc hp hσ hΩ vol hr

end Surface

end ComplementaryLemmas.LiouvilleMeasureTests
