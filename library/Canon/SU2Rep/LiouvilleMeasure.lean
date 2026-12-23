/-
The Liouville measure on the space of classes of representations of a surface group.
-/
import Canon.SU2Rep.SymplecticVolume
import Canon.Lemmas.SU2Rep.Liouville

/-!
# The Liouville measure on the representation space of a surface group

Let `Γ` be the fundamental group of a closed oriented surface of genus `g`.  The classes of
irreducible representations of `Γ` in `SU(2)` form a manifold of dimension `6g - 6`, and the form
of Atiyah, Bott and Goldman, `ω ([a], [b]) = -(1 / (4π²)) ∫ tr (a ∧ b)` on classes of
`su(2)`-valued 1-forms, is a symplectic form on it.  On crossed homomorphisms `ω` is the pairing
of Goldman for the invariant form `B (X, Y) = -Re tr (X Y)`, divided by `4π²`.  The Liouville
measure is the measure of the volume form `ω^(3g-3) / (3g-3)!`, extended by zero to the classes
of reducible representations.

## Main definitions

* `SU2Rep.liouvilleDensity hab ρ τ`: the density of the volume form on a family of tangent
  vectors.
* `SU2Rep.IsLiouvilleMeasure g μ`: the measure `μ` on the representation space vanishes off the
  irreducible locus and is the Liouville volume in every smooth parametrisation.
* `SU2Rep.liouvilleMeasure g Γ`: the Liouville measure, a Borel measure on the representation
  space of `Γ`.

## Main statements

* `SU2Rep.existsUnique_isLiouvilleMeasure`: a group with standard generators of genus `g` has
  exactly one Liouville measure of genus `g`.
-/

open Matrix
open scoped ContDiff

namespace SU2Rep

variable {Γ : Type*} [Group Γ]

/-- The density of the Liouville volume of the symplectic form `ω` of Atiyah, Bott and Goldman on
a family `τ` of `6g - 6` crossed homomorphisms at `ρ`, where `Γ` has the standard generators `a`,
`b` of genus `g`.  The form is `ω = ω_B / (4π²)`, with `ω_B` the pairing of Goldman for the
invariant form `B (X, Y) = -Re tr (X Y)`.  In coordinates whose tangent vectors are the `τ i`,
the volume form `ω^(3g-3) / (3g-3)!` is the Pfaffian of the matrix `(ω (τ i, τ j))` times the
coordinate volume, and the absolute value of the Pfaffian is
`√|det (ω (τ i, τ j))| = √|det (ω_B (τ i, τ j))| / (4π²)^(3g-3)`. -/
noncomputable def liouvilleDensity {g : ℕ} {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
    (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin (6 * g - 6) → cocycles ρ) : ℝ :=
  symplecticDensity hab ρ τ / (4 * Real.pi ^ 2) ^ (3 * g - 3)

/-- The measure `μ` on the representation space of `Γ` is a *Liouville measure* of genus `g`:
the group `Γ` has standard generators of genus `g`, the classes of reducible representations have
measure zero, and on the classes of irreducible representations `μ` is the volume
`ω^(3g-3) / (3g-3)!` of the symplectic form `ω` of Atiyah, Bott and Goldman in every smooth
parametrisation by `6g - 6` real parameters.

That is, for all standard generators `a`, `b`: whenever an open subset `V` of `ℝ^(6g-6)`
parametrises classes of irreducible representations injectively through a family `ρ` of
representations whose matrix entries depend smoothly on the parameter, and `τ x i` is the crossed
homomorphism `(∂ρ/∂xᵢ) ρ⁻¹` at `x`, the tangent of the family, for `x` in `V`, the measure of
the set of classes with parameter in a measurable subset `W` of `V` is the integral over `W` of
the density `√|det (ω (τᵢ, τⱼ))|` of the volume of `ω` in the coordinates of `ρ`. -/
def IsLiouvilleMeasure (g : ℕ) [MeasurableSpace (RepSpace Γ)]
    (μ : MeasureTheory.Measure (RepSpace Γ)) : Prop :=
  (∃ a b : Fin g → Γ, IsStandardGenerators a b) ∧ μ (irreducibleLocus Γ)ᶜ = 0 ∧
    ∀ (a b : Fin g → Γ) (hab : IsStandardGenerators a b)
      (V : Set (EuclideanSpace ℝ (Fin (6 * g - 6))))
      (ρ : EuclideanSpace ℝ (Fin (6 * g - 6)) → Γ →* specialUnitaryGroup (Fin 2) ℂ)
      (τ : (x : EuclideanSpace ℝ (Fin (6 * g - 6))) → Fin (6 * g - 6) → cocycles (ρ x)),
      IsOpen V →
      (∀ (γ : Γ) (p q : Fin 2), ContDiffOn ℝ ∞ (fun x => (ρ x γ).1 p q) V) →
      (∀ x ∈ V, IsIrreducible (ρ x)) →
      Set.InjOn (fun x => RepSpace.mk (ρ x)) V →
      (∀ x ∈ V, ∀ i, (τ x i : Γ → Matrix (Fin 2) (Fin 2) ℂ) = tangentCocycle ρ x i) →
      ∀ W : Set (EuclideanSpace ℝ (Fin (6 * g - 6))), W ⊆ V → MeasurableSet W →
        μ {c | ∃ x ∈ W, c = RepSpace.mk (ρ x)} =
          ∫⁻ x in W, ENNReal.ofReal (liouvilleDensity hab (ρ x) (τ x))

/-- **Existence and uniqueness of the Liouville measure.**  On the representation space of a group
with standard generators of genus `g` there is exactly one Liouville measure of genus `g`. -/
theorem existsUnique_isLiouvilleMeasure {g : ℕ} [MeasurableSpace (RepSpace Γ)]
    [BorelSpace (RepSpace Γ)] (h : ∃ a b : Fin g → Γ, IsStandardGenerators a b) :
    ∃! μ : MeasureTheory.Measure (RepSpace Γ), IsLiouvilleMeasure g μ := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨κ, hκ⟩ : ∃ κ : ℝ, ∀ {a b : Fin g → Γ} (hab : IsStandardGenerators a b)
      (ρ : Γ →* specialUnitaryGroup (Fin 2) ℂ) (τ : Fin (6 * g - 6) → cocycles ρ),
      liouvilleDensity hab ρ τ = κ * symplecticDensity hab ρ τ :=
    ⟨_, fun _ _ _ => div_eq_inv_mul _ _⟩
  have key : ∀ μ : MeasureTheory.Measure (RepSpace Γ), IsLiouvilleMeasure g μ ↔
      μ (irreducibleLocus Γ)ᶜ = 0 ∧ HasFamilyDensity κ a b (6 * g - 6) μ := by
    intro μ
    constructor
    · rintro ⟨-, h0, hμ⟩
      refine ⟨h0, (hasFamilyDensity_iff_symplecticDensity hab κ _ μ).2 ?_⟩
      intro V ρ τ hV hρ hirr hinj hτ W hWV hW
      rw [hμ a b hab V ρ τ hV hρ hirr hinj hτ W hWV hW]
      simp only [hκ]
    · rintro ⟨h0, hμ⟩
      refine ⟨⟨a, b, hab⟩, h0, fun a' b' hab' V ρ τ hV hρ hirr hinj hτ W hWV hW => ?_⟩
      rw [(hasFamilyDensity_iff_symplecticDensity hab' κ _ μ).1
        (hμ.of_isStandardGenerators hab hab') V ρ τ hV hρ hirr hinj hτ W hWV hW]
      simp only [hκ]
  obtain ⟨μ, h0, hμ⟩ := hab.exists_hasFamilyDensity (Γ := Γ) κ
  exact ⟨μ, (key μ).2 ⟨h0, hμ⟩, fun ν hν =>
    hab.eq_of_hasFamilyDensity ((key ν).1 hν).1 ((key ν).1 hν).2 h0 hμ⟩

/-- **The Liouville measure is well defined.**  There is a measure on the representation space
of `Γ` that is the only Liouville measure of genus `g` when `Γ` has standard generators of genus
`g`, and the zero measure when it has none. -/
theorem exists_liouvilleMeasure (g : ℕ) (Γ : Type*) [Group Γ] [MeasurableSpace (RepSpace Γ)]
    [BorelSpace (RepSpace Γ)] :
    ∃ μ : MeasureTheory.Measure (RepSpace Γ),
      ((∃ a b : Fin g → Γ, IsStandardGenerators a b) →
        IsLiouvilleMeasure g μ ∧ ∀ ν, IsLiouvilleMeasure g ν → ν = μ) ∧
      ((¬∃ a b : Fin g → Γ, IsStandardGenerators a b) → μ = 0) := by
  by_cases h : ∃ a b : Fin g → Γ, IsStandardGenerators a b
  · obtain ⟨μ, hμ, huniq⟩ := existsUnique_isLiouvilleMeasure h
    exact ⟨μ, fun _ => ⟨hμ, huniq⟩, fun h' => absurd h h'⟩
  · exact ⟨0, fun h' => absurd h' h, fun _ => rfl⟩

/-- The *Liouville measure* on the representation space of `Γ`, the fundamental group of a closed
oriented surface of genus `g`: the Borel measure on the space of classes of representations of
`Γ` in `SU(2)` for which the classes of reducible representations have measure zero and which,
on the manifold of classes of irreducible representations, of dimension `6g - 6`, is the measure
of the volume form `ω^(3g-3) / (3g-3)!` of the symplectic form `ω` of Atiyah, Bott and Goldman.
Its total mass is the symplectic volume `ν_g` of the space of classes.

It is the measure `μ` with `IsLiouvilleMeasure g μ`, which fixes the measure of every set of
classes parametrised smoothly and injectively by `6g - 6` real parameters: a group with standard
generators of genus `g` has exactly one such measure, and this is the value
(`exists_liouvilleMeasure`).  For a group without standard generators of genus `g` the value is
the zero measure.

See more: standard textbooks
Convention: ω ([a], [b]) = -(1/(4π²)) ∫ tr (a ∧ b), Goldman's pairing for B (X, Y) = -Re tr (X Y) over 4π²; a measure on all classes, zero off the irreducible ones; a group with standard generators of genus g has exactly one (exists_liouvilleMeasure); for other groups: zero. -/
noncomputable def liouvilleMeasure (g : ℕ) (Γ : Type*) [Group Γ] [MeasurableSpace (RepSpace Γ)]
    [BorelSpace (RepSpace Γ)] : MeasureTheory.Measure (RepSpace Γ) :=
  Classical.choose (exists_liouvilleMeasure g Γ)

end SU2Rep
