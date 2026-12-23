import Canon.AlgebraicGeometry.Perverse.EtaleHomotopyType
import Canon.AlgebraicGeometry.Perverse.EtaleHomotopyType.Sanity

universe u

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme

noncomputable section

namespace RT.Witnesses.AlgebraicGeometry.Perverse.EtaleHomotopyType

/-- `n` disjoint copies of the point `Spec K` over an algebraically closed field `K`. -/
abbrev points (K : Type u) [Field K] (n : ℕ) : Scheme.{u} :=
  ∐ fun _ : ULift.{u} (Fin n) => Spec (.of K)

/-- The structure morphism `∐ Spec K → Spec K`. -/
abbrev pointsHom (K : Type u) [Field K] (n : ℕ) : points K n ⟶ Spec (.of K) :=
  Sigma.desc fun _ => 𝟙 _

/-- `∐ Spec K → Spec K` is locally of finite type (Zariski-local at the source). -/
instance locallyOfFiniteType_pointsHom (K : Type u) [Field K] (n : ℕ) :
    LocallyOfFiniteType (pointsHom K n) :=
  have := @HasRingHomProperty.instIsZariskiLocalAtSource @LocallyOfFiniteType.{u}
    RingHom.FiniteType _
  IsZariskiLocalAtSource.sigmaDesc fun _ => inferInstance

/-- Every surjective étale `φ : U → ∐ Spec K` over an algebraically closed `K` has a
section: on each component, a section of the base change `U ×_{∐ Spec K} Spec K → Spec K`. -/
theorem exists_section_points (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ) {U : Scheme.{u}}
    (φ : U ⟶ points K n) [Etale φ] [Surjective φ] : ∃ s : points K n ⟶ U, s ≫ φ = 𝟙 _ := by
  have h (i : ULift.{u} (Fin n)) : ∃ t : Spec (.of K) ⟶ U,
      t ≫ φ = Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (.of K)) i := by
    let ι := Sigma.ι (fun _ : ULift.{u} (Fin n) => Spec (.of K)) i
    obtain ⟨s, hs⟩ := EtaleCoverSystem.exists_section_of_surjective K (pullback.snd φ ι)
    refine ⟨s ≫ pullback.fst φ ι, ?_⟩
    rw [Category.assoc, pullback.condition, ← Category.assoc, hs, Category.id_comp]
  choose t ht using h
  refine ⟨Sigma.desc t, Sigma.hom_ext _ _ fun i => ?_⟩
  rw [Sigma.ι_desc_assoc, ht, Category.comp_id]

/-- The constant cover system `𝟙 : ∐ Spec K → ∐ Spec K` of `n` points over an
algebraically closed field `K`, cofinal since every surjective étale cover has a section. -/
def pointsCoverSystem (K : Type u) [Field K] [IsAlgClosed K] (n : ℕ) :
    letI := LocallyOfFiniteType.isLocallyNoetherian (pointsHom K n)
    EtaleCoverSystem (points K n) :=
  letI := LocallyOfFiniteType.isLocallyNoetherian (pointsHom K n)
  { diagram := (Functor.const _).obj (Over.mk (𝟙 _))
    etale := fun _ => inferInstanceAs (Etale (𝟙 _))
    surjective := fun _ => inferInstanceAs (Surjective (𝟙 _))
    cofinal := fun φ _ _ => by
      obtain ⟨s, hs⟩ := exists_section_points K n φ
      exact ⟨op 0, s, hs⟩ }

/-- The base change `Spec ℂ ⨿ Spec ℂ = (Spec ℚ̄ ⨿ Spec ℚ̄) ×_{Spec ℚ̄} Spec ℂ` of the
two-point variety over the algebraic numbers. -/
abbrev twoPointsComplex : Scheme.{0} :=
  pullback (pointsHom algebraicNumbers 2)
    (Spec.map (CommRingCat.ofHom algebraicNumbers.subtype))

/-- Model (zero-dimensional, not a point): Deligne's countable model (La conjecture de Weil II,
(5.2.2)) of the two-point variety `X = Spec ℂ ⨿ Spec ℂ` over `ℂ`, taken as the base change
`X₁ ×_{ℚ̄} ℂ`: `k₁ = ℚ̄` (countable, algebraically closed), `X₁ = Spec ℚ̄ ⨿ Spec ℚ̄`, and the
constant cover system `𝟙 : X₁ → X₁`, cofinal because every surjective étale cover of `X₁` has a
section. Its `X̂(X)` is the discrete two-point simplicial set. -/
def countableModelTwoPoints :
    CountableModel twoPointsComplex
      (pullback.snd (pointsHom algebraicNumbers 2)
        (Spec.map (CommRingCat.ofHom algebraicNumbers.subtype))) where
  k₁ := algebraicNumbers
  countable := countable_algebraicNumbers
  isAlgClosed := isAlgClosed_algebraicNumbers
  X₁ := points algebraicNumbers 2
  f₁ := pointsHom algebraicNumbers 2
  locallyOfFiniteType := inferInstance
  iso := Iso.refl _
  iso_hom_snd := Category.id_comp _
  covers := pointsCoverSystem algebraicNumbers 2

end RT.Witnesses.AlgebraicGeometry.Perverse.EtaleHomotopyType
