import Canon.RingTheory.Almost.Etale
import Canon.RingTheory.Perfectoid.Field
import Canon.RingTheory.Perfectoid.Tilt
import Canon.RingTheory.Valuation.AffinoidAlgebra
import Canon.Topology.Algebra.HuberRing
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.FieldTheory.PerfectClosure
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Perfectoid.FontaineTheta
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.Topology.Algebra.Algebra
import Mathlib.Topology.Algebra.Valued.NormedValued

universe u v w

open CategoryTheory

noncomputable section

variable (K : Type u) [NormedField K] (p : ℕ)

/-- A Banach `K`-algebra `R` is perfectoid if `R°` is open and bounded and `Φ : R°/ϖ → R°/ϖ` is
surjective (`x = yᵖ + ϖ c`, `y, c ∈ R°`) for some `ϖ ∈ K`, `0 < |ϖ| < 1`, `|p| ≤ |ϖ|`.
See more: Scholze, *Perfectoid spaces*, Definition 5.1 (i).
Catalogue: nt-def-perfectoid-algebra. -/
structure IsPerfectoidAlgebra [IsPerfectoidField K p] (R : Type v) [NormedCommRing R]
    [NormedAlgebra K R] [CompleteSpace R] [IsUltrametricDist R] : Prop where
  isOpen_powerBounded : IsOpen (powerBounded R)
  isBounded_powerBounded : TopologicalRing.IsBounded (powerBounded R)
  exists_frobenius_surjective : ∃ ϖ : K, ϖ ≠ 0 ∧ ‖ϖ‖ < 1 ∧ ‖(p : K)‖ ≤ ‖ϖ‖ ∧
    ∀ x ∈ powerBounded R, ∃ y ∈ powerBounded R, ∃ c ∈ powerBounded R,
      x = y ^ p + algebraMap K R ϖ * c

/-- The objects of the category `K-Perf`: perfectoid Banach `K`-algebras.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 22.
Catalogue: nt-not-categories-of-perfectoid-algebras. -/
structure PerfectoidAlgebraCat [IsPerfectoidField K p] where
  /-- The underlying Banach `K`-algebra. -/ carrier : Type v
  [normedCommRing : NormedCommRing carrier] [normedAlgebra : NormedAlgebra K carrier]
  [completeSpace : CompleteSpace carrier] [isUltrametricDist : IsUltrametricDist carrier]
  isPerfectoidAlgebra : IsPerfectoidAlgebra K p carrier

attribute [instance] PerfectoidAlgebraCat.normedCommRing PerfectoidAlgebraCat.normedAlgebra
  PerfectoidAlgebraCat.completeSpace PerfectoidAlgebraCat.isUltrametricDist

/-- `K-Perf` is a category whose morphisms are the continuous `K`-algebra maps.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 22.
Catalogue: nt-not-categories-of-perfectoid-algebras. -/
instance [IsPerfectoidField K p] : Category (PerfectoidAlgebraCat.{u, v} K p) where
  Hom R S := R.carrier →A[K] S.carrier
  id R := ContinuousAlgHom.id K R.carrier
  comp f g := g.comp f
  id_comp f := ContinuousAlgHom.comp_id f
  comp_id f := ContinuousAlgHom.id_comp f
  assoc f g h := (ContinuousAlgHom.comp_assoc h g f).symm

namespace Algebra

variable {V : Type u} [CommRing V] (𝔪 : Ideal V) (ϖ' : V)

/-- `Aᵃ` is a perfectoid `K°ᵃ`-algebra (`V = K°`, `𝔪 = K°°`): `A` is almost flat, `ϖ`-adically
complete, and `Φ : A/ϖ' → A/ϖ` is an almost isomorphism (kernel, cokernel killed by `𝔪`).
See more: Scholze, *Perfectoid spaces*, Definition 5.1 (ii).
Catalogue: nt-def-perfectoid-algebra-almost-integral-version. -/
structure IsPerfectoidAlmost (A : Type v) [CommRing A] [Algebra V A] : Prop where
  almostFlat : Module.AlmostFlat 𝔪 A
  isAdicComplete : IsAdicComplete (Ideal.span {algebraMap V A (ϖ' ^ p)}) A
  frobenius_surjective : ∀ x : A, ∀ ε ∈ 𝔪, ∃ y c : A, ε • x = y ^ p + algebraMap V A (ϖ' ^ p) * c
  frobenius_injective : ∀ y c : A, y ^ p = algebraMap V A (ϖ' ^ p) * c →
    ∀ ε ∈ 𝔪, ∃ d : A, ε • y = algebraMap V A ϖ' * d

/-- `Aᵃ` is a perfectoid `K°ᵃ/ϖ`-algebra: `A` is almost flat over `V/ϖ` and `Φ : A/ϖ' → A` is
an almost isomorphism.
See more: Scholze, *Perfectoid spaces*, Definition 5.1 (iii).
Catalogue: nt-def-perfectoid-algebra-characteristic-p-reduction-mod. -/
structure IsPerfectoidAlmostQuotient (A : Type v) [CommRing A]
    [Algebra (V ⧸ Ideal.span {ϖ' ^ p}) A] : Prop where
  almostFlat : Module.AlmostFlat (𝔪.map (Ideal.Quotient.mk (Ideal.span {ϖ' ^ p}))) A
  frobenius_surjective : ∀ x : A, ∀ ε ∈ 𝔪,
    ∃ y : A, Ideal.Quotient.mk (Ideal.span {ϖ' ^ p}) ε • x = y ^ p
  frobenius_injective : ∀ y : A, y ^ p = 0 → ∀ ε ∈ 𝔪,
    ∃ d : A, Ideal.Quotient.mk (Ideal.span {ϖ' ^ p}) ε • y =
      algebraMap _ A (Ideal.Quotient.mk (Ideal.span {ϖ' ^ p}) ϖ') * d

end Algebra

namespace Ideal

variable {V : Type u} [CommRing V] (𝔪 : Ideal V) (ϖ' : V)

/-- `K°ᵃ-Perf`: almost `K°`-algebras `≅ Bᵃ`, `B` perfectoid; `K♭°ᵃ-Perf` for `V = K♭°`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 22.
Catalogue: nt-not-categories-of-perfectoid-algebras. -/
abbrev PerfectoidAlmostCat : Type _ :=
  ObjectProperty.FullSubcategory fun X : AlmostAlgebraCat.{w, u} 𝔪 =>
    ∃ B : CommAlgCat.{w} V, Algebra.IsPerfectoidAlmost p 𝔪 ϖ' B ∧
      Nonempty ((almostificationAlgebra 𝔪).obj B ≅ X)

/-- `(K°ᵃ/ϖ)-Perf`: almost `K°/ϖ`-algebras `≅ Bᵃ`, `B` perfectoid; `(K♭°ᵃ/ϖ♭)-Perf` for `K♭°`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 22.
Catalogue: nt-not-categories-of-perfectoid-algebras. -/
abbrev PerfectoidAlmostQuotientCat : Type _ :=
  ObjectProperty.FullSubcategory
    fun X : AlmostAlgebraCat.{w, u} (𝔪.map (Ideal.Quotient.mk (Ideal.span {ϖ' ^ p}))) =>
      ∃ B : CommAlgCat.{w} (V ⧸ Ideal.span {ϖ' ^ p}),
        Algebra.IsPerfectoidAlmostQuotient p 𝔪 ϖ' B ∧
          Nonempty ((almostificationAlgebra _).obj B ≅ X)

end Ideal

/-- The source's choice of `ϖ` for tilting: `ϖ ∈ K` with `0 < |ϖ| < 1`, `|p| ≤ |ϖ|` and a
compatible system `ϖ^{1/pⁿ}` of `pⁿ`-th roots, i.e. `ϖ = (ϖ♭)♯` for `ϖ♭ = (ϖ^{1/pⁿ})ₙ ∈ K♭°`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
structure PerfectoidField.PseudoUniformizerRoots where
  /-- `ϖ^{1/pⁿ}`. -/ root : ℕ → K
  (root_succ_pow : ∀ n, root (n + 1) ^ p = root n) (root_zero_ne_zero : root 0 ≠ 0)
  (norm_root_zero_lt_one : ‖root 0‖ < 1) (norm_natCast_le : ‖(p : K)‖ ≤ ‖root 0‖)

namespace PerfectoidField.PseudoUniformizerRoots

variable {K p} [IsUltrametricDist K] (ϖ : PerfectoidField.PseudoUniformizerRoots K p)

/-- The root `ϖ^{1/pⁿ}` as an element of `K° = {c | |c| ≤ 1}`, the ring of integers of the
valuation `|·|` of `K` (`NormedField.valuation`), the `K°` of `PerfectoidField.TiltIntegers`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def rootInteger (n : ℕ) : (NormedField.valuation (K := K)).integer :=
  ⟨ϖ.root n, by
    have hp : p ≠ 0 := by
      rintro rfl
      have h := ϖ.norm_root_zero_lt_one
      rw [← ϖ.root_succ_pow 0, pow_zero, norm_one] at h
      exact lt_irrefl _ h
    change ‖ϖ.root n‖₊ ≤ 1
    rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one]
    induction n with
    | zero => exact ϖ.norm_root_zero_lt_one.le
    | succ n ih =>
      rw [← ϖ.root_succ_pow n, norm_pow] at ih
      exact (pow_le_one_iff_of_nonneg (norm_nonneg _) hp).1 ih⟩

/-- `ϖ♭ = (ϖ^{1/pⁿ} mod ϖ)ₙ ∈ K♭° = lim_Φ K°/ϖ` (`PerfectoidField.TiltIntegers`), with `ϖ♭♯ = ϖ`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def flat : PerfectoidField.TiltIntegers NormedField.valuation p (ϖ.rootInteger 0) :=
  ⟨fun n => Ideal.Quotient.mk _ (ϖ.rootInteger n), fun n => by
    rw [← map_pow]; congr 1; ext
    simp only [rootInteger, SubmonoidClass.coe_pow, ϖ.root_succ_pow]⟩

end PerfectoidField.PseudoUniformizerRoots

namespace PerfectoidAlgebra

section Tilt

variable {K p} (R : Type v) [NormedCommRing R] [NormedAlgebra K R]
  (ϖ : PerfectoidField.PseudoUniformizerRoots K p)
  (hϖ : ∀ n, algebraMap K R (ϖ.root n) ∈ powerBounded R)

/-- `R°` as a ring: the subring generated by the power-bounded elements.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def integers : Subring R := Subring.closure (powerBounded R)

/-- The root `ϖ^{1/pⁿ}` as an element of `R°` (`hϖ` holds for every Banach `K`-algebra).
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def rootInt (n : ℕ) : integers R := ⟨algebraMap K R (ϖ.root n), Subring.subset_closure (hϖ n)⟩

/-- `A♭ = lim_Φ R°/ϖ`, a representative of the almost algebra `(R°ᵃ)♭`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def tiltIntegers : Type v :=
  Perfection (integers R ⧸ Ideal.span {rootInt R ϖ hϖ 0}) p

/-- `A♭` is a ring (`CharP (R°/ϖ) p` holds for every nonzero ultrametric `R`).
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
instance [Fact p.Prime] [CharP (integers R ⧸ Ideal.span {rootInt R ϖ hϖ 0}) p] :
    CommRing (tiltIntegers R ϖ hϖ) :=
  inferInstanceAs (CommRing (Perfection _ p))

/-- The image `ϖ♭ = (ϖ^{1/pⁿ} mod ϖ)ₙ ∈ A♭` of `ϖ♭ ∈ K♭°`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def ϖflat : tiltIntegers R ϖ hϖ :=
  ⟨fun n => Ideal.Quotient.mk _ (rootInt R ϖ hϖ n), fun n => by
    rw [← map_pow]; congr 1; ext
    simp only [rootInt, SubmonoidClass.coe_pow, ← map_pow, ϖ.root_succ_pow]⟩

/-- The tilt `R♭ = A♭[(ϖ♭)⁻¹] = A♭_*[(ϖ♭)⁻¹]`; `CharP (R°/ϖ) p` holds for `R ≠ 0`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
abbrev tilt [Fact p.Prime] [CharP (integers R ⧸ Ideal.span {rootInt R ϖ hϖ 0}) p] : Type v :=
  Localization.Away (ϖflat R ϖ hϖ)

variable [IsUltrametricDist K]

/-- `K° → R°`, the restriction of `K → R` to `K° = {c | |c| ≤ 1}` (`NormedField.valuation`): the
image of `c ∈ K°` is power-bounded, as `‖v (c • 1)ⁿ‖ ≤ ‖v‖ ‖1‖`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def integersMap : (NormedField.valuation (K := K)).integer →+* integers R :=
  (algebraMap K R).restrict _ _ fun c hc => Subring.subset_closure (by
    have hc : ‖c‖ ≤ 1 := by
      have h : ‖c‖₊ ≤ 1 := hc
      exact_mod_cast h
    show TopologicalRing.IsBounded _
    intro U hU
    obtain ⟨ε, hε, hεU⟩ := Metric.mem_nhds_iff.1 hU
    refine ⟨Metric.ball 0 (ε / (‖(1 : R)‖ + 1)), Metric.ball_mem_nhds _ (by positivity), ?_⟩
    rintro v hv _ ⟨n, rfl⟩
    apply hεU
    rw [mem_ball_zero_iff] at hv ⊢
    have h1 : ‖algebraMap K R c ^ n‖ ≤ ‖(1 : R)‖ := by
      rw [← map_pow, Algebra.algebraMap_eq_smul_one, norm_smul, norm_pow]
      exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hc)
    calc ‖v * algebraMap K R c ^ n‖ ≤ ‖v‖ * ‖algebraMap K R c ^ n‖ := norm_mul_le _ _
      _ ≤ ‖v‖ * (‖(1 : R)‖ + 1) := by gcongr; linarith
      _ < ε := by rwa [lt_div_iff₀ (by positivity)] at hv)

variable [Fact p.Prime]
  [CharP ((NormedField.valuation (K := K)).integer ⧸ Ideal.span {ϖ.rootInteger 0}) p]
  [CharP (integers R ⧸ Ideal.span {rootInt R ϖ hϖ 0}) p]

/-- `K♭° = lim_Φ K°/ϖ → lim_Φ R°/ϖ = A♭`, induced on `Perfection` by `K° → R° → R°/ϖ`; the source
`K♭°` is the library's `PerfectoidField.TiltIntegers` (`K°` of `NormedField.valuation`).
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def tiltIntegersMap :
    PerfectoidField.TiltIntegers NormedField.valuation p (ϖ.rootInteger 0) →+*
      tiltIntegers R ϖ hϖ :=
  Perfection.map p (Ideal.quotientMap _ (integersMap R) (Ideal.span_le.2
    (Set.singleton_subset_iff.2 (Ideal.mem_comap.2 (Ideal.subset_span rfl)))))

/-- The `K♭°`-algebra structure of `A♭` (`tiltIntegersMap`).
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
scoped instance tiltIntegersAlgebra :
    Algebra (PerfectoidField.TiltIntegers NormedField.valuation p (ϖ.rootInteger 0))
      (tiltIntegers R ϖ hϖ) :=
  (tiltIntegersMap R ϖ hϖ).toAlgebra

/-- `K♭ = K♭°[(ϖ♭)⁻¹] → R♭ = A♭[(ϖ♭)⁻¹]`, induced by `K♭° → A♭` (`ϖ♭ ↦ ϖ♭`); the source `K♭` is
the library's tilt `PerfectoidField.Tilt` of `K`, whose hypotheses (`K°` is `ϖ`-adically
complete, `ϖ♭` is admissible: `|(ϖ♭)♯| = |ϖ|`) are taken as instance arguments.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
def tiltMap
    [IsAdicComplete (Ideal.span {ϖ.rootInteger 0}) (NormedField.valuation (K := K)).integer]
    [hadm : Fact (PerfectoidField.TiltIntegers.IsAdmissible NormedField.valuation p
      (ϖ.rootInteger 0) ϖ.flat)] :
    PerfectoidField.Tilt NormedField.valuation p (ϖ.rootInteger 0) ϖ.flat hadm.out →+*
      Localization.Away (ϖflat R ϖ hϖ) :=
  Localization.awayLift ((algebraMap (tiltIntegers R ϖ hϖ) _).comp (tiltIntegersMap R ϖ hϖ))
    ϖ.flat (by
      change IsUnit (algebraMap (tiltIntegers R ϖ hϖ) (Localization.Away (ϖflat R ϖ hϖ))
        (ϖflat R ϖ hϖ))
      exact IsLocalization.Away.algebraMap_isUnit _)

/-- The `K♭`-algebra structure of the tilt `R♭` (`tiltMap`), over `PerfectoidField.Tilt`.
See more: Scholze, *Perfectoid spaces*, §5, unnumbered, p. 26 (before Proposition 5.17).
Catalogue: nt-con-tilt-of-a-perfectoid-ring. -/
scoped instance tiltAlgebra
    [IsAdicComplete (Ideal.span {ϖ.rootInteger 0}) (NormedField.valuation (K := K)).integer]
    [hadm : Fact (PerfectoidField.TiltIntegers.IsAdmissible NormedField.valuation p
      (ϖ.rootInteger 0) ϖ.flat)] :
    Algebra (PerfectoidField.Tilt NormedField.valuation p (ϖ.rootInteger 0) ϖ.flat hadm.out)
      (Localization.Away (ϖflat R ϖ hϖ)) :=
  (tiltMap R ϖ hϖ).toAlgebra

variable [Fact ¬IsUnit (p : (NormedField.valuation (K := K)).integer)]

/-- The comparison `PreTilt K° p = lim_Φ K°/p → lim_Φ K°/ϖ = K♭°` (an isomorphism, Lemma 3.4(i)),
`Perfection.map` of `K°/p → K°/ϖ`, well defined as `p ∈ ϖK°` (`|p| ≤ |ϖ|`).
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
def preTiltMap : PreTilt (NormedField.valuation (K := K)).integer p →+*
    PerfectoidField.TiltIntegers NormedField.valuation p (ϖ.rootInteger 0) :=
  Perfection.map p (Ideal.Quotient.factor (Ideal.span_le.2 (Set.singleton_subset_iff.2
    (Ideal.mem_span_singleton'.2 ⟨⟨(p : K) / ϖ.root 0, by
      change ‖(p : K) / ϖ.root 0‖₊ ≤ 1
      rw [← NNReal.coe_le_coe, coe_nnnorm, NNReal.coe_one, norm_div,
        div_le_one (norm_pos_iff.2 ϖ.root_zero_ne_zero)]
      exact ϖ.norm_natCast_le⟩, Subtype.ext (by
        change (p : K) / ϖ.root 0 * ϖ.root 0 = _
        rw [div_mul_cancel₀ _ ϖ.root_zero_ne_zero]
        norm_cast)⟩))))

/-- `A♭ = R♭°` as a `PreTilt K° p`-algebra, through `PreTilt K° p → K♭° → A♭`, so that the untilt
`wittUntilt p K° K A♭` of `R♭°` is defined.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
scoped instance preTiltAlgebra :
    Algebra (PreTilt (NormedField.valuation (K := K)).integer p) (tiltIntegers R ϖ hϖ) :=
  ((tiltIntegersMap R ϖ hϖ).comp (preTiltMap ϖ)).toAlgebra

end Tilt

section Untilt

variable (O : Type u) [CommRing O] [Fact p.Prime] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O] (L : Type v) [CommRing L] [Algebra O L]
  (S : Type w) [CommRing S] [Algebra (PreTilt O p) S]

/-- `L` is a `W(O♭)`-algebra through Fontaine's `θ : W(O♭) → O` followed by `O → L`.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
scoped instance thetaAlgebra : Algebra (WittVector p (PreTilt O p)) L :=
  ((algebraMap O L).comp (WittVector.fontaineTheta O p)).toAlgebra

/-- `W(S)` is a `W(O♭)`-algebra through `W(O♭ → S)`.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
scoped instance wittAlgebra : Algebra (WittVector p (PreTilt O p)) (WittVector p S) :=
  (WittVector.map (algebraMap (PreTilt O p) S)).toAlgebra

/-- The untilt `W(S) ⊗_{W(O♭)} L` of `S = R♭°` (`O = K°`, `L = K`, `O♭ = K♭°`): `L` is a
`W(O♭)`-algebra through Fontaine's `θ` (`thetaAlgebra`), `W(S)` through `W(O♭ → S)`.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
abbrev wittUntilt : Type (max v w) :=
  TensorProduct (WittVector p (PreTilt O p)) (WittVector p S) L

/-- The untilt is an `L`-algebra (the `K`-algebra `R` of the source), through the right factor.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
scoped instance wittUntiltAlgebra : Algebra L (wittUntilt p O L S) :=
  Algebra.TensorProduct.rightAlgebra

variable {S} {S' : Type w} [CommRing S'] [Algebra (PreTilt O p) S']

/-- `W(f) : W(S) → W(S')` as a `W(O♭)`-algebra map, for an `O♭`-algebra map `f : S → S'`.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
def wittMap (f : S →ₐ[PreTilt O p] S') :
    WittVector p S →ₐ[WittVector p (PreTilt O p)] WittVector p S' :=
  { WittVector.map (f : S →+* S') with
    commutes' := fun w => by
      change WittVector.map (f : S →+* S') (WittVector.map (algebraMap _ S) w) =
        WittVector.map (algebraMap _ S') w
      ext n
      simp only [WittVector.map_coeff, RingHom.coe_coe, AlgHom.commutes] }

/-- The untilting functor on morphisms: `W(f) ⊗ id : W(S) ⊗ L → W(S') ⊗ L`, an `L`-algebra map.
See more: Scholze, *Perfectoid spaces*, Remark 5.19.
Catalogue: nt-con-untilting-functor-via-witt-vectors. -/
def untiltMap (f : S →ₐ[PreTilt O p] S') : wittUntilt p O L S →ₐ[L] wittUntilt p O L S' :=
  { (Algebra.TensorProduct.map (wittMap p O f) (AlgHom.id _ L)).toRingHom with
    commutes' := fun l => by
      change Algebra.TensorProduct.map (wittMap p O f) (AlgHom.id _ L) (1 ⊗ₜ l) = 1 ⊗ₜ l
      rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply] }

end Untilt

end PerfectoidAlgebra

variable [IsPerfectoidField K p] [IsNonarchimedeanField K] (R : Type v) [NormedCommRing R]
  [NormedAlgebra K R] [CompleteSpace R] [IsUltrametricDist R]

/-- A perfectoid affinoid `K`-algebra: an affinoid `K`-algebra `(R, R⁺)` (`AffinoidAlgebra`) with
`R` a perfectoid `K`-algebra.
See more: Scholze, *Perfectoid spaces*, Definition 6.1.
Catalogue: nt-def-perfectoid-affinoid-algebra. -/
structure PerfectoidAffinoidAlgebra extends AffinoidAlgebra K R where
  isPerfectoidAlgebra : IsPerfectoidAlgebra K p R

variable {K p R}

/-- A presentation of `(R, R⁺)` as the completed perfection of some `(S, S⁺)`, a reduced affinoid
`K`-algebra topologically of finite type (`S⁺ = S°`, `S` a topological quotient of
`K⟨T₁, …, Tₙ⟩`): `R⁺ ≅ (colim_Φ S⁺)^∧_ϖ`, compatibly with `K° → S⁺` and `K° → R⁺`.
See more: Scholze, *Perfectoid spaces*, Definition 6.9.
Catalogue: nt-def-p-finite-perfectoid-algebra. -/
structure PerfectoidAffinoidAlgebra.PFinitePresentation [Fact p.Prime] [IsUltrametricDist K]
    (P : PerfectoidAffinoidAlgebra K p R) where
  /-- The affinoid algebra `S`. -/ S : Type v
  [commRing : CommRing S] [topologicalSpace : TopologicalSpace S] [algebra : Algebra K S]
  /-- `(S, S⁺)`, an affinoid `K`-algebra. -/ affinoid : AffinoidAlgebra K S
  isTopologicallyFiniteType : affinoid.IsTopologicallyFiniteType
  isReduced : IsReduced S
  /-- `ϖ ∈ K`, `0 < |ϖ| < 1`, and `ϖ ∈ S⁺`. -/ ϖ : K
  (ϖ_ne_zero : ϖ ≠ 0) (norm_ϖ_lt_one : ‖ϖ‖ < 1)
  (ϖplus : affinoid.plus) (coe_ϖplus : (ϖplus : S) = algebraMap K S ϖ)
  [charP : CharP affinoid.plus p]
  /-- `R⁺ ≅ (colim_Φ S⁺)^∧_ϖ`. -/
  equiv : P.plus ≃+* AdicCompletion (Ideal.span {PerfectClosure.of _ p ϖplus})
    (PerfectClosure affinoid.plus p)
  /-- `equiv` is compatible with `K°`: an element of `S⁺` coming from `c ∈ K` goes to `c ∈ R`. -/
  equiv_symm_algebraMap (c : K) (x : affinoid.plus) : (x : S) = algebraMap K S c →
    (equiv.symm (algebraMap _ _ (PerfectClosure.of _ p x)) : R) = algebraMap K R c

attribute [instance] PerfectoidAffinoidAlgebra.PFinitePresentation.commRing
  PerfectoidAffinoidAlgebra.PFinitePresentation.topologicalSpace
  PerfectoidAffinoidAlgebra.PFinitePresentation.algebra
  PerfectoidAffinoidAlgebra.PFinitePresentation.charP

/-- `(R, R⁺)` (`K` of characteristic `p`) is `p`-finite: it is the completion of the perfection of an
affinoid `K`-algebra that is reduced and topologically of finite type (see `PFinitePresentation`); the zero
ring `R = 0` also counts (from `S = 0`).
See more: Scholze, *Perfectoid spaces*, Definition 6.9.
Catalogue: nt-def-p-finite-perfectoid-algebra. -/
def PerfectoidAffinoidAlgebra.IsPFinite [Fact p.Prime] [CharP K p] [IsUltrametricDist K]
    (P : PerfectoidAffinoidAlgebra K p R) : Prop :=
  Subsingleton R ∨ Nonempty P.PFinitePresentation

end
