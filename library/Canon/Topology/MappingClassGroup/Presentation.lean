import Canon.CategoryTheory.Monoidal.Ribbon.Coend
import Canon.Topology.MappingClassGroup.CentralExtension
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic

open CategoryTheory MonoidalCategory Limits Set Topology unitInterval

universe u v

noncomputable section

set_option quotPrecheck false in
local notation "𝔻[" n "]" => {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) < ‖z - ((k : ℕ) + 1 : ℂ)‖}

set_option quotPrecheck false in
local notation "𝔻≤[" n "]" => {z : ℂ | ∀ k : Fin n, (1 / 4 : ℝ) ≤ ‖z - ((k : ℕ) + 1 : ℂ)‖}

set_option quotPrecheck false in
local notation "⟪" ψ "⟫" => fun z : (univ : Set (UnitAddCircle × ℝ)) => ψ (z : UnitAddCircle × ℝ)

namespace Homeomorph

/-- The spin of `ℂ` about `c` through the angle `a` over the ring `r₀ ≤ |z - c| ≤ r₁`:
`z ↦ c + exp(i a s) (z - c)`, `s = clamp((r₁ - |z - c|)/(r₁ - r₀), 0, 1)`; a rigid rotation inside,
the identity outside. For `a = 2π` it is the inverse (right-handed) Dehn twist of the ring.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def spin (c : ℂ) (a r₀ r₁ : ℝ) : ℂ ≃ₜ ℂ :=
  have key : ∀ (b : ℝ) (z : ℂ), ‖Complex.exp (b * Complex.I) * (z - c)‖ = ‖z - c‖ := fun b z => by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  have hc : ∀ w : ℂ, c + w - c = w := fun w => by ring
  { toFun := fun z => c + Complex.exp (((a * max 0 (min ((r₁ - ‖z - c‖) / (r₁ - r₀)) 1) : ℝ) : ℂ)
      * Complex.I) * (z - c)
    invFun := fun z => c +
      Complex.exp (((-(a * max 0 (min ((r₁ - ‖z - c‖) / (r₁ - r₀)) 1)) : ℝ) : ℂ) * Complex.I) *
        (z - c)
    left_inv := fun z => by
      simp only [hc, key]
      rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, neg_add_cancel,
        Complex.exp_zero, one_mul]
      ring
    right_inv := fun z => by
      simp only [hc, key]
      rw [← mul_assoc, ← Complex.exp_add, Complex.ofReal_neg, neg_mul, add_neg_cancel,
        Complex.exp_zero, one_mul]
      ring
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The model of `Rₖ`: the inverse Dehn twist around hole `k` (centre `k + 1`), in the ring
`1/4 ≤ |z - (k+1)| ≤ 3/8`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def holeTwist (k : ℕ) : ℂ ≃ₜ ℂ := spin ((k : ℂ) + 1) (2 * Real.pi) (1 / 4) (3 / 8)

/-- The model of `ωᵢ`: turn the holes `i`, `i+1` (centres `i+1`, `i+2`) by `-π` about their own
centres, then turn the disc `|z - (i + 3/2)| ≤ 3/4` counterclockwise by `π`, relaxing over
`3/4 ≤ r ≤ 1`; the holes are exchanged by translation.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def holeBraiding (i : ℕ) : ℂ ≃ₜ ℂ :=
  (spin ((i : ℂ) + 1) (-Real.pi) (1 / 4) (3 / 8)).trans
    ((spin ((i : ℂ) + 2) (-Real.pi) (1 / 4) (3 / 8)).trans
      (spin ((i : ℂ) + 3 / 2) Real.pi (3 / 4) 1))

end Homeomorph

section Surfaces

open scoped Manifold

namespace LabeledSurface

variable {C : Type v}

/-- `Σ` is of type `Σ_{g,n}`: connected, with `n` boundary circles and `H₁(Σ; ℤ)` free of rank
`2g + n - 1` (`2g` when `n = 0`); by the classification this is genus `g` with `n` holes.
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-embedding-g-1-g-n-inducing-mg-1-mg-n. -/
def IsOfType (S : LabeledSurface.{u} C) (g n : ℕ) : Prop :=
  ConnectedSpace S ∧ Finite (ConnectedComponents ((𝓡∂ 2).boundary S)) ∧
    Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) = n ∧
    Module.Free ℤ (AlgebraicTopology.integralSingularHomology 1 S) ∧
    Module.Finite ℤ (AlgebraicTopology.integralSingularHomology 1 S) ∧
    Module.finrank ℤ (AlgebraicTopology.integralSingularHomology 1 S) = 2 * g + (n - 1)

/-- A positive chart modelled on `U ⊆ X`: an open embedding carrying the model's positive disc `d`
to a positive disc of `Σ`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def IsPositiveChart (S : LabeledSurface.{u} C) {X : Type*} [TopologicalSpace X] {U : Set X}
    (d : C(I × I, X)) (Ψ : U → S) : Prop :=
  ∃ h : IsOpenEmbedding Ψ, ∀ φ : C(I × I, U), (∀ p, (φ p : X) = d p) →
    (⟨Ψ, h.continuous⟩ : C(U, S)).comp φ ∈ S.orientation.discs

/-- A hole chart: a positive chart of the plane with holes that extends to an embedding `Ψ'` of the
closed model `{z | ∀ k, 1/4 ≤ |z - (k+1)|}` carrying the circle `|z - (k+1)| = 1/4` onto the
`e k`-th boundary circle of `Σ` and the model point `(k+1) - 1/4` to its chosen point `x_{e k}`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def IsHoleChart (S : LabeledSurface.{u} C) {n : ℕ}
    (e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)) (Ψ : 𝔻[n] → S) : Prop :=
  S.IsPositiveChart ⟨fun p => ((p.1 : ℝ) + (p.2 : ℝ) * Complex.I) / 8, by fun_prop⟩ Ψ ∧
    ∃ Ψ' : 𝔻≤[n] → S, IsEmbedding Ψ' ∧ (∀ (z : 𝔻≤[n]) (w : 𝔻[n]), (z : ℂ) = w → Ψ' z = Ψ w) ∧
      ∀ k : Fin n, Ψ' '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ = 1 / 4} =
          Subtype.val '' (ConnectedComponents.mk ⁻¹' {e k}) ∧
        ∀ z : 𝔻≤[n], (z : ℂ) = (k : ℕ) + 1 - 1 / 4 → Ψ' z = S.point (e k)

/-- `x` is the mapping class of the model homeomorphism `h` transported along `Ψ`: the class of a
labeled homeomorphism equal to `Ψ ∘ h ∘ Ψ⁻¹` on the chart and to the identity off its closure.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def IsChartClass (S : LabeledSurface.{u} C) {X : Type*} [TopologicalSpace X] {U : Set X}
    (Ψ : U → S) (h : X ≃ₜ X) (x : MappingClassGroup S) : Prop :=
  ∃ f : S ⟶ S, toSurf.map f = x.hom ∧ (∀ p ∉ closure (range Ψ), f.toHomeomorph p = p) ∧
    ∀ z z' : U, (z' : X) = h z → f.toHomeomorph (Ψ z) = Ψ z'

/-- The generators of `M_{0,n}` (the extended group of `Σ = Σ_{0,n}`) for a hole chart `Ψ`: the
braidings `ωᵢ` (`i + 1 < n`) and the inverse boundary twists `Rₖ`.
See more: lyubashenko-invariants-mcg, §6.2, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-sphere-with-n-marked-points-holes. -/
def sphereGenerators (S : LabeledSurface.{u} C) {n : ℕ} (Ψ : 𝔻[n] → S) :
    Set (ExtendedMappingClassGroup S) :=
  {x | (∃ i : ℕ, i + 1 < n ∧ S.unlabel.IsChartClass Ψ (Homeomorph.holeBraiding i) x) ∨
    ∃ k : Fin n, S.unlabel.IsChartClass Ψ (Homeomorph.holeTwist k) x}

/-- Two annuli cross once: a positive disc carries its vertical midline into the first core and
its horizontal midline into the second, and the cores meet only at the disc's centre.
See more: lyubashenko-invariants-mcg, §6.3, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-torus-with-n-marked-points-holes. -/
def CrossOnce (S : LabeledSurface.{u} C) (ψ₁ ψ₂ : UnitAddCircle × ℝ → S) : Prop :=
  ∃ φ ∈ S.orientation.discs, (∀ p : I × I, (p.1 : ℝ) = 1 / 2 → φ p ∈ ψ₁ '' univ ×ˢ {1 / 2}) ∧
    (∀ p : I × I, (p.2 : ℝ) = 1 / 2 → φ p ∈ ψ₂ '' univ ×ˢ {1 / 2}) ∧
    ψ₁ '' univ ×ˢ {1 / 2} ∩ ψ₂ '' univ ×ˢ {1 / 2} ⊆ φ '' {p | (p.1 : ℝ) = 1 / 2 ∧ (p.2 : ℝ) = 1 / 2}

/-- The frame of Figure 1 on `Σ_{1,n}`: a hole chart, positive annuli `δ`, `β` crossing once off
the holes, and `γ_j` disjoint from `δ` and each other with `δ ∪ γ_j` separating holes `< j` from
holes `≥ j`. Each `γ_j` crosses `β` once, and in the hole chart its core is the vertical line
`Re z = j + ½` between the holes `j - 1` and `j`, so it does not wind around the holes. (The figure
does not draw `β`, the second curve of the twists in `S`; the place of the cores in the chart is
fixed here, the figure has it up to isotopy.)
Side law: off the cores of `δ` and `γ_j`, the holes `< j` are joined to `δ (0, 1)` (the
side `r > ½` of `δ`'s core) and the holes `≥ j` to `δ (0, 0)`; so `γ₀` is parallel to `δ`.
See more: lyubashenko-invariants-mcg, §6.3, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-torus-with-n-marked-points-holes. -/
def IsTorusFrame (S : LabeledSurface.{u} C) {n : ℕ}
    (e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S)) (Ψ : 𝔻[n] → S)
    (δ β : UnitAddCircle × ℝ → S) (γ : Fin n → UnitAddCircle × ℝ → S) : Prop :=
  S.IsOfType 1 n ∧ S.IsHoleChart e Ψ ∧
    (∀ ψ ∈ insert δ (insert β (range γ)), S.IsPositiveChart
      ⟨fun p => ((((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle), (p.1 : ℝ)), by fun_prop⟩ ⟪ψ⟫) ∧
    S.CrossOnce δ β ∧ Disjoint (range δ ∪ range β) (closure (range Ψ)) ∧
    (∀ j, Disjoint (range δ) (range (γ j)) ∧ S.CrossOnce (γ j) β ∧
      ∀ z : 𝔻[n], Ψ z ∈ γ j '' univ ×ˢ {1 / 2} ↔ (z : ℂ).re = (j : ℕ) + 1 / 2) ∧
    (∀ j j', j ≠ j' → Disjoint (range (γ j)) (range (γ j'))) ∧
    (∀ j k l : Fin n, ∀ x ∈ Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8},
      ∀ y ∈ Ψ '' {z | ‖(z : ℂ) - ((l : ℕ) + 1 : ℂ)‖ ≤ 3 / 8},
      (JoinedIn (δ '' univ ×ˢ {1 / 2} ∪ γ j '' univ ×ˢ {1 / 2})ᶜ x y ↔ (k < j ↔ l < j))) ∧
    ∀ j k : Fin n, ∀ x ∈ Ψ '' {z | ‖(z : ℂ) - ((k : ℕ) + 1 : ℂ)‖ ≤ 3 / 8},
      (JoinedIn (δ '' univ ×ˢ {1 / 2} ∪ γ j '' univ ×ˢ {1 / 2})ᶜ (δ (0, 1)) x ↔ k < j) ∧
      (JoinedIn (δ '' univ ×ˢ {1 / 2} ∪ γ j '' univ ×ˢ {1 / 2})ᶜ (δ (0, 0)) x ↔ j ≤ k)

/-- The generators of `M_{1,n}` for a frame: `S = (T_δ T_β T_δ)⁻¹`, `T = Tw_δ`,
`a_j = Tw_{γ_j}⁻¹ Tw_δ`, the braidings `ωᵢ` and the inverse boundary twists `Rₖ`, where `Tw` has
the handedness of `Rₖ`: it is the inverse annulus twist `annulusTwist.symm`.
See more: lyubashenko-invariants-mcg, §6.3, unnumbered.
Catalogue: qt-con-mapping-class-group-of-a-torus-with-n-marked-points-holes. -/
def torusGenerators (S : LabeledSurface.{u} C) {n : ℕ} (Ψ : 𝔻[n] → S)
    (δ β : UnitAddCircle × ℝ → S) (γ : Fin n → UnitAddCircle × ℝ → S) :
    Set (ExtendedMappingClassGroup S) :=
  {x | (∃ t b, S.unlabel.IsChartClass ⟪δ⟫ Homeomorph.annulusTwist.symm t ∧
      S.unlabel.IsChartClass ⟪β⟫ Homeomorph.annulusTwist.symm b ∧ x = (t * b * t)⁻¹) ∨
    S.unlabel.IsChartClass ⟪δ⟫ Homeomorph.annulusTwist.symm x ∨
    (∃ j c t, S.unlabel.IsChartClass ⟪γ j⟫ Homeomorph.annulusTwist.symm c ∧
      S.unlabel.IsChartClass ⟪δ⟫ Homeomorph.annulusTwist.symm t ∧ x = c⁻¹ * t) ∨
    x ∈ S.sphereGenerators Ψ}

/-- The curves of Figure 2 on `Σ_{g,1}`, `c (0,k) = a_k`, `c (1,k) = b_k`, `c (2,k) = d_k`,
`c (3,k) = e_k`: positive annuli with `a₁ = d₁ = e₁`; `b_k` crosses `a_k, a_{k+1}, d_k, e_k` once,
other distinct curves are disjoint; `d_k ∪ e_k` cuts `a_k` off from `∂Σ` and from `a_{k+1}`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-humphries-lickorish-generators-of-the-mapping-class-group-of. -/
def IsLickorishSystem (S : LabeledSurface.{u} C) {g : ℕ}
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S) : Prop :=
  S.IsOfType g 1 ∧ (∀ i, S.IsPositiveChart
      ⟨fun p => ((((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle), (p.1 : ℝ)), by fun_prop⟩ ⟪c i⟫) ∧
    (∀ k : Fin g, (k : ℕ) = 0 → c (0, k) = c (2, k) ∧ c (0, k) = c (3, k)) ∧
    ∀ i j : Fin 4 × Fin g,
      ((i.1 ≠ 1 ∧ j.1 = 1 ∧ (j.2 = i.2 ∨ (i.1 = 0 ∧ (j.2 : ℕ) + 1 = i.2))) →
        S.CrossOnce (c i) (c j)) ∧
      (¬ (i.1 ≠ 1 ∧ j.1 = 1 ∧ (j.2 = i.2 ∨ (i.1 = 0 ∧ (j.2 : ℕ) + 1 = i.2))) →
        ¬ (j.1 ≠ 1 ∧ i.1 = 1 ∧ (i.2 = j.2 ∨ (j.1 = 0 ∧ (i.2 : ℕ) + 1 = j.2))) →
        c i ≠ c j → Disjoint (range (c i)) (range (c j))) ∧
      (i.1 = 2 → (i.2 : ℕ) ≠ 0 → ∀ x ∈ c (0, i.2) '' univ ×ˢ {1 / 2},
        ∀ y ∈ ((𝓡∂ 2).boundary S ∪
          if (j.2 : ℕ) = i.2 + 1 then c (0, j.2) '' univ ×ˢ {1 / 2} else ∅),
        ¬ JoinedIn (c i '' univ ×ˢ {1 / 2} ∪ c (3, i.2) '' univ ×ˢ {1 / 2})ᶜ x y)

/-- The generators of `M_{g,1}`: the inverse Dehn twists along `a_k, b_k, d_k, e_k`.
See more: lyubashenko-invariants-mcg, §6.4.1, unnumbered.
Catalogue: qt-con-humphries-lickorish-generators-of-the-mapping-class-group-of. -/
def lickorishGenerators (S : LabeledSurface.{u} C) {g : ℕ}
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S) : Set (MappingClassGroup S) :=
  {x | ∃ i, S.IsChartClass ⟪c i⟫ Homeomorph.annulusTwist.symm x}

/-- The embedding `Σ_{g,1} ↪ Σ_{g,n}` of Figure 6: a closed embedding of a `Σ_{g,1}` into the
interior of a `Σ_{g,n}`, carrying positive discs to positive discs (the rest is a `Σ_{0,n+1}`).
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-embedding-g-1-g-n-inducing-mg-1-mg-n. -/
def IsStandardEmbedding {S₁ S₂ : LabeledSurface.{u} C} (g n : ℕ) (ι : S₁ → S₂) : Prop :=
  S₁.IsOfType g 1 ∧ S₂.IsOfType g n ∧ Disjoint (range ι) ((𝓡∂ 2).boundary S₂) ∧
    ∃ h : IsClosedEmbedding ι, ∀ φ ∈ S₁.orientation.discs,
      (⟨ι, h.continuous⟩ : C(S₁, S₂)).comp φ ∈ S₂.orientation.discs

/-- `M_{g,1} → M_{g,n}` is induced by `ι`: each class has a representative whose extension by
the identity off `ι(Σ_{g,1})` represents its image.
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-embedding-g-1-g-n-inducing-mg-1-mg-n. -/
def IsInducedHom {S₁ S₂ : LabeledSurface.{u} C} (ι : S₁ → S₂)
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂) : Prop :=
  ∀ x, ∃ f : S₁ ⟶ S₁, toSurf.map f = x.hom ∧
    S₂.unlabel.IsChartClass (fun z : (univ : Set S₁) => ι z) f.toHomeomorph (φ x)

/-- The cycles `t_{j,k}` of Figure 6 (`j` a hole index, `k` a handle index, 0-based): positive
annuli `τ (j, k)` of `Σ_{g,n}`, each crossing `ι(b_k)` once, whose core together with the core of
`ι(e_k)` separates the holes `l ≥ j` (the source's `X_{j+1}, …, X_n`) from the holes `l < j` and
separates neither group. Exemption: on its way from `ι(e_k)` to the holes `t_{j,k}` leaves the
neighbourhood `N_{k'}` of the chain `a₀, …, a_{k'}` through `d_{k'} ∪ e_{k'}` for every `k' > k`,
so `τ (j, k)` is disjoint from every `ι(c i)` except `ι(b_k)` and the `ι(d_{k'})`, `ι(e_{k'})`
with `k' > k`. Side law: off the two cores, the holes `l < j` and every non-exempt curve `ι(c i)`
lie on the side of `ι(e_k) (0, 1)` and the holes `l ≥ j` on the side of `ι(e_k) (0, 0)`, so the
enclosed region meets no non-exempt curve and `ι(e_k) (0, 0)` lies off `N_k`.
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-generators-of-mg-n-images-of-ak-bk-dk-ek-braidings-twists-sl. -/
def IsHoleCycleSystem {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ} (ι : S₁ → S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁)
    (e : Fin n ≃ ConnectedComponents ((𝓡∂ 2).boundary S₂))
    (τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂) : Prop :=
  (∀ i, S₂.IsPositiveChart
      ⟨fun p => ((((p.2 : ℝ) / 2 : ℝ) : UnitAddCircle), (p.1 : ℝ)), by fun_prop⟩ ⟪τ i⟫) ∧
    ∀ j k, S₂.CrossOnce (τ (j, k)) (ι ∘ c (1, k)) ∧
      (∀ i : Fin 4 × Fin g, i ≠ (1, k) → ¬ (2 ≤ (i.1 : ℕ) ∧ k < i.2) →
        Disjoint (range (τ (j, k))) (range (ι ∘ c i))) ∧
      (∀ l l' : Fin n, (JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
        (S₂.point (e l)) (S₂.point (e l')) ↔ (j ≤ l ↔ j ≤ l'))) ∧
      (∀ l : Fin n,
        (JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
          (ι (c (3, k) (0, 1))) (S₂.point (e l)) ↔ l < j) ∧
        (JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
          (ι (c (3, k) (0, 0))) (S₂.point (e l)) ↔ j ≤ l)) ∧
      ∀ i : Fin 4 × Fin g, i ≠ (1, k) → ¬ (2 ≤ (i.1 : ℕ) ∧ k < i.2) → c i ≠ c (3, k) →
        ∀ x ∈ (ι ∘ c i) '' univ ×ˢ {1 / 2},
          JoinedIn (τ (j, k) '' univ ×ˢ {1 / 2} ∪ (ι ∘ c (3, k)) '' univ ×ˢ {1 / 2})ᶜ
            (ι (c (3, k) (0, 1))) x

/-- The generators of `M_{g,n}`: images of `a_k, b_k, d_k, e_k`, the braidings `ωᵢ`, twists `Rₖ`,
`S_l = φ((d_l b_l d_l)⁻¹)` (the inverse twists `d_l = T`, `b_l`; the lift with `(S_l d_l)³ = S_l²`)
and the inverse twists `t_{j,k}` along the cycles `τ (j, k)` (see `IsHoleCycleSystem`).
See more: lyubashenko-invariants-mcg, §6.5, unnumbered.
Catalogue: qt-con-generators-of-mg-n-images-of-ak-bk-dk-ek-braidings-twists-sl. -/
def generalGenerators {S₁ S₂ : LabeledSurface.{u} C} {g n : ℕ}
    (φ : MappingClassGroup S₁ →* ExtendedMappingClassGroup S₂)
    (c : Fin 4 × Fin g → UnitAddCircle × ℝ → S₁) (Ψ : 𝔻[n] → S₂)
    (τ : Fin n × Fin g → UnitAddCircle × ℝ → S₂) : Set (ExtendedMappingClassGroup S₂) :=
  φ '' S₁.lickorishGenerators c ∪ S₂.sphereGenerators Ψ ∪
    {x | ∃ l d b, S₁.IsChartClass ⟪c (2, l)⟫ Homeomorph.annulusTwist.symm d ∧
      S₁.IsChartClass ⟪c (1, l)⟫ Homeomorph.annulusTwist.symm b ∧ x = φ (d * b * d)⁻¹} ∪
    {x | ∃ i, S₂.unlabel.IsChartClass ⟪τ i⟫ Homeomorph.annulusTwist.symm x}

end LabeledSurface

end Surfaces

namespace CategoryTheory

namespace DualCowedge

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [LeftRigidCategory C]
  (c : Cowedge (leftDualBifunctor C))

/-- `Φ : (X∨ ⊗ F) ⊗ X∨∨ → F` is induced on the coend by the legs `i_N : N ⊗ N∨ → F` of `c`
(`N∨ = ᘁN`): `Φ ∘ (X∨ ⊗ i_N ⊗ X∨∨) = i_{X∨ ⊗ N}` after `N∨ ⊗ X∨∨ ≅ (X∨ ⊗ N)∨`.
See more: lyubashenko-invariants-mcg, Remark 6.3.1.
Catalogue: qt-con-the-map-b2-covering-z-b2. -/
def IsConjugation (X : C) (Φ : ((ᘁX) ⊗ c.pt) ⊗ (ᘁ(ᘁX)) ⟶ c.pt) : Prop :=
  ∀ N : C, ((ᘁX) ◁ (c.π N : N ⊗ (ᘁN) ⟶ c.pt)) ▷ (ᘁ(ᘁX)) ≫ Φ = ((α_ _ _ _).inv ▷ _ ≫ (α_ _ _ _).hom ≫
    (HasLeftDual.leftDual X ⊗ N) ◁ (leftDualTensorIso (HasLeftDual.leftDual X) N).inv) ≫
      c.π (HasLeftDual.leftDual X ⊗ N : C)

variable [BraidedCategory C] [BalancedCategory C]

end DualCowedge

end CategoryTheory
