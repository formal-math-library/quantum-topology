import Canon.AlgebraicGeometry.Group.Reductive.ParabolicSubgroup
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.Data.Complex.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Topology.Algebra.OpenSubgroup

universe u

open CategoryTheory MeasureTheory
open scoped NNReal ENNReal

noncomputable section

/-- The characters of a topological group `G` with coefficients in `F`: the smooth
one-dimensional representations, i.e. the homomorphisms `χ : G →* Fˣ` with open kernel.
See more: casselman-admissible-representations, §2.1, unnumbered, p. 21.
Catalogue: nt-def-character-of-a-topological-group-2. -/
def smoothCharacters (G F : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field F] : Subgroup (G →* Fˣ) where
  carrier := {χ | IsOpen (χ.ker : Set G)}
  one_mem' := by simp only [Set.mem_ofPred_eq, MonoidHom.ker_one, Subgroup.coe_top, isOpen_univ]
  mul_mem' {χ ψ} hχ hψ := Subgroup.isOpen_mono (H₁ := χ.ker ⊓ ψ.ker)
    (fun g hg => by
      simp only [Subgroup.mem_inf, MonoidHom.mem_ker, MonoidHom.mul_apply] at hg ⊢
      rw [hg.1, hg.2, one_mul]) (by rw [Subgroup.coe_inf]; exact hχ.inter hψ)
  inv_mem' {χ} hχ := by
    have h : (χ⁻¹).ker = χ.ker := by
      ext g; simp only [MonoidHom.mem_ker, MonoidHom.inv_apply, inv_eq_one]
    simpa only [Set.mem_ofPred_eq, h] using hχ

/-- The unitary characters relative to `ε : F →+* F` (the source: an involution of `F`): the
characters `χ : G →* Fˣ` with `χ(g) · ε(χ(g)) = 1` for all `g`; for `F = ℂ` and `ε` complex
conjugation, the characters with `|χ(g)| = 1`.
See more: casselman-admissible-representations, §2.1, unnumbered, p. 21.
Catalogue: nt-def-unitary-character. -/
def unitaryCharacters (G F : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Field F] (ε : F →+* F) : Subgroup (G →* Fˣ) where
  carrier := {χ | χ ∈ smoothCharacters G F ∧ ∀ g, (χ g : F) * ε (χ g) = 1}
  one_mem' := ⟨one_mem _, fun g => by
    simp only [MonoidHom.one_apply, Units.val_one, map_one, mul_one]⟩
  mul_mem' {χ ψ} hχ hψ := ⟨mul_mem hχ.1 hψ.1, fun g => by
    simp only [MonoidHom.mul_apply, Units.val_mul, map_mul]
    rw [mul_mul_mul_comm, hχ.2 g, hψ.2 g, one_mul]⟩
  inv_mem' {χ} hχ := ⟨inv_mem hχ.1, fun g => by
    simp only [MonoidHom.inv_apply, Units.val_inv_eq_inv_val, map_inv₀]
    rw [← mul_inv, hχ.2 g, inv_one]⟩

namespace MeasureTheory.Measure

/-- A rational Haar measure: a Haar measure `μ` on `G` with `μ(H) ∈ ℚ` for some compact open
subgroup `H` (equivalently, for all: a statement).
See more: casselman-admissible-representations, §2.1, unnumbered (p. 20).
Catalogue: nt-def-rational-haar-measure. -/
def IsRationalHaar {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    (μ : Measure G) : Prop :=
  μ.IsHaarMeasure ∧ ∃ H : Subgroup G, IsOpen (H : Set G) ∧ IsCompact (H : Set G) ∧
    ∃ q : ℚ≥0, μ H = ((q : ℝ≥0) : ℝ≥0∞)

end MeasureTheory.Measure

namespace AlgebraicGeometry.AffineGroupScheme

variable {K : Type u} [Field K] {G : CommAlgCat.{u} K ⥤ GrpCat.{u}}
  [(G ⋙ forget GrpCat).IsCorepresentable]

/-- The composite `β·γ : G(K) → Kˣ → ℂˣ` of a rational character `γ ∈ X(G)` and a character
`β : Kˣ →* ℂˣ`.
See more: casselman-admissible-representations, §1.6, unnumbered.
Catalogue: nt-con-composite-complex-character-and-the-norm-of-a-rational-chara. -/
def compRationalCharacter (β : Kˣ →* ℂˣ) (γ : characterGroup G) : G.obj (.of K K) →* ℂˣ :=
  β.comp (γ.1 (.of K K))

/-- The norm (modulus) `|γ| = β·γ` of a rational character `γ`, `β = v` the absolute value:
`|γ|(g) = v(γ(g))`.
See more: casselman-admissible-representations, §1.6, unnumbered.
Catalogue: nt-con-composite-complex-character-and-the-norm-of-a-rational-chara. -/
def rationalCharacterNorm (v : AbsoluteValue K ℝ) (γ : characterGroup G) :
    G.obj (.of K K) →* ℂˣ :=
  compRationalCharacter (Units.map (Complex.ofRealHom.toMonoidHom.comp v.toMonoidHom)) γ

/-- `m = m(α)` is the dimension of the root space `g_α`: for some `b : Fin m → Lie(G)` the map
`c ↦ ∏ᵢ cᵢ • bᵢ` (the group law of `Lie(G)` is its addition) is a bijection `K^m → g_α`.
See more: casselman-admissible-representations, §1.6, unnumbered.
Catalogue: nt-def-rational-modulus-character-of-p. -/
def ClosedSubgroup.HasRootMultiplicity (S : ClosedSubgroup G) (α : characterGroup S.group)
    (m : ℕ) : Prop :=
  ∃ b : Fin m → lieAlgebra G,
    Function.Injective (fun c : Fin m → K => (List.ofFn fun i => c i • b i).prod) ∧
      Set.range (fun c : Fin m → K => (List.ofFn fun i => c i • b i).prod) = S.rootSpace α

end AlgebraicGeometry.AffineGroupScheme
