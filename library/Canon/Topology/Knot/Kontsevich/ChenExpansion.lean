import Canon.Topology.Knot.Kontsevich.AssociatorFormula
import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

noncomputable section

open scoped Manifold ContDiff

namespace NoncommPowerSeries

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] (m : ℕ)

/-- The `ℝ⟨⟨X₁, …, Xₘ⟩⟩`-valued 1-forms `α = ∑ᵢ αᵢ Xᵢ + ∑_{i,j} α_{ij} XᵢXⱼ + ⋯` on the smooth
manifold `M`: families `(α_w)_w` of smooth 1-forms indexed by the words `w` in `X₁, …, Xₘ`, whose
coefficient at the empty word vanishes (the sum starts with the linear terms).
See more: cdm-vassiliev-book, §12.1.10, unnumbered (p. 357).
Catalogue: qt-def-rhhx1-xmii-valued-1-form. -/
def oneForms : Submodule ℝ
    (FreeMonoid (Fin m) → Cₛ^∞⟮I; E →L[ℝ] ℝ, fun x : M ↦ TangentSpace I x →L[ℝ] ℝ⟯) :=
  LinearMap.ker (LinearMap.proj 1)

variable {I M m}

/-- The linear part `∑ᵢ αᵢ Xᵢ` of an `ℝ⟨⟨X₁, …, Xₘ⟩⟩`-valued 1-form `α`: the form keeping the
coefficients of the one-letter words `Xᵢ` and replacing every other coefficient by `0`.
See more: cdm-vassiliev-book, §12.1.10, unnumbered (p. 357).
Catalogue: qt-def-rhhx1-xmii-valued-1-form. -/
def linearPart : oneForms I M m →ₗ[ℝ] oneForms I M m where
  toFun α := ⟨fun w => if w.length = 1 then α.1 w else 0,
    LinearMap.mem_ker.mpr <| by
      simp only [LinearMap.proj_apply, FreeMonoid.length_one, zero_ne_one, ↓reduceIte]⟩
  map_add' α β := Subtype.ext <| funext fun w => by
    by_cases hw : w.length = 1 <;>
      simp only [hw, ↓reduceIte, Submodule.coe_add, Pi.add_apply, add_zero]
  map_smul' c α := Subtype.ext <| funext fun w => by
    by_cases hw : w.length = 1 <;>
      simp only [hw, ↓reduceIte, SetLike.val_smul, Pi.smul_apply, RingHom.id_apply, smul_zero]

end NoncommPowerSeries

/-- An admissible subalgebra for Chen's expansion, relative to an `ℝ`-algebra `Λ` with degree-`k`
parts `𝒜 k` and differential `d` (for the de Rham algebra `ΛM` of a manifold, `𝒜 k = Ωᵏ(M)`):
a graded subalgebra `A` stable under `d` such that (1) `H*(A) → H*(Λ)` is an isomorphism in every
degree, and (2) every class of `H*(Λ)` has a closed representative in a graded subspace `H ⊆ A`
mapping isomorphically onto `H*(Λ)`, with `A = H ⊕ A''` for a graded, `d`-stable two-sided
ideal `A''` of `A`.
See more: cdm-vassiliev-book, §12.1.10, unnumbered (p. 357).
Catalogue: qt-def-admissible-dga-subalgebra-for-the-chen-expansion. -/
structure ChenAdmissibleSubalgebra {Λ : Type*} [Ring Λ] [Algebra ℝ Λ] (𝒜 : ℕ → Submodule ℝ Λ)
    (d : Λ →ₗ[ℝ] Λ) where
  /-- The subalgebra `A`. -/
  toSubalgebra : Subalgebra ℝ Λ
  /-- The subspace `H ≅ H*(Λ)` of closed representatives of the cohomology classes. -/
  harmonic : Submodule ℝ Λ
  /-- The ideal `A''` complementary to `H` in `A`. -/
  complement : Submodule ℝ Λ
  /-- `A` is a differential subalgebra. -/
  d_mem : ∀ a ∈ toSubalgebra, d a ∈ toSubalgebra
  /-- `A` is graded: it is spanned by its homogeneous elements. -/
  le_iSup_inf : Subalgebra.toSubmodule toSubalgebra ≤
    ⨆ k, Subalgebra.toSubmodule toSubalgebra ⊓ 𝒜 k
  /-- (1), injectivity on cohomology: an element of `A` exact in `Λ` is exact in `A`. -/
  exists_primitive : ∀ a ∈ toSubalgebra, a ∈ LinearMap.range d → ∃ b ∈ toSubalgebra, d b = a
  /-- (2) The representatives are closed. -/
  harmonic_le_ker : harmonic ≤ LinearMap.ker d
  /-- (2) `H` is graded. -/
  harmonic_le_iSup_inf : harmonic ≤ ⨆ k, harmonic ⊓ 𝒜 k
  /-- (2) Every closed degree-`k` element is cohomologous to a degree-`k` element of `H`. -/
  exists_harmonic : ∀ k, ∀ x ∈ 𝒜 k, d x = 0 → ∃ h ∈ harmonic ⊓ 𝒜 k, x - h ∈ LinearMap.range d
  /-- (2) `H → H*(Λ)` is injective: an exact element of `H` is zero. -/
  eq_zero_of_mem_range : ∀ h ∈ harmonic, h ∈ LinearMap.range d → h = 0
  /-- (2) `A = H + A''`. -/
  sup_eq : harmonic ⊔ complement = Subalgebra.toSubmodule toSubalgebra
  /-- (2) The sum `H + A''` is direct. -/
  disjoint : Disjoint harmonic complement
  /-- (2) `A''` is graded: `A = H ⊕ A''` is a decomposition of the graded algebra `A`, so the
  projection `A → H ≅ H*(Λ)` along `A''` preserves degree. -/
  complement_le_iSup_inf : complement ≤ ⨆ k, complement ⊓ 𝒜 k
  /-- (2) `A''` is stable under `d` (an ideal of the differential graded algebra `A`), so that
  `A/A''` carries a differential and `A → A/A'' ≅ H*(Λ)` is a map of differential algebras. -/
  d_mem_complement : ∀ a ∈ complement, d a ∈ complement
  /-- (2) `A''` is a left ideal of `A`. -/
  mul_mem_left : ∀ a ∈ toSubalgebra, ∀ b ∈ complement, a * b ∈ complement
  /-- (2) `A''` is a right ideal of `A`. -/
  mul_mem_right : ∀ a ∈ toSubalgebra, ∀ b ∈ complement, b * a ∈ complement
