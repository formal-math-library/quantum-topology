import Canon.RepresentationTheory.Smooth.Admissible
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.RepresentationTheory.Character
import Mathlib.RepresentationTheory.Continuous.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension

open MeasureTheory

variable {G : Type*} [Group G]

namespace Representation

/-- A representation of a topological group `G` on a topological vector space `V` is continuous if
the action map `G × V → V`, `(g, v) ↦ ρ(g) v`, is jointly continuous. A finite-dimensional
representation `(π, V)` of a compact group is a `ρ : Representation ℂ G V` with `V`
finite-dimensional (with its unique Hausdorff vector-space topology) and `ρ.IsContinuous`.
See more: clay-harmonic-analysis-trace-formula, §1.1, unnumbered.
See more: frenkel-langlands-loop-groups, §1.1.2, unnumbered.
Catalogue: nt-def-representation-of-a-topological-group. -/
def IsContinuous [TopologicalSpace G] {k V : Type*} [CommSemiring k] [AddCommMonoid V]
    [Module k V] [TopologicalSpace V] (ρ : Representation k G V) : Prop :=
  Continuous fun p : G × V => ρ p.1 p.2

variable [MeasurableSpace G] {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  [FiniteDimensional ℂ V]

/-- The action of the group algebra on a finite-dimensional representation:
`π(f) = ∫_G f(g) π(g) dg`, the integral taken in the operators on `V`, so that
`π(f) v = ∫_G f(g) π(g) v dg`. Defined for every `f : G → ℂ` (the Bochner integral is `0` when
`f` is not integrable).
See more: clay-harmonic-analysis-trace-formula, §1.2, unnumbered.
Catalogue: nt-def-representation-of-a-group-extended-to-its-group-algebra. -/
noncomputable def integratedForm (ρ : Representation ℂ G V) (μ : Measure G) (f : G → ℂ) :
    V →ₗ[ℂ] V :=
  ((∫ g, f g • LinearMap.toContinuousLinearMap (ρ g) ∂μ : V →L[ℂ] V) : V →ₗ[ℂ] V)

/-- The character on the group algebra: `Θ_π(f) = tr π(f)`. The character on the group,
`Θ_π(g) = tr π(g)`, is Mathlib's `Representation.character`.
See more: clay-harmonic-analysis-trace-formula, §1.3, unnumbered.
Catalogue: nt-def-character-of-a-representation. -/
noncomputable def integratedCharacter (ρ : Representation ℂ G V) (μ : Measure G) (f : G → ℂ) :
    ℂ :=
  LinearMap.trace ℂ V (ρ.integratedForm μ f)

end Representation

namespace ContinuousMap

/-- Convolution in the group algebra `C(G)` of a compact group:
`(f₁ * f₂)(x) = ∫_G f₁(x g⁻¹) f₂(g) dg`, a continuous function again. `C(G)` is the complex
vector space `C(G, ℂ)` of Mathlib with this product.
See more: clay-harmonic-analysis-trace-formula, §1.2, unnumbered.
Catalogue: nt-def-group-algebra. -/
noncomputable def groupConvolution [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsFiniteMeasure μ] (f₁ f₂ : C(G, ℂ)) :
    C(G, ℂ) where
  toFun x := ∫ g, f₁ (x * g⁻¹) * f₂ g ∂μ
  continuous_toFun := by
    let F : C(G, C(G, ℂ)) :=
      ContinuousMap.curry ⟨fun p : G × G => f₁ (p.1 * p.2⁻¹) * f₂ p.2, by fun_prop⟩
    refine ((continuous_integral (μ := μ)).comp
      ((ContinuousMap.toLp (E := ℂ) 1 μ ℂ).continuous.comp F.continuous)).congr fun x => ?_
    exact integral_congr_ae (ContinuousMap.coeFn_toLp (E := ℂ) (p := 1) (𝕜 := ℂ) μ (F x))

/-- The action of `G × G` on `C(G)`: `((g₁, g₂) φ)(x) = φ(g₁⁻¹ x g₂)`.
See more: clay-harmonic-analysis-trace-formula, §1.7, unnumbered.
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
noncomputable def biregular [TopologicalSpace G] [IsTopologicalGroup G] :
    Representation ℂ (G × G) C(G, ℂ) where
  toFun g := (compRightAlgHom ℂ ℂ ⟨fun x => g.1⁻¹ * x * g.2, by fun_prop⟩).toLinearMap
  map_one' := by ext; simp
  map_mul' g h := by ext; simp [mul_assoc]

end ContinuousMap

namespace Representation

/-- The `ρ`-finite vectors: those `w` whose translates `ρ(g) w` span a finite-dimensional
subspace (equivalently, `w` generates a finite-dimensional subrepresentation).
See more: clay-harmonic-analysis-trace-formula, §1.7, unnumbered.
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
def finiteVectors {k H W : Type*} [Field k] [Monoid H] [AddCommGroup W] [Module k W]
    (ρ : Representation k H W) : Submodule k W where
  carrier := {w | FiniteDimensional k (Submodule.span k (Set.range fun h => ρ h w))}
  zero_mem' := Submodule.finiteDimensional_of_le (S₂ := ⊥)
    (Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; simp))
  add_mem' {v w} hv hw := by
    have : FiniteDimensional k (Submodule.span k (Set.range fun h => ρ h v)) := hv
    have : FiniteDimensional k (Submodule.span k (Set.range fun h => ρ h w)) := hw
    refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span k (Set.range fun h => ρ h v) ⊔
      Submodule.span k (Set.range fun h => ρ h w)) (Submodule.span_le.2 ?_)
    rintro _ ⟨h, rfl⟩
    dsimp only
    rw [map_add]
    exact Submodule.add_mem_sup (Submodule.subset_span (Set.mem_range_self (f := fun h => ρ h v) h))
      (Submodule.subset_span (Set.mem_range_self (f := fun h => ρ h w) h))
  smul_mem' c w hw := by
    have : FiniteDimensional k (Submodule.span k (Set.range fun h => ρ h w)) := hw
    refine Submodule.finiteDimensional_of_le
      (S₂ := Submodule.span k (Set.range fun h => ρ h w)) (Submodule.span_le.2 ?_)
    rintro _ ⟨h, rfl⟩
    dsimp only
    rw [map_smul]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (Set.mem_range_self (f := fun h => ρ h w) h))

/-- The matrix coefficient `f_{v*,v}(g) = ⟨v*, g v⟩` of `ρ`.
See more: clay-harmonic-analysis-trace-formula, §1.10, unnumbered.
Catalogue: nt-def-matrix-coefficient-2. -/
def matrixCoeff {k V : Type*} [CommSemiring k] [AddCommMonoid V] [Module k V]
    (ρ : Representation k G V) (vstar : Module.Dual k V) (v : V) : G → k :=
  fun g => vstar (ρ g v)

/-- The matrix coefficient `f_{v,v*}(g) = ⟨g v*, v⟩` of the contragredient `ρ*`.
See more: clay-harmonic-analysis-trace-formula, §1.10, unnumbered.
Catalogue: nt-def-matrix-coefficient-2. -/
def dualMatrixCoeff {k V : Type*} [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k G V) (v : V) (vstar : Module.Dual k V) : G → k :=
  fun g => ρ.dual g vstar v

end Representation

namespace ContinuousMap

/-- `C(G)_0`: the left and right `G`-finite continuous functions, those `φ ∈ C(G)` whose
translates `x ↦ φ(g₁⁻¹ x g₂)` span a finite-dimensional space.
See more: clay-harmonic-analysis-trace-formula, §1.7, unnumbered.
Catalogue: nt-def-left-and-right-g-finite-continuous-functions-c-g-0. -/
noncomputable def gFinite (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Submodule ℂ C(G, ℂ) :=
  (biregular (G := G)).finiteVectors

end ContinuousMap

section L2

variable [MeasurableSpace G] [MeasurableMul G] (μ : Measure G) [μ.IsMulLeftInvariant]
  [μ.IsMulRightInvariant]

/-- The regular representation of `G × G` on `L²(G)`: `((g₁, g₂) φ)(x) = φ(g₁⁻¹ x g₂)`, by
isometries (unitary operators) of `L²(G, μ)` for a bi-invariant measure `μ`.
See more: clay-harmonic-analysis-trace-formula, §1.4, unnumbered.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
noncomputable def regularRepresentation : ContRepresentation ℂ (G × G) (Lp ℂ 2 μ) :=
  .ofMonoidHom
  { toFun g := (Lp.compMeasurePreservingₗᵢ ℂ (fun x => g.1⁻¹ * x * g.2)
      ((measurePreserving_mul_right μ g.2).comp
        (measurePreserving_mul_left μ g.1⁻¹))).toContinuousLinearMap
    map_one' := ContinuousLinearMap.ext fun φ => by
      have (f : G → G) hf (h : f = id) : Lp.compMeasurePreserving (E := ℂ) (p := 2) f hf φ = φ :=
        by subst h; exact Lp.compMeasurePreserving_id_apply φ
      exact this _ _ (funext fun x => by simp)
    map_mul' g h := ContinuousLinearMap.ext fun φ => by
      have (f : G → G) hf (e : f = (fun x => h.1⁻¹ * x * h.2) ∘ (fun x => g.1⁻¹ * x * g.2)) :
          Lp.compMeasurePreserving (E := ℂ) (p := 2) f hf φ = Lp.compMeasurePreserving _
            ((measurePreserving_mul_right μ g.2).comp (measurePreserving_mul_left μ g.1⁻¹))
            (Lp.compMeasurePreserving _ ((measurePreserving_mul_right μ h.2).comp
              (measurePreserving_mul_left μ h.1⁻¹)) φ) := by
        subst e; exact Lp.compMeasurePreserving_comp_apply φ _ _
      exact this _ _ (funext fun x => by simp [mul_assoc]) }

/-- The `C(G) ⊗ C(G)`-module structure of `L²(G)`: `f₁ ⊗ f₂` acts by the integrated form
`φ ↦ ∫∫ f₁(g₁) f₂(g₂) ((g₁, g₂) φ) dg₁ dg₂` of the regular representation. The integral is the
strong one: for each `φ` a Bochner integral in `L²(G, μ)` against `μ × μ` (in operator norm the
integrand is not measurable on a non-discrete group). It is `0` at `φ` when the integrand is not
integrable there.
See more: clay-harmonic-analysis-trace-formula, §1.4, unnumbered.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
noncomputable def regularBimoduleAction [SFinite μ] (f₁ f₂ : G → ℂ) (φ : Lp ℂ 2 μ) :
    Lp ℂ 2 μ :=
  ∫ p, (f₁ p.1 * f₂ p.2) • regularRepresentation μ p φ ∂(μ.prod μ)

end L2

/-- The kernel `K(x, y) = ∫_G f₁(g) f₂(x⁻¹ g y) dg` of the operator by which `f₁ ⊗ f₂` acts on
`L²(G)`.
See more: clay-harmonic-analysis-trace-formula, §1.4, unnumbered.
Catalogue: nt-def-regular-representation-on-l-2-g. -/
noncomputable def regularKernel [MeasurableSpace G] (μ : Measure G) (f₁ f₂ : G → ℂ) (x y : G) :
    ℂ :=
  ∫ g, f₁ g * f₂ (x⁻¹ * g * y) ∂μ

/-- The orbital integral `f̃(g) = ∫_G f(x⁻¹ g x) dx`, the integral of `f` over the conjugacy class
of `g`.
See more: clay-harmonic-analysis-trace-formula, §1.6, unnumbered (eq. 1.6.3).
Catalogue: nt-def-orbital-integral-4. -/
noncomputable def orbitalIntegral [MeasurableSpace G] (μ : Measure G) (f : G → ℂ) : G → ℂ :=
  fun g => ∫ x, f (x⁻¹ * g * x) ∂μ
