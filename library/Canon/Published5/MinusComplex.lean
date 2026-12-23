/-
The minus complex of a Heegaard diagram of a knot as a filtered chain complex.
-/
import Canon.Grid.Filtered
import Canon.HeegaardFloer.Holomorphic.KnotFiltered

/-!
# The minus complex of a doubly pointed diagram

A Heegaard diagram with two basepoints of a knot in the three-sphere has the minus complex `CFK⁻`:
the free module over `F₂[U]` on the points of `T_α ∩ T_β`, with the map `∂⁻` that counts holomorphic
disks of Maslov index one, a Maslov grading and the Alexander filtration.  The notion
`HeegaardFloer.IsKnotFilteredComplex` describes these data.  Here they are in addition a filtered
chain complex.

## Main definition

* `Published5.IsMinusComplex a b w z J K M A δ C F`: the gradings `M`, `A`, the differential `δ`,
  the Maslov pieces `C` and the levels `F` are the minus complex of the diagram of the knot `K`.
-/

open HeegaardFloer Metric

open scoped Manifold

namespace Published5

/-- The *minus complex* `CFK⁻(S, a, b, w, z)` over `F₂[U]` of a doubly pointed Heegaard diagram of
the knot `K` in the three-sphere, for a path `J` of almost complex structures on `Sym^d(S)`.

* Its data are those of the knot-filtered complex: it is the free module on the points of
  `T_α ∩ T_β`, with the differential `δ = ∂⁻` that counts the disks `φ` of Maslov index one with the
  powers `U^{n_w(φ)}`, the normalised Maslov and Alexander gradings `M` and `A` of the generators,
  the pieces `C` of Maslov grading and the levels `F` of the Alexander filtration.
* With these pieces and levels it is a filtered chain complex, in which `U` has degree `-2` and
  lowers the level by one: `∂⁻ ∘ ∂⁻ = 0`, and `∂⁻` lowers the Maslov grading by one and keeps the
  levels.

See more: manolescu-ozsvath-sarkar-combinatorial p.7 ; manolescu-ozsvath-sarkar-combinatorial p.8 ; ozsvath-szabo-knot-invariants p.13
Convention: one pair of basepoints and coefficients in `F₂`; `J` is generic in the sense of the knot-filtered complex; the levels `F` are over `F₂`, and the laws of a filtered chain complex are stated for the same levels over `F₂[U]`. -/
def IsMinusComplex {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S]
    [Nonempty S] {d : ℕ} (a b : Fin d → Set S) (w z : S)
    (J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x)
    (K : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1)
    (M A : ↥(torus a ∩ torus b) → ℤ)
    (δ : (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)) →ₗ[MvPolynomial (Fin 1)
      (ZMod 2)] (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (C : ℤ → AddSubgroup (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2)))
    (F : ℤ → Submodule (ZMod 2) (↥(torus a ∩ torus b) →₀ MvPolynomial (Fin 1) (ZMod 2))) :
    Prop :=
  IsKnotFilteredComplex a b w z J K M A δ C F ∧
    Grid.IsFilteredComplex (fun i : Fin 1 => Pi.single i (1 : ℚ)) C
      (alexanderLevel id fun x _ => A x) δ

end Published5
