import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree
import Mathlib.Algebra.Lie.Basic
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Topology.ContinuousMap.Defs

universe u

namespace groupCohomology

variable {k G : Type u} [CommRing k] [Group G]

/-- The `k`-linear extension `u : k[G] → A` of a 1-cocycle `u : G → A`,
`u(Σ nᵢ gᵢ) = Σ nᵢ u(gᵢ)`; it satisfies `u(ab) = ε(b) u(a) + φ(a) u(b)` for `a, b ∈ k[G]`, with
`ε` the augmentation. Goldman takes `k = ℤ` and `G = Π` free; the construction is the same for
every commutative ring and group.
See more: goldman-symplectic-nature, §3.4, unnumbered, prose.
Catalogue: qt-con-linear-extension-of-a-cocycle-on-a-free-group-to-its-group-r. -/
noncomputable def cocycles₁.linearExtension {A : Rep.{u} k G} (u : cocycles₁ A) :
    MonoidAlgebra k G →ₗ[k] A :=
  Finsupp.linearCombination k (u : G → A) ∘ₗ (MonoidAlgebra.coeffLinearEquiv k).toLinearMap

section LieCup

variable {L : Type*} [LieRing L] [LieAlgebra k L]

/-- The cup product of inhomogeneous cochains with the Lie bracket of `𝔤` as coefficient pairing:
`(α ∪ β)(g₁,…,g_{p+q}) = ⁅α(g₁,…,g_p), (g₁⋯g_p)·β(g_{p+1},…,g_{p+q})⁆`, for `G` acting on `𝔤`
through `ρ` (for Goldman, `ρ = Ad ∘ φ`). There is no factor: in degrees `(1, 1)` it is
`(x, y) ↦ ⁅α(x), ρ(x) β(y)⁆`.

Goldman (§1.4, p. 206) describes the cup product of a cochain `u` with itself, with the same
letter in both entries of the bracket. This declaration is the cochain-level product named at
the end of that passage. It is not the printed cochain: the cochain of (1.6) and of the display
carries the factor ½, and is one half of `lieCup ρ u u` in degrees `(1, 1)` (`u` read as a
1-cochain; a half exists where 2 is invertible in `k`, and `k` here is any commutative ring).
See more: Goldman, *The symplectic nature of fundamental groups of surfaces*, §1.4, pp. 205-206,
eqs. (1.5)-(1.6) and surrounding prose.
Catalogue: qt-con-cup-product-with-lie-bracket-coefficients. -/
def lieCup (ρ : Representation k G L) {p q : ℕ} (α : (Fin p → G) → L) (β : (Fin q → G) → L) :
    (Fin (p + q) → G) → L := fun g =>
  ⁅α (fun i => g (Fin.castAdd q i)),
    ρ (List.ofFn fun i : Fin p => g (Fin.castAdd q i)).prod (β fun j => g (Fin.natAdd p j))⁆

end LieCup

end groupCohomology

namespace groupHomology

variable {G X : Type*} [Group G] [MulAction G X]

/-- The orbit simplex of the bar simplex `(g₁,…,g_k)` at the basepoint `z₀`: the vertices
`z₀, g₁z₀, g₁g₂z₀, …, g₁⋯g_k z₀`, i.e. the orbit of `z₀` under the homogeneous simplex
`[1, g₁, g₁g₂, …, g₁⋯g_k]` of `Eπ`.
See more: goldman-symplectic-nature, §2.6, unnumbered.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
def barVertices (z₀ : X) {k : ℕ} (g : Fin k → G) : Fin (k + 1) → X :=
  fun i => Fin.partialProd g i • z₀

variable [TopologicalSpace X]

/-- A straightening of a space `X` with an action of a group `G`: it fills every list of points
`v₀, …, vₙ` of `X` by a singular `n`-simplex with these vertices, so that
* the `i`-th face of the simplex filling `v₀, …, vₙ` fills the list without `vᵢ`;
* the simplex filling `g v₀, …, g vₙ` is the translate by `g` of the one filling `v₀, …, vₙ`.
The geodesic simplices of the hyperbolic plane are one. The two laws say that the simplices fit
together to an equivariant map to `X` from the complex whose simplices are the lists of elements of
`G`.
See more: goldman-symplectic-nature, §2.6, unnumbered.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
structure Straightening (G X : Type*) [Group G] [MulAction G X] [TopologicalSpace X] where
  /-- The simplex filling the points `v₀, …, vₙ`. -/
  toFun : (n : ℕ) → (Fin (n + 1) → X) → C(stdSimplex ℝ (Fin (n + 1)), X)
  /-- The `i`-th vertex of the simplex filling `v` is `vᵢ`. -/
  vertex : ∀ (n : ℕ) (v : Fin (n + 1) → X) (i : Fin (n + 1)), toFun n v (stdSimplex.vertex i) = v i
  /-- The faces of a filled simplex are the filled faces. -/
  face : ∀ (n : ℕ) (v : Fin (n + 2) → X) (i : Fin (n + 2)) (t : stdSimplex ℝ (Fin (n + 1))),
    toFun (n + 1) v (stdSimplex.map i.succAbove t) = toFun n (v ∘ i.succAbove) t
  /-- The translate of a filled simplex fills the translated points. -/
  smul : ∀ (g : G) (n : ℕ) (v : Fin (n + 1) → X) (t : stdSimplex ℝ (Fin (n + 1))),
    toFun n (g • v) t = g • toFun n v t

/-- The singular chain of a bar chain: `Σ nᵢ (g₁ⁱ,…,g_kⁱ) ↦ Σ nᵢ σ[z₀, g₁ⁱz₀, …, g₁ⁱ⋯g_kⁱz₀]`,
each orbit simplex filled by the straightening `σ`, whose `j`-th vertex is `g₁ⁱ⋯g_jⁱ z₀`. For
`M = H/Γ`, `σ` the geodesic straightening and `c = Σ (aᵢ, bᵢ)` a bar 2-cycle representing `[M]`,
the image is Goldman's `c_{z₀} = Σ σ[z₀, aᵢz₀, aᵢbᵢz₀]`, a chain in `H` whose image in `M` is a
cycle.
See more: goldman-symplectic-nature, §2.6, unnumbered.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
noncomputable def barToSingular (σ : Straightening G X) (z₀ : X) (k : ℕ) :
    ((Fin k → G) →₀ ℤ) →+ (C(stdSimplex ℝ (Fin (k + 1)), X) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom fun g => σ.toFun k (barVertices z₀ g)

end groupHomology
