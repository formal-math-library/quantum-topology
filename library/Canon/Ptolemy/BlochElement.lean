/-
The element of the extended pre-Bloch group of a point of a Ptolemy variety.
-/
import Canon.Ptolemy.CollapseSigns
import Canon.RingTheory.KTheory.ExtendedBloch

/-!
# The element of a Ptolemy assignment in the extended pre-Bloch group

Logarithms of the numbers of a Ptolemy assignment, equal at identified points, give a flattening
in every subsimplex, by the Ptolemy relation; the element of the assignment is their sum, each
tetrahedron counted with its orientation sign.

## Main definitions

* `Ptolemy.IsLogarithm g c ℓ`: logarithms of an assignment, equal at identified points.
* `Ptolemy.blochElement`: the element of a point, the sum of the flattenings with the orientation
  signs of the tetrahedra.
-/

noncomputable section

open scoped Manifold

universe u v

namespace Ptolemy

variable {τ : Type u} (g : TetrahedralGluing τ) {n : ℕ}

/-- The numbers `ℓ` are a lift of the assignment `c` on the glued complex to logarithms: one
logarithm for each point of the complex, so the same value at points that a face pairing
identifies.

See more: gtz-complex-volume-sl p.6
See more: gtz-complex-volume-sl p.41
See more: gtz-complex-volume-sl p.26
Convention: a lift on the complex takes one logarithm at each of its points, the same for identified points, as p.41 of the source asks; `c` may be any assignment, the source's case being a point of the Ptolemy variety. -/
def IsLogarithm (c ℓ : τ → Index n → ℂ) : Prop :=
  (∀ t p, Complex.exp (ℓ t p) = c t p) ∧
    ∀ (f : τ × Fin 4) (p q : Index n), p.1 f.2 = 0 →
      (∀ k, q.1 (g.vertexMap f k) = p.1 k) → ℓ f.1 p = ℓ (g.partner f).1 q

/-- The flattening of the subsimplex `α` of the tetrahedron `t`:
`(ℓ₀₃ + ℓ₁₂ - ℓ₀₂ - ℓ₁₃, ℓ₀₁ + ℓ₂₃ - ℓ₀₂ - ℓ₁₃)`. -/
def flattening {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ) (t : τ)
    (α : SubsimplexIndex n) : ExtendedBloch.Cover :=
  ⟨(ℓ t (α.point 0 3 (by decide)) + ℓ t (α.point 1 2 (by decide)) -
        ℓ t (α.point 0 2 (by decide)) - ℓ t (α.point 1 3 (by decide)),
      ℓ t (α.point 0 1 (by decide)) + ℓ t (α.point 2 3 (by decide)) -
        ℓ t (α.point 0 2 (by decide)) - ℓ t (α.point 1 3 (by decide))), by
    simp only [Complex.exp_sub, Complex.exp_add, hℓ.1]
    have h₁ := hc.2.1 t (α.point 0 2 (by decide))
    have h₂ := hc.2.1 t (α.point 1 3 (by decide))
    field_simp
    linear_combination hc.2.2.2 t α⟩

/-- The element `λ(c^t)` of a single tetrahedron `t`: the sum of the flattenings of its
subsimplices. -/
def simplexElement {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n) (hℓ : IsLogarithm g c ℓ)
    (t : τ) : ExtendedBloch.PreBlochGroup :=
  ∑ α : SubsimplexIndex n,
    ExtendedBloch.PreBlochGroup.mk (Finsupp.single (flattening g hc hℓ t α) 1)

/-- A point of the Ptolemy variety shows that the face pairings keep the orders of the vertices. -/
theorem _root_.Supplements.isOrdered_of_mem_variety {c : τ → Index n → ℂ} (hc : c ∈ variety g n) :
    g.IsOrdered :=
  hc.1

/-- The element `λ(c)` of the extended pre-Bloch group of a point `c` of the Ptolemy variety of the
closed 3-cycle `g`, for logarithms `ℓ` of `c`: the sum over the tetrahedra `t` of the flattenings of
all subsimplices of `t`, each tetrahedron counted with its sign `ε t`. The sign says whether the
orientation of `t` by the order of its vertices agrees with that of the oriented 3-manifold `M`,
which by `h` gives `g` when its boundary components are collapsed. The face pairings of `g` keep the
order of the vertices: a point of the variety shows this, so the last argument may be left out.

See more: gtz-complex-volume-sl p.6
See more: gtz-complex-volume-sl p.20
See more: gtz-complex-volume-sl p.15
Convention: the orientation of K enters by its signs ε_i alone, those of `Ptolemy.HasCollapseSigns`; the face pairings keep the orders of the vertices, since `c` is a point of the variety. -/
def blochElement [Fintype τ] {M : Type v} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) 1 M]
    {o : Manifold.Orientation (𝓡∂ 3) M} {h : g.space ≃ₜ BoundaryCollapse M} {ε : τ → ℤ}
    (_hε : HasCollapseSigns o g h ε) {c ℓ : τ → Index n → ℂ} (hc : c ∈ variety g n)
    (hℓ : IsLogarithm g c ℓ) (_hg : g.IsOrdered := Supplements.isOrdered_of_mem_variety g hc) :
    ExtendedBloch.PreBlochGroup :=
  ∑ t, ε t • simplexElement g hc hℓ t

end Ptolemy

end
