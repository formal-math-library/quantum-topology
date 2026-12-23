import Canon.Skein.Stated.Basic
import Canon.Skein.Stated.Reduced

noncomputable section

open Set unitInterval

local notation "½" => (⟨1 / 2, by norm_num, by norm_num⟩ : I)

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {𝓝 : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

namespace ArcMarkedSurface

/-- Where the end `e` (`false`: `t = 0`, `true`: `t = 1`) of the 1-handle `k` at band coordinate `s`
attaches to a side of the square 0-handle. Handle `2i + j` (`j < 2`, `i < g`) uses the top slots
`4i + j`, `4i + j + 2` of `4g`, so `aᵢ` and `bᵢ` interleave; handle `2g + l` uses the adjacent
bottom slots `2l`, `2l + 1` of `2h`. In slot `m` of `N` the end fills `[(m + ¼)/N, (m + ¾)/N]`,
run up at `e = false` and down at `e = true`, so every band is untwisted (the surface is
orientable).
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered (Figure 12 and surrounding
text).
Catalogue: qt-con-handle-decomposition-of-a-marked-surface-with-boundary. -/
def handleAttachPos (g h k : ℕ) (e : Bool) (s : ℝ) : ℝ :=
  if k < 2 * g then
    (((4 * (k / 2) + k % 2 + cond e 2 0 : ℕ) : ℝ) + cond e (3 / 4 - s / 2) (1 / 4 + s / 2)) /
      (4 * g)
  else (((2 * (k - 2 * g) + cond e 1 0 : ℕ) : ℝ) + cond e (3 / 4 - s / 2) (1 / 4 + s / 2)) / (2 * h)

/-- A handle decomposition of the marked surface `Σ` (Müller, Figure 12): a 0-handle, an embedded
square `I × I` (top side `t = 1`, bottom side `t = 0`), and `2g + h` 1-handles, embedded bands
`I × I` (band coordinate `s`, core direction `t`) attached by their ends `t ∈ {0, 1}` at the slots
of `handleAttachPos` (`g` pairs on the top, `h` single handles on the bottom) and otherwise disjoint
from the 0-handle and from each other; together they cover `Σ`, and every marked edge lies on the
boundary of the 0-handle, off the 1-handles. `Σ` is then connected with `∂Σ ≠ ∅`; `g = h = 0` is
the disc.
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered (Figure 12 and surrounding
text).
Catalogue: qt-con-handle-decomposition-of-a-marked-surface-with-boundary. -/
structure HandleDecomposition (S : ArcMarkedSurface 𝓝 F) where
  /-- The number `g` of pairs of 1-handles (the genus of `Σ`). -/
  g : ℕ
  /-- The number `h` of single 1-handles (`∂Σ` has `h + 1` components). -/
  h : ℕ
  /-- The 0-handle. -/
  zeroHandle : C(I × I, F)
  /-- The 1-handles. -/
  oneHandle : Fin (2 * g + h) → C(I × I, F)
  zeroHandle_injective : Function.Injective zeroHandle
  oneHandle_injective : ∀ k, Function.Injective (oneHandle k)
  attach : ∀ k s (e : Bool), oneHandle k (s, cond e 1 0) = zeroHandle
    (projIcc 0 1 zero_le_one (handleAttachPos g h k e s), if (k : ℕ) < 2 * g then 1 else 0)
  interior_disjoint : ∀ k s t, 0 < t → t < 1 → oneHandle k (s, t) ∉ range zeroHandle ∧
    ∀ k' x, k' ≠ k → oneHandle k (s, t) ≠ oneHandle k' x
  cover : range zeroHandle ∪ ⋃ k, range (oneHandle k) = univ
  edge_mem : ∀ a t, (∃ x : I × I, (x.1 = 0 ∨ x.1 = 1 ∨ x.2 = 0 ∨ x.2 = 1) ∧
    zeroHandle x = S.edge a t) ∧ ∀ k, S.edge a t ∉ range (oneHandle k)

namespace HandleDecomposition

variable {S : ArcMarkedSurface 𝓝 F} (D : S.HandleDecomposition)

/-- The strands of the tangle `L` in the 1-handle `k`: the connected components of the part of the
core of `L` (the cores `{½} × I × {½}` of its arcs and `S¹ × {½} × {½}` of its closed components)
lying over the handle.
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered.
Catalogue: qt-def-link-in-standard-position-with-respect-to-a-handle-decomposi. -/
def strands (L : S.Tangle) (k : Fin (2 * D.g + D.h)) : Set (Set (F × Icc (-1 : ℝ) 1)) :=
  let X := ({x | ∃ a t, L.arc a (½, t, ½) = x} ∪ {x | ∃ c θ, L.link.toFun c (θ, ½, ½) = x}) ∩
    Prod.fst ⁻¹' range (D.oneHandle k)
  {C | ∃ x ∈ X, C = connectedComponentIn X x}

/-- The number of strands of `L` in the 1-handle `k`.
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered.
Catalogue: qt-def-complexity-of-a-link. -/
def strandCount (L : S.Tangle) (k : Fin (2 * D.g + D.h)) : ℕ := (D.strands L k).ncard

/-- Every strand of `L` in every 1-handle crosses it: an arc (the image of an injective path) from
over the side `t = 0` to over the side `t = 1`, hence homotopic to the core of the handle relative
to its attaching sides.
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered.
Catalogue: qt-def-link-in-standard-position-with-respect-to-a-handle-decomposi. -/
def HasCoreStrands (L : S.Tangle) : Prop :=
  ∀ k, ∀ C ∈ D.strands L k, ∃ γ : C(I, F × Icc (-1 : ℝ) 1), Function.Injective γ ∧ range γ = C ∧
    (γ 0).1 ∈ range (fun s => D.oneHandle k (s, 0)) ∧
      (γ 1).1 ∈ range (fun s => D.oneHandle k (s, 1))

/-- `L` is in standard position: its strands in the 1-handles cross them, and their total number is
minimal among the tangles isotopic to `L` whose strands cross the 1-handles.
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered.
Catalogue: qt-def-link-in-standard-position-with-respect-to-a-handle-decomposi. -/
def IsStandardPosition (L : S.Tangle) : Prop :=
  D.HasCoreStrands L ∧ ∀ L' : S.Tangle, L.Isotopic L' → D.HasCoreStrands L' →
    ∑ k, D.strandCount L k ≤ ∑ k, D.strandCount L' k

/-- The complexity of `L`: the sum over the handles `k` of the decomposition `D` of the number of
strands of `L` in handle `k` minus one, `∑ₖ (nₖ - 1)`, with truncated subtraction (a handle that
`L` does not meet counts `0`). It is meant for `L` in standard position.
See more: muller-skein-cluster-marked-surfaces, Appendix A, unnumbered.
Catalogue: qt-def-complexity-of-a-link. -/
def complexity (L : S.Tangle) : ℕ := ∑ k, (D.strandCount L k - 1)

end HandleDecomposition

end ArcMarkedSurface

/-- The boundary Cartan data of an `L`-algebra: a `k`-algebra `L` (Fock–Goncharov's `L_S`) with, for
each boundary component `α : ι`, an injective central embedding `k[ℤ^r] → L` of the regular
functions on the Cartan group `H = 𝔾ₘ^r` (character `e^χ = single χ 1`), the eigenvalues of the
quantum monodromy around `α`; distinct components are independent: for `α ≠ β` the map
`k[ℤ^r × ℤ^r] = L_α ⊗ L_β → L`, `e^(χ, μ) ↦ e^χ(α) e^μ(β)`, is injective (the products are
linearly independent). For a surface `ι` is `ConnectedComponents (𝓝.boundary F)`.
See more: fock-goncharov-quantum-dilogarithm, §6.2, prose (p. 48).
Catalogue: qt-def-central-subalgebra-attached-to-a-boundary-component. -/
structure BoundaryCartanEmbedding (k : Type*) [CommRing k] (r : ℕ) (ι L : Type*) [Ring L]
    [Algebra k L] where
  /-- The embedding `O(H) → L` of the boundary component `α`. -/
  monodromy : ι → AddMonoidAlgebra k (Fin r → ℤ) →ₐ[k] L
  injective : ∀ α, Function.Injective (monodromy α)
  central : ∀ α x y, Commute (monodromy α x) y
  independent : ∀ α β, α ≠ β → LinearIndependent k fun p : (Fin r → ℤ) × (Fin r → ℤ) =>
    monodromy α (AddMonoidAlgebra.single p.1 1) * monodromy β (AddMonoidAlgebra.single p.2 1)

variable (𝓝 F) in
/-- The boundary Cartan data of an `L`-algebra of the surface `F`, indexed by the boundary
components of `F`.
See more: fock-goncharov-quantum-dilogarithm, §6.2, prose (p. 48).
Catalogue: qt-def-central-subalgebra-attached-to-a-boundary-component. -/
abbrev SurfaceBoundaryCartanEmbedding (k : Type*) [CommRing k] (r : ℕ) (L : Type*) [Ring L]
    [Algebra k L] : Type _ :=
  BoundaryCartanEmbedding k r (ConnectedComponents (𝓝.boundary F)) L

namespace BoundaryCartanEmbedding

variable {k : Type*} [CommRing k] {r : ℕ} {ι L : Type*} [Ring L] [Algebra k L]
  (D : BoundaryCartanEmbedding k r ι L)

/-- The central subalgebra `L_α ⊆ L` of the boundary component `α`: the image of `O(H)`.
See more: fock-goncharov-quantum-dilogarithm, §6.2, prose (p. 48).
Catalogue: qt-def-central-subalgebra-attached-to-a-boundary-component. -/
def centralSubalgebra (α : ι) : Subalgebra k L := (D.monodromy α).range

/-- The antidiagonal subalgebra `L̃ ⊆ L` for the boundary components `γ₋, γ₊` (for `L = L_{S'}`,
`S'` cut from `S` along `γ`): the image of the antidiagonal subalgebra `k[{(χ, -χ)}]` of
`L_{γ₋} ⊗ L_{γ₊} = O(H × H)`, generated by `e^χ(γ₋) e^{-χ}(γ₊)`.
See more: fock-goncharov-quantum-dilogarithm, §6.2, prose (p. 48).
Catalogue: qt-def-antidiagonal-subalgebra-for-opposite-monodromies. -/
def antidiagonalSubalgebra (γm γp : ι) : Subalgebra k L :=
  Algebra.adjoin k {x | ∃ χ : Fin r → ℤ, x = D.monodromy γm (AddMonoidAlgebra.single χ 1) *
    D.monodromy γp (AddMonoidAlgebra.single (-χ) 1)}

end BoundaryCartanEmbedding
