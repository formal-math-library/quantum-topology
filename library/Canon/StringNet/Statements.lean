/-
The ground space of the Levin–Wen model, string nets and the Turaev–Viro state space.
-/
import Canon.BordismPresentation.StringNet.Operators
import Canon.TensorCat.SphericalFusion

/-!
# The ground space of the Levin–Wen model, string nets and the Turaev–Viro space

For a spherical fusion category `C` over an algebraically closed field `k` of characteristic
zero and a cell decomposition `Δ` of a closed oriented surface `Σ`, the Turaev–Viro state space
`H(Σ, Δ)` is mapped to the string-net space of the surface without the vertices of `Δ` by the
map `π_Δ`, which colours the dual graph. String nets are arbitrary coloured graphs on the
surface modulo the null combinations of all embedded discs.

* `StringNet.bijective_dualGraphMap_and_groundSpace_and_comp_cylinderOperator`: Theorem 3.9,
  Lemmas 5.2–5.4 and Theorem 5.1 of Kirillov.
-/

universe w v u t s

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat BordismPresentation.StringNet Set
open scoped Manifold

/-- **The ground space of the Levin–Wen model is the string-net space and the Turaev–Viro
space** (Kirillov, Theorem 3.9, Lemmas 5.2–5.4 and Theorem 5.1). Let `k` be an algebraically
closed field of characteristic zero and `C` a spherical fusion category over `k`, with square
roots `r i` of the dimensions of the simple objects, the same for `i` and its dual, and a square
root `Dg` of the sum of their squares. Let `Δ` be a cell decomposition of a closed oriented
surface `S`, with combinatorics `M`, an orientation `o` of the edges and first sides `base`.
Then there are the map `π = π_Δ` from the state space to the string-net space of the surface
without the vertices of `Δ` and on that space the operators `B p` of the vertices, and:

1. `π` is bijective;
2. the `B p` are idempotent and commute, `π` carries the state sum `A` of the cylinder to their
   product, in any order, and the vectors fixed by every `B p` are the image under `π` of the
   range of `A`, the Turaev–Viro space;
3. the map induced by the inclusion of the punctured surface in the surface is bijective from
   these vectors onto the string-net space of the surface;
4. for every cell decomposition `Δ'` of the same surface there is exactly one state-sum
   operator `f` of the cylinder from `Δ` to `Δ'`, and with `ρ` the map `π` followed by that
   inclusion and divided by `Dg` for every vertex, `ρ' ∘ f = ρ`; in particular `ρ ∘ A = ρ`;
5. Theorem 3.9 for every finite set `P` of points of the surface: on the string-net space of
   the surface without `P` the operators of the points of `P` exist, are idempotent and commute,
   and the inclusion is bijective from the vectors they all fix onto that of the surface.

Catalogue: qt-thm-levin-wen-ground-space-is-the-string-net-space
Convention: piecewise-linear surfaces, as in the source; Δ is a drawn combinatorial map, whose edge orientations and first sides only fix how H(Σ, Δ) is written; f is Z(Σ × I) on a stack of move layers, proved independent of the stack; r(1) may be -1.
First proved or stated (we believe): Kirillov (2011), String-net model of Turaev-Viro invariants. -/
theorem bijective_dualGraphMap_and_groundSpace_and_comp_cylinderOperator
    {k : Type w} [Field k] [IsAlgClosed k] [CharZero k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C]
    [IsSphericalFusion k C]
    (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
      ∀ i, r (SimpleClass.dual k i) = r i})
    (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
      ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
    {S : Type s} [TopologicalSpace S] [T2Space S] [ChartedSpace ℂ S]
    [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] (σ : SurfaceOrientation S)
    {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F)
    (o : {o : D → Bool // ∀ d, o (M.flip d) = !o d})
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (Δ : CellDecomposition σ M base) :
    (∃ (π : stateSpace k C M o base →ₗ[k] NetSpace k C σ (range Δ.point)ᶜ)
        (B : V → Module.End k (NetSpace k C σ (range Δ.point)ᶜ)),
        IsDualGraphMap k Δ o r π ∧ (∀ p, IsPlaquette k (range Δ.point) (Δ.point p) (B p)) ∧
        Function.Bijective π ∧
        ((∀ p, IsIdempotentElem (B p)) ∧ (∀ p q, Commute (B p) (B q)) ∧
          (∀ L : List V, L.Nodup → (∀ p, p ∈ L) →
            π ∘ₗ cylinderStateSum k M o base r = (L.map B).prod ∘ₗ π) ∧
          ⨅ p, LinearMap.ker (B p - 1) =
            (LinearMap.range (cylinderStateSum k M o base r)).map π) ∧
        Function.Bijective (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ
          (⨅ p, LinearMap.ker (B p - 1)).subtype) ∧
        (Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)) ∘ₗ
            cylinderStateSum k M o base r =
          Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π) ∧
        ∀ {D' V' E' F' : Type t} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
          (o' : {o : D' → Bool // ∀ d, o (M'.flip d) = !o d})
          (base' : {b : F' → D' // ∀ f, M'.face (b f) = f})
          (Δ' : CellDecomposition σ M' base'),
          (∃! f, IsCylinderOperator k r Dg Δ o Δ' o' f) ∧
          ∀ f, IsCylinderOperator k r Dg Δ o Δ' o' f →
            ∀ π' : stateSpace k C M' o' base' →ₗ[k] NetSpace k C σ (range Δ'.point)ᶜ,
              IsDualGraphMap k Δ' o' r π' →
              (Dg.1⁻¹ ^ Nat.card V' •
                  (inclusion k σ (subset_univ (range Δ'.point)ᶜ) ∘ₗ π')) ∘ₗ f =
                Dg.1⁻¹ ^ Nat.card V • (inclusion k σ (subset_univ (range Δ.point)ᶜ) ∘ₗ π)) ∧
    ∀ P : Set S, P.Finite → ∃ B : P → Module.End k (NetSpace k C σ Pᶜ),
      (∀ p : P, IsPlaquette k P (p : S) (B p)) ∧ (∀ p, IsIdempotentElem (B p)) ∧
      (∀ p q, Commute (B p) (B q)) ∧
      Function.Bijective (inclusion k σ (subset_univ Pᶜ) ∘ₗ
        (⨅ p : P, LinearMap.ker (B p - 1)).subtype) :=
  sorry

end StringNet
