import Canon.StringNet.EdgeMove
import Canon.StringNet.Loop
import Canon.StringNet.VertexMove
import Canon.StringNet.VertexNet

/-!
# The state sum of the cylinder between two cell decompositions of a surface

The Turaev–Viro state sum assigns to the cylinder over a closed oriented surface, with one cell
decomposition on each end, an operator between the state spaces of the two decompositions. A cell
decomposition is given as a combinatorial map, and two decompositions of one surface are two maps
joined by elementary moves: erasing a vertex of valency two, erasing an edge between two different
vertices and two different faces, and the inverse moves. The cylinder is then a stack of layers, one
for each move, and its operator is the composite of the operators of the layers. The same moves
identify the string nets dual to the two decompositions, which in the source lie in one surface.

## Main definitions

* `StringNet.IsTransition`: some sequence of elementary moves leads from one combinatorial map to
  another and induces the operator `f` of state spaces and the relation `R` of having one class
  in the string-net space of the closed surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsFusion k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : {b : F → D // ∀ f, M.face (b f) = f})

/-- Two decompositions of one closed oriented surface, given by a sequence of elementary moves
as in the reduction of Lemma 5.2 of Kirillov, with the operator of the cylinder between them and
the identification of the two forms of the string-net space of the surface. Here `k` is
algebraically closed of characteristic zero, `C` is a spherical fusion category over `k`, and
the maps carry orientations `o`, `o'` of their edges and first sides `base`, `base'` of their
faces, each first side a side of its face.

`IsTransition k r Dg M o base M' o' base' f R` says that some sequence of moves leads from `M` to
`M'`, each move erasing a vertex of valency two, adding one on an edge, erasing an edge with
two different ends and two different faces on its sides, or adding one across a face between
two different vertices, such that `f` and `R` are what the sequence gives. The operator `f` is
the state sum of the product cylinder over `M` followed by the operators of the layers of the
moves, in order; it is thus the state sum of `Σ × [0, 1]` cut into these layers, cylinders being
glued by composing their operators. The relation `R` holds of a string net dual to `M` and one
dual to `M'` when they have one class in the string-net space of the closed surface, the two
decompositions lying in it as the moves say: with no move this is the equality of classes, and
erasing a cell reads a string net in the new decomposition. The weights are those of Balsam and
Kirillov, from square roots `r i` of the dimensions of the simple objects, the same for dual
objects, and a square root `Dg` of the sum of their squares.

The operator `f` depends on the sequence only through `R` (`StringNet.IsTransition.eq`), and `R`
is the graph on classes of an isomorphism of the two closed spaces
(`StringNet.IsTransition.exists_linearEquiv`). At a single move the orientations and the first
sides of the two maps match; this is no restriction, since moves lead from any choices of a map
to any others (`StringNet.exists_isTransition_of_choices`).

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-balsam-turaev-viro-extended-tqft p.19
Convention: f_{Δ,Δ′} = Z(Σ × I) as a relation: Σ is not in the data, so Δ, Δ′ are maps, R their identification in H^string(Σ), f the operator of Σ × I cut into a layer per move M1, M2 or inverse of a sequence (proof of Lemma 5.2); f depends on R alone (proved; BalK2010 Thm 4.4). Orientations, first sides match. -/
inductive IsTransition [CharZero k] [IsSpherical C] :
    ∀ {D' V' E' F' : Type t} [Finite D'] (M' : CombinatorialMapB D' V' E' F')
      (o' : Orientation M') (base' : {b : F' → D' // ∀ f, M'.face (b f) = f}),
      (stateSpace k C M o base →ₗ[k] stateSpace k C M' o' base') →
      (space k C M o base.1 → space k C M' o' base'.1 → Prop) → Prop
  | refl : IsTransition M o base (cylinderStateSum k M o base r)
      fun a b => toClosed k C M o base.1 a = toClosed k C M o base.1 b
  | eraseVertex {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {o₁ : Orientation M₁} {o₂ : Orientation M₂}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
      {f : stateSpace k C M o base →ₗ[k] stateSpace k C M₁ o₁ base₁}
      {R : space k C M o base.1 → space k C M₁ o₁ base₁.1 → Prop}
      {ι : D₂ → D₁} {d : D₁} (h : M₁.IsVertexErasure M₂ ι d) (ho : ∀ x, o₂.1 x = o₁.1 (ι x))
      (hb : ∀ f, base₁.1 (M₁.face (ι (base₂.1 f))) = ι (base₂.1 f)) :
      IsTransition M₁ o₁ base₁ f R →
      IsTransition M₂ o₂ base₂ (eraseVertexStateSum k h ho hb base₂.2 r Dg ∘ₗ f)
        (fun a c => ∃ b, R a b ∧
          toClosed k C M₂ o₂ base₂.1 (eraseVertexNet k h base₁.2 base₂.2 b) =
            toClosed k C M₂ o₂ base₂.1 c)
  | addVertex {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {o₁ : Orientation M₁} {o₂ : Orientation M₂}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
      {f : stateSpace k C M o base →ₗ[k] stateSpace k C M₁ o₁ base₁}
      {R : space k C M o base.1 → space k C M₁ o₁ base₁.1 → Prop}
      {ι : D₁ → D₂} {d : D₂} (h : M₂.IsVertexErasure M₁ ι d) (ho : ∀ x, o₁.1 x = o₂.1 (ι x))
      (hb : ∀ f, base₂.1 (M₂.face (ι (base₁.1 f))) = ι (base₁.1 f)) :
      IsTransition M₁ o₁ base₁ f R →
      IsTransition M₂ o₂ base₂ (addVertexStateSum k h ho hb base₁.2 r Dg ∘ₗ f)
        (fun a c => R a (eraseVertexNet k h base₂.2 base₁.2 c))
  | eraseEdge {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {o₁ : Orientation M₁} {o₂ : Orientation M₂}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
      {f : stateSpace k C M o base →ₗ[k] stateSpace k C M₁ o₁ base₁}
      {R : space k C M o base.1 → space k C M₁ o₁ base₁.1 → Prop}
      {ι : D₂ → D₁} {d : D₁} (h : M₁.IsEdgeErasure M₂ ι d) (ho : ∀ x, o₂.1 x = o₁.1 (ι x))
      (hd : base₁.1 (M₁.face d) = d) (hd' : base₁.1 (M₁.face (M₁.flip d)) = M₁.flip d)
      (hb : ∀ f, ι (base₂.1 f) = (M₁.rot⁻¹ * M₁.flip) d ∨
        base₁.1 (M₁.face (ι (base₂.1 f))) = ι (base₂.1 f)) :
      IsTransition M₁ o₁ base₁ f R →
      IsTransition M₂ o₂ base₂ (eraseEdgeStateSum k h ho hd hd' hb base₂.2 r ∘ₗ f)
        (fun a c => ∃ b, R a b ∧
          toClosed k C M₂ o₂ base₂.1 (eraseEdgeNet k C h ho hd hd' hb base₂.2 b) =
            toClosed k C M₂ o₂ base₂.1 c)
  | addEdge {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type t} [Finite D₁] [Finite D₂]
      {M₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {M₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
      {o₁ : Orientation M₁} {o₂ : Orientation M₂}
      {base₁ : {b : F₁ → D₁ // ∀ f, M₁.face (b f) = f}}
      {base₂ : {b : F₂ → D₂ // ∀ f, M₂.face (b f) = f}}
      {f : stateSpace k C M o base →ₗ[k] stateSpace k C M₁ o₁ base₁}
      {R : space k C M o base.1 → space k C M₁ o₁ base₁.1 → Prop}
      {ι : D₁ → D₂} {d : D₂} (h : M₂.IsEdgeErasure M₁ ι d) (ho : ∀ x, o₁.1 x = o₂.1 (ι x))
      (hd : base₂.1 (M₂.face d) = d) (hd' : base₂.1 (M₂.face (M₂.flip d)) = M₂.flip d)
      (hb : ∀ f, ι (base₁.1 f) = (M₂.rot⁻¹ * M₂.flip) d ∨
        base₂.1 (M₂.face (ι (base₁.1 f))) = ι (base₁.1 f)) :
      IsTransition M₁ o₁ base₁ f R →
      IsTransition M₂ o₂ base₂ (addEdgeStateSum k h ho hd hd' hb base₁.2 r ∘ₗ f)
        (fun a c => R a (eraseEdgeNet k C h ho hd hd' hb base₁.2 c))

end StringNet
