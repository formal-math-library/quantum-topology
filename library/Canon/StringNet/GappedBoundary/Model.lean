import Canon.Lemmas.TensorCat.HomToSimple
import Canon.StringNet.GappedBoundary.Model.Space
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# The Levin–Wen model with a gapped boundary

For a spherical fusion category `C`, a `C`-module category `M` and a lattice `L` in a surface with
boundary, the Hamiltonian on the space `StringNet.SurfaceLattice.Space` is the sum of the vertex
terms `1 - Q_v`, which ask the labels of a spin to be those of the three edges at it, and of the
plaquette terms `1 - B_p`, where `B_p` inserts a loop coloured by the weighted sum of the simple
objects of `C`.

A loop `s` runs counterclockwise inside a plaquette: an edge with the plaquette on its left turns
from `y` into `s ⊗ y`, one with it on its right into `y ⊗ sᘁ`, one with it on both sides into
`s ⊗ (y ⊗ sᘁ)`, a boundary edge `m` into `s ⊙ m`. At a vertex the spin is tensored with `s` or `sᘁ`
on the side of each corner of the plaquette, or gets a cap or cup of the loop between the two edges
of the corner.

## Main definitions

* `StringNet.bulkLoopMap`, `StringNet.boundaryLoopMap`: a loop inserted at a vertex and resolved.
* `StringNet.SurfaceLattice.vertexTerm`, `StringNet.SurfaceLattice.boundaryVertexTerm`: `Q_v`.
* `StringNet.SurfaceLattice.plaquetteTerm`: `B_p`.
* `StringNet.SurfaceLattice.term`: the family of all terms.
* `StringNet.SurfaceLattice.hamiltonian`: the Hamiltonian.
* `StringNet.SurfaceLattice.IsSupportedNear`: the property of acting near a plaquette only.
-/

universe w v u v₂ u₂

noncomputable section

namespace StringNet

open CategoryTheory MonoidalCategory MonoidalLeftAction TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C]

section Resolution

variable {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D]

/-- The resolution of `T` into copies of the simple object `y`: for a basis `b` of the morphisms
`y ⟶ T`, each basis vector with the one morphism `T ⟶ y` that sends it to the identity and the
other basis vectors to zero. The sum over the list of `P` followed by `b` does not depend on the
basis. -/
def resolution [IsAlgClosed k] [IsLocallyFinite k D] [IsSemisimple D] (T y : D) [Simple y] :
    List ((y ⟶ T) × (T ⟶ y)) :=
  haveI : Module.Finite k (y ⟶ T) := IsLocallyFinite.finite_hom y T
  let b := Module.finBasis k (y ⟶ T)
  List.ofFn fun i => (b i, (homToSimpleEquiv k T y).symm ((b.coord i).smulRight (𝟙 y)))

end Resolution

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]

/-- The label `y` of an edge after a loop `s` has been pulled onto it from its left, if `b`
holds. -/
def pulledLeft (b : Bool) (s y : C) : C :=
  match b with
  | true => s ⊗ y
  | false => y

/-- The label `y` of an edge after a loop `s` has been pulled onto it from its right, if `b`
holds. -/
def pulledRight (b : Bool) (s y : C) : C :=
  match b with
  | true => y ⊗ sᘁ
  | false => y

/-- The label `y` of an edge after a loop `s` has been pulled onto it from a plaquette on the sides
`q`. -/
def pulled (q : EdgeSides) (s y : C) : C :=
  pulledLeft q.1 s (pulledRight q.2 s y)

/-- The label of a boundary edge after a loop `s` has been pulled onto it from the bulk, if `b`
holds. -/
def boundaryPulled (b : Bool) (s : C) (m : M) : M :=
  match b with
  | true => s ⊙ₗ m
  | false => m

/-- The cap of the loop, `𝟙 ⟶ sᘁ ⊗ s`, by the pivotal structure. -/
def loopCap (s : C) : 𝟙_ C ⟶ (sᘁ : C) ⊗ s :=
  η_ (sᘁ : C) ((sᘁ : C)ᘁ : C) ≫ (sᘁ : C) ◁ (PivotalCategoryB.pivotalIso s).inv

/-- Two morphisms composed onto both sides, as a linear map. -/
def sandwich {D : Type u₂} [Category.{v₂} D] [Preadditive D] [Linear k D] {A B A' B' : D}
    (i : A' ⟶ A) (P : B ⟶ B') : (A ⟶ B) →ₗ[k] (A' ⟶ B') :=
  (Linear.leftComp k B' i).comp (Linear.rightComp k A P)

/-- A loop `s` in the left corner of a vertex that splits, between its single and its left edge. The
Booleans say whether the plaquette of the loop is on these two sides; in a lattice it is on both or
on none, so that the value `0` does not occur. -/
def splitLeft (s a b c : C) : ∀ x y : Bool,
    (a ⟶ b ⊗ c) →ₗ[k] (pulledLeft x s a ⟶ pulledLeft y s b ⊗ c)
  | true, true => Linear.rightComp k _ (α_ s b c).inv ∘ₗ (tensorLeft s).mapLinearMap k
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the right corner of a vertex that splits, between its single and its right edge,
with the same convention. -/
def splitRight (s a b c : C) : ∀ x y : Bool,
    (a ⟶ b ⊗ c) →ₗ[k] (pulledRight x s a ⟶ b ⊗ pulledRight y s c)
  | true, true =>
    Linear.rightComp k _ (α_ b c (sᘁ : C)).hom ∘ₗ (tensorRight (sᘁ : C)).mapLinearMap k
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the corner between the left and the right edge of a vertex that splits, with the
same convention. -/
def splitMiddle (s a b c : C) : ∀ x y : Bool,
    (a ⟶ b ⊗ c) →ₗ[k] (a ⟶ pulledRight x s b ⊗ pulledLeft y s c)
  | true, true => Linear.rightComp k a
    (b ◁ ((λ_ c).inv ≫ loopCap s ▷ c ≫ (α_ (sᘁ : C) s c).hom) ≫ (α_ b (sᘁ : C) (s ⊗ c)).inv)
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the left corner of a vertex that merges, between its single and its left edge,
with the same convention. -/
def mergeLeft (s a b c : C) : ∀ x y : Bool,
    (b ⊗ c ⟶ a) →ₗ[k] (pulledLeft y s b ⊗ c ⟶ pulledLeft x s a)
  | true, true => Linear.leftComp k _ (α_ s b c).hom ∘ₗ (tensorLeft s).mapLinearMap k
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the right corner of a vertex that merges, between its single and its right edge,
with the same convention. -/
def mergeRight (s a b c : C) : ∀ x y : Bool,
    (b ⊗ c ⟶ a) →ₗ[k] (b ⊗ pulledRight y s c ⟶ pulledRight x s a)
  | true, true =>
    Linear.leftComp k _ (α_ b c (sᘁ : C)).inv ∘ₗ (tensorRight (sᘁ : C)).mapLinearMap k
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the corner between the left and the right edge of a vertex that merges, with the
same convention. -/
def mergeMiddle (s a b c : C) : ∀ x y : Bool,
    (b ⊗ c ⟶ a) →ₗ[k] (pulledRight x s b ⊗ pulledLeft y s c ⟶ a)
  | true, true => Linear.leftComp k a
    ((α_ b (sᘁ : C) (s ⊗ c)).hom ≫ b ◁ ((α_ (sᘁ : C) s c).inv ≫ ε_ s (sᘁ : C) ▷ c ≫ (λ_ c).hom))
  | false, false => LinearMap.id
  | _, _ => 0

open Classical in
/-- The resolutions of an edge labelled `y` towards the label `y'` when a loop `s` is pulled
onto it: the identity of `y` when the loop is away and `y' = y`, none when it is away and the
labels differ, else `StringNet.resolution` of the pulled label. -/
def edgeResolution [IsAlgClosed k] [IsFusion k C] (s : C) (y y' : SimpleClass C) : ∀ q : EdgeSides,
    List ((y'.out ⟶ pulled q s y.out) × (pulled q s y.out ⟶ y'.out))
  | .away => if h : y' = y then
      [(eqToHom (congrArg SimpleClass.out h), eqToHom (congrArg SimpleClass.out h.symm))] else []
  | .left => resolution k (s ⊗ y.out) y'.out
  | .right => resolution k (y.out ⊗ (sᘁ : C)) y'.out
  | .both => resolution k (s ⊗ (y.out ⊗ (sᘁ : C))) y'.out

open Classical in
/-- The resolutions of a boundary edge labelled `m` towards the label `m'` when a loop `s` is
pulled onto it from the bulk, with the same convention. -/
def boundaryEdgeResolution [IsAlgClosed k] [IsModuleCategory k C M] [IsSemisimple M] (s : C)
    (m m' : SimpleClass M) : ∀ b : Bool,
      List ((m'.out ⟶ boundaryPulled b s m.out) × (boundaryPulled b s m.out ⟶ m'.out))
  | true => resolution k (s ⊙ₗ m.out) m'.out
  | false => if h : m' = m then
      [(eqToHom (congrArg SimpleClass.out h), eqToHom (congrArg SimpleClass.out h.symm))] else []

variable [ActionLinear k C M]

/-- The module product with an object of `C` on the morphisms of `M`, as a linear map. -/
def actionMap (s : C) {m n : M} : (m ⟶ n) →ₗ[k] (s ⊙ₗ m ⟶ s ⊙ₗ n) where
  toFun f := s ⊴ₗ f
  map_add' := ActionLinear.actionHomRight_add (k := k) s
  map_smul' r f := ActionLinear.actionHomRight_smul r s f

/-- A loop `s` in the corner left of a bulk edge that leaves the boundary, with the same
convention. -/
def boundarySplitLeft (s x : C) (m n : M) : ∀ b b' : Bool,
    (m ⟶ x ⊙ₗ n) →ₗ[k] (boundaryPulled b s m ⟶ pulledLeft b' s x ⊙ₗ n)
  | true, true => Linear.rightComp k _ (αₗ s x n).inv ∘ₗ actionMap k s
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the corner right of a bulk edge that leaves the boundary, with the same
convention. -/
def boundarySplitRight (s x : C) (m n : M) : ∀ b b' : Bool,
    (m ⟶ x ⊙ₗ n) →ₗ[k] (m ⟶ pulledRight b s x ⊙ₗ boundaryPulled b' s n)
  | true, true => Linear.rightComp k m
    (x ⊴ₗ ((λₗ n).inv ≫ loopCap s ⊵ₗ n ≫ (αₗ (sᘁ : C) s n).hom) ≫ (αₗ x (sᘁ : C) (s ⊙ₗ n)).inv)
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the corner left of a bulk edge that comes into the boundary, with the same
convention. -/
def boundaryMergeLeft (s x : C) (m n : M) : ∀ b b' : Bool,
    (x ⊙ₗ m ⟶ n) →ₗ[k] (pulledLeft b s x ⊙ₗ m ⟶ boundaryPulled b' s n)
  | true, true => Linear.leftComp k _ (αₗ s x m).hom ∘ₗ actionMap k s
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` in the corner right of a bulk edge that comes into the boundary, with the same
convention. -/
def boundaryMergeRight (s x : C) (m n : M) : ∀ b b' : Bool,
    (x ⊙ₗ m ⟶ n) →ₗ[k] (pulledRight b s x ⊙ₗ boundaryPulled b' s m ⟶ n)
  | true, true => Linear.leftComp k n
    ((αₗ x (sᘁ : C) (s ⊙ₗ m)).hom ≫ x ⊴ₗ ((αₗ (sᘁ : C) s m).inv ≫ ε_ s (sᘁ : C) ⊵ₗ m ≫ (λₗ m).hom))
  | false, false => LinearMap.id
  | _, _ => 0

/-- A loop `s` inserted in the corners of its plaquette at a bulk vertex, each of the new edges
being composed with its morphism into or out of the new simple label. The plaquette is given by its
sides of the single, the left and the right edge. -/
def bulkLoopMap (split : Bool) (s : C) (q₀ q₁ q₂ : EdgeSides) {a b c a' b' c' : C}
    (r₀ : (a' ⟶ pulled q₀ s a) × (pulled q₀ s a ⟶ a'))
    (r₁ : (b' ⟶ pulled q₁ s b) × (pulled q₁ s b ⟶ b'))
    (r₂ : (c' ⟶ pulled q₂ s c) × (pulled q₂ s c ⟶ c')) :
    bulkSpin k split a b c →ₗ[k] bulkSpin k split a' b' c' :=
  match split with
  | true => sandwich k r₀.1 (r₁.2 ⊗ₘ r₂.2) ∘ₗ splitLeft k s _ _ _ q₀.1 q₁.1 ∘ₗ
      splitMiddle k s _ _ _ q₁.2 q₂.1 ∘ₗ splitRight k s a b c q₀.2 q₂.2
  | false => sandwich k (r₁.1 ⊗ₘ r₂.1) r₀.2 ∘ₗ mergeLeft k s _ _ _ q₀.1 q₁.1 ∘ₗ
      mergeMiddle k s _ _ _ q₁.2 q₂.1 ∘ₗ mergeRight k s a b c q₀.2 q₂.2

/-- A loop `s` inserted in the corners of its plaquette at a boundary vertex, each of the new edges
being composed with its morphism into or out of the new simple label. The plaquette is given by its
sides of the bulk edge and by whether it is next to the boundary edges that come in and go out. -/
def boundaryLoopMap (split : Bool) (s : C) (q : EdgeSides) (b₁ b₂ : Bool) {x x' : C}
    {m n m' n' : M} (r : (x' ⟶ pulled q s x) × (pulled q s x ⟶ x'))
    (r₁ : (m' ⟶ boundaryPulled b₁ s m) × (boundaryPulled b₁ s m ⟶ m'))
    (r₂ : (n' ⟶ boundaryPulled b₂ s n) × (boundaryPulled b₂ s n ⟶ n')) :
    boundarySpin k split x m n →ₗ[k] boundarySpin k split x' m' n' :=
  match split with
  | true => sandwich k r₁.1 (r.2 ⊙ₗₘ r₂.2) ∘ₗ boundarySplitLeft k s _ m _ b₁ q.1 ∘ₗ
      boundarySplitRight k s x m n q.2 b₂
  | false => sandwich k (r.1 ⊙ₗₘ r₁.1) r₂.2 ∘ₗ boundaryMergeLeft k s _ _ n q.1 b₂ ∘ₗ
      boundaryMergeRight k s x m n q.2 b₁

end StringNet

namespace StringNet.SurfaceLattice

open CategoryTheory MonoidalCategory TensorCat
open scoped TensorProduct

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] (M : Type u₂) [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] {V W E : Type*} (L : SurfaceLattice V W E)

open Classical in
/-- The term `Q_v` of a bulk vertex: it keeps the states in which the labels of the spin at `v`
are those of the three edges at `v`, and kills the others. -/
def vertexTerm (v : V) : Module.End k (L.Space k C M) :=
  ∑ᶠ l : E → SimpleClass C,
    L.siteMap k C M (fun e => relabel k (l e) (l e)) 1
      (Function.update 1 v
        (LinearMap.single k _ (fun i => l (L.leg v i)) ∘ₗ LinearMap.proj fun i => l (L.leg v i)))
      1

open Classical in
/-- The term `Q_w` of a boundary vertex: it keeps the states in which the labels of the spin at
`w` are those of the three edges at `w`, and kills the others. -/
def boundaryVertexTerm (w : W) : Module.End k (L.Space k C M) :=
  ∑ᶠ l : (E → SimpleClass C) × (W → SimpleClass M),
    L.siteMap k C M (fun e => relabel k (l.1 e) (l.1 e)) (fun w' => relabel k (l.2 w') (l.2 w')) 1
      (Function.update 1 w
        (LinearMap.single k _ (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w) ∘ₗ
          LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)))

/-- A bulk vertex is on a plaquette when one of its corners is. -/
def OnPlaquette (p : L.Plaquette) (v : V) : Prop :=
  ∃ i : Fin 3, L.plaquetteAt (L.cornerSides (.inl (v, i))).1 = p

/-- A boundary vertex is on a plaquette when one of its corners is. -/
def BoundaryOnPlaquette (p : L.Plaquette) (w : W) : Prop :=
  ∃ b : Bool, L.plaquetteAt (L.cornerSides (.inr (w, b))).1 = p

/-- An operator is supported near the plaquette `p` when it commutes with every operator on a
single vertex that is not on `p`, on a single bulk edge with neither end on `p`, and on a
single boundary edge with neither end on `p`: it acts on the edges and spins at `p` only.

See more: fghttw-galois-conjugates-topological p.14
Convention: the set of sites is that of the vertices on the plaquette and of the edges with an end there. The identity on the other sites is expressed by the commutant: the operator commutes with every operator on a single site elsewhere. -/
def IsSupportedNear (p : L.Plaquette) (T : Module.End k (L.Space k C M)) : Prop :=
  open Classical in
  (∀ e, (∀ v i, L.leg v i = e → ¬ L.OnPlaquette p v) →
      (∀ w, L.boundaryLeg w = e → ¬ L.BoundaryOnPlaquette p w) →
      ∀ A, Commute T (L.siteMap k C M (Function.update 1 e A) 1 1 1)) ∧
    (∀ w, ¬ L.BoundaryOnPlaquette p w → ¬ L.BoundaryOnPlaquette p (L.next w) →
      ∀ A, Commute T (L.siteMap k C M 1 (Function.update 1 w A) 1 1)) ∧
    (∀ v, ¬ L.OnPlaquette p v →
      ∀ A, Commute T (L.siteMap k C M 1 1 (Function.update 1 v A) 1)) ∧
    ∀ w, ¬ L.BoundaryOnPlaquette p w →
      ∀ A, Commute T (L.siteMap k C M 1 1 1 (Function.update 1 w A))

variable [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] [IsFusion k C] [IsModuleCategory k C M]

open Classical in
/-- The operator that inserts a loop `s` in the plaquette `p`, pulls it onto the edges around
`p` and resolves these into simple objects. It is the sum, over the old labels `l`, the new labels
`l'` and a vector `r` of the resolution of every edge, of the products of the maps at the vertices
of `p`; it kills the states in which a spin at `p` does not have the labels of its edges.

See more: kitaev-kong-models-gapped-boundaries p.9; kitaev-kong-models-gapped-boundaries p.10
Convention: the loop runs counterclockwise. Unitary is widened to fusion over an algebraically closed field, with `M` semisimple with finitely many simples, as the source's `M` is; then every edge is resolved by a basis of morphisms and its dual. Plain morphism spaces and dual bases, as for `StringNet.SurfaceLattice.plaquetteTerm`. -/
def plaquetteLoop [IsAlgClosed k] [IsSemisimple M] [Finite (SimpleClass M)] (p : L.Plaquette)
    (s : C) : Module.End k (L.Space k C M) :=
  ∑ᶠ (l : (E → SimpleClass C) × (W → SimpleClass M))
      (l' : (E → SimpleClass C) × (W → SimpleClass M))
      (r : (∀ e, Fin (edgeResolution k s (l.1 e) (l'.1 e) (L.edgePos p e)).length) ×
        ∀ w, Fin (boundaryEdgeResolution k s (l.2 w) (l'.2 w) (L.boundaryEdgePos p w)).length),
    let R e := (edgeResolution k s _ _ _).get (r.1 e)
    let R' w := (boundaryEdgeResolution k s _ _ _).get (r.2 w)
    L.siteMap k C M (fun e => relabel k (l.1 e) (l'.1 e)) (fun w => relabel k (l.2 w) (l'.2 w))
      (fun v => if L.OnPlaquette p v then
          LinearMap.single k _ (fun i => l'.1 (L.leg v i)) ∘ₗ
            bulkLoopMap k (L.split v) s _ _ _ (R (L.leg v 0)) (R (L.leg v 1)) (R (L.leg v 2)) ∘ₗ
            LinearMap.proj fun i => l.1 (L.leg v i)
        else 1)
      (fun w => if L.BoundaryOnPlaquette p w then
          LinearMap.single k _ (l'.1 (L.boundaryLeg w), l'.2 (L.next.symm w), l'.2 w) ∘ₗ
            boundaryLoopMap k (L.boundarySplit w) s _ _ _ (R (L.boundaryLeg w))
              (R' (L.next.symm w)) (R' w) ∘ₗ
            LinearMap.proj (l.1 (L.boundaryLeg w), l.2 (L.next.symm w), l.2 w)
        else 1)

/-- The term `B_p` of a plaquette, bulk or next to the boundary: the loops coloured by the
simple objects `s` of `C` with the weights `d_s / D²`, where `D² = ∑ d_s²`.

See more: kitaev-kong-models-gapped-boundaries p.9; kitaev-kong-models-gapped-boundaries p.10
Convention: unitary is widened to spherical fusion, in the domain of `StringNet.SurfaceLattice.plaquetteLoop`; `0⁻¹ = 0` if `D² = 0`, which does not happen in characteristic 0. Plain morphism spaces, dual bases: `B_p` is the source's after rescaling bases. -/
def plaquetteTerm [IsAlgClosed k] [IsSemisimple M] [Finite (SimpleClass M)] [IsSpherical C]
    (p : L.Plaquette) : Module.End k (L.Space k C M) :=
  (∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out ^ 2)⁻¹ •
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.scalarDim k i.out • L.plaquetteLoop k C M p i.out

/-- The commuting projectors of the extended model: `Q_v` for every bulk and every boundary vertex
and `B_p` for every plaquette.

See more: kitaev-kong-models-gapped-boundaries p.9; kitaev-kong-models-gapped-boundaries p.10
Convention: the family is of the operators `Q_v` and `B_p` themselves; each summand of `H` is `1` minus a member, and `StringNet.SurfaceLattice.hamiltonian` is that sum. The domain is that of `StringNet.SurfaceLattice.plaquetteTerm`, so that every sum is finite. -/
def term [IsAlgClosed k] [IsSemisimple M] [Finite (SimpleClass M)] [IsSpherical C] :
    V ⊕ W ⊕ L.Plaquette → Module.End k (L.Space k C M) :=
  Sum.elim (L.vertexTerm k C M)
    (Sum.elim (L.boundaryVertexTerm k C M) (L.plaquetteTerm k C M))

/-- The Hamiltonian of the Levin–Wen model of `C` extended to the boundary by the module
category `M`: the sum of `1 - Q_v` over the vertices and of `1 - B_p` over the plaquettes.

See more: kitaev-kong-models-gapped-boundaries p.9; kitaev-kong-models-gapped-boundaries p.10
Convention: as for `StringNet.SurfaceLattice.plaquetteTerm`. The source also asks `M` to be indecomposable, for stability; the formula does not use it, and the theorem assumes it. -/
def hamiltonian [IsAlgClosed k] [IsSemisimple M] [Finite (SimpleClass M)] [IsSpherical C] :
    Module.End k (L.Space k C M) :=
  ∑ᶠ i, (1 - L.term k C M i)

end StringNet.SurfaceLattice
