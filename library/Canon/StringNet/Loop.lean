import Canon.StringNet.Basic
import Canon.Lemmas.CombinatorialMap.EdgeWord
import Mathlib.Algebra.Category.ModuleCat.Basic

/-!
# Loops around the vertices of a cell decomposition and the closed surface

A small loop around a vertex `p` of a cell decomposition crosses every edge that ends at `p`.
Added to a coloured graph dual to the decomposition, it runs through one corner of a face for
every dart at `p`, and next to the strand of the dual graph across each of these edges. This
file defines the coloured graphs obtained by adding such loops, in the normal form of
`StringNet.Graph`, and the string-net space of the closed surface: the quotient of the
string-net space of the surface without the vertices by the relation that a strand may be
pulled across a vertex.

## Main definitions

* `StringNet.thread`, `StringNet.dressWord`: the morphism that lays strands between the legs of
  a vertex.
* `StringNet.cornerVertex`: the vertex of a face of the coloured graph with a loop added around
  every vertex.
* `StringNet.couponMk`: the class of the coloured graph with loops in which the legs, together
  with the loops next to them, pass through given endomorphisms; `StringNet.couponAt` and
  `StringNet.legAt` give endomorphisms that are the identity except at one dart.
* `StringNet.traceLeft`: the partial trace that closes the first strand of an endomorphism of
  two strands.
* `StringNet.crossRelations`: the null graphs in discs around the vertices, which let a strand
  be pulled across a vertex.
* `StringNet.closedSpace`: the string-net space of the closed surface.
* `StringNet.toClosed`: the map from the string-net space of the surface without the vertices
  to the string-net space of the closed surface.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

section Thread

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

/-- The morphism `κ : 𝟙 ⟶ S ⊗ P'` inserted in front of an object `W`. -/
def insertCorner {S P' : C} (κ : 𝟙_ C ⟶ S ⊗ P') (W : C) : W ⟶ S ⊗ (P' ⊗ W) :=
  (λ_ W).inv ≫ κ ▷ W ≫ (α_ S P' W).hom

/-- One step of threading strands between the legs of a vertex: the strand `P` coming from the
left is joined to the leg `A`, the morphism `κ : 𝟙 ⟶ S ⊗ P'` is inserted after the leg, which
becomes `(P ⊗ A) ⊗ S`, and the new strand `P'` is threaded through the remaining legs `W` by
`t`. -/
def threadStep {P A S P' W W' P'' : C} (κ : 𝟙_ C ⟶ S ⊗ P') (t : P' ⊗ W ⟶ W' ⊗ P'') :
    P ⊗ (A ⊗ W) ⟶ (((P ⊗ A) ⊗ S) ⊗ W') ⊗ P'' :=
  (α_ P A W).inv ≫ (P ⊗ A) ◁ insertCorner κ W ≫
    (α_ (P ⊗ A) S (P' ⊗ W)).inv ≫ ((P ⊗ A) ⊗ S) ◁ t ≫ (α_ ((P ⊗ A) ⊗ S) W' P'').inv

/-- Threading strands between the legs of a vertex. The legs `A i` are indexed by the list
`i, s i, …, s^[n-1] i`; the strand coming from the left with colour `P i` is joined to the first
leg, and between each leg `j` and the next the morphism `κ j : 𝟙 ⟶ S j ⊗ P (s j)` is inserted,
so that the leg `j` becomes `(P j ⊗ A j) ⊗ S j`. The last strand `P (s^[n] i)` leaves on the
right. The definition is by recursion on the number `n` of legs, with one step
`StringNet.threadStep` for every leg. -/
noncomputable def thread {A P S : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i)) (n : ℕ) :
    ∀ i : ι, P i ⊗ listObj A (List.iterate s i n) ⟶
      listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n) ⊗ P (s^[n] i) :=
  Nat.rec (fun i => (ρ_ (P i)).hom ≫ (λ_ (P i)).inv) (fun _ t i => threadStep (κ i) (t (s i))) n

/-- A vertex with legs `A i, A (s i), …` dressed by strands between consecutive legs: the
strands are threaded through the legs by `StringNet.thread`, and the strand that leaves on the
right is joined to the strand entering on the left around the vertex, by `cl : 𝟙 ⟶ P i ⊗ Q` and
`ev : P (s^[n] i) ⊗ Q ⟶ 𝟙`. -/
noncomputable def dressWord {A P S : ι → C} (s : ι → ι) (κ : ∀ i, 𝟙_ C ⟶ S i ⊗ P (s i))
    (n : ℕ) (i : ι) {Q : C} (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    𝟙_ C ⟶ listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n) :=
  cl ≫ ((ρ_ (P i)).inv ≫ P i ◁ ψ ≫ thread s κ n i) ▷ Q ≫
    (α_ (listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n)) (P (s^[n] i)) Q).hom ≫
    listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n) ◁ ev ≫
    (ρ_ (listObj (fun j => (P j ⊗ A j) ⊗ S j) (List.iterate s i n))).hom

end Thread

section Loop

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

/-- The positive dart of an edge for an orientation of the edges. -/
noncomputable def posDart (e : E) : D :=
  if o.1 (Classical.choose (M.edge_surjective e)) = true then
    Classical.choose (M.edge_surjective e)
  else M.flip (Classical.choose (M.edge_surjective e))

/-- The positive dart of the edge of a positive dart is that dart. -/
theorem posDart_edge_of_pos {d : D} (h : o.1 d = true) : posDart M o (M.edge d) = d := by
  have hc := Classical.choose_spec (M.edge_surjective (M.edge d))
  rcases (M.edge_eq_iff d _).1 hc.symm with h1 | h1
  · rw [posDart, h1, if_pos h]
  · have h2 : o.1 (Classical.choose (M.edge_surjective (M.edge d))) = false := by
      rw [h1, o.2, h]
      rfl
    rw [posDart, if_neg (by rw [h2]; exact Bool.false_ne_true), h1, M.flip_flip]

/-- The positive dart of the edge of a negative dart is the other dart of the edge. -/
theorem posDart_edge_of_neg {d : D} (h : o.1 d = false) :
    posDart M o (M.edge d) = M.flip d := by
  have h1 : o.1 (M.flip d) = true := by
    rw [o.2, h]
    rfl
  have h2 := posDart_edge_of_pos M o h1
  rwa [M.edge_flip_eq] at h2

/-- The vertex at which the other dart of an edge starts is the vertex at which the next dart
of the face starts. -/
theorem vert_flip_eq_vert_next (d : D) :
    M.vert (M.flip d) = M.vert ((M.rot⁻¹ * M.flip) d) := by
  have h := M.vert_rot_eq ((M.rot⁻¹ * M.flip) d)
  have h2 : M.rot ((M.rot⁻¹ * M.flip) d) = M.flip d := by
    rw [← Equiv.Perm.mul_apply, mul_inv_cancel_left]
  rw [h2] at h
  exact h

/-- The dart after the other dart of an edge, along its face, starts at the vertex of the
dart. -/
theorem vert_next_flip (d : D) : M.vert ((M.rot⁻¹ * M.flip) (M.flip d)) = M.vert d := by
  rw [← vert_flip_eq_vert_next, M.flip_flip]

variable {M}

/-- The colour of the strand across the edge `e` after loops coloured `a v` have been added
around the vertices `v`: the strand of colour `X e` between the loop around the vertex where the
positive dart of `e` starts, which crosses `e` against the direction of the strand and so
contributes a dual, and the loop around the vertex where it ends. -/
noncomputable def loopColour (a : V → C) (X : E → C) (e : E) : C :=
  ((a (M.vert (posDart M o e)))ᘁ ⊗ X e) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) (posDart M o e)))

/-- The evaluation `H ⊗ Hᘁ ⟶ 𝟙` of a pivotal category, which makes the dual `Hᘁ` a dual on the
other side as well. -/
def pivotalEvaluation (H : C) : H ⊗ (Hᘁ : C) ⟶ 𝟙_ C :=
  (PivotalCategoryB.pivotalIso H).hom ▷ (Hᘁ : C) ≫ ε_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C)

/-- The coevaluation `𝟙 ⟶ Hᘁ ⊗ H` of a pivotal category. -/
def pivotalCoevaluation (H : C) : 𝟙_ C ⟶ (Hᘁ : C) ⊗ H :=
  η_ (Hᘁ : C) ((Hᘁ : C)ᘁ : C) ≫ (Hᘁ : C) ◁ (PivotalCategoryB.pivotalIso H).inv

/-- The pairing of `(Tᘁ ⊗ Zᘁ) ⊗ H` with `(Hᘁ ⊗ Z) ⊗ T` that contracts the three pairs of
strands from the inside to the outside. -/
def negPairing (T Z H : C) :
    (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) ⊗ (((Hᘁ : C) ⊗ Z) ⊗ T) ⟶ 𝟙_ C :=
  (α_ ((Tᘁ : C) ⊗ (Zᘁ : C)) H (((Hᘁ : C) ⊗ Z) ⊗ T)).hom ≫
    ((Tᘁ : C) ⊗ (Zᘁ : C)) ◁ ((H ◁ (α_ (Hᘁ : C) Z T).hom) ≫ (α_ H (Hᘁ : C) (Z ⊗ T)).inv ≫
      pivotalEvaluation H ▷ (Z ⊗ T) ≫ (λ_ (Z ⊗ T)).hom) ≫
    (α_ (Tᘁ : C) (Zᘁ : C) (Z ⊗ T)).hom ≫
    (Tᘁ : C) ◁ ((α_ (Zᘁ : C) Z T).inv ≫ ε_ Z (Zᘁ : C) ▷ T ≫ (λ_ T).hom) ≫
    ε_ T (Tᘁ : C)

/-- The identification of a strand of colour `Zᘁ` between loops with the dual of the strand of
colour `Z` between the same loops seen from the other side. -/
def negConv (T Z H : C) :
    ((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H ⟶ ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) :=
  (ρ_ (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H)).inv ≫
    (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) ◁ η_ (((Hᘁ : C) ⊗ Z) ⊗ T) ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) ≫
    (α_ (((Tᘁ : C) ⊗ (Zᘁ : C)) ⊗ H) (((Hᘁ : C) ⊗ Z) ⊗ T) ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C)).inv ≫
    negPairing T Z H ▷ ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C) ≫
    (λ_ ((((Hᘁ : C) ⊗ Z) ⊗ T)ᘁ : C)).hom

/-- The identification of the leg across the dart `d`, dressed by the loops around its two
ends, with the leg of the graph with loops, for a dart of sign `b`. -/
noncomputable def loopConvAux (a : V → C) (X : E → C) (d : D) :
    ∀ b : Bool, o.1 d = b →
      (((a (M.vert d))ᘁ ⊗ signed b (X (M.edge d))) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
        signed b (loopColour o a X (M.edge d)))
  | true, h => eqToHom (by rw [loopColour, posDart_edge_of_pos M o h]; rfl)
  | false, h =>
      negConv (a (M.vert d)) (X (M.edge d)) (a (M.vert ((M.rot⁻¹ * M.flip) d))) ≫
        eqToHom (by
          rw [loopColour, posDart_edge_of_neg M o h, vert_next_flip, vert_flip_eq_vert_next]
          rfl)

/-- The identification of the leg across the dart `d`, dressed by the loops around its two
ends, with the leg of the graph with loops. -/
noncomputable def loopConv (a : V → C) (X : E → C) (d : D) :
    ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      leg M o (loopColour o a X) d :=
  loopConvAux o a X d (o.1 d) rfl

/-- The vertex in the face `f` after loops coloured `a v` have been added around the vertices
`v`, with the morphism `κ d` in the corner of the face after the side `d`, before the legs with
the loops next to them are identified with the legs of the graph with loops: the leg across the
dart `d` stands between the loop around the vertex where `d` starts and the loop around the
vertex where it ends. -/
noncomputable def cornerDress (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    𝟙_ C ⟶ listObj (fun d => ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗
      a (M.vert ((M.rot⁻¹ * M.flip) d))) (walk M (base f)) :=
  dressWord (A := leg M o X) (P := fun d => (a (M.vert d))ᘁ)
    (S := fun d => a (M.vert ((M.rot⁻¹ * M.flip) d))) (⇑(M.rot⁻¹ * M.flip)) κ
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (base f)
    (pivotalCoevaluation (a (M.vert (base f))))
    (eqToHom (congrArg (fun x => (a (M.vert x))ᘁ ⊗ a (M.vert (base f)))
        (Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f))) ≫
      ε_ (a (M.vert (base f))) ((a (M.vert (base f)))ᘁ)) ψ

/-- The vertex of a coloured graph in the face `f` after loops coloured `a v` have been added
around the vertices `v`, with the morphism `κ d` in the corner of the face after the side `d`. -/
noncomputable def cornerVertex (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (f : F) (ψ : 𝟙_ C ⟶ boundaryWord M o base X f) :
    𝟙_ C ⟶ boundaryWord M o base (loopColour o a X) f :=
  cornerDress o base a κ X f ψ ≫ listMap (loopConv o a X) (walk M (base f))

end Loop

section Closed

variable (k : Type w) [Field k] (C : Type u) [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] (M : CombinatorialMapB D V E F) (o : Orientation M)
  (base : F → D)

variable {C} in
/-- The colouring of the vertices by the object `A` at the vertex `p` and the unit object at
all other vertices: the colours of a single loop around `p`. -/
noncomputable def loopAt (p : V) (A : C) (v : V) : C :=
  open Classical in if v = p then A else 𝟙_ C

variable {C M} in
open Classical in
/-- The endomorphisms of the legs that are `χ` on the leg across the dart `d₀` and the identity
on the other legs. -/
noncomputable def legAt (X : E → C) (d₀ : D) (χ : leg M o X d₀ ⟶ leg M o X d₀) :
    ∀ d : D, leg M o X d ⟶ leg M o X d :=
  Function.update (fun d => 𝟙 (leg M o X d)) d₀ χ

variable {C M} in
open Classical in
/-- The endomorphisms of the legs with the loops next to them that are `θ` on the leg across
the dart `d₀` together with the loop around the vertex where `d₀` starts, and the identity on
the other legs. -/
noncomputable def couponAt (a : V → C) (X : E → C) (d₀ : D)
    (θ : (a (M.vert d₀))ᘁ ⊗ leg M o X d₀ ⟶ (a (M.vert d₀))ᘁ ⊗ leg M o X d₀) :
    ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) :=
  Function.update
    (fun d => 𝟙 (((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)))) d₀
    (θ ▷ a (M.vert ((M.rot⁻¹ * M.flip) d₀)))

variable {C} in
/-- The partial trace over the first factor `Tᘁ` of an endomorphism of `Tᘁ ⊗ Z`: the strand
`Tᘁ` is closed on the left of the strand `Z`, by the coevaluation of `T` and the evaluation
`T ⊗ Tᘁ ⟶ 𝟙` of the pivotal structure. -/
def traceLeft (T Z : C) (φ : (Tᘁ : C) ⊗ Z ⟶ (Tᘁ : C) ⊗ Z) : Z ⟶ Z :=
  (λ_ Z).inv ≫ η_ T (Tᘁ : C) ▷ Z ≫ (α_ T (Tᘁ : C) Z).hom ≫ T ◁ φ ≫
    (α_ T (Tᘁ : C) Z).inv ≫ pivotalEvaluation T ▷ Z ≫ (λ_ Z).hom

variable {C M} in
/-- The class of the coloured graph `(X, ψ)` with loops coloured `a v` added around the
vertices `v`, with the morphism `κ d` in the corner of a face after its side `d`, in which the
leg across the dart `d`, together with the loops next to it, passes through the endomorphism
`Θ d`. -/
noncomputable def couponMk (a : V → C)
    (κ : ∀ d : D, 𝟙_ C ⟶ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⊗
      (a (M.vert ((M.rot⁻¹ * M.flip) d)))ᘁ)
    (X : E → C) (ψ : ∀ f : F, 𝟙_ C ⟶ boundaryWord M o base X f)
    (Θ : ∀ d : D, ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d)) ⟶
      ((a (M.vert d))ᘁ ⊗ leg M o X d) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) d))) :
    space k C M o base :=
  mk k M o base (loopColour o a X) fun f =>
    cornerDress o base a κ X f (ψ f) ≫ listMap Θ (walk M (base f)) ≫
      listMap (loopConv o a X) (walk M (base f))

/-- The null graphs in the discs around the vertices, in the string-net space of the surface
without the vertices. For a dart `d₀`, a disc around the vertex `p` where `d₀` starts reaches
along the edge of `d₀` just beyond the strand of a graph `G` that crosses it. Graphs that agree
with `G` outside this disc are obtained by adding a loop coloured `A i` around `p`, joined to that
strand by an endomorphism `φ i` of the two; a loop coloured by the unit object is no loop, and
then `φ i` is an endomorphism of the strand alone. The value of such a graph in the disc, where
`p` is no obstacle, is the partial trace of `φ i` on the strand. The null graphs are the
combinations `∑ i, c i • Γ i` of these graphs whose values add up to zero with the coefficients
`c i`. The dart `d₀` is taken on the walk around its face that starts at the first side `base` of
that face. This is every dart when `base f` is a side of the face `f` for every `f`; for other
`base`, where the space of graphs is a default, no relation is imposed at the other darts. -/
noncomputable def crossRelations : Submodule k (space k C M o base) :=
  Submodule.span k
    {x | ∃ (G : Graph C M o base) (d₀ : D) (n : ℕ) (c : Fin n → k) (A : Fin n → C)
        (φ : ∀ i, ((loopAt (M.vert d₀) (A i) (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀ ⟶
          ((loopAt (M.vert d₀) (A i) (M.vert d₀))ᘁ : C) ⊗ leg M o G.1 d₀),
      d₀ ∈ walk M (base (M.face d₀)) ∧
      ∑ i, c i • traceLeft _ _ (φ i) = 0 ∧
      x = ∑ i, c i • couponMk k o base (loopAt (M.vert d₀) (A i))
            (fun d => η_ (loopAt (M.vert d₀) (A i) (M.vert ((M.rot⁻¹ * M.flip) d))) _) G.1 G.2
            (couponAt o (loopAt (M.vert d₀) (A i)) G.1 d₀ (φ i))}

/-- The string-net space of the closed surface of the combinatorial map `M`, for the category
`C`, as a vector space over `k`: formal combinations of coloured graphs modulo null graphs in
embedded discs, presented relative to the cell decomposition. The null graphs in discs that avoid
the vertices of `M`, inside a 2-cell or across an edge, give `StringNet.space`, the space of the
surface without the vertices; this space is divided by the null graphs in discs around one
vertex, `StringNet.crossRelations`. In particular a strand may be pulled across a vertex, and
this generates those relations.

See more: kirillov-string-net-turaev-viro p.6
See more: kirillov-string-net-turaev-viro p.7
Convention: closed Σ; Def. 3.1 in the equivalent form adapted to Δ: normal-form graphs, null graphs in discs in a cell, across an edge or around one vertex (these generate all, by general position); any pivotal linear C with bilinear ⊗; base f is a side of f, another base a default outside the source's domain. -/
noncomputable def closedSpace : ModuleCat.{max w u v t} k :=
  ModuleCat.of k (space k C M o base ⧸ crossRelations k C M o base)

/-- The natural map from the string-net space of the surface without the vertices of `M` to the
string-net space of the closed surface, induced by the inclusion of the surface without the
vertices into the surface: it sends a coloured graph dual to the cell decomposition to its
class in the closed surface. It is surjective, and two elements have the same image exactly when
they differ by a combination of the null graphs around the vertices.

See more: kirillov-string-net-turaev-viro p.12
See more: kirillov-string-net-turaev-viro p.9
Convention: `base f` is a side of the face `f`, as in `StringNet.space`; any other `base` is outside the source's domain, where the same quotient map is a default. -/
noncomputable def toClosed : space k C M o base →ₗ[k] closedSpace k C M o base :=
  (crossRelations k C M o base).mkQ

end Closed

end StringNet
