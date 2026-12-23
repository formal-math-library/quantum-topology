import Canon.Algebra.CircuitAlgebra.Presented

/-!
# The circuit algebra of skeleta of w-tangled foams

The skeleton of a w-tangled foam is what is left of it once its crossings are forgotten.  Skeleta
form a directed circuit algebra `WFoam.Skeleta`, presented by the foam vertices, the cap and the
wen (`WFoam.SkeletonGen`), subject to the relations `W²`, `CW` and `TV` (`WFoam.SkeletonRel`).

## Main definitions

* `WFoam.VertexLeg`: the three strands that meet at a foam vertex.
* `WFoam.SkeletonGen`: the generators, by their numbers of incoming and outgoing legs.
* `WFoam.SkeletonRel`: the relations `W²`, `CW` and `TV` on the free directed circuit algebra.
* `WFoam.Skeleta`, `WFoam.Skeleton`: the circuit algebra of skeleta and its elements.
* `WFoam.Skeleta.of`: a generator as a skeleton.
* `WFoam.pairingP`: the skeleton of a crossing, two strands side by side.

## See more

* D. Bar-Natan and Z. Dancso, *Finite type invariants of w-knotted objects II*, Sections 4.1
  and 4.2.
-/

namespace WFoam

open DirectedCircuitAlgebra

/-- The three strands that meet at a foam vertex: the stem, along which the two rings are one,
and the inner and the outer strand, the thin and the thick ring. -/
inductive VertexLeg : Type
  /-- The stem of the vertex. -/
  | stem
  /-- The inner edge (the thin ring). -/
  | inner
  /-- The outer edge (the thick ring). -/
  | outer
  deriving DecidableEq

/-- The three strands at a vertex form a finite type. -/
instance instFintypeVertexLeg : Fintype VertexLeg :=
  ⟨{.stem, .inner, .outer}, fun x => by cases x <;> simp⟩

/-- The number of strands that run into a vertex, when the strand `l` runs into it exactly if
`incoming l = true`. -/
def inCount (incoming : VertexLeg → Bool) : ℕ :=
  (incoming .stem).toNat + (incoming .inner).toNat + (incoming .outer).toNat

/-- The generators of the circuit algebra of skeleta: `SkeletonGen p q` holds those with `p`
incoming and `q` outgoing legs.

A foam vertex `vertex incoming ccw` has three strands, marked stem, inner and outer.  The strand
`l` runs into the vertex if `incoming l = true` and out of it otherwise, and `ccw` is the cyclic
orientation, which tells the two kinds of vertex apart.  Each kind is there once for each of the
eight ways of directing the three strands.  The cap is a strand that ends in a cap, so its one leg
is incoming.  The wen has one incoming and one outgoing leg.

See more: bar-natan-dancso-w-knotted-ii p.33
Convention: `ccw = true` is the positive (merging) kind of vertex and `ccw = false` the negative (splitting) kind, of opposite cyclic orientation; legs are numbered incoming first, then outgoing, each group in the order stem, inner, outer; the one leg of the cap is incoming. -/
inductive SkeletonGen : ℕ → ℕ → Type
  /-- A foam vertex with strand directions `incoming` and cyclic orientation `ccw`. -/
  | vertex (incoming : VertexLeg → Bool) (ccw : Bool) :
      SkeletonGen (inCount incoming) (3 - inCount incoming)
  /-- The cap: a strand that ends in a cap. -/
  | cap : SkeletonGen 1 0
  /-- The wen, drawn as a `w` on a strand. -/
  | wen : SkeletonGen 1 1

/-- A generator as an element of the free directed circuit algebra: the generator at the one
input of the identity diagram. -/
noncomputable def freeGen {p q : ℕ} (g : SkeletonGen p q) : (Free SkeletonGen).C (p, q) :=
  Quot.mk _ ⟨1, fun _ => (p, q), WiringDiagram.id (p, q), fun _ => g⟩

/-- The types of the inputs of `wenAll t`: the input `none` of type `t`, and an input of type
`(1, 1)` for each leg of `t`. -/
def wenAllIns (t : ℕ × ℕ) : Option (Fin t.1 ⊕ Fin t.2) → ℕ × ℕ
  | none => t
  | some _ => (1, 1)

/-- The arcs of `wenAll t`, from tail to head: an outer incoming point runs into its own input of
type `(1, 1)`, and that input into the matching incoming leg of the middle input; an outgoing
leg of the middle input runs into its own input of type `(1, 1)`, and that input to the matching
outer outgoing point. -/
def wenAllArc (t : ℕ × ℕ) :
    Fin t.1 ⊕ (Σ i, Fin (wenAllIns t i).2) → Fin t.2 ⊕ (Σ i, Fin (wenAllIns t i).1)
  | Sum.inl a => Sum.inr ⟨some (Sum.inl a), (0 : Fin 1)⟩
  | Sum.inr ⟨none, b⟩ => Sum.inr ⟨some (Sum.inr b), (0 : Fin 1)⟩
  | Sum.inr ⟨some (Sum.inl a), _⟩ => Sum.inr ⟨none, a⟩
  | Sum.inr ⟨some (Sum.inr b), _⟩ => Sum.inl b

/-- The inverse of `wenAllArc t`, from head to tail. -/
def wenAllInv (t : ℕ × ℕ) :
    Fin t.2 ⊕ (Σ i, Fin (wenAllIns t i).1) → Fin t.1 ⊕ (Σ i, Fin (wenAllIns t i).2)
  | Sum.inl b => Sum.inr ⟨some (Sum.inr b), (0 : Fin 1)⟩
  | Sum.inr ⟨none, a⟩ => Sum.inr ⟨some (Sum.inl a), (0 : Fin 1)⟩
  | Sum.inr ⟨some (Sum.inl a), _⟩ => Sum.inl a
  | Sum.inr ⟨some (Sum.inr b), _⟩ => Sum.inr ⟨none, b⟩

/-- The wiring diagram that cuts every leg of its middle input, of type `t`, by an input of type
`(1, 1)`, and has no closed circle.  With wens at these inputs it puts a wen on every leg. -/
def wenAll (t : ℕ × ℕ) : WiringDiagram (wenAllIns t) t where
  arc :=
    { toFun := wenAllArc t
      invFun := wenAllInv t
      left_inv := by
        rintro (a | ⟨(_ | (a | b)), x⟩)
        · rfl
        · rfl
        · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl
        · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl
      right_inv := by
        rintro (b | ⟨(_ | (a | b)), x⟩)
        · rfl
        · rfl
        · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl
        · obtain rfl : x = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
          rfl }
  circles := 0

/-- An element of the free directed circuit algebra with a wen put on each of its legs. -/
noncomputable def withWens {t : ℕ × ℕ} (x : (Free SkeletonGen).C t) : (Free SkeletonGen).C t :=
  (Free SkeletonGen).act (wenAll t) fun i =>
    match i with
    | none => x
    | some _ => freeGen SkeletonGen.wen

/-- The arcs of `wenChain`: the outer incoming point runs into the input `0`, the input `0` into
the input `1`, and the input `1` to the outer outgoing point. -/
def wenChainArc : Fin 1 ⊕ (Σ _ : Fin 2, Fin 1) → Fin 1 ⊕ (Σ _ : Fin 2, Fin 1)
  | Sum.inl _ => Sum.inr ⟨0, 0⟩
  | Sum.inr ⟨i, _⟩ => if i = 0 then Sum.inr ⟨1, 0⟩ else Sum.inl 0

/-- The inverse of `wenChainArc`. -/
def wenChainInv : Fin 1 ⊕ (Σ _ : Fin 2, Fin 1) → Fin 1 ⊕ (Σ _ : Fin 2, Fin 1)
  | Sum.inl _ => Sum.inr ⟨1, 0⟩
  | Sum.inr ⟨i, _⟩ => if i = 0 then Sum.inl 0 else Sum.inr ⟨0, 0⟩

/-- The wiring diagram of type `(1, 1)` that puts two inputs of type `(1, 1)` in a row, with no
closed circle. -/
def wenChain : WiringDiagram (fun _ : Fin 2 => ((1, 1) : ℕ × ℕ)) (1, 1) where
  arc :=
    { toFun := wenChainArc
      invFun := wenChainInv
      left_inv := by decide
      right_inv := by decide }
  circles := 0

/-- The empty correspondence between the legs of no inputs. -/
def noInputs (f g : Fin 0 → ℕ) : (Σ i : Fin 0, Fin (f i)) ≃ (Σ i : Fin 0, Fin (g i)) where
  toFun p := p.1.elim0
  invFun p := p.1.elim0
  left_inv p := p.1.elim0
  right_inv p := p.1.elim0

/-- The bare strand as an element of the free directed circuit algebra: no generator, one arc
from the incoming to the outgoing point, and no closed circle. -/
noncomputable def freeStrand : (Free SkeletonGen).C (1, 1) :=
  Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i,
    { arc := (Equiv.refl (Fin 1)).sumCongr (noInputs _ _), circles := 0 },
    fun i => Fin.elim0 i⟩

/-- The relations of the circuit algebra of skeleta, as a relation on the elements of each type
`t` of the free directed circuit algebra on `SkeletonGen`:

* `W²`: two wens in a row are the bare strand;
* `CW`: the cap with a wen on its leg is the cap;
* `TV`: a vertex with a wen on each of its three legs is the vertex of the other kind with the
  same strand directions.

See more: bar-natan-dancso-w-knotted-ii p.33
Convention: `TV` is read for every way of directing the strands and from either kind of vertex: three wens turn `vertex incoming ccw` into `vertex incoming (!ccw)`, the strands of the two sides matched by their marks stem, inner and outer. -/
inductive SkeletonRel : ∀ t : ℕ × ℕ, (Free SkeletonGen).C t → (Free SkeletonGen).C t → Prop
  /-- `W²`: two wens in a row are no wen. -/
  | wenWen : SkeletonRel (1, 1)
      ((Free SkeletonGen).act wenChain fun _ => freeGen SkeletonGen.wen) freeStrand
  /-- `CW`: a wen on the leg of the cap disappears. -/
  | cappedWen : SkeletonRel (1, 0) (withWens (freeGen SkeletonGen.cap))
      (freeGen SkeletonGen.cap)
  /-- `TV`: a vertex with a wen on each leg is the vertex of the other kind. -/
  | twistedVertex (incoming : VertexLeg → Bool) (ccw : Bool) :
      SkeletonRel (inCount incoming, 3 - inCount incoming)
        (withWens (freeGen (SkeletonGen.vertex incoming ccw)))
        (freeGen (SkeletonGen.vertex incoming !ccw))

/-- The relations `W²`, `CW` and `TV` as a set of pairs in each type, the form that `Presented`
takes. -/
def skeletonRelations (t : ℕ × ℕ) : Set ((Free SkeletonGen).C t × (Free SkeletonGen).C t) :=
  {p | SkeletonRel t p.1 p.2}

/-- The circuit algebra of skeleta `S`: the directed circuit algebra presented by the foam
vertices, the cap and the wen, subject to the relations `W²`, `CW` and `TV`. -/
noncomputable def Skeleta : DirectedCircuitAlgebra.{0} :=
  Presented SkeletonGen skeletonRelations

/-- A skeleton with `p` incoming and `q` outgoing legs: an element of `S` of type `(p, q)`. -/
abbrev Skeleton (p q : ℕ) : Type :=
  Skeleta.C (p, q)

/-- A generator of the circuit algebra of skeleta as a skeleton: the class in `S` of the
generator in the free directed circuit algebra.

See more: bar-natan-dancso-w-knotted-ii p.33 -/
noncomputable def Skeleta.of {p q : ℕ} (g : SkeletonGen p q) : Skeleton p q :=
  Quot.mk _ (freeGen g)

/-- The two strands side by side as an element of the free directed circuit algebra: no
generator, an arc from the first incoming to the first outgoing point and an arc from the second
incoming to the second outgoing point, and no closed circle. -/
noncomputable def freePairing : (Free SkeletonGen).C (2, 2) :=
  Quot.mk _ ⟨0, fun i : Fin 0 => Fin.elim0 i,
    { arc := (Equiv.refl (Fin 2)).sumCongr (noInputs _ _), circles := 0 },
    fun i => Fin.elim0 i⟩

/-- The skeleton `P` of a crossing: the wiring with two incoming and two outgoing legs that
joins the first incoming leg to the first outgoing leg and the second incoming leg to the second
outgoing leg, with no generator and no closed circle.  With the incoming legs numbered `1`, `2`
and the outgoing legs `3`, `4`, it joins the leg `1` with the leg `3` and the leg `2` with the
leg `4`.  The skeleton map sends both crossings to it.

See more: bar-natan-dancso-w-knotted-ii p.33
Convention: the legs of a skeleton of type `(2, 2)` are numbered `1`, `2` for the incoming and `3`, `4` for the outgoing ones, so `P` joins the `i`-th incoming leg to the `i`-th outgoing leg. -/
noncomputable def pairingP : Skeleton 2 2 :=
  Quot.mk _ freePairing

end WFoam
