import Canon.WFoam.ArrowFoam
import Canon.WFoam.ArrowAlgebra
import Canon.RingTheory.GradedCompletionExp
import Canon.KashiwaraVergne.Tder
import Canon.Lemmas.WFoam.ArrowAugmentation
import Mathlib.LinearAlgebra.TensorProduct.Basic

/-!
# Homomorphic expansions of w-tangled foams

The homomorphic expansions `Z : wTF → 𝒜ˢʷ` of Bar-Natan and Dancso, *Finite type invariants
of w-knotted objects II*, Sections 2.3, 4.4 and 4.6, with the properties that enter the
correspondence with the solutions of the Kashiwara–Vergne problem: group-like values,
the values of the vertex and the wen read as arrow diagrams on strands, the value of the cap,
and v-smallness.

## Main definitions

* `WFoamB.IsHomomorphicExpansion`, `WFoamB.IsHomomorphicExpansionO`: homomorphic expansions of
  w-tangled foams and of orientable w-tangled foams with values in arrow diagrams.
* `WFoamB.IsHomomorphicExpansionOn K P`: expansions of orientable w-tangled foams that intertwine
  the operations in the set `P`.
* `WFoamB.capFreeWenjugationPositiveDiscOperations`: the operations of orientable w-tangled foams
  other than
  wenjugation of foams with caps and disc unzip at negative vertices.
* `WFoamB.ArrowSpace.IsGroupLike`: group-like elements of the completed space of arrow
  diagrams.
* `WFoamB.ArrowSpace.IsVertexValue`, `WFoamB.ArrowSpace.IsWenValue`: the values `V` and `W`
  of a family of maps `Z` on the vertex and the wen, as elements of the completed algebras of
  arrow diagrams on strands.
* `WFoamB.ArrowSpace.IsPlacedOnStrands`: an arrow diagram on strands, placed on some of
  several parallel strands, open or capped.
* `WFoamB.ArrowSpace.capValue`: the value `C` of a family of maps `Z` on the cap, a sequence
  of arrow diagrams on the capped strand.
* `WFoamB.ArrowSpace.IsVSmall`: the value of `Z` on the vertex is the exponential of primitive
  arrow diagrams without short arrows in degree one.
-/

namespace WFoamB

open Diagram TensorProduct

/-! ### Expansions -/

namespace IsHomomorphicExpansion

/-- The foam diagram obtained from the arrow diagram `d` when the arrows numbered in `S`
become positive crossings, the tail of the arrow on the over strand, and the other arrows
are removed. -/
def resolve (d : Diagram Unit) (S : Finset ℕ) : Diagram Bool :=
  (d.mapChords fun _ => true).removeChords
    ((List.range d.chords.length).filter fun c => c ∉ S)

variable {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
  (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool)

/-- The arrow diagrams with `m` arrows that give elements of degree `m` over the objects of
kind `α` of a presented circuit algebra: the valid arrow diagrams with `m` arrows all of
whose resolutions into foam diagrams are objects of kind `α`. -/
def ArrowGen (m : ℕ) (α : Skeleton M u) : Type :=
  {d : Diagram Unit // d.Valid ∧ d.chords.length = m ∧
    ∀ S : Finset ℕ, IsGenerated M u G (Quot.mk _ (resolve d S)) ∧
      FoamClass.skeleton (Quot.mk _ (resolve d S) : FoamClass M u) = α}

/-- The combination of foams that an arrow diagram with `m` arrows stands for: every arrow
is replaced by the difference of a positive crossing and no crossing, so that the diagram
becomes the sum over all sets `S` of its arrows of the foam in which the arrows of `S` are
crossings, with the sign `(-1) ^ (m - |S|)`. -/
noncomputable def resolution (K : Type*) [Field K] (m : ℕ) (α : Skeleton M u)
    (g : ArrowGen M u G m α) :
    {x : FoamClass M u // IsGenerated M u G x ∧ x.skeleton = α} →₀ K :=
  ∑ S ∈ (Finset.range m).powerset,
    Finsupp.single ⟨Quot.mk _ (resolve g.1 S), g.2.2.2 S⟩ ((-1) ^ (m - S.card))

/-- The wens that stand next to the end `ε` when a wen is composed at every tangle end: one at
a tangle end, none at a cap or at a leg of a vertex. -/
def endWens : End → List Mark :=
  Sum.elim (fun _ => [Mark.wen]) fun _ => []

/-- The diagram `d` composed with a wen at every tangle end, as in Definition 4.20: an edge
gets a wen next to each of its ends that is a tangle end. Nothing else changes; in particular
the closed components, the crossings and the vertices stay as they are. -/
def withEndWens {σ : Type} (d : Diagram σ) : Diagram σ :=
  d.setStrands (d.strands.map fun s => (s.1, endWens s.1 ++ s.2.1 ++ endWens s.2.2, s.2.2))

/-- The sequence `z'` of classes of arrow diagrams on skeleta with wens is the wenjugate of
the sequence `z`: in every degree its term is the wenjugate of the term of `z`, in which each
arrow diagram is multiplied by `-1` for every arrow tail and each vertex changes its type, so
that it lies on the skeleton of the wenjugate foam. -/
def IsWenjugate (K : Type*) [Field K] (z z' : ℕ → ArrowSpace.Raw K false) : Prop :=
  ∀ m, z' m = ArrowSpace.aux K false (Sum.inr ()) (z m)

end IsHomomorphicExpansion

variable (K : Type*) [Field K]

/-- A **homomorphic expansion of w-tangled foams** `Z : wTF → 𝒜ˢʷ`: maps from the foams of
each skeleton to the sequences, by degree, of arrow diagrams on that skeleton, such that

* `Z` is an `A`-expansion for `A` the arrow diagrams (`AlgStructure.IsAExpansion`): for a
  surjective linear projection `π` from the arrow diagrams with `m` arrows on each skeleton
  onto the piece `Iᵐ / Iᵐ⁺¹` of the associated graded structure, the linear extension of `Z`
  sends `Iᵐ` to sequences vanishing below degree `m`, and `gr Z ∘ π` is the identity. The
  projection is that of the source: an arrow diagram all of whose resolutions are foams with
  its skeleton goes to the class of the combination of foams in which each arrow becomes a
  positive crossing minus no crossing, which lies in `Iᵐ`.
* `Z` is homomorphic: it commutes with every wiring diagram, orientation switch, unzip and
  deletion of a long strand.
* `Z` commutes with wenjugation on the foams without wens. For an orientable w-tangled
  foam given by a diagram `d` without wens, the value of `Z` on the w-tangled foam `d`
  composed with a wen at every tangle end, closed components getting none, is the wenjugate
  of the value of `Z` on the w-tangled foam `d`: in every degree each arrow diagram is
  multiplied by `-1` for every arrow tail, on its skeleton with the vertex types exchanged,
  which is the skeleton with a wen at every tangle end by the wen relations.

See more: standard textbooks
See more: bar-natan-dancso-w-knotted-ii p.10
See more: bar-natan-dancso-w-knotted-ii p.11
See more: bar-natan-dancso-w-knotted-ii p.39
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: over any field K, in the source ℚ; a value of Z is the sequence of its terms by degree; I is the augmentation ideal: the combinations of foams of one skeleton whose coefficients add up to zero; the wenjugate of a foam without wens is taken in wTF, as the foam composed with a wen at every tangle end. -/
def IsHomomorphicExpansion
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) : Prop :=
  (∃ π : ∀ m α, ArrowSpace K false α m →ₗ[K] wTF.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen
          m α.1) (hg : ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m),
        ∃ h : IsHomomorphicExpansion.resolution WRel foamAux foamGen K m α.1 g ∈
            wTF.augSubmodule K m α,
          π m α (⟨ArrowSpace.of K false g.1, hg⟩ : ArrowSpace K false α m) =
            wTF.gradMk K m α ⟨_, h⟩) ∧
      AlgStructure.IsAExpansion wTF K π Z) ∧
    AlgStructure.IsHom wTF (Asw K) Z ∧
    ∀ (β : oSkeletonSig.Kind) (y : wTFo.Obj β) (d : Diagram Bool), d.Valid →
      Mark.wen ∉ d.marks → y.1 = Quot.mk _ d →
      ∀ (α α' : skeletonSig.Kind) (x : wTF.Obj α) (x' : wTF.Obj α'),
        x.1 = Quot.mk _ d → x'.1 = Quot.mk _ (IsHomomorphicExpansion.withEndWens d) →
        IsHomomorphicExpansion.IsWenjugate K (fun m => (Z α x m).1) (fun m => (Z α' x' m).1)

/-- A **homomorphic expansion of orientable w-tangled foams** `Z : wTFᵒ → 𝒜ˢʷ`: maps from
the orientable foams of each skeleton to the sequences, by degree, of arrow diagrams on that
skeleton, without the wen relations, such that

* `Z` is an `A`-expansion for `A` the arrow diagrams (`AlgStructure.IsAExpansion`): for a
  surjective linear projection `π` from the arrow diagrams with `m` arrows on each skeleton
  onto the piece `Iᵐ / Iᵐ⁺¹` of the associated graded structure, the linear extension of `Z`
  sends `Iᵐ` to sequences vanishing below degree `m`, and `gr Z ∘ π` is the identity. The
  projection is that of the source: an arrow diagram all of whose resolutions are foams with
  its skeleton goes to the class of the combination of foams in which each arrow becomes a
  positive crossing minus no crossing, which lies in `Iᵐ`.
* `Z` is homomorphic: it commutes with every wiring diagram, orientation switch, unzip,
  deletion of a long strand and wenjugation (a wen at every tangle end). A wen next to a cap
  can be removed, so the cap is its own wenjugate.

See more: bar-natan-dancso-w-knotted-ii p.10
See more: bar-natan-dancso-w-knotted-ii p.11
See more: bar-natan-dancso-w-knotted-ii p.46
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: the value of Z on a foam is the sequence of its terms by degree, over the field K; an arrow is a positive crossing minus no crossing, its tail on the over strand; Definition 2.5 asks wenjugation of all foams, so odd wheels on the cap vanish; the proof of Theorem 4.23 leaves them free. -/
def IsHomomorphicExpansionO
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) : Prop :=
  (∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g))
          m α.1) (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
            (fun g => foamGen (Sum.inl g)) K m α.1 g ∈
            wTFo.augSubmodule K m α,
          π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
            wTFo.gradMk K m α ⟨_, h⟩) ∧
      AlgStructure.IsAExpansion wTFo K π Z) ∧
    AlgStructure.IsHom wTFo (Aswo K) Z

/-- A skeleton of orientable w-tangled foams is **without caps** when it is the skeleton of a
diagram without caps. All diagrams with one skeleton have the same number of caps, so then none
of its diagrams has a cap. -/
def IsCapFree (s : oSkeletonSig.1) : Prop :=
  ∃ d : Diagram Bool, s.1 = Quot.mk _ d ∧ d.caps = 0

/-- In the skeleton `s` the end `ε` is the stem of a vertex of type `false`, a negative vertex,
and the edge at it runs between that stem and a cap, in either direction: the edge of a disc
unzip at a negative vertex. The types are read on a diagram without wens, as the diagrams of
orientable foams are. -/
def IsNegativeDisc (ε : End) (s : oSkeletonSig.1) : Prop :=
  ∃ (d : Diagram Bool) (v c : ℕ) (w : List Mark), s.1 = Quot.mk _ d ∧ d.Valid ∧
    Mark.wen ∉ d.marks ∧ ε = End.leg v 0 ∧ d.vertices.getD v true = false ∧
      ((End.leg v 0, w, End.cap c) ∈ d.strands ∨ (End.cap c, w, End.leg v 0) ∈ d.strands)

/-- The operations of orientable w-tangled foams with **wenjugation away from caps and disc
unzip at positive vertices**: all the wiring diagrams, orientation switches and deletions, the
unzips of edges between two vertices, the disc unzips at positive vertices, as in the figure
of Lemma 4.16 whose equation is (C), and wenjugation of the foams without caps, which at the
vertex gives unitarity (U). Left out are wenjugation of a foam with a cap and disc unzip at
a negative vertex: the wenjugate of the cap is the cap and that of a positive vertex with a cap
on its stem is a negative one, so either would make the odd wheels on the cap vanish.

See more: bar-natan-dancso-w-knotted-ii p.47
See more: bar-natan-dancso-w-knotted-ii p.43
Convention: disc unzip is taken at positive vertices, as in the figure of Lemma 4.16, and wenjugation off caps, as in the proof of Theorem 4.23; disc unzip at negative vertices or wenjugation of capped foams, if asked too, would each force an even Duflo function. -/
def capFreeWenjugationPositiveDiscOperations : Set oSkeletonSig.2.1 :=
  {β | (∀ s, β = Sum.inr (Sum.inr (), s) → IsCapFree s) ∧
    ∀ ε s, β = Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) → ¬IsNegativeDisc ε s}

/-- An **expansion of orientable w-tangled foams that commutes with the operations in `P`**: an
`A`-expansion of `wTFo` for the arrow diagrams, as in `IsHomomorphicExpansionO`, with the
filtration and the associated graded structure of all of `wTFo`, that intertwines each operation
in `P` with that of arrow diagrams. For the set of all operations these are the homomorphic
expansions.

See more: bar-natan-dancso-w-knotted-ii p.10
See more: bar-natan-dancso-w-knotted-ii p.47
Convention: wider than Definition 2.5 by the set P: P = all is exactly that definition, proved in tests; a smaller P is a separate, weaker condition, used as the proof of Theorem 4.23 needs only some operations. Filtration, grad and π stay those of the full wTFo; values by degree, over K. -/
def IsHomomorphicExpansionOn (P : Set oSkeletonSig.2.1)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) : Prop :=
  (∃ π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α,
      (∀ m α (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g))
          m α.1) (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
        ∃ h : IsHomomorphicExpansion.resolution ORel ofoamAux
            (fun g => foamGen (Sum.inl g)) K m α.1 g ∈
            wTFo.augSubmodule K m α,
          π m α (⟨ArrowSpace.of K true g.1, hg⟩ : ArrowSpace K true α m) =
            wTFo.gradMk K m α ⟨_, h⟩) ∧
      AlgStructure.IsAExpansion wTFo K π Z) ∧
    ∀ (β : oSkeletonSig.Op)
      (a : ∀ i : Fin (oSkeletonSig.dom β).length, wTFo.Obj ((oSkeletonSig.dom β).get i)),
      β ∈ P → Z (oSkeletonSig.cod β) (wTFo.op β a) = (Aswo K).op β (fun i => Z _ (a i))

/-! ### Group-like elements -/

namespace ArrowSpace

variable (o : Bool)

/-- The part of the coproduct of an arrow diagram `d` with `p` arrows in the first factor:
the sum over all sets `S` of `p` arrows of `d` of the tensor product of `d` with only the
arrows of `S` kept and `d` with the arrows of `S` removed. -/
noncomputable def split (p : ℕ) (d : Diagram Unit) : Raw K o ⊗[K] Raw K o :=
  ∑ S ∈ (Finset.range d.chords.length).powersetCard p,
    of K o (d.removeChords ((List.range d.chords.length).filter fun c => c ∉ S)) ⊗ₜ[K]
      of K o (d.removeChords ((List.range d.chords.length).filter fun c => c ∈ S))

/-- An arrow diagram `d` lies **on the foam skeleton** `s`, a skeleton of w-tangled foams
(`o = false`) or of orientable w-tangled foams (`o = true`), when the diagram obtained from `d`
by removing its arrows is one of the diagrams of the class `s`. -/
def IsOnSkeleton : ∀ o : Bool, (foamSig o).Kind → Diagram Unit → Prop
  | false, s, d => (Quot.mk _ d.skeleton : Skeleton WRel foamAux) = s.1
  | true, s, d => (Quot.mk _ d.skeleton : Skeleton ORel ofoamAux) = s.1

/-- A sequence `x = (x₀, x₁, …)` of arrow diagrams on a foam skeleton `T`, with `x_m` of degree
`m`, which stands for the element `x₀ + x₁ + ⋯` of the completed space of arrow diagrams on `T`,
is **group-like** when `Δ x = x ⊗ x` and the term `x₀` of degree zero is the empty arrow diagram
on `T`, the unit. Here the coproduct `Δ` sends an arrow diagram `D` to the sum of `D' ⊗ D''`
over all ways to split the set of the arrows of `D` into two subsets, `D'` keeping the arrows of
the first and `D''` those of the second, so that `Δ x = x ⊗ x` says: for all `p` and `q`, the
part of `Δ x_(p+q)` with `p` arrows in the first factor and `q` in the second is `x_p ⊗ x_q`.

See more: bar-natan-dancso-w-knotted-ii p.40
See more: bar-natan-dancso-w-knotted-ii p.40
See more: bar-natan-dancso-w-knotted-ii p.39
Convention: x is the sequence of its terms, over any field; the unit is the class of a valid diagram without arrows whose skeleton is T; Δ x_m is computed on any combination of diagrams with m arrows that represents x_m, in the tensor square of the classes of all diagrams: the result does not depend on it. -/
def IsGroupLike {s : (foamSig o).Kind} (x : ∀ m, ArrowSpace K o s m) : Prop :=
  (∃ d : Diagram Unit, d.Valid ∧ d.chords = [] ∧ IsOnSkeleton o s d ∧ (x 0).1 = of K o d) ∧
    ∃ y : ℕ → Diagram Unit →₀ K, (∀ m, mk K o (y m) = (x m).1) ∧
    (∀ m, ∀ d ∈ (y m).support, d.chords.length = m) ∧
    ∀ p q, ((y (p + q)).sum fun d c => c • split K o p d) = (x p).1 ⊗ₜ[K] (x q).1

end ArrowSpace

/-! ### The values of an expansion on the vertex, the cap and the wen -/

/-- The circuit algebra of w-tangled foams (`o = false`) or of orientable w-tangled foams
(`o = true`). -/
abbrev foam : ∀ o : Bool, AlgStructure (foamSig o)
  | false => wTF
  | true => wTFo

/-- The positive vertex, a generator of the w-tangled foams and of the orientable w-tangled
foams, with its skeleton: the vertex of type `true` at which the inner and the outer edge
merge into the stem. -/
def vertexGen : ∀ o : Bool, Σ β : (foamSig o).Kind, (foam o).Obj β
  | false => wTF.gen (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))
  | true => wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))

/-- The cap, a generator of the w-tangled foams and of the orientable w-tangled foams, with
its skeleton. -/
def capGen : ∀ o : Bool, Σ β : (foamSig o).Kind, (foam o).Obj β
  | false => wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))
  | true => wTFo.gen (Sum.inr (Sum.inr ()))

namespace ArrowSpace

variable (o : Bool)

/-- The sequence `y` of elements of the space of arrow diagrams is the element `X` of the
completed algebra of arrow diagrams on `n` strands placed on the skeleton `s`, strand `i` on
the edge that starts at the end `e i`: for every degree `m`, the term `y m` is the class of
a combination of diagrams on strands, placed on `s`, that represents the term of degree `m`
of `X`. -/
def IsPlaced {n : ℕ} (s : Diagram Unit) (e : Fin n → End)
    (X : GradedCompletion (ArrowAlgebra.degreePart K n)) {k : (foamSig o).Kind}
    (y : ∀ m, ArrowSpace K o k m) : Prop :=
  ∀ m, ∃ x : MonoidAlgebra K (StrandDiagram n),
    ArrowAlgebra.mk K n x = GradedCompletion.component (ArrowAlgebra.degreePart K n) m X ∧
      mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff) = (y m).1

/-- `V` is the **value of `Z` on the vertex**, `V = Z(vertex) ∈ 𝒜ˢʷ(vertex) ≅ 𝒜ˢʷ(↑₂)`: the
element of the completed algebra `𝒜ˢʷ(↑₂)` of arrow diagrams on two strands that is the value
of `Z` on the positive vertex under the identification of arrow diagrams on a vertex with
arrow diagrams on two strands. The first strand is the outer edge and the second strand the
inner edge, both running into the vertex, and the stem carries no arrow end.

See more: bar-natan-dancso-w-knotted-ii p.40
See more: bar-natan-dancso-w-knotted-ii p.39
Convention: Z is any family of maps from the foams of each skeleton to sequences of arrow diagrams, in the source a homomorphic expansion; V is named by the relation that V, placed on the two edges, is Z of the vertex; strands are numbered from 0, strand 0 the outer edge. -/
def IsVertexValue (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) : Prop :=
  IsPlaced K o (vertex true) ![End.tangle 0, End.tangle 1] V
    (Z (vertexGen o).1 (vertexGen o).2)

/-- The linear map from the algebra of arrow diagrams on `n` strands to the space of all
arrow diagrams on foam skeleta, modulo the relations, that places a diagram on the edges of
the skeleton `s`, a valid diagram without arrows, strand `i` on the edge that starts at the
end `e i`: the class of a combination of diagrams on strands goes to the class of the placed
combination. Placing sends the relations TC, 4T and RI between diagrams on strands to
relations between arrow diagrams on foam skeleta, so the map is defined on classes. -/
noncomputable def placeMap {n : ℕ} (s : Diagram Unit) (e : Fin n → End) (hs : s.Valid)
    (hb : ∀ x ∈ s.marks, x = Mark.wen) (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) :
    ArrowAlgebra K n →ₗ[K] Raw K o where
  toFun a := Quotient.liftOn' a
    (fun x => mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff))
    (fun x y h => (Submodule.Quotient.eq _).2
      (Submodule.span_le.2 (subset_ideal K o)
        (StrandDiagram.placeLin_sub_mem_span K o s e hs hb he (Quotient.sound' h))))
  map_add' a b := by
    induction a using Quotient.inductionOn' with | _ x => ?_
    induction b using Quotient.inductionOn' with | _ y => ?_
    change mk K o (Finsupp.mapDomain (StrandDiagram.place s e) (x + y).coeff) =
      mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff) +
        mk K o (Finsupp.mapDomain (StrandDiagram.place s e) y.coeff)
    rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add]
  map_smul' c a := by
    induction a using Quotient.inductionOn' with | _ x => ?_
    change mk K o (Finsupp.mapDomain (StrandDiagram.place s e) (c • x).coeff) =
      c • mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff)
    rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, map_smul]

/-- The skeleton of `m` parallel strands without arrows, open or capped: strand `j` runs from
the tangle end `j` up to the tangle end `m + j` or, when `capped` is true, up to the cap
number `j`. -/
def strands (capped : Bool) (m : ℕ) : Diagram Unit :=
  Diagram.mk (if capped then m else m + m) [] (if capped then m else 0)
    ((List.range m).map fun j =>
      (End.tangle j, [], if capped then End.cap j else End.tangle (m + j))) [] []

/-- The strands carry no marks. -/
theorem strands_marks (capped : Bool) (m : ℕ) : (strands capped m).marks = [] := by
  unfold Diagram.marks Diagram.words
  rw [List.flatten_eq_nil_iff]
  intro l hl
  rcases List.mem_append.1 hl with h | h
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 h
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hs
    rfl
  · exact absurd h List.not_mem_nil

/-- The skeleton of parallel strands is a valid diagram. -/
theorem valid_strands (capped : Bool) (m : ℕ) : (strands capped m).Valid := by
  have hp : ∀ (f g : ℕ → End) (l : List ℕ),
      (l.flatMap fun j => [f j, g j]).Perm (l.map f ++ l.map g) := by
    intro f g l
    induction l with
    | nil => exact List.Perm.nil
    | cons a l ih =>
      rw [List.flatMap_cons, List.map_cons, List.map_cons, List.cons_append, List.cons_append,
        List.nil_append]
      exact List.Perm.cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)
  refine ⟨?_, ?_⟩
  · have h1 : (strands capped m).strandEnds = (List.range m).flatMap fun j =>
        [End.tangle j, if capped then End.cap j else End.tangle (m + j)] := by
      unfold Diagram.strandEnds
      change ((List.range m).map _).flatMap _ = _
      rw [List.flatMap_map]
    rw [h1]
    refine (hp _ _ _).trans ?_
    cases capped
    · change List.Perm _ ((List.range (m + m)).map End.tangle ++ [] ++ [])
      rw [List.append_nil, List.append_nil, List.range_add, List.map_append, List.map_map]
      exact List.Perm.refl _
    · change List.Perm _ ((List.range m).map End.tangle ++ [] ++ (List.range m).map End.cap)
      rw [List.append_nil]
      exact List.Perm.refl _
  · rw [strands_marks]
    exact List.Perm.refl _

/-- The skeleton of parallel strands carries no arrow end. -/
theorem bare_strands (capped : Bool) (m : ℕ) :
    ∀ x ∈ (strands capped m).marks, x = Mark.wen := by
  rw [strands_marks]
  exact fun x hx => absurd hx List.not_mem_nil

/-- Every strand of the skeleton of `m` parallel strands starts at its tangle end. -/
theorem strands_start (capped : Bool) {n m : ℕ} (i : Fin n ↪ Fin m) (j : Fin n) :
    ∃ t ∈ (strands capped m).strands, t.1 = End.tangle (i j) :=
  ⟨_, List.mem_map.2 ⟨i j, List.mem_range.2 (i j).2, rfl⟩, rfl⟩

/-- The sequence `y` is the **arrow diagram `D` placed on strands `i 0`, …, `i (n - 1)`**,
the source's `D^{i₁ i₂ … iₙ}`: `D` is an element of the completed algebra `𝒜ˢʷ(↑ₙ)` of arrow
diagrams on `n` strands, and it is drawn on `m` parallel strands, numbered from left to
right, its strand number `j` on the strand number `i j` and nothing on the other strands.
The `m` strands are open or, when `capped` is true, each closed by a cap at its top, as for
the values `C¹ = e^{c(x)}` and `C² = e^{c(y)}` on two capped strands; on a capped strand the
last arrow end of the diagram comes next to the cap. The placed diagram is given by its
terms: for every degree `d`, the term `y d` is the class, among the arrow diagrams on foam
skeleta modulo the relations, of the term of degree `d` of `D` drawn on the `m` strands.

See more: bar-natan-dancso-w-knotted-ii p.41
See more: bar-natan-dancso-w-knotted-ii p.44
Convention: strands are numbered from 0 and i is injective; D is a series and its placement is the sequence, by degree, of classes in the space of all arrow diagrams on foam skeleta modulo the relations, over a field K; the strands are open or all capped at the top (capped = true). -/
def IsPlacedOnStrands (capped : Bool) {n m : ℕ} (i : Fin n ↪ Fin m)
    (D : GradedCompletion (ArrowAlgebra.degreePart K n)) (y : ℕ → Raw K o) : Prop :=
  ∀ d, y d = placeMap K o (strands capped m) (fun j => End.tangle (i j)) (valid_strands capped m)
    (bare_strands capped m) (strands_start capped i)
    (GradedCompletion.component (ArrowAlgebra.degreePart K n) d D)

/-- The **value of `Z` on the cap**, `C := Z(cap) ∈ 𝒜ˢʷ(cap)`: the sequence, by degree, of
arrow diagrams on the skeleton of the cap that the family of maps `Z` assigns to the cap, a
generator of the w-tangled foams and of the orientable w-tangled foams. Its terms are given
as elements of the space of all arrow diagrams on foam skeleta modulo the relations, of which
the arrow diagrams on the skeleton of the cap, in each degree, form a subspace.

See more: bar-natan-dancso-w-knotted-ii p.40
Convention: on a homomorphic expansion this is the source's C = Z(cap); the same reading, a default outside that domain, is made for every family Z of maps; the value is the sequence of its terms by degree, in the space of arrow diagrams on all skeleta modulo the relations; the strand runs towards the cap. -/
def capValue (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) :
    ℕ → Raw K o :=
  fun m => (Z (capGen o).1 (capGen o).2 m).1

/-- `W` is the **value of `Z` on the wen**: the element of the completed algebra `𝒜ˢʷ(↑₁)`
of arrow diagrams on one strand that, placed on the strand after the wen, is the value of
`Z` on the wen. For `W = 1` this says that the value of `Z` on the wen is the skeleton of the
wen without arrows.

See more: bar-natan-dancso-w-knotted-ii p.40
Convention: Z is any family of maps from the w-tangled foams of each skeleton to sequences of arrow diagrams, in the source a homomorphic expansion; W is placed on the strand after the wen, in the direction of the strand. -/
def IsWenValue (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (W : GradedCompletion (ArrowAlgebra.degreePart K 1)) : Prop :=
  IsPlaced K false wen ![End.tangle 0] W (Z (wTF.gen (Sum.inr ())).1 (wTF.gen (Sum.inr ())).2)

variable [CharZero K]

/-- `Z` is **v-small**: `Z(vertex) = e^v` in `𝒜ˢʷ(↑₂)`, where `v` is a combination of
primitive arrow diagrams without short arrows in degree one. The primitive arrow diagrams on
two strands are the wheels `ι(b)` of combinations `b` of cyclic words and the trees
`u(D, α)` of tangential derivations `D` and scalars `α` in `a₂`; the scalars `α` are the
coefficients of the two short arrows, which the normalisation of `KV.tder K 2` leaves out of
`D`. So `Z` is v-small when the value of `Z` on the vertex is `exp (ι(b) + u(D, 0))` for
some `b` in `tr₂` and some `D` in `tder₂`.

See more: bar-natan-dancso-w-knotted-ii p.40
See more: bar-natan-dancso-w-knotted-ii p.38
Convention: on homomorphic expansions this is the source's v-small; the same formula is a default for any other family Z. The primitives on two strands are the combinations of wheels and of trees with head above tails, as described in the source; one-wheels vanish, so wheels give no short arrow. -/
def IsVSmall (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) : Prop :=
  ∃ (b : KV.tr K (Fin 2)) (D : KV.tder K 2),
    IsVertexValue K o Z (GradedCompletion.exp
      (ArrowAlgebra.wheelSum (Submodule.Quotient.mk b) + ArrowAlgebra.upper D 0))

end ArrowSpace

end WFoamB
