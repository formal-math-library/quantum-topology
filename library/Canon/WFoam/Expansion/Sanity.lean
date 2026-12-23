import Canon.WFoam.Expansion
import Canon.WFoam.ArrowFoam.Sanity
import Canon.WFoam.Foam.Sanity
import Canon.WFoam.AlgStructure.Sanity
import Canon.WFoam.ArrowAlgebra.Sanity
import Canon.Lemmas.WFoam.ArrowAugmentation
import Canon.Lemmas.WFoam.ArrowCoproductJuxt
import Canon.Lemmas.WFoam.ArrowCoproductRel
import Canon.Lemmas.WFoam.ArrowDegree
import Canon.Lemmas.WFoam.ArrowSplit
import Canon.Lemmas.WFoam.Classify.Equivalence
import Canon.Lemmas.WFoam.Classify.MirrorDiscs
import Canon.Lemmas.WFoam.Classify.NegativeVertex
import Canon.Lemmas.WFoam.Classify.OfEquations
import Canon.Lemmas.WFoam.EndWens
import Canon.Lemmas.WFoam.GroupLikeOps
import Canon.Lemmas.WFoam.ShortArrowCentral
import Canon.Lemmas.WFoam.VertexOnto
import Canon.Lemmas.WFoam.VertexOntoWen
import Canon.Lemmas.WFoam.PlaceVertexMem
import Canon.Lemmas.WFoam.PlaceWenMem
import Canon.Lemmas.WFoam.Symbol.ArrowsToGraded
import Canon.Lemmas.WFoam.Symbol.Generated
import Canon.Lemmas.WFoam.WenStrand
import Canon.Lemmas.WFoam.WenStrandPush
import Canon.Lemmas.WFoam.Wen.FromExpansion
import Canon.Lemmas.KashiwaraVergne.DufloDegreeThree
import Canon.Lemmas.KashiwaraVergne.DufloDegreeTwo
import Canon.Lemmas.RingTheory.GradedCompletionLogExp

/-!
# Tests for homomorphic expansions of w-tangled foams

The projection from arrow diagrams to foams is computed on the single arrow; a homomorphic
expansion sends the positive crossing to the two strands without crossing plus, in degree one,
the arrow from the over strand to the under strand, and it commutes with wenjugation, for
orientable foams as an operation and for w-tangled foams on the orientable foams read as
w-tangled foams (the skeleta of the crossings and of the vertices are without caps, that of the
cap is not, and a homomorphic expansion has no term of odd degree on the cap; with wenjugation
on all skeleta the expansions on a set of skeleta are the homomorphic ones); every orientable
foam has a diagram without wens, and a wen at every tangle end leaves closed components alone,
gives in `wTF` the diagram with all crossings and vertices changed, and acts on every arrow
diagram without wens by `-1` for every arrow tail; wenjugation changes the sign of this arrow,
the single arrow is not its own wenjugate, and the value on the negative crossing minus the
value on the two strands is minus
the arrow in degree one; the values on the positive crossing with a wen at each of its four
ends and on the vertex with a wen on each of its three edges are the wenjugates of the values
on the crossing and on the vertex. A homomorphic expansion commutes with the
orientation switches, the unzips and the deletions of long strands: the switch of the over
strand changes the sign of the arrow of the crossing, and the deletion of the over strand sends
the values on the crossing and on the two strands to the same element in every degree; and two
homomorphic expansions with the same values on the generators are equal (Section 4.4).
Group-like, v-small homomorphic expansions exist over every field of characteristic zero, one for
each solution of the generalized Kashiwara–Vergne problem with an even Duflo function, and their
values on the vertex and the cap satisfy R4, (U) and (C); the cap is its own wenjugate, and an
expansion whose Duflo function is not even does not commute with wenjugation at the cap. With the
fewer operations of the proof of Theorem 4.23 there is one expansion for each solution, whatever
the odd part of its Duflo function. Skeleta
are group-like and their multiples are not: among the rational multiples of the skeleton of the
vertex only the skeleton itself is group-like, and the zero sequence is not; the term of degree
zero of a group-like element is not zero, and the augmentation is `1` on it. The coproduct
vanishes on the combinations of diagrams that are zero in the space of arrow diagrams, so it is
a linear map on that space, and a sequence is group-like exactly when `Δ x = x ⊗ x` for this
map: the condition does not depend on the combinations that represent the terms. The vertex, the
cap, the wen and the parallel arrows lie on the skeleta of their generators, and the vertex does
not lie on the skeleton of the crossing. The exponential of the single arrow, whose term
of degree `m` is the diagram with `m` parallel arrows between two strands divided by `m!`, is
group-like (the value of an expansion on the crossing, Lemma 4.10): the coproduct is computed on
the diagrams with parallel arrows, which are the powers of the arrow for the composition of
tangles, and the single arrow is primitive; wenjugation sends the exponential of the arrow to
the exponential of minus the arrow. In positive degrees the condition is tested with
the weights of arrow diagrams, which are multiplicative for the coproduct: among the sequences
of multiples of parallel arrows the group-like ones are exactly the exponentials `e^(ta)`, and
a sequence that stops after the arrow, such as `1 + a`, is not group-like. The group-like
elements are closed under all the operations, the wiring diagrams and the auxiliary operations,
and so under the composition of tangles on two strands, which is their product: the product of
the exponential of the arrow with itself is group-like. The values on the
vertex and the wen are
computed for explicit families of maps: a family that sends a generator to its skeleton has the
value `1` there, the family of zero maps does not, it has the value `0`, and a family that sends
the generator to a placed arrow has that arrow as its value. On the wen, a family that sends the
wen to the short arrow before the wen has minus the short arrow as its value (FR). Two families
with the same value in
the algebra on strands agree on the generator, since placing respects the relations; every
element of the completed algebra on two strands is the value on the vertex of some family
(`Canon.Lemmas.WFoam.PlaceVertexMem`), every element on one strand is the value on the wen of
some family (`Canon.Lemmas.WFoam.PlaceWenMem`), and every family has a value on the wen
(`Canon.Lemmas.WFoam.WenStrand`), exactly one, since placing diagrams on one strand after the
wen is one to one (`Canon.Lemmas.WFoam.WenStrandPush`). The value
on the cap is the sequence that a family of maps gives on the cap, the cap of `wTF` and no
other generator. Placing on the capped strand sends the unit to the skeleton of the cap, a
diagram to the placed diagram and the short arrow, whose head comes next to the cap, to zero
(CP), so it is not injective; it agrees with the placing used for the vertex and the wen. A
family that sends the cap to its skeleton has the unit placed on the capped strand as its
value on the cap, the family of zero maps does not, and the value of a homomorphic expansion
on the cap starts with the skeleton of the cap. Over the rationals the value on the cap of
every family of maps is an element of the completed algebra on one strand placed on the capped
strand, and it has no term of degree one (Lemma 4.5); its term of degree `m` is a polynomial
of degree `m` in the wheels with at least two spokes, the wheel with `k` spokes having degree
`k`, and every such polynomial is the term of the value of some family. A family
that sends the vertex to its skeleton is v-small, as is every family with the value `1` on the
vertex, while the family of zero maps and the families that send the vertex to twice its
skeleton or to minus its skeleton are not; and the value on the vertex of a v-small family is
not zero in degree zero and has no short arrow in degree one: a family whose value on the
vertex has, in degree one, the short arrow on the outer edge, such as the exponential of that
short arrow, is not v-small, the short arrow being no combination of the two arrows between
the edges that merge at the vertex. A family that sends the vertex
to the exponential of the arrow from the outer edge to the inner edge, in degree `m` the vertex
with `m` parallel arrows between the two edges divided by `m!`, is v-small with `v` the tree of
a tangential derivation, an arrow that is not zero: the diagrams with parallel arrows on two
strands are the powers of the arrow, and they are wired to the two edges of the vertex; its
term of degree one on the vertex is not zero, which the wheels alone could not give. For
orientable foams every family of maps has exactly one value on the vertex (Lemma 4.6: placing
diagrams on two strands on the edges of the vertex is injective, and every arrow diagram on
the vertex is so placed), so v-smallness is the condition `V = e^{ι(b) + u(D, 0)}` on this
value; by the structure theorem for primitive arrow diagrams it says, in the words of the source,
that `V = e^v` for a primitive `v` without short arrows in degree one. The short arrows are central
in the algebra of arrow diagrams on strands
(`Canon.Lemmas.WFoam.ShortArrowCentral`): the exponential of a primitive `ι(b) + u(D, α)` is
the central factor `e^{u(0, α)}` times `e^{ι(b) + u(D, 0)}`, conjugation by it is conjugation by
the second factor, and a family with the second factor as its value on the vertex is v-small:
this is the source's passage from `V = e^v` to `V' = e^{v + a}`. Last,
for a homomorphic expansion the projection of arrow diagrams to the associated graded structure
of the foams is injective (Proposition 2.7) and commutes with the operations (the clause of
Definition 2.6 on the candidate), the operations on arrow diagrams being multilinear and graded;
the expansion is then a universal finite type invariant.
-/

namespace WFoamB

namespace ExpansionSanity

open Diagram TensorProduct ArrowFoamSanity
/-! ### Resolutions of arrow diagrams -/

/-- The resolution of the single arrow between two strands in which the arrow becomes a
crossing is the positive crossing, with the tail of the arrow on the over strand. -/
theorem resolve_crossing_singleton :
    IsHomomorphicExpansion.resolve (crossing ()) {0} = crossing true := by
  decide

/-- The resolution of the single arrow between two strands in which the arrow is removed is
the diagram of two strands without crossing. -/
theorem resolve_crossing_empty :
    IsHomomorphicExpansion.resolve (crossing ()) ∅ =
      Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] []
        := by
  decide

/-- A resolution depends only on which arrows of the diagram are chosen. -/
theorem resolve_crossing (S : Finset ℕ) :
    IsHomomorphicExpansion.resolve (crossing ()) S =
      if 0 ∈ S then IsHomomorphicExpansion.resolve (crossing ()) {0}
      else IsHomomorphicExpansion.resolve (crossing ()) ∅ := by
  unfold IsHomomorphicExpansion.resolve
  have h : (crossing () : Diagram Unit).chords.length = 1 := rfl
  rw [h]
  by_cases h0 : 0 ∈ S
  · rw [if_pos h0]
    congr 1
    simp [h0]
  · rw [if_neg h0]
    congr 1
    simp [h0]

/-- The two resolutions of the single arrow between two strands are generated by a crossing
and have its skeleton, in every circuit algebra presented with the positive crossing among
its generators and the deletion of a strand among its auxiliary operations: the two strands
without crossing are obtained from two crossings by deleting a strand of each. -/
theorem isGenerated_resolve_crossing {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (g₀ : γ)
    (hg : G g₀ = crossing true) (i₀ : κ) (hi : u i₀ = Diagram.delete (End.tangle 0))
    (S : Finset ℕ) :
    IsGenerated M u G (Quot.mk _ (IsHomomorphicExpansion.resolve (crossing ()) S)) ∧
      FoamClass.skeleton
        (Quot.mk _ (IsHomomorphicExpansion.resolve (crossing ()) S) : FoamClass M u) =
        Quot.mk _ (crossing true) := by
  rw [resolve_crossing]
  by_cases h0 : 0 ∈ S
  · rw [if_pos h0, resolve_crossing_singleton]
    exact ⟨⟨crossing true, fun P hG _ _ _ _ => hg ▸ hG g₀, rfl⟩, rfl⟩
  · rw [if_neg h0]
    have hT : Diagram.properOp (Diagram.rewire
        (WiringDiagram.ofList [4, 6, 5, 7, 0, 2, 1, 3] 0 (by decide) :
          WiringDiagram [[false, true, false, true]] [false, false, true, true]))
        (Diagram.properJuxt
          (Diagram.properOp (Diagram.delete (End.tangle 0)) (crossing true))
          (Diagram.properOp (Diagram.delete (End.tangle 0)) (crossing true))) =
        IsHomomorphicExpansion.resolve (crossing ()) ∅ := by
      decide
    refine ⟨⟨_, fun P hG _ hj hw hx => ?_, congrArg _ hT⟩, ?_⟩
    · have h1 : P (Diagram.properOp (Diagram.delete (End.tangle 0)) (crossing true)) := by
        have h2 := hx i₀ _ (hG g₀)
        rwa [hi, hg] at h2
      exact hw _ _ _ _ (hj _ _ h1 h1)
    · exact Quot.sound (Cong.symm _ _ (Cong.of _ _ (Or.inr ⟨by decide, by decide⟩)))

/-- The single arrow between two strands is an arrow diagram of degree one on the skeleton
of the crossing, in every circuit algebra presented with the positive crossing among its
generators and the deletion of a strand among its auxiliary operations. -/
theorem exists_arrowGen_crossing {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (g₀ : γ)
    (hg : G g₀ = crossing true) (i₀ : κ) (hi : u i₀ = Diagram.delete (End.tangle 0)) :
    ∃ g : IsHomomorphicExpansion.ArrowGen M u G 1 (Quot.mk _ (crossing true)),
      g.1 = crossing () :=
  ⟨⟨crossing (), by decide, rfl, isGenerated_resolve_crossing M u G g₀ hg i₀ hi⟩, rfl⟩

/-- The coefficients of the combination of foams of an arrow diagram with at least one arrow
add up to zero: the combination lies in the augmentation ideal. -/
theorem sum_resolution_succ {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (K : Type*) [Field K] (m : ℕ)
    (α : Skeleton M u) (g : IsHomomorphicExpansion.ArrowGen M u G (m + 1) α) :
    ((IsHomomorphicExpansion.resolution M u G K (m + 1) α g).sum fun _ c => c) = 0 := by
  unfold IsHomomorphicExpansion.resolution
  have h : ∀ (s : Finset (Finset ℕ))
      (f : Finset ℕ → {x : FoamClass M u // IsGenerated M u G x ∧ x.skeleton = α})
      (c : Finset ℕ → K),
      ((∑ S ∈ s, Finsupp.single (f S) (c S)).sum fun _ c => c) = ∑ S ∈ s, c S := by
    intro s f c
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl)
        (fun _ _ _ => rfl), ih, Finsupp.sum_single_index rfl]
  rw [h]
  have h2 := Finset.sum_powerset_neg_one_pow_card_of_nonempty (x := Finset.range (m + 1))
    (by simp)
  have h3 : ∀ S ∈ (Finset.range (m + 1)).powerset,
      (-1 : K) ^ (m + 1 - S.card) = (-1) ^ (m + 1) * (((-1 : ℤ) ^ S.card : ℤ) : K) := by
    intro S hS
    have hc : S.card ≤ m + 1 := by
      have := Finset.card_le_card (Finset.mem_powerset.1 hS)
      simpa using this
    push_cast
    rw [← pow_add]
    have : m + 1 + S.card = (m + 1 - S.card) + 2 * S.card := by omega
    rw [this, pow_add, pow_mul]
    simp
  rw [Finset.sum_congr rfl h3, ← Finset.mul_sum, ← Int.cast_sum, h2]
  simp

/-- The combination of foams of a single arrow, on any generator of degree one, has
coefficients that add up to zero. -/
theorem sum_resolution_one :
    ∀ (α : skeletonSig.Kind)
      (g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen 1 α.1),
      ((IsHomomorphicExpansion.resolution WRel foamAux foamGen ℚ 1 α.1 g).sum
        fun _ c => c) = 0 :=
  fun α g => sum_resolution_succ WRel foamAux foamGen ℚ 0 α.1 g

/-- The combination of foams of an arrow diagram with one arrow is the foam in which the
arrow is a positive crossing minus the foam in which it is removed. -/
theorem resolution_one {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (K : Type*) [Field K]
    (α : Skeleton M u) (g : IsHomomorphicExpansion.ArrowGen M u G 1 α) :
    IsHomomorphicExpansion.resolution M u G K 1 α g =
      Finsupp.single ⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 {0}), g.2.2.2 {0}⟩ 1 -
        Finsupp.single ⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅), g.2.2.2 ∅⟩ 1 := by
  unfold IsHomomorphicExpansion.resolution
  have h : (Finset.range 1).powerset = {∅, {0}} := by decide
  rw [h, Finset.sum_pair (by decide)]
  simp [sub_eq_add_neg, add_comm]

/-! ### Homomorphic expansions -/

/-- The linear extension of a family of maps on a difference of two objects. -/
theorem extend_single_sub_single {S : AlgSignature} (O : AlgStructure S) (K : Type*) [Field K]
    {A : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module K (A m α)]
    (Z : ∀ α, O.Obj α → ∀ m, A m α) (α : S.Kind) (a b : O.Obj α) (m : ℕ) :
    AlgStructure.extend O K Z α (Finsupp.single a 1 - Finsupp.single b 1) m =
      Z α a m - Z α b m := by
  unfold AlgStructure.extend
  rw [Finsupp.sum_sub_index (fun _ _ _ => sub_smul _ _ _),
    Finsupp.sum_single_index (h := fun a c => c • Z α a m) (zero_smul K _),
    Finsupp.sum_single_index (h := fun a c => c • Z α a m) (zero_smul K _), one_smul, one_smul]

/-- The values of a homomorphic expansion of w-tangled foams on the positive crossing and on
two strands without crossing agree in degree zero, and in degree one they differ by the
single arrow from the over strand to the under strand. -/
theorem IsHomomorphicExpansion.crossing_sub_strands (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (t : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) :
    Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 0 = Z _ t 0 ∧
      (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 1 - Z _ t 1).1 =
        ArrowSpace.of K false (crossing ()) := by
  obtain ⟨g, hg⟩ : ∃ g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen 1
      (wTF.gen (Sum.inl (Sum.inl true))).1.1, g.1 = crossing () :=
    exists_arrowGen_crossing WRel foamAux foamGen (Sum.inl (Sum.inl true)) rfl
      (Sum.inr (Sum.inr (End.tangle 0))) rfl
  have hm : ArrowSpace.of K false g.1 ∈
      ArrowSpace.part K false (wTF.gen (Sum.inl (Sum.inl true))).1 1 := by
    rw [hg]
    exact of_arrow_mem K false
  have hres := resolution_one WRel foamAux foamGen K _ g
  have ha : (⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 {0}), g.2.2.2 {0}⟩ :
      wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1) = (wTF.gen (Sum.inl (Sum.inl true))).2 := by
    apply Subtype.ext
    change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 {0}) = Quot.mk _ (crossing true)
    rw [hg, resolve_crossing_singleton]
  have hb : (⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅), g.2.2.2 ∅⟩ :
      wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1) = t := by
    apply Subtype.ext
    change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅) = t.1
    rw [hg, resolve_crossing_empty, ht]
  obtain ⟨π, hgen, hπ⟩ := hZ.1
  obtain ⟨h2, hgπ⟩ := hgen 1 (wTF.gen (Sum.inl (Sum.inl true))).1 g hm
  have h5 := (hπ.2 1 _ ⟨_, h2⟩).1 0 Nat.zero_lt_one
  have h6 := (hπ.2 1 _ ⟨_, h2⟩).2 _ hgπ
  change AlgStructure.extend wTF K Z (wTF.gen (Sum.inl (Sum.inl true))).1
    (IsHomomorphicExpansion.resolution WRel foamAux foamGen K 1 _ g) 0 = 0 at h5
  change AlgStructure.extend wTF K Z (wTF.gen (Sum.inl (Sum.inl true))).1
    (IsHomomorphicExpansion.resolution WRel foamAux foamGen K 1 _ g) 1 =
      ⟨ArrowSpace.of K false g.1, hm⟩ at h6
  rw [hres] at h5 h6
  have h5' := (extend_single_sub_single wTF K Z _ _ _ 0).symm.trans h5
  have h6' := (extend_single_sub_single wTF K Z _ _ _ 1).symm.trans h6
  constructor
  · rw [← sub_eq_zero, ← ha, ← hb]
    exact h5'
  · rw [← ha, ← hb]
    exact (congrArg Subtype.val h6').trans (congrArg (ArrowSpace.of K _) hg)

/-- The values of a homomorphic expansion of orientable w-tangled foams on the positive
crossing and on two strands without crossing agree in degree zero, and in degree one they
differ by the single arrow from the over strand to the under strand. -/
theorem IsHomomorphicExpansionOn.crossing_sub_strands (K : Type*) [Field K]
    {P : Set oSkeletonSig.2.1}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) :
    Z _ (wTFo.gen (Sum.inl true)).2 0 = Z _ t 0 ∧
      (Z _ (wTFo.gen (Sum.inl true)).2 1 - Z _ t 1).1 = ArrowSpace.of K true (crossing ()) := by
  obtain ⟨g, hg⟩ : ∃ g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) 1 (wTFo.gen (Sum.inl true)).1.1, g.1 = crossing () :=
    exists_arrowGen_crossing ORel ofoamAux (fun g => foamGen (Sum.inl g))
      (Sum.inl true) rfl (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) rfl
  have hm : ArrowSpace.of K true g.1 ∈
      ArrowSpace.part K true (wTFo.gen (Sum.inl true)).1 1 := by
    rw [hg]
    exact of_arrow_mem K true
  have hres := resolution_one ORel ofoamAux (fun g => foamGen (Sum.inl g)) K _ g
  have ha : (⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 {0}), g.2.2.2 {0}⟩ :
      wTFo.Obj (wTFo.gen (Sum.inl true)).1) = (wTFo.gen (Sum.inl true)).2 := by
    apply Subtype.ext
    change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 {0}) = Quot.mk _ (crossing true)
    rw [hg, resolve_crossing_singleton]
  have hb : (⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅), g.2.2.2 ∅⟩ :
      wTFo.Obj (wTFo.gen (Sum.inl true)).1) = t := by
    apply Subtype.ext
    change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅) = t.1
    rw [hg, resolve_crossing_empty, ht]
  obtain ⟨π, hgen, hπ⟩ := hZ.1
  obtain ⟨h2, hgπ⟩ := hgen 1 (wTFo.gen (Sum.inl true)).1 g hm
  have h5 := (hπ.2 1 _ ⟨_, h2⟩).1 0 Nat.zero_lt_one
  have h6 := (hπ.2 1 _ ⟨_, h2⟩).2 _ hgπ
  change AlgStructure.extend wTFo K Z (wTFo.gen (Sum.inl true)).1
    (IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K 1 _ g)
      0 = 0 at h5
  change AlgStructure.extend wTFo K Z (wTFo.gen (Sum.inl true)).1
    (IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K 1 _ g)
      1 = ⟨ArrowSpace.of K true g.1, hm⟩ at h6
  rw [hres] at h5 h6
  have h5' := (extend_single_sub_single wTFo K Z _ _ _ 0).symm.trans h5
  have h6' := (extend_single_sub_single wTFo K Z _ _ _ 1).symm.trans h6
  constructor
  · rw [← sub_eq_zero, ← ha, ← hb]
    exact h5'
  · rw [← ha, ← hb]
    exact (congrArg Subtype.val h6').trans (congrArg (ArrowSpace.of K _) hg)

/-- The skeleta of the crossings and of the vertices are without caps. -/
theorem isCapFree_crossing_vertex (s t a b c : Bool) :
    IsCapFree (wTFo.gen (Sum.inl s)).1 ∧
      IsCapFree (wTFo.gen (Sum.inr (Sum.inl (t, a, b, c)))).1 :=
  ⟨⟨crossing s, rfl, rfl⟩, ⟨vertexOf t a b c, rfl, rfl⟩⟩

/-- Whether a skeleton is without caps is seen on any of its diagrams: they all have the same
number of caps. -/
theorem isCapFree_iff {s : oSkeletonSig.Kind} {d : Diagram Bool} (hd : s.1 = Quot.mk _ d) :
    IsCapFree s ↔ d.caps = 0 := by
  refine ⟨fun ⟨e, he, hc⟩ => ?_, fun hc => ⟨d, hd, hc⟩⟩
  rw [← hc]
  exact (Skeleton.parityEq_of_mk_eq_orientable (hd.symm.trans he)).2.2.1

/-- The skeleton of the cap is not without caps. -/
theorem not_isCapFree_cap :
    ¬IsCapFree (wTFo.gen (Sum.inr (Sum.inr ()))).1 := fun h =>
  Nat.one_ne_zero ((isCapFree_iff (d := cap) rfl).1 h)

/-- Wenjugation belongs to the operations at positive discs exactly on the skeleta without
caps. -/
theorem wenjugation_mem_capFreeWenjugationPositiveDiscOperations_iff {s : oSkeletonSig.Kind} :
    (Sum.inr (Sum.inr (), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations ↔ IsCapFree s :=
  ⟨fun h => h.1 s rfl, fun h => ⟨fun t ht => (Prod.mk.inj (Sum.inr.inj ht)).2 ▸ h,
    fun _ _ ht => by cases ht⟩⟩

/-- Every wiring diagram belongs to the operations at positive discs. -/
theorem wiring_mem_capFreeWenjugationPositiveDiscOperations (D) :
    (Sum.inl D : oSkeletonSig.Op) ∈ capFreeWenjugationPositiveDiscOperations :=
  ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- Every orientation switch belongs to the operations at positive discs. -/
theorem switch_mem_capFreeWenjugationPositiveDiscOperations (ε : End) (s : oSkeletonSig.Kind) :
    (Sum.inr (Sum.inl (Sum.inl ε), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations :=
  ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- Every deletion belongs to the operations at positive discs. -/
theorem delete_mem_capFreeWenjugationPositiveDiscOperations (ε : End) (s : oSkeletonSig.Kind) :
    (Sum.inr (Sum.inl (Sum.inr (Sum.inr ε)), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations :=
  ⟨fun _ h => (by cases h), fun _ _ h => (by cases h)⟩

/-- An unzip belongs to the operations at positive discs exactly when it is no disc unzip at a
negative vertex. -/
theorem unzip_mem_capFreeWenjugationPositiveDiscOperations_iff {ε : End} {s : oSkeletonSig.Kind} :
    (Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations ↔
      ¬IsNegativeDisc ε s :=
  ⟨fun h => h.2 ε s rfl, fun h => ⟨fun _ ht => (by cases ht),
    fun _ _ ht => by cases ht; exact h⟩⟩

/-- Wenjugation of the cap is not among the operations at positive discs. -/
theorem wenjugation_cap_not_mem_capFreeWenjugationPositiveDiscOperations :
    (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inr ()))).1) : oSkeletonSig.Op) ∉
      capFreeWenjugationPositiveDiscOperations :=
  fun h => not_isCapFree_cap (wenjugation_mem_capFreeWenjugationPositiveDiscOperations_iff.1 h)

/-- A vertex of type `t` with a cap on its stem, its two other edges coming from tangle ends. -/
def discVertex (t : Bool) : Diagram Bool :=
  Diagram.mk 2 [t] 1 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [], End.cap 0)] [] []

/-- **The disc unzip at a positive vertex is among the operations at positive discs and the one
at a negative vertex is not**: the vertex with a cap on its stem has a skeleton, the unzip at
its stem turns the cap into two, and this operation is in the set exactly for the positive
type. -/
theorem unzip_discVertex_mem_capFreeWenjugationPositiveDiscOperations_iff (t : Bool) :
    ∃ s : oSkeletonSig.Kind, s.1 = Quot.mk _ (discVertex t) ∧
      (ofoamAux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) (discVertex t)).caps = 2 ∧
      ((Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations ↔ t = true) := by
  refine ⟨⟨Quot.mk _ (discVertex t), _,
    isGenerated_classOf_wTFo (d := discVertex t) (by cases t <;> decide) (by cases t <;> decide),
    rfl⟩, rfl, by cases t <;> decide, ?_⟩
  refine unzip_mem_capFreeWenjugationPositiveDiscOperations_iff.trans ?_
  cases t
  · exact iff_of_false
      (not_not.2 ⟨discVertex false, 0, 0, [], rfl, by decide, by decide, rfl, rfl,
        Or.inl (by decide)⟩) Bool.false_ne_true
  · refine iff_of_true ?_ rfl
    rintro ⟨d, v, c, w, hs, -, hw, hε, ht, -⟩
    obtain rfl : 0 = v := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj hε))
    have h1 : (End.tangle 1, false, End.leg 0 1) ∈ d.edgeParities :=
      (Skeleton.parityEq_of_mk_eq_orientable hs).2.2.2.subset (by decide)
    obtain ⟨x, hx, hxe⟩ := List.mem_map.1 h1
    obtain ⟨a, u, b⟩ := x
    obtain ⟨rfl, hp, rfl⟩ := by simpa [Prod.ext_iff] using hxe
    have h0 : wenCount u = 0 :=
      List.count_eq_zero.2 fun h => hw (Diagram.mem_marks.2 (Or.inl ⟨_, hx, h⟩))
    rw [h0] at hp
    simp only [edgeParity, End.twist] at hp
    rw [ht] at hp
    exact absurd hp (by decide)

/-- A negative vertex with a cap on its stem and all three edges reversed: the edge at the stem
runs from the cap to the vertex, its two other edges go to tangle ends. -/
def capToStem : Diagram Bool :=
  Diagram.mk 2 [false] 1 [(End.leg 0 2, [], End.tangle 0), (End.leg 0 1, [], End.tangle 1),
    (End.cap 0, [], End.leg 0 0)] [] []

/-- **The direction of the edges does not matter**: when the edge at the stem of a negative vertex
runs from the cap to the vertex, its unzip turns the cap into two, and this disc unzip is not among
the operations at positive discs either. -/
theorem unzip_capToStem_not_mem_capFreeWenjugationPositiveDiscOperations :
    ∃ s : oSkeletonSig.Kind, s.1 = Quot.mk _ capToStem ∧
      (ofoamAux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) capToStem).caps = 2 ∧
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), s) : oSkeletonSig.Op) ∉
        capFreeWenjugationPositiveDiscOperations :=
  ⟨⟨Quot.mk _ capToStem, _, isGenerated_classOf_wTFo (d := capToStem) (by decide) (by decide),
    rfl⟩, rfl, by decide, fun h => h.2 _ _ rfl
      ⟨capToStem, 0, 0, [], rfl, by decide, by decide, rfl, rfl, Or.inr (by decide)⟩⟩

/-- A negative vertex and a positive one joined by an edge from stem to stem, their four other
edges going to tangle ends. -/
def stemEdge : Diagram Bool :=
  Diagram.mk 4 [false, true] 0 [(End.tangle 0, [], End.leg 0 2), (End.tangle 1, [], End.leg 0 1),
    (End.leg 0 0, [], End.leg 1 0), (End.leg 1 2, [], End.tangle 2),
    (End.leg 1 1, [], End.tangle 3)] [] []

/-- **The unzip of an edge between two vertices is among the operations at positive discs, also
when it is named at the stem of a negative vertex**: the unzip of the edge between the stems of a
negative and a positive vertex removes both vertices and is in the set. -/
theorem unzip_stemEdge_mem_capFreeWenjugationPositiveDiscOperations :
    ∃ s : oSkeletonSig.Kind, s.1 = Quot.mk _ stemEdge ∧
      (ofoamAux (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0)))) stemEdge).vertices = [] ∧
      (Sum.inr (Sum.inl (Sum.inr (Sum.inl (End.leg 0 0))), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations := by
  refine ⟨⟨Quot.mk _ stemEdge, _, isGenerated_classOf_wTFo (d := stemEdge) (by decide) (by decide),
    rfl⟩, rfl, by decide, ?_⟩
  refine unzip_mem_capFreeWenjugationPositiveDiscOperations_iff.2 ?_
  rintro ⟨d, v, c, w, hs, hd, -, -, -, h⟩
  have hc : d.caps = 0 := (Skeleton.parityEq_of_mk_eq_orientable (hs.symm)).2.2.1
  have hm : End.cap c ∈ d.skeletonEnds := by
    refine hd.1.subset (List.mem_flatMap.2 ?_)
    rcases h with h | h <;> exact ⟨_, h, by simp⟩
  rw [skeletonEnds, hc, List.range_zero, List.map_nil, List.append_nil] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨k, -, hk⟩ := List.mem_map.1 hm
    cases hk
  · obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 hm
    cases hu with
    | tail _ hu => cases hu with
      | tail _ hu => cases hu with
        | tail _ hu => cases hu

/-- **The disc unzips at negative vertices really are a further condition**: a solution whose
Duflo function has a term of degree three gives a group-like, v-small expansion that commutes
with the operations at positive discs, and it does not commute with all the disc unzips at
negative vertices, as these force an even Duflo function. -/
theorem exists_not_isHomomorphicExpansionOn_negativeDisc (K : Type*) [Field K] [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        ¬IsHomomorphicExpansionOn K
          {β | ∃ ε s, β = Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) ∧ IsNegativeDisc ε s} Z := by
  obtain ⟨L, a, hL, ha, -, heven⟩ := KV.exists_isSolution_even K
  obtain ⟨L', hL', ha'⟩ := KV.exists_isSolution_add_monomial_three hL ha 1
  obtain ⟨Z, hZ, hg, hv, hc⟩ := exists_isHomomorphicExpansionOn_of_isDufloFunction hL' ha'
  refine ⟨Z, hZ, hg, hv, fun hN => ?_⟩
  have he := hZ.evalNegHom_eq_of_negativeDisc (p := (L', a + PowerSeries.monomial 3 1))
    hN hg hv hc ha'
  have h := congrArg (PowerSeries.coeff 3) he
  have h0 := congrArg (PowerSeries.coeff 3) heven
  simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_add,
    PowerSeries.coeff_monomial_same] at h h0
  exact two_ne_zero (α := K) (by linear_combination h0 - h)

/-- A homomorphic expansion of orientable w-tangled foams commutes with wenjugation of the
foams without caps: the term of each degree of the value of the wenjugate of such a foam is
the wenjugate of the term of the value of the foam. -/
theorem IsHomomorphicExpansionOn.wenjugation (K : Type*) [Field K] {P : Set oSkeletonSig.2.1}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (β : oSkeletonSig.Kind)
    (hβ : (Sum.inr (Sum.inr (), β) : oSkeletonSig.Op) ∈ P)
    (a : ∀ i : Fin [β].length, wTFo.Obj ([β].get i)) (m : ℕ) :
    (Z _ (wTFo.op (Sum.inr (Sum.inr (), β)) a) m).1 =
      ArrowSpace.aux K true (Sum.inr ()) (Z β (a ⟨0, Nat.zero_lt_one⟩) m).1 :=
  congrArg Subtype.val (congrFun (hZ.2 (Sum.inr (Sum.inr (), β)) a hβ) m)

/-- Wenjugation changes the sign of the single arrow: the values of a homomorphic expansion
of orientable w-tangled foams on the wenjugate of the positive crossing, which is the
negative crossing, and on the wenjugate of two strands without crossing differ in degree one
by minus the arrow from the over strand to the under strand. -/
theorem IsHomomorphicExpansionOn.wenjugate_crossing_sub_strands (K : Type*) [Field K]
    {P : Set oSkeletonSig.2.1} (hP : capFreeWenjugationPositiveDiscOperations ⊆ P)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []))
    (a b : ∀ i : Fin [(wTFo.gen (Sum.inl true)).1].length,
      wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i))
    (ha : a ⟨0, Nat.zero_lt_one⟩ = (wTFo.gen (Sum.inl true)).2)
    (hb : b ⟨0, Nat.zero_lt_one⟩ = t) :
    (Z _ (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inl true)).1)) a) 1 -
        Z _ (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inl true)).1)) b) 1).1 =
      -ArrowSpace.of K true (crossing ()) := by
  have h : (Z _ (wTFo.gen (Sum.inl true)).2 1).1 - (Z _ t 1).1 =
      ArrowSpace.of K true (crossing ()) :=
    (IsHomomorphicExpansionOn.crossing_sub_strands K Z hZ t ht).2
  have hw : ArrowOp.aux (Sum.inr ()) (crossing ()) = [(-1, crossing ())] := by decide
  have e1 := IsHomomorphicExpansionOn.wenjugation K Z hZ _
    (hP (wenjugation_mem_capFreeWenjugationPositiveDiscOperations_iff.2 ⟨crossing true, rfl, rfl⟩))
        a 1
  have e2 := IsHomomorphicExpansionOn.wenjugation K Z hZ _
    (hP (wenjugation_mem_capFreeWenjugationPositiveDiscOperations_iff.2 ⟨crossing true, rfl, rfl⟩))
        b 1
  rw [ha] at e1
  rw [hb] at e2
  refine (congrArg₂ (fun x y => x - y) e1 e2).trans ?_
  rw [← map_sub, h, aux_of _ _ _ _ (by decide), hw]
  simp [ArrowRel.formalSum, ← mk_single]

/-! ### Wenjugation and the cap -/

/-- The value of a homomorphic expansion of orientable w-tangled foams on the wenjugate of
the vertex at which two edges merge is the wenjugate of its value on the vertex, in every
degree: this is the unitarity equation of the source. -/
theorem IsHomomorphicExpansionOn.wenjugate_vertex (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z) (m : ℕ) :
    (Z _ (wTFo.op (Sum.inr (Sum.inr (),
        (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).1))
      (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2)) m).1 =
      ArrowSpace.aux K true (Sum.inr ())
        (Z _ (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2 m).1 :=
  IsHomomorphicExpansionOn.wenjugation K Z hZ _
    (wenjugation_mem_capFreeWenjugationPositiveDiscOperations_iff.2
      (isCapFree_crossing_vertex true true true false false).2)
    (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2) m

/-- **Wenjugation of the cap leaves no odd wheels**: the cap is its own wenjugate
(`wenjugate_cap`), so a family of maps that commutes with the wenjugation of the cap has no term
of odd degree on the cap, over a field in which `2` is not zero. Wenjugation multiplies an arrow
diagram of degree `m` on the cap by `(-1) ^ m`. The proof of Theorem 4.23 asks wenjugation at the
vertex only, and so has no restriction on the Duflo function. -/
theorem capValue_eq_zero_of_wenjugation_cap (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hcap : ∀ m, (Z _ (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inr ()))).1))
        (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inr ()))).2)) m).1 =
      ArrowSpace.aux K true (Sum.inr ()) (Z _ (wTFo.gen (Sum.inr (Sum.inr ()))).2 m).1)
    {m : ℕ} (hm : Odd m) : ArrowSpace.capValue K true Z m = 0 := by
  have hval : ∀ {α γ : oSkeletonSig.Kind} (x : wTFo.Obj α) (y : wTFo.Obj γ), x.1 = y.1 →
      (Z α x m).1 = (Z γ y m).1 := by
    intro α γ x y hxy
    have hαγ : α = γ :=
      Subtype.ext (x.2.2.symm.trans ((congrArg FoamClass.skeleton hxy).trans y.2.2))
    subst hαγ
    rw [show x = y from Subtype.ext hxy]
  have hclass : (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inr ()))).1))
      (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inr ()))).2)).1 =
        (wTFo.gen (Sum.inr (Sum.inr ()))).2.1 := by
    change Quot.mk _ (properOp (ofoamAux (Sum.inr ())) cap) = Quot.mk _ cap
    exact congrArg _ (by decide)
  have h0 : ArrowSpace.capValue K true Z m =
      ArrowSpace.aux K true (Sum.inr ()) (ArrowSpace.capValue K true Z m) :=
    (hval _ _ hclass).symm.trans (hcap m)
  obtain ⟨y, hy, hs⟩ := ArrowSpace.exists_mk_eq_of_mem_part_true K _ m
    (Z _ (wTFo.gen (Sum.inr (Sum.inr ()))).2 m).2
  have hneg : ArrowSpace.aux K true (Sum.inr ()) (ArrowSpace.mk K true y) =
      -ArrowSpace.mk K true y := by
    rw [ArrowSpace.map_mk_eq_sum,
      show ArrowSpace.mk K true y = y.sum fun d c => c • ArrowSpace.of K true d from
        ArrowSpace.map_mk_eq_sum K true LinearMap.id y]
    rw [Finsupp.sum, Finsupp.sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun d hd => ?_
    obtain ⟨hv, hlen, hsk⟩ := hs d hd
    have hvert : d.vertices = [] := List.eq_nil_of_length_eq_zero
      (Skeleton.parityEq_of_mk_eq_orientable (b := cap) hsk).2.1
    rw [← smul_neg]
    refine congrArg (y d • ·) ?_
    rw [aux_of _ _ _ _ hv]
    change ArrowSpace.mk K true (ArrowRel.formalSum K
      [((-1) ^ d.marks.countP ArrowOp.isTail, d.setVertices (d.vertices.map not))]) = _
    rw [ArrowFoamSanity.countP_isTail_marks d hv, hlen, hm.neg_one_pow, hvert]
    have hd' : d.setVertices (([] : List Bool).map not) = d := by
      obtain ⟨e, vs, k, ss, ls, cs⟩ := d
      change vs = [] at hvert
      subst hvert
      rfl
    rw [hd']
    simp [ArrowRel.formalSum, ← mk_single]
  change ArrowSpace.mk K true y = (Z _ (wTFo.gen (Sum.inr (Sum.inr ()))).2 m).1 at hy
  have h1 : ArrowSpace.capValue K true Z m = -ArrowSpace.capValue K true Z m := by
    have e : ArrowSpace.capValue K true Z m = ArrowSpace.mk K true y := hy.symm
    conv_lhs => rw [h0]
    rw [e, hneg]
  have h3 : (2 : K) • ArrowSpace.capValue K true Z m = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact (smul_eq_zero.1 h3).resolve_left h2

/-! ### All operations, or some of them -/

/-- The expansions that commute with all the operations are the homomorphic expansions. -/
theorem isHomomorphicExpansionOn_univ_iff (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m) :
    IsHomomorphicExpansionOn K Set.univ Z ↔ IsHomomorphicExpansionO K Z :=
  ⟨fun h => ⟨h.1, fun β a => h.2 β a (Set.mem_univ β)⟩,
    fun h => ⟨h.1, fun β a _ => h.2 β a⟩⟩

/-- A homomorphic expansion commutes with the operations in any set. -/
theorem IsHomomorphicExpansionO.toOn (K : Type*) [Field K] (P : Set oSkeletonSig.2.1)
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) : IsHomomorphicExpansionOn K P Z :=
  ⟨hZ.1, fun β a _ => hZ.2 β a⟩

/-- **Being homomorphic asks more than the operations at positive discs**: a group-like, v-small
expansion that commutes with those operations, and so with every wiring diagram, need not be
homomorphic. -/
theorem exists_isHomomorphicExpansionOn_not_isHomomorphicExpansionO (K : Type*) [Field K]
    [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        ¬IsHomomorphicExpansionO K Z := by
  obtain ⟨Z, hZ, -, -, hN⟩ := exists_not_isHomomorphicExpansionOn_negativeDisc K
  exact ⟨Z, hZ, fun hO => hN (IsHomomorphicExpansionO.toOn K _ hO)⟩

/-- A homomorphic expansion commutes with wenjugation on every skeleton, with or without caps. -/
theorem IsHomomorphicExpansionO.wenjugation (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (β : oSkeletonSig.Kind)
    (a : ∀ i : Fin [β].length, wTFo.Obj ([β].get i)) (m : ℕ) :
    (Z _ (wTFo.op (Sum.inr (Sum.inr (), β)) a) m).1 =
      ArrowSpace.aux K true (Sum.inr ()) (Z β (a ⟨0, Nat.zero_lt_one⟩) m).1 :=
  congrArg Subtype.val (congrFun (hZ.2 (Sum.inr (Sum.inr (), β)) a) m)

/-- The value of a homomorphic expansion on the cap has no term of odd degree, over a field in
which `2` is not zero. So no such expansion has an odd wheel on the cap. -/
theorem IsHomomorphicExpansionO.capValue_odd (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) {m : ℕ} (hm : Odd m) :
    ArrowSpace.capValue K true Z m = 0 :=
  capValue_eq_zero_of_wenjugation_cap K h2 Z
    (fun k => IsHomomorphicExpansionO.wenjugation K Z hZ _ _ k) hm

/-! ### Homomorphic expansions of `wTF` and wenjugation -/

/-- The positive crossing and the two strands without crossing are diagrams of orientable
w-tangled foams: the crossing is a generator, and the two strands are obtained from two
crossings by deleting a strand of each. -/
theorem generated_crossing_strands :
    Generated (fun g => foamGen (Sum.inl g)) ofoamAux (crossing true) ∧
      Generated (fun g => foamGen (Sum.inl g)) ofoamAux
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] []) := by
  refine ⟨fun P hG _ _ _ _ => hG (Sum.inl true), fun P hG _ hj hw hx => ?_⟩
  have hT : Diagram.properOp (Diagram.rewire
      (WiringDiagram.ofList [4, 6, 5, 7, 0, 2, 1, 3] 0 (by decide) :
        WiringDiagram [[false, true, false, true]] [false, false, true, true]))
      (Diagram.properJuxt
        (Diagram.properOp (Diagram.delete (End.tangle 0)) (crossing true))
        (Diagram.properOp (Diagram.delete (End.tangle 0)) (crossing true))) =
      Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [] := by
    decide
  have h1 : P (Diagram.properOp (Diagram.delete (End.tangle 0)) (crossing true)) :=
    hx (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) _ (hG (Sum.inl true))
  exact hT ▸ hw _ _ _ _ (hj _ _ h1 h1)

/-- The wenjugate of the single arrow, as a sequence with this one term in degree one, is
minus the single arrow: the arrow has one tail. -/
theorem isWenjugate_arrow (K : Type*) [Field K] :
    IsHomomorphicExpansion.IsWenjugate K (Pi.single 1 (ArrowSpace.of K false (crossing ())))
      (Pi.single 1 (-ArrowSpace.of K false (crossing ()))) := by
  intro m
  by_cases hm : m = 1
  · subst hm
    rw [Pi.single_eq_same, Pi.single_eq_same, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inr ()) (crossing ()) = [(-1, crossing ())] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm, map_zero]

/-- A diagram without arrows is its own wenjugate: the sequence with the two strands without
arrows in degree zero is the wenjugate of itself. -/
theorem isWenjugate_strands (K : Type*) [Field K] :
    IsHomomorphicExpansion.IsWenjugate K
      (Pi.single 0 (ArrowSpace.of K false
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] [])))
      (Pi.single 0 (ArrowSpace.of K false
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] []))) := by
  intro m
  by_cases hm : m = 0
  · subst hm
    rw [Pi.single_eq_same, aux_of _ _ _ _ (by decide),
      show ArrowOp.aux (Sum.inr ()) (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] []) =
        [(1, Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] [])] by decide]
    simp [ArrowRel.formalSum, ← mk_single]
  · rw [Pi.single_eq_of_ne hm, map_zero]

/-- Over a field in which `2` is not zero the single arrow is not its own wenjugate: the sign
of the tail is not forgotten. -/
theorem not_isWenjugate_arrow_self (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) :
    ¬IsHomomorphicExpansion.IsWenjugate K (Pi.single 1 (ArrowSpace.of K false (crossing ())))
      (Pi.single 1 (ArrowSpace.of K false (crossing ()))) := by
  intro h
  have h1 := (h 1).trans (isWenjugate_arrow K 1).symm
  rw [Pi.single_eq_same, Pi.single_eq_same] at h1
  have h3 : (2 : K) • ArrowSpace.of K false (crossing ()) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h1]
    exact add_neg_cancel _
  exact h2 (smul_of_eq_zero_of_strands K false h2 (crossing ()) (by decide) (by decide)
    (by decide) (by decide) (by decide) 2 h3)

/-- A wen at every tangle end, on the crossing, the vertex, the cap and a circle that passes
over a strand: one wen next to each tangle end, none next to the cap or the legs of the vertex,
none on the circle, and no sign or vertex type changed. -/
theorem withEndWens_values :
    IsHomomorphicExpansion.withEndWens (crossing true) =
      FoamSanity.wenEnds [Mark.wen, Mark.over 0, Mark.wen] [Mark.wen, Mark.under 0, Mark.wen]
        true ∧
    IsHomomorphicExpansion.withEndWens (vertex true : Diagram Bool) =
      FoamSanity.wenVertex true 1 1 1 ∧
    IsHomomorphicExpansion.withEndWens (Diagram.mk 1 [] 1
        [(End.tangle 0, [], End.cap 0)] [] [] : Diagram Bool) =
      Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.wen], End.cap 0)] [] [] ∧
    IsHomomorphicExpansion.withEndWens (FoamSanity.circleOver [Mark.under 0] [Mark.over 0] true) =
      FoamSanity.circleOver [Mark.wen, Mark.under 0, Mark.wen] [Mark.over 0] true := by
  decide

/-- A wen at every tangle end is the twist at the tangle ends, and the diagram of the tests
for w-tangled foams with a wen at every tangle end. -/
theorem withEndWens_eq :
    (∀ {σ : Type} (d : Diagram σ), IsHomomorphicExpansion.withEndWens d =
      Diagram.twist (Diagram.potOf true [] []) d) ∧
    ∀ d : Diagram Bool, IsHomomorphicExpansion.withEndWens d = FoamSanity.wenAtEnds d := by
  refine ⟨fun d => Diagram.ext_of rfl ?_ rfl ?_ rfl rfl, fun d => ?_⟩
  · change d.vertices = Diagram.twistTypes (Diagram.potOf true [] []) d.vertices
    refine List.ext_getElem (by rw [Diagram.length_twistTypes]) fun i h1 h2 => ?_
    rw [Diagram.getElem_twistTypes _ _ h1, Diagram.potOf_leg]
    simp
  · refine List.map_congr_left fun s _ => ?_
    have hat : ∀ ε : End, IsHomomorphicExpansion.endWens ε =
        if Diagram.potOf true [] [] ε then [Mark.wen] else [] :=
      fun ε => by
        induction ε using End.cases' with
        | tangle i => rfl
        | leg v l => rfl
        | cap k => rfl
    rw [hat, hat]
  · refine Diagram.ext_of rfl rfl rfl (List.map_congr_left fun s _ => ?_) rfl rfl
    have hat : ∀ ε : End, IsHomomorphicExpansion.endWens ε = FoamSanity.wenAt ε :=
      fun ε => by
        induction ε using End.cases' with
        | tangle i => rfl
        | leg v l => rfl
        | cap k => rfl
    rw [hat, hat]

/-- Definition 4.20 in `wTF`: for every valid diagram without wens, the foam with a wen at
every tangle end is the foam in which all crossings and all vertices are changed. This holds
with closed components as well, whose signs change for free in `wTF`. -/
theorem class_withEndWens : ∀ d : Diagram Bool, d.Valid → Mark.wen ∉ d.marks →
    (Quot.mk _ (IsHomomorphicExpansion.withEndWens d) : FoamClass WRel foamAux) =
      Quot.mk _ (wenjugate d) := fun d hd hw => by
  rw [withEndWens_eq.2 d, (FoamSanity.wenAtEnds_wenjugate.2.2.2 d hd hw).2]
  rfl

/-- **The sign of the arrow tails cannot be left out of wenjugation**: some expansion that commutes
with the operations at positive discs differs, on a wenjugated foam without caps, from the
relabelling of vertices alone, which multiplies the signed wenjugate by `(-1) ^ m` in degree `m`. -/
theorem exists_isHomomorphicExpansionOn_wenjugation_sign (K : Type*) [Field K] [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        ∃ β : oSkeletonSig.Kind, IsCapFree β ∧
          ∃ (a : ∀ i : Fin [β].length, wTFo.Obj ([β].get i)) (m : ℕ),
            (Z _ (wTFo.op (Sum.inr (Sum.inr (), β)) a) m).1 ≠
              (-1 : K) ^ m • ArrowSpace.aux K true (Sum.inr ())
                (Z β (a ⟨0, Nat.zero_lt_one⟩) m).1 := by
  obtain ⟨Z, hZ, -, -, -⟩ := exists_not_isHomomorphicExpansionOn_negativeDisc K
  have hβ : IsCapFree (wTFo.gen (Sum.inl true)).1 := ⟨crossing true, rfl, rfl⟩
  obtain ⟨g, hg⟩ : ∃ g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) 1 (wTFo.gen (Sum.inl true)).1.1, g.1 = crossing () :=
    exists_arrowGen_crossing ORel ofoamAux (fun g => foamGen (Sum.inl g))
      (Sum.inl true) rfl (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) rfl
  let t : wTFo.Obj (wTFo.gen (Sum.inl true)).1 :=
    ⟨Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅), g.2.2.2 ∅⟩
  have ht : t.1 = Quot.mk _ (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
      (End.tangle 1, [], End.tangle 3)] [] []) := by
    change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅) = _
    rw [hg, resolve_crossing_empty]
  let a := FoamSanity.oSingle (wTFo.gen (Sum.inl true)).2
  let b := FoamSanity.oSingle t
  by_contra hN
  simp only [not_exists, not_and, ne_eq, not_not] at hN
  have ea := hN Z hZ _ hβ a 1
  have eb := hN Z hZ _ hβ b 1
  have hd := IsHomomorphicExpansionOn.wenjugate_crossing_sub_strands K subset_rfl Z hZ t ht a b
    rfl rfl
  have hc : (Z _ (wTFo.gen (Sum.inl true)).2 1).1 - (Z _ t 1).1 =
      ArrowSpace.of K true (crossing ()) :=
    (IsHomomorphicExpansionOn.crossing_sub_strands K Z hZ t ht).2
  have hw : ArrowOp.aux (Sum.inr ()) (crossing ()) = [(-1, crossing ())] := by decide
  have h : ArrowSpace.of K true (crossing ()) = -ArrowSpace.of K true (crossing ()) := by
    refine Eq.trans ?_ hd
    refine Eq.trans ?_ (congrArg₂ (fun x y => x - y) ea eb).symm
    rw [← smul_sub, ← map_sub]
    refine Eq.trans ?_
      (congrArg (fun x => (-1 : K) ^ 1 • ArrowSpace.aux K true (Sum.inr ()) x) hc).symm
    rw [aux_of _ _ _ _ (by decide), hw]
    simp [ArrowRel.formalSum, ← mk_single]
  have h3 : (2 : K) • ArrowSpace.of K true (crossing ()) = 0 := by
    rw [two_smul]
    nth_rewrite 2 [h]
    exact add_neg_cancel _
  exact two_ne_zero (smul_of_eq_zero_of_strands K true two_ne_zero (crossing ()) (by decide)
    (by decide) (by decide) (by decide) (by decide) 2 h3)

/-- In the space of arrow diagrams on skeleta with wens, wenjugation, which multiplies by `-1`
for every arrow tail, is composition with a wen at every tangle end, for every valid diagram
without wens: also when tails lie on closed components, which get no wen. -/
theorem aux_wenjugate_eq_withEndWens (K : Type*) [Field K] (D : Diagram Unit) (hD : D.Valid)
    (hw : Mark.wen ∉ D.marks) :
    ArrowSpace.aux K false (Sum.inr ()) (ArrowSpace.of K false D) =
      ArrowSpace.of K false (IsHomomorphicExpansion.withEndWens D) := by
  have hv : (D.setVertices (D.vertices.map not)).Valid :=
    (valid_setVertices D _ (List.length_map _)).2 hD
  have ht : D.marks.countP ArrowOp.isTail = D.chords.length := by
    have hf : ∀ l : List Mark,
        (l.filter fun x => x ≠ Mark.wen).countP ArrowOp.isTail = l.countP ArrowOp.isTail := by
      intro l
      rw [List.countP_filter]
      refine congrArg (fun p => List.countP p l) (funext fun x => ?_)
      rcases x with (a | a) | u <;> rfl
    rw [← hf, hD.2.countP_eq]
    generalize D.chords.length = n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, List.countP_append, ih]
      rfl
  rw [withEndWens_eq.1 D, ArrowSpace.of_twist_ends K hD hw, aux_of _ _ _ _ hD]
  simp [ArrowOp.aux, ArrowOp.wenjugate, ArrowRel.formalSum, ht, ArrowSpace.of, ← map_smul]

/-- **Wenjugation exchanges the two types of vertices**: it takes a vertex of type `t` without
arrows, whose three edges run to tangle ends, to the vertex of the other type with the same edges,
with no sign. This is the class of the vertex of type `t` with a wen at every tangle end. -/
theorem aux_wenjugate_vertexOf (K : Type*) [Field K] (t a b c : Bool) :
    ArrowSpace.aux K false (Sum.inr ()) (ArrowSpace.of K false (vertexOf t a b c)) =
        ArrowSpace.of K false ((vertexOf t a b c).setVertices [!t]) ∧
      ArrowSpace.of K false ((vertexOf t a b c : Diagram Unit).setVertices [!t]) =
        ArrowSpace.of K false (IsHomomorphicExpansion.withEndWens (vertexOf t a b c)) := by
  have hv : (vertexOf t a b c : Diagram Unit).Valid := by
    revert t a b c; decide
  have hw : Mark.wen ∉ (vertexOf t a b c : Diagram Unit).marks := by
    revert t a b c; decide
  have h : ArrowSpace.aux K false (Sum.inr ()) (ArrowSpace.of K false (vertexOf t a b c)) =
      ArrowSpace.of K false ((vertexOf t a b c).setVertices [!t]) := by
    rw [aux_of _ _ _ _ hv, show ArrowOp.aux (Sum.inr ()) (vertexOf t a b c) =
      [(1, (vertexOf t a b c).setVertices [!t])] by revert t a b c; decide]
    simp [ArrowRel.formalSum, ← mk_single]
  exact ⟨h, h.symm.trans (aux_wenjugate_eq_withEndWens K _ hv hw)⟩

/-- Every orientable w-tangled foam is the class of a valid diagram without wens, so the law
of wenjugation speaks about every one of them. -/
theorem exists_wenFree_diagram {β : oSkeletonSig.Kind} (y : wTFo.Obj β) :
    ∃ d : Diagram Bool, d.Valid ∧ Mark.wen ∉ d.marks ∧ y.1 = Quot.mk _ d := by
  obtain ⟨d, hd, hy, -⟩ := FoamSanity.oObj_generated.1 y
  exact ⟨d, hd.valid (by decide), hd.wenFree_of_orientable, hy⟩

/-- **Being a negative disc does not depend on the diagram**: every skeleton of orientable foams
has a diagram without wens, and an end is a negative disc of it exactly when, in any valid diagram
of the skeleton, it is the stem of a negative vertex with its edge running to a cap. -/
theorem isNegativeDisc_iff {ε : End} {s : oSkeletonSig.Kind} {d : Diagram Bool}
    (hs : s.1 = Quot.mk _ d) (hd : d.Valid) :
    IsNegativeDisc ε s ↔ ∃ (v c : ℕ) (w : List Mark), ε = End.leg v 0 ∧
      d.vertices.getD v true = false ∧
        ((End.leg v 0, w, End.cap c) ∈ d.strands ∨ (End.cap c, w, End.leg v 0) ∈ d.strands) := by
  have key : ∀ {a b : Diagram Bool}, Same (a.skeleton : Diagram Bool) b.skeleton →
      ∀ {p q : End}, (∃ w, (p, w, q) ∈ a.strands ∨ (q, w, p) ∈ a.strands) →
        ∃ w, (p, w, q) ∈ b.strands ∨ (q, w, p) ∈ b.strands := by
    intro a b h p q hpq
    obtain ⟨w, hw⟩ := hpq
    have hm : ∀ {p q : End}, (p, w, q) ∈ a.strands → ∃ w', (p, w', q) ∈ b.strands := by
      intro p q hw
      have hp : List.Perm (b.skeleton : Diagram Bool).strands (a.skeleton : Diagram Bool).strands :=
        h.2.2.2.2.1
      obtain ⟨⟨a', w', b'⟩, hb, e⟩ :=
        List.mem_map.1 (hp.mem_iff.2 (List.mem_map.2 ⟨_, hw, rfl⟩))
      simp only [Prod.mk.injEq] at e
      exact ⟨w', e.1 ▸ e.2.2 ▸ hb⟩
    rcases hw with hw | hw
    · obtain ⟨w', h'⟩ := hm hw
      exact ⟨w', Or.inl h'⟩
    · obtain ⟨w', h'⟩ := hm hw
      exact ⟨w', Or.inr h'⟩
  constructor
  · rintro ⟨d', v, c, w, hd', hd'v, -, hε, ht, hc⟩
    have h := Skeleton.same_skeleton_of_mk_eq_orientable hd'v hd (hd'.symm.trans hs)
    have hv : d.vertices = d'.vertices := h.2.1
    obtain ⟨w', hc'⟩ := key h ⟨w, hc⟩
    exact ⟨v, c, w', hε, hv ▸ ht, hc'⟩
  · rintro ⟨v, c, w, hε, ht, hc⟩
    obtain ⟨x, hx, hxs⟩ := s.2
    obtain ⟨d', hd'v, hw', hd'⟩ := exists_wenFree_diagram (β := s) ⟨x, hx, hxs⟩
    have hs' : s.1 = Quot.mk _ d' := hxs.symm.trans (congrArg FoamClass.skeleton hd')
    have h := Skeleton.same_skeleton_of_mk_eq_orientable hd hd'v (hs.symm.trans hs')
    have hv : d'.vertices = d.vertices := h.2.1
    obtain ⟨w', hc'⟩ := key h ⟨w, hc⟩
    exact ⟨d', v, c, w', hs', hd'v, hw', hε, hv ▸ ht, hc'⟩

/-- **The operations at positive discs do not depend on the diagrams**: in every valid diagram of
the skeleton an unzip at an end is among them exactly when the end is not the stem of a vertex of
negative type whose edge runs to a cap, and wenjugation exactly when the diagram has no caps. -/
theorem mem_capFreeWenjugationPositiveDiscOperations_iff_diagram {ε : End}
    {s : oSkeletonSig.Kind} {d : Diagram Bool} (hs : s.1 = Quot.mk _ d) (hd : d.Valid) :
    ((Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) : oSkeletonSig.Op) ∈
        capFreeWenjugationPositiveDiscOperations ↔
      ¬∃ (v c : ℕ) (w : List Mark), ε = End.leg v 0 ∧ d.vertices.getD v true = false ∧
        ((End.leg v 0, w, End.cap c) ∈ d.strands ∨ (End.cap c, w, End.leg v 0) ∈ d.strands)) ∧
      ((Sum.inr (Sum.inr (), s) : oSkeletonSig.Op) ∈ capFreeWenjugationPositiveDiscOperations ↔
        d.caps = 0) :=
  ⟨unzip_mem_capFreeWenjugationPositiveDiscOperations_iff.trans
      (not_congr (isNegativeDisc_iff hs hd)),
    wenjugation_mem_capFreeWenjugationPositiveDiscOperations_iff.trans (isCapFree_iff hs)⟩

/-- In a valid diagram the number of caps is zero exactly when no edge starts or stops at a
cap. -/
theorem caps_eq_zero_iff_no_capEnd {d : Diagram Bool} (hd : d.Valid) :
    d.caps = 0 ↔ ∀ t ∈ d.strands, ∀ c, t.1 ≠ End.cap c ∧ t.2.2 ≠ End.cap c := by
  constructor
  · intro h t ht c
    have hno : End.cap c ∉ d.skeletonEnds := by
      intro hm
      rw [skeletonEnds, h, List.range_zero, List.map_nil, List.append_nil] at hm
      rcases List.mem_append.1 hm with hm | hm
      · obtain ⟨k, -, hk⟩ := List.mem_map.1 hm
        cases hk
      · obtain ⟨u, -, hu⟩ := List.mem_flatMap.1 hm
        cases hu with
        | tail _ hu => cases hu with
          | tail _ hu => cases hu with
            | tail _ hu => cases hu
    exact ⟨fun e => hno (hd.1.subset (List.mem_flatMap.2 ⟨t, ht, by simp [e]⟩)),
      fun e => hno (hd.1.subset (List.mem_flatMap.2 ⟨t, ht, by simp [e]⟩))⟩
  · intro h
    by_contra hc
    have hm : End.cap 0 ∈ d.skeletonEnds :=
      List.mem_append_right _ (List.mem_map.2 ⟨0, List.mem_range.2 (Nat.pos_of_ne_zero hc), rfl⟩)
    obtain ⟨t, ht, hte⟩ := List.mem_flatMap.1 (hd.1.symm.subset hm)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hte
    rcases hte with e | e
    · exact (h t ht 0).1 e.symm
    · exact (h t ht 0).2 e.symm

/-- **A skeleton is without caps exactly when no edge of it ends at a cap**: it has a valid
diagram without wens, and on every valid diagram of it the count of caps says whether an edge
ends at one. No invalid diagram makes a skeleton with an edge at a cap count as cap-free. -/
theorem isCapFree_iff_no_capEnd (s : oSkeletonSig.Kind) :
    (∃ d : Diagram Bool, d.Valid ∧ Mark.wen ∉ d.marks ∧ s.1 = Quot.mk _ d) ∧
      ∀ d : Diagram Bool, d.Valid → s.1 = Quot.mk _ d →
        (IsCapFree s ↔ ∀ t ∈ d.strands, ∀ c, t.1 ≠ End.cap c ∧ t.2.2 ≠ End.cap c) := by
  obtain ⟨x, hx, hxs⟩ := s.2
  obtain ⟨d, hd, hw, hxd⟩ := exists_wenFree_diagram (β := s) ⟨x, hx, hxs⟩
  exact ⟨⟨d, hd, hw, hxs.symm.trans (congrArg FoamClass.skeleton hxd)⟩,
    fun e he hse => (isCapFree_iff hse).trans (caps_eq_zero_iff_no_capEnd he)⟩

/-- A skeleton with vertices and no caps is without caps, and one with both is not: an edge
between two vertices, and a vertex with a cap on its stem. -/
theorem isCapFree_stemEdge_not_discVertex :
    (∀ s : oSkeletonSig.Kind, s.1 = Quot.mk _ stemEdge → IsCapFree s) ∧
      ∀ (t : Bool) (s : oSkeletonSig.Kind), s.1 = Quot.mk _ (discVertex t) → ¬IsCapFree s :=
  ⟨fun _ hs => (isCapFree_iff hs).2 rfl,
    fun _ _ hs h => Nat.one_ne_zero ((isCapFree_iff hs).1 h)⟩

/-- A homomorphic expansion of w-tangled foams commutes with wenjugation on the orientable
w-tangled foams, read as w-tangled foams: its value on the wenjugate of an object of `wTFo`
is, in every degree, the wenjugate of its value on the object. -/
theorem IsHomomorphicExpansion.incl_wenjugation (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) {β : oSkeletonSig.Kind} (x : wTFo.Obj β) (m : ℕ) :
    (Z _ (FoamSanity.incl (wTFo.op (Sum.inr (Sum.inr (), β)) (FoamSanity.oSingle x))) m).1 =
      ArrowSpace.aux K false (Sum.inr ()) (Z _ (FoamSanity.incl x) m).1 := by
  obtain ⟨d, hd, hw, hx⟩ := exists_wenFree_diagram x
  refine hZ.2.2 β x d hd hw hx _ _ _ _ ?_ ?_ m
  · change FoamSanity.toFoam x.1 = _
    rw [hx]
    rfl
  · rw [FoamSanity.incl_wenjugation_wens x hx hd hw, withEndWens_eq.2 d]

/-- The value of a homomorphic expansion of w-tangled foams on the negative crossing, the
wenjugate of the positive crossing, is in every degree the wenjugate of its value on the
positive crossing. -/
theorem IsHomomorphicExpansion.wenjugate_crossing (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (m : ℕ) :
    (Z _ (wTF.gen (Sum.inl (Sum.inl false))).2 m).1 =
      ArrowSpace.aux K false (Sum.inr ()) (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 m).1 :=
  hZ.2.2 _ (wTFo.gen (Sum.inl true)).2 (crossing true) (by decide) (by decide) rfl _ _ _ _ rfl
    (class_withEndWens (crossing true) (by decide) (by decide)).symm m

/-- The positive crossing with a wen at each of its four ends: the value of a homomorphic
expansion of w-tangled foams on it is, in every degree, the wenjugate of its value on the
positive crossing. -/
theorem IsHomomorphicExpansion.wens_crossing (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) {α : skeletonSig.Kind} (x : wTF.Obj α)
    (hx : x.1 = Quot.mk _ (Diagram.mk 4 [] 0
      [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.wen], End.tangle 2),
        (End.tangle 1, [Mark.wen, Mark.under 0, Mark.wen], End.tangle 3)] [] [true]))
    (m : ℕ) :
    (Z _ x m).1 =
      ArrowSpace.aux K false (Sum.inr ()) (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 m).1 :=
  hZ.2.2 _ (wTFo.gen (Sum.inl true)).2 (crossing true) (by decide) (by decide) rfl _ _ _ x rfl
    hx m

/-- The vertex at which two edges merge, with a wen on each of its three edges: the value of a
homomorphic expansion of w-tangled foams on it is, in every degree, the wenjugate of its value
on the vertex. -/
theorem IsHomomorphicExpansion.wens_vertex (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) {α : skeletonSig.Kind} (x : wTF.Obj α)
    (hx : x.1 = Quot.mk _ (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.wen], End.leg 0 2),
      (End.tangle 1, [Mark.wen], End.leg 0 1), (End.leg 0 0, [Mark.wen], End.tangle 2)] [] []))
    (m : ℕ) :
    (Z _ x m).1 =
      ArrowSpace.aux K false (Sum.inr ())
        (Z _ (wTF.gen (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))).2 m).1 :=
  hZ.2.2 _ (wTFo.gen (Sum.inr (Sum.inl (true, true, false, false)))).2 (vertex true)
    (by decide) (by decide) rfl _ _ _ x rfl hx m

/-- The value of a homomorphic expansion of w-tangled foams on the two strands without
crossing, a foam that is its own wenjugate, is fixed by the wenjugation of arrow diagrams in
every degree. -/
theorem IsHomomorphicExpansion.wenjugate_strands (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (t : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) (m : ℕ) :
    (Z _ t m).1 = ArrowSpace.aux K false (Sum.inr ()) (Z _ t m).1 := by
  obtain ⟨β, y, hy, -⟩ := FoamSanity.oObj_generated.2.1 _ generated_crossing_strands.2
  exact hZ.2.2 β y _ (by decide) (by decide) hy _ _ t t ht
    (ht.trans (class_withEndWens (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
      (End.tangle 1, [], End.tangle 3)] [] []) (by decide) (by decide)).symm) m

/-- Wenjugation changes the sign of the single arrow: the values of a homomorphic expansion
of w-tangled foams on the negative crossing and on two strands without crossing differ in
degree one by minus the arrow from the over strand to the under strand. -/
theorem IsHomomorphicExpansion.wenjugate_crossing_sub_strands (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (t : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) :
    (Z _ (wTF.gen (Sum.inl (Sum.inl false))).2 1).1 - (Z _ t 1).1 =
      -ArrowSpace.of K false (crossing ()) := by
  have h : (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 1).1 - (Z _ t 1).1 =
      ArrowSpace.of K false (crossing ()) :=
    (IsHomomorphicExpansion.crossing_sub_strands K Z hZ t ht).2
  have hw : ArrowOp.aux (Sum.inr ()) (crossing ()) = [(-1, crossing ())] := by decide
  refine (congrArg₂ (fun x y => x - y) (IsHomomorphicExpansion.wenjugate_crossing K Z hZ 1)
    (IsHomomorphicExpansion.wenjugate_strands K Z hZ t ht 1)).trans ?_
  rw [← map_sub, h, aux_of _ _ _ _ (by decide), hw]
  simp [ArrowRel.formalSum, ← mk_single]

/-! ### Homomorphic expansions and the auxiliary operations -/

/-- A homomorphic expansion of w-tangled foams commutes with the auxiliary operations at an
end `ε` of an edge, the orientation switch (`i = Sum.inl ε`), the unzip
(`i = Sum.inr (Sum.inl ε)`) and the deletion of a long strand (`i = Sum.inr (Sum.inr ε)`):
the term of each degree of the value of the image of a foam is the image of the term of the
value of the foam. -/
theorem IsHomomorphicExpansion.aux (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (i : End ⊕ End ⊕ End) (β : skeletonSig.Kind)
    (a : ∀ j : Fin [β].length, wTF.Obj ([β].get j)) (m : ℕ) :
    (Z _ (wTF.op (Sum.inr (i, β)) a) m).1 =
      ArrowSpace.aux K false (Sum.inl i) (Z β (a ⟨0, Nat.zero_lt_one⟩) m).1 :=
  congrArg Subtype.val (congrFun (hZ.2.1 (Sum.inr (i, β)) a) m)

/-- A homomorphic expansion of orientable w-tangled foams commutes, on foams with or without
caps, with the orientation switch (`i = Sum.inl ε`), the unzip (`i = Sum.inr (Sum.inl ε)`) and
the deletion of a long strand (`i = Sum.inr (Sum.inr ε)`) at an end `ε` of an edge. -/
theorem IsHomomorphicExpansionOn.aux (K : Type*) [Field K] {P : Set oSkeletonSig.2.1}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (i : End ⊕ End ⊕ End) (β : oSkeletonSig.Kind)
    (hi : (Sum.inr (Sum.inl i, β) : oSkeletonSig.Op) ∈ P)
    (a : ∀ j : Fin [β].length, wTFo.Obj ([β].get j)) (m : ℕ) :
    (Z _ (wTFo.op (Sum.inr (Sum.inl i, β)) a) m).1 =
      ArrowSpace.aux K true (Sum.inl i) (Z β (a ⟨0, Nat.zero_lt_one⟩) m).1 :=
  congrArg Subtype.val (congrFun (hZ.2 (Sum.inr (Sum.inl i, β)) a hi) m)

/-- The orientation switch of the over strand turns the positive crossing into a negative
crossing whose over strand is reversed. -/
theorem switch_crossing
    (a : ∀ i : Fin [(wTF.gen (Sum.inl (Sum.inl true))).1].length,
      wTF.Obj ([(wTF.gen (Sum.inl (Sum.inl true))).1].get i))
    (ha : a ⟨0, Nat.zero_lt_one⟩ = (wTF.gen (Sum.inl (Sum.inl true))).2) :
    (wTF.op (Sum.inr (Sum.inl (End.tangle 0), (wTF.gen (Sum.inl (Sum.inl true))).1)) a).1 =
      Quot.mk _ (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [false]) := by
  change FoamClass.aux (Sum.inl (End.tangle 0)) (a ⟨0, Nat.zero_lt_one⟩).1 = _
  rw [ha]
  rfl

/-- The orientation switch changes the sign of the single arrow: the values of a homomorphic
expansion of w-tangled foams on the positive crossing with its over strand reversed, which is
a negative crossing, and on two strands without crossing with the same strand reversed differ
in degree one by minus the arrow from the reversed strand to the other strand. -/
theorem IsHomomorphicExpansion.switch_crossing_sub_strands (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (t : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []))
    (a b : ∀ i : Fin [(wTF.gen (Sum.inl (Sum.inl true))).1].length,
      wTF.Obj ([(wTF.gen (Sum.inl (Sum.inl true))).1].get i))
    (ha : a ⟨0, Nat.zero_lt_one⟩ = (wTF.gen (Sum.inl (Sum.inl true))).2)
    (hb : b ⟨0, Nat.zero_lt_one⟩ = t) :
    (Z _ (wTF.op (Sum.inr (Sum.inl (End.tangle 0), (wTF.gen (Sum.inl (Sum.inl true))).1)) a) 1 -
        Z _ (wTF.op (Sum.inr (Sum.inl (End.tangle 0), (wTF.gen (Sum.inl (Sum.inl true))).1)) b)
          1).1 =
      -ArrowSpace.of K false (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) := by
  have h : (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 1).1 - (Z _ t 1).1 =
      ArrowSpace.of K false (crossing ()) :=
    (IsHomomorphicExpansion.crossing_sub_strands K Z hZ t ht).2
  have hw : ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0))) (crossing ()) =
      [(-1, Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()])] := by decide
  have e1 := IsHomomorphicExpansion.aux K Z hZ (Sum.inl (End.tangle 0)) _ a 1
  have e2 := IsHomomorphicExpansion.aux K Z hZ (Sum.inl (End.tangle 0)) _ b 1
  rw [ha] at e1
  rw [hb] at e2
  refine (congrArg₂ (fun x y => x - y) e1 e2).trans ?_
  rw [← map_sub, h, aux_of _ _ _ _ (by decide), hw]
  simp [ArrowRel.formalSum, ← mk_single]

/-- The orientation switch changes the sign of the single arrow, for orientable foams: the
values of a homomorphic expansion of orientable w-tangled foams on the positive crossing with
its over strand reversed and on two strands without crossing with the same strand reversed
differ in degree one by minus the arrow from the reversed strand to the other strand. -/
theorem IsHomomorphicExpansionOn.switch_crossing_sub_strands (K : Type*) [Field K]
    {P : Set oSkeletonSig.2.1}
    (hP : capFreeWenjugationPositiveDiscOperations ⊆ P)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []))
    (a b : ∀ i : Fin [(wTFo.gen (Sum.inl true)).1].length,
      wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i))
    (ha : a ⟨0, Nat.zero_lt_one⟩ = (wTFo.gen (Sum.inl true)).2)
    (hb : b ⟨0, Nat.zero_lt_one⟩ = t) :
    (Z _ (wTFo.op
          (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), (wTFo.gen (Sum.inl true)).1)) a) 1 -
        Z _ (wTFo.op
          (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), (wTFo.gen (Sum.inl true)).1)) b) 1).1 =
      -ArrowSpace.of K true (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) := by
  have h : (Z _ (wTFo.gen (Sum.inl true)).2 1).1 - (Z _ t 1).1 =
      ArrowSpace.of K true (crossing ()) :=
    (IsHomomorphicExpansionOn.crossing_sub_strands K Z hZ t ht).2
  have hw : ArrowOp.aux (Sum.inl (Sum.inl (End.tangle 0))) (crossing ()) =
      [(-1, Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()])] := by decide
  have e1 := IsHomomorphicExpansionOn.aux K Z hZ (Sum.inl (End.tangle 0)) _
    (hP (switch_mem_capFreeWenjugationPositiveDiscOperations _ _)) a 1
  have e2 := IsHomomorphicExpansionOn.aux K Z hZ (Sum.inl (End.tangle 0)) _
    (hP (switch_mem_capFreeWenjugationPositiveDiscOperations _ _)) b 1
  rw [ha] at e1
  rw [hb] at e2
  refine (congrArg₂ (fun x y => x - y) e1 e2).trans ?_
  rw [← map_sub, h, aux_of _ _ _ _ (by decide), hw]
  simp [ArrowRel.formalSum, ← mk_single]

/-- Deleting a strand of the crossing: the deletion of the over strand sends the terms of
every degree of the values of a homomorphic expansion of w-tangled foams on the positive
crossing and on two strands without crossing to the same element, because both foams become
a single strand. -/
theorem IsHomomorphicExpansion.delete_crossing (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (t : wTF.Obj (wTF.gen (Sum.inl (Sum.inl true))).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) (m : ℕ) :
    ArrowSpace.aux K false (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (Z _ (wTF.gen (Sum.inl (Sum.inl true))).2 m).1 =
      ArrowSpace.aux K false (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (Z _ t m).1 := by
  obtain ⟨a, ha⟩ : ∃ a : ∀ i : Fin [(wTF.gen (Sum.inl (Sum.inl true))).1].length,
      wTF.Obj ([(wTF.gen (Sum.inl (Sum.inl true))).1].get i),
      a ⟨0, Nat.zero_lt_one⟩ = (wTF.gen (Sum.inl (Sum.inl true))).2 :=
    ⟨fun i => Fin.cases (motive := fun i =>
      wTF.Obj ([(wTF.gen (Sum.inl (Sum.inl true))).1].get i))
      (wTF.gen (Sum.inl (Sum.inl true))).2 (fun j => j.elim0) i, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ∀ i : Fin [(wTF.gen (Sum.inl (Sum.inl true))).1].length,
      wTF.Obj ([(wTF.gen (Sum.inl (Sum.inl true))).1].get i), b ⟨0, Nat.zero_lt_one⟩ = t :=
    ⟨fun i => Fin.cases (motive := fun i =>
      wTF.Obj ([(wTF.gen (Sum.inl (Sum.inl true))).1].get i)) t (fun j => j.elim0) i, rfl⟩
  have e1 := IsHomomorphicExpansion.aux K Z hZ (Sum.inr (Sum.inr (End.tangle 0))) _ a m
  have e2 := IsHomomorphicExpansion.aux K Z hZ (Sum.inr (Sum.inr (End.tangle 0))) _ b m
  rw [ha] at e1
  rw [hb] at e2
  refine e1.symm.trans (Eq.trans ?_ e2)
  have hd : foamAux (Sum.inr (Sum.inr (End.tangle 0))) (crossing true) =
      foamAux (Sum.inr (Sum.inr (End.tangle 0)))
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] []) := by decide
  have hab : wTF.op (Sum.inr (Sum.inr (Sum.inr (End.tangle 0)),
      (wTF.gen (Sum.inl (Sum.inl true))).1)) a =
      wTF.op (Sum.inr (Sum.inr (Sum.inr (End.tangle 0)),
        (wTF.gen (Sum.inl (Sum.inl true))).1)) b := by
    apply Subtype.ext
    change FoamClass.aux (Sum.inr (Sum.inr (End.tangle 0))) (a ⟨0, Nat.zero_lt_one⟩).1 =
      FoamClass.aux (Sum.inr (Sum.inr (End.tangle 0))) (b ⟨0, Nat.zero_lt_one⟩).1
    rw [ha, hb, ht]
    exact congrArg (Quot.mk _) hd
  exact congrArg (fun x => (Z _ x m).1) hab

/-- Deleting a strand of the crossing, for orientable foams: the deletion of the over strand
sends the terms of every degree of the values of a homomorphic expansion of orientable
w-tangled foams on the positive crossing and on two strands without crossing to the same
element. -/
theorem IsHomomorphicExpansionOn.delete_crossing (K : Type*) [Field K] {P : Set oSkeletonSig.2.1}
    (hP : capFreeWenjugationPositiveDiscOperations ⊆ P)
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) (m : ℕ) :
    ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (Z _ (wTFo.gen (Sum.inl true)).2 m).1 =
      ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (Z _ t m).1 := by
  obtain ⟨a, ha⟩ : ∃ a : ∀ i : Fin [(wTFo.gen (Sum.inl true)).1].length,
      wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i),
      a ⟨0, Nat.zero_lt_one⟩ = (wTFo.gen (Sum.inl true)).2 :=
    ⟨fun i => Fin.cases (motive := fun i => wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i))
      (wTFo.gen (Sum.inl true)).2 (fun j => j.elim0) i, rfl⟩
  obtain ⟨b, hb⟩ : ∃ b : ∀ i : Fin [(wTFo.gen (Sum.inl true)).1].length,
      wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i), b ⟨0, Nat.zero_lt_one⟩ = t :=
    ⟨fun i => Fin.cases (motive := fun i => wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i))
      t (fun j => j.elim0) i, rfl⟩
  have e1 := IsHomomorphicExpansionOn.aux K Z hZ
    (Sum.inr (Sum.inr (End.tangle 0))) _ (hP
        (delete_mem_capFreeWenjugationPositiveDiscOperations _ _)) a m
  have e2 := IsHomomorphicExpansionOn.aux K Z hZ
    (Sum.inr (Sum.inr (End.tangle 0))) _ (hP
        (delete_mem_capFreeWenjugationPositiveDiscOperations _ _)) b m
  rw [ha] at e1
  rw [hb] at e2
  refine e1.symm.trans (Eq.trans ?_ e2)
  have hd : ofoamAux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (crossing true) =
      ofoamAux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
          (End.tangle 1, [], End.tangle 3)] [] []) := by decide
  have hab : wTFo.op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))),
      (wTFo.gen (Sum.inl true)).1)) a =
      wTFo.op (Sum.inr (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))),
        (wTFo.gen (Sum.inl true)).1)) b := by
    apply Subtype.ext
    change FoamClass.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (a ⟨0, Nat.zero_lt_one⟩).1 =
      FoamClass.aux (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (b ⟨0, Nat.zero_lt_one⟩).1
    rw [ha, hb, ht]
    exact congrArg (Quot.mk _) hd
  exact congrArg (fun x => (Z _ x m).1) hab

/-! ### Homomorphic expansions are determined by the generators -/

/-- Renaming the chords of a mark by the identity does nothing. -/
theorem mark_map_id : Mark.map (fun c => c) = id := by
  funext x
  rcases x with (c | c) | u
  · rfl
  · rfl
  · rfl

/-- Renaming the tangle ends, vertices and caps of an end by the identity does nothing. -/
theorem end_map_id : End.map (fun i => i) (fun v => v) (fun c => c) = id := by
  funext x
  rcases x with i | ⟨v, l⟩ | c
  · rfl
  · rfl
  · rfl

/-- The empty diagram is a unit on the left for the disjoint union. -/
theorem empty_juxt {σ : Type} (d : Diagram σ) : juxt empty d = d := by
  obtain ⟨e, v, c, s, l, ch⟩ := d
  simp [juxt, empty, Diagram.mk, ends, vertices, caps, strands, loops, chords, mark_map_id,
    end_map_id]
  rfl

/-- The wiring diagram with no input, no output, no wire and no circle acts as the
identity on every diagram. -/
theorem rewire_empty_wiring (d : Diagram Bool) :
    rewire (WiringDiagram.ofList [] 0 (by decide) : WiringDiagram [] []) d = d := by
  unfold rewire
  split_ifs with h
  · have h0 : (ofWiring (WiringDiagram.ofList [] 0 (by decide) : WiringDiagram [] []) :
        Diagram Bool) = empty := by decide
    rw [h0, empty_juxt]
    rfl
  · rfl

/-- Two objects of `wTF` with the same underlying class have the same skeleton, and two
families of maps that agree on one of them agree on the other. -/
theorem eq_of_class_eq {K : Type*} [Field K]
    (Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    {α γ : skeletonSig.Kind} (x : wTF.Obj α) (y : wTF.Obj γ) (hxy : x.1 = y.1)
    (hy : Z γ y = Z' γ y) : Z α x = Z' α x := by
  have hαγ : α = γ :=
    Subtype.ext (x.2.2.symm.trans ((congrArg FoamClass.skeleton hxy).trans y.2.2))
  subst hαγ
  have hx : x = y := Subtype.ext hxy
  subst hx
  exact hy

/-- **A homomorphic expansion of w-tangled foams is determined by its values on the
generators** (Section 4.4): two families of maps that commute with all the operations of
`wTF`, the wiring diagrams, the orientation switches, the unzips and the deletions of long
strands, and agree on the crossings, the vertices, the cap and the wen agree on every foam. -/
theorem eq_of_isHom_of_gen (K : Type*) [Field K]
    (Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : AlgStructure.IsHom wTF (Asw K) Z) (hZ' : AlgStructure.IsHom wTF (Asw K) Z')
    (hgen : ∀ g, Z _ (wTF.gen g).2 = Z' _ (wTF.gen g).2)
    (α : skeletonSig.Kind) (x : wTF.Obj α) : Z α x = Z' α x := by
  obtain ⟨c, ⟨d, hd, rfl⟩, hs⟩ := x
  have key : Generated foamGen foamAux d ∧
      ∀ (α : skeletonSig.Kind)
        (h : IsGenerated WRel foamAux foamGen (Quot.mk _ d) ∧
          FoamClass.skeleton (Quot.mk _ d : FoamClass WRel foamAux) = α.1),
        Z α ⟨Quot.mk _ d, h⟩ = Z' α ⟨Quot.mk _ d, h⟩ := by
    refine hd (fun d => Generated foamGen foamAux d ∧
      ∀ (α : skeletonSig.Kind)
        (h : IsGenerated WRel foamAux foamGen (Quot.mk _ d) ∧
          FoamClass.skeleton (Quot.mk _ d : FoamClass WRel foamAux) = α.1),
        Z α ⟨Quot.mk _ d, h⟩ = Z' α ⟨Quot.mk _ d, h⟩) ?_ ?_ ?_ ?_ ?_
    · intro g
      refine ⟨fun P hG _ _ _ _ => hG g, fun α h => ?_⟩
      exact eq_of_class_eq Z Z' _ (wTF.gen g).2 rfl (hgen g)
    · refine ⟨fun P _ he _ _ _ => he, fun α h => ?_⟩
      have e1 := hZ (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, []))
        (fun i => i.elim0)
      have e2 := hZ' (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, []))
        (fun i => i.elim0)
      refine eq_of_class_eq Z Z' _ (wTF.op (Sum.inl
        (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [])) (fun i => i.elim0)) ?_
        (e1.trans (Eq.trans ?_ e2.symm))
      · exact congrArg (Quot.mk _) (rewire_empty_wiring empty).symm
      · exact congrArg _ (funext fun i => i.elim0)
    · rintro a b ⟨ha, iha⟩ ⟨hb, ihb⟩
      refine ⟨fun P hG he hj hw hx =>
        hj a b (ha P hG he hj hw hx) (hb P hG he hj hw hx), fun α h => ?_⟩
      obtain ⟨ka, xa, hxa, hA⟩ : ∃ (ka : skeletonSig.Kind) (xa : wTF.Obj ka),
          xa.1 = Quot.mk _ a ∧ Z ka xa = Z' ka xa :=
        ⟨⟨_, Quot.mk _ a, ⟨a, ha, rfl⟩, rfl⟩, ⟨Quot.mk _ a, ⟨a, ha, rfl⟩, rfl⟩, rfl, iha _ _⟩
      obtain ⟨kb, xb, hxb, hB⟩ : ∃ (kb : skeletonSig.Kind) (xb : wTF.Obj kb),
          xb.1 = Quot.mk _ b ∧ Z kb xb = Z' kb xb :=
        ⟨⟨_, Quot.mk _ b, ⟨b, hb, rfl⟩, rfl⟩, ⟨Quot.mk _ b, ⟨b, hb, rfl⟩, rfl⟩, rfl, ihb _ _⟩
      obtain ⟨inp, h0, h1⟩ : ∃ inp : ∀ i : Fin [ka, kb].length, wTF.Obj ([ka, kb].get i),
          inp ⟨0, Nat.zero_lt_two⟩ = xa ∧ inp ⟨1, Nat.one_lt_two⟩ = xb :=
        ⟨fun i => Fin.cases (motive := fun i => wTF.Obj ([ka, kb].get i)) xa
          (fun j => Fin.cases (motive := fun j => wTF.Obj ([ka, kb].get j.succ)) xb
            (fun l => l.elim0) j) i, rfl, rfl⟩
      have e1 := hZ (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [ka, kb])) inp
      have e2 := hZ' (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [ka, kb])) inp
      refine eq_of_class_eq Z Z' _ (wTF.op (Sum.inl
        (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [ka, kb])) inp) ?_
        (e1.trans (Eq.trans ?_ e2.symm))
      · change Quot.mk _ (properJuxt a b) = FoamClass.rewire _
          (FoamClass.juxt (inp ⟨0, Nat.zero_lt_two⟩).1
            (FoamClass.juxt (inp ⟨1, Nat.one_lt_two⟩).1 (Quot.mk _ empty)))
        rw [h0, h1, hxa, hxb]
        change Quot.mk _ (properJuxt a b) =
          Quot.mk _ (properOp (rewire _) (properJuxt a (properJuxt b empty)))
        rw [properJuxt_empty, properJuxt_proper_right,
          properOp_of_valid (valid_properJuxt a b)
            (by rw [rewire_empty_wiring]; exact valid_properJuxt a b), rewire_empty_wiring]
      · refine congrArg _ (funext fun i => ?_)
        refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) i
        · change Z ka (inp ⟨0, Nat.zero_lt_two⟩) = Z' ka (inp ⟨0, Nat.zero_lt_two⟩)
          rw [h0]
          exact hA
        · change Z kb (inp ⟨1, Nat.one_lt_two⟩) = Z' kb (inp ⟨1, Nat.one_lt_two⟩)
          rw [h1]
          exact hB
    · rintro ins out D a ⟨ha, iha⟩
      refine ⟨fun P hG he hj hw hx => hw ins out D a (ha P hG he hj hw hx), fun α h => ?_⟩
      obtain ⟨ka, xa, hxa, hA⟩ : ∃ (ka : skeletonSig.Kind) (xa : wTF.Obj ka),
          xa.1 = Quot.mk _ a ∧ Z ka xa = Z' ka xa :=
        ⟨⟨_, Quot.mk _ a, ⟨a, ha, rfl⟩, rfl⟩, ⟨Quot.mk _ a, ⟨a, ha, rfl⟩, rfl⟩, rfl, iha _ _⟩
      obtain ⟨inp, h0⟩ : ∃ inp : ∀ i : Fin [ka].length, wTF.Obj ([ka].get i),
          inp ⟨0, Nat.zero_lt_one⟩ = xa :=
        ⟨fun i => Fin.cases (motive := fun i => wTF.Obj ([ka].get i)) xa
          (fun l => l.elim0) i, rfl⟩
      have e1 := hZ (Sum.inl (⟨ins, out, D⟩, [ka])) inp
      have e2 := hZ' (Sum.inl (⟨ins, out, D⟩, [ka])) inp
      refine eq_of_class_eq Z Z' _ (wTF.op (Sum.inl (⟨ins, out, D⟩, [ka])) inp) ?_
        (e1.trans (Eq.trans ?_ e2.symm))
      · change Quot.mk _ (properOp (rewire D) a) = FoamClass.rewire D
          (FoamClass.juxt (inp ⟨0, Nat.zero_lt_one⟩).1 (Quot.mk _ empty))
        rw [h0, hxa]
        change Quot.mk _ (properOp (rewire D) a) =
          Quot.mk _ (properOp (rewire D) (properJuxt a empty))
        rw [properJuxt_empty, properOp_proper]
      · refine congrArg _ (funext fun i => ?_)
        refine Fin.cases ?_ (fun l => l.elim0) i
        change Z ka (inp ⟨0, Nat.zero_lt_one⟩) = Z' ka (inp ⟨0, Nat.zero_lt_one⟩)
        rw [h0]
        exact hA
    · rintro i a ⟨ha, iha⟩
      refine ⟨fun P hG he hj hw hx => hx i a (ha P hG he hj hw hx), fun α h => ?_⟩
      obtain ⟨ka, xa, hxa, hA⟩ : ∃ (ka : skeletonSig.Kind) (xa : wTF.Obj ka),
          xa.1 = Quot.mk _ a ∧ Z ka xa = Z' ka xa :=
        ⟨⟨_, Quot.mk _ a, ⟨a, ha, rfl⟩, rfl⟩, ⟨Quot.mk _ a, ⟨a, ha, rfl⟩, rfl⟩, rfl, iha _ _⟩
      obtain ⟨inp, h0⟩ : ∃ inp : ∀ i : Fin [ka].length, wTF.Obj ([ka].get i),
          inp ⟨0, Nat.zero_lt_one⟩ = xa :=
        ⟨fun i => Fin.cases (motive := fun i => wTF.Obj ([ka].get i)) xa
          (fun l => l.elim0) i, rfl⟩
      have e1 := hZ (Sum.inr (i, ka)) inp
      have e2 := hZ' (Sum.inr (i, ka)) inp
      refine eq_of_class_eq Z Z' _ (wTF.op (Sum.inr (i, ka)) inp) ?_
        (e1.trans (Eq.trans ?_ e2.symm))
      · change Quot.mk _ (properOp (foamAux i) a) = FoamClass.aux i (inp ⟨0, Nat.zero_lt_one⟩).1
        rw [h0, hxa]
        rfl
      · refine congrArg _ (funext fun j => ?_)
        refine Fin.cases ?_ (fun l => l.elim0) j
        change Z ka (inp ⟨0, Nat.zero_lt_one⟩) = Z' ka (inp ⟨0, Nat.zero_lt_one⟩)
        rw [h0]
        exact hA
  exact key.2 α ⟨⟨d, hd, rfl⟩, hs⟩

/-- Two objects of `wTFo` with the same underlying class have the same skeleton, and two
families of maps that agree on one of them agree on the other. -/
theorem eq_of_class_eq_o {K : Type*} [Field K]
    (Z Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    {α γ : oSkeletonSig.Kind} (x : wTFo.Obj α) (y : wTFo.Obj γ) (hxy : x.1 = y.1)
    (hy : Z γ y = Z' γ y) : Z α x = Z' α x := by
  have hαγ : α = γ :=
    Subtype.ext (x.2.2.symm.trans ((congrArg FoamClass.skeleton hxy).trans y.2.2))
  subst hαγ
  have hx : x = y := Subtype.ext hxy
  subst hx
  exact hy

/-- **A homomorphic expansion of orientable w-tangled foams is determined by its values on
the generators**: two families of maps that commute with the wiring diagrams, the orientation
switches, the unzips and the deletions of long strands, and agree on the crossings, the
vertices and the cap agree on every foam. Wenjugation is not needed: the wenjugate of a
generator is again a crossing, a cap or a vertex with its ends reordered, and wenjugation
commutes with the other operations. -/
theorem eq_of_commute_of_gen_o (K : Type*) [Field K]
    (Z Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : ∀ (β : oSkeletonSig.Op)
      (a : ∀ i : Fin (oSkeletonSig.dom β).length, wTFo.Obj ((oSkeletonSig.dom β).get i)),
      (∀ s, β ≠ Sum.inr (Sum.inr (), s)) →
        Z _ (wTFo.op β a) = (Aswo K).op β (fun i => Z _ (a i)))
    (hZ' : ∀ (β : oSkeletonSig.Op)
      (a : ∀ i : Fin (oSkeletonSig.dom β).length, wTFo.Obj ((oSkeletonSig.dom β).get i)),
      (∀ s, β ≠ Sum.inr (Sum.inr (), s)) →
        Z' _ (wTFo.op β a) = (Aswo K).op β (fun i => Z' _ (a i)))
    (hgen : ∀ g, Z _ (wTFo.gen g).2 = Z' _ (wTFo.gen g).2)
    (α : oSkeletonSig.Kind) (x : wTFo.Obj α) : Z α x = Z' α x := by
  obtain ⟨c, ⟨d, hd, rfl⟩, hs⟩ := x
  -- the two families agree on every foam with the class of the given diagram
  let Agree : Diagram Bool → Prop := fun d => ∀ (α : oSkeletonSig.Kind) (x : wTFo.Obj α),
    x.1 = Quot.mk _ d → Z α x = Z' α x
  have hobj : ∀ {d : Diagram Bool}, Generated (fun g => foamGen (Sum.inl g)) ofoamAux d →
      Agree d → ∃ (k : oSkeletonSig.Kind) (y : wTFo.Obj k), y.1 = Quot.mk _ d ∧
        Z k y = Z' k y := fun {d} hd hA =>
    ⟨⟨_, Quot.mk _ d, ⟨d, hd, rfl⟩, rfl⟩, ⟨Quot.mk _ d, ⟨d, hd, rfl⟩, rfl⟩, rfl,
      hA _ _ rfl⟩
  have hclass : ∀ {d : Diagram Bool} {k : oSkeletonSig.Kind} (y : wTFo.Obj k),
      y.1 = Quot.mk _ d → Z k y = Z' k y → Agree d :=
    fun y hy h α x hx => eq_of_class_eq_o Z Z' x y (hx.trans hy.symm) h
  have hwire : ∀ {a : Diagram Bool}, Generated (fun g => foamGen (Sum.inl g)) ofoamAux a →
      Agree a → ∀ {ins : List (List Bool)} {out : List Bool} (D : WiringDiagram ins out),
        Agree (properOp (rewire D) a) := by
    intro a ha hA ins out D
    obtain ⟨ka, xa, hxa, hA⟩ := hobj ha hA
    obtain ⟨inp, h0⟩ : ∃ inp : ∀ i : Fin [ka].length, wTFo.Obj ([ka].get i),
        inp ⟨0, Nat.zero_lt_one⟩ = xa :=
      ⟨fun i => Fin.cases (motive := fun i => wTFo.Obj ([ka].get i)) xa
        (fun l => l.elim0) i, rfl⟩
    have e1 := hZ (Sum.inl (⟨ins, out, D⟩, [ka])) inp (fun _ h => by cases h)
    have e2 := hZ' (Sum.inl (⟨ins, out, D⟩, [ka])) inp (fun _ h => by cases h)
    refine hclass (wTFo.op (Sum.inl (⟨ins, out, D⟩, [ka])) inp) ?_
      (e1.trans (Eq.trans ?_ e2.symm))
    · change FoamClass.rewire D
        (FoamClass.juxt (inp ⟨0, Nat.zero_lt_one⟩).1 (Quot.mk _ empty)) =
          Quot.mk _ (properOp (rewire D) a)
      rw [h0, hxa]
      change Quot.mk _ (properOp (rewire D) (properJuxt a empty)) =
        Quot.mk _ (properOp (rewire D) a)
      rw [properJuxt_empty, properOp_proper]
    · refine congrArg _ (funext fun i => ?_)
      refine Fin.cases ?_ (fun l => l.elim0) i
      change Z ka (inp ⟨0, Nat.zero_lt_one⟩) = Z' ka (inp ⟨0, Nat.zero_lt_one⟩)
      rw [h0]
      exact hA
  have haux : ∀ {a : Diagram Bool}, Generated (fun g => foamGen (Sum.inl g)) ofoamAux a →
      Agree a → ∀ i : End ⊕ End ⊕ End, Agree (properOp (foamAux i) a) := by
    intro a ha hA i
    obtain ⟨ka, xa, hxa, hA⟩ := hobj ha hA
    obtain ⟨inp, h0⟩ : ∃ inp : ∀ i : Fin [ka].length, wTFo.Obj ([ka].get i),
        inp ⟨0, Nat.zero_lt_one⟩ = xa :=
      ⟨fun i => Fin.cases (motive := fun i => wTFo.Obj ([ka].get i)) xa
        (fun l => l.elim0) i, rfl⟩
    have e1 := hZ (Sum.inr (Sum.inl i, ka)) inp (fun _ h => by cases h)
    have e2 := hZ' (Sum.inr (Sum.inl i, ka)) inp (fun _ h => by cases h)
    refine hclass (wTFo.op (Sum.inr (Sum.inl i, ka)) inp) ?_
      (e1.trans (Eq.trans ?_ e2.symm))
    · change FoamClass.aux (Sum.inl i) (inp ⟨0, Nat.zero_lt_one⟩).1 = _
      rw [h0, hxa]
      rfl
    · refine congrArg _ (funext fun j => ?_)
      refine Fin.cases ?_ (fun l => l.elim0) j
      change Z ka (inp ⟨0, Nat.zero_lt_one⟩) = Z' ka (inp ⟨0, Nat.zero_lt_one⟩)
      rw [h0]
      exact hA
  have hjuxt : ∀ {a b : Diagram Bool}, Generated (fun g => foamGen (Sum.inl g)) ofoamAux a →
      Generated (fun g => foamGen (Sum.inl g)) ofoamAux b → Agree a → Agree b →
        Agree (properJuxt a b) := by
    intro a b ha hb hA hB
    obtain ⟨ka, xa, hxa, hA⟩ := hobj ha hA
    obtain ⟨kb, xb, hxb, hB⟩ := hobj hb hB
    obtain ⟨inp, h0, h1⟩ : ∃ inp : ∀ i : Fin [ka, kb].length, wTFo.Obj ([ka, kb].get i),
        inp ⟨0, Nat.zero_lt_two⟩ = xa ∧ inp ⟨1, Nat.one_lt_two⟩ = xb :=
      ⟨fun i => Fin.cases (motive := fun i => wTFo.Obj ([ka, kb].get i)) xa
        (fun j => Fin.cases (motive := fun j => wTFo.Obj ([ka, kb].get j.succ)) xb
          (fun l => l.elim0) j) i, rfl, rfl⟩
    have e1 := hZ (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [ka, kb])) inp
      (fun _ h => by cases h)
    have e2 := hZ' (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [ka, kb])) inp
      (fun _ h => by cases h)
    refine hclass (wTFo.op (Sum.inl
      (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [ka, kb])) inp) ?_
      (e1.trans (Eq.trans ?_ e2.symm))
    · change FoamClass.rewire _
        (FoamClass.juxt (inp ⟨0, Nat.zero_lt_two⟩).1
          (FoamClass.juxt (inp ⟨1, Nat.one_lt_two⟩).1 (Quot.mk _ empty))) =
            Quot.mk _ (properJuxt a b)
      rw [h0, h1, hxa, hxb]
      change Quot.mk _ (properOp (rewire _) (properJuxt a (properJuxt b empty))) =
        Quot.mk _ (properJuxt a b)
      rw [properJuxt_empty, properJuxt_proper_right,
        properOp_of_valid (valid_properJuxt a b)
          (by rw [rewire_empty_wiring]; exact valid_properJuxt a b), rewire_empty_wiring]
    · refine congrArg _ (funext fun i => ?_)
      refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => l.elim0) j) i
      · change Z ka (inp ⟨0, Nat.zero_lt_two⟩) = Z' ka (inp ⟨0, Nat.zero_lt_two⟩)
        rw [h0]
        exact hA
      · change Z kb (inp ⟨1, Nat.one_lt_two⟩) = Z' kb (inp ⟨1, Nat.one_lt_two⟩)
        rw [h1]
        exact hB
  have hempty : Agree empty := by
    have e1 := hZ (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, []))
      (fun i => i.elim0) (fun _ h => by cases h)
    have e2 := hZ' (Sum.inl (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, []))
      (fun i => i.elim0) (fun _ h => by cases h)
    refine hclass (wTFo.op (Sum.inl
      (⟨[], [], WiringDiagram.ofList [] 0 (by decide)⟩, [])) (fun i => i.elim0)) ?_
      (e1.trans (Eq.trans (congrArg _ (funext fun i => i.elim0)) e2.symm))
    exact congrArg (Quot.mk _) (rewire_empty_wiring empty)
  have hG : ∀ g, Agree (foamGen (Sum.inl g)) := fun g => hclass (wTFo.gen g).2 rfl (hgen g)
  have hp : ∀ {e : Diagram Bool}, Generated (fun g => foamGen (Sum.inl g)) ofoamAux e →
      properOp (ofoamAux (Sum.inr ())) e = wenjugate e ∧
        Generated (fun g => foamGen (Sum.inl g)) ofoamAux (wenjugate e) := fun {e} he => by
    have h : properOp (ofoamAux (Sum.inr ())) e = wenjugate e :=
      properOp_of_valid (he.valid (by decide)) ((valid_wenjugate e).2 (he.valid (by decide)))
    exact ⟨h, h ▸ he.aux (Sum.inr ())⟩
  have key : Generated (fun g => foamGen (Sum.inl g)) ofoamAux d ∧
      Agree d ∧ Agree (wenjugate d) := by
    refine hd (fun d => Generated (fun g => foamGen (Sum.inl g)) ofoamAux d ∧
      Agree d ∧ Agree (wenjugate d)) ?_ ?_ ?_ ?_ ?_
    · intro g
      refine ⟨Generated.gen g, hG g, ?_⟩
      rcases g with s | ⟨t, a, b, c⟩ | u
      · exact hG (Sum.inl (!s))
      · obtain ⟨x, y, z, hr⟩ : ∃ x y z : Bool,
            ORel (properOp (rewire (reverseEnds x y z)) (vertexOf (!t) a b c))
              (wenjugate (vertexOf t a b c)) := by
          cases t
          · exact ⟨c, b, a, by cases a <;> cases b <;> cases c <;> decide⟩
          · exact ⟨a, b, c, by cases a <;> cases b <;> cases c <;> decide⟩
        have h := hwire (Generated.gen (Sum.inr (Sum.inl (!t, a, b, c))))
          (hG (Sum.inr (Sum.inl (!t, a, b, c)))) (reverseEnds x y z)
        intro α w hw
        exact h α w (hw.trans (Quot.sound (Cong.symm _ _ (Cong.of _ _ hr))))
      · exact hG (Sum.inr (Sum.inr u))
    · exact ⟨fun _ _ he _ _ _ => he, hempty, hempty⟩
    · rintro a b ⟨ha, hA, hA'⟩ ⟨hb, hB, hB'⟩
      refine ⟨ha.juxt hb, hjuxt ha hb hA hB, ?_⟩
      rw [wenjugate_properJuxt]
      exact hjuxt (hp ha).2 (hp hb).2 hA' hB'
    · rintro ins out D a ⟨ha, hA, hA'⟩
      refine ⟨ha.rewire D, hwire ha hA D, ?_⟩
      rw [wenjugate_properOp (fun d _ => wenjugate_rewire D d)]
      exact hwire (hp ha).2 hA' D
    · rintro (i | u) a ⟨ha, hA, hA'⟩
      · refine ⟨ha.aux (Sum.inl i), haux ha hA i, ?_⟩
        change Agree (wenjugate (properOp (foamAux i) a))
        rw [wenjugate_properOp (fun d hd => wenjugate_foamAux hd i)]
        exact haux (hp ha).2 hA' i
      · have hw : properOp (ofoamAux (Sum.inr u)) a = wenjugate a := (hp ha).1
        refine ⟨ha.aux (Sum.inr u), by rw [hw]; exact hA', ?_⟩
        rw [hw, WFoamB.wenjugate_wenjugate]
        exact hA
  exact key.2.1 α _ rfl

/-- Two homomorphic expansions of w-tangled foams with the same values on the generators
are equal. -/
theorem IsHomomorphicExpansion.ext (K : Type*) [Field K]
    (Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (hZ' : IsHomomorphicExpansion K Z')
    (hgen : ∀ g, Z _ (wTF.gen g).2 = Z' _ (wTF.gen g).2) : Z = Z' :=
  funext fun α => funext fun x => eq_of_isHom_of_gen K Z Z' hZ.2.1 hZ'.2.1 hgen α x

/-- Two homomorphic expansions of orientable w-tangled foams with the same values on the
generators are equal. -/
theorem IsHomomorphicExpansionOn.ext (K : Type*) [Field K] {P : Set oSkeletonSig.2.1}
    (Z Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (hZ' : IsHomomorphicExpansionOn K P Z')
    (hP : ∀ β : oSkeletonSig.Op, (∀ s, β ≠ Sum.inr (Sum.inr (), s)) → β ∈ P)
    (hgen : ∀ g, Z _ (wTFo.gen g).2 = Z' _ (wTFo.gen g).2) : Z = Z' :=
  funext fun α => funext fun x => eq_of_commute_of_gen_o K Z Z'
    (fun β a h => hZ.2 β a (hP β h)) (fun β a h => hZ'.2 β a (hP β h)) hgen α x

/-- The zero family is not a homomorphic expansion of w-tangled foams: it does not send the
constants to the constants. -/
theorem not_isHomomorphicExpansion_zero (K : Type*) [Field K] :
    ¬IsHomomorphicExpansion K (fun α _ => (0 : ∀ m, ArrowSpace K false α m)) :=
  fun h => ArrowFoamSanity.not_isHom_zero K h.2.1

/-- The zero family is not a homomorphic expansion of orientable w-tangled foams. -/
theorem not_isHomomorphicExpansionOn_zero (K : Type*) [Field K] (P : Set oSkeletonSig.2.1)
    (hP : ∀ D, (Sum.inl D : oSkeletonSig.Op) ∈ P) :
    ¬IsHomomorphicExpansionOn K P (fun α _ => (0 : ∀ m, ArrowSpace K true α m)) := by
  intro h
  have h1 := congrArg Subtype.val (congrFun (h.2 (Sum.inl (⟨[], [false, true],
    WiringDiagram.ofList [1, 0] 1 (by decide)⟩, [])) (fun i => i.elim0) (hP _)) 0)
  have h2 := congrFun (ArrowFoamSanity.wire_nil K true
    (WiringDiagram.ofList [1, 0] 1 (by decide) : WiringDiagram [] [false, true])
    (fun i => i.elim0)) 0
  rw [Pi.single_eq_same, ArrowFoamSanity.rewire_of _ _ _ _ (by decide)] at h2
  have h3 : (0 : ArrowSpace.Raw K true) = _ := h1.trans h2
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K true
  have h4 := congrArg φ h3
  rw [map_zero, (hφ _).1 (by decide) (by decide)] at h4
  exact zero_ne_one h4

/-- The zero family is not a homomorphic expansion of orientable w-tangled foams for all
operations either. -/
theorem not_isHomomorphicExpansionO_zero (K : Type*) [Field K] :
    ¬IsHomomorphicExpansionO K (fun α _ => (0 : ∀ m, ArrowSpace K true α m)) :=
  fun h => not_isHomomorphicExpansionOn_zero K Set.univ (fun _ => Set.mem_univ _)
    (IsHomomorphicExpansionO.toOn K Set.univ h)

/-! ### Group-like elements -/

/-- The part of the coproduct of a diagram without arrows with no arrow in the first factor
is the tensor square of the diagram. -/
theorem split_zero (K : Type*) [Field K] (o : Bool) (d : Diagram Unit)
    (h : d.chords.length = 0) :
    ArrowSpace.split K o 0 d =
      ArrowSpace.of K o (d.removeChords []) ⊗ₜ[K] ArrowSpace.of K o (d.removeChords []) := by
  unfold ArrowSpace.split
  rw [h, Finset.powersetCard_zero, Finset.sum_singleton]
  rfl

/-- The vertex without arrows lies on the skeleton of the vertex. -/
theorem isOnSkeleton_vertex (o : Bool) :
    ArrowSpace.IsOnSkeleton o (genKind o (Sum.inr (Sum.inl (true, true, false, false))))
      (vertex true) := by
  cases o <;> rfl

/-- The cap without arrows lies on the skeleton of the cap. -/
theorem isOnSkeleton_cap (o : Bool) :
    ArrowSpace.IsOnSkeleton o (genKind o (Sum.inr (Sum.inr ()))) cap := by
  cases o <;> rfl

/-- The wen without arrows lies on the skeleton of the wen. -/
theorem isOnSkeleton_wen : ArrowSpace.IsOnSkeleton false (wTF.gen (Sum.inr ())).1 wen :=
  rfl

/-- The vertex does not lie on the skeleton of the crossing, and the strand without wen does
not lie on the skeleton of the wen. -/
theorem not_isOnSkeleton :
    ¬ArrowSpace.IsOnSkeleton false (genKind false (Sum.inl true)) (vertex true) ∧
      ¬ArrowSpace.IsOnSkeleton false (wTF.gen (Sum.inr ())).1
        (Diagram.mk 2 [] 0 [(End.tangle 0, [], End.tangle 1)] [] []) :=
  ⟨fun h => (FoamSanity.vertex_ne_crossing (true, true, false, false) true).2.1
      (Subtype.ext h),
    fun h => FoamSanity.gen_wen_ne_strand.2 h.symm⟩

/-- A sequence whose only term is, in degree zero, the class of a valid diagram without arrows
that lies on the skeleton is group-like. -/
theorem isGroupLike_single (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (d : Diagram Unit) (hv : d.Valid) (h0 : d.chords = [])
    (hs : ArrowSpace.IsOnSkeleton o k d)
    (hk : ArrowSpace.of K o d ∈ ArrowSpace.part K o k 0) :
    ArrowSpace.IsGroupLike K o (single K o 0 d hk) := by
  have hl : d.chords.length = 0 := by rw [h0]; rfl
  have hr : d.removeChords [] = d := removeChords_nil_of_bare (hv.bare_iff.2 h0) h0
  refine ⟨⟨d, hv, h0, hs, single_same K o 0 d hk⟩, Pi.single 0 (Finsupp.single d 1),
    ?_, ?_, ?_⟩
  · intro m
    by_cases hm : m = 0
    · subst hm
      rw [Pi.single_eq_same, single_same]
      rfl
    · rw [Pi.single_eq_of_ne hm, single_ne K o 0 d hk hm, map_zero]
  · intro m d' hd'
    by_cases hm : m = 0
    · subst hm
      rw [Pi.single_eq_same] at hd'
      have h1 := Finsupp.support_single_subset hd'
      rw [Finset.mem_singleton] at h1
      rw [h1]
      exact hl
    · rw [Pi.single_eq_of_ne hm] at hd'
      simp at hd'
  · intro p q
    by_cases hpq : p + q = 0
    · obtain ⟨rfl, rfl⟩ : p = 0 ∧ q = 0 := by omega
      rw [Pi.single_eq_same, single_same,
        Finsupp.sum_single_index (h := fun d c => c • ArrowSpace.split K o 0 d) (zero_smul K _),
        one_smul, split_zero K o d hl, hr]
    · rw [Pi.single_eq_of_ne hpq, Finsupp.sum_zero_index]
      by_cases hp : p = 0
      · have hq : q ≠ 0 := by omega
        rw [single_ne K o 0 d hk hq, TensorProduct.tmul_zero]
      · rw [single_ne K o 0 d hk hp, TensorProduct.zero_tmul]

/-- The skeleton of the vertex, in degree zero, is group-like. -/
theorem isGroupLike_vertex (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsGroupLike K o (single K o 0 (vertex true) (of_vertex_mem K o)) :=
  isGroupLike_single K o _ (by decide) rfl (isOnSkeleton_vertex o) _

/-- The coproduct descends to the space of arrow diagrams: on a formal combination of diagrams
that is zero in the space of arrow diagrams, the part of the coproduct with `p` arrows in the
first factor vanishes in the tensor square of the space. The combinations on which every part
of the coproduct vanishes contain the relations and are stable under the operations. -/
theorem sum_split_eq_zero_of_mem_ideal (K : Type*) [Field K] (o : Bool) (p : ℕ)
    {x : Diagram Unit →₀ K} (hx : x ∈ ArrowSpace.ideal K o) :
    (x.sum fun d c => c • ArrowSpace.split K o p d) = 0 := by
  have h : ArrowSpace.ideal K o ≤ ⨅ p, LinearMap.ker (ArrowSpace.splitLin K o p) :=
    sInf_le ⟨fun r hr => by
      rw [SetLike.mem_coe, Submodule.mem_iInf]
      exact fun p => LinearMap.mem_ker.2 (ArrowSpace.splitLin_rel K o p hr),
      ArrowSpace.stable_iInf_ker_splitLin K o⟩
  have h1 : ArrowSpace.splitLin K o p x = 0 :=
    LinearMap.mem_ker.1 ((Submodule.mem_iInf _).1 (h hx) p)
  have h2 : ArrowSpace.splitLin K o p x = x.sum fun d c => c • ArrowSpace.split K o p d := by
    unfold ArrowSpace.splitLin
    rw [Finsupp.linearCombination_apply]
    refine Finsupp.sum_congr fun d hd => ?_
    rw [if_pos (ArrowFlow.mem_validSpan.1 (ArrowFlow.ideal_le_validSpan o hx) d hd)]
    rfl
  rw [← h2, h1]

/-- The part of the **coproduct** with `p` arrows in the first factor, on the space of arrow
diagrams: the class of a formal combination of diagrams is sent to the sum of the coproducts
of its diagrams. -/
noncomputable def coproduct (K : Type*) [Field K] (o : Bool) (p : ℕ) :
    ArrowSpace.Raw K o →ₗ[K] ArrowSpace.Raw K o ⊗[K] ArrowSpace.Raw K o :=
  (ArrowSpace.ideal K o).liftQ (Finsupp.linearCombination K (ArrowSpace.split K o p))
    fun x hx => by
      rw [LinearMap.mem_ker, Finsupp.linearCombination_apply]
      exact sum_split_eq_zero_of_mem_ideal K o p hx

/-- The coproduct of the class of a formal combination of diagrams is computed on the
combination, whichever combination represents the class. -/
theorem coproduct_mk (K : Type*) [Field K] (o : Bool) (p : ℕ) (x : Diagram Unit →₀ K) :
    coproduct K o p (ArrowSpace.mk K o x) = x.sum fun d c => c • ArrowSpace.split K o p d :=
  Finsupp.linearCombination_apply K x

/-- The coproduct of an arrow diagram: the sum, over the sets `S` of `p` of its arrows, of the
diagram with only the arrows of `S` kept, tensor the diagram with the arrows of `S` removed. -/
theorem coproduct_of (K : Type*) [Field K] (o : Bool) (p : ℕ) (d : Diagram Unit) :
    coproduct K o p (ArrowSpace.of K o d) = ArrowSpace.split K o p d := by
  unfold ArrowSpace.of
  rw [coproduct_mk,
    Finsupp.sum_single_index (h := fun d c => c • ArrowSpace.split K o p d) (zero_smul K _),
    one_smul]

/-- **Being group-like does not depend on representatives**: a sequence `x` is group-like
exactly when its term of degree zero is the empty arrow diagram on the skeleton and
`Δ x = x ⊗ x` for the coproduct `Δ` of the space of arrow diagrams, that is, the part of
`Δ x_(p+q)` with `p` arrows in the first factor is `x_p ⊗ x_q` for all `p` and `q`. -/
theorem isGroupLike_iff_coproduct (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (x : ∀ m, ArrowSpace K o k m) :
    ArrowSpace.IsGroupLike K o x ↔
      (∃ d : Diagram Unit, d.Valid ∧ d.chords = [] ∧ ArrowSpace.IsOnSkeleton o k d ∧
        (x 0).1 = ArrowSpace.of K o d) ∧
      ∀ p q, coproduct K o p (x (p + q)).1 = (x p).1 ⊗ₜ[K] (x q).1 := by
  constructor
  · rintro ⟨hu, y, hy, -, hc⟩
    refine ⟨hu, fun p q => ?_⟩
    rw [← hy (p + q), coproduct_mk]
    exact hc p q
  · rintro ⟨hu, hc⟩
    choose y hy hs using fun m => ArrowSpace.exists_mk_eq_of_mem_part (K := K) o k m (x m).2
    refine ⟨hu, y, hy, hs, fun p q => ?_⟩
    rw [← coproduct_mk, hy]
    exact hc p q

/-- The condition in the definition of a group-like sequence holds for every choice of
representatives of its terms, if it holds for one: for a group-like sequence `x` and any
formal combinations `y m` with the classes `x m`, the part of the coproduct of `y (p + q)`
with `p` arrows in the first factor is `x p ⊗ x q`. -/
theorem IsGroupLike.sum_split_eq (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (x : ∀ m, ArrowSpace K o k m) (hx : ArrowSpace.IsGroupLike K o x)
    (y : ℕ → Diagram Unit →₀ K) (hy : ∀ m, ArrowSpace.mk K o (y m) = (x m).1) (p q : ℕ) :
    ((y (p + q)).sum fun d c => c • ArrowSpace.split K o p d) = (x p).1 ⊗ₜ[K] (x q).1 := by
  rw [← coproduct_mk, hy]
  exact ((isGroupLike_iff_coproduct K o x).1 hx).2 p q

/-- The term of degree zero of a group-like element is not zero. -/
theorem IsGroupLike.apply_zero_ne_zero (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (x : ∀ m, ArrowSpace K o k m) (hx : ArrowSpace.IsGroupLike K o x) : x 0 ≠ 0 := by
  obtain ⟨⟨d, hv, h0, -, hd⟩, -⟩ := hx
  intro h
  have h1 := ArrowFoamSanity.smul_of_eq_zero K o d hv (hv.bare_iff.2 h0) 1 (by
    rw [one_smul, ← hd, h]
    rfl)
  exact one_ne_zero h1

/-- The zero sequence is not group-like, on any skeleton. -/
theorem not_isGroupLike_zero (k : skeletonSig.Kind) :
    ¬ArrowSpace.IsGroupLike ℚ false (0 : ∀ m, ArrowSpace ℚ false k m) :=
  fun h => IsGroupLike.apply_zero_ne_zero ℚ false _ h rfl

/-- The augmentation, the linear functional that is `1` on the classes of the valid diagrams
without arrows and `0` on the classes of the other diagrams, takes the value `1` on the term of
degree zero of a group-like element. -/
theorem IsGroupLike.augmentation_apply_zero (K : Type*) [Field K] (o : Bool)
    {k : (foamSig o).Kind} (x : ∀ m, ArrowSpace K o k m) (hx : ArrowSpace.IsGroupLike K o x)
    (φ : ArrowSpace.Raw K o →ₗ[K] K)
    (hφ : ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0)) :
    φ (x 0).1 = 1 := by
  obtain ⟨⟨d, hv, h0, -, hd⟩, -⟩ := hx
  rw [hd]
  exact (hφ d).1 hv (hv.bare_iff.2 h0)

/-- The augmentation of the term of degree zero of a group-like element is idempotent: the
coproduct of a diagram without arrows is its tensor square, and the augmentation of such a
diagram is `0` or `1`. -/
theorem IsGroupLike.augmentation_idem (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (x : ∀ m, ArrowSpace K o k m) (hx : ArrowSpace.IsGroupLike K o x)
    (φ : ArrowSpace.Raw K o →ₗ[K] K)
    (hφ : ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0)) :
    φ (x 0).1 * φ (x 0).1 = φ (x 0).1 := by
  obtain ⟨-, y, hy, hsupp, hsplit⟩ := hx
  have h00 : ((y 0).sum fun d c => c • ArrowSpace.split K o 0 d) = (x 0).1 ⊗ₜ[K] (x 0).1 :=
    hsplit 0 0
  have hΦ : ∀ a b : ArrowSpace.Raw K o,
      ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ) (a ⊗ₜ[K] b) =
        φ a * φ b := fun a b => by simp
  have hval : ∀ d : Diagram Unit, d.chords.length = 0 →
      φ (ArrowSpace.of K o (d.removeChords [])) * φ (ArrowSpace.of K o (d.removeChords [])) =
        φ (ArrowSpace.of K o d) := by
    intro d h0
    have he : ∀ e : Diagram Unit, ¬e.Bare → ∃ m ∈ e.marks, m ≠ Mark.wen := by
      intro e h
      by_contra hc
      exact h fun m hm => by
        by_contra hne
        exact hc ⟨m, hm, hne⟩
    by_cases hb : d.Bare
    · rw [removeChords_nil_of_bare hb (List.length_eq_zero_iff.1 h0)]
      by_cases hv : d.Valid
      · rw [(hφ d).1 hv hb, mul_one]
      · rw [(hφ d).2 (Or.inl hv), mul_zero]
    · have hb' : ¬(d.removeChords []).Bare := fun h => hb ((bare_removeChords_nil d).1 h)
      rw [(hφ _).2 (Or.inr (he _ hb')), (hφ d).2 (Or.inr (he _ hb)), mul_zero]
  have h1 := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ) h00
  rw [hΦ, map_finsuppSum] at h1
  have h2 : φ (x 0).1 = (y 0).sum fun d c => c • φ (ArrowSpace.of K o d) := by
    rw [← hy 0]
    conv_lhs => rw [← Finsupp.sum_single (y 0)]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [← map_smul, ← ArrowFoamSanity.mk_single, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [← h1, h2]
  refine Finsupp.sum_congr fun d hd => ?_
  rw [map_smul, split_zero K o d (hsupp 0 d hd), hΦ, hval d (hsupp 0 d hd)]

/-- Twice the skeleton of the vertex is not group-like: its coproduct is twice the tensor
square of the skeleton, and its tensor square is four times it. -/
theorem not_isGroupLike_two_smul (o : Bool) :
    ¬ArrowSpace.IsGroupLike ℚ o
      ((2 : ℚ) • single ℚ o 0 (vertex true) (of_vertex_mem ℚ o)) := by
  intro h
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation ℚ o
  have h1 := IsGroupLike.augmentation_idem ℚ o _ h φ hφ
  have e : (((2 : ℚ) • single ℚ o 0 (vertex true) (of_vertex_mem ℚ o)) 0).1 =
      (2 : ℚ) • ArrowSpace.of ℚ o (vertex true) :=
    congrArg (fun z => (2 : ℚ) • z) (single_same ℚ o 0 _ _)
  rw [e, map_smul, (hφ _).1 (by decide) (by decide)] at h1
  norm_num at h1

/-- The skeleton of the cap, in degree zero, is group-like. -/
theorem isGroupLike_cap (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsGroupLike K o (single K o 0 cap (of_cap_mem K o)) :=
  isGroupLike_single K o _ (by decide) rfl (isOnSkeleton_cap o) _

/-- The skeleton of the wen, in degree zero, is group-like. -/
theorem isGroupLike_wen (K : Type*) [Field K] :
    ArrowSpace.IsGroupLike K false (single K false 0 wen (of_wen_mem K)) :=
  isGroupLike_single K false _ (by decide) rfl isOnSkeleton_wen _

/-- Among the rational multiples of the skeleton of the vertex only the skeleton itself is
group-like. -/
theorem isGroupLike_smul_vertex_iff (o : Bool) (c : ℚ) :
    ArrowSpace.IsGroupLike ℚ o (c • single ℚ o 0 (vertex true) (of_vertex_mem ℚ o)) ↔
      c = 1 := by
  constructor
  · intro h
    obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation ℚ o
    have h1 := IsGroupLike.augmentation_apply_zero ℚ o _ h φ hφ
    have e : ((c • single ℚ o 0 (vertex true) (of_vertex_mem ℚ o)) 0).1 =
        c • ArrowSpace.of ℚ o (vertex true) :=
      congrArg (fun z => c • z) (single_same ℚ o 0 _ _)
    rwa [e, map_smul, (hφ _).1 (by decide) (by decide), smul_eq_mul, mul_one] at h1
  · rintro rfl
    rw [one_smul]
    exact isGroupLike_vertex ℚ o

/-- On the skeleton of the vertex of the w-tangled foams, a sequence whose term of degree zero
is `c` times the vertex without arrows and whose other terms are zero is group-like if and only
if `c = 1`. -/
theorem isGroupLike_iff_of_smul_vertex (c : ℚ)
    (x : ∀ m, ArrowSpace ℚ false
      (wTF.gen (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))).1 m)
    (h0 : (x 0).1 = c • ArrowSpace.of ℚ false (vertex true)) (h : ∀ m, m ≠ 0 → x m = 0) :
    ArrowSpace.IsGroupLike ℚ false x ↔ c = 1 := by
  have e : x = c • single ℚ false 0 (vertex true) (of_vertex_mem ℚ false) := by
    funext m
    by_cases hm : m = 0
    · subst hm
      exact Subtype.ext (h0.trans
        (congrArg (fun z => c • z) (single_same ℚ false 0 _ (of_vertex_mem ℚ false))).symm)
    · rw [h m hm]
      exact Subtype.ext ((smul_zero c).symm.trans
        (congrArg (fun z => c • z) (single_ne ℚ false 0 _ (of_vertex_mem ℚ false) hm)).symm)
  rw [e]
  exact isGroupLike_smul_vertex_iff false c

/-! ### The exponential of an arrow is group-like -/

/-- The diagram with `m` parallel arrows from the first to the second of two strands, the
tails and the heads in the same order: the arrow number `i` is the `i`-th on both strands. -/
def parallelArrows (m : ℕ) : Diagram Unit :=
  ArrowSanity.twoStrands ((List.range m).map Mark.over) ((List.range m).map Mark.under) m

/-- Two tangle ends are equal exactly when their numbers are. -/
theorem tangle_eq_tangle (i j : ℕ) : (End.tangle i = End.tangle j) = (i = j) := by
  simp [End.tangle, End]

/-- Renaming the ends renames a tangle end by the first map. -/
theorem map_tangle (f g h : ℕ → ℕ) (i : ℕ) : End.map f g h (End.tangle i) = End.tangle (f i) :=
  rfl

/-- Renaming the chords renames the chord of a tail. -/
theorem map_over (f : ℕ → ℕ) (c : ℕ) : Mark.map f (Mark.over c) = Mark.over (f c) :=
  rfl

/-- Renaming the chords renames the chord of a head. -/
theorem map_under (f : ℕ → ℕ) (c : ℕ) : Mark.map f (Mark.under c) = Mark.under (f c) :=
  rfl

/-- The wiring diagram that composes two tangles on two strands: the strands of the first
input are continued by the strands of the second. -/
def wireStack : WiringDiagram [[false, false, true, true], [false, false, true, true]]
    [false, false, true, true] :=
  WiringDiagram.ofList [4, 5, 10, 11, 0, 1, 8, 9, 6, 7, 2, 3] 0 (by decide)

/-- The wiring diagram without inputs that consists of two strands. -/
def wireStrands : WiringDiagram [] [false, false, true, true] :=
  WiringDiagram.ofList [2, 3, 0, 1] 0 (by decide)

/-- Stacking the single arrow on top of a diagram on two strands adds a tail at the end of
the first strand and a head at the end of the second, whatever the strands carry. -/
theorem rewire_wireStack_strands (w₀ w₁ : List Mark) (n : ℕ) :
    Diagram.rewire wireStack
        (Diagram.juxt (ArrowSanity.twoStrands w₀ w₁ n) (Diagram.juxt (crossing ()) Diagram.empty)) =
      ArrowSanity.twoStrands (w₀ ++ [Mark.over n]) (w₁ ++ [Mark.under n]) (n + 1) := by
  have hb : (Diagram.juxt (ArrowSanity.twoStrands w₀ w₁ n)
      (Diagram.juxt (crossing ()) Diagram.empty)).boundary =
      [[false, false, true, true], [false, false, true, true]].flatten := by
    simp [ArrowSanity.twoStrands, Diagram.boundary, Diagram.juxt, crossing, Diagram.empty,
      Diagram.mk, Diagram.ends, Diagram.isOut, Diagram.strandInto, Diagram.strands,
      Diagram.vertices, Diagram.caps, Diagram.loops, Diagram.chords, map_tangle,
      List.range_succ, tangle_eq_tangle]
  have hw : (Diagram.ofWiring wireStack : Diagram Unit) =
      Diagram.mk 12 [] 0 [(End.tangle 0, [], End.tangle 4), (End.tangle 1, [], End.tangle 5),
        (End.tangle 6, [], End.tangle 8), (End.tangle 7, [], End.tangle 9),
        (End.tangle 10, [], End.tangle 2), (End.tangle 11, [], End.tangle 3)] [] [] := by
    decide
  unfold Diagram.rewire
  rw [if_pos hb, hw]
  change Diagram.contractLast 4 8 _ = _
  simp only [Diagram.contractLast]
  simp [ArrowSanity.twoStrands, Diagram.contract, Diagram.fuse, Diagram.mapEnds,
    Diagram.setEnds, Diagram.setStrands, Diagram.mk, Diagram.isOut, Diagram.strandInto,
    Diagram.strandFrom, Diagram.juxt, crossing, Diagram.empty, Diagram.ends, Diagram.strands,
    Diagram.vertices, Diagram.caps, Diagram.loops, Diagram.chords, map_tangle, map_over,
    map_under, tangle_eq_tangle, Diagram.shiftDown, mark_map_id, List.replicate_succ']
  rfl

/-- The diagram with `m + 1` parallel arrows between two strands is the single arrow stacked
on top of the diagram with `m` parallel arrows: the diagrams with parallel arrows are the
powers of the arrow for the composition of tangles on two strands. -/
theorem rewire_wireStack_parallel (m : ℕ) :
    Diagram.rewire wireStack
        (Diagram.juxt (parallelArrows m) (Diagram.juxt (crossing ()) Diagram.empty)) =
      parallelArrows (m + 1) := by
  unfold parallelArrows
  rw [rewire_wireStack_strands, List.range_succ, List.map_append, List.map_append]
  rfl

/-- The diagram with one arrow is the single arrow, the generator of degree one. -/
theorem parallel_one : parallelArrows 1 = crossing () := by
  decide

/-- The tails followed by the heads of the first `m` arrows are the ends of these arrows. -/
theorem parallel_marks_perm (m : ℕ) :
    (((List.range m).map Mark.over) ++ ((List.range m).map Mark.under)).Perm
      ((List.range m).flatMap fun c => [Mark.over c, Mark.under c]) := by
  induction m with
  | zero => exact List.Perm.refl _
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.map_append, List.flatMap_append]
    have h1 : (List.map Mark.over (List.range m) ++ List.map Mark.over [m]) ++
        (List.map Mark.under (List.range m) ++ List.map Mark.under [m]) =
        List.map Mark.over (List.range m) ++
          (([Mark.over m] ++ List.map Mark.under (List.range m)) ++ [Mark.under m]) := by
      simp
    have h2 : (List.map Mark.over (List.range m) ++ List.map Mark.under (List.range m)) ++
        List.flatMap (fun c => [Mark.over c, Mark.under c]) [m] =
        List.map Mark.over (List.range m) ++
          ((List.map Mark.under (List.range m) ++ [Mark.over m]) ++ [Mark.under m]) := by
      simp
    rw [h1]
    refine List.Perm.trans ?_ (List.Perm.append_right _ ih)
    rw [h2]
    exact List.Perm.append_left _ (List.Perm.append_right _ List.perm_append_comm)

/-- The diagram with `m` parallel arrows between two strands is valid. -/
theorem valid_parallelArrows (m : ℕ) : (parallelArrows m).Valid := by
  have hf : ∀ f : ℕ → Mark, (∀ c, f c ≠ Mark.wen) → ∀ l : List ℕ,
      (l.map f).filter (fun x => decide (x ≠ Mark.wen)) = l.map f := by
    intro f hf l
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    simpa using hf c
  have h1 : (parallelArrows m).strandEnds =
      [End.tangle 0, End.tangle 2, End.tangle 1, End.tangle 3] := rfl
  have h2 : (parallelArrows m).skeletonEnds =
      [End.tangle 0, End.tangle 1, End.tangle 2, End.tangle 3] := rfl
  have h3 : (parallelArrows m).marks =
      (List.range m).map Mark.over ++ ((List.range m).map Mark.under ++ []) := rfl
  have hc : (parallelArrows m).chords.length = m := by
    simp [parallelArrows, ArrowSanity.twoStrands, Diagram.mk, Diagram.chords]
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    decide
  · rw [h3, hc, List.append_nil, List.filter_append, hf Mark.over (fun c => Sum.inl_ne_inr),
      hf Mark.under (fun c => Sum.inl_ne_inr)]
    exact parallel_marks_perm m

/-- The diagram with `m` parallel arrows between two strands is an arrow diagram with `m`
arrows on the skeleton of the crossing, in every circuit algebra presented with the positive
crossing among its generators: it is obtained from the two strands without arrows by stacking
the single arrow `m` times. -/
theorem parallel_mem_combOn (K : Type*) [Field K] {κ γ : Type}
    (M : Diagram Bool → Diagram Bool → Prop) (u : κ → Diagram Bool → Diagram Bool)
    (G : γ → Diagram Bool) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) (g₀ : γ)
    (hg₀ : G g₀ = crossing true) (m : ℕ) :
    Finsupp.single (parallelArrows m) (1 : K) ∈
      ArrowSpace.combOn K (fun g => (presentedGen M u G g).1) G
        (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
        (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a (presentedGen M u G g₀).1 m := by
  induction m with
  | zero =>
    have h := ArrowSpace.rewireLin_mem_combOn K (fun g => (presentedGen M u G g).1) G
      (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
      (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a ⟨_, _, wireStrands⟩ []
      (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    have hk : (presentedSig M u G).cod (Sum.inl (⟨_, _, wireStrands⟩, [])) =
        (presentedGen M u G g₀).1 := by
      apply Subtype.ext
      change Quot.mk _ (Diagram.rewire wireStrands Diagram.empty) = Quot.mk _ (G g₀)
      rw [hg₀]
      exact Quot.sound (Cong.symm _ _ (Cong.of _ _ (Or.inr ⟨by decide, by decide⟩)))
    rw [← hk]
    unfold ArrowSpace.rewireLin at h
    have h2 : (List.ofFn (fun i : Fin ([] : List (presentedSig M u G).Kind).length =>
        (i.elim0 : Diagram Unit →₀ K))).foldr (fun x z => ArrowSpace.juxtLin K x z)
          (Finsupp.single Diagram.empty 1) = Finsupp.single Diagram.empty (1 : K) := rfl
    rw [h2, Finsupp.linearCombination_single, one_smul, ArrowSpace.guard, if_pos (by decide),
      if_pos (by decide), ArrowFoamSanity.formalSum_singleton] at h
    exact h
  | succ m ih =>
    have h1 := ArrowSpace.gen_mem_combOn K (fun g => (presentedGen M u G g).1) G
      (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
      (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a g₀
    rw [hg₀] at h1
    have hk : (presentedSig M u G).cod (Sum.inl (⟨_, _, wireStack⟩,
        [(presentedGen M u G g₀).1, (presentedGen M u G g₀).1])) = (presentedGen M u G g₀).1 := by
      apply Subtype.ext
      change Quot.mk _ (Diagram.properOp (Diagram.rewire wireStack)
        (Diagram.properJuxt (G g₀) (Diagram.properJuxt (G g₀) Diagram.empty))) = Quot.mk _ (G g₀)
      rw [hg₀]
      have e : Diagram.properOp (Diagram.rewire wireStack) (Diagram.properJuxt (crossing true)
          (Diagram.properJuxt (crossing true) Diagram.empty)) =
          Diagram.rewire wireStack
            (Diagram.juxt (crossing true) (Diagram.juxt (crossing true) Diagram.empty)) := by
        decide
      rw [e]
      exact Quot.sound (Cong.trans _ _ (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩))
        (Cong.symm _ _ (Cong.of _ _ (Or.inr ⟨by decide, by decide⟩))))
    rw [← rewire_wireStack_parallel]
    exact wire_two_mem_combOn K _ _ _ _ _ wireStack _ _ m 1 _ _ ih h1 _ hk
      (valid_parallelArrows m) (by decide) (by
        change (Diagram.rewire wireStack (Diagram.juxt (parallelArrows m)
          (Diagram.juxt (crossing ()) Diagram.empty))).Valid
        rw [rewire_wireStack_parallel]
        exact valid_parallelArrows (m + 1))

/-- The class of the diagram with `m` parallel arrows between two strands is an element of
degree `m` of the space of arrow diagrams on the skeleton of the crossing, for w-tangled foams
and for orientable w-tangled foams. -/
theorem of_parallel_mem (K : Type*) [Field K] (o : Bool) (m : ℕ) :
    ArrowSpace.of K o (parallelArrows m) ∈ ArrowSpace.part K o (genKind o (Sum.inl true)) m := by
  cases o
  · exact Submodule.mem_map_of_mem (parallel_mem_combOn K WRel foamAux foamGen Sum.inl
      (Sum.inl (Sum.inl true)) rfl m)
  · exact Submodule.mem_map_of_mem (parallel_mem_combOn K ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) id (Sum.inl true) rfl m)

/-- Striking out the numbers below `m` that are listed in `cs` renumbers the others in
order. -/
theorem map_shiftDown_filter_range (cs : List ℕ) (m : ℕ) :
    ((List.range m).filter fun c => decide (c ∉ cs)).map
        (Diagram.shiftDown ((List.range m).filter fun c => decide (c ∈ cs))) =
      List.range ((List.range m).filter fun c => decide (c ∉ cs)).length := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have hlen : ((List.range m).filter fun c => decide (c ∉ cs)).length +
        ((List.range m).filter fun c => decide (c ∈ cs)).length = m := by
      have h := List.length_eq_length_filter_add (l := List.range m) fun c => decide (c ∉ cs)
      rw [List.length_range] at h
      simpa using h.symm
    have hlt : ∀ r ∈ (List.range m).filter fun c => decide (c ∈ cs), r < m := fun r hr =>
      List.mem_range.1 (List.mem_filter.1 hr).1
    rw [List.range_succ, List.filter_append, List.filter_append, List.map_append]
    have h1 : ((List.range m).filter fun c => decide (c ∉ cs)).map
        (Diagram.shiftDown (((List.range m).filter fun c => decide (c ∈ cs)) ++
          [m].filter fun c => decide (c ∈ cs))) =
        ((List.range m).filter fun c => decide (c ∉ cs)).map
          (Diagram.shiftDown ((List.range m).filter fun c => decide (c ∈ cs))) := by
      refine List.map_congr_left fun k hk => ?_
      have hkm : k < m := List.mem_range.1 (List.mem_filter.1 hk).1
      unfold Diagram.shiftDown
      rw [List.filter_append]
      have h0 : (([m].filter fun c => decide (c ∈ cs)).filter fun r => decide (r < k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro r hr
        have : r = m := List.mem_singleton.1 (List.mem_filter.1 hr).1
        simp only [decide_eq_true_eq]
        omega
      rw [h0, List.append_nil]
    rw [h1, ih]
    by_cases hm : m ∈ cs
    · simp [hm]
    · have h2 : (((List.range m).filter fun c => decide (c ∈ cs)).filter
          fun r => decide (r < m)) = (List.range m).filter fun c => decide (c ∈ cs) :=
        List.filter_eq_self.2 fun r hr => decide_eq_true (hlt r hr)
      simp only [hm, not_false_eq_true, decide_true, List.filter_cons_of_pos, List.filter_nil,
        decide_false, Bool.false_eq_true, List.filter_cons_of_neg,
        List.append_nil, List.map_cons, List.map_nil, List.length_append, List.length_cons,
        List.length_nil, List.range_succ]
      unfold Diagram.shiftDown
      rw [h2]
      congr 2
      omega

/-- Forgetting the arrows without ends in a diagram on two strands: the arrows whose tail and
head are both absent are struck out and the others are renumbered in order. -/
theorem compact_strands (w₀ w₁ : List Mark) (n : ℕ) :
    Diagram.compact (ArrowSanity.twoStrands w₀ w₁ n) =
      Diagram.mk 4 [] 0
        [(End.tangle 0, w₀.map (Mark.map (Diagram.shiftDown ((List.range
            (List.replicate n ()).length).filter fun c =>
              decide (Mark.over c ∉ w₀ ++ (w₁ ++ []) ∧ Mark.under c ∉ w₀ ++ (w₁ ++ []))))),
            End.tangle 2),
          (End.tangle 1, w₁.map (Mark.map (Diagram.shiftDown ((List.range
            (List.replicate n ()).length).filter fun c =>
              decide (Mark.over c ∉ w₀ ++ (w₁ ++ []) ∧ Mark.under c ∉ w₀ ++ (w₁ ++ []))))),
            End.tangle 3)] []
        (((List.replicate n ()).zipIdx.filter fun a => decide (a.2 ∉ (List.range
            (List.replicate n ()).length).filter fun c =>
              decide (Mark.over c ∉ w₀ ++ (w₁ ++ []) ∧ Mark.under c ∉ w₀ ++ (w₁ ++ [])))).map
          Prod.fst) :=
  rfl

/-- Removing arrows from the diagram with `m` parallel arrows between two strands leaves the
diagram with as many parallel arrows as remain. -/
theorem removeChords_parallel (cs : List ℕ) (m : ℕ) :
    Diagram.removeChords cs (parallelArrows m) =
      parallelArrows ((List.range m).filter fun c => decide (c ∉ cs)).length := by
  have hover : ((List.range m).map Mark.over).filter
      (fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) =
      ((List.range m).filter fun c => decide (c ∉ cs)).map Mark.over := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun i _ => ?_
    change decide (∀ c ∈ cs, some i ≠ some c) = decide (i ∉ cs)
    refine decide_eq_decide.2 ⟨fun h hi => h i hi rfl, fun h c hc he => h ?_⟩
    rwa [Option.some.inj he]
  have hunder : ((List.range m).map Mark.under).filter
      (fun x => decide (∀ c ∈ cs, x.chord ≠ some c)) =
      ((List.range m).filter fun c => decide (c ∉ cs)).map Mark.under := by
    rw [List.filter_map]
    congr 1
    refine List.filter_congr fun i _ => ?_
    change decide (∀ c ∈ cs, some i ≠ some c) = decide (i ∉ cs)
    refine decide_eq_decide.2 ⟨fun h hi => h i hi rfl, fun h c hc he => h ?_⟩
    rwa [Option.some.inj he]
  have h1 : Diagram.removeChords cs (parallelArrows m) =
      Diagram.compact (ArrowSanity.twoStrands
        (((List.range m).filter fun c => decide (c ∉ cs)).map Mark.over)
        (((List.range m).filter fun c => decide (c ∉ cs)).map Mark.under) m) := by
    rw [← hover, ← hunder]
    rfl
  have hU : ((List.range (List.replicate m ()).length).filter fun c =>
      decide (Mark.over c ∉ ((List.range m).filter fun c => decide (c ∉ cs)).map Mark.over ++
          (((List.range m).filter fun c => decide (c ∉ cs)).map Mark.under ++ []) ∧
        Mark.under c ∉ ((List.range m).filter fun c => decide (c ∉ cs)).map Mark.over ++
          (((List.range m).filter fun c => decide (c ∉ cs)).map Mark.under ++ []))) =
      (List.range m).filter fun c => decide (c ∈ cs) := by
    rw [List.length_replicate]
    refine List.filter_congr fun c hc => ?_
    have hcm := List.mem_range.1 hc
    have ho : ∀ a b : ℕ, Mark.over a = Mark.over b ↔ a = b := fun a b =>
      ⟨fun h => Sum.inl.inj (Sum.inl.inj h), fun h => h ▸ rfl⟩
    have hu : ∀ a b : ℕ, Mark.under a = Mark.under b ↔ a = b := fun a b =>
      ⟨fun h => Sum.inr.inj (Sum.inl.inj h), fun h => h ▸ rfl⟩
    have hou : ∀ a b : ℕ, Mark.over a ≠ Mark.under b := fun a b h => by
      have := Sum.inl.inj h
      cases this
    have huo : ∀ a b : ℕ, Mark.under a ≠ Mark.over b := fun a b h => hou b a h.symm
    simp [ho, hu, hou, huo, hcm]
  have hw : ∀ (f : ℕ → ℕ) (l : List ℕ),
      ((l.map Mark.over).map (Mark.map f) = (l.map f).map Mark.over) ∧
        ((l.map Mark.under).map (Mark.map f) = (l.map f).map Mark.under) := fun f l => by
    rw [List.map_map, List.map_map, List.map_map, List.map_map]
    exact ⟨rfl, rfl⟩
  have hc : ((List.replicate m ()).zipIdx.filter fun a =>
      decide (a.2 ∉ (List.range m).filter fun c => decide (c ∈ cs))).map Prod.fst =
      List.replicate ((List.range m).filter fun c => decide (c ∉ cs)).length () := by
    refine List.eq_replicate_iff.2 ⟨?_, fun _ _ => rfl⟩
    have h2 := List.filter_map (f := Prod.snd) (l := (List.replicate m ()).zipIdx)
      (p := fun i => decide (i ∉ (List.range m).filter fun c => decide (c ∈ cs)))
    rw [List.zipIdx_map_snd, List.length_replicate, ← List.range_eq_range'] at h2
    have h3 : ((List.range m).filter fun i =>
        decide (i ∉ (List.range m).filter fun c => decide (c ∈ cs))) =
        (List.range m).filter fun c => decide (c ∉ cs) := by
      refine List.filter_congr fun i hi => ?_
      simp [List.mem_range.1 hi]
    rw [h3] at h2
    rw [List.length_map, h2, List.length_map]
    rfl
  rw [h1, compact_strands, hU, (hw _ _).1, (hw _ _).2, map_shiftDown_filter_range, hc]
  rfl

/-- The number of the elements of a set of numbers below `m`, counted along the list of the
numbers below `m`. -/
theorem length_filter_range_mem (m : ℕ) (S : Finset ℕ) (hS : S ⊆ Finset.range m) :
    ((List.range m).filter fun c => decide (c ∈ S)).length = S.card := by
  have h : ((Finset.range m).filter fun c => c ∈ S).card =
      ((List.range m).filter fun c => decide (c ∈ S)).length := rfl
  rw [← h, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 hS]

/-- The coproduct of the diagram with `p + q` parallel arrows between two strands: its part
with `p` arrows in the first factor is the tensor product of the diagrams with `p` and with `q`
parallel arrows, once for every choice of the `p` arrows. For the single arrow `a` this gives
`Δ a = a ⊗ 1 + 1 ⊗ a`, and for two arrows the part `2 (a ⊗ a)` in bidegree `(1, 1)`. -/
theorem split_parallel (K : Type*) [Field K] (o : Bool) (p q : ℕ) :
    ArrowSpace.split K o p (parallelArrows (p + q)) =
      ((p + q).choose p : K) •
        (ArrowSpace.of K o (parallelArrows p) ⊗ₜ[K] ArrowSpace.of K o (parallelArrows q)) := by
  have hlen : (parallelArrows (p + q)).chords.length = p + q := List.length_replicate ..
  unfold ArrowSpace.split
  rw [hlen]
  have hterm : ∀ S ∈ (Finset.range (p + q)).powersetCard p,
      ArrowSpace.of K o (Diagram.removeChords ((List.range (p + q)).filter fun c => c ∉ S)
          (parallelArrows (p + q))) ⊗ₜ[K]
        ArrowSpace.of K o (Diagram.removeChords ((List.range (p + q)).filter fun c => c ∈ S)
          (parallelArrows (p + q))) =
      ArrowSpace.of K o (parallelArrows p) ⊗ₜ[K] ArrowSpace.of K o (parallelArrows q) := by
    intro S hS
    obtain ⟨hSr, hSc⟩ := Finset.mem_powersetCard.1 hS
    have hin := length_filter_range_mem (p + q) S hSr
    have hout : ((List.range (p + q)).filter fun c => decide (c ∉ S)).length = q := by
      have h := List.length_eq_length_filter_add (l := List.range (p + q))
        fun c => decide (c ∈ S)
      rw [List.length_range, hin, hSc] at h
      have h' : ((List.range (p + q)).filter fun c => !decide (c ∈ S)) =
          (List.range (p + q)).filter fun c => decide (c ∉ S) :=
        List.filter_congr fun c _ => by simp
      rw [h'] at h
      omega
    have h1 : ((List.range (p + q)).filter fun c =>
        decide (c ∉ (List.range (p + q)).filter fun c => decide (c ∉ S))) =
        (List.range (p + q)).filter fun c => decide (c ∈ S) :=
      List.filter_congr fun c hc => by simp [List.mem_range.1 hc]
    have h2 : ((List.range (p + q)).filter fun c =>
        decide (c ∉ (List.range (p + q)).filter fun c => decide (c ∈ S))) =
        (List.range (p + q)).filter fun c => decide (c ∉ S) :=
      List.filter_congr fun c hc => by simp [List.mem_range.1 hc]
    rw [removeChords_parallel, removeChords_parallel, h1, h2, hin, hout, hSc]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_range,
    Nat.cast_smul_eq_nsmul]

/-- The single arrow `a` between two strands is primitive, `Δ a = a ⊗ 1 + 1 ⊗ a`: the part
of its coproduct with the arrow in the first factor is the arrow tensor the two strands
without arrows, and the part with the arrow in the second factor is the two strands tensor
the arrow. -/
theorem split_arrow (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.split K o 1 (crossing ()) =
        ArrowSpace.of K o (crossing ()) ⊗ₜ[K] ArrowSpace.of K o (parallelArrows 0) ∧
      ArrowSpace.split K o 0 (crossing ()) =
        ArrowSpace.of K o (parallelArrows 0) ⊗ₜ[K] ArrowSpace.of K o (crossing ()) := by
  have h1 := split_parallel K o 1 0
  have h0 := split_parallel K o 0 1
  rw [Nat.choose_self, Nat.cast_one, one_smul] at h1
  rw [Nat.choose_zero_right, Nat.cast_one, one_smul] at h0
  exact ⟨h1, h0⟩

/-- The part in bidegree `(1, 1)` of the coproduct of two parallel arrows is twice the tensor
square of the single arrow: each of the two arrows can go to the first factor. -/
theorem split_two_arrows (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.split K o 1 (parallelArrows 2) =
      (2 : K) • (ArrowSpace.of K o (crossing ()) ⊗ₜ[K] ArrowSpace.of K o (crossing ())) := by
  have h := split_parallel K o 1 1
  rw [Nat.choose_succ_self_right] at h
  exact_mod_cast h

/-- The diagram with `m` parallel arrows between two strands lies on the skeleton of the
crossing. -/
theorem isOnSkeleton_parallelArrows (o : Bool) (m : ℕ) :
    ArrowSpace.IsOnSkeleton o (genKind o (Sum.inl true)) (parallelArrows m) := by
  have hf : ∀ f : ℕ → Mark, (∀ c, f c ≠ Mark.wen) →
      ((List.range m).map f).filter (fun x => decide (x = Mark.wen)) = [] := by
    intro f hf
    rw [List.filter_eq_nil_iff]
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    simpa using hf c
  have hs : ((parallelArrows m).skeleton : Diagram Bool) = (crossing true).skeleton := by
    change Diagram.mk 4 [] 0
        [(End.tangle 0, ((List.range m).map Mark.over).filter fun x => decide (x = Mark.wen),
            End.tangle 2),
          (End.tangle 1, ((List.range m).map Mark.under).filter fun x => decide (x = Mark.wen),
            End.tangle 3)] [] [] = _
    rw [hf _ (fun c h => by cases h), hf _ (fun c h => by cases h)]
    rfl
  cases o
  · change (Quot.mk _ (parallelArrows m).skeleton : Skeleton WRel foamAux) =
      Quot.mk _ (crossing true)
    rw [hs]
    exact Quot.sound (Cong.symm _ _ (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩)))
  · change (Quot.mk _ (parallelArrows m).skeleton : Skeleton ORel ofoamAux) =
      Quot.mk _ (crossing true)
    rw [hs]
    exact Quot.sound (Cong.symm _ _ (Cong.of _ _ (Or.inr ⟨by decide, rfl⟩)))

/-- The exponential of a multiple of an arrow is group-like: a sequence on the skeleton of the
crossing whose term of degree `m` is `t ^ m / m!` times the class of the diagram with `m`
parallel arrows between two strands, that is `e^(ta)` for the single arrow `a`, is group-like
for every scalar `t`. Its term of degree zero is the diagram of the two strands without
arrows. -/
theorem isGroupLike_exp_smul_arrow (K : Type*) [Field K] [CharZero K] (o : Bool) (t : K)
    (x : ∀ m, ArrowSpace K o (genKind o (Sum.inl true)) m)
    (hx : ∀ m, (x m).1 = (t ^ m / (m.factorial : K)) • ArrowSpace.of K o (parallelArrows m)) :
    ArrowSpace.IsGroupLike K o x := by
  refine ⟨⟨parallelArrows 0, by decide, rfl, isOnSkeleton_parallelArrows o 0, ?_⟩,
    fun m => Finsupp.single (parallelArrows m) (t ^ m / (m.factorial : K)),
    fun m => ?_, fun m d hd => ?_, fun p q => ?_⟩
  · rw [hx 0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_smul]
  · rw [hx m, ← ArrowFoamSanity.mk_single, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  · have h1 := Finsupp.support_single_subset hd
    rw [Finset.mem_singleton] at h1
    rw [h1]
    exact List.length_replicate ..
  · beta_reduce
    rw [Finsupp.sum_single_index (h := fun d c => c • ArrowSpace.split K o p d)
      (zero_smul K _), split_parallel, hx p, hx q, TensorProduct.smul_tmul_smul, smul_smul]
    congr 1
    have h := Nat.add_choose_mul_factorial_mul_factorial p q
    have hp : (p.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero p)
    have hq : (q.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero q)
    have hpq : ((p + q).factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
    have h' : (((p + q).choose p : ℕ) : K) * (p.factorial : K) * (q.factorial : K) =
        ((p + q).factorial : K) := by
      rw [← Nat.choose_symm_add] at h
      exact_mod_cast h
    have hC : (((p + q).choose p : ℕ) : K) ≠ 0 :=
      Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_right p q)).ne'
    rw [← h']
    field_simp
    exact pow_add t p q

/-- **The exponential of an arrow is group-like.** A sequence whose term of degree `m` is
the class of the diagram with `m` parallel arrows between two strands divided by `m!`, that
is `e^a = 1 + a + a²/2 + …` for the single arrow `a` (the value `R` of an expansion on the
crossing, Lemma 4.10), is group-like: the part of the coproduct of `a^(p+q)/(p+q)!` with `p`
arrows in the first factor is `a^p/p! ⊗ a^q/q!`. -/
theorem isGroupLike_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool)
    (x : ∀ m, ArrowSpace K o (genKind o (Sum.inl true)) m)
    (hx : ∀ m, (x m).1 = (m.factorial : K)⁻¹ • ArrowSpace.of K o (parallelArrows m)) :
    ArrowSpace.IsGroupLike K o x :=
  isGroupLike_exp_smul_arrow K o 1 x fun m => by rw [hx m, one_pow, one_div]

/-- The exponential of the single arrow exists on the skeleton of the crossing, for
w-tangled foams and for orientable w-tangled foams, and it is group-like: a group-like
element with arrows in every degree. -/
theorem exists_isGroupLike_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ∃ x : ∀ m, ArrowSpace K o (genKind o (Sum.inl true)) m,
      (∀ m, (x m).1 = (m.factorial : K)⁻¹ • ArrowSpace.of K o (parallelArrows m)) ∧
        ArrowSpace.IsGroupLike K o x :=
  ⟨fun m => ⟨(m.factorial : K)⁻¹ • ArrowSpace.of K o (parallelArrows m),
    Submodule.smul_mem _ _ (of_parallel_mem K o m)⟩, fun _ => rfl,
    isGroupLike_exp_arrow K o _ fun _ => rfl⟩

/-- **Wenjugation inverts the exponential of the arrow**, for orientable foams: in degree `m`
it multiplies the diagram with `m` parallel arrows by `(-1)ᵐ`, one sign for every arrow tail,
so that the wenjugate of `e^a` is `e^(-a)`. -/
theorem exists_wenjugate_exp_arrow (K : Type*) [Field K] [CharZero K] :
    ∃ x : ∀ m, ArrowSpace K true (genKind true (Sum.inl true)) m,
      (∀ m, (x m).1 = (m.factorial : K)⁻¹ • ArrowSpace.of K true (parallelArrows m)) ∧
        ∀ m, ((Aswo K).op (Sum.inr (Sum.inr (), genKind true (Sum.inl true))) (inputO K x) m).1 =
          ((-1) ^ m * (m.factorial : K)⁻¹) • ArrowSpace.of K true (parallelArrows m) := by
  obtain ⟨x, hx, -⟩ := exists_isGroupLike_exp_arrow K true
  refine ⟨x, hx, fun m => ?_⟩
  rw [Aswo_op_wenjugate_of K _ x m _ (parallelArrows m) (valid_parallelArrows m) (hx m)]
  change ((-1) ^ (List.replicate m ()).length * (m.factorial : K)⁻¹) • _ = _
  rw [List.length_replicate]
  rfl

/-! ### Group-like elements in positive degrees -/

open ArrowFlow Classical in
/-- **The weights of arrow diagrams are multiplicative on group-like elements, up to the
binomial coefficients.** Let `φ` be a weight of arrow diagrams: the linear functional on the
space of arrow diagrams that a pair of functions `θ` on the ends of the skeleton defines on
the diagrams of a class `C`. If `x` is group-like, then
`(p + q choose p) φ(x_(p+q)) = φ(x_p) φ(x_q)` for all `p` and `q`: the weight of a diagram is
the product of the weights of the two diagrams obtained by keeping the arrows of a set and by
removing them, and the part of the coproduct with `p` arrows in the first factor has one term
for every set of `p` arrows. The representative of `x` that the definition provides plays no
role: all its diagrams are valid, and the weights are those of the classes. -/
theorem IsGroupLike.choose_mul_weight (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (x : ∀ m, ArrowSpace K o k m) (hx : ArrowSpace.IsGroupLike K o x)
    (φ : ArrowSpace.Raw K o →ₗ[K] K) (θ : End → K × K) (C : Cls K)
    (hφ : ∀ d : Diagram Unit, φ (ArrowSpace.of K o d) = if cls K d = C then V θ d else 0)
    (p q : ℕ) :
    ((p + q).choose p : K) * φ (x (p + q)).1 = φ (x p).1 * φ (x q).1 := by
  obtain ⟨-, y, hy, hsupp, hsplit⟩ := hx
  have hpq : ((y (p + q)).sum fun d c => c • ArrowSpace.split K o p d) =
      (x p).1 ⊗ₜ[K] (x q).1 := hsplit p q
  have hΦ : ∀ a b : ArrowSpace.Raw K o,
      ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ) (a ⊗ₜ[K] b) =
        φ a * φ b := fun a b => by simp
  have hvalid : ∀ d ∈ (y (p + q)).support, d.Valid :=
    valid_of_mk_mem_part o k (p + q) (by rw [hy]; exact (x (p + q)).2)
  have hval : ∀ d ∈ (y (p + q)).support,
      ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ)
          (ArrowSpace.split K o p d) =
        ((p + q).choose p : K) * φ (ArrowSpace.of K o d) := by
    intro d hd
    have hdv := hvalid d hd
    have hlen := hsupp (p + q) d hd
    unfold ArrowSpace.split
    rw [map_sum]
    have hterm : ∀ S ∈ (Finset.range d.chords.length).powersetCard p,
        ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ)
          (ArrowSpace.of K o (d.removeChords ((List.range d.chords.length).filter
              fun c => c ∉ S)) ⊗ₜ[K]
            ArrowSpace.of K o (d.removeChords ((List.range d.chords.length).filter
              fun c => c ∈ S))) = φ (ArrowSpace.of K o d) := by
      intro S _
      rw [hΦ, hφ, hφ, hφ, cls_removeChords, cls_removeChords]
      by_cases hc : cls K d = C
      · rw [if_pos hc, if_pos hc, if_pos hc]
        exact V_removeChords_mul θ hdv _ _ fun c hc => by
          simp [List.mem_filter, List.mem_range, hc]
      · rw [if_neg hc, if_neg hc, if_neg hc, mul_zero]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
      Finset.card_range, hlen, nsmul_eq_mul]
  have h1 := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map φ φ) hpq
  rw [hΦ, map_finsuppSum] at h1
  have h2 : φ (x (p + q)).1 = (y (p + q)).sum fun d c => c • φ (ArrowSpace.of K o d) := by
    rw [← hy (p + q)]
    conv_lhs => rw [← Finsupp.sum_single (y (p + q))]
    rw [map_finsuppSum, map_finsuppSum]
    refine Finsupp.sum_congr fun d _ => ?_
    rw [← map_smul, ← ArrowFoamSanity.mk_single, ← map_smul, Finsupp.smul_single, smul_eq_mul,
      mul_one]
  rw [← h1, h2, Finsupp.mul_sum]
  refine Finsupp.sum_congr fun d hd => ?_
  rw [map_smul, hval d hd, smul_eq_mul, smul_eq_mul, mul_left_comm]

open ArrowFlow in
/-- The diagrams with parallel arrows between two strands are of one class, and their weight
for the pair of constant functions `1` is `1`. -/
theorem weight_parallelArrows (K : Type*) [Field K] (m : ℕ) :
    cls K (parallelArrows m) = cls K (parallelArrows 0) ∧
      V (fun _ => ((1 : K), (1 : K))) (parallelArrows m) = 1 := by
  constructor
  · have h := cls_removeChords (K := K) (List.range m) (parallelArrows m)
    rw [removeChords_parallel] at h
    have h0 : ((List.range m).filter fun c => decide (c ∉ List.range m)).length = 0 := by
      rw [List.length_eq_zero_iff, List.filter_eq_nil_iff]
      intro c hc
      simpa using hc
    rw [h0] at h
    exact h.symm
  · refine V_const_one (valid_parallelArrows m) rfl rfl rfl fun s hs => ?_
    have hs' : s ∈ [(End.tangle 0, (List.range m).map Mark.over, End.tangle 2),
        (End.tangle 1, (List.range m).map Mark.under, End.tangle 3)] := hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
    refine List.count_eq_zero.2 fun hmem => ?_
    rcases hs' with rfl | rfl
    · obtain ⟨c, -, hc⟩ := List.mem_map.1 hmem
      exact absurd hc Sum.inl_ne_inr
    · obtain ⟨c, -, hc⟩ := List.mem_map.1 hmem
      exact absurd hc Sum.inl_ne_inr

/-- The coefficients of a group-like element made of parallel arrows: if the term of degree
`m` of a group-like element is `c_m` times the class of the diagram with `m` parallel arrows
between two strands, then `(p + q choose p) c_(p+q) = c_p c_q` for all `p` and `q`, over a
field in which `2` is not zero. -/
theorem IsGroupLike.choose_mul_coeff (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    {k : (foamSig o).Kind} (x : ∀ m, ArrowSpace K o k m) (hx : ArrowSpace.IsGroupLike K o x)
    (c : ℕ → K) (hc : ∀ m, (x m).1 = c m • ArrowSpace.of K o (parallelArrows m)) (p q : ℕ) :
    ((p + q).choose p : K) * c (p + q) = c p * c q := by
  obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight h2 o (fun _ => ((1 : K), (1 : K)))
    (ArrowFlow.cls K (parallelArrows 0))
  have hφm : ∀ m, φ (ArrowSpace.of K o (parallelArrows m)) = 1 := fun m => by
    rw [hφ, if_pos (weight_parallelArrows K m).1, (weight_parallelArrows K m).2]
  have h := IsGroupLike.choose_mul_weight K o x hx φ _ _ hφ p q
  rw [hc, hc, hc, map_smul, map_smul, map_smul, hφm, hφm, hφm] at h
  simpa using h

/-- **Among the sequences of multiples of parallel arrows the group-like ones are the
exponentials.** A sequence on the skeleton of the crossing whose term of degree `m` is `c_m`
times the class of the diagram with `m` parallel arrows between two strands, the `m`-th power
of the single arrow `a`, is group-like if and only if `c_0 = 1` and `c_m = c_1 ^ m / m!` for
all `m`, that is if and only if it is `e^(ta)` for a scalar `t`. The condition constrains every
degree: the coproduct of the term of degree `p + q` is compared with the tensor product of the
terms of degrees `p` and `q`. -/
theorem isGroupLike_smul_parallel_iff (K : Type*) [Field K] [CharZero K] (o : Bool)
    (x : ∀ m, ArrowSpace K o (genKind o (Sum.inl true)) m) (c : ℕ → K)
    (hc : ∀ m, (x m).1 = c m • ArrowSpace.of K o (parallelArrows m)) :
    ArrowSpace.IsGroupLike K o x ↔ c 0 = 1 ∧ ∀ m, c m = c 1 ^ m / (m.factorial : K) := by
  constructor
  · intro hx
    have hmul := IsGroupLike.choose_mul_coeff K two_ne_zero o x hx c hc
    have h0 : c 0 = 1 := by
      have h00 := hmul 0 0
      rw [Nat.choose_self, Nat.cast_one, one_mul] at h00
      rcases mul_left_eq_self₀.1 h00.symm with h | h
      · exact h
      · exfalso
        refine IsGroupLike.apply_zero_ne_zero K o x hx (Subtype.ext ?_)
        rw [hc 0, h, zero_smul]
        rfl
    refine ⟨h0, fun m => ?_⟩
    induction m with
    | zero => rw [h0, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    | succ m ih =>
      have h1 := hmul m 1
      rw [Nat.choose_succ_self_right, ih] at h1
      have hm : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.succ_ne_zero m)
      have hf : (m.factorial : K) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero m)
      rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
      field_simp
      field_simp at h1
      linear_combination h1
  · rintro ⟨-, hm⟩
    exact isGroupLike_exp_smul_arrow K o (c 1) x fun m => by rw [hc m, hm m]

/-- **A sequence that stops after the arrow is not group-like.** A sequence whose term of
degree one is the single arrow `a` between two strands and whose term of degree two is zero is
not group-like, over a field in which `2` is not zero: the part of the coproduct of the term of
degree two with one arrow in each factor would be `a ⊗ a`, which is not zero. So the sequence
`1 + a`, the two strands followed by the arrow, is not group-like, while `e^a` is. -/
theorem not_isGroupLike_of_arrow_of_zero (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    {k : (foamSig o).Kind} (x : ∀ m, ArrowSpace K o k m)
    (h1 : (x 1).1 = ArrowSpace.of K o (crossing ())) (h0 : (x 2).1 = 0) :
    ¬ArrowSpace.IsGroupLike K o x := by
  intro hx
  obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight h2 o (fun _ => ((1 : K), (1 : K)))
    (ArrowFlow.cls K (parallelArrows 0))
  have h := IsGroupLike.choose_mul_weight K o x hx φ _ _ hφ 1 1
  rw [h0, h1, map_zero, mul_zero, ← parallel_one, hφ, if_pos (weight_parallelArrows K 1).1,
    (weight_parallelArrows K 1).2, mul_one] at h
  exact zero_ne_one h

/-- The sequence `1 + a` exists on the skeleton of the crossing, for w-tangled foams and for
orientable w-tangled foams: the two strands without arrows in degree zero, the single arrow
in degree one and zero in the other degrees. It is not group-like. -/
theorem exists_not_isGroupLike_one_add_arrow (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (o : Bool) :
    ∃ x : ∀ m, ArrowSpace K o (genKind o (Sum.inl true)) m,
      (x 0).1 = ArrowSpace.of K o (parallelArrows 0) ∧
        (x 1).1 = ArrowSpace.of K o (crossing ()) ∧ (∀ m, 2 ≤ m → x m = 0) ∧
          ¬ArrowSpace.IsGroupLike K o x := by
  refine ⟨fun m => if h : m < 2 then ⟨ArrowSpace.of K o (parallelArrows m), of_parallel_mem K o m⟩
    else 0, ?_, ?_, fun m hm => ?_, ?_⟩
  · rfl
  · change ArrowSpace.of K o (parallelArrows 1) = _
    rw [parallel_one]
  · exact dif_neg (by omega)
  · refine not_isGroupLike_of_arrow_of_zero K h2 o _ ?_ rfl
    change ArrowSpace.of K o (parallelArrows 1) = _
    rw [parallel_one]

/-- For the w-tangled foams, with the diagrams written out: there is a sequence on the skeleton
of the crossing whose term of degree zero is the diagram of the two strands without arrows, the
empty arrow diagram on this skeleton, and whose term of degree one is the single arrow, that is
not group-like. -/
theorem exists_not_isGroupLike_of_twoStrands :
    ∃ x : ∀ m, ArrowSpace ℚ false (wTF.gen (Sum.inl (Sum.inl true))).1 m,
      (x 0).1 = ArrowSpace.of ℚ false (Diagram.mk 4 [] 0
        [(End.tangle 0, [], End.tangle 2), (End.tangle 1, [], End.tangle 3)] [] []) ∧
        (x 1).1 = ArrowSpace.of ℚ false (crossing ()) ∧
          ¬ArrowSpace.IsGroupLike ℚ false x := by
  obtain ⟨x, h0, h1, -, hx⟩ := exists_not_isGroupLike_one_add_arrow ℚ two_ne_zero false
  exact ⟨x, h0, h1, hx⟩

/-! ### Arrow diagrams on strands placed on a skeleton -/

/-- The unit of the completed algebra of arrow diagrams on strands, placed on a skeleton on
which the diagram without arrows gives the skeleton itself, is the class of the skeleton in
degree zero. -/
theorem isPlaced_one (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) (hs : StrandDiagram.place s e 1 = s) {k : (foamSig o).Kind}
    (hk : ArrowSpace.of K o s ∈ ArrowSpace.part K o k 0) :
    ArrowSpace.IsPlaced K o s e 1 (single K o 0 s hk) := by
  intro m
  cases m with
  | zero =>
    refine ⟨1, ?_, ?_⟩
    · rw [map_one, GradedCompletion.component_zero_one]
    · rw [single_same, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.mapDomain_single, hs]
      rfl
  | succ m =>
    refine ⟨0, ?_, ?_⟩
    · rw [map_zero, GradedCompletion.component_one, if_neg (Nat.succ_ne_zero m)]
    · rw [single_ne K o 0 s hk (Nat.succ_ne_zero m)]
      simp

/-- A functional with the values of the augmentation on the classes of diagrams is induced by
the augmentation of formal combinations. -/
theorem augmentation_mk (K : Type*) [Field K] (o : Bool) (φ : ArrowSpace.Raw K o →ₗ[K] K)
    (hφ : ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0))
    (z : Diagram Unit →₀ K) : φ (ArrowSpace.mk K o z) = ArrowSpace.augmentation K z := by
  induction z using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, map_add, hf, hg]
  | single d c =>
    have h : ArrowSpace.mk K o (Finsupp.single d c) = c • ArrowSpace.of K o d := by
      rw [← ArrowFoamSanity.mk_single, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h, map_smul, ArrowSpace.augmentation_single]
    by_cases hb : d.Valid ∧ d.Bare
    · rw [(hφ d).1 hb.1 hb.2, if_pos hb, smul_eq_mul, mul_one]
    · rw [if_neg hb, (hφ d).2, smul_zero]
      by_contra hc
      rw [not_or, not_not] at hc
      exact hb ⟨hc.1, fun m hm => by
        by_contra hne
        exact hc.2 ⟨m, hm, hne⟩⟩

/-- When an element of the completed algebra with constant term `1` is placed on a skeleton
without arrows, the augmentation of the term of degree zero is `1`. -/
theorem IsPlaced.augmentation (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) (hv : s.Valid) (hs : ∀ m ∈ s.marks, m = Mark.wen)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i)
    (X : GradedCompletion (ArrowAlgebra.degreePart K n)) {k : (foamSig o).Kind}
    (y : ∀ m, ArrowSpace K o k m) (h : ArrowSpace.IsPlaced K o s e X y)
    (hX : GradedCompletion.component (ArrowAlgebra.degreePart K n) 0 X = 1)
    (φ : ArrowSpace.Raw K o →ₗ[K] K)
    (hφ : ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0)) :
    φ (y 0).1 = 1 := by
  obtain ⟨x, hx1, hx2⟩ := h 0
  rw [hX] at hx1
  have h1 := ArrowAlgebra.augmentation_eq_of_mk_eq K n (hx1.trans (map_one _).symm)
  rw [map_one] at h1
  rw [← hx2, augmentation_mk K o φ hφ, ArrowSpace.augmentation_mapDomain_place K s e hv hs he,
    h1]

/-- A diagram on strands with `d` arrows, as an element of degree `d` of the completed
algebra, placed on a skeleton: the class of the placed diagram, in degree `d`. -/
theorem isPlaced_homogeneous (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) (D : StrandDiagram n) (d : ℕ) (hd : D.degree = d)
    {k : (foamSig o).Kind}
    (hk : ArrowSpace.of K o (StrandDiagram.place s e D) ∈ ArrowSpace.part K o k d) :
    ArrowSpace.IsPlaced K o s e
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K n) d
        (ArrowAlgebra.homogeneous K d D))
      (single K o d (StrandDiagram.place s e D) hk) := by
  intro m
  by_cases hm : m = d
  · subst hm
    refine ⟨MonoidAlgebra.single D 1, ?_, ?_⟩
    · rw [GradedCompletion.component_ofHomogeneous_self]
      unfold ArrowAlgebra.homogeneous
      rw [dif_pos hd]
      rfl
    · rw [single_same, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
      rfl
  · refine ⟨0, ?_, ?_⟩
    · rw [map_zero, GradedCompletion.component_ofHomogeneous, if_neg hm]
    · rw [single_ne K o d _ hk hm]
      simp

/-- Placing only sees the classes of the terms of a sequence, not the skeleton on which the
sequence is given. -/
theorem isPlaced_congr (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) (X : GradedCompletion (ArrowAlgebra.degreePart K n))
    {k k' : (foamSig o).Kind} (y : ∀ m, ArrowSpace K o k m) (y' : ∀ m, ArrowSpace K o k' m)
    (h : ∀ m, (y' m).1 = (y m).1) (hy : ArrowSpace.IsPlaced K o s e X y) :
    ArrowSpace.IsPlaced K o s e X y' := by
  intro m
  obtain ⟨x, hx1, hx2⟩ := hy m
  exact ⟨x, hx1, hx2.trans (h m).symm⟩

/-- Placing on a valid skeleton without arrows does not depend on the representatives: the
element of the completed algebra of arrow diagrams on strands determines the sequence of
classes of placed diagrams. -/
theorem IsPlaced.unique (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) (hv : s.Valid) (hs : ∀ m ∈ s.marks, m = Mark.wen)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i)
    (X : GradedCompletion (ArrowAlgebra.degreePart K n)) {k : (foamSig o).Kind}
    (y y' : ∀ m, ArrowSpace K o k m)
    (h : ArrowSpace.IsPlaced K o s e X y) (h' : ArrowSpace.IsPlaced K o s e X y') : y = y' := by
  funext m
  obtain ⟨x, hx1, hx2⟩ := h m
  obtain ⟨x', hx1', hx2'⟩ := h' m
  have h1 := StrandDiagram.placeLin_sub_mem_span K o s e hv hs he (hx1.trans hx1'.symm)
  have h2 : Submodule.span K (ArrowRel K o) ≤ ArrowSpace.ideal K o :=
    Submodule.span_le.2 (ArrowSpace.subset_ideal K o)
  apply Subtype.ext
  rw [← hx2, ← hx2']
  exact (Submodule.Quotient.eq _).2 (h2 h1)

/-- Every element of the completed algebra of arrow diagrams on strands can be placed on a
skeleton `k`, as soon as the diagrams on strands, placed, are arrow diagrams on `k`. -/
theorem exists_isPlaced (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) {k : (foamSig o).Kind}
    (hk : ∀ D : StrandDiagram n,
      ArrowSpace.of K o (StrandDiagram.place s e D) ∈ ArrowSpace.part K o k D.degree)
    (X : GradedCompletion (ArrowAlgebra.degreePart K n)) :
    ∃ y : ∀ m, ArrowSpace K o k m, ArrowSpace.IsPlaced K o s e X y := by
  have hrep : ∀ m, ∀ a ∈ ArrowAlgebra.degreePart K n m,
      ∃ x : MonoidAlgebra K (StrandDiagram n), ArrowAlgebra.mk K n x = a ∧
        ArrowSpace.mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff) ∈
          ArrowSpace.part K o k m := by
    intro m a ha
    unfold ArrowAlgebra.degreePart at ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨D, hD, rfl⟩ := ha
      refine ⟨MonoidAlgebra.single D 1, rfl, ?_⟩
      rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, ← hD]
      exact hk D
    | zero => exact ⟨0, map_zero _, by simp⟩
    | add a b _ _ iha ihb =>
      obtain ⟨x, hx, hx'⟩ := iha
      obtain ⟨z, hz, hz'⟩ := ihb
      refine ⟨x + z, by rw [map_add, hx, hz], ?_⟩
      rw [MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add]
      exact Submodule.add_mem _ hx' hz'
    | smul c a _ iha =>
      obtain ⟨x, hx, hx'⟩ := iha
      refine ⟨c • x, by rw [map_smul, hx], ?_⟩
      rw [MonoidAlgebra.coeff_smul, Finsupp.mapDomain_smul, map_smul]
      exact Submodule.smul_mem _ c hx'
  choose x hx hx' using fun m => hrep m _ (GradedCompletion.component_mem m X)
  exact ⟨fun m => ⟨_, hx' m⟩, fun m => ⟨x m, hx m, rfl⟩⟩

/-! ### Families of maps with a given value on one skeleton -/

open Classical in
/-- The family of maps with the value `y` on every foam of the skeleton `k` and the zero
sequence on the foams of every other skeleton. -/
noncomputable def valued (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (y : ∀ m, ArrowSpace K o k m) :
    ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m :=
  fun α _ => if h : k = α then h ▸ y else 0

/-- The terms of the value of the family `valued K o y` on a foam of the skeleton of `y` are
those of `y`. -/
theorem valued_apply (K : Type*) [Field K] (o : Bool) {k : (foamSig o).Kind}
    (y : ∀ m, ArrowSpace K o k m) {α : (foamSig o).Kind} (h : k = α) (x : (foam o).Obj α)
    (m : ℕ) : (valued K o y α x m).1 = (y m).1 := by
  subst h
  unfold valued
  rw [dif_pos rfl]

/-- The skeleton of the positive vertex, as a generator of either kind of foams. -/
theorem vertexGen_fst (o : Bool) :
    genKind o (Sum.inr (Sum.inl (true, true, false, false))) = (vertexGen o).1 := by
  cases o <;> rfl

/-- The skeleton of the cap, as a generator of either kind of foams. -/
theorem capGen_fst (o : Bool) : genKind o (Sum.inr (Sum.inr ())) = (capGen o).1 := by
  cases o <;> rfl

/-! ### The values of a family of maps on the vertex and the wen -/

/-- A family of maps that sends the vertex to its skeleton without arrows has the value `1`
of `𝒜ˢʷ(↑₂)` on the vertex. -/
theorem isVertexValue_one (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsVertexValue K o (valued K o (single K o 0 (vertex true) (of_vertex_mem K o)))
      1 :=
  isPlaced_congr K o (vertex true) _ 1 _ _ (fun m => valued_apply K o _ (vertexGen_fst o) _ m)
    (isPlaced_one K o (vertex true) _ (by decide) _)

/-- A family of maps that sends the wen to its skeleton without arrows has the value `1` of
`𝒜ˢʷ(↑₁)` on the wen. -/
theorem isWenValue_one (K : Type*) [Field K] :
    ArrowSpace.IsWenValue K (valued K false (single K false 0 wen (of_wen_mem K))) 1 :=
  isPlaced_congr K false wen _ 1 _ _ (fun m => valued_apply K false _ rfl _ m)
    (isPlaced_one K false wen _ (by decide) _)

/-- The family of zero maps does not have the value `1` on the vertex. -/
theorem not_isVertexValue_one_zero (K : Type*) [Field K] (o : Bool) :
    ¬ArrowSpace.IsVertexValue K o
      (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K o
  have h1 := IsPlaced.augmentation K o (vertex true) _ (by decide) (by decide) (by decide) 1 _ h
    GradedCompletion.component_zero_one φ hφ
  rw [show ((0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (vertexGen o).1 (vertexGen o).2 0).1 = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-- The family of zero maps does not have the value `1` on the wen. -/
theorem not_isWenValue_one_zero (K : Type*) [Field K] :
    ¬ArrowSpace.IsWenValue K
      (0 : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) 1 := by
  intro h
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K false
  have h1 := IsPlaced.augmentation K false wen _ (by decide) (by decide) (by decide) 1 _ h
    GradedCompletion.component_zero_one φ hφ
  rw [show ((0 : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (wTF.gen (Sum.inr ())).1 (wTF.gen (Sum.inr ())).2 0).1 = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-- A family of maps that sends the vertex to the arrow from the outer edge to the inner
edge has, on the vertex, the value that is the arrow from the first strand to the second:
the first strand is the outer edge, and the tail of the arrow lies on it. -/
theorem isVertexValue_arrow (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsVertexValue K o
      (valued K o (single K o 1
        (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
          (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()])
        (of_vertexArrow_mem K o)))
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1))) := by
  have hp : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 0 1) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
        (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] := by
    decide
  have h := isPlaced_homogeneous K o (vertex true) ![End.tangle 0, End.tangle 1]
    (StrandDiagram.arrow 0 1) 1 (by decide) (hp ▸ of_vertexArrow_mem K o)
  rw [single_congr K o 1 hp _ (of_vertexArrow_mem K o)] at h
  exact isPlaced_congr K o (vertex true) _ _ _ _
    (fun m => valued_apply K o _ (vertexGen_fst o) _ m) h

/-- The short arrow on one strand, placed on the wen, stands after the wen: a family of maps
that sends the wen to the wen followed by the short arrow has the short arrow as its value on
the wen. -/
theorem isWenValue_arrow (K : Type*) [Field K] :
    ArrowSpace.IsWenValue K
      (valued K false (single K false 1
        (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0],
          End.tangle 1)] [] [()])
        (of_wenArrow_mem K)))
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 1) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0))) := by
  have hp : StrandDiagram.place wen ![End.tangle 0] (StrandDiagram.arrow 0 0) =
      Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0], End.tangle 1)] []
        [()] := by
    decide
  have h := isPlaced_homogeneous K false wen ![End.tangle 0] (StrandDiagram.arrow 0 0) 1
    (by decide) (hp ▸ of_wenArrow_mem K)
  rw [single_congr K false 1 hp _ (of_wenArrow_mem K)] at h
  exact isPlaced_congr K false wen _ _ _ _ (fun m => valued_apply K false _ rfl _ m) h

/-- The short arrow before the wen is minus the short arrow after the wen, by the relations
FR: its head commutes with the wen and its tail anticommutes with it. -/
theorem of_arrowWen (K : Type*) [Field K] :
    ArrowSpace.of K false (Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0, Mark.wen], End.tangle 1)] [] [()]) =
      -ArrowSpace.of K false (Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.wen, Mark.over 0, Mark.under 0], End.tangle 1)] [] [()]) := by
  have h1 := ArrowFoamSanity.of_fr_tail K
  have h2 := ArrowFoamSanity.of_fr_head K
  rw [h2] at h1
  exact (neg_eq_iff_eq_neg.2 h1).symm

/-- The short arrow before the wen is an element of degree `1` of the space of arrow diagrams
on the skeleton of the wen. -/
theorem of_arrowWen_mem (K : Type*) [Field K] :
    ArrowSpace.of K false (Diagram.mk 2 [] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0, Mark.wen], End.tangle 1)] [] [()]) ∈
      ArrowSpace.part K false (wTF.gen (Sum.inr ())).1 1 := by
  rw [of_arrowWen]
  exact neg_mem (of_wenArrow_mem K)

/-- A family of maps that sends the wen to the short arrow followed by the wen has minus the
short arrow as its value on the wen: an element placed after the wen is, by FR, the element
placed before it with the sign `(-1) ^ (number of tails)`. -/
theorem isWenValue_neg_arrow (K : Type*) [Field K] :
    ArrowSpace.IsWenValue K
      (valued K false (single K false 1
        (Diagram.mk 2 [] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0, Mark.wen],
          End.tangle 1)] [] [()])
        (of_arrowWen_mem K)))
      (-GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 1) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0))) := by
  intro m
  obtain ⟨x, hx1, hx2⟩ := isWenValue_arrow K m
  have hx3 := hx2.trans (valued_apply K false _ rfl _ m)
  refine ⟨-x, ?_, ?_⟩
  · rw [map_neg, map_neg, hx1]
  · have hn : Finsupp.mapDomain (StrandDiagram.place wen ![End.tangle 0]) (-x).coeff =
        -Finsupp.mapDomain (StrandDiagram.place wen ![End.tangle 0]) x.coeff :=
      map_neg (Finsupp.mapDomain.addMonoidHom (StrandDiagram.place wen ![End.tangle 0])) x.coeff
    rw [hn, map_neg, hx3]
    refine Eq.trans ?_ (valued_apply K false _ rfl _ m).symm
    by_cases hm : m = 1
    · subst hm
      exact (congrArg Neg.neg (single_same K false 1 _ (of_wenArrow_mem K))).trans
        ((of_arrowWen K).symm.trans (single_same K false 1 _ (of_arrowWen_mem K)).symm)
    · exact (congrArg Neg.neg (single_ne K false 1 _ (of_wenArrow_mem K) hm)).trans
        (neg_zero.trans (single_ne K false 1 _ (of_arrowWen_mem K) hm).symm)

/-- Over the rational numbers, there is a family of maps with the value `1` on the vertex; the
term of degree zero of its value on the vertex is the class of the skeleton of the vertex. -/
theorem isVertexValue_one_rat :
    ∃ Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
      ArrowSpace.IsVertexValue ℚ false Z 1 ∧
        (Z (vertexGen false).1 (vertexGen false).2 0).1 =
          ArrowSpace.of ℚ false (vertex true) :=
  ⟨valued ℚ false (single ℚ false 0 (vertex true) (of_vertex_mem ℚ false)),
    isVertexValue_one ℚ false,
    (valued_apply ℚ false _ (vertexGen_fst false) _ 0).trans
      (single_same ℚ false 0 (vertex true) (of_vertex_mem ℚ false))⟩

/-- Over the rational numbers, there is a family of maps with the value `1` on the wen; the
term of degree zero of its value on the wen is the class of the skeleton of the wen. -/
theorem isWenValue_one_rat :
    ∃ Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
      ArrowSpace.IsWenValue ℚ Z 1 ∧
        (Z (wTF.gen (Sum.inr ())).1 (wTF.gen (Sum.inr ())).2 0).1 = ArrowSpace.of ℚ false wen :=
  ⟨valued ℚ false (single ℚ false 0 wen (of_wen_mem ℚ)), isWenValue_one ℚ,
    (valued_apply ℚ false _ rfl _ 0).trans (single_same ℚ false 0 wen (of_wen_mem ℚ))⟩

/-- The family of zero maps has the value `0` of `𝒜ˢʷ(↑₂)` on the vertex. -/
theorem isVertexValue_zero_zero (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsVertexValue K o
      (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) 0 := by
  intro m
  refine ⟨0, ?_, ?_⟩
  · rw [map_zero, map_zero]
  · show _ = (0 : ArrowSpace.Raw K o)
    simp

/-- The family of zero maps has the value `0` of `𝒜ˢʷ(↑₁)` on the wen. -/
theorem isWenValue_zero_zero (K : Type*) [Field K] :
    ArrowSpace.IsWenValue K
      (0 : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) 0 := by
  intro m
  refine ⟨0, ?_, ?_⟩
  · rw [map_zero, map_zero]
  · show _ = (0 : ArrowSpace.Raw K false)
    simp

/-! ### Values are determined by the elements of the algebras on strands -/

/-- Two families of maps with the same value in `𝒜ˢʷ(↑₂)` on the vertex agree on the
vertex. -/
theorem isVertexValue_unique (K : Type*) [Field K] (o : Bool)
    (X : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (Z Z' : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ArrowSpace.IsVertexValue K o Z X) (h' : ArrowSpace.IsVertexValue K o Z' X) :
    Z (vertexGen o).1 (vertexGen o).2 = Z' (vertexGen o).1 (vertexGen o).2 :=
  IsPlaced.unique K o (vertex true) _ (by decide) (by decide) (by decide) X _ _ h h'

/-- Two families of maps with the same value in `𝒜ˢʷ(↑₁)` on the wen agree on the wen. -/
theorem isWenValue_unique (K : Type*) [Field K]
    (X : GradedCompletion (ArrowAlgebra.degreePart K 1))
    (Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (h : ArrowSpace.IsWenValue K Z X) (h' : ArrowSpace.IsWenValue K Z' X) :
    Z (wTF.gen (Sum.inr ())).1 (wTF.gen (Sum.inr ())).2 =
      Z' (wTF.gen (Sum.inr ())).1 (wTF.gen (Sum.inr ())).2 :=
  IsPlaced.unique K false wen _ (by decide) (by decide) (by decide) X _ _ h h'

/-- **Every element of `𝒜ˢʷ(↑₂)` is the value on the vertex of some family of maps**, for
orientable foams (`o = true`) and for w-tangled foams (`o = false`): the diagrams on two
strands, placed on the two edges that merge, are arrow diagrams on the skeleton of the vertex
(Lemma 4.6 of the source). -/
theorem exists_isVertexValue (K : Type*) [Field K] (o : Bool)
    (X : GradedCompletion (ArrowAlgebra.degreePart K 2)) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      ArrowSpace.IsVertexValue K o Z X := by
  obtain ⟨y, hy⟩ := exists_isPlaced K o (vertex true) ![End.tangle 0, End.tangle 1]
    (ArrowSpace.of_place_vertex_mem K o) X
  exact ⟨valued K o y, isPlaced_congr K o (vertex true) _ X _ _
    (fun m => valued_apply K o y rfl _ m) hy⟩

/-- **Every element of `𝒜ˢʷ(↑₁)` is the value on the wen of some family of maps**: the
diagrams on one strand, placed after the wen, are arrow diagrams on the skeleton of the
wen. -/
theorem exists_isWenValue (K : Type*) [Field K]
    (X : GradedCompletion (ArrowAlgebra.degreePart K 1)) :
    ∃ Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m,
      ArrowSpace.IsWenValue K Z X := by
  obtain ⟨y, hy⟩ := exists_isPlaced K false wen ![End.tangle 0]
    (ArrowSpace.of_place_wen_mem K) X
  exact ⟨valued K false y, isPlaced_congr K false wen _ X _ _
    (fun m => valued_apply K false y rfl _ m) hy⟩

/-- **Every family of maps has a value on the wen**: the value of the family on the wen is,
degree by degree, the placing after the wen of an element of the algebra of arrow diagrams on
one strand, since the arrow ends before the wen pass it at the cost of signs (FR) and two
wens cancel. So `W = Z(wen)` is an element of `𝒜ˢʷ(↑₁)`, as the source uses it. -/
theorem exists_isWenValue_of_family (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) :
    ∃ W : GradedCompletion (ArrowAlgebra.degreePart K 1), ArrowSpace.IsWenValue K Z W :=
  ArrowSpace.exists_isWenValue_of_family K Z

/-! ### Arrow diagrams placed on strands, and the value on the cap -/

/-- Placing sends the class of a combination of diagrams on strands to the class of the
placed combination. -/
theorem placeMap_mk (K : Type*) [Field K] (o : Bool) {n : ℕ} (s : Diagram Unit)
    (e : Fin n → End) (hs : s.Valid) (hb : ∀ x ∈ s.marks, x = Mark.wen)
    (he : ∀ i, ∃ t ∈ s.strands, t.1 = e i) (x : MonoidAlgebra K (StrandDiagram n)) :
    ArrowSpace.placeMap K o s e hs hb he (ArrowAlgebra.mk K n x) =
      ArrowSpace.mk K o (Finsupp.mapDomain (StrandDiagram.place s e) x.coeff) :=
  rfl

/-- One capped strand is the skeleton of the cap, and two open strands are the skeleton of a
crossing. -/
theorem strands_values :
    ArrowSpace.strands true 1 = cap ∧
      ArrowSpace.strands false 2 = (crossing ()).removeChords [0] := by
  decide

/-- The diagram without arrows, placed on parallel strands, is the skeleton of the strands. -/
theorem place_strands_one (capped : Bool) {n : ℕ} (m : ℕ) (e : Fin n → End) :
    StrandDiagram.place (ArrowSpace.strands capped m) e 1 = ArrowSpace.strands capped m := by
  have h1 : (fun t : Strand => (t.1, t.2.1 ++ ((List.finRange n).filter fun i => e i = t.1).flatMap
      (fun i => ((1 : StrandDiagram n).1 i).map (Sum.elim Mark.over Mark.under)), t.2.2)) =
      id := by
    funext t
    have h0 : ((List.finRange n).filter fun i => e i = t.1).flatMap
        (fun i => ((1 : StrandDiagram n).1 i).map (Sum.elim Mark.over Mark.under)) = [] :=
      List.flatMap_eq_nil_iff.2 fun i _ => rfl
    rw [h0, List.append_nil]
    rfl
  unfold StrandDiagram.place
  rw [h1, List.map_id, show (1 : StrandDiagram n).degree = 0 from StrandDiagram.degree_empty n]
  rfl

/-- The terms of a diagram placed on strands, from representatives: if the combination `x d`
of diagrams on `n` strands represents the term of degree `d` of `X`, for every `d`, then `y`
is `X` placed on the strands `i 0`, …, `i (n - 1)` exactly when every `y d` is the class of
the combination `x d`, each of its diagrams drawn on these strands. -/
theorem isPlacedOnStrands_iff_mk (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (X : GradedCompletion (ArrowAlgebra.degreePart K n))
    (x : ℕ → MonoidAlgebra K (StrandDiagram n))
    (hx : ∀ d, ArrowAlgebra.mk K n (x d) =
      GradedCompletion.component (ArrowAlgebra.degreePart K n) d X)
    (y : ℕ → ArrowSpace.Raw K o) :
    ArrowSpace.IsPlacedOnStrands K o capped i X y ↔
      ∀ d, y d = ArrowSpace.mk K o (Finsupp.mapDomain
        (StrandDiagram.place (ArrowSpace.strands capped m) fun j => End.tangle (i j))
        (x d).coeff) := by
  refine forall_congr' fun d => ?_
  rw [← hx d]
  rfl

/-- A diagram placed on strands is determined by the diagram and the strands. -/
theorem isPlacedOnStrands_unique (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (X : GradedCompletion (ArrowAlgebra.degreePart K n))
    (y y' : ℕ → ArrowSpace.Raw K o) (h : ArrowSpace.IsPlacedOnStrands K o capped i X y)
    (h' : ArrowSpace.IsPlacedOnStrands K o capped i X y') : y = y' :=
  funext fun d => (h d).trans (h' d).symm

/-- Every element of `𝒜ˢʷ(↑ₙ)` can be placed on `n` of `m` strands. -/
theorem exists_isPlacedOnStrands (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (X : GradedCompletion (ArrowAlgebra.degreePart K n)) :
    ∃ y : ℕ → ArrowSpace.Raw K o, ArrowSpace.IsPlacedOnStrands K o capped i X y :=
  ⟨_, fun _ => rfl⟩

/-- Placing on strands is additive. -/
theorem isPlacedOnStrands_add (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (X X' : GradedCompletion (ArrowAlgebra.degreePart K n))
    (y y' : ℕ → ArrowSpace.Raw K o) (h : ArrowSpace.IsPlacedOnStrands K o capped i X y)
    (h' : ArrowSpace.IsPlacedOnStrands K o capped i X' y') :
    ArrowSpace.IsPlacedOnStrands K o capped i (X + X') (y + y') := fun d => by
  rw [Pi.add_apply, h d, h' d, map_add, map_add]

/-- Placing on strands commutes with multiplication by scalars. -/
theorem isPlacedOnStrands_smul (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (c : K) (X : GradedCompletion (ArrowAlgebra.degreePart K n))
    (y : ℕ → ArrowSpace.Raw K o) (h : ArrowSpace.IsPlacedOnStrands K o capped i X y) :
    ArrowSpace.IsPlacedOnStrands K o capped i (c • X) (c • y) := fun d => by
  rw [Pi.smul_apply, h d, map_smul, map_smul]

/-- The unit of `𝒜ˢʷ(↑ₙ)`, the strands without arrows, placed on strands, is the skeleton of
the `m` strands in degree zero. -/
theorem isPlacedOnStrands_one (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) :
    ArrowSpace.IsPlacedOnStrands K o capped i 1
      (Pi.single 0 (ArrowSpace.of K o (ArrowSpace.strands capped m))) := by
  refine (isPlacedOnStrands_iff_mk K o capped i 1 (fun d => if d = 0 then 1 else 0)
    (fun d => ?_) _).2 fun d => ?_
  · by_cases hd : d = 0
    · subst hd
      rw [if_pos rfl]
      exact (map_one _).trans GradedCompletion.component_zero_one.symm
    · rw [if_neg hd, GradedCompletion.component_one, if_neg hd]
      exact map_zero _
  · by_cases hd : d = 0
    · subst hd
      rw [Pi.single_eq_same, if_pos rfl, MonoidAlgebra.one_def, MonoidAlgebra.coeff_single,
        Finsupp.mapDomain_single, place_strands_one]
      rfl
    · rw [Pi.single_eq_of_ne hd, if_neg hd]
      simp

/-- A diagram with `d` arrows on `n` strands, placed on strands, is the class of the diagram
drawn on the `m` strands, in degree `d`. -/
theorem isPlacedOnStrands_homogeneous (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (D : StrandDiagram n) (d : ℕ) (hd : D.degree = d) :
    ArrowSpace.IsPlacedOnStrands K o capped i
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K n) d
        (ArrowAlgebra.homogeneous K d D))
      (Pi.single d (ArrowSpace.of K o
        (StrandDiagram.place (ArrowSpace.strands capped m) (fun j => End.tangle (i j)) D))) := by
  refine (isPlacedOnStrands_iff_mk K o capped i _
    (fun e => if e = d then MonoidAlgebra.single D 1 else 0) (fun e => ?_) _).2 fun e => ?_
  · by_cases he : e = d
    · subst he
      rw [if_pos rfl, GradedCompletion.component_ofHomogeneous_self]
      unfold ArrowAlgebra.homogeneous
      rw [dif_pos hd]
      rfl
    · rw [if_neg he, GradedCompletion.component_ofHomogeneous, if_neg he]
      exact map_zero _
  · by_cases he : e = d
    · subst he
      rw [Pi.single_eq_same, if_pos rfl, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
      rfl
    · rw [Pi.single_eq_of_ne he, if_neg he]
      simp

/-- The source's `a²³`: the arrow from the first to the second of two strands, placed on the
strands `1` and `2` of three open strands, numbered from `0`, is the arrow from the strand
`1` to the strand `2`, and the strand `0` carries nothing. -/
theorem isPlacedOnStrands_arrow_open (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o false (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3)
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1)))
      (Pi.single 1 (ArrowSpace.of K o (Diagram.mk 6 [] 0 [(End.tangle 0, [], End.tangle 3),
        (End.tangle 1, [Mark.over 0], End.tangle 4),
        (End.tangle 2, [Mark.under 0], End.tangle 5)] [] [()]))) := by
  have hp : StrandDiagram.place (ArrowSpace.strands false 3)
      (fun j => End.tangle ((⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) j))
      (StrandDiagram.arrow 0 1) =
      Diagram.mk 6 [] 0 [(End.tangle 0, [], End.tangle 3),
        (End.tangle 1, [Mark.over 0], End.tangle 4),
        (End.tangle 2, [Mark.under 0], End.tangle 5)] [] [()] := by
    decide
  have h := isPlacedOnStrands_homogeneous K o false (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3)
    (StrandDiagram.arrow 0 1) 1 (by decide)
  rwa [hp] at h

/-- The source's `a²¹`: the arrow from the first to the second of two strands, placed on the
strands `1` and `0` of two open strands, is the arrow from the strand `1` to the strand `0`;
placed on the strands `0` and `1` it is the arrow from the strand `0` to the strand `1`, the
picture of a crossing. -/
theorem isPlacedOnStrands_arrow_swap (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o false (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2)
        (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1)))
        (Pi.single 1 (ArrowSpace.of K o (Diagram.mk 4 [] 0
          [(End.tangle 0, [Mark.under 0], End.tangle 2),
            (End.tangle 1, [Mark.over 0], End.tangle 3)] [] [()]))) ∧
      ArrowSpace.IsPlacedOnStrands K o false (Function.Embedding.refl (Fin 2))
        (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1)))
        (Pi.single 1 (ArrowSpace.of K o (crossing ()))) := by
  have hp : StrandDiagram.place (ArrowSpace.strands false 2)
      (fun j => End.tangle ((⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2) j))
      (StrandDiagram.arrow 0 1) =
      Diagram.mk 4 [] 0 [(End.tangle 0, [Mark.under 0], End.tangle 2),
        (End.tangle 1, [Mark.over 0], End.tangle 3)] [] [()] := by
    decide
  have hq : StrandDiagram.place (ArrowSpace.strands false 2)
      (fun j => End.tangle ((Function.Embedding.refl (Fin 2)) j))
      (StrandDiagram.arrow 0 1) = crossing () := by
    decide
  have h := isPlacedOnStrands_homogeneous K o false (⟨![1, 0], by decide⟩ : Fin 2 ↪ Fin 2)
    (StrandDiagram.arrow 0 1) 1 (by decide)
  have h' := isPlacedOnStrands_homogeneous K o false (Function.Embedding.refl (Fin 2))
    (StrandDiagram.arrow 0 1) 1 (by decide)
  rw [hp] at h
  rw [hq] at h'
  exact ⟨h, h'⟩

/-- The unit of `𝒜ˢʷ(↑₁)` placed on the capped strand is the skeleton of the cap in degree
zero. -/
theorem isPlacedOnStrands_cap_one (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1)) 1
      (Pi.single 0 (ArrowSpace.of K o cap)) :=
  isPlacedOnStrands_one K o true (Function.Embedding.refl (Fin 1))

/-- The short arrow on one strand, placed on the capped strand, has its tail before its head,
which is next to the cap. -/
theorem isPlacedOnStrands_cap_arrow (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 1) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0)))
      (Pi.single 1 (ArrowSpace.of K o
        (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()]))) := by
  have hp : StrandDiagram.place (ArrowSpace.strands true 1)
      (fun j => End.tangle ((Function.Embedding.refl (Fin 1)) j)) (StrandDiagram.arrow 0 0) =
      Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()] := by
    decide
  have h := isPlacedOnStrands_homogeneous K o true (Function.Embedding.refl (Fin 1))
    (StrandDiagram.arrow 0 0) 1 (by decide)
  rwa [hp] at h

/-- The short arrow on the capped strand vanishes by the relation CP: its head is next to the
cap. -/
theorem of_capArrow (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o
        (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()]) =
      0 := by
  have hc : ArrowRel.cpTerm
      (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()]) 0 0 =
      Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()] := by
    decide
  exact ArrowFoamSanity.mk_eq_zero_of_mem K o _
    (Or.inl (Or.inl (Or.inr
      ⟨Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()], 0, 0,
        by decide, by decide, by decide, by rw [hc]⟩)))

/-- Placing on a capped strand is not injective: the short arrow on one strand, which is not
zero in `𝒜ˢʷ(↑₁)` as its term of degree one shows, placed on the capped strand is zero, its
head being next to the cap (CP). -/
theorem isPlacedOnStrands_cap_arrow_zero (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 1) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0))) 0 := by
  have h := isPlacedOnStrands_cap_arrow K o
  rwa [of_capArrow, Pi.single_zero] at h

/-- The unit placed on the capped strand is not zero: the augmentation is `1` on the skeleton
of the cap. -/
theorem not_isPlacedOnStrands_cap_one_zero (K : Type*) [Field K] (o : Bool) :
    ¬ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1)) 1 0 := by
  intro h
  have h0 := congrFun (isPlacedOnStrands_unique K o true _ 1 _ _ h
    (isPlacedOnStrands_cap_one K o)) 0
  rw [Pi.single_eq_same, Pi.zero_apply] at h0
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K o
  have h1 := congrArg φ h0
  rw [(hφ cap).1 (by decide) (by decide), map_zero] at h1
  exact zero_ne_one h1

/-- Placing on strands agrees with the placing used for the values on the vertex and on the
wen: a sequence of arrow diagrams on a skeleton is the element `X` of `𝒜ˢʷ(↑ₙ)` placed on the
skeleton of `m` parallel strands, in the sense of `ArrowSpace.IsPlaced`, exactly when its
terms are those of `X` placed on strands. -/
theorem isPlaced_strands_iff (K : Type*) [Field K] (o capped : Bool) {n m : ℕ}
    (i : Fin n ↪ Fin m) (X : GradedCompletion (ArrowAlgebra.degreePart K n))
    {k : (foamSig o).Kind} (y : ∀ d, ArrowSpace K o k d) :
    ArrowSpace.IsPlaced K o (ArrowSpace.strands capped m) (fun j => End.tangle (i j)) X y ↔
      ArrowSpace.IsPlacedOnStrands K o capped i X fun d => (y d).1 := by
  constructor
  · intro h d
    obtain ⟨x, hx1, hx2⟩ := h d
    refine hx2.symm.trans ?_
    rw [← hx1]
    rfl
  · intro h d
    obtain ⟨x, hx⟩ : ∃ x, ArrowAlgebra.mk K n x =
        GradedCompletion.component (ArrowAlgebra.degreePart K n) d X :=
      Ideal.Quotient.mk_surjective _
    refine ⟨x, hx, ?_⟩
    have hd := h d
    rw [← hx] at hd
    exact hd.symm

/-- For the capped strand: a sequence of arrow diagrams is `X` placed on the skeleton of the
cap, in the sense of `ArrowSpace.IsPlaced`, exactly when its terms are those of `X` placed on
the capped strand. -/
theorem isPlaced_cap_iff (K : Type*) [Field K] (o : Bool)
    (X : GradedCompletion (ArrowAlgebra.degreePart K 1)) {k : (foamSig o).Kind}
    (y : ∀ m, ArrowSpace K o k m) :
    ArrowSpace.IsPlaced K o cap ![End.tangle 0] X y ↔
      ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1)) X
        fun d => (y d).1 := by
  have he : (fun j : Fin 1 => End.tangle ((Function.Embedding.refl (Fin 1)) j)) =
      ![End.tangle 0] := by
    decide
  rw [← isPlaced_strands_iff, he, strands_values.1]

/-- The value on the cap of a family of maps that is `y` on the foams with the skeleton of
the cap is `y`. -/
theorem capValue_valued (K : Type*) [Field K] (o : Bool)
    (y : ∀ m, ArrowSpace K o (capGen o).1 m) :
    ArrowSpace.capValue K o (valued K o y) = fun m => (y m).1 := by
  unfold ArrowSpace.capValue valued
  rw [dif_pos rfl]

/-- The terms of the value on the cap are arrow diagrams on the skeleton of the cap: the term
of degree `m` lies in the subspace `𝒜ˢʷ(cap)` of degree `m`. -/
theorem capValue_mem (K : Type*) [Field K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) (m : ℕ) :
    ArrowSpace.capValue K o Z m ∈ ArrowSpace.part K o (capGen o).1 m :=
  (Z (capGen o).1 (capGen o).2 m).2

open Classical in
/-- The value on the cap reads a family of maps at the cap of `wTF`, the generator
`Sum.inl (Sum.inr (Sum.inr ()))`: for the family of maps that is `y` on the foams with the
skeleton of this generator and zero on the other foams, it is `y`. -/
theorem capValue_of_gen (K : Type*) [Field K]
    (y : ∀ m, ArrowSpace K false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m) (m : ℕ) :
    ArrowSpace.capValue K false (fun α _ =>
      if h : (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 = α then h ▸ y else 0) m =
        (y m).1 :=
  congrArg (fun z : ∀ m, ArrowSpace K false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 m =>
    (z m).1) (dif_pos rfl)

/-- The value on the cap is the value on the foam drawn as the diagram `cap`: for a family of
maps on the w-tangled foams and every foam `x`, of any skeleton `α`, that is the class of the
diagram `cap`, the terms of the value on the cap are those of the value of `Z` on `x`. -/
theorem capValue_eq_of_cap (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (α : skeletonSig.Kind) (x : wTF.Obj α) (hx : x.1 = Quot.mk _ cap) (m : ℕ) :
    ArrowSpace.capValue K false Z m = (Z α x m).1 := by
  have hα : (capGen false).1 = α := Subtype.ext (by rw [← x.2.2, hx]; rfl)
  subst hα
  have hxe : (capGen false).2 = x := Subtype.ext hx.symm
  subst hxe
  rfl

/-- The same for the orientable w-tangled foams: the value on the cap is the value on the
orientable foam drawn as the diagram `cap`. -/
theorem capValue_eq_of_cap_orientable (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (α : oSkeletonSig.Kind) (x : wTFo.Obj α) (hx : x.1 = Quot.mk _ cap) (m : ℕ) :
    ArrowSpace.capValue K true Z m = (Z α x m).1 := by
  have hα : (capGen true).1 = α := Subtype.ext (by rw [← x.2.2, hx]; rfl)
  subst hα
  have hxe : (capGen true).2 = x := Subtype.ext hx.symm
  subst hxe
  rfl

/-- The family of zero maps has the value zero on the cap. -/
theorem capValue_zero (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.capValue K o
      (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) = 0 :=
  rfl

/-- The value on the cap of the family of maps that sends the foams with the skeleton of the
cap to the diagram `D` in degree `d`. -/
theorem capValue_single (K : Type*) [Field K] (o : Bool) (d : ℕ) (D : Diagram Unit)
    (h : ArrowSpace.of K o D ∈ ArrowSpace.part K o (genKind o (Sum.inr (Sum.inr ()))) d) :
    ArrowSpace.capValue K o (valued K o (single K o d D h)) =
      Pi.single d (ArrowSpace.of K o D) := by
  funext m
  refine (valued_apply K o _ (capGen_fst o) _ m).trans ?_
  by_cases hm : m = d
  · subst hm
    rw [single_same, Pi.single_eq_same]
  · rw [single_ne K o d D h hm, Pi.single_eq_of_ne hm]

/-- A family of maps that sends the cap to its skeleton without arrows has, on the cap, the
unit of `𝒜ˢʷ(↑₁)` placed on the capped strand. -/
theorem capValue_cap (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1)) 1
      (ArrowSpace.capValue K o (valued K o (single K o 0 cap (of_cap_mem K o)))) := by
  rw [capValue_single]
  exact isPlacedOnStrands_cap_one K o

/-- Over the rational numbers, there is a family of maps whose value on the cap is the unit
placed on the capped strand; the term of degree zero of this value is the class of the
skeleton of the cap, which is not zero. -/
theorem capValue_cap_rat :
    ∃ Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m,
      ArrowSpace.IsPlacedOnStrands ℚ false true (Function.Embedding.refl (Fin 1)) 1
          (ArrowSpace.capValue ℚ false Z) ∧
        ArrowSpace.capValue ℚ false Z 0 = ArrowSpace.of ℚ false cap ∧
          ArrowSpace.capValue ℚ false Z 0 ≠ 0 := by
  have h0 : ArrowSpace.capValue ℚ false
      (valued ℚ false (single ℚ false 0 cap (of_cap_mem ℚ false))) 0 =
      ArrowSpace.of ℚ false cap := by
    rw [capValue_single, Pi.single_eq_same]
  refine ⟨valued ℚ false (single ℚ false 0 cap (of_cap_mem ℚ false)), capValue_cap ℚ false,
    h0, fun h => not_isPlacedOnStrands_cap_one_zero ℚ false ?_⟩
  have hc := capValue_cap ℚ false
  rw [capValue_single] at hc h
  rw [Pi.single_eq_same] at h
  rwa [h, Pi.single_zero] at hc

/-- The value of the family of zero maps on the cap is not the unit placed on the capped
strand. -/
theorem capValue_zero_ne_one (K : Type*) [Field K] (o : Bool) :
    ¬ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1)) 1
      (ArrowSpace.capValue K o
        (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)) :=
  not_isPlacedOnStrands_cap_one_zero K o

/-- A family of maps that sends the cap to the short arrow on the capped strand, its tail
before its head, has on the cap the short arrow of `𝒜ˢʷ(↑₁)` placed on the capped strand. -/
theorem capValue_arrow (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 1) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0)))
      (ArrowSpace.capValue K o (valued K o (single K o 1
        (Diagram.mk 1 [] 1 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.cap 0)] [] [()])
        (of_capArrow_mem K o)))) := by
  rw [capValue_single]
  exact isPlacedOnStrands_cap_arrow K o

/-- The value of the family of zero maps on the cap is the short arrow placed on the capped
strand, and also zero placed on the capped strand: an element of `𝒜ˢʷ(cap)` is given by
several elements of `𝒜ˢʷ(↑₁)`, which differ by diagrams with an arrow head next to the
cap. -/
theorem capValue_zero_eq_arrow (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1))
        (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 1) 1
          (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0)))
        (ArrowSpace.capValue K o
          (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)) ∧
      ArrowSpace.IsPlacedOnStrands K o true (Function.Embedding.refl (Fin 1)) 0
        (ArrowSpace.capValue K o
          (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)) :=
  ⟨isPlacedOnStrands_cap_arrow_zero K o, fun d => by rw [map_zero, map_zero]; rfl⟩

/-- **The value on the cap of any family of maps has no term of degree one**, over the
rationals, for orientable foams and for w-tangled foams (Lemma 4.5 of the source): the only
arrow diagram of degree one on the capped strand is zero, since the wheel with one spoke
vanishes and an arrow head next to the cap is zero. -/
theorem capValue_one (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace ℚ o α m) :
    ArrowSpace.capValue ℚ o Z 1 = 0 := by
  have h := capValue_mem ℚ o Z 1
  rw [← capGen_fst, part_cap_one] at h
  exact (Submodule.mem_bot ℚ).1 h

/-- **The value on the cap of any family of maps is an element of `𝒜ˢʷ(↑₁)` placed on the
capped strand**, over the rationals, for orientable foams and for w-tangled foams (Lemma 4.5
of the source): there is an element `C` of the completed algebra of arrow diagrams on one
strand whose terms, placed on the capped strand, are the terms of the value on the cap. -/
theorem exists_isPlacedOnStrands_capValue (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace ℚ o α m) :
    ∃ C : GradedCompletion (ArrowAlgebra.degreePart ℚ 1),
      ArrowSpace.IsPlacedOnStrands ℚ o true (Function.Embedding.refl (Fin 1)) C
        (ArrowSpace.capValue ℚ o Z) := by
  obtain ⟨φ, hφ, hmap, -⟩ := exists_place_cap_onto o
  have hx : ∀ m, ∃ x : ArrowAlgebra.degreePart ℚ 1 m,
      φ x.1 = ArrowSpace.capValue ℚ o Z m := by
    intro m
    have h := capValue_mem ℚ o Z m
    rw [← capGen_fst, ← hmap] at h
    obtain ⟨x, hx, hxe⟩ := h
    exact ⟨⟨x, hx⟩, hxe⟩
  choose x hx using hx
  refine ⟨GradedCompletion.mk _ x, ?_⟩
  refine (isPlaced_cap_iff ℚ o _ (Z (capGen o).1 (capGen o).2)).1 fun m => ?_
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x m).1
  refine ⟨a, ?_, ?_⟩
  · rw [GradedCompletion.component_mk]
    exact ha
  · rw [← hφ]
    exact (congrArg φ ha).trans (hx m)

open ArrowSanity in
/-- **Lemma 4.5 of the source for the value on the cap**, over the rational numbers, for
orientable foams (`o = true`) and for w-tangled foams (`o = false`): the value on the cap is a
series in the wheels `w_k`, `k ≥ 2`, on the capped strand. There is a linear map `Φ` from the
space of arrow diagrams to the polynomials in variables `X 0, X 1, …` that is one to one on the
arrow diagrams of every degree on the skeleton of the cap and sends the wheel with two spokes
on the capped strand, written out by STU as a signed sum of four diagrams with two arrows, to
the variable `X 1`, such that the term of degree `m` of the value of every family of maps on
the cap is sent to a polynomial in `X 1, X 2, …` that is homogeneous of degree `m` when `X i`
has degree `i + 1`; and every such polynomial is the image of the term of degree `m` of the
value of some family of maps. -/
theorem exists_capValue_polynomial (o : Bool) :
    ∃ Φ : ArrowSpace.Raw ℚ o →ₗ[ℚ] MvPolynomial ℕ ℚ,
      (∀ m, Set.InjOn Φ (ArrowSpace.part ℚ o (capGen o).1 m)) ∧
      Φ (ArrowSpace.of ℚ o
            (cappedStrand [Mark.under 0, Mark.over 1, Mark.under 1, Mark.over 0] 2) -
          ArrowSpace.of ℚ o
            (cappedStrand [Mark.over 1, Mark.under 0, Mark.under 1, Mark.over 0] 2) -
          ArrowSpace.of ℚ o
            (cappedStrand [Mark.under 0, Mark.over 1, Mark.over 0, Mark.under 1] 2) +
          ArrowSpace.of ℚ o
            (cappedStrand [Mark.over 1, Mark.under 0, Mark.over 0, Mark.under 1] 2)) =
        MvPolynomial.X 1 ∧
      (∀ (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace ℚ o α m) (m : ℕ),
        Φ (ArrowSpace.capValue ℚ o Z m) ∈
          (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
            MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m) ∧
      ∀ (m : ℕ), ∀ p ∈ (MvPolynomial.supported ℚ {i : ℕ | i ≠ 0}).toSubmodule ⊓
          MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ => i + 1) m,
        ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace ℚ o α m,
          Φ (ArrowSpace.capValue ℚ o Z m) = p := by
  obtain ⟨Φ, hinj, hmap, hw⟩ := exists_cap_polynomial o
  rw [capGen_fst o] at hinj hmap
  refine ⟨Φ, hinj, hw, fun Z m => ?_, fun m p hp => ?_⟩
  · rw [← hmap m]
    exact Submodule.mem_map_of_mem (capValue_mem ℚ o Z m)
  · rw [← hmap m] at hp
    obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hp
    have hY : ∃ Y : ∀ d, ArrowSpace ℚ o (capGen o).1 d, (Y m).1 = y :=
      ⟨Pi.single m (⟨y, hy⟩ : ArrowSpace ℚ o (capGen o).1 m),
        congrArg Subtype.val (Pi.single_eq_same (M := fun d => ArrowSpace ℚ o (capGen o).1 d) m
          (⟨y, hy⟩ : ArrowSpace ℚ o (capGen o).1 m))⟩
    obtain ⟨Y, hY⟩ := hY
    refine ⟨valued ℚ o Y, ?_⟩
    rw [capValue_valued]
    exact congrArg Φ hY

/-- The cap without arrows is an arrow diagram of degree zero on the skeleton of the cap, in
every circuit algebra presented with the cap among its generators. -/
theorem exists_arrowGen_cap {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (g₀ : γ) (hg : G g₀ = cap) :
    ∃ g : IsHomomorphicExpansion.ArrowGen M u G 0 (Quot.mk _ cap), g.1 = cap := by
  have hr : ∀ S : Finset ℕ, IsHomomorphicExpansion.resolve (cap : Diagram Unit) S = cap := by
    intro S
    have h0 : ((List.range (cap : Diagram Unit).chords.length).filter fun c => c ∉ S) = [] :=
      rfl
    unfold IsHomomorphicExpansion.resolve
    rw [h0]
    decide
  refine ⟨⟨cap, by decide, rfl, fun S => ?_⟩, rfl⟩
  rw [hr]
  exact ⟨⟨cap, fun P hG _ _ _ _ => hg ▸ hG g₀, rfl⟩, rfl⟩

/-- The linear extension of a family of maps on a single object. -/
theorem extend_single {S : AlgSignature} (O : AlgStructure S) (K : Type*) [Field K]
    {A : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module K (A m α)]
    (Z : ∀ α, O.Obj α → ∀ m, A m α) (α : S.Kind) (a : O.Obj α) (m : ℕ) :
    AlgStructure.extend O K Z α (Finsupp.single a 1) m = Z α a m := by
  unfold AlgStructure.extend
  rw [Finsupp.sum_single_index (h := fun a c => c • Z α a m) (zero_smul K _), one_smul]

/-- The value on the cap of a homomorphic expansion of w-tangled foams starts with the
skeleton of the cap: its term of degree zero is that of the unit of `𝒜ˢʷ(↑₁)` placed on the
capped strand, the class of the cap without arrows. -/
theorem IsHomomorphicExpansion.capValue_zero (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) :
    ArrowSpace.capValue K false Z 0 = ArrowSpace.of K false cap ∧
      ∀ y, ArrowSpace.IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1)) 1 y →
        ArrowSpace.capValue K false Z 0 = y 0 := by
  obtain ⟨g, hg⟩ : ∃ g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen 0
      (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1.1, g.1 = cap :=
    exists_arrowGen_cap WRel foamAux foamGen (Sum.inl (Sum.inr (Sum.inr ()))) rfl
  have hm : ArrowSpace.of K false g.1 ∈
      ArrowSpace.part K false (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 0 := by
    rw [hg]
    exact of_cap_mem K false
  obtain ⟨π, hgen, hπ⟩ := hZ.1
  obtain ⟨h2, hgπ⟩ := hgen 0 (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1 g hm
  have h6 := (hπ.2 0 _ ⟨_, h2⟩).2 _ hgπ
  change AlgStructure.extend wTF K Z (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).1
    (IsHomomorphicExpansion.resolution WRel foamAux foamGen K 0 _ g) 0 =
      ⟨ArrowSpace.of K false g.1, hm⟩ at h6
  have hres : IsHomomorphicExpansion.resolution WRel foamAux foamGen K 0 _ g =
      Finsupp.single (wTF.gen (Sum.inl (Sum.inr (Sum.inr ())))).2 1 := by
    unfold IsHomomorphicExpansion.resolution
    have h : (Finset.range 0).powerset = {∅} := by decide
    rw [h, Finset.sum_singleton]
    congr 1
    · apply Subtype.ext
      change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅) = Quot.mk _ cap
      rw [hg]
      exact congrArg _ (by decide)
    · simp
  rw [hres] at h6
  have h7 : ArrowSpace.capValue K false Z 0 = ArrowSpace.of K false cap :=
    (congrArg Subtype.val ((extend_single wTF K Z _ _ 0).symm.trans h6)).trans
      (congrArg (ArrowSpace.of K false) hg)
  refine ⟨h7, fun y hy => ?_⟩
  rw [h7, isPlacedOnStrands_unique K false true _ 1 _ _ hy (isPlacedOnStrands_cap_one K false),
    Pi.single_eq_same]

/-- The value on the cap of a homomorphic expansion of orientable w-tangled foams starts with
the skeleton of the cap: its term of degree zero is that of the unit of `𝒜ˢʷ(↑₁)` placed on
the capped strand. -/
theorem IsHomomorphicExpansionOn.capValue_zero (K : Type*) [Field K] {P : Set oSkeletonSig.2.1}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) :
    ArrowSpace.capValue K true Z 0 = ArrowSpace.of K true cap ∧
      ∀ y, ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) 1 y →
        ArrowSpace.capValue K true Z 0 = y 0 := by
  obtain ⟨g, hg⟩ : ∃ g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) 0 (wTFo.gen (Sum.inr (Sum.inr ()))).1.1, g.1 = cap :=
    exists_arrowGen_cap ORel ofoamAux (fun g => foamGen (Sum.inl g)) (Sum.inr (Sum.inr ())) rfl
  have hm : ArrowSpace.of K true g.1 ∈
      ArrowSpace.part K true (wTFo.gen (Sum.inr (Sum.inr ()))).1 0 := by
    rw [hg]
    exact of_cap_mem K true
  obtain ⟨π, hgen, hπ⟩ := hZ.1
  obtain ⟨h2, hgπ⟩ := hgen 0 (wTFo.gen (Sum.inr (Sum.inr ()))).1 g hm
  have h6 := (hπ.2 0 _ ⟨_, h2⟩).2 _ hgπ
  change AlgStructure.extend wTFo K Z (wTFo.gen (Sum.inr (Sum.inr ()))).1
    (IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K 0 _ g) 0 =
      ⟨ArrowSpace.of K true g.1, hm⟩ at h6
  have hres : IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g))
      K 0 _ g = Finsupp.single (wTFo.gen (Sum.inr (Sum.inr ()))).2 1 := by
    unfold IsHomomorphicExpansion.resolution
    have h : (Finset.range 0).powerset = {∅} := by decide
    rw [h, Finset.sum_singleton]
    congr 1
    · apply Subtype.ext
      change Quot.mk _ (IsHomomorphicExpansion.resolve g.1 ∅) = Quot.mk _ cap
      rw [hg]
      exact congrArg _ (by decide)
    · simp
  rw [hres] at h6
  have h7 : ArrowSpace.capValue K true Z 0 = ArrowSpace.of K true cap :=
    (congrArg Subtype.val ((extend_single wTFo K Z _ _ 0).symm.trans h6)).trans
      (congrArg (ArrowSpace.of K true) hg)
  refine ⟨h7, fun y hy => ?_⟩
  rw [h7, isPlacedOnStrands_unique K true true _ 1 _ _ hy (isPlacedOnStrands_cap_one K true),
    Pi.single_eq_same]

/-! ### Small values of the vertex -/

/-- The trees of the zero tangential derivation sum to zero. -/
theorem upper_zero (K : Type*) [Field K] (n : ℕ) :
    ArrowAlgebra.upper (0 : KV.tder K n) 0 = 0 := by
  apply GradedCompletion.ext
  intro d
  unfold ArrowAlgebra.upper
  rw [GradedCompletion.component_mk]
  simp

/-- A family of maps that sends the vertex to its skeleton without arrows, the value
`1 = e⁰`, is v-small. -/
theorem isVSmall_one (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ArrowSpace.IsVSmall K o (valued K o (single K o 0 (vertex true) (of_vertex_mem K o))) := by
  refine ⟨0, 0, ?_⟩
  rw [ArrowAlgebra.wheelSum_mk, map_zero, upper_zero, add_zero, GradedCompletion.exp_zero]
  exact isVertexValue_one K o

/-- The term of degree zero of the value on the vertex of a v-small family of maps has
augmentation `1`: an exponential has constant term `1`. -/
theorem IsVSmall.augmentation (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ArrowSpace.IsVSmall K o Z)
    (φ : ArrowSpace.Raw K o →ₗ[K] K)
    (hφ : ∀ d : Diagram Unit,
      (d.Valid → (∀ m ∈ d.marks, m = Mark.wen) → φ (ArrowSpace.of K o d) = 1) ∧
        ((¬d.Valid ∨ ∃ m ∈ d.marks, m ≠ Mark.wen) → φ (ArrowSpace.of K o d) = 0)) :
    φ (Z (vertexGen o).1 (vertexGen o).2 0).1 = 1 := by
  obtain ⟨b, D, hV⟩ := h
  exact IsPlaced.augmentation K o (vertex true) _ (by decide) (by decide) (by decide) _ _ hV
    (GradedCompletion.component_zero_exp _) φ hφ

/-- The family of zero maps is not v-small. -/
theorem not_isVSmall_zero (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ¬ArrowSpace.IsVSmall K o
      (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) := by
  intro h
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K o
  have h1 := IsVSmall.augmentation K o 0 h φ hφ
  rw [show ((0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (vertexGen o).1 (vertexGen o).2 0).1 = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-- A family of maps that sends the vertex to twice its skeleton is not v-small. -/
theorem not_isVSmall_two_smul (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ¬ArrowSpace.IsVSmall K o
      (valued K o ((2 : K) • single K o 0 (vertex true) (of_vertex_mem K o))) := by
  intro h
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K o
  have h1 := IsVSmall.augmentation K o _ h φ hφ
  have e : (((2 : K) • single K o 0 (vertex true) (of_vertex_mem K o)) 0).1 =
      (2 : K) • ArrowSpace.of K o (vertex true) :=
    congrArg (fun z => (2 : K) • z) (single_same K o 0 _ _)
  rw [valued_apply K o _ (vertexGen_fst o), e, map_smul, (hφ _).1 (by decide) (by decide),
    smul_eq_mul,
    mul_one] at h1
  norm_num at h1

/-- The algebra of arrow diagrams on two strands maps to the arrow diagrams on foam skeleta
by placing the strands on the two edges that merge at the vertex: the relations TC, 4T and RI
of diagrams on strands hold on the skeleton of the vertex. -/
theorem exists_linearMap_vertex (K : Type*) [Field K] (o : Bool) :
    ∃ φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K o, ∀ D : StrandDiagram 2,
      φ (ArrowAlgebra.of K D) = ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D) := by
  have h2 : Submodule.span K (ArrowRel K o) ≤ ArrowSpace.ideal K o :=
    Submodule.span_le.2 (ArrowSpace.subset_ideal K o)
  have hker : ∀ x y : MonoidAlgebra K (StrandDiagram 2), ArrowAlgebra.mk K 2 x =
      ArrowAlgebra.mk K 2 y →
      ArrowSpace.mk K o (StrandDiagram.placeLin K (vertex true) ![End.tangle 0, End.tangle 1] x) =
        ArrowSpace.mk K o
          (StrandDiagram.placeLin K (vertex true) ![End.tangle 0, End.tangle 1] y) :=
    fun x y h => (Submodule.Quotient.eq _).2 (h2 (StrandDiagram.placeLin_sub_mem_span K o
      (vertex true) ![End.tangle 0, End.tangle 1] (by decide) (by decide) (by decide) h))
  have hsurj : Function.Surjective (ArrowAlgebra.mk K 2) := Ideal.Quotient.mk_surjective
  refine ⟨{ toFun := fun a => ArrowSpace.mk K o (StrandDiagram.placeLin K (vertex true)
              ![End.tangle 0, End.tangle 1] (Function.surjInv hsurj a))
            map_add' := ?_
            map_smul' := ?_ }, ?_⟩
  · intro a b
    rw [← map_add, ← map_add]
    refine hker _ _ ?_
    rw [map_add, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]
  · intro c a
    rw [RingHom.id_apply, ← map_smul, ← map_smul]
    refine hker _ _ ?_
    rw [map_smul, Function.surjInv_eq hsurj, Function.surjInv_eq hsurj]
  · intro D
    change ArrowSpace.mk K o _ = _
    have h := hker (Function.surjInv hsurj (ArrowAlgebra.of K D)) (MonoidAlgebra.single D 1)
      (Function.surjInv_eq hsurj _)
    rw [h, StrandDiagram.placeLin_apply, MonoidAlgebra.coeff_single, Finsupp.mapDomain_single]
    rfl

/-- The linear map of `exists_linearMap_vertex` on classes of combinations of diagrams. -/
theorem linearMap_vertex_mk (K : Type*) [Field K] (o : Bool)
    (φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K o)
    (hφ : ∀ D : StrandDiagram 2, φ (ArrowAlgebra.of K D) = ArrowSpace.of K o
      (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] D))
    (x : MonoidAlgebra K (StrandDiagram 2)) :
    φ (ArrowAlgebra.mk K 2 x) = ArrowSpace.mk K o (Finsupp.mapDomain
      (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb =>
    rw [map_add, map_add, ha, hb, MonoidAlgebra.coeff_add, Finsupp.mapDomain_add, map_add]
  | single D c =>
    have h1 : MonoidAlgebra.single D c = c • MonoidAlgebra.single D (1 : K) := by
      rw [MonoidAlgebra.smul_single, smul_eq_mul, mul_one]
    rw [MonoidAlgebra.coeff_single, Finsupp.mapDomain_single, h1, map_smul, map_smul]
    have h2 := hφ D
    unfold ArrowAlgebra.of ArrowSpace.of at h2
    rw [h2, ← map_smul, Finsupp.smul_single, smul_eq_mul, mul_one]

/-- The term of degree one of the value on the vertex of a v-small family of maps is a
combination of the two arrows that join the two edges merging at the vertex: the arrow from
the outer edge to the inner edge and the arrow from the inner edge to the outer edge. No
short arrow, with both ends on one edge, occurs in degree one. -/
theorem IsVSmall.degree_one (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ArrowSpace.IsVSmall K o Z) :
    ∃ c c' : K, (Z (vertexGen o).1 (vertexGen o).2 1).1 =
      c • ArrowSpace.of K o
          (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
            (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)]
            [] [()]) +
        c' • ArrowSpace.of K o
          (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.under 0], End.leg 0 2),
            (End.tangle 1, [Mark.over 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)]
            [] [()]) := by
  obtain ⟨b, D, hV⟩ := h
  obtain ⟨φ, hφ⟩ := exists_linearMap_vertex K o
  obtain ⟨x, hx1, hx2⟩ := hV 1
  have hp01 : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 0 1) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
        (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)]
        [] [()] := by
    decide
  have hp10 : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 1 0) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.under 0], End.leg 0 2),
        (End.tangle 1, [Mark.over 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)]
        [] [()] := by
    decide
  refine ⟨KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 1),
    KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 0), ?_⟩
  rw [← hx2, ← linearMap_vertex_mk K o φ hφ x, hx1, ArrowAlgebra.wheelSum_mk,
    GradedCompletion.component_one_exp,
    map_add, ArrowAlgebraSanity.wheelSum_component_one_two, zero_add,
    ArrowAlgebraSanity.upper_component_one, map_add, map_smul, map_smul,
    hφ, hφ, hp01, hp10, add_comm]

/-- A family of maps with the value `1 = e⁰` on the vertex is v-small. -/
theorem isVSmall_of_isVertexValue_one (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ArrowSpace.IsVertexValue K o Z 1) : ArrowSpace.IsVSmall K o Z := by
  refine ⟨0, 0, ?_⟩
  rw [ArrowAlgebra.wheelSum_mk, map_zero, upper_zero, add_zero, GradedCompletion.exp_zero]
  exact h

/-- A family of maps that sends the vertex to minus its skeleton is not v-small. -/
theorem not_isVSmall_neg (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ¬ArrowSpace.IsVSmall K o
      (valued K o ((-1 : K) • single K o 0 (vertex true) (of_vertex_mem K o))) := by
  intro h
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K o
  have h1 := IsVSmall.augmentation K o _ h φ hφ
  have e : (((-1 : K) • single K o 0 (vertex true) (of_vertex_mem K o)) 0).1 =
      (-1 : K) • ArrowSpace.of K o (vertex true) :=
    congrArg (fun z => (-1 : K) • z) (single_same K o 0 _ _)
  rw [valued_apply K o _ (vertexGen_fst o), e, map_smul, (hφ _).1 (by decide) (by decide),
    smul_eq_mul,
    mul_one] at h1
  have h2 : (2 : K) = 0 := by linear_combination (-1 : K) * h1
  exact two_ne_zero h2

/-- The value on the vertex of a v-small family of maps is not zero in degree zero. -/
theorem IsVSmall.ne_zero (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ArrowSpace.IsVSmall K o Z) : Z (vertexGen o).1 (vertexGen o).2 0 ≠ 0 := by
  intro h0
  obtain ⟨φ, hφ⟩ := ArrowFoamSanity.exists_augmentation K o
  have h1 := IsVSmall.augmentation K o Z h φ hφ
  rw [h0, show ((0 : ArrowSpace K o (vertexGen o).1 0)).1 = 0 from rfl, map_zero] at h1
  exact zero_ne_one h1

/-! ### A v-small value with arrows on the vertex -/

/-- The images of a list under two maps, one list after the other, are the pairs of images,
up to order. -/
theorem map_append_map_perm {α β : Type*} (f g : α → β) (l : List α) :
    (l.map f ++ l.map g).Perm (l.flatMap fun a => [f a, g a]) := by
  induction l with
  | nil => exact List.Perm.refl _
  | cons a l ih =>
    rw [List.map_cons, List.map_cons, List.flatMap_cons, List.cons_append]
    exact List.Perm.cons _ (List.perm_middle.trans (List.Perm.cons _ ih))

/-- The diagram on two strands with `m` parallel arrows from the first strand to the second:
the arrow number `i` is the `i`-th on both strands. -/
def parallelStrand (m : ℕ) : StrandDiagram 2 :=
  ⟨![(List.range m).map Sum.inl, (List.range m).map Sum.inr], by
    unfold ArrowWord.IsValid
    have he : ArrowWord.ends ![(List.range m).map (Sum.inl : ℕ → ℕ ⊕ ℕ),
        (List.range m).map Sum.inr] =
        (List.range m).map Sum.inl ++ (List.range m).map Sum.inr := by
      simp [ArrowWord.ends, List.finRange_succ]
    have hd : ArrowWord.degree ![(List.range m).map (Sum.inl : ℕ → ℕ ⊕ ℕ),
        (List.range m).map Sum.inr] = m := by
      unfold ArrowWord.degree
      rw [he]
      simp
      omega
    rw [he, hd]
    exact map_append_map_perm _ _ _⟩

/-- The diagram with `m` parallel arrows on two strands has `m` arrows. -/
theorem degree_parallelStrand (m : ℕ) : (parallelStrand m).degree = m := by
  unfold StrandDiagram.degree ArrowWord.degree
  simp [parallelStrand, ArrowWord.ends, List.finRange_succ]
  omega

/-- The diagrams with parallel arrows are the powers of the arrow from the first strand to
the second in the monoid of arrow diagrams on two strands. -/
theorem arrow_pow (m : ℕ) : (StrandDiagram.arrow (0 : Fin 2) 1) ^ m = parallelStrand m := by
  induction m with
  | zero =>
    apply Subtype.ext
    funext i
    fin_cases i <;> rfl
  | succ m ih =>
    rw [pow_succ, ih]
    have harrow : (StrandDiagram.arrow (0 : Fin 2) 1).1 = ![[Sum.inl 0], [Sum.inr 0]] := by
      decide
    have hw : (fun i => (parallelStrand m).1 i ++
        ((StrandDiagram.arrow (0 : Fin 2) 1).1 i).map
          (Sum.map (· + (parallelStrand m).degree) (· + (parallelStrand m).degree))) =
        (parallelStrand (m + 1)).1 := by
      funext i
      rw [degree_parallelStrand, harrow]
      fin_cases i <;> simp [parallelStrand, List.range_succ]
    change StrandDiagram.stack (parallelStrand m) (StrandDiagram.arrow 0 1) = _
    unfold StrandDiagram.stack
    rw [hw]
    exact dif_pos (parallelStrand (m + 1)).2

/-- Renaming the ends renames the vertex of a leg by the second map. -/
theorem map_leg (f g h : ℕ → ℕ) (v : ℕ) (l : Leg) :
    End.map f g h (End.leg v l) = End.leg (g v) l :=
  rfl

/-- A leg of a vertex is not a tangle end. -/
theorem leg_eq_tangle (v : ℕ) (l : Leg) (i : ℕ) : (End.leg v l = End.tangle i) = False :=
  eq_false (by intro h; cases h)

/-- A tangle end is not a leg of a vertex. -/
theorem tangle_eq_leg (v : ℕ) (l : Leg) (i : ℕ) : (End.tangle i = End.leg v l) = False :=
  eq_false (by intro h; cases h)

/-- The vertex at which two edges merge, with the word `wo` on the outer edge, the word `wi`
on the inner edge, no mark on the stem, and `n` arrows. -/
def vertexWords (wo wi : List Mark) (n : ℕ) : Diagram Unit :=
  Diagram.mk 3 [true] 0 [(End.tangle 0, wo, End.leg 0 2), (End.tangle 1, wi, End.leg 0 1),
    (End.leg 0 0, [], End.tangle 2)] [] (List.replicate n ())

/-- A diagram on two strands wired to the two edges that merge at the vertex: the word of
the first strand goes to the outer edge and the word of the second strand to the inner edge,
whatever the strands carry. -/
theorem rewire_wireVertex_strands (w₀ w₁ : List Mark) (n : ℕ) :
    Diagram.rewire wireVertex
        (Diagram.juxt (ArrowSanity.twoStrands w₀ w₁ n)
          (Diagram.juxt (vertex true) Diagram.empty)) =
      vertexWords w₀ w₁ n := by
  have hb : (Diagram.juxt (ArrowSanity.twoStrands w₀ w₁ n)
      (Diagram.juxt (vertex true) Diagram.empty)).boundary =
      [[false, false, true, true], [false, false, true]].flatten := by
    simp [ArrowSanity.twoStrands, Diagram.boundary, Diagram.juxt, vertex, vertexOf, vertexEdge,
      Diagram.empty, Diagram.mk, Diagram.ends, Diagram.isOut, Diagram.strandInto,
      Diagram.strands, Diagram.vertices, Diagram.caps, Diagram.loops, Diagram.chords,
      map_tangle, List.range_succ, tangle_eq_tangle, map_leg, leg_eq_tangle]
  have hw : (Diagram.ofWiring wireVertex : Diagram Unit) =
      Diagram.mk 10 [] 0 [(End.tangle 0, [], End.tangle 3), (End.tangle 1, [], End.tangle 4),
        (End.tangle 5, [], End.tangle 7), (End.tangle 6, [], End.tangle 8),
        (End.tangle 9, [], End.tangle 2)] [] [] := by
    decide
  unfold Diagram.rewire
  rw [if_pos hb, hw]
  change Diagram.contractLast 3 7 _ = _
  simp only [Diagram.contractLast]
  simp [vertexWords, ArrowSanity.twoStrands, Diagram.contract, Diagram.fuse, Diagram.mapEnds,
    Diagram.setEnds, Diagram.setStrands, Diagram.mk, Diagram.isOut, Diagram.strandInto,
    Diagram.strandFrom, Diagram.juxt, vertex, vertexOf, vertexEdge, Diagram.empty,
    Diagram.ends, Diagram.strands, Diagram.vertices, Diagram.caps, Diagram.loops,
    Diagram.chords, map_tangle, tangle_eq_tangle, Diagram.shiftDown, mark_map_id, map_leg,
    leg_eq_tangle, tangle_eq_leg]
  rfl

/-- The vertex at which two edges merge, with `m` parallel arrows from the outer edge to the
inner edge: the arrow number `i` is the `i`-th on both edges. -/
def vertexParallel (m : ℕ) : Diagram Unit :=
  vertexWords ((List.range m).map Mark.over) ((List.range m).map Mark.under) m

/-- The vertex with one arrow from the outer edge to the inner edge is the diagram of the
value of degree one on the vertex, and the vertex without arrows is the skeleton. -/
theorem vertexParallel_one :
    vertexParallel 0 = vertex true ∧
      vertexParallel 1 = Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
        (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] := by
  decide

/-- The vertex with `m` parallel arrows between the two edges that merge is a valid
diagram. -/
theorem valid_vertexParallel (m : ℕ) : (vertexParallel m).Valid := by
  have hf : ∀ f : ℕ → Mark, (∀ c, f c ≠ Mark.wen) → ∀ l : List ℕ,
      (l.map f).filter (fun x => decide (x ≠ Mark.wen)) = l.map f := by
    intro f hf l
    rw [List.filter_eq_self]
    intro x hx
    obtain ⟨c, -, rfl⟩ := List.mem_map.1 hx
    simpa using hf c
  have h1 : (vertexParallel m).strandEnds =
      [End.tangle 0, End.leg 0 2, End.tangle 1, End.leg 0 1, End.leg 0 0, End.tangle 2] := rfl
  have h2 : (vertexParallel m).skeletonEnds =
      [End.tangle 0, End.tangle 1, End.tangle 2, End.leg 0 0, End.leg 0 1, End.leg 0 2] := rfl
  have h3 : (vertexParallel m).marks =
      (List.range m).map Mark.over ++ ((List.range m).map Mark.under ++ ([] ++ [])) := rfl
  have hc : (vertexParallel m).chords.length = m := by
    simp [vertexParallel, vertexWords, Diagram.mk, Diagram.chords]
  refine ⟨?_, ?_⟩
  · rw [h1, h2]
    decide
  · rw [h3, hc, List.append_nil, List.append_nil, List.filter_append,
      hf Mark.over (fun c => Sum.inl_ne_inr), hf Mark.under (fun c => Sum.inl_ne_inr)]
    exact parallel_marks_perm m

/-- The diagram with `m` parallel arrows on two strands, wired to the two edges that merge at
the vertex, is the vertex with `m` parallel arrows from the outer edge to the inner edge. -/
theorem rewire_wireVertex_parallel (m : ℕ) :
    Diagram.rewire wireVertex
        (Diagram.juxt (parallelArrows m) (Diagram.juxt (vertex true) Diagram.empty)) =
      vertexParallel m :=
  rewire_wireVertex_strands _ _ m

/-- The vertex with `m` parallel arrows between the two edges that merge is an arrow diagram
with `m` arrows on the skeleton of the vertex, in every circuit algebra presented with the
positive crossing and this vertex among its generators: it is the diagram with `m` parallel
arrows on two strands wired to the two edges. -/
theorem vertexParallel_mem_combOn (K : Type*) [Field K] {κ γ : Type}
    (M : Diagram Bool → Diagram Bool → Prop) (u : κ → Diagram Bool → Diagram Bool)
    (G : γ → Diagram Bool) (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) (g₀ g : γ)
    (hg₀ : G g₀ = crossing true) (hg : G g = vertex true) (m : ℕ) :
    Finsupp.single (vertexParallel m) (1 : K) ∈
      ArrowSpace.combOn K (fun g => (presentedGen M u G g).1) G
        (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
        (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a (presentedGen M u G g).1 m := by
  have h0 := parallel_mem_combOn K M u G a g₀ hg₀ m
  have h1 := ArrowSpace.gen_mem_combOn K (fun g => (presentedGen M u G g).1) G
    (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
    (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a g
  rw [hg] at h1
  have hk : (presentedSig M u G).cod (Sum.inl (⟨_, _, wireVertex⟩,
      [(presentedGen M u G g₀).1, (presentedGen M u G g).1])) = (presentedGen M u G g).1 := by
    apply Subtype.ext
    change Quot.mk _ (Diagram.properOp (Diagram.rewire wireVertex)
      (Diagram.properJuxt (G g₀) (Diagram.properJuxt (G g) Diagram.empty))) = Quot.mk _ (G g)
    rw [hg₀, hg]
    have e : Diagram.properOp (Diagram.rewire wireVertex) (Diagram.properJuxt (crossing true)
        (Diagram.properJuxt (vertex true) Diagram.empty)) =
        Diagram.rewire wireVertex
          (Diagram.juxt (crossing true) (Diagram.juxt (vertex true) Diagram.empty)) := by
      decide
    rw [e]
    exact Quot.sound (Cong.of _ _ (Or.inr ⟨by decide, by decide⟩))
  rw [← rewire_wireVertex_parallel]
  exact wire_two_mem_combOn K _ _ _ _ _ wireVertex _ _ m 0 _ _ h0 h1 _ hk
    (valid_parallelArrows m) (by decide) (by
      change (Diagram.rewire wireVertex (Diagram.juxt (parallelArrows m)
        (Diagram.juxt (vertex true) Diagram.empty))).Valid
      rw [rewire_wireVertex_parallel]
      exact valid_vertexParallel m)

/-- The class of the vertex with `m` parallel arrows between the two edges that merge is an
element of degree `m` of the space of arrow diagrams on the skeleton of the vertex, for
w-tangled foams and for orientable w-tangled foams. -/
theorem of_vertexParallel_mem (K : Type*) [Field K] (o : Bool) (m : ℕ) :
    ArrowSpace.of K o (vertexParallel m) ∈
      ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) m := by
  cases o
  · exact Submodule.mem_map_of_mem (vertexParallel_mem_combOn K WRel foamAux foamGen Sum.inl
      (Sum.inl (Sum.inl true)) (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))) rfl rfl m)
  · exact Submodule.mem_map_of_mem (vertexParallel_mem_combOn K ORel ofoamAux
      (fun g => foamGen (Sum.inl g)) id (Sum.inl true)
      (Sum.inr (Sum.inl (true, true, false, false))) rfl rfl m)

/-- The diagram with `m` parallel arrows on two strands, placed on the two edges that merge
at the vertex, is the vertex with `m` parallel arrows from the outer edge to the inner
edge. -/
theorem place_vertex_parallelStrand (m : ℕ) :
    StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (parallelStrand m) =
      vertexParallel m := by
  unfold StrandDiagram.place
  rw [degree_parallelStrand]
  simp [vertexParallel, vertexWords, vertex, vertexOf, vertexEdge, Diagram.mk,
    Diagram.setStrands, Diagram.setChords, Diagram.strands, Diagram.ends, Diagram.vertices,
    Diagram.caps, Diagram.loops, Diagram.chords, parallelStrand, List.finRange_succ,
    tangle_eq_tangle, tangle_eq_leg]
  rfl

attribute [local instance] LieRing.ofAssociativeRing in
/-- The tuple `(0, x₁)`, the derivation `x₂ ↦ [x₂, x₁]`, is a tangential derivation. -/
theorem gen_zero_mem_tder (K : Type*) [Field K] :
    (![0, KV.Ass.gen 0] : Fin 2 → KV.Ass K (Fin 2)) ∈ KV.tder K 2 := by
  refine KV.mem_tder_iff.2 fun k => ?_
  fin_cases k
  · exact ⟨(KV.lie K (Fin 2)).zero_mem, map_zero _⟩
  · refine ⟨KV.gen_mem_lie 0, ?_⟩
    change KV.Ass.coeff [1] (KV.Ass.gen (0 : Fin 2) : KV.Ass K (Fin 2)) = 0
    rw [KV.Ass.coeff_gen, if_neg (by decide)]

/-- The map `u` sends the tangential derivation with tuple `(0, x₁)` to the arrow from the
first strand to the second, a homogeneous element of degree one: its only tree is this
arrow. -/
theorem upper_gen_zero (K : Type*) [Field K] :
    ArrowAlgebra.upper (⟨![0, KV.Ass.gen 0], gen_zero_mem_tder K⟩ : KV.tder K 2) 0 =
      GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1)) := by
  apply GradedCompletion.ext
  intro d
  rw [ArrowAlgebraSanity.upper_tder]
  rw [GradedCompletion.component_mk, GradedCompletion.component_ofHomogeneous]
  by_cases hd : d = 1
  · subst hd
    rw [if_pos rfl]
    simp only [Fin.sum_univ_two, ArrowAlgebraSanity.sum_fun_one, Submodule.coe_add,
      Submodule.coe_smul, Matrix.cons_val_zero, Matrix.cons_val_one, map_zero, zero_smul,
      add_zero, zero_add, List.ofFn_succ, List.ofFn_zero, KV.Ass.coeff_gen]
    have h1 : StrandDiagram.tree (1 : Fin 2) [0] = StrandDiagram.arrow 0 1 := by decide
    rw [if_pos trivial, if_neg (by decide), one_smul, zero_smul, add_zero, h1]
  · rw [if_neg hd]
    have hz : ∀ (j : Fin 2) (w : Fin d → Fin 2), KV.Ass.coeff (List.ofFn w)
        (((⟨![0, KV.Ass.gen 0], gen_zero_mem_tder K⟩ : KV.tder K 2) :
          Fin 2 → KV.Ass K (Fin 2)) j) = 0 := by
      intro j w
      fin_cases j
      · exact map_zero _
      · change KV.Ass.coeff (List.ofFn w) (KV.Ass.gen (0 : Fin 2) : KV.Ass K (Fin 2)) = 0
        rw [KV.Ass.coeff_gen, if_neg]
        intro h
        have hl := congrArg List.length h
        rw [List.length_ofFn] at hl
        exact hd hl
    simp only [hz, zero_smul, Finset.sum_const_zero]
    rfl

/-- The tree of the tangential derivation with tuple `(0, x₁)` is not zero. -/
theorem upper_gen_zero_ne_zero (K : Type*) [Field K] :
    ArrowAlgebra.upper (⟨![0, KV.Ass.gen 0], gen_zero_mem_tder K⟩ : KV.tder K 2) 0 ≠ 0 := by
  intro h
  have h1 := congrArg (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1) h
  rw [upper_gen_zero, GradedCompletion.component_ofHomogeneous_self, map_zero,
    ArrowAlgebraSanity.homogeneous_eq K _ (by decide)] at h1
  exact ArrowAlgebraSanity.of_arrow_ne_zero K h1

/-- A family of maps that sends the vertex to the exponential of the arrow from the outer
edge to the inner edge, in degree `m` the vertex with `m` parallel arrows between the two
edges that merge divided by `m!`, has, on the vertex, the value `e^a` for the arrow `a` from
the first strand to the second: the term of degree `m` of `e^a` is `a^m / m!`, and `a^m`,
the diagram with `m` parallel arrows on two strands, is placed on the two edges. -/
theorem isVertexValue_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (hZ : ∀ m, (Z (vertexGen o).1 (vertexGen o).2 m).1 = (m.factorial : K)⁻¹ •
      ArrowSpace.of K o (Diagram.mk 3 [true] 0
        [(End.tangle 0, (List.range m).map Mark.over, End.leg 0 2),
          (End.tangle 1, (List.range m).map Mark.under, End.leg 0 1),
          (End.leg 0 0, [], End.tangle 2)] [] (List.replicate m ()))) :
    ArrowSpace.IsVertexValue K o Z
      (GradedCompletion.exp
        (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1)))) := by
  intro m
  have hc : algebraMap ℚ K ((m.factorial : ℚ)⁻¹) = (m.factorial : K)⁻¹ := by
    rw [map_inv₀, map_natCast]
  refine ⟨(m.factorial : K)⁻¹ • MonoidAlgebra.single (parallelStrand m) 1, ?_, ?_⟩
  · rw [GradedCompletion.component_exp_ofHomogeneous_one, hc, map_smul,
      ArrowAlgebraSanity.homogeneous_eq K _ (by decide), ← arrow_pow]
    unfold ArrowAlgebra.of
    rw [← map_pow, MonoidAlgebra.single_pow, one_pow]
  · rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single, place_vertex_parallelStrand, map_smul, hZ m]
    rfl

/-- The diagram with `d` parallel arrows on two strands, placed on the strands `1` and `2` of
three open strands, is the diagram with `d` parallel arrows from the strand `1` to the strand
`2`. -/
theorem place_strands_parallelStrand (d : ℕ) :
    StrandDiagram.place (ArrowSpace.strands false 3)
        (fun j => End.tangle ((⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3) j)) (parallelStrand d) =
      Diagram.mk 6 [] 0 [(End.tangle 0, [], End.tangle 3),
        (End.tangle 1, (List.range d).map Mark.over, End.tangle 4),
        (End.tangle 2, (List.range d).map Mark.under, End.tangle 5)] [] (List.replicate d ()) := by
  unfold StrandDiagram.place
  rw [degree_parallelStrand]
  simp [ArrowSpace.strands, Diagram.mk,
    Diagram.setStrands, Diagram.setChords, Diagram.strands, Diagram.ends, Diagram.vertices,
    Diagram.caps, Diagram.loops, Diagram.chords, parallelStrand, List.finRange_succ,
    tangle_eq_tangle, List.range_succ]
  rfl

/-- The source's `R²³`, that is `R` on the second and third strands: for `R = e^a`, the exponential of
the arrow `a` from the first to the second of two strands, placed on the strands `1` and `2`
of three open strands, numbered from `0`, the term of degree `d` is the diagram with `d`
parallel arrows from the strand `1` to the strand `2`, divided by `d!`, and the strand `0`
carries nothing. -/
theorem isPlacedOnStrands_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ArrowSpace.IsPlacedOnStrands K o false (⟨![1, 2], by decide⟩ : Fin 2 ↪ Fin 3)
      (GradedCompletion.exp (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 1))))
      (fun d => (d.factorial : K)⁻¹ • ArrowSpace.of K o (Diagram.mk 6 [] 0
        [(End.tangle 0, [], End.tangle 3),
          (End.tangle 1, (List.range d).map Mark.over, End.tangle 4),
          (End.tangle 2, (List.range d).map Mark.under, End.tangle 5)] []
        (List.replicate d ()))) := by
  refine (isPlacedOnStrands_iff_mk K o false _ _
    (fun d => (d.factorial : K)⁻¹ • MonoidAlgebra.single (parallelStrand d) 1)
    (fun d => ?_) _).2 fun d => ?_
  · have hc : algebraMap ℚ K ((d.factorial : ℚ)⁻¹) = (d.factorial : K)⁻¹ := by
      rw [map_inv₀, map_natCast]
    rw [GradedCompletion.component_exp_ofHomogeneous_one, hc, map_smul,
      ArrowAlgebraSanity.homogeneous_eq K _ (by decide), ← arrow_pow]
    unfold ArrowAlgebra.of
    rw [← map_pow, MonoidAlgebra.single_pow, one_pow]
  · rw [MonoidAlgebra.coeff_smul, MonoidAlgebra.coeff_single, Finsupp.mapDomain_smul,
      Finsupp.mapDomain_single, place_strands_parallelStrand, map_smul]
    rfl

/-- A family of maps that sends the vertex to the exponential of the arrow from the outer
edge to the inner edge is v-small with arrows on the vertex in every degree: it has the
value `e^v` for the tree `v = u(D)` of the tangential derivation `D` with tuple `(0, x₁)`,
the arrow from the first strand to the second, and this `v` is not zero. -/
theorem isVSmall_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (hZ : ∀ m, (Z (vertexGen o).1 (vertexGen o).2 m).1 = (m.factorial : K)⁻¹ •
      ArrowSpace.of K o (Diagram.mk 3 [true] 0
        [(End.tangle 0, (List.range m).map Mark.over, End.leg 0 2),
          (End.tangle 1, (List.range m).map Mark.under, End.leg 0 1),
          (End.leg 0 0, [], End.tangle 2)] [] (List.replicate m ()))) :
    ArrowSpace.IsVSmall K o Z ∧
      ∃ D : KV.tder K 2, ArrowAlgebra.upper D 0 ≠ 0 ∧
        ArrowSpace.IsVertexValue K o Z (GradedCompletion.exp (ArrowAlgebra.upper D 0)) := by
  have h : ArrowSpace.IsVertexValue K o Z (GradedCompletion.exp (ArrowAlgebra.upper
      (⟨![0, KV.Ass.gen 0], gen_zero_mem_tder K⟩ : KV.tder K 2) 0)) := by
    rw [upper_gen_zero]
    exact isVertexValue_exp_arrow K o Z hZ
  refine ⟨⟨0, ⟨![0, KV.Ass.gen 0], gen_zero_mem_tder K⟩, ?_⟩, _, upper_gen_zero_ne_zero K,
    h⟩
  rw [ArrowAlgebra.wheelSum_mk, map_zero, zero_add]
  exact h

/-- A v-small family of maps with arrows on the vertex exists, for w-tangled foams and for
orientable w-tangled foams: the family that sends the vertex, in degree `m`, to the vertex
with `m` parallel arrows from the outer edge to the inner edge divided by `m!` is v-small,
with the value `e^v` on the vertex for a tree `v = u(D)` that is not zero. -/
theorem exists_isVSmall_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      (∀ m, (Z (vertexGen o).1 (vertexGen o).2 m).1 = (m.factorial : K)⁻¹ •
        ArrowSpace.of K o (Diagram.mk 3 [true] 0
          [(End.tangle 0, (List.range m).map Mark.over, End.leg 0 2),
            (End.tangle 1, (List.range m).map Mark.under, End.leg 0 1),
            (End.leg 0 0, [], End.tangle 2)] [] (List.replicate m ()))) ∧
        ArrowSpace.IsVSmall K o Z ∧
          ∃ D : KV.tder K 2, ArrowAlgebra.upper D 0 ≠ 0 ∧
            ArrowSpace.IsVertexValue K o Z (GradedCompletion.exp (ArrowAlgebra.upper D 0)) := by
  have hZ : ∀ m, (valued K o (fun m => (⟨(m.factorial : K)⁻¹ •
      ArrowSpace.of K o (vertexParallel m), Submodule.smul_mem _ _
        (of_vertexParallel_mem K o m)⟩ : ArrowSpace K o
          (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) m))
      (vertexGen o).1 (vertexGen o).2 m).1 = (m.factorial : K)⁻¹ •
        ArrowSpace.of K o (vertexParallel m) :=
    fun m => valued_apply K o _ (vertexGen_fst o) _ m
  exact ⟨_, hZ, isVSmall_exp_arrow K o _ hZ⟩

/-! ### A value with a short arrow on the vertex is not v-small -/

/-- The wiring diagram that joins the two strands of the single arrow into one strand, the
tail before the head, and attaches it to the outer of the two edges that merge at a vertex. -/
def wireVertexShort :
    WiringDiagram [[false, false, true, true], [false, false, true]] [false, false, true] :=
  WiringDiagram.ofList [3, 8, 9, 0, 5, 4, 7, 6, 1, 2] 0 (by decide)

/-- The short arrow on the outer edge of the vertex at which two edges merge, its tail before
its head, is an element of degree `1` of the space of arrow diagrams on the skeleton of the
vertex: it is the single arrow, its two strands joined, wired to the outer edge. -/
theorem of_vertexShort_mem (K : Type*) [Field K] (o : Bool) :
    ArrowSpace.of K o (Diagram.mk 3 [true] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()]) ∈
      ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) 1 := by
  have hd : Diagram.rewire wireVertexShort
      (Diagram.juxt (crossing ()) (Diagram.juxt (vertex true) Diagram.empty)) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] := by
    decide
  rw [← hd]
  cases o
  · have h := arrow_wire_mem_combOn K WRel foamAux foamGen Sum.inl (Sum.inl (Sum.inl true))
      (Sum.inl (Sum.inr (Sum.inl (true, true, false, false)))) rfl rfl (by decide)
      wireVertexShort (by decide) (by decide) (by decide) (by decide)
    exact Submodule.mem_map_of_mem h
  · have h := arrow_wire_mem_combOn K ORel ofoamAux (fun g => foamGen (Sum.inl g)) id
      (Sum.inl true) (Sum.inr (Sum.inl (true, true, false, false))) rfl rfl (by decide)
      wireVertexShort (by decide) (by decide) (by decide) (by decide)
    exact Submodule.mem_map_of_mem h

/-- The pair of functions on the ends of the vertex at which two edges merge that takes the
value `a` along the outer edge, the value `b` along the inner edge and the value `a + b`
along the stem: a flow on the skeleton of the vertex. -/
def vertexFlow (K : Type*) [Field K] (a b : K × K) : End → K × K :=
  fun e => if e = End.tangle 0 ∨ e = End.leg 0 2 then a
    else if e = End.tangle 1 ∨ e = End.leg 0 1 then b else a + b

open ArrowFlow in
/-- The weight of a valid diagram on the vertex at which two edges merge, without wens, for
the flow with the values `a` along the outer edge and `b` along the inner edge: the arrow
ends on the outer edge count as `a` says, a tail its first component and a head its second
one, and those on the inner edge as `b` says. -/
theorem V_vertexWords (K : Type*) [Field K] (a b : K × K) (wo wi : List Mark) (n : ℕ)
    (hv : (vertexWords wo wi n).Valid) (ho : wenCount wo = 0) (hi : wenCount wi = 0) :
    V (vertexFlow K a b) (vertexWords wo wi n) = wordWt a.1 a.2 wo * wordWt b.1 b.2 wi := by
  classical
  have t0 : vertexFlow K a b (End.tangle 0) = a := if_pos (by decide)
  have t1 : vertexFlow K a b (End.tangle 1) = b :=
    (if_neg (by decide)).trans (if_pos (by decide))
  have t2 : vertexFlow K a b (End.tangle 2) = a + b :=
    (if_neg (by decide)).trans (if_neg (by decide))
  have l0 : vertexFlow K a b (End.leg 0 0) = a + b :=
    (if_neg (by decide)).trans (if_neg (by decide))
  have l1 : vertexFlow K a b (End.leg 0 1) = b :=
    (if_neg (by decide)).trans (if_pos (by decide))
  have l2 : vertexFlow K a b (End.leg 0 2) = a := if_pos (by decide)
  have hk : KirL (vertexFlow K a b) (vertexWords wo wi n).vertices.length
      (vertexWords wo wi n).strands := by
    intro v hv'
    have hv0 : v = 0 := by
      have : (vertexWords wo wi n).vertices.length = 1 := rfl
      omega
    subst hv0
    have m0 : End.leg 0 0 ∉ (vertexWords wo wi n).strands.map (fun s => s.2.2) := by
      simp [vertexWords, Diagram.strands, Diagram.mk]
      decide
    have m1 : End.leg 0 1 ∈ (vertexWords wo wi n).strands.map (fun s => s.2.2) := by
      simp [vertexWords, Diagram.strands, Diagram.mk]
    have m2 : End.leg 0 2 ∈ (vertexWords wo wi n).strands.map (fun s => s.2.2) := by
      simp [vertexWords, Diagram.strands, Diagram.mk]
    rw [Fin.sum_univ_three, if_neg m0, if_pos m1, if_pos m2, l0, l1, l2]
    simp [add_comm]
  have hfl : SFlow (vertexFlow K a b) (vertexWords wo wi n).vertices
      (vertexWords wo wi n).strands := by
    intro s hs
    have hs' : s = (End.tangle 0, wo, End.leg 0 2) ∨ s = (End.tangle 1, wi, End.leg 0 1) ∨
        s = (End.leg 0 0, [], End.tangle 2) := by
      simpa [vertexWords, Diagram.strands, Diagram.mk] using hs
    have hvs : (vertexWords wo wi n).vertices = [true] := rfl
    rcases hs' with rfl | rfl | rfl
    · simp [chi, hvs, tau_leg, ho, t0, l2]
    · simp [chi, hvs, tau_leg, hi, t1, l1]
    · simp [chi, hvs, tau_leg, wenCount, t2, l0]
  unfold V
  rw [if_pos ⟨hv, rfl, rfl, hk, hfl⟩]
  simp [SWt, vertexWords, Diagram.strands, Diagram.vertices, Diagram.mk, t0, t1, l0]

open ArrowFlow in
/-- Over a field in which `2` is not zero, the class of the short arrow on the outer edge of
the vertex is not a combination of the two arrows that join the two edges merging at the
vertex: a flow along the outer edge and the stem gives the short arrow the weight `1` and
both arrows between the edges the weight `0`. -/
theorem of_vertexShort_ne (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0) (c c' : K) :
    ArrowSpace.of K o (Diagram.mk 3 [true] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()]) ≠
      c • ArrowSpace.of K o
          (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
            (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)]
            [] [()]) +
        c' • ArrowSpace.of K o
          (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.under 0], End.leg 0 2),
            (End.tangle 1, [Mark.over 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)]
            [] [()]) := by
  classical
  intro h
  obtain ⟨φ, hφ⟩ := exists_weight h2 o (vertexFlow K (1, 1) (0, 0))
    (cls K (vertexWords [Mark.over 0, Mark.under 0] [] 1))
  have c1 : cls K (vertexWords [Mark.over 0] [Mark.under 0] 1) =
      cls K (vertexWords [Mark.over 0, Mark.under 0] [] 1) := rfl
  have c2 : cls K (vertexWords [Mark.under 0] [Mark.over 0] 1) =
      cls K (vertexWords [Mark.over 0, Mark.under 0] [] 1) := rfl
  have h1 : φ (ArrowSpace.of K o (vertexWords [Mark.over 0, Mark.under 0] [] 1)) =
      c • φ (ArrowSpace.of K o (vertexWords [Mark.over 0] [Mark.under 0] 1)) +
        c' • φ (ArrowSpace.of K o (vertexWords [Mark.under 0] [Mark.over 0] 1)) := by
    rw [← map_smul, ← map_smul, ← map_add]
    exact congrArg φ h
  rw [hφ, hφ, hφ, if_pos rfl, if_pos c1, if_pos c2,
    V_vertexWords K _ _ _ _ _ (by decide) rfl rfl, V_vertexWords K _ _ _ _ _ (by decide) rfl rfl,
    V_vertexWords K _ _ _ _ _ (by decide) rfl rfl] at h1
  simp at h1

/-- A family of maps whose value on the vertex has, in degree one, the short arrow on the
outer edge is not v-small: the term of degree one of a v-small value is a combination of the
two arrows between the edges that merge at the vertex, and the short arrow is none. -/
theorem not_isVSmall_of_short_arrow (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : (Z (vertexGen o).1 (vertexGen o).2 1).1 =
      ArrowSpace.of K o (Diagram.mk 3 [true] 0
        [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()])) :
    ¬ArrowSpace.IsVSmall K o Z := by
  intro hZ
  obtain ⟨c, c', hc⟩ := IsVSmall.degree_one K o Z hZ
  rw [h] at hc
  exact of_vertexShort_ne K o two_ne_zero c c' hc

/-- A family of maps with the value `e^s` on the vertex, for the short arrow `s` on the first
strand, is not v-small, although `s` is primitive: the short arrows are the primitive arrow
diagrams that v-smallness excludes. -/
theorem not_isVSmall_of_isVertexValue_exp_short (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (hV : ArrowSpace.IsVertexValue K o Z
      (GradedCompletion.exp
        (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
          (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow 0 0))))) :
    ¬ArrowSpace.IsVSmall K o Z := by
  refine not_isVSmall_of_short_arrow K o Z ?_
  obtain ⟨φ, hφ⟩ := exists_linearMap_vertex K o
  obtain ⟨x, hx1, hx2⟩ := hV 1
  have hp : StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
      (StrandDiagram.arrow 0 0) =
      Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
        (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] := by
    decide
  rw [← hx2, ← linearMap_vertex_mk K o φ hφ x, hx1, GradedCompletion.component_one_exp,
    GradedCompletion.component_ofHomogeneous_self,
    ArrowAlgebraSanity.homogeneous_eq K _ (by decide), hφ, hp]

/-- The family of maps that sends the vertex to its skeleton plus, in degree one, the short
arrow on the outer edge is not v-small. -/
theorem not_isVSmall_vertex_add_short (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ¬ArrowSpace.IsVSmall K o (valued K o
      (single K o 0 (vertex true) (of_vertex_mem K o) +
        single K o 1 (Diagram.mk 3 [true] 0
          [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
            (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()])
          (of_vertexShort_mem K o))) := by
  refine not_isVSmall_of_short_arrow K o _ ?_
  rw [valued_apply K o _ (vertexGen_fst o)]
  change (single K o 0 (vertex true) (of_vertex_mem K o) 1).1 + (single K o 1 _ _ 1).1 = _
  rw [single_ne K o 0 _ _ (by decide), single_same, zero_add]

/-! ### The trees of a v-small value -/

open ArrowFlow in
/-- Over a field in which `2` is not zero, the arrow from the outer edge to the inner edge of
the vertex at which two edges merge is not zero in the space of arrow diagrams: the flow with
the value `(1, 1)` along the two edges, and `(2, 2)` along the stem, gives it the weight `1`. -/
theorem of_vertexArrow_ne_zero (K : Type*) [Field K] (o : Bool) (h2 : (2 : K) ≠ 0) :
    ArrowSpace.of K o (Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
      (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()]) ≠
        0 := by
  classical
  intro h
  obtain ⟨φ, hφ⟩ := exists_weight h2 o (vertexFlow K (1, 1) (1, 1))
    (cls K (vertexWords [Mark.over 0] [Mark.under 0] 1))
  have h1 : φ (ArrowSpace.of K o (vertexWords [Mark.over 0] [Mark.under 0] 1)) = 0 := by
    rw [show ArrowSpace.of K o (vertexWords [Mark.over 0] [Mark.under 0] 1) = 0 from h, map_zero]
  rw [hφ, if_pos rfl, V_vertexWords K _ _ _ _ _ (by decide) rfl rfl] at h1
  simp at h1

/-- **The trees are needed.** A v-small family of maps can have a term of degree one that is
not zero on the vertex: the family that sends the vertex to the exponential of the arrow from
the outer edge to the inner edge is v-small, and this arrow is not zero. The wheels have no
term of degree one, so the term comes from the tree of a tangential derivation. -/
theorem exists_isVSmall_degree_one_ne_zero (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      ArrowSpace.IsVSmall K o Z ∧ (Z (vertexGen o).1 (vertexGen o).2 1).1 ≠ 0 := by
  obtain ⟨Z, hZ, hs, -⟩ := exists_isVSmall_exp_arrow K o
  refine ⟨Z, hs, ?_⟩
  rw [hZ 1, Nat.factorial_one, Nat.cast_one, inv_one, one_smul]
  exact of_vertexArrow_ne_zero K o two_ne_zero

/-! ### The projection of arrow diagrams to the associated graded structure -/

section Multilinear

open ArrowSpace

variable (K : Type*) [Field K] (o : Bool)

/-- The disjoint union of a family of `n + 1` elements is the disjoint union of the first one
with the disjoint union of the others. -/
theorem juxtAll_ofFn_succ (n : ℕ) (v : Fin (n + 1) → Raw K o) :
    juxtAll K o (List.ofFn v) = juxt K o (v 0) (juxtAll K o (List.ofFn (Fin.tail v))) := by
  rw [List.ofFn_succ]
  rfl

/-- The disjoint union of a family of elements is additive in each of them. -/
theorem juxtAll_ofFn_update_add : ∀ (n : ℕ) (v : Fin n → Raw K o) (i : Fin n) (x y : Raw K o),
    juxtAll K o (List.ofFn (Function.update v i (x + y))) =
      juxtAll K o (List.ofFn (Function.update v i x)) +
        juxtAll K o (List.ofFn (Function.update v i y))
  | 0, _, i, _, _ => i.elim0
  | n + 1, v, i, x, y => by
    rw [juxtAll_ofFn_succ, juxtAll_ofFn_succ, juxtAll_ofFn_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.tail_update_zero, Function.update_self, map_add, LinearMap.add_apply]
    · rw [Fin.tail_update_succ, Fin.tail_update_succ, Fin.tail_update_succ,
        juxtAll_ofFn_update_add n, map_add]
      simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm]

/-- The disjoint union of a family of elements is homogeneous in each of them. -/
theorem juxtAll_ofFn_update_smul : ∀ (n : ℕ) (v : Fin n → Raw K o) (i : Fin n) (c : K)
    (x : Raw K o),
    juxtAll K o (List.ofFn (Function.update v i (c • x))) =
      c • juxtAll K o (List.ofFn (Function.update v i x))
  | 0, _, i, _, _ => i.elim0
  | n + 1, v, i, c, x => by
    rw [juxtAll_ofFn_succ, juxtAll_ofFn_succ]
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.tail_update_zero, Function.update_self, map_smul, LinearMap.smul_apply]
    · rw [Fin.tail_update_succ, Fin.tail_update_succ, juxtAll_ofFn_update_smul n, map_smul]
      simp only [Function.update_of_ne (Fin.succ_ne_zero i).symm]

/-- The disjoint union of a family of `n` elements of the space of arrow diagrams, as a
multilinear map. -/
noncomputable def juxtAllMulti (n : ℕ) :
    MultilinearMap K (fun _ : Fin n => Raw K o) (Raw K o) where
  toFun v := juxtAll K o (List.ofFn v)
  map_update_add' := by
    intro inst v i x y
    rw [Subsingleton.elim inst (instDecidableEqFin n)]
    exact juxtAll_ofFn_update_add K o n v i x y
  map_update_smul' := by
    intro inst v i c x
    rw [Subsingleton.elim inst (instDecidableEqFin n)]
    exact juxtAll_ofFn_update_smul K o n v i c x

/-- The action of a wiring diagram on `n` sequences of elements of the space of arrow
diagrams, in degree `M`, as a multilinear map. -/
noncomputable def wireMulti {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (n M : ℕ) :
    MultilinearMap K (fun _ : Fin n => ℕ → Raw K o) (Raw K o) :=
  ∑ t ∈ Finset.Nat.antidiagonalTuple n M,
    (rewire K o W).compMultilinearMap
      ((juxtAllMulti K o n).compLinearMap fun i => LinearMap.proj (t i))

/-- The multilinear map of a wiring diagram in degree `M` is its action on sequences, in
degree `M`. -/
theorem wireMulti_apply {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) (n M : ℕ) (x : Fin n → ℕ → Raw K o) :
    wireMulti K o W n M x = wire K o W x M := by
  rw [wireMulti, sum_apply]
  rfl

/-- Wiring diagrams are graded: on sequences that vanish below the degrees `mᵢ`, the term of
degree `∑ mᵢ` of the output is the action on the terms of degrees `mᵢ`. -/
theorem wire_sum_of_vanish {ins : List (List Bool)} {out : List Bool}
    (W : WiringDiagram ins out) {n : ℕ} (x : Fin n → ℕ → Raw K o) (m : Fin n → ℕ)
    (hx : ∀ i, ∀ j < m i, x i j = 0) :
    wire K o W x (∑ i, m i) = rewire K o W (juxtAll K o (List.ofFn fun i => x i (m i))) := by
  unfold wire
  rw [Finset.sum_eq_single m]
  · intro t ht htm
    rw [Finset.Nat.mem_antidiagonalTuple] at ht
    obtain ⟨i, hi⟩ : ∃ i, t i < m i := by
      by_contra hcon
      have hle : ∀ i, m i ≤ t i := fun i => not_lt.1 fun hi => hcon ⟨i, hi⟩
      exact htm (funext fun i => ((Finset.sum_eq_sum_iff_of_le fun i _ => hle i).1 ht.symm i
        (Finset.mem_univ i)).symm)
    have h0 : juxtAll K o (List.ofFn fun i => x i (t i)) = 0 :=
      (juxtAllMulti K o n).map_coord_zero (m := fun i => x i (t i)) i (hx i _ hi)
    rw [h0, map_zero]
  · intro hm
    exact (hm (Finset.Nat.mem_antidiagonalTuple.2 rfl)).elim

end Multilinear

section Projection

open ArrowSpace

variable (K : Type*) [Field K]

/-- The operations of the arrow diagrams on the skeleta of w-tangled foams are multilinear in
each degree. -/
theorem asw_op_multilinear (β : skeletonSig.Op) (M : ℕ) :
    ∃ φ : MultilinearMap K
      (fun i : Fin (skeletonSig.dom β).length =>
        ∀ j, ArrowSpace K false ((skeletonSig.dom β).get i) j)
      (ArrowSpace K false (skeletonSig.cod β) M), ∀ x, (Asw K).op β x M = φ x := by
  rcases β with D | i
  · refine ⟨((wireMulti K false D.1.2.2 D.2.length M).compLinearMap
      (fun i => LinearMap.pi fun j =>
        (part K false (D.2.get i) j).subtype ∘ₗ LinearMap.proj j)).codRestrict
          (part K false (skeletonSig.cod (Sum.inl D)) M) (fun x => ?_), fun x => ?_⟩
    · rw [MultilinearMap.compLinearMap_apply, wireMulti_apply]
      exact wire_mem_part_false K D x M
    · apply Subtype.ext
      exact (wireMulti_apply K false D.1.2.2 D.2.length M (fun i j => (x i j).1)).symm
  · refine ⟨⟨fun x => (Asw K).op (Sum.inr i) x M, ?_, ?_⟩, fun x => rfl⟩
    · intro inst x idx v w
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.2)
      subst hidx
      apply Subtype.ext
      change aux K false (Sum.inl i.1)
          (Function.update x ⟨0, Nat.zero_lt_one⟩ (v + w) ⟨0, Nat.zero_lt_one⟩ M).1 =
        aux K false (Sum.inl i.1)
            (Function.update x ⟨0, Nat.zero_lt_one⟩ v ⟨0, Nat.zero_lt_one⟩ M).1 +
          aux K false (Sum.inl i.1)
            (Function.update x ⟨0, Nat.zero_lt_one⟩ w ⟨0, Nat.zero_lt_one⟩ M).1
      rw [Function.update_self, Function.update_self, Function.update_self]
      exact map_add (aux K false (Sum.inl i.1)) _ _
    · intro inst x idx c v
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.2)
      subst hidx
      apply Subtype.ext
      change aux K false (Sum.inl i.1)
          (Function.update x ⟨0, Nat.zero_lt_one⟩ (c • v) ⟨0, Nat.zero_lt_one⟩ M).1 =
        c • aux K false (Sum.inl i.1)
          (Function.update x ⟨0, Nat.zero_lt_one⟩ v ⟨0, Nat.zero_lt_one⟩ M).1
      rw [Function.update_self, Function.update_self]
      exact map_smul (aux K false (Sum.inl i.1)) _ _

/-- The operations of the arrow diagrams on the skeleta of w-tangled foams are graded: on
sequences that vanish below the degrees `mᵢ`, the term of degree `∑ mᵢ` of the output depends
only on the terms of degrees `mᵢ`. -/
theorem asw_op_graded (β : skeletonSig.Op)
    (x : ∀ i : Fin (skeletonSig.dom β).length,
      ∀ j, ArrowSpace K false ((skeletonSig.dom β).get i) j)
    (m : Fin (skeletonSig.dom β).length → ℕ) (hx : ∀ i, ∀ j < m i, x i j = 0) :
    (Asw K).op β x (∑ i, m i) =
      (Asw K).op β (fun i => Pi.single (m i) (x i (m i))) (∑ i, m i) := by
  rcases β with D | i
  · apply Subtype.ext
    change wire K false D.1.2.2 (fun i j => (x i j).1) (∑ i, m i) =
      wire K false D.1.2.2 (fun i j =>
        ((Pi.single (m i) (x i (m i)) :
          ∀ j, ArrowSpace K false ((skeletonSig.dom (Sum.inl D)).get i) j) j).1) (∑ i, m i)
    rw [wire_sum_of_vanish K false _ _ m (fun i j hj => by rw [hx i j hj]; rfl),
      wire_sum_of_vanish K false _ _ m (fun i j hj => by
        rw [Pi.single_eq_of_ne (ne_of_lt hj)]; rfl)]
    simp only [Pi.single_eq_same]
  · apply Subtype.ext
    have hs : ∑ idx, m idx = m ⟨0, Nat.zero_lt_one⟩ := Fin.sum_univ_one m
    change aux K false (Sum.inl i.1) (x ⟨0, Nat.zero_lt_one⟩ (∑ idx, m idx)).1 =
      aux K false (Sum.inl i.1)
        ((Pi.single (m ⟨0, Nat.zero_lt_one⟩) (x ⟨0, Nat.zero_lt_one⟩ (m ⟨0, Nat.zero_lt_one⟩)) :
          ∀ j, ArrowSpace K false ((skeletonSig.dom (Sum.inr i)).get ⟨0, Nat.zero_lt_one⟩) j)
            (∑ idx, m idx)).1
    rw [hs, Pi.single_eq_same]

/-- The projection of arrow diagrams that a homomorphic expansion comes with, on the classes
of single diagrams. -/
theorem IsHomomorphicExpansion.exists_projection
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hZ : IsHomomorphicExpansion K Z) :
    ∃ π, (∀ m α (g : {g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen m α.1 //
          ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m}),
        ∃ hr, π m α (⟨ArrowSpace.of K false g.1.1, g.2⟩ : ArrowSpace K false α m) =
          wTF.gradMk K m α
            ⟨IsHomomorphicExpansion.resolution WRel foamAux foamGen K m α.1 g.1, hr⟩) ∧
      AlgStructure.IsAExpansion wTF K π Z :=
  let ⟨π, hgen, hπ⟩ := hZ.1
  ⟨π, fun m α g => hgen m α g.1 g.2, hπ⟩

/-- The projection of arrow diagrams that a homomorphic expansion comes with, on the classes
of single diagrams. -/
theorem IsHomomorphicExpansionOn.exists_projection {P : Set oSkeletonSig.2.1}
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K P Z) :
    ∃ π, (∀ m α (g : {g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
          (fun g => foamGen (Sum.inl g)) m α.1 //
            ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m}),
        ∃ hr, π m α (⟨ArrowSpace.of K true g.1.1, g.2⟩ : ArrowSpace K true α m) =
          wTFo.gradMk K m α ⟨IsHomomorphicExpansion.resolution ORel ofoamAux
            (fun g => foamGen (Sum.inl g)) K m α.1 g.1, hr⟩) ∧
      AlgStructure.IsAExpansion wTFo K π Z :=
  let ⟨π, hgen, hπ⟩ := hZ.1
  ⟨π, fun m α g => hgen m α g.1 g.2, hπ⟩

/-- **The projection of arrow diagrams to the associated graded structure of the w-tangled
foams is homomorphic**, for a homomorphic expansion `Z` (this clause of Definition 2.6 on the
candidate follows from the conditions on `Z`): for an operation, arrow diagrams `gᵢ` with
`mᵢ` arrows on the skeleta of its inputs and a combination `c` of arrow diagrams with
`∑ mᵢ` arrows on the skeleton of its output whose class is the operation applied to the
classes of the `gᵢ`, the operation applied to the combinations of foams of the `gᵢ` is the
combination `c` of combinations of foams modulo the power `∑ mᵢ + 1` of the augmentation
ideal. -/
theorem IsHomomorphicExpansion.projection_op
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (β : skeletonSig.Op)
    (m : Fin (skeletonSig.dom β).length → ℕ)
    (g : ∀ i, {g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen (m i)
        ((skeletonSig.dom β).get i).1 //
      ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false ((skeletonSig.dom β).get i) (m i)})
    (c : {g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen (∑ i, m i)
        (skeletonSig.cod β).1 //
      ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false (skeletonSig.cod β) (∑ i, m i)} →₀ K)
    (hc : (c.sum fun g x => x • (⟨ArrowSpace.of K false g.1.1, g.2⟩ :
        ArrowSpace K false (skeletonSig.cod β) (∑ i, m i))) =
      (Asw K).op β (fun i => Pi.single (m i) (⟨ArrowSpace.of K false (g i).1.1, (g i).2⟩ :
        ArrowSpace K false ((skeletonSig.dom β).get i) (m i))) (∑ i, m i)) :
    AlgStructure.AugPow wTF K (∑ i, m i + 1) (skeletonSig.cod β)
      (wTF.opLin K β (fun i =>
          IsHomomorphicExpansion.resolution WRel foamAux foamGen K (m i) _ (g i).1) -
        Finsupp.sum (N := wTF.Obj (skeletonSig.cod β) →₀ K) c fun g x =>
          x • IsHomomorphicExpansion.resolution WRel foamAux foamGen K _ _ g.1) :=
  let ⟨_, hgen, hπ⟩ := IsHomomorphicExpansion.exists_projection K hZ
  AlgStructureSanity.augPow_opLin_rep_sub_of_isHom wTF K hπ hgen (Asw K).op hZ.2.1
    (asw_op_multilinear K) (asw_op_graded K) β m g c hc

/-- The operations of the arrow diagrams on the skeleta of orientable w-tangled foams are
multilinear in each degree. -/
theorem aswo_op_multilinear (β : oSkeletonSig.Op) (M : ℕ) :
    ∃ φ : MultilinearMap K
      (fun i : Fin (oSkeletonSig.dom β).length =>
        ∀ j, ArrowSpace K true ((oSkeletonSig.dom β).get i) j)
      (ArrowSpace K true (oSkeletonSig.cod β) M), ∀ x, (Aswo K).op β x M = φ x := by
  rcases β with D | i
  · refine ⟨((wireMulti K true D.1.2.2 D.2.length M).compLinearMap
      (fun i => LinearMap.pi fun j =>
        (part K true (D.2.get i) j).subtype ∘ₗ LinearMap.proj j)).codRestrict
          (part K true (oSkeletonSig.cod (Sum.inl D)) M) (fun x => ?_), fun x => ?_⟩
    · rw [MultilinearMap.compLinearMap_apply, wireMulti_apply]
      exact wire_mem_part_true K D x M
    · apply Subtype.ext
      exact (wireMulti_apply K true D.1.2.2 D.2.length M (fun i j => (x i j).1)).symm
  · refine ⟨⟨fun x => (Aswo K).op (Sum.inr i) x M, ?_, ?_⟩, fun x => rfl⟩
    · intro inst x idx v w
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.2)
      subst hidx
      apply Subtype.ext
      change aux K true i.1
          (Function.update x ⟨0, Nat.zero_lt_one⟩ (v + w) ⟨0, Nat.zero_lt_one⟩ M).1 =
        aux K true i.1
            (Function.update x ⟨0, Nat.zero_lt_one⟩ v ⟨0, Nat.zero_lt_one⟩ M).1 +
          aux K true i.1
            (Function.update x ⟨0, Nat.zero_lt_one⟩ w ⟨0, Nat.zero_lt_one⟩ M).1
      rw [Function.update_self, Function.update_self, Function.update_self]
      exact map_add (aux K true i.1) _ _
    · intro inst x idx c v
      have hidx : idx = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (Nat.lt_one_iff.1 idx.2)
      subst hidx
      apply Subtype.ext
      change aux K true i.1
          (Function.update x ⟨0, Nat.zero_lt_one⟩ (c • v) ⟨0, Nat.zero_lt_one⟩ M).1 =
        c • aux K true i.1
          (Function.update x ⟨0, Nat.zero_lt_one⟩ v ⟨0, Nat.zero_lt_one⟩ M).1
      rw [Function.update_self, Function.update_self]
      exact map_smul (aux K true i.1) _ _

/-- The operations of the arrow diagrams on the skeleta of orientable w-tangled foams are
graded: on sequences that vanish below the degrees `mᵢ`, the term of degree `∑ mᵢ` of the
output depends only on the terms of degrees `mᵢ`. -/
theorem aswo_op_graded (β : oSkeletonSig.Op)
    (x : ∀ i : Fin (oSkeletonSig.dom β).length,
      ∀ j, ArrowSpace K true ((oSkeletonSig.dom β).get i) j)
    (m : Fin (oSkeletonSig.dom β).length → ℕ) (hx : ∀ i, ∀ j < m i, x i j = 0) :
    (Aswo K).op β x (∑ i, m i) =
      (Aswo K).op β (fun i => Pi.single (m i) (x i (m i))) (∑ i, m i) := by
  rcases β with D | i
  · apply Subtype.ext
    change wire K true D.1.2.2 (fun i j => (x i j).1) (∑ i, m i) =
      wire K true D.1.2.2 (fun i j =>
        ((Pi.single (m i) (x i (m i)) :
          ∀ j, ArrowSpace K true ((oSkeletonSig.dom (Sum.inl D)).get i) j) j).1) (∑ i, m i)
    rw [wire_sum_of_vanish K true _ _ m (fun i j hj => by rw [hx i j hj]; rfl),
      wire_sum_of_vanish K true _ _ m (fun i j hj => by
        rw [Pi.single_eq_of_ne (ne_of_lt hj)]; rfl)]
    simp only [Pi.single_eq_same]
  · apply Subtype.ext
    have hs : ∑ idx, m idx = m ⟨0, Nat.zero_lt_one⟩ := Fin.sum_univ_one m
    change aux K true i.1 (x ⟨0, Nat.zero_lt_one⟩ (∑ idx, m idx)).1 =
      aux K true i.1
        ((Pi.single (m ⟨0, Nat.zero_lt_one⟩) (x ⟨0, Nat.zero_lt_one⟩ (m ⟨0, Nat.zero_lt_one⟩)) :
          ∀ j, ArrowSpace K true ((oSkeletonSig.dom (Sum.inr i)).get ⟨0, Nat.zero_lt_one⟩) j)
            (∑ idx, m idx)).1
    rw [hs, Pi.single_eq_same]

/-- The term of degree `∑ mᵢ` of the linear extension of an expansion on one operation, applied
to the representatives of generators of degrees `mᵢ`, when the family commutes with this one
operation and the operation of the target is multilinear and graded. -/
theorem extend_opLin_rep_of_commute {S : AlgSignature} {O : AlgStructure S}
    {A : ℕ → S.Kind → Type*} [∀ m α, AddCommGroup (A m α)] [∀ m α, Module K (A m α)]
    {G : ℕ → S.Kind → Type*} {sym : ∀ m α, G m α → A m α}
    {rep : ∀ m α, G m α → (O.Obj α →₀ K)} {Z : ∀ α, O.Obj α → ∀ m, A m α}
    {π : ∀ m α, A m α →ₗ[K] O.GradPiece K m α} (h : AlgStructure.IsAExpansion O K π Z)
    (hg : ∀ m α g, ∃ hr, π m α (sym m α g) = O.gradMk K m α ⟨rep m α g, hr⟩) (β : S.Op)
    (op' : (∀ i : Fin (S.dom β).length, ∀ j, A j ((S.dom β).get i)) → ∀ j, A j (S.cod β))
    (hZ : ∀ a, Z (S.cod β) (O.op β a) = op' (fun i => Z _ (a i)))
    (hml : ∀ M, ∃ φ : MultilinearMap K
      (fun i : Fin (S.dom β).length => ∀ j, A j ((S.dom β).get i)) (A M (S.cod β)),
        ∀ x, op' x M = φ x)
    (hgr : ∀ x (m : Fin (S.dom β).length → ℕ), (∀ i, ∀ j < m i, x i j = 0) →
      op' x (∑ i, m i) = op' (fun i => Pi.single (m i) (x i (m i))) (∑ i, m i))
    (m : Fin (S.dom β).length → ℕ) (g : ∀ i, G (m i) ((S.dom β).get i)) :
    AlgStructure.extend O K Z (S.cod β) (O.opLin K β fun i => rep (m i) _ (g i)) (∑ i, m i) =
      op' (fun i => Pi.single (m i) (sym _ _ (g i))) (∑ i, m i) := by
  classical
  obtain ⟨φ, hφ⟩ := hml (∑ i, m i)
  have h1 : AlgStructure.extend O K Z (S.cod β)
      (O.opLin K β fun i => rep (m i) _ (g i)) (∑ i, m i) =
        op' (fun i j => AlgStructure.extend O K Z _ (rep (m i) _ (g i)) j) (∑ i, m i) := by
    rw [AlgStructureSanity.extend_eq_lin, AlgStructureSanity.lin_opLin, hφ]
    have h2 : (fun (i : Fin (S.dom β).length) j =>
        AlgStructure.extend O K Z _ (rep (m i) _ (g i)) j) =
        fun i => ∑ b ∈ (rep (m i) _ (g i)).support, rep (m i) _ (g i) b • Z _ b := by
      funext i j
      rw [Finset.sum_apply]
      rfl
    rw [h2, MultilinearMap.map_sum_finset]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [MultilinearMap.map_smul_univ, ← hφ]
    exact congrArg (fun z => (∏ i, rep (m i) _ (g i) (a i)) • z) (congrFun (hZ a) _)
  rw [h1, hgr _ m (fun i j hj => (h.2 (m i) _ ⟨_, (hg _ _ (g i)).choose⟩).1 j hj)]
  congr 2
  funext i
  rw [AlgStructureSanity.extend_rep O K h hg]

/-- **The projection is fixed by its values on arrow diagrams**: the arrow diagrams all of whose
resolutions are foams with the skeleton span each part, so two linear maps that send each of them
to the class of its resolution are equal. The map `π` in the definition of an expansion is that
of the source. -/
theorem projection_unique (K : Type*) [Field K] {m : ℕ} {α : oSkeletonSig.Kind}
    {π π' : ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α}
    (h : ∀ (g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
        (fun g => foamGen (Sum.inl g)) m α.1)
      (hg : ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m),
      π ⟨ArrowSpace.of K true g.1, hg⟩ = π' ⟨ArrowSpace.of K true g.1, hg⟩) : π = π' := by
  refine LinearMap.ext fun x => ?_
  obtain ⟨y, hy, hys⟩ := ArrowSpace.exists_wenFree_of_mem_part_true K α m x.2
  have hmem : ∀ d ∈ y.support, ArrowSpace.of K true d ∈ ArrowSpace.part K true α m :=
    fun d hd => (hys d hd).2.1 ▸
      (ArrowSpace.onPart_of_valid (hys d hd).1 (Or.inr (hys d hd).2.2.1)).mem_part
        (hys d hd).2.2.2
  have hx : x = ∑ d ∈ y.support.attach,
      y d.1 • (⟨ArrowSpace.of K true d.1, hmem d.1 d.2⟩ : ArrowSpace K true α m) := by
    refine Subtype.ext ?_
    rw [AddSubmonoidClass.coe_finsetSum]
    refine hy.symm.trans ?_
    rw [show ArrowSpace.mk K true y = y.sum fun d c => c • ArrowSpace.of K true d from
      ArrowSpace.map_mk_eq_sum K true LinearMap.id y, Finsupp.sum, ← Finset.sum_attach]
    rfl
  rw [hx]
  refine (map_sum π _ _).trans
    (Eq.trans (Finset.sum_congr rfl fun d _ => ?_) (map_sum π' _ _).symm)
  refine (map_smul π _ _).trans (Eq.trans ?_ (map_smul π' _ _).symm)
  exact congrArg (y d.1 • ·) (h ⟨d.1, (hys d.1 d.2).1, (hys d.1 d.2).2.1, fun S =>
    isFoamData_wTFo.resolve_on (hys d.1 d.2).1 (hys d.1 d.2).2.2.1 (hys d.1 d.2).2.2.2 S⟩
    (hmem d.1 d.2))

/-- **The projection of arrow diagrams to the associated graded structure of the orientable
w-tangled foams is homomorphic**, for a homomorphic expansion `Z`: for an operation, wenjugation
of foams without caps included, arrow diagrams `gᵢ` with `mᵢ` arrows on the skeleta of its
inputs and a combination `c` of arrow diagrams with `∑ mᵢ` arrows on the skeleton of its
output whose class is the
operation applied to the classes of the `gᵢ`, the operation applied to the combinations of
foams of the `gᵢ` is the combination `c` of combinations of foams modulo the power
`∑ mᵢ + 1` of the augmentation ideal. -/
theorem IsHomomorphicExpansionOn.projection_op {P : Set oSkeletonSig.2.1}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (β : oSkeletonSig.Op)
    (m : Fin (oSkeletonSig.dom β).length → ℕ)
    (g : ∀ i, {g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
        (fun g => foamGen (Sum.inl g)) (m i) ((oSkeletonSig.dom β).get i).1 //
      ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true ((oSkeletonSig.dom β).get i) (m i)})
    (c : {g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux
        (fun g => foamGen (Sum.inl g)) (∑ i, m i) (oSkeletonSig.cod β).1 //
      ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true (oSkeletonSig.cod β) (∑ i, m i)} →₀ K)
    (hβ : β ∈ P)
    (hc : (c.sum fun g x => x • (⟨ArrowSpace.of K true g.1.1, g.2⟩ :
        ArrowSpace K true (oSkeletonSig.cod β) (∑ i, m i))) =
      (Aswo K).op β (fun i => Pi.single (m i) (⟨ArrowSpace.of K true (g i).1.1, (g i).2⟩ :
        ArrowSpace K true ((oSkeletonSig.dom β).get i) (m i))) (∑ i, m i)) :
    AlgStructure.AugPow wTFo K (∑ i, m i + 1) (oSkeletonSig.cod β)
      (wTFo.opLin K β (fun i =>
          IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K
            (m i) _ (g i).1) -
        Finsupp.sum (N := wTFo.Obj (oSkeletonSig.cod β) →₀ K) c fun g x =>
          x • IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K
            _ _ g.1) :=
  let ⟨_, hgen, hπ⟩ := IsHomomorphicExpansionOn.exists_projection K hZ
  AlgStructureSanity.augPow_opLin_rep_sub wTFo K hπ hgen β m g c
    ((extend_opLin_rep_of_commute K hπ hgen β ((Aswo K).op β) (fun a => hZ.2 β a hβ)
      (aswo_op_multilinear K β) (aswo_op_graded K β) m g).trans hc.symm)

/-- The combination of foams of an arrow diagram with at least one arrow lies in the
augmentation ideal of the presented circuit algebra. -/
theorem augPow_one_resolution {κ γ : Type} (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool) (m : ℕ)
    (α : (presentedSig M u G).Kind)
    (g : IsHomomorphicExpansion.ArrowGen M u G (m + 1) α.1) :
    AlgStructure.AugPow (presented M u G) K 1 α
      (IsHomomorphicExpansion.resolution M u G K (m + 1) α.1 g) :=
  AlgStructure.AugPow.aug α _ (sum_resolution_succ M u G K m α.1 g)

/-- Proposition 2.7 for the w-tangled foams: for a homomorphic expansion, the projection of
arrow diagrams to the associated graded structure is injective. A combination of arrow
diagrams with `m` arrows whose combination of foams lies in `I^(m+1)` has the class zero. -/
theorem IsHomomorphicExpansion.projection_injective
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (m : ℕ) (α : skeletonSig.Kind)
    (c : {g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen m α.1 //
      ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m} →₀ K)
    (hc : AlgStructure.AugPow wTF K (m + 1) α
      (Finsupp.sum (N := wTF.Obj α →₀ K) c fun g x =>
        x • IsHomomorphicExpansion.resolution WRel foamAux foamGen K m α.1 g.1)) :
    (c.sum fun g x => x • (⟨ArrowSpace.of K false g.1.1, g.2⟩ : ArrowSpace K false α m)) = 0 :=
  let ⟨_, hgen, hπ⟩ := IsHomomorphicExpansion.exists_projection K hZ
  AlgStructureSanity.sum_sym_eq_zero wTF K hπ hgen m α c hc

/-- Proposition 2.7 for the orientable w-tangled foams: for a homomorphic expansion, the
projection of arrow diagrams to the associated graded structure is injective. -/
theorem IsHomomorphicExpansionOn.projection_injective {P : Set oSkeletonSig.2.1}
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionOn K P Z) (m : ℕ) (α : oSkeletonSig.Kind)
    (c : {g : IsHomomorphicExpansion.ArrowGen ORel ofoamAux (fun g => foamGen (Sum.inl g)) m
        α.1 // ArrowSpace.of K true g.1 ∈ ArrowSpace.part K true α m} →₀ K)
    (hc : AlgStructure.AugPow wTFo K (m + 1) α
      (Finsupp.sum (N := wTFo.Obj α →₀ K) c fun g x =>
        x • IsHomomorphicExpansion.resolution ORel ofoamAux (fun g => foamGen (Sum.inl g)) K m
          α.1 g.1)) :
    (c.sum fun g x => x • (⟨ArrowSpace.of K true g.1.1, g.2⟩ : ArrowSpace K true α m)) = 0 :=
  let ⟨_, hgen, hπ⟩ := IsHomomorphicExpansionOn.exists_projection K hZ
  AlgStructureSanity.sum_sym_eq_zero wTFo K hπ hgen m α c hc

/-- The term of degree `m` of a homomorphic expansion of w-tangled foams on `I^m` is the
projection to `I^m / I^(m+1)`, read in arrow diagrams (Definition 2.4): on a combination of
foams that is, modulo `I^(m+1)`, a combination of the combinations of foams of arrow diagrams
with `m` arrows, it is the same combination of the classes of these diagrams. -/
theorem IsHomomorphicExpansion.extend_eq_sum
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (m : ℕ) (α : skeletonSig.Kind) (f : wTF.Obj α →₀ K)
    (c : {g : IsHomomorphicExpansion.ArrowGen WRel foamAux foamGen m α.1 //
      ArrowSpace.of K false g.1 ∈ ArrowSpace.part K false α m} →₀ K)
    (hf : AlgStructure.AugPow wTF K (m + 1) α
      (f - Finsupp.sum (N := wTF.Obj α →₀ K) c fun g x =>
        x • IsHomomorphicExpansion.resolution WRel foamAux foamGen K m α.1 g.1)) :
    AlgStructure.extend wTF K Z α f m =
      c.sum fun g x => x • (⟨ArrowSpace.of K false g.1.1, g.2⟩ : ArrowSpace K false α m) :=
  let ⟨_, hgen, hπ⟩ := IsHomomorphicExpansion.exists_projection K hZ
  AlgStructureSanity.extend_eq_sum_sym wTF K hπ hgen m α f c hf

/-- A homomorphic expansion of w-tangled foams is a universal finite type invariant: a
combination of foams in `I^m` on which its term of degree `m` vanishes lies in `I^(m+1)`. -/
theorem IsHomomorphicExpansion.augPow_succ_of_extend_eq_zero
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (m : ℕ) (α : skeletonSig.Kind) (f : wTF.Obj α →₀ K)
    (hf : AlgStructure.AugPow wTF K m α f) (h0 : AlgStructure.extend wTF K Z α f m = 0) :
    AlgStructure.AugPow wTF K (m + 1) α f :=
  let ⟨_, _, hπ⟩ := hZ.1
  AlgStructureSanity.augPow_succ_of_extend_eq_zero wTF K hπ m α f hf h0

end Projection

/-! ### Group-like elements and the operations -/

/-- **Group-like elements are closed under the operations of `𝒜ˢʷ`.** The action of a wiring
diagram on group-like elements is group-like, so the group-like elements are closed under the
disjoint union and under the composition of tangles, which is their product; and the
orientation switches, the unzips and the deletions of long strands send group-like elements to
group-like elements. -/
theorem isGroupLike_op_asw (K : Type*) [Field K] (β : skeletonSig.Op)
    (x : ∀ i : Fin (skeletonSig.dom β).length, (Asw K).Obj ((skeletonSig.dom β).get i))
    (hx : ∀ i, ArrowSpace.IsGroupLike K false (x i)) :
    ArrowSpace.IsGroupLike K false ((Asw K).op β x) :=
  ArrowSpace.isGroupLike_op_asw K β x hx

/-- Group-like elements are closed under the operations of `𝒜ˢʷ` for orientable foams, where
wenjugation is one of the operations. -/
theorem isGroupLike_op_aswo (K : Type*) [Field K] (β : oSkeletonSig.Op)
    (x : ∀ i : Fin (oSkeletonSig.dom β).length, (Aswo K).Obj ((oSkeletonSig.dom β).get i))
    (hx : ∀ i, ArrowSpace.IsGroupLike K true (x i)) :
    ArrowSpace.IsGroupLike K true ((Aswo K).op β x) :=
  ArrowSpace.isGroupLike_op_aswo K β x hx

/-- The operation of `𝒜ˢʷ` that composes two tangles on two strands: the wiring diagram that
continues the strands of its first input by the strands of its second, on the skeleton of the
crossing. -/
def stackOp : skeletonSig.Op :=
  Sum.inl (⟨_, _, wireStack⟩, [genKind false (Sum.inl true), genKind false (Sum.inl true)])

/-- **The product of two group-like elements is group-like**: the composite of two group-like
elements on two strands, the first continued by the second, is group-like. -/
theorem isGroupLike_stack (K : Type*) [Field K]
    (x y : ∀ m, ArrowSpace K false (genKind false (Sum.inl true)) m)
    (hx : ArrowSpace.IsGroupLike K false x) (hy : ArrowSpace.IsGroupLike K false y) :
    ArrowSpace.IsGroupLike K false
      ((Asw K).op stackOp (Fin.cons x (Fin.cons y fun i => i.elim0))) := by
  refine isGroupLike_op_asw K stackOp _ fun i => ?_
  refine Fin.cases hx (fun j => ?_) i
  exact Fin.cases hy (fun j' => j'.elim0) j

/-- The product of the exponential of the single arrow with itself is group-like: the closure
under the product applies to a group-like element with arrows in every degree. -/
theorem exists_isGroupLike_stack_exp (K : Type*) [Field K] [CharZero K] :
    ∃ x : ∀ m, ArrowSpace K false (genKind false (Sum.inl true)) m,
      (∀ m, (x m).1 = (m.factorial : K)⁻¹ • ArrowSpace.of K false (parallelArrows m)) ∧
        ArrowSpace.IsGroupLike K false
          ((Asw K).op stackOp (Fin.cons x (Fin.cons x fun i => i.elim0))) := by
  obtain ⟨x, hx, hg⟩ := exists_isGroupLike_exp_arrow K false
  exact ⟨x, hx, isGroupLike_stack K x x hg hg⟩

/-! ### The value on the vertex is an element of the algebra on two strands -/

/-- **The value on the vertex is unique** (Lemma 4.6 of the source), for orientable foams
(`o = true`) and for w-tangled foams (`o = false`): a family of maps has at most one value on
the vertex in the completed algebra of arrow diagrams on two strands, since placing diagrams
on two strands on the two edges that merge at the vertex is injective
(`exists_injective_place_vertex`). So `V = Z(vertex)` names one element of `𝒜ˢʷ(↑₂)`. -/
theorem isVertexValue_value_unique (K : Type*) [Field K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V V' : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (h : ArrowSpace.IsVertexValue K o Z V) (h' : ArrowSpace.IsVertexValue K o Z V') :
    V = V' := by
  obtain ⟨φ, hφ, hinj⟩ := exists_injective_place_vertex K o
  refine GradedCompletion.ext fun m => ?_
  obtain ⟨x, hx1, hx2⟩ := h m
  obtain ⟨x', hx1', hx2'⟩ := h' m
  rw [← hx1, ← hx1']
  apply hinj
  rw [hφ, hφ, hx2, hx2']

/-- **Every family of maps has exactly one value on the vertex** (Lemma 4.6 of the source),
for orientable foams and for w-tangled foams: the value of the family on the vertex is, degree
by degree, the placing of an element of the algebra of arrow diagrams on two strands, and
placing is injective. So `V = Z(vertex)` is an element of `𝒜ˢʷ(↑₂)` that `Z` determines, as
the source uses it. -/
theorem existsUnique_isVertexValue (K : Type*) [Field K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) :
    ∃! V : GradedCompletion (ArrowAlgebra.degreePart K 2),
      ArrowSpace.IsVertexValue K o Z V := by
  have hex : ∃ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
      ArrowSpace.IsVertexValue K o Z V := by
    cases o
    · exact ArrowSpace.exists_isVertexValue_wen K Z
    · exact ArrowSpace.exists_isVertexValue K Z
  obtain ⟨V, hV⟩ := hex
  exact ⟨V, hV, fun V' hV' => isVertexValue_value_unique K o Z V' V hV' hV⟩

/-! ### The value on the wen is an element of the algebra on one strand -/

/-- **The value on the wen is unique** (Section 4.4 of the source): a family of maps on
w-tangled foams has at most one value on the wen in the completed algebra of arrow diagrams on
one strand, since placing diagrams on one strand after the wen is one to one
(`WFoamB.ArrowSpace.injective_of_place_wen`): the relation FR brings every arrow end past the
wen at the price of a sign, and no relation identifies two diagrams placed after the wen. So
`W = Z(wen)` names one element of `𝒜ˢʷ(↑₁)`. -/
theorem isWenValue_value_unique (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (W W' : GradedCompletion (ArrowAlgebra.degreePart K 1))
    (h : ArrowSpace.IsWenValue K Z W) (h' : ArrowSpace.IsWenValue K Z W') : W = W' :=
  ArrowSpace.isWenValue_value_unique K Z W W' h h'

/-- **Every family of maps has exactly one value on the wen** (Section 4.4 of the source): the
value of the family on the wen is, degree by degree, the placing after the wen of an element
of the algebra of arrow diagrams on one strand, and placing is one to one. So `W = Z(wen)` is
an element of `𝒜ˢʷ(↑₁)` that `Z` determines, as the source uses it. -/
theorem existsUnique_isWenValue (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) :
    ∃! W : GradedCompletion (ArrowAlgebra.degreePart K 1), ArrowSpace.IsWenValue K Z W :=
  ArrowSpace.existsUnique_isWenValue K Z

/-- v-smallness is a condition on the value on the vertex: a family of maps with the value
`V` on the vertex is v-small exactly when `V = e^{ι(b) + u(D, 0)}` for a combination `b` of
cyclic words and a tangential derivation `D`, that is when `V = e^v` for a primitive `v`
without short arrows. -/
theorem isVSmall_iff_of_isVertexValue (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (h : ArrowSpace.IsVertexValue K o Z V) :
    ArrowSpace.IsVSmall K o Z ↔ ∃ (b : KV.tr K (Fin 2)) (D : KV.tder K 2),
      V = GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0) := by
  constructor
  · rintro ⟨b, D, h'⟩
    exact ⟨b, D, isVertexValue_value_unique K o Z _ _ h h'⟩
  · rintro ⟨b, D, rfl⟩
    exact ⟨b, D, h⟩

/-- **v-smallness in the words of the source**: `Z` is v-small exactly when its value on the vertex
is `e^v` for a series `v` of primitive arrow diagrams on two strands, `Δ x = x ⊗ 1 + 1 ⊗ x` for
every term `x` of `v`, without short arrows in degree one, where `v` is a combination of the two
arrows between the strands. The wheels `ι(b)` and the trees `u(D, 0)` of the definition are all the
series of this kind. -/
theorem isVSmall_iff_primitive (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) :
    ArrowSpace.IsVSmall K o Z ↔ ∃ v : GradedCompletion (ArrowAlgebra.degreePart K 2),
      (∀ d, ∀ x : ArrowAlgebra K 2,
        x = GradedCompletion.component (ArrowAlgebra.degreePart K 2) d v →
          StrandWords.comul K 2 x = x ⊗ₜ 1 + 1 ⊗ₜ x) ∧
      GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 v ∈
        Submodule.span K {ArrowAlgebra.of K (StrandDiagram.arrow (0 : Fin 2) 1),
          ArrowAlgebra.of K (StrandDiagram.arrow (1 : Fin 2) 0)} ∧
      ArrowSpace.IsVertexValue K o Z (GradedCompletion.exp v) := by
  constructor
  · rintro ⟨b, D, h⟩
    refine ⟨_, ?_, ?_, h⟩
    · rintro d x rfl
      rw [add_comm]
      exact StrandWords.comul_of_mem_connected
        (StrandWords.component_upper_add_wheelSum_mem_connected D 0 b d)
    · rw [map_add, ArrowAlgebra.wheelSum_mk, ArrowAlgebraSanity.wheelSum_component_one_two,
        zero_add, ArrowAlgebraSanity.upper_component_one, add_comm]
      exact Submodule.mem_span_pair.2 ⟨_, _, rfl⟩
  · rintro ⟨v, hv, hs, h⟩
    obtain ⟨D, α, b, rfl⟩ := StrandWords.exists_upper_add_wheelSum fun d =>
      StrandWords.mem_connected_iff_comul.2 ⟨GradedCompletion.component_mem d v, hv d _ rfl⟩
    obtain ⟨c, c', hc⟩ := Submodule.mem_span_pair.1 hs
    have hα : α = 0 := by
      funext k
      obtain ⟨ψ, hψ⟩ := ArrowAlgebraSanity.exists_shortCoeff K k
      have hd : ∀ i : Fin 2, (StrandDiagram.arrow i i).degree = 1 := by decide
      have hl : ∀ i : Fin 2, ArrowAlgebraSanity.shortInd i (StrandDiagram.arrow (1 : Fin 2) 0) = 0 ∧
          ArrowAlgebraSanity.shortInd i (StrandDiagram.arrow (0 : Fin 2) 1) = 0 := by decide
      have hk : ∀ i j : Fin 2, ArrowAlgebraSanity.shortInd i (StrandDiagram.arrow j j) =
          if j = i then 1 else 0 := by decide
      have ho : ∀ j : Fin 2, ψ (GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
          (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
            (ArrowAlgebra.homogeneous K 1 (StrandDiagram.arrow j j)))) =
              if j = k then 1 else 0 := by
        intro j
        rw [GradedCompletion.component_ofHomogeneous_self,
          ArrowAlgebraSanity.homogeneous_eq K _ (hd j), hψ, hk]
        split_ifs <;> simp
      have h1 := congrArg ψ hc
      rw [map_add, map_add, map_smul, map_smul, hψ, hψ, (hl k).1, (hl k).2,
        ArrowAlgebraSanity.wheelSum_component_one_two, add_zero,
        ArrowAlgebraSanity.upper_eq_add_short, map_add, map_add,
        ArrowAlgebraSanity.upper_component_one, map_add, map_smul, map_smul, hψ, hψ, (hl k).1,
        (hl k).2, map_sum, map_sum] at h1
      simp only [map_smul, ho, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true, Int.cast_zero, add_zero, zero_add] at h1
      exact h1.symm
    subst hα
    exact ⟨b, D, by rwa [ArrowAlgebra.wheelSum_mk, add_comm]⟩

/-- **The wheels count for v-smallness**: some v-small family has the exponential of the wheel with
two spokes on the outer edge as its value on the vertex, and this value is not the exponential of a
tree. -/
theorem exists_isVSmall_exp_wheel (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      ArrowSpace.IsVSmall K o Z ∧ ∀ D : KV.tder K 2,
        ¬ArrowSpace.IsVertexValue K o Z (GradedCompletion.exp (ArrowAlgebra.upper D 0)) := by
  let b : KV.tr K (Fin 2) := KV.tr.mk (([0, 0] : List (Fin 2)).map KV.Ass.gen).prod
  obtain ⟨Z, hZ⟩ := exists_isVertexValue K o (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b))
  refine ⟨Z, ⟨b, 0, ?_⟩, fun D hD => ?_⟩
  · rwa [ArrowAlgebra.wheelSum_mk, upper_zero, add_zero]
  · have h := isVertexValue_value_unique K o Z _ _ hZ hD
    have h' := (StrandWords.eq_of_exp_wheelSum_mul_exp_upper_eq (D := 0) (D' := D) (α := 0)
      (α' := 0) (f := (([0, 0] : List (Fin 2)).map KV.Ass.gen).prod) (f' := 0) (by
        rw [map_zero, map_zero, upper_zero, GradedCompletion.exp_zero, mul_one, one_mul]
        exact h)).2.2 [0, 0] le_rfl
    have hc := KV.Ass.coeff_prod_map_gen (K := K) ([0, 0] : List (Fin 2)) [0, 0]
    simp [Finset.sum_range_succ] at h' hc
    exact one_ne_zero (hc.symm.trans h')

/-! ### The short arrows of the value on the vertex -/

/-- **The short arrows of `V` split off.** For a combination `b` of cyclic words, a tangential
derivation `D` and scalars `α`, the exponential of the primitive `ι(b) + u(D, α)` is the
product of `e^{u(0, α)}`, the exponential of the short arrows with the coefficients `α`, and
of `e^{ι(b) + u(D, 0)}`, the exponential of the same primitive without its short arrows. -/
theorem exp_wheelSum_add_upper (K : Type*) [Field K] [CharZero K] (b : KV.tr K (Fin 2))
    (D : KV.tder K 2) (α : Fin 2 → K) :
    GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α) =
      GradedCompletion.exp (ArrowAlgebra.upper 0 α) *
        GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0) := by
  rw [ArrowAlgebraSanity.upper_eq_add_short K D α,
    ArrowAlgebraSanity.upper_eq_add_short K 0 α, upper_zero, zero_add, ← add_assoc]
  exact ArrowAlgebra.exp_add_sum_smul_arrow_self K α
    (by rw [map_add, ArrowAlgebraSanity.wheelSum_component_zero,
      ArrowAlgebraSanity.upper_component_zero, add_zero])

/-- **The exponential of the short arrows is central**: `e^{u(0, α)}` commutes with every
element of the completed algebra of arrow diagrams on two strands. This is the source's
remark that `u(a₂)` is central in `𝒜ˢʷ(↑₂)`. -/
theorem commute_exp_upper_zero (K : Type*) [Field K] [CharZero K] (α : Fin 2 → K)
    (y : GradedCompletion (ArrowAlgebra.degreePart K 2)) :
    Commute (GradedCompletion.exp (ArrowAlgebra.upper (0 : KV.tder K 2) α)) y := by
  rw [ArrowAlgebraSanity.upper_eq_add_short K 0 α, upper_zero, zero_add]
  exact ArrowAlgebra.commute_exp_sum_smul_arrow_self K α y

/-- **The change of `V = e^v` to `V' = e^{v + a}` is not seen by conjugation.** For any
primitive `ι(b) + u(D, α)`, conjugation by its exponential is conjugation by the exponential
of `ι(b) + u(D, 0)`, the same primitive without its short arrows: the action of the value of
the vertex on arrow diagrams by conjugation, from which the tangential automorphism of a
homomorphic expansion is read, is that of a v-small value. -/
theorem exp_wheelSum_add_upper_conj (K : Type*) [Field K] [CharZero K] (b : KV.tr K (Fin 2))
    (D : KV.tder K 2) (α : Fin 2 → K) (x : GradedCompletion (ArrowAlgebra.degreePart K 2)) :
    GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α) * x *
        GradedCompletion.exp (-(ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α)) =
      GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0) * x *
        GradedCompletion.exp (-(ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0)) := by
  rw [ArrowAlgebraSanity.upper_eq_add_short K D α, ← add_assoc]
  exact ArrowAlgebra.exp_add_sum_smul_arrow_self_conj K α
    (by rw [map_add, ArrowAlgebraSanity.wheelSum_component_zero,
      ArrowAlgebraSanity.upper_component_zero, add_zero]) x

/-- **v-smallness is a normalisation.** Let the value of `Z` on the vertex be the exponential
of any primitive `ι(b) + u(D, α)`, as it is for a group-like homomorphic expansion. Then it is
`e^{u(0, α)} V₀` with `e^{u(0, α)}` central and `V₀ = e^{ι(b) + u(D, 0)}`, and every family of
maps whose value on the vertex is `V₀` is v-small. -/
theorem isVertexValue_exp_upper (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (b : KV.tr K (Fin 2)) (D : KV.tder K 2) (α : Fin 2 → K)
    (h : ArrowSpace.IsVertexValue K o Z
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α))) :
    ArrowSpace.IsVertexValue K o Z (GradedCompletion.exp (ArrowAlgebra.upper 0 α) *
        GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0)) ∧
      (∀ y, Commute (GradedCompletion.exp (ArrowAlgebra.upper (0 : KV.tder K 2) α)) y) ∧
      ∀ Z' : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
        ArrowSpace.IsVertexValue K o Z'
          (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D 0)) →
        ArrowSpace.IsVSmall K o Z' := by
  refine ⟨?_, commute_exp_upper_zero K α, fun Z' h' => ⟨b, D, h'⟩⟩
  rw [← exp_wheelSum_add_upper]
  exact h

/-! ### The homomorphic expansions, for all operations -/

/-- **The cap is its own wenjugate** (Definition 4.20): in `wTF` the cap composed with a wen at its
tangle end is the cap, by CW, and so wenjugation of the orientable foams leaves the cap as it is. -/
theorem wenjugate_cap :
    (Quot.mk _ (IsHomomorphicExpansion.withEndWens cap) : FoamClass WRel foamAux) =
        Quot.mk _ cap ∧
      (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inr ()))).1))
        (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inr ()))).2)).1 =
        (wTFo.gen (Sum.inr (Sum.inr ()))).2.1 := by
  refine ⟨(class_withEndWens cap (by decide) (by decide)).trans (congrArg _ (by decide)), ?_⟩
  change Quot.mk _ (properOp (ofoamAux (Sum.inr ())) cap) = Quot.mk _ cap
  exact congrArg _ (by decide)

/-- **Homomorphic expansions exist**: a solution of the generalized Kashiwara–Vergne problem with
even Duflo function `a` is met by a group-like, v-small expansion that commutes with all the
operations, its vertex value giving the automorphism and its cap value the function `a`. -/
theorem exists_isHomomorphicExpansionO_of_isDufloFunction {K : Type*} [Field K] [CharZero K]
    {L : KV.tder K 2} (hL : KV.IsSolution L) {a : PowerSeries K} (ha : KV.IsDufloFunction L a)
    (heven : PowerSeries.evalNegHom a = a) :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        ArrowSpace.IsVSmall K true Z ∧ Corresponds K true Z (L, a) :=
  exists_isHomomorphicExpansionO_of_evalNegHom_eq hL ha heven

/-- **A homomorphic expansion exists**, group-like and v-small, over every field of characteristic
zero. -/
theorem exists_isHomomorphicExpansionO (K : Type*) [Field K] [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionO K Z ∧ (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
        ArrowSpace.IsVSmall K true Z := by
  obtain ⟨L, a, hL, ha, -, heven⟩ := KV.exists_isSolution_even K
  obtain ⟨Z, hZ, hg, hv, -⟩ := exists_isHomomorphicExpansionO_of_evalNegHom_eq hL ha heven
  exact ⟨Z, hZ, hg, hv⟩

open ArrowSpace ArrowAlgebra GradedCompletion KV KV.Ass in
/-- **A Duflo function that is not even breaks Definition 2.5 at the cap**: some group-like, v-small
expansion commutes with the operations at positive discs, and its value on the wenjugate of the
cap is not the wenjugate of its value on the cap. -/
theorem exists_wenjugation_cap_ne (K : Type*) [Field K] [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        ∃ m, (Z _ (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inr (Sum.inr ()))).1))
            (FoamSanity.oSingle (wTFo.gen (Sum.inr (Sum.inr ()))).2)) m).1 ≠
          ArrowSpace.aux K true (Sum.inr ()) (Z _ (wTFo.gen (Sum.inr (Sum.inr ()))).2 m).1 := by
  obtain ⟨L, a, hL, ha, -, heven⟩ := KV.exists_isSolution_even K
  obtain ⟨L', hL', ha'⟩ := KV.exists_isSolution_add_monomial_three hL ha 1
  obtain ⟨Z, hZ, hg, hv, V, c, hV, hVL, hC, hc⟩ :=
    exists_isHomomorphicExpansionOn_of_isDufloFunction hL' ha'
  refine ⟨Z, hZ, hg, hv, ?_⟩
  by_contra hN
  simp only [not_exists, not_not] at hN
  obtain ⟨b, D, hb⟩ := hv
  obtain rfl := ArrowSpace.eq_of_isVertexValue hb hV
  obtain rfl : c = evalSeries ((2 : K)⁻¹ • (a + PowerSeries.monomial 3 1)) (Ass.gen (0 : Fin 1)) :=
    eq_of_two_smul_component_eq fun k => (hc k).symm.trans (by
      rw [component_evalSeries_gen, map_smul, smul_eq_mul, smul_smul, mul_inv_cancel_left₀
        (two_ne_zero' K)])
  have hC' : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
      (tailSignSeries K (fun _ => true) (exp (wheelsOfTr (tr.mk
        (evalSeries ((2 : K)⁻¹ • (a + PowerSeries.monomial 3 1)) (Ass.gen (0 : Fin 1)))))))
      (capValue K true Z) := fun m => by
    rw [component_tailSignSeries, tailSign_true_apply_of_mem (component_mem m _), map_smul, ← hC m]
    rcases Nat.even_or_odd m with h | h
    · rw [h.neg_one_pow, one_smul]
    · rw [capValue_eq_zero_of_wenjugation_cap K two_ne_zero Z hN h, smul_zero]
  rw [tailSignSeries_capExp] at hC'
  obtain ⟨hVs, hCs⟩ := hZ.series_equations hg b D _ hb hC'
  have he := evalNegHom_eq_of_isCapSeries (p := (L', a + PowerSeries.monomial 3 1)) hVL ha' hVs hCs
  have h := congrArg (PowerSeries.coeff 3) he
  have h0 := congrArg (PowerSeries.coeff 3) heven
  simp only [PowerSeries.evalNegHom, PowerSeries.coeff_rescale, map_add,
    PowerSeries.coeff_monomial_same] at h h0
  exact two_ne_zero (α := K) (by linear_combination h0 - h)

open ArrowAlgebra in
/-- **R4, (U) and (C)**: the values `V` and `C` of a group-like homomorphic expansion on the vertex
and the cap satisfy the equations that the source derives from R4, from wenjugation of the vertex
and from disc unzip. -/
theorem IsHomomorphicExpansionO.equations {K : Type*} [Field K] [CharZero K]
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x))
    {V : Series K 2} {C : Series K 1} (hV : ArrowSpace.IsVertexValue K true Z V)
    (hC : ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C
      (ArrowSpace.capValue K true Z)) :
    placeSeries K ![(0 : Fin 3), 1] (by decide) V *
          cableSeries K ![(0 : Fin 2), 0, 1] (crossingSeries K true) =
        placeSeries K ![(1 : Fin 3), 2] (by decide) (crossingSeries K true) *
          placeSeries K ![(0 : Fin 3), 2] (by decide) (crossingSeries K true) *
            placeSeries K ![(0 : Fin 3), 1] (by decide) V ∧
      V * switchSeries K (fun _ => true) (tailSignSeries K (fun _ => true) V) = 1 ∧
      ∀ m, GradedCompletion.component (degreePart K 2) m
        (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
          placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2 :=
  have h := IsHomomorphicExpansionO.toOn K capFreeWenjugationPositiveDiscOperations hZ
  ⟨h.vertex_r4 wiring_mem_capFreeWenjugationPositiveDiscOperations (fun _ => hg _ _) hV,
    h.unitary_of_isVertexValue hV, h.capEquation_of_isVertexValue hV hC⟩

/-- **Which expansions are homomorphic**: among the group-like, v-small expansions that commute with
the operations at positive discs, those with an even Duflo function. -/
theorem isHomomorphicExpansionO_iff_even {K : Type*} [Field K] [CharZero K]
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    {p : KV.tder K 2 × PowerSeries K} (h : Corresponds K true Z p) (hL : KV.IsSolution p.1)
    (ha : KV.IsDufloFunction p.1 p.2)
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) (hv : ArrowSpace.IsVSmall K true Z) :
    IsHomomorphicExpansionO K Z ↔ PowerSeries.evalNegHom p.2 = p.2 :=
  h.isHomomorphicExpansionO_iff hL ha hZ hg hv

/-- **Theorem 4.23 and the homomorphic expansions**: the group-like, v-small expansions that commute
with the operations in `capFreeWenjugationPositiveDiscOperations` correspond to all the solutions
`(F, a)` of the Kashiwara–Vergne problem, with the odd part of `a` free, and such an expansion
commutes with all the operations exactly if `a` is even. -/
theorem exists_equiv_allSolutions (K : Type*) [Field K] [CharZero K] :
    ∃ e : {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m //
          IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
            (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z} ≃
        {p : KV.tder K 2 × PowerSeries K // KV.IsSolution p.1 ∧ KV.IsDufloFunction p.1 p.2 ∧
          PowerSeries.coeff 0 p.2 = 0 ∧ PowerSeries.coeff 1 p.2 = 0},
      ∀ Z, Corresponds K true Z.1 (e Z).1 ∧
        (IsHomomorphicExpansionO K Z.1 ↔ PowerSeries.evalNegHom (e Z).1.2 = (e Z).1.2) := by
  obtain ⟨e, he⟩ := exists_equiv_solutions (K := K)
    fun hL _ ha => exists_isHomomorphicExpansionOn_of_isDufloFunction hL ha
  exact ⟨e, fun Z => ⟨he Z, isHomomorphicExpansionO_iff_even (he Z) (e Z).2.1 (e Z).2.2.1 Z.2.1
    Z.2.2.1 Z.2.2.2⟩⟩

/-- The values of a homomorphic expansion of orientable w-tangled foams on the positive
crossing and on two strands without crossing agree in degree zero, and in degree one they
differ by the single arrow from the over strand to the under strand. -/
theorem IsHomomorphicExpansionO.crossing_sub_strands (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) :
    Z _ (wTFo.gen (Sum.inl true)).2 0 = Z _ t 0 ∧
      (Z _ (wTFo.gen (Sum.inl true)).2 1 - Z _ t 1).1 = ArrowSpace.of K true (crossing ()) :=
  IsHomomorphicExpansionOn.crossing_sub_strands K Z
    (IsHomomorphicExpansionO.toOn K Set.univ hZ) t ht

/-- Wenjugation changes the sign of the single arrow: the values of a homomorphic expansion
of orientable w-tangled foams on the wenjugate of the positive crossing, which is the
negative crossing, and on the wenjugate of two strands without crossing differ in degree one
by minus the arrow from the over strand to the under strand. -/
theorem IsHomomorphicExpansionO.wenjugate_crossing_sub_strands (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []))
    (a b : ∀ i : Fin [(wTFo.gen (Sum.inl true)).1].length,
      wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i))
    (ha : a ⟨0, Nat.zero_lt_one⟩ = (wTFo.gen (Sum.inl true)).2)
    (hb : b ⟨0, Nat.zero_lt_one⟩ = t) :
    (Z _ (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inl true)).1)) a) 1 -
        Z _ (wTFo.op (Sum.inr (Sum.inr (), (wTFo.gen (Sum.inl true)).1)) b) 1).1 =
      -ArrowSpace.of K true (crossing ()) :=
  IsHomomorphicExpansionOn.wenjugate_crossing_sub_strands K (Set.subset_univ _) Z
    (IsHomomorphicExpansionO.toOn K Set.univ hZ) t ht a b ha hb

/-- The orientation switch changes the sign of the single arrow, for orientable foams: the
values of a homomorphic expansion of orientable w-tangled foams on the positive crossing with
its over strand reversed and on two strands without crossing with the same strand reversed
differ in degree one by minus the arrow from the reversed strand to the other strand. -/
theorem IsHomomorphicExpansionO.switch_crossing_sub_strands (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] []))
    (a b : ∀ i : Fin [(wTFo.gen (Sum.inl true)).1].length,
      wTFo.Obj ([(wTFo.gen (Sum.inl true)).1].get i))
    (ha : a ⟨0, Nat.zero_lt_one⟩ = (wTFo.gen (Sum.inl true)).2)
    (hb : b ⟨0, Nat.zero_lt_one⟩ = t) :
    (Z _ (wTFo.op
          (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), (wTFo.gen (Sum.inl true)).1)) a) 1 -
        Z _ (wTFo.op
          (Sum.inr (Sum.inl (Sum.inl (End.tangle 0)), (wTFo.gen (Sum.inl true)).1)) b) 1).1 =
      -ArrowSpace.of K true (Diagram.mk 4 [] 0 [(End.tangle 2, [Mark.over 0], End.tangle 0),
        (End.tangle 1, [Mark.under 0], End.tangle 3)] [] [()]) :=
  IsHomomorphicExpansionOn.switch_crossing_sub_strands K (Set.subset_univ _) Z
    (IsHomomorphicExpansionO.toOn K Set.univ hZ) t ht a b ha hb

/-- Deleting a strand of the crossing, for orientable foams: the deletion of the over strand
sends the terms of every degree of the values of a homomorphic expansion of orientable
w-tangled foams on the positive crossing and on two strands without crossing to the same
element. -/
theorem IsHomomorphicExpansionO.delete_crossing (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (t : wTFo.Obj (wTFo.gen (Sum.inl true)).1)
    (ht : t.1 = Quot.mk _
      (Diagram.mk 4 [] 0 [(End.tangle 0, [], End.tangle 2),
        (End.tangle 1, [], End.tangle 3)] [] [])) (m : ℕ) :
    ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inr (End.tangle 0))))
        (Z _ (wTFo.gen (Sum.inl true)).2 m).1 =
      ArrowSpace.aux K true (Sum.inl (Sum.inr (Sum.inr (End.tangle 0)))) (Z _ t m).1 :=
  IsHomomorphicExpansionOn.delete_crossing K (Set.subset_univ _) Z
    (IsHomomorphicExpansionO.toOn K Set.univ hZ) t ht m

/-- Two homomorphic expansions of orientable w-tangled foams with the same values on the
generators are equal. -/
theorem IsHomomorphicExpansionO.ext (K : Type*) [Field K]
    (Z Z' : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (hZ' : IsHomomorphicExpansionO K Z')
    (hgen : ∀ g, Z _ (wTFo.gen g).2 = Z' _ (wTFo.gen g).2) : Z = Z' :=
  IsHomomorphicExpansionOn.ext K Z Z' (IsHomomorphicExpansionO.toOn K Set.univ hZ)
    (IsHomomorphicExpansionO.toOn K Set.univ hZ') (fun _ _ => Set.mem_univ _) hgen

/-- The value on the cap of a homomorphic expansion of orientable w-tangled foams starts with
the skeleton of the cap: its term of degree zero is that of the unit of `𝒜ˢʷ(↑₁)` placed on
the capped strand. -/
theorem IsHomomorphicExpansionO.capValue_zero (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) :
    ArrowSpace.capValue K true Z 0 = ArrowSpace.of K true cap ∧
      ∀ y, ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) 1 y →
        ArrowSpace.capValue K true Z 0 = y 0 :=
  IsHomomorphicExpansionOn.capValue_zero K Z (IsHomomorphicExpansionO.toOn K Set.univ hZ)

/-- A homomorphic expansion of orientable w-tangled foams commutes with the auxiliary
operations: the orientation switch (`i = Sum.inl (Sum.inl ε)`), the unzip
(`i = Sum.inl (Sum.inr (Sum.inl ε))`) and the deletion of a long strand
(`i = Sum.inl (Sum.inr (Sum.inr ε))`) at an end `ε` of an edge, and wenjugation
(`i = Sum.inr ()`). -/
theorem IsHomomorphicExpansionO.aux (K : Type*) [Field K]
    (Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m)
    (hZ : IsHomomorphicExpansionO K Z) (i : (End ⊕ End ⊕ End) ⊕ Unit) (β : oSkeletonSig.Kind)
    (a : ∀ j : Fin [β].length, wTFo.Obj ([β].get j)) (m : ℕ) :
    (Z _ (wTFo.op (Sum.inr (i, β)) a) m).1 =
      ArrowSpace.aux K true i (Z β (a ⟨0, Nat.zero_lt_one⟩) m).1 :=
  congrArg Subtype.val (congrFun (hZ.2 (Sum.inr (i, β)) a) m)

open AlgStructure AlgStructureSanity in
/-- The projection of an expansion on a set of operations commutes with the auxiliary operations
of that set, as the candidate's projection of Definition 2.6 is to: if `a` projects to the class
of `f`, the operation applied to `a` projects to the class of the operation applied to `f`. -/
theorem IsHomomorphicExpansionOn.pi_aux (K : Type*) [Field K] {P : Set oSkeletonSig.2.1}
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K P Z)
    {π : ∀ m α, ArrowSpace K true α m →ₗ[K] wTFo.GradPiece K m α}
    (hπ : IsAExpansion wTFo K π Z)
    (i : ((End ⊕ End ⊕ End) ⊕ Unit) × oSkeletonSig.Kind)
    (hi : (Sum.inr i : oSkeletonSig.Op) ∈ P) (m : ℕ)
    (f : ∀ j : Fin (oSkeletonSig.dom (Sum.inr i)).length,
      wTFo.augSubmodule K m ((oSkeletonSig.dom (Sum.inr i)).get j))
    (a : ArrowSpace K true i.2 m)
    (hf : π m i.2 a = wTFo.gradMk K m i.2 (f ⟨0, Nat.zero_lt_one⟩)) :
    ∃ h : wTFo.opLin K (Sum.inr i) (fun j => (f j).1) ∈
        wTFo.augSubmodule K m (oSkeletonSig.cod (Sum.inr i)),
      π m _ ⟨ArrowSpace.aux K true i.1 a.1, ArrowSpace.aux_mem_part_true K i a⟩ =
        wTFo.gradMk K m _ ⟨_, h⟩ := by
  classical
  have h : wTFo.opLin K (Sum.inr i) (fun j => (f j).1) ∈
      wTFo.augSubmodule K m (oSkeletonSig.cod (Sum.inr i)) := by
    have := AugPow.op (O := wTFo) (k := K) (Sum.inr i) (fun _ => m) _ (fun j => (f j).2)
    have hm : ∑ _j : Fin (oSkeletonSig.dom (Sum.inr i)).length, m = m := Fin.sum_univ_one _
    rw [hm] at this
    exact this
  refine ⟨h, ?_⟩
  rw [← pi_extend wTFo K hπ m _ ⟨_, h⟩]
  congr 1
  apply Subtype.ext
  have hv : (extend wTFo K Z i.2 (f ⟨0, Nat.zero_lt_one⟩).1 m) = a :=
    (hπ.2 m i.2 (f ⟨0, Nat.zero_lt_one⟩)).2 a hf
  rw [← hv]
  let F := (f ⟨0, Nat.zero_lt_one⟩).1
  change ArrowSpace.aux K true i.1 ((F.sum fun b c => c • Z i.2 b m).1) = _
  have hop : ∀ b : ∀ j : Fin (oSkeletonSig.dom (Sum.inr i)).length,
      wTFo.Obj ((oSkeletonSig.dom (Sum.inr i)).get j),
      (Z _ (wTFo.op (Sum.inr i) b) m).1 =
        ArrowSpace.aux K true i.1 (Z i.2 (b ⟨0, Nat.zero_lt_one⟩) m).1 := fun b =>
    congrArg Subtype.val (congrFun (hZ.2 (Sum.inr i) b hi) m)
  rw [extend_eq_lin]
  erw [lin_opLin]
  rw [Finsupp.sum]
  erw [AddSubmonoidClass.coe_finsetSum, map_sum, AddSubmonoidClass.coe_finsetSum]
  refine Finset.sum_bij' (fun b _ => Fin.cons b finZeroElim) (fun g _ => g ⟨0, Nat.zero_lt_one⟩)
    ?_ ?_ ?_ ?_ ?_
  · intro b hb
    refine Fintype.mem_piFinset.2 fun j => ?_
    match j with
    | ⟨0, _⟩ => exact hb
  · intro g hg
    exact Fintype.mem_piFinset.1 hg ⟨0, Nat.zero_lt_one⟩
  · intro b _
    rfl
  · intro g _
    funext j
    match j with
    | ⟨0, _⟩ => rfl
  · intro b _
    refine (congrArg (ArrowSpace.aux K true i.1) (Submodule.coe_smul _ _)).trans
      ((map_smul _ _ _).trans (Eq.trans ?_ (Submodule.coe_smul _ _).symm))
    refine congrArg₂ (fun c x => c • x) ?_ (hop (Fin.cons (α := fun j =>
      wTFo.Obj ((oSkeletonSig.dom (Sum.inr i)).get j)) b finZeroElim)).symm
    exact (Fin.prod_univ_one (fun j : Fin 1 => (f j).1 (Fin.cons (α := fun j =>
      wTFo.Obj ((oSkeletonSig.dom (Sum.inr i)).get j)) b finZeroElim j))).symm

/-! ### The values on the cap and on the negative vertex -/

section GeneratorValues

open ArrowSpace

variable (K : Type*) [Field K] [CharZero K]

/-- On the cap of orientable foams a group-like homomorphic expansion is the exponential of a
series of wheels, and its wheels of odd length add nothing: every term of odd degree vanishes, in
degree one as well. -/
theorem IsHomomorphicExpansionO.capValue_exp_wheels
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionO K Z) (hg : ∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) :
    capValue K true Z 1 = 0 ∧ (∀ k, capValue K true Z (2 * k + 1) = 0) ∧
      ∃ c : KV.Ass K (Fin 1), IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
        (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk c))) (capValue K true Z) :=
  ⟨IsHomomorphicExpansionO.capValue_odd K two_ne_zero Z hZ odd_one,
    fun k => IsHomomorphicExpansionO.capValue_odd K two_ne_zero Z hZ ⟨k, rfl⟩,
    IsGroupLike.exists_isPlacedOnStrands_exp_wheelSum isOnSkeleton_capGen (hg _ _)⟩

/-- On the cap of foams with wens a group-like family is the exponential of a series of wheels on
the capped strand. -/
theorem capValue_wTF_exp_wheels
    {Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m}
    (hg : ∀ α x, ArrowSpace.IsGroupLike K false (Z α x)) :
    ∃ c : KV.Ass K (Fin 1), IsPlacedOnStrands K false true (Function.Embedding.refl (Fin 1))
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk c))) (capValue K false Z) :=
  WFoamB.IsHomomorphicExpansion.exists_isPlacedOnStrands_capValue hg

/-- With the operations at positive discs the value on the negative vertex is fixed by that on the
positive one: some two-sided inverse of `V` is drawn on its two edges, outer edge first. -/
theorem IsHomomorphicExpansionOn.negativeVertex_inverse
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    {V : ArrowAlgebra.Series K 2} (hV : IsVertexValue K true Z V) :
    ∃ W, (V * W = 1 ∧ W * V = 1) ∧
      IsPlaced K true (WFoamB.vertex false) ![End.leg 0 2, End.leg 0 1] W
        (Z _ (wTFo.gen (Sum.inr (Sum.inl (false, false, true, true)))).2) :=
  let ⟨W, h₁, h₂, h₃⟩ := hZ.exists_isPlaced_negativeVertex hV
  ⟨W, ⟨h₁, h₂⟩, h₃⟩

open ArrowAlgebra in
/-- Disc unzip at a positive vertex gives the cap equation: modulo what the two caps kill, `V`
times the cabled value of the cap is the product of the two values on the single capped strands. -/
theorem IsHomomorphicExpansionOn.capEquation_positiveDisc
    {Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (hZ : IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z)
    {V : Series K 2} {C : Series K 1} (hV : IsVertexValue K true Z V)
    (hC : IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1)) C (capValue K true Z))
    (m : ℕ) :
    GradedCompletion.component (degreePart K 2) m
      (V * cableSeries K (fun _ : Fin 2 => (0 : Fin 1)) C -
        placeSeries K ![0] (by decide) C * placeSeries K ![1] (by decide) C) ∈ capKilled K 2 :=
  hZ.capEquation_of_isVertexValue hV hC m

open ArrowAlgebra in
/-- Disc unzip at a positive vertex is the same as the cap equation: given exponentials `V` of a
v-small series with R4 and unitarity and `C` of wheels, they are the values on vertex and cap of
some group-like expansion at positive discs exactly when `(V, C)` is a cap series. -/
theorem isCapSeries_iff_exists_expansion {b : KV.tr K (Fin 2)} {D : KV.tder K 2}
    {c : KV.Ass K (Fin 1)}
    (hV : IsVertexSeries (GradedCompletion.exp (wheelsOfTr b + upper D 0))) :
    IsCapSeries (GradedCompletion.exp (wheelsOfTr b + upper D 0))
        (GradedCompletion.exp (wheelsOfTr (KV.tr.mk c))) ↔
      ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧
          IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
          IsVertexValue K true Z (GradedCompletion.exp (wheelsOfTr b + upper D 0)) ∧
          IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
            (GradedCompletion.exp (wheelsOfTr (KV.tr.mk c))) (capValue K true Z) :=
  ⟨fun h => let ⟨Z, hZ, hg, hv, hc⟩ := exists_isHomomorphicExpansionOn_of_isCapSeries hV h
    ⟨Z, hg, hZ, hv, hc⟩,
    fun ⟨_, _, hZ, hv, hc⟩ => hZ.isCapSeries_of_isVertexValue hv hc⟩

/-- Taking positive discs is a choice of convention: with the discs at the other vertices every
solution is still met, with the Duflo function evaluated at `-x` on the cap. -/
theorem exists_negativeDiscs_corresponds {L : KV.tder K 2} (hL : KV.IsSolution L)
    {a : PowerSeries K} (ha : KV.IsDufloFunction L a) :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K
          {β | (∀ s, β = Sum.inr (Sum.inr (), s) → IsCapFree s) ∧
            ∀ ε s, β = Sum.inr (Sum.inl (Sum.inr (Sum.inl ε)), s) →
              ∀ (d : Diagram Bool) (v c : ℕ) (w : List Mark), s.1 = Quot.mk _ d → d.Valid →
                Mark.wen ∉ d.marks → ε = End.leg v 0 →
                ((End.leg v 0, w, End.cap c) ∈ d.strands ∨
                  (End.cap c, w, End.leg v 0) ∈ d.strands) →
                d.vertices.getD v true = false} Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        Corresponds K true Z (L, PowerSeries.evalNegHom a) :=
  exists_isHomomorphicExpansionOn_negativeDiscs hL ha

end GeneratorValues

/-! ### The sign between the cap and the Duflo function -/

open StrandDiagram in
/-- The wheel with two spokes on one strand, expanded by STU at either spoke: the head of the
tree of the other spoke and the cycle edge, below and above the tail. -/
theorem wheelSum_two_spokes (K : Type*) [Field K] [CharZero K] :
    (GradedCompletion.component (ArrowAlgebra.degreePart K 1) 2
        (ArrowAlgebra.wheelsOfTr (KV.tr.mk (KV.Ass.gen (0 : Fin 1) * KV.Ass.gen 0))) :
        ArrowAlgebra K 1) =
      ArrowAlgebra.of K (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]]) -
        ArrowAlgebra.of K (ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]]) -
        ArrowAlgebra.of K (ofWord ![[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]]) +
        ArrowAlgebra.of K (ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]]) := by
  rw [ArrowAlgebraSanity.wheelSum_mk_component, Fintype.sum_unique]
  have hw : List.ofFn (default : Fin 2 → Fin 1) = [0, 0] := by decide
  have ht : wheelTerms ([0, 0] : List (Fin 1)) =
      [(1, ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]])] := by decide
  rw [hw, ArrowAlgebraSanity.coe_sum_homogeneous K _ (by rw [ht]; decide), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.rotate_zero, show ([0, 0] : List (Fin 1)).rotate 1 = [0, 0] from rfl,
    ArrowAlgebraSanity.coeff_gen_mul_gen, if_true]
  norm_num
  abel

open StrandDiagram in
/-- In every v-small, group-like homomorphic expansion of w-tangled foams the value of the cap in
degree two is `1/96` of the wheel with two spokes, written out by STU on the capped strand, and
every Duflo function of a solution has `1/48` there. So with these signs of the
wheels `a = 2c`, and `a = -2c` is impossible. -/
theorem capValue_two (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace ℚ false α m)
    (hZ : IsHomomorphicExpansion ℚ Z) (hg : ∀ α x, ArrowSpace.IsGroupLike ℚ false (Z α x))
    (hv : ArrowSpace.IsVSmall ℚ false Z) :
    ArrowSpace.capValue ℚ false Z 2 =
        (1 / 96 : ℚ) • ArrowSpace.placeMap ℚ false (ArrowSpace.strands true 1)
          (fun j => End.tangle ((Function.Embedding.refl (Fin 1)) j))
          (ArrowSpace.valid_strands true 1) (ArrowSpace.bare_strands true 1)
          (ArrowSpace.strands_start true (Function.Embedding.refl (Fin 1)))
          (ArrowAlgebra.of ℚ (ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]]) -
            ArrowAlgebra.of ℚ (ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]]) -
            ArrowAlgebra.of ℚ (ofWord ![[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]]) +
            ArrowAlgebra.of ℚ (ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]])) ∧
      ∀ (u : KV.tder ℚ 2) (a : PowerSeries ℚ), KV.IsSolution u → KV.IsDufloFunction u a →
        PowerSeries.coeff 2 a = 1 / 48 := by
  obtain ⟨p, hp, hs, ha, -, -⟩ := hZ.exists_corresponds_solution hg hv
  have h48 : PowerSeries.coeff 2 p.2 = 1 / 48 := KV.coeff_two_of_isDufloFunction hs.1 ha
  refine ⟨?_, fun u a hu ha' => KV.coeff_two_of_isDufloFunction hu.1 ha'⟩
  obtain ⟨V, c, -, -, hC, hc⟩ := hp
  have h1 : GradedCompletion.component (ArrowAlgebra.degreePart ℚ 1) 1
      (ArrowAlgebra.wheelsOfTr (KV.tr.mk c)) = 0 :=
    (ArrowAlgebraSanity.wheelSum_component_one ℚ _).2
  have h0 : GradedCompletion.component (ArrowAlgebra.degreePart ℚ 1) 0
      (ArrowAlgebra.wheelsOfTr (KV.tr.mk c)) = 0 :=
    ArrowAlgebraSanity.wheelSum_component_zero ℚ _
  have hk : KV.Ass.coeff [(0 : Fin 1), 0] c = 1 / 96 := by
    have e := hc 2
    rw [h48] at e
    have hb : (FreeAlgebra.basisFreeMonoid ℚ (Fin 1)).repr
        (FreeAlgebra.ι ℚ (0 : Fin 1) ^ 2) (FreeMonoid.ofList [0, 0]) = 1 := by
      have : FreeAlgebra.basisFreeMonoid ℚ (Fin 1) (FreeMonoid.ofList [0, 0]) =
          FreeAlgebra.ι ℚ (0 : Fin 1) ^ 2 := by
        simp [FreeAlgebra.basisFreeMonoid, pow_two, FreeAlgebra.equivMonoidAlgebraFreeMonoid]
      rw [← this, Module.Basis.repr_self, Finsupp.single_eq_same]
    have e' := congrArg (fun f => (FreeAlgebra.basisFreeMonoid ℚ (Fin 1)).repr f
      (FreeMonoid.ofList [0, 0])) e
    simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, hb, mul_one] at e'
    rw [KV.Ass.coeff_eq_repr_component]
    change _ = (1 / 96 : ℚ)
    simp only [List.length_cons, List.length_nil, zero_add]
    linarith
  rw [hC 2]
  erw [GradedCompletion.component_two_exp h0]
  rw [h1, mul_zero, smul_zero, add_zero,
    ArrowAlgebraSanity.wheelSum_mk_component, Fintype.sum_unique]
  have hw : List.ofFn (default : Fin 2 → Fin 1) = [0, 0] := by decide
  have ht : wheelTerms ([0, 0] : List (Fin 1)) =
      [(1, ofWord ![[Sum.inl 0, Sum.inr 0, Sum.inr 1, Sum.inl 1]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]]),
        (-1, ofWord ![[Sum.inl 0, Sum.inr 1, Sum.inr 0, Sum.inl 1]]),
        (1, ofWord ![[Sum.inl 0, Sum.inl 1, Sum.inr 1, Sum.inr 0]])] := by decide
  rw [hw, ArrowAlgebraSanity.coe_sum_homogeneous ℚ _ (by rw [ht]; decide), ht]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Int.cast_one, one_smul,
    Int.cast_neg, neg_smul, add_zero, Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    List.rotate_zero, show ([0, 0] : List (Fin 1)).rotate 1 = [0, 0] from rfl, hk]
  rw [← map_smul]
  congr 1
  norm_num
  module

/-- **An expansion exists on which the cap has the source's value**: there is a group-like,
v-small expansion at positive discs, its value on the cap starts with the bare capped strand and
is the exponential of a series of wheels on it. -/
theorem exists_expansion_capValue (K : Type*) [Field K] [CharZero K] :
    ∃ Z : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m,
      IsHomomorphicExpansionOn K capFreeWenjugationPositiveDiscOperations Z ∧
        (∀ α x, ArrowSpace.IsGroupLike K true (Z α x)) ∧ ArrowSpace.IsVSmall K true Z ∧
        ArrowSpace.capValue K true Z 0 = ArrowSpace.of K true cap ∧
        ∃ c : KV.Ass K (Fin 1),
          ArrowSpace.IsPlacedOnStrands K true true (Function.Embedding.refl (Fin 1))
            (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr (KV.tr.mk c)))
            (ArrowSpace.capValue K true Z) := by
  obtain ⟨L, a, hL, ha, -, -⟩ := KV.exists_isSolution_even K
  obtain ⟨Z, hZ, hg, hv, V, c, -, -, hC, -⟩ :=
    exists_isHomomorphicExpansionOn_of_isDufloFunction hL ha
  exact ⟨Z, hZ, hg, hv, (IsHomomorphicExpansionOn.capValue_zero K Z hZ).1, c, hC⟩

end ExpansionSanity

end WFoamB
