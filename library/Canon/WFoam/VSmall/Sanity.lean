import Canon.WFoam.VSmall
import Canon.WFoam.Expansion.Sanity
import Canon.Lemmas.WFoam.ArrowPlace

/-!
# Tests for v-small expansions

The four diagrams with one arrow on two strands are placed on the two edges that merge at the
vertex, where they are arrow diagrams of degree one, and the weights of flows tell them apart:
the two arrows between the edges and the two short arrows are linearly independent.

The condition `WFoamB.IsVSmallExpansion.NoShortArrows` is read off the value of a family of
maps on the vertex: the term of degree one there is a combination of the two arrows between
the edges, and for a value that can be read in `𝒜ˢʷ(↑₂)` this is the whole condition. The part
of degree one of `𝒜ˢʷ(↑₂)` is spanned by the four arrows, by RI; a family whose value has the
term `c a₁₂ + c' a₂₁ + s a₁₁ + s' a₂₂` of degree one has no short arrows exactly when
`s = s' = 0`, whatever element of `𝒜ˢʷ(↑₂)` is taken for its value. The condition of
`ArrowSpace.IsVSmall` on a value `e^v` implies this one, and the two agree on the exponentials
of wheels, trees and short arrows. Families of maps with and without short arrows: those that
send the vertex to its skeleton, to an arrow between the two edges, or to the exponential of
such an arrow; and those that send the vertex to a short arrow on either edge, alone or added
to the skeleton.

A v-small expansion, `WFoamB.IsVSmallExpansion`, is a homomorphic expansion of w-tangled foams
whose value on the vertex has no short arrows. For a homomorphic expansion the tests above
decide whether it is v-small: by the coefficients of the short arrows in degree one, for every
choice of the value in `𝒜ˢʷ(↑₂)`, and by `ArrowSpace.IsVSmall` when the value on the vertex is
the exponential of a primitive element. The family of zero maps has no short arrows on the
vertex and is not a v-small expansion, because it is not a homomorphic expansion.
-/

namespace WFoamB

namespace VSmallSanity

open Diagram ExpansionSanity ArrowFoamSanity StrandDiagram

/-! ### The four arrows on the two edges that merge at the vertex -/

/-- The diagrams with one arrow on two strands, placed on the two edges that merge at the
vertex, the first strand on the outer edge: the arrow from the first strand to the second has
its tail on the outer edge and its head on the inner edge, the arrow from the second strand
to the first has its tail on the inner edge and its head on the outer edge, and the two short
arrows lie on the outer and on the inner edge, the tail before the head. The stem carries no
arrow end. -/
theorem place_arrow_values :
    StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 1) =
        Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0], End.leg 0 2),
          (End.tangle 1, [Mark.under 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] ∧
      StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 0) =
        Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.under 0], End.leg 0 2),
          (End.tangle 1, [Mark.over 0], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] ∧
      StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 0) =
        Diagram.mk 3 [true] 0 [(End.tangle 0, [Mark.over 0, Mark.under 0], End.leg 0 2),
          (End.tangle 1, [], End.leg 0 1), (End.leg 0 0, [], End.tangle 2)] [] [()] ∧
      StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 1) =
        Diagram.mk 3 [true] 0 [(End.tangle 0, [], End.leg 0 2),
          (End.tangle 1, [Mark.over 0, Mark.under 0], End.leg 0 1),
          (End.leg 0 0, [], End.tangle 2)] [] [()] := by
  decide

/-- The wiring diagram that attaches the two strands of the single arrow to the two edges
that merge at a vertex, the tail to the inner edge and the head to the outer edge. -/
def wireVertexRev :
    WiringDiagram [[false, false, true, true], [false, false, true]] [false, false, true] :=
  WiringDiagram.ofList [4, 3, 9, 1, 0, 8, 7, 6, 5, 2] 0 (by decide)

/-- The wiring diagram that joins the two strands of the single arrow into one strand, the
tail before the head, and attaches it to the inner of the two edges that merge at a
vertex. -/
def wireVertexShortInner :
    WiringDiagram [[false, false, true, true], [false, false, true]] [false, false, true] :=
  WiringDiagram.ofList [7, 3, 9, 1, 5, 4, 8, 0, 6, 2] 0 (by decide)

/-- The single arrow wired to a generator without crossings is an arrow diagram with one
arrow on the skeleton of the generator, when the wiring diagram changes this skeleton by a
relation only, such as the order in which the edges are listed. -/
theorem arrow_wire_mem_combOn_rel (K : Type*) [Field K] {κ γ : Type}
    (M : Diagram Bool → Diagram Bool → Prop)
    (u : κ → Diagram Bool → Diagram Bool) (G : γ → Diagram Bool)
    (a : κ → (End ⊕ End ⊕ End) ⊕ Unit) (g₀ g : γ) (hg₀ : G g₀ = crossing true)
    (hg : (G g).chords.length = 0) (hgv : (G g).Valid) {j out : List Bool}
    (D : WiringDiagram [[false, false, true, true], j] out)
    (hv : (Diagram.rewire D (Diagram.juxt (crossing true)
      (Diagram.juxt (G g) Diagram.empty))).Valid)
    (hs : M (Diagram.rewire D (Diagram.juxt (crossing true)
      (Diagram.juxt (G g) Diagram.empty))).skeleton (G g))
    (hgu : ((G g).mapChords fun _ => ()).Valid)
    (hv' : (Diagram.rewire D (Diagram.juxt (crossing ())
      (Diagram.juxt ((G g).mapChords fun _ => ()) Diagram.empty))).Valid) :
    Finsupp.single (Diagram.rewire D (Diagram.juxt (crossing ())
        (Diagram.juxt ((G g).mapChords fun _ => ()) Diagram.empty))) (1 : K) ∈
      ArrowSpace.combOn K (fun g => (presentedGen M u G g).1) G
        (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
        (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a (presentedGen M u G g).1 1 := by
  have h0 := ArrowSpace.gen_mem_combOn K (fun g => (presentedGen M u G g).1) G
    (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
    (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a g₀
  have h1 := ArrowSpace.gen_mem_combOn K (fun g => (presentedGen M u G g).1) G
    (fun D l => (presentedSig M u G).cod (Sum.inl (D, l)))
    (fun i s => (presentedSig M u G).cod (Sum.inr (i, s))) a g
  rw [hg₀] at h0
  rw [hg] at h1
  have hk : (presentedSig M u G).cod (Sum.inl (⟨_, _, D⟩,
      [(presentedGen M u G g₀).1, (presentedGen M u G g).1])) = (presentedGen M u G g).1 := by
    apply Subtype.ext
    change Quot.mk _ (Diagram.properOp (Diagram.rewire D)
      (Diagram.properJuxt (G g₀) (Diagram.properJuxt (G g) Diagram.empty))) = Quot.mk _ (G g)
    have hc : (crossing true : Diagram Bool).Valid := by decide
    rw [hg₀, Diagram.properJuxt_of_valid hgv Diagram.valid_empty,
      Diagram.properJuxt_of_valid hc (hgv.juxt Diagram.valid_empty),
      Diagram.properOp_of_valid (hc.juxt (hgv.juxt Diagram.valid_empty)) hv]
    exact (Quot.sound (Cong.of _ _ (Or.inr ⟨hv, rfl⟩))).trans
      (Quot.sound (Cong.of _ _ (Or.inl hs)))
  exact wire_two_mem_combOn K _ _ _ _ _ D _ _ 1 0 _ _ h0 h1 _ hk (by decide) hgu hv'

/-- Each of the four diagrams with one arrow on the two edges that merge at the vertex is an
element of degree `1` of the space of arrow diagrams on the skeleton of the vertex, for
w-tangled foams and for orientable ones: it is the single arrow wired to the vertex. -/
theorem of_place_arrow_mem (K : Type*) [Field K] (o : Bool) (i j : Fin 2) :
    ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i j)) ∈
      ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) 1 := by
  have key : ∀ D : WiringDiagram [[false, false, true, true], [false, false, true]]
      [false, false, true],
      (Diagram.rewire D (Diagram.juxt (crossing true)
        (Diagram.juxt (vertex true) Diagram.empty))).Valid →
      ORel (Diagram.rewire D (Diagram.juxt (crossing true)
        (Diagram.juxt (vertex true) Diagram.empty))).skeleton (vertex true) →
      (Diagram.rewire D (Diagram.juxt (crossing ())
        (Diagram.juxt ((vertex true : Diagram Bool).mapChords fun _ => ()) Diagram.empty))).Valid →
      ArrowSpace.of K o (Diagram.rewire D (Diagram.juxt (crossing ())
        (Diagram.juxt ((vertex true : Diagram Bool).mapChords fun _ => ()) Diagram.empty))) ∈
        ArrowSpace.part K o (genKind o (Sum.inr (Sum.inl (true, true, false, false)))) 1 := by
    intro D h1 h2 h3
    cases o
    · exact Submodule.mem_map_of_mem (arrow_wire_mem_combOn_rel K WRel foamAux foamGen Sum.inl
        (Sum.inl (Sum.inl true)) (Sum.inl (Sum.inr (Sum.inl (true, true, false, false))))
        rfl rfl (by decide) D h1 (Or.inl h2) (by decide) h3)
    · exact Submodule.mem_map_of_mem (arrow_wire_mem_combOn_rel K ORel ofoamAux
        (fun g => foamGen (Sum.inl g)) id (Sum.inl true)
        (Sum.inr (Sum.inl (true, true, false, false))) rfl rfl (by decide) D h1 h2 (by decide) h3)
  have h01 : ArrowSpace.of K o (Diagram.rewire wireVertex (Diagram.juxt (crossing ())
      (Diagram.juxt ((vertex true : Diagram Bool).mapChords fun _ => ()) Diagram.empty))) =
      ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 1)) :=
    ArrowSpace.of_eq_of_same K o (by decide) (by decide) (by decide)
  have h00 : ArrowSpace.of K o (Diagram.rewire wireVertexShort (Diagram.juxt (crossing ())
      (Diagram.juxt ((vertex true : Diagram Bool).mapChords fun _ => ()) Diagram.empty))) =
      ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 0)) :=
    ArrowSpace.of_eq_of_same K o (by decide) (by decide) (by decide)
  have h10 : ArrowSpace.of K o (Diagram.rewire wireVertexRev (Diagram.juxt (crossing ())
      (Diagram.juxt ((vertex true : Diagram Bool).mapChords fun _ => ()) Diagram.empty))) =
      ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 0)) :=
    ArrowSpace.of_eq_of_same K o (by decide) (by decide) (by decide)
  have h11 : ArrowSpace.of K o (Diagram.rewire wireVertexShortInner (Diagram.juxt (crossing ())
      (Diagram.juxt ((vertex true : Diagram Bool).mapChords fun _ => ()) Diagram.empty))) =
      ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 1)) :=
    ArrowSpace.of_eq_of_same K o (by decide) (by decide) (by decide)
  fin_cases i <;> fin_cases j
  · exact h00 ▸ key wireVertexShort (by decide) (by decide) (by decide)
  · exact h01 ▸ key wireVertex (by decide) (by decide) (by decide)
  · exact h10 ▸ key wireVertexRev (by decide) (by decide) (by decide)
  · exact h11 ▸ key wireVertexShortInner (by decide) (by decide) (by decide)

/-! ### The condition on the term of degree one -/

/-- Among two strands, the diagrams with a single arrow whose tail and head lie on different
strands are the arrow from the first strand to the second and the arrow from the second
strand to the first. -/
theorem long_arrows_eq (K : Type*) [Field K] :
    {x : ArrowAlgebra K 2 | ∃ i j : Fin 2, i ≠ j ∧ x = ArrowAlgebra.of K (arrow i j)} =
      {ArrowAlgebra.of K (arrow 0 1), ArrowAlgebra.of K (arrow 1 0)} := by
  ext x
  constructor
  · rintro ⟨i, j, hij, rfl⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd rfl hij
  · rintro (rfl | rfl)
    · exact ⟨0, 1, by decide, rfl⟩
    · exact ⟨1, 0, by decide, rfl⟩

/-- The terms of the value of a family of maps on the vertex are the terms of its value in
`𝒜ˢʷ(↑₂)` placed on the two edges that merge at the vertex. -/
theorem isVertexValue_component (K : Type*) [Field K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V : GradedCompletion (ArrowAlgebra.degreePart K 2)) (hV : ArrowSpace.IsVertexValue K o Z V)
    (φ : ArrowAlgebra K 2 →ₗ[K] ArrowSpace.Raw K o)
    (hφ : ∀ x : MonoidAlgebra K (StrandDiagram 2), φ (ArrowAlgebra.mk K 2 x) =
      ArrowSpace.mk K o (Finsupp.mapDomain
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]) x.coeff)) (m : ℕ) :
    (Z (vertexGen o).1 (vertexGen o).2 m).1 =
      φ (GradedCompletion.component (ArrowAlgebra.degreePart K 2) m V) := by
  obtain ⟨x, hx1, hx2⟩ := hV m
  rw [← hx2, ← hφ x, hx1]

/-- The term of degree one of the value on the vertex of a family of maps without short
arrows is a combination of the two arrows that join the two edges merging at the vertex: the
arrow from the outer edge to the inner edge and the arrow from the inner edge to the outer
edge. -/
theorem IsVSmallExpansion.NoShortArrows.degree_one (K : Type*) [Field K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : IsVSmallExpansion.NoShortArrows K o Z) :
    ∃ c c' : K, (Z (vertexGen o).1 (vertexGen o).2 1).1 =
      c • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 1)) +
        c' • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 0)) := by
  obtain ⟨V, hV, hV1⟩ := h
  obtain ⟨φ, hφ⟩ := ArrowSpace.exists_placeMap K o (vertex true)
    ![End.tangle 0, End.tangle 1] (by decide) (by decide) (by decide)
  rw [long_arrows_eq, Submodule.mem_span_pair] at hV1
  obtain ⟨c, c', hc⟩ := hV1
  refine ⟨c, c', ?_⟩
  rw [isVertexValue_component K o Z V hV φ hφ 1, ← hc, map_add, map_smul, map_smul,
    ArrowSpace.placeMap_of K o _ _ φ hφ, ArrowSpace.placeMap_of K o _ _ φ hφ]

/-- **The condition only concerns the term of degree one on the vertex.** For a family of
maps whose value on the vertex can be read in `𝒜ˢʷ(↑₂)`, having no short arrows says that the
term of degree one of the value on the vertex is a combination of the two arrows between the
edges that merge. -/
theorem noShortArrows_iff_degree_one (K : Type*) [Field K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V₀ : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (hV₀ : ArrowSpace.IsVertexValue K o Z V₀) :
    IsVSmallExpansion.NoShortArrows K o Z ↔ ∃ c c' : K, (Z (vertexGen o).1 (vertexGen o).2 1).1 =
      c • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 1)) +
        c' • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 0)) := by
  refine ⟨IsVSmallExpansion.NoShortArrows.degree_one K o Z, ?_⟩
  rintro ⟨c, c', hc⟩
  obtain ⟨φ, hφ⟩ := ArrowSpace.exists_placeMap K o (vertex true)
    ![End.tangle 0, End.tangle 1] (by decide) (by decide) (by decide)
  have h01 : ArrowAlgebra.of K (arrow (0 : Fin 2) 1) ∈ ArrowAlgebra.degreePart K 2 1 :=
    Submodule.subset_span ⟨_, by decide, rfl⟩
  have h10 : ArrowAlgebra.of K (arrow (1 : Fin 2) 0) ∈ ArrowAlgebra.degreePart K 2 1 :=
    Submodule.subset_span ⟨_, by decide, rfl⟩
  have hy : c • ArrowAlgebra.of K (arrow (0 : Fin 2) 1) + c' • ArrowAlgebra.of K (arrow 1 0) -
      GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V₀ ∈
        ArrowAlgebra.degreePart K 2 1 :=
    Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.smul_mem _ _ h01)
      (Submodule.smul_mem _ _ h10)) (GradedCompletion.component_mem 1 V₀)
  have hV1 : GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
      (V₀ + GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1 ⟨_, hy⟩) =
      c • ArrowAlgebra.of K (arrow (0 : Fin 2) 1) + c' • ArrowAlgebra.of K (arrow 1 0) := by
    rw [map_add, GradedCompletion.component_ofHomogeneous_self]
    exact add_sub_cancel _ _
  refine ⟨V₀ + GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1 ⟨_, hy⟩, ?_, ?_⟩
  · intro m
    by_cases hm : m = 1
    · subst hm
      refine ⟨c • MonoidAlgebra.single (arrow (0 : Fin 2) 1) 1 +
        c' • MonoidAlgebra.single (arrow (1 : Fin 2) 0) 1, ?_, ?_⟩
      · rw [hV1, map_add, map_smul, map_smul]
        rfl
      · rw [← hφ, map_add, map_smul, map_smul, map_add, map_smul, map_smul, hc]
        exact congrArg₂ (fun a b => c • a + c' • b) (ArrowSpace.placeMap_of K o _ _ φ hφ _)
          (ArrowSpace.placeMap_of K o _ _ φ hφ _)
    · obtain ⟨x, hx1, hx2⟩ := hV₀ m
      refine ⟨x, ?_, hx2⟩
      rw [hx1, map_add, GradedCompletion.component_ofHomogeneous, if_neg hm, add_zero]
  · rw [hV1]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 1, by decide, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, 0, by decide, rfl⟩))

/-! ### The short arrows are told apart from the arrows between the edges -/

/-- Over a field in which `2` is not zero, the four diagrams with one arrow on the two edges
that merge at the vertex are linearly independent in the space of arrow diagrams: the weights
of four flows on the vertex tell them apart. -/
theorem place_arrow_independent (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    (c c' s s' : K)
    (h : c • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 1)) +
        c' • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 0)) +
        s • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 0)) +
        s' • ArrowSpace.of K o
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 1)) = 0) :
    c = 0 ∧ c' = 0 ∧ s = 0 ∧ s' = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight_place_arrow h2 o ((1 : K), (0 : K)) (0, 1)
    have h1 := congrArg φ h
    simpa [hφ] using h1
  · obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight_place_arrow h2 o ((0 : K), (1 : K)) (1, 0)
    have h1 := congrArg φ h
    simpa [hφ] using h1
  · obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight_place_arrow h2 o ((1 : K), (1 : K)) (0, 0)
    have h1 := congrArg φ h
    simpa [hφ] using h1
  · obtain ⟨φ, hφ⟩ := ArrowFlow.exists_weight_place_arrow h2 o ((0 : K), (0 : K)) (1, 1)
    have h1 := congrArg φ h
    simpa [hφ] using h1

/-- The letters of a family of words on two strands. -/
theorem ends_two (w : Fin 2 → List (ℕ ⊕ ℕ)) : ArrowWord.ends w = w 0 ++ w 1 := by
  have hfr : List.finRange 2 = [(0 : Fin 2), 1] := by decide
  unfold ArrowWord.ends
  rw [hfr, List.flatMap_cons, List.flatMap_cons, List.flatMap_nil, List.append_nil]

/-- The class of a diagram with one arrow on two strands is the class of one of the four
arrows: the arrow from one strand to the other, or the short arrow on a strand, which by RI
does not depend on the order of its two ends. -/
theorem of_degree_one (K : Type*) [Field K] (D : StrandDiagram 2) (h : D.degree = 1) :
    ∃ i j : Fin 2, ArrowAlgebra.of K D = ArrowAlgebra.of K (arrow i j) := by
  have hp : (D.1 0 ++ D.1 1).Perm [Sum.inl 0, Sum.inr 0] := by
    have h1 := D.2
    unfold ArrowWord.IsValid at h1
    have h2 : ArrowWord.degree D.1 = 1 := h
    rw [h2, ends_two] at h1
    exact h1
  have hD : D = ofWord ![D.1 0, D.1 1] := by
    have hw : D.1 = ![D.1 0, D.1 1] := by
      funext i
      fin_cases i <;> rfl
    apply Subtype.ext
    rw [ofWord_val (hw ▸ D.2)]
    exact hw
  have hmem : D.1 0 ++ D.1 1 ∈ [[(Sum.inl 0 : ℕ ⊕ ℕ), Sum.inr 0], [Sum.inr 0, Sum.inl 0]] :=
    List.mem_permutations'.2 hp
  have hcases : (D.1 0 = [] ∧ D.1 1 = [Sum.inl 0, Sum.inr 0]) ∨
      (D.1 0 = [Sum.inl 0] ∧ D.1 1 = [Sum.inr 0]) ∨
      (D.1 0 = [Sum.inl 0, Sum.inr 0] ∧ D.1 1 = []) ∨
      (D.1 0 = [] ∧ D.1 1 = [Sum.inr 0, Sum.inl 0]) ∨
      (D.1 0 = [Sum.inr 0] ∧ D.1 1 = [Sum.inl 0]) ∨
      (D.1 0 = [Sum.inr 0, Sum.inl 0] ∧ D.1 1 = []) := by
    generalize D.1 0 = l₀ at hmem
    generalize D.1 1 = l₁ at hmem
    rcases l₀ with _ | ⟨x, _ | ⟨y, _ | ⟨z, t⟩⟩⟩ <;> simp at hmem ⊢ <;> tauto
  rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
    rw [hD, h0, h1]
  · exact ⟨1, 1, congrArg _ (by decide)⟩
  · exact ⟨0, 1, congrArg _ (by decide)⟩
  · exact ⟨0, 0, congrArg _ (by decide)⟩
  · exact ⟨1, 1, (ArrowAlgebraSanity.ri_two K).2.symm⟩
  · exact ⟨1, 0, congrArg _ (by decide)⟩
  · exact ⟨0, 0, (ArrowAlgebraSanity.ri_two K).1.symm⟩

/-- The part of degree one of the algebra of arrow diagrams on two strands is spanned by the
four arrows: every element is a combination of the two arrows between the strands and of the
two short arrows. -/
theorem degreePart_one_two (K : Type*) [Field K] (x : ArrowAlgebra K 2)
    (hx : x ∈ ArrowAlgebra.degreePart K 2 1) :
    ∃ c c' s s' : K, x = c • ArrowAlgebra.of K (arrow 0 1) + c' • ArrowAlgebra.of K (arrow 1 0) +
      s • ArrowAlgebra.of K (arrow 0 0) + s' • ArrowAlgebra.of K (arrow 1 1) := by
  unfold ArrowAlgebra.degreePart at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨D, hD, rfl⟩ := hx
    obtain ⟨i, j, hij⟩ := of_degree_one K D hD
    rw [hij]
    fin_cases i <;> fin_cases j
    · exact ⟨0, 0, 1, 0, by simp⟩
    · exact ⟨1, 0, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, 0, by simp⟩
    · exact ⟨0, 0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, 0, by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨c, c', s, s', rfl⟩ := hx
    obtain ⟨d, d', t, t', rfl⟩ := hy
    exact ⟨c + d, c' + d', s + t, s' + t', by module⟩
  | smul r x _ hx =>
    obtain ⟨c, c', s, s', rfl⟩ := hx
    exact ⟨r * c, r * c', r * s, r * s', by module⟩

/-- **No short arrows.** Over a field in which `2` is not zero, a family of maps whose value
`V₀` on the vertex has the term `c a₁₂ + c' a₂₁ + s a₁₁ + s' a₂₂` of degree one, with the
arrows `a₁₂`, `a₂₁` between the strands and the short arrows `a₁₁`, `a₂₂`, satisfies the
condition exactly when both short arrows have the coefficient zero. -/
theorem noShortArrows_iff_short_coeff (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V₀ : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (hV₀ : ArrowSpace.IsVertexValue K o Z V₀) (c c' s s' : K)
    (h : GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V₀ =
      c • ArrowAlgebra.of K (arrow 0 1) + c' • ArrowAlgebra.of K (arrow 1 0) +
        s • ArrowAlgebra.of K (arrow 0 0) + s' • ArrowAlgebra.of K (arrow 1 1)) :
    IsVSmallExpansion.NoShortArrows K o Z ↔ s = 0 ∧ s' = 0 := by
  constructor
  · intro hZ
    obtain ⟨d, d', hd⟩ := IsVSmallExpansion.NoShortArrows.degree_one K o Z hZ
    obtain ⟨φ, hφ⟩ := ArrowSpace.exists_placeMap K o (vertex true)
      ![End.tangle 0, End.tangle 1] (by decide) (by decide) (by decide)
    rw [isVertexValue_component K o Z V₀ hV₀ φ hφ 1, h, map_add, map_add, map_add, map_smul,
      map_smul, map_smul, map_smul, ArrowSpace.placeMap_of K o _ _ φ hφ,
      ArrowSpace.placeMap_of K o _ _ φ hφ, ArrowSpace.placeMap_of K o _ _ φ hφ,
      ArrowSpace.placeMap_of K o _ _ φ hφ] at hd
    have h0 := place_arrow_independent K h2 o (c - d) (c' - d') s s' (by
      rw [sub_smul, sub_smul, ← sub_eq_zero.2 hd]
      abel)
    exact ⟨h0.2.2.1, h0.2.2.2⟩
  · rintro ⟨rfl, rfl⟩
    refine ⟨V₀, hV₀, ?_⟩
    rw [h, zero_smul, zero_smul, add_zero, add_zero]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 1, by decide, rfl⟩))
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, 0, by decide, rfl⟩))

/-- **The choice of `V` does not matter.** Over a field in which `2` is not zero, a family of
maps whose value on the vertex can be read in `𝒜ˢʷ(↑₂)` satisfies the condition exactly when
every element of `𝒜ˢʷ(↑₂)` that is its value on the vertex has no short arrows in degree
one. -/
theorem noShortArrows_iff_forall (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (V₀ : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (hV₀ : ArrowSpace.IsVertexValue K o Z V₀) :
    IsVSmallExpansion.NoShortArrows K o Z ↔ ∀ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
      ArrowSpace.IsVertexValue K o Z V →
        GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V ∈
          Submodule.span K {ArrowAlgebra.of K (arrow (0 : Fin 2) 1),
            ArrowAlgebra.of K (arrow (1 : Fin 2) 0)} := by
  constructor
  · intro hZ V hV
    obtain ⟨c, c', s, s', hc⟩ := degreePart_one_two K _ (GradedCompletion.component_mem 1 V)
    obtain ⟨rfl, rfl⟩ := (noShortArrows_iff_short_coeff K h2 o Z V hV c c' s s' hc).1 hZ
    rw [hc, zero_smul, zero_smul, add_zero, add_zero]
    exact Submodule.mem_span_pair.2 ⟨c, c', rfl⟩
  · intro hall
    refine ⟨V₀, hV₀, ?_⟩
    rw [long_arrows_eq]
    exact hall V₀ hV₀

/-! ### The link with the condition on `V = e^v` -/

/-- A family of maps that is v-small in the sense of `ArrowSpace.IsVSmall`, with the value
`e^v` on the vertex for a combination `v` of wheels and of trees of tangential derivations,
has no short arrows in degree one on the vertex: the term of degree one of `e^v` is that of
`v`, the wheels have none, and that of the trees has no short arrow. -/
theorem noShortArrows_of_isVSmall (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : ArrowSpace.IsVSmall K o Z) : IsVSmallExpansion.NoShortArrows K o Z := by
  obtain ⟨b, D, hV⟩ := h
  refine ⟨_, hV, ?_⟩
  rw [ArrowAlgebra.wheelSum_mk, GradedCompletion.component_one_exp, map_add,
    ArrowAlgebraSanity.wheelSum_component_one_two, zero_add,
    ArrowAlgebraSanity.upper_component_one]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, 0, by decide, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, 1, by decide, rfl⟩))

/-- **The two forms of the condition agree on exponentials of primitive arrow diagrams.** Let
the value of a family of maps on the vertex be `e^v` for `v = ι(b) + u(D, α)`: wheels, trees
of a tangential derivation `D`, and the two short arrows with the coefficients `α`. Then the
family has no short arrows in degree one on the vertex exactly when `α = 0`, that is, when
`v` is as in `ArrowSpace.IsVSmall`. -/
theorem noShortArrows_exp_iff (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (b : KV.tr K (Fin 2)) (D : KV.tder K 2) (α : Fin 2 → K)
    (hV : ArrowSpace.IsVertexValue K o Z
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α))) :
    IsVSmallExpansion.NoShortArrows K o Z ↔ α = 0 := by
  have h1 : GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α)) =
      KV.Ass.coeff [0] ((D : Fin 2 → KV.Ass K (Fin 2)) 1) • ArrowAlgebra.of K (arrow 0 1) +
        KV.Ass.coeff [1] ((D : Fin 2 → KV.Ass K (Fin 2)) 0) • ArrowAlgebra.of K (arrow 1 0) +
        α 0 • ArrowAlgebra.of K (arrow 0 0) + α 1 • ArrowAlgebra.of K (arrow 1 1) := by
    rw [GradedCompletion.component_one_exp, map_add,
      ArrowAlgebraSanity.wheelSum_component_one_two, zero_add,
      ArrowAlgebraSanity.upper_eq_add_short, map_add, ArrowAlgebraSanity.upper_component_one,
      Fin.sum_univ_two, map_add, map_smul, map_smul,
      GradedCompletion.component_ofHomogeneous_self,
      GradedCompletion.component_ofHomogeneous_self,
      ArrowAlgebraSanity.homogeneous_eq K _ (by decide),
      ArrowAlgebraSanity.homogeneous_eq K _ (by decide)]
    abel
  rw [noShortArrows_iff_short_coeff K two_ne_zero o Z _ hV _ _ _ _ h1]
  constructor
  · rintro ⟨h0, h1⟩
    funext i
    fin_cases i
    · exact h0
    · exact h1
  · rintro rfl
    exact ⟨rfl, rfl⟩

/-- **The two forms of the condition agree on the source's vertex values.** For a family of
maps whose value on the vertex is `e^v` with `v = ι(b) + u(D, α)` primitive, as for a
homomorphic expansion, having no short arrows in degree one on the vertex is the same as
`ArrowSpace.IsVSmall`. -/
theorem noShortArrows_iff_isVSmall (K : Type*) [Field K] [CharZero K] (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (b : KV.tr K (Fin 2)) (D : KV.tder K 2) (α : Fin 2 → K)
    (hV : ArrowSpace.IsVertexValue K o Z
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α))) :
    IsVSmallExpansion.NoShortArrows K o Z ↔ ArrowSpace.IsVSmall K o Z := by
  constructor
  · intro h
    have hα := (noShortArrows_exp_iff K o Z b D α hV).1 h
    subst hα
    exact ⟨b, D, hV⟩
  · exact noShortArrows_of_isVSmall K o Z

/-! ### Examples and non-examples -/

/-- A family of maps that sends the vertex to the diagram with one arrow from strand `i` to
strand `j`, placed on the two edges that merge, has this arrow as its value in `𝒜ˢʷ(↑₂)`. -/
theorem isVertexValue_single_arrow (K : Type*) [Field K] (o : Bool) (i j : Fin 2) :
    ArrowSpace.IsVertexValue K o
      (valued K o (single K o 1
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i j))
        (of_place_arrow_mem K o i j)))
      (GradedCompletion.ofHomogeneous (ArrowAlgebra.degreePart K 2) 1
        (ArrowAlgebra.homogeneous K 1 (arrow i j))) := by
  have hd : ∀ i j : Fin 2, (arrow i j).degree = 1 := by decide
  exact isPlaced_congr K o (vertex true) _ _ _ _
    (fun m => valued_apply K o _ (vertexGen_fst o) _ m)
    (isPlaced_homogeneous K o (vertex true) ![End.tangle 0, End.tangle 1] (arrow i j) 1
      (hd i j) (of_place_arrow_mem K o i j))

/-- A family of maps that sends the vertex to an arrow from one of the two edges that merge
to the other has no short arrows in degree one on the vertex. -/
theorem noShortArrows_single_arrow (K : Type*) [Field K] (o : Bool) (i j : Fin 2)
    (hij : i ≠ j) :
    IsVSmallExpansion.NoShortArrows K o (valued K o (single K o 1
      (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i j))
      (of_place_arrow_mem K o i j))) := by
  have hd : ∀ i j : Fin 2, (arrow i j).degree = 1 := by decide
  refine ⟨_, isVertexValue_single_arrow K o i j, ?_⟩
  rw [GradedCompletion.component_ofHomogeneous_self,
    ArrowAlgebraSanity.homogeneous_eq K _ (hd i j)]
  exact Submodule.subset_span ⟨i, j, hij, rfl⟩

/-- Over a field in which `2` is not zero, a family of maps whose value on the vertex is, in
degree one, a short arrow on one of the two edges that merge does not satisfy the condition
of having no short arrows. -/
theorem not_noShortArrows_of_short_arrow (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    (Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) (i : Fin 2)
    (h : (Z (vertexGen o).1 (vertexGen o).2 1).1 = ArrowSpace.of K o
      (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i i))) :
    ¬IsVSmallExpansion.NoShortArrows K o Z := by
  intro hZ
  obtain ⟨c, c', hc⟩ := IsVSmallExpansion.NoShortArrows.degree_one K o Z hZ
  rw [h] at hc
  have hi : i = 0 ∨ i = 1 := by
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases hi with rfl | rfl
  · have h0 := place_arrow_independent K h2 o (-c) (-c') 1 0 (by
      rw [hc]
      module)
    exact one_ne_zero h0.2.2.1
  · have h0 := place_arrow_independent K h2 o (-c) (-c') 0 1 (by
      rw [hc]
      module)
    exact one_ne_zero h0.2.2.2

/-- **Examples.** For each of the two arrows between the two edges that merge at the vertex
there is a family of maps without short arrows in degree one on the vertex whose value on
the vertex is, in degree one, this arrow. -/
theorem exists_noShortArrows_arrow (K : Type*) [Field K] (o : Bool) (i j : Fin 2)
    (hij : i ≠ j) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      (Z (vertexGen o).1 (vertexGen o).2 1).1 = ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i j)) ∧
      IsVSmallExpansion.NoShortArrows K o Z :=
  ⟨_, (valued_apply K o _ (vertexGen_fst o) _ 1).trans (single_same K o 1 _ _),
    noShortArrows_single_arrow K o i j hij⟩

/-- **Non-examples.** Over a field in which `2` is not zero, for each of the two edges that
merge at the vertex there is a family of maps that fails the condition of having no short
arrows: its value on the vertex is the short arrow on this edge, in degree one, and zero in
the other degrees. -/
theorem exists_not_noShortArrows_short (K : Type*) [Field K] (h2 : (2 : K) ≠ 0) (o : Bool)
    (i : Fin 2) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      (∀ m, m ≠ 1 → (Z (vertexGen o).1 (vertexGen o).2 m).1 = 0) ∧
      (Z (vertexGen o).1 (vertexGen o).2 1).1 = ArrowSpace.of K o
        (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i i)) ∧
      ¬IsVSmallExpansion.NoShortArrows K o Z :=
  ⟨valued K o (single K o 1
      (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i i))
      (of_place_arrow_mem K o i i)),
    fun m hm => (valued_apply K o _ (vertexGen_fst o) _ m).trans (single_ne K o 1 _ _ hm),
    (valued_apply K o _ (vertexGen_fst o) _ 1).trans (single_same K o 1 _ _),
    not_noShortArrows_of_short_arrow K h2 o _ i
      ((valued_apply K o _ (vertexGen_fst o) _ 1).trans (single_same K o 1 _ _))⟩

/-- A family of maps that sends the vertex to its skeleton without arrows has no short arrows
in degree one on the vertex: its value on the vertex is `1`, which has no term of degree
one. -/
theorem noShortArrows_vertex (K : Type*) [Field K] (o : Bool) :
    IsVSmallExpansion.NoShortArrows K o
      (valued K o (single K o 0 (vertex true) (of_vertex_mem K o))) := by
  refine ⟨1, isVertexValue_one K o, ?_⟩
  rw [GradedCompletion.component_one, if_neg one_ne_zero]
  exact Submodule.zero_mem _

/-- The family of maps that sends the vertex to its skeleton plus, in degree one, the short
arrow on the outer edge fails the condition of having no short arrows. -/
theorem not_noShortArrows_vertex_add_short (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (o : Bool) :
    ¬IsVSmallExpansion.NoShortArrows K o (valued K o
      (single K o 0 (vertex true) (of_vertex_mem K o) +
        single K o 1 (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1]
          (arrow 0 0)) (of_place_arrow_mem K o 0 0))) := by
  refine not_noShortArrows_of_short_arrow K h2 o _ 0 ?_
  rw [valued_apply K o _ (vertexGen_fst o)]
  change (single K o 0 (vertex true) (of_vertex_mem K o) 1).1 + (single K o 1 _ _ 1).1 = _
  rw [single_ne K o 0 _ _ (by decide), single_same, zero_add]

/-- In characteristic zero, the family of maps that sends the vertex, in degree `m`, to the
vertex with `m` parallel arrows from the outer edge to the inner edge divided by `m!`, the
exponential of this arrow, has no short arrows in degree one on the vertex. -/
theorem exists_noShortArrows_exp_arrow (K : Type*) [Field K] [CharZero K] (o : Bool) :
    ∃ Z : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m,
      (∀ m, (Z (vertexGen o).1 (vertexGen o).2 m).1 = (m.factorial : K)⁻¹ •
        ArrowSpace.of K o (Diagram.mk 3 [true] 0
          [(End.tangle 0, (List.range m).map Mark.over, End.leg 0 2),
            (End.tangle 1, (List.range m).map Mark.under, End.leg 0 1),
            (End.leg 0 0, [], End.tangle 2)] [] (List.replicate m ()))) ∧
        IsVSmallExpansion.NoShortArrows K o Z := by
  obtain ⟨Z, hZ, hs, -⟩ := exists_isVSmall_exp_arrow K o
  exact ⟨Z, hZ, noShortArrows_of_isVSmall K o Z hs⟩

/-- Having no short arrows in degree one on the vertex only depends on the value of the
family of maps on the vertex. -/
theorem noShortArrows_congr (K : Type*) [Field K] (o : Bool)
    (Z Z' : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m)
    (h : Z' (vertexGen o).1 (vertexGen o).2 = Z (vertexGen o).1 (vertexGen o).2)
    (hZ : IsVSmallExpansion.NoShortArrows K o Z) : IsVSmallExpansion.NoShortArrows K o Z' := by
  obtain ⟨V, hV, hV1⟩ := hZ
  exact ⟨V, isPlaced_congr K o (vertex true) _ V _ _ (fun m => by rw [h]) hV, hV1⟩

/-! ### v-small expansions -/

/-- A v-small expansion is a homomorphic expansion of w-tangled foams. -/
theorem IsVSmallExpansion.isHomomorphicExpansion (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (h : IsVSmallExpansion K Z) : IsHomomorphicExpansion K Z :=
  h.1

/-- The term of degree one of the value on the vertex of a v-small expansion is a combination
of the two arrows that join the two edges merging at the vertex. -/
theorem IsVSmallExpansion.degree_one (K : Type*) [Field K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (h : IsVSmallExpansion K Z) :
    ∃ c c' : K, (Z (vertexGen false).1 (vertexGen false).2 1).1 =
      c • ArrowSpace.of K false
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 0 1)) +
        c' • ArrowSpace.of K false
          (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow 1 0)) :=
  IsVSmallExpansion.NoShortArrows.degree_one K false Z h.2

/-- **No short arrows.** Over a field in which `2` is not zero, a homomorphic expansion of
w-tangled foams whose value `V₀` on the vertex has the term `c a₁₂ + c' a₂₁ + s a₁₁ + s' a₂₂`
of degree one, with the arrows `a₁₂`, `a₂₁` between the strands and the short arrows `a₁₁`,
`a₂₂`, is v-small exactly when both short arrows have the coefficient zero. -/
theorem isVSmallExpansion_iff_short_coeff (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (V₀ : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (hV₀ : ArrowSpace.IsVertexValue K false Z V₀) (c c' s s' : K)
    (h : GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V₀ =
      c • ArrowAlgebra.of K (arrow 0 1) + c' • ArrowAlgebra.of K (arrow 1 0) +
        s • ArrowAlgebra.of K (arrow 0 0) + s' • ArrowAlgebra.of K (arrow 1 1)) :
    IsVSmallExpansion K Z ↔ s = 0 ∧ s' = 0 :=
  (and_iff_right hZ).trans (noShortArrows_iff_short_coeff K h2 false Z V₀ hV₀ c c' s s' h)

/-- **The choice of `V` does not matter.** Over a field in which `2` is not zero, a
homomorphic expansion of w-tangled foams whose value on the vertex can be read in `𝒜ˢʷ(↑₂)`
is v-small exactly when every element of `𝒜ˢʷ(↑₂)` that is its value on the vertex has no
short arrows in degree one. -/
theorem isVSmallExpansion_iff_forall (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (V₀ : GradedCompletion (ArrowAlgebra.degreePart K 2))
    (hV₀ : ArrowSpace.IsVertexValue K false Z V₀) :
    IsVSmallExpansion K Z ↔ ∀ V : GradedCompletion (ArrowAlgebra.degreePart K 2),
      ArrowSpace.IsVertexValue K false Z V →
        GradedCompletion.component (ArrowAlgebra.degreePart K 2) 1 V ∈
          Submodule.span K {ArrowAlgebra.of K (arrow (0 : Fin 2) 1),
            ArrowAlgebra.of K (arrow (1 : Fin 2) 0)} :=
  (and_iff_right hZ).trans (noShortArrows_iff_forall K h2 false Z V₀ hV₀)

/-- A homomorphic expansion of w-tangled foams that is v-small in the sense of
`ArrowSpace.IsVSmall`, with the value `e^v` on the vertex for a combination `v` of wheels and
of trees of tangential derivations, is a v-small expansion. -/
theorem isVSmallExpansion_of_isVSmall (K : Type*) [Field K] [CharZero K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (h : ArrowSpace.IsVSmall K false Z) :
    IsVSmallExpansion K Z :=
  ⟨hZ, noShortArrows_of_isVSmall K false Z h⟩

/-- **The two forms of the condition agree on the source's vertex values.** For a homomorphic
expansion of w-tangled foams whose value on the vertex is `e^v` with `v = ι(b) + u(D, α)`
primitive, being a v-small expansion is the same as `ArrowSpace.IsVSmall`, and it holds
exactly when the short arrows have the coefficients `α = 0`. -/
theorem isVSmallExpansion_iff_isVSmall (K : Type*) [Field K] [CharZero K]
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ : IsHomomorphicExpansion K Z) (b : KV.tr K (Fin 2)) (D : KV.tder K 2) (α : Fin 2 → K)
    (hV : ArrowSpace.IsVertexValue K false Z
      (GradedCompletion.exp (ArrowAlgebra.wheelsOfTr b + ArrowAlgebra.upper D α))) :
    (IsVSmallExpansion K Z ↔ ArrowSpace.IsVSmall K false Z) ∧ (IsVSmallExpansion K Z ↔ α = 0) :=
  ⟨(and_iff_right hZ).trans (noShortArrows_iff_isVSmall K false Z b D α hV),
    (and_iff_right hZ).trans (noShortArrows_exp_iff K false Z b D α hV)⟩

/-- Over a field in which `2` is not zero, a family of maps whose value on the vertex is, in
degree one, a short arrow on one of the two edges that merge is not a v-small expansion. -/
theorem not_isVSmallExpansion_of_short_arrow (K : Type*) [Field K] (h2 : (2 : K) ≠ 0)
    (Z : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m) (i : Fin 2)
    (h : (Z (vertexGen false).1 (vertexGen false).2 1).1 = ArrowSpace.of K false
      (StrandDiagram.place (vertex true) ![End.tangle 0, End.tangle 1] (arrow i i))) :
    ¬IsVSmallExpansion K Z :=
  fun hZ => not_noShortArrows_of_short_arrow K h2 false Z i h hZ.2

/-- The value `0` of the family of zero maps on the vertex has no short arrows in degree
one. -/
theorem noShortArrows_zero (K : Type*) [Field K] (o : Bool) :
    IsVSmallExpansion.NoShortArrows K o
      (0 : ∀ α : (foamSig o).Kind, (foam o).Obj α → ∀ m, ArrowSpace K o α m) := by
  refine ⟨0, isVertexValue_zero_zero K o, ?_⟩
  rw [map_zero]
  exact Submodule.zero_mem _

/-- **A family without short arrows that is not a v-small expansion.** The family of zero maps
is not a v-small expansion, although its value on the vertex has no short arrows: it is not
a homomorphic expansion, because it does not send the constants to the constants. -/
theorem not_isVSmallExpansion_zero (K : Type*) [Field K] :
    ¬IsVSmallExpansion K (fun α _ => (0 : ∀ m, ArrowSpace K false α m)) :=
  fun h => not_isHomomorphicExpansion_zero K h.1

/-- Among homomorphic expansions of w-tangled foams, being v-small only depends on the value
on the vertex. -/
theorem isVSmallExpansion_congr (K : Type*) [Field K]
    (Z Z' : ∀ α : skeletonSig.Kind, wTF.Obj α → ∀ m, ArrowSpace K false α m)
    (hZ' : IsHomomorphicExpansion K Z')
    (h : Z' (vertexGen false).1 (vertexGen false).2 = Z (vertexGen false).1 (vertexGen false).2)
    (hZ : IsVSmallExpansion K Z) : IsVSmallExpansion K Z' :=
  ⟨hZ', noShortArrows_congr K false Z Z' h hZ.2⟩

end VSmallSanity

end WFoamB
