import Canon.RepresentationTheory.Soergel.Diagrammatic.Graph
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

universe u v

open CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord)

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {R : Type v} (s : B)

/-- The start dot of colour `s` as a graph `[] → [s]`. -/
abbrev dotGraph : M.PlanarGraph R [] [s] := .layer [] (GraphPiece.startDot s) [] (.id _)

/-- The cap of colour `s` as a graph `[s, s] → []`. -/
abbrev capGraph : M.PlanarGraph R [s, s] [] := .layer [] (GraphPiece.cap s) [] (.id _)

/-- The cup of colour `s` as a graph `[] → [s, s]`. -/
abbrev cupGraph : M.PlanarGraph R [] [s, s] := .layer [] (GraphPiece.cup s) [] (.id _)

/-- The circle of colour `s`: a cup, then a cap. -/
abbrev circleGraph : M.PlanarGraph R [] [] :=
  .layer [] (GraphPiece.cup s) [] (.layer [] (GraphPiece.cap s) [] (.id _))

/-- The barbell of colour `s`: a start dot, then an end dot. -/
abbrev barbellGraph : M.PlanarGraph R [] [] :=
  .layer [] (GraphPiece.startDot s) [] (.layer [] (GraphPiece.endDot s) [] (.id _))

/-- The box `f` as a graph `[] → []`. -/
abbrev boxGraph (f : R) : M.PlanarGraph R [] [] := .layer [] (GraphPiece.poly f) [] (.id _)

/-- The only pieces with empty bottom and top are polynomial boxes: there is no vertex of
`(s, t)` with `m_st = ∞`.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
theorem GraphPiece.isPoly_of_nil {a b : List B} (p : M.GraphPiece R a b) (ha : a = [])
    (hb : b = []) : p.isPoly = true := by
  cases p with
  | vertex s t hst hm =>
    exact absurd (by simpa [braidWord] using congrArg List.length ha) hm
  | poly f => rfl
  | _ => simp_all

/-- A start dot has a boundary (its top line), though its bottom word is empty.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
theorem hasBoundary_dotGraph : (dotGraph (M := M) (R := R) s).HasBoundary :=
  Or.inr (List.cons_ne_nil _ _)

/-- A circle has no boundary.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
theorem not_hasBoundary_circleGraph : ¬(circleGraph (M := M) (R := R) s).HasBoundary := by
  simp [StringDiagram.HasBoundary]

/-- The identity of one strand divides the strip into two regions: left and right differ.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
theorem leftRegion_ne_rightRegion_id :
    (StringDiagram.id [s] : M.PlanarGraph R [s] [s]).leftRegion ≠
      (StringDiagram.id [s] : M.PlanarGraph R [s] [s]).rightRegion := by
  intro h
  have := congrArg (fun x : (StringDiagram.id [s] : M.PlanarGraph R [s] [s]).Region ↦
    Quot.lift (fun p ↦ p.1.2) (fun a b hab ↦ by
      obtain ⟨_, _, _, h, -⟩ := hab
      simp [StringDiagram.shapes] at h) x) h
  simp [StringDiagram.leftRegion, StringDiagram.rightRegion] at this

/-- Around a cap the gap left of it and the gap right of it are the same region.
Catalogue: rt-def-colored-graphs-boundary-planar-strip. -/
theorem leftRegion_eq_rightRegion_capGraph :
    (capGraph (M := M) (R := R) s).leftRegion = (capGraph (M := M) (R := R) s).rightRegion := by
  let m : {p : ℕ × ℕ // ∃ w ∈ (capGraph (M := M) (R := R) s).levels[p.1]?, p.2 ≤ w.length} :=
    ⟨(1, 0), [], rfl, le_rfl⟩
  have h₁ : (capGraph (M := M) (R := R) s).leftRegion = Quot.mk _ m :=
    Quot.sound ⟨0, 2, 0, rfl, rfl, .inl ⟨le_rfl, rfl⟩⟩
  have h₂ : (capGraph (M := M) (R := R) s).rightRegion = Quot.mk _ m :=
    Quot.sound ⟨0, 2, 0, rfl, rfl, .inr ⟨le_rfl, rfl⟩⟩
  exact h₁.trans h₂.symm

/-- A cap is not a Soergel graph (it has a horizontal tangent).
Catalogue: rt-def-soergel-graph. -/
theorem not_hasNoTurn_capGraph : ¬(capGraph (M := M) (R := R) s).HasNoTurn :=
  fun h ↦ absurd h.1 (by simp [GraphPiece.isTurn])

/-- A cup is not a Soergel graph.
Catalogue: rt-def-soergel-graph. -/
theorem not_hasNoTurn_cupGraph : ¬(cupGraph (M := M) (R := R) s).HasNoTurn :=
  fun h ↦ absurd h.1 (by simp [GraphPiece.isTurn])

/-- A start dot is a Soergel graph.
Catalogue: rt-def-soergel-graph. -/
theorem hasNoTurn_dotGraph : (dotGraph (M := M) (R := R) s).HasNoTurn := And.intro rfl trivial

/-- The identity of a single strand is a Soergel graph of height 0.
Catalogue: rt-def-height-soergel-graph. -/
theorem height_id : SoergelGraph.height (⟨.id [s], trivial⟩ : M.SoergelGraph R [s] [s]) = 0 :=
  rfl

/-- Polynomials are ignored: a box has height 0.
Catalogue: rt-def-height-soergel-graph. -/
theorem height_boxGraph (f : R) :
    SoergelGraph.height (⟨boxGraph f, And.intro rfl trivial⟩ : M.SoergelGraph R [] []) = 0 :=
      rfl

/-- The barbell (start dot, then end dot) has height 2.
Catalogue: rt-def-height-soergel-graph. -/
theorem height_barbellGraph :
    SoergelGraph.height
      (⟨barbellGraph s, And.intro rfl (And.intro rfl trivial)⟩ : M.SoergelGraph R [] []) = 2 :=
  rfl

/-- The adjoint of the start dot is the end dot.
Catalogue: rt-def-adjoint-morphism. -/
theorem adjoint_dotGraph :
    (dotGraph (M := M) (R := R) s).adjoint = .layer [] (GraphPiece.endDot s) [] (.id _) := rfl

/-- The adjoint of a box is the same box.
Catalogue: rt-def-adjoint-morphism. -/
theorem adjoint_boxGraph (f : R) : (boxGraph (M := M) f).adjoint = boxGraph f := rfl

/-- The adjoint of the split is the merge.
Catalogue: rt-def-adjoint-morphism. -/
theorem adjoint_split :
    PlanarGraph.adjoint (.layer [] (GraphPiece.split s) [] (.id _) : M.PlanarGraph R [s] [s, s]) =
      (.layer [] (GraphPiece.merge s) [] (.id _) : M.PlanarGraph R [s, s] [s]) := rfl

/-- A solid strand, then a dashed strand, both of colour `s`. -/
abbrev twoStyles : List (B × EdgeStyle) := [(s, .solid), (s, .dashed)]

/-- The empty graph is both solid and dashed.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem isSolid_isDashed_empty :
    MixedGraph.IsSolid (StringDiagram.id [] : M.MixedGraph R [] []) ∧
      MixedGraph.IsDashed (StringDiagram.id [] : M.MixedGraph R [] []) := by
  simp [MixedGraph.IsSolid, MixedGraph.IsDashed, StringDiagram.levels]

/-- A solid strand beside a dashed strand is neither solid nor dashed.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem not_isSolid_not_isDashed_mixed :
    ¬MixedGraph.IsSolid (StringDiagram.id (twoStyles s) : M.MixedGraph R _ _) ∧
      ¬MixedGraph.IsDashed (StringDiagram.id (twoStyles s) : M.MixedGraph R _ _) :=
  ⟨fun h ↦ absurd (h _ (.head _) (s, .dashed) (by simp)) (by simp),
    fun h ↦ absurd (h _ (.head _) (s, .solid) (by simp)) (by simp)⟩

/-- A dashed circle (a dashed cup, then a dashed cap) makes a closed graph non-solid.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem not_isSolid_dashed_loop :
    ¬MixedGraph.IsSolid (.layer [] (MixedPiece.dashedCup s) []
        (.layer [] (MixedPiece.dashedCap s) [] (.id _)) : M.MixedGraph R [] []) :=
  fun h ↦ absurd (h _ (.tail _ (.head _)) (s, .dashed) (.head _)) (by simp)

/-- Transport along equalities of boundary words does not change the levels.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem levels_cast {ι : Type*} {Box : List ι → List ι → Type*} {a b a' b' : List ι}
    (ha : a = a') (hb : b = b') (d : StringDiagram Box a b) :
    (d.cast ha hb).levels = d.levels := by
  subst ha hb; rfl

/-- The bottom word of a diagram is its first level.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem mem_levels_self {ι : Type*} {Box : List ι → List ι → Type*} {a b : List ι}
    (d : StringDiagram Box a b) : a ∈ d.levels := by
  cases d <;> exact .head _

/-- Every graph is solid as a mixed graph.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem PlanarGraph.isSolid_toMixed {a b : List B} (d : M.PlanarGraph R a b) :
    d.toMixed.IsSolid := by
  induction d with
  | id a =>
    simp [PlanarGraph.toMixed, MixedGraph.IsSolid, StringDiagram.levels]
  | layer l f r rest ih =>
    intro w hw e he
    simp only [PlanarGraph.toMixed, levels_cast, StringDiagram.levels] at hw
    rcases List.mem_cons.1 hw with rfl | hw
    · simp only [List.mem_append, List.mem_map] at he
      rcases he with (⟨x, -, rfl⟩ | ⟨x, -, rfl⟩) | ⟨x, -, rfl⟩ <;> rfl
    · exact ih w hw e he

/-- The image of a Soergel graph among mixed graphs is a solid graph.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem SoergelGraph.isSolid_toMixed {a b : List B} (d : M.SoergelGraph R a b) :
    d.toMixed.IsSolid :=
  PlanarGraph.isSolid_toMixed d.1

/-- A graph containing a bivalent vertex (here its first layer, with any strands beside it and
any graph above it) is neither solid nor dashed: it has a solid and a dashed edge.
Catalogue: rt-def-mixed-graph-solid-graph-dashed-graph. -/
theorem not_isSolid_not_isDashed_bivalent (l r : List (B × EdgeStyle)) {c : List (B × EdgeStyle)}
    (rest : M.MixedGraph R (l ++ [(s, .dashed)] ++ r) c) :
    ¬MixedGraph.IsSolid (.layer l (MixedPiece.solidToDashed s) r rest) ∧
      ¬MixedGraph.IsDashed (.layer l (MixedPiece.solidToDashed s) r rest) := by
  constructor
  · intro h
    exact absurd (h _ (.tail _ (mem_levels_self rest)) (s, .dashed) (by simp)) (by simp)
  · intro h
    exact absurd (h _ (.head _) (s, .solid) (by simp)) (by simp)

section Eval

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : M.Realization k h}
  {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  (G : P.SoergelGenerators C)

local notation "𝓡" => SymmetricAlgebra k (Module.Dual k h)

/-- The start dot evaluates to the start dot of `G`, up to the right unitor of `B_s`.
Catalogue: rt-def-soergel-graph. -/
theorem eval_dotGraph :
    (dotGraph (M := M) (R := 𝓡) s).eval G ≫ (ρ_ (G.obj s)).hom = G.startDot s := by
  change (((λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫
    (𝟙_ C ◁ (G.startDot s ≫ (ρ_ (G.obj s)).inv)) ▷ 𝟙_ C ≫ (λ_ (G.obj s ⊗ 𝟙_ C)).hom ▷ 𝟙_ C ≫
      (α_ _ _ _).hom ≫ G.obj s ◁ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _) ≫ (ρ_ (G.obj s)).hom = _
  monoidal

/-- A box evaluates to the box of `G`.
Catalogue: rt-def-soergel-graph. -/
theorem eval_boxGraph (f : 𝓡) : (boxGraph (M := M) f).eval G = (G.box f : 𝟙_ C ⟶ 𝟙_ C) := by
  obtain ⟨g, hg⟩ : ∃ g : 𝟙_ C ⟶ 𝟙_ C, (G.box f : End (𝟙_ C)) = g := ⟨_, rfl⟩
  change ((λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫ (𝟙_ C ◁ (G.box f : End (𝟙_ C))) ▷ 𝟙_ C ≫
    (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ = _
  rw [hg]
  monoidal

/-- The barbell evaluates to the start dot followed by the end dot.
Catalogue: rt-def-soergel-graph. -/
theorem eval_barbellGraph :
    (barbellGraph (M := M) (R := 𝓡) s).eval G = G.startDot s ≫ G.endDot s := by
  change ((λ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).inv ▷ 𝟙_ C ≫
    (𝟙_ C ◁ (G.startDot s ≫ (ρ_ (G.obj s)).inv)) ▷ 𝟙_ C ≫ (λ_ (G.obj s ⊗ 𝟙_ C)).hom ▷ 𝟙_ C ≫
      (α_ _ _ _).hom ≫ G.obj s ◁ (λ_ (𝟙_ C)).hom) ≫
    ((G.obj s ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv) ≫ (λ_ (G.obj s ⊗ 𝟙_ C)).inv ▷ 𝟙_ C ≫
      (𝟙_ C ◁ ((ρ_ (G.obj s)).hom ≫ G.endDot s)) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫
        (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ = _
  monoidal

/-- The adjoint of the start dot evaluates to the end dot of `G`, up to the right unitor.
Catalogue: rt-def-adjoint-morphism. -/
theorem eval_adjoint_dotGraph :
    (ρ_ (G.obj s)).inv ≫ (dotGraph (M := M) (R := 𝓡) s).adjoint.eval G = G.endDot s := by
  change (ρ_ (G.obj s)).inv ≫ ((G.obj s ◁ (λ_ (𝟙_ C)).inv ≫ (α_ _ _ _).inv) ≫
      (λ_ (G.obj s ⊗ 𝟙_ C)).inv ▷ 𝟙_ C ≫
      (𝟙_ C ◁ ((ρ_ (G.obj s)).hom ≫ G.endDot s)) ▷ 𝟙_ C ≫ (λ_ (𝟙_ C)).hom ▷ 𝟙_ C ≫
        (λ_ (𝟙_ C)).hom) ≫ 𝟙 _ = _
  monoidal

/-- The identity strand twisted down on the right is the cap: they are twists of each other.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem isTwist_id_capGraph :
    PlanarGraph.IsTwist G ⟨[s], [s], (StringDiagram.id [s] : M.PlanarGraph 𝓡 [s] [s])⟩
      ⟨[s, s], [], capGraph s⟩ :=
  .rel _ _ (.inl (PlanarGraph.SimpleTwist.downRight (b := []) (StringDiagram.id [s])))

/-- Being twists is symmetric: the cap is a twist of the identity strand.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem isTwist_capGraph_id :
    PlanarGraph.IsTwist G ⟨[s, s], [], capGraph s⟩
      ⟨[s], [s], (StringDiagram.id [s] : M.PlanarGraph 𝓡 [s] [s])⟩ :=
  .symm _ _ (isTwist_id_capGraph s G)

variable {G} in
/-- Twists preserve the number of boundary points.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem IsTwist.length_eq {d e : (a : List B) × (b : List B) × M.PlanarGraph 𝓡 a b}
    (h : PlanarGraph.IsTwist G d e) : d.1.length + d.2.1.length = e.1.length + e.2.1.length := by
  unfold PlanarGraph.IsTwist at h
  induction h with
  | rel x y hr =>
    rcases hr with hr | ⟨z, -, rfl⟩
    · cases hr <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega
    · rfl
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- The empty graph is not a twist of the identity strand.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem not_isTwist_empty_id :
    ¬PlanarGraph.IsTwist G ⟨[], [], (StringDiagram.id [] : M.PlanarGraph 𝓡 [] [])⟩
      ⟨[s], [s], StringDiagram.id [s]⟩ :=
  fun h ↦ by simpa using IsTwist.length_eq h

/-- The morphism denoted by a closed graph; a graph with boundary lines has none. -/
def closedValue : ((a : List B) × (b : List B) × M.PlanarGraph 𝓡 a b) → Option (𝟙_ C ⟶ 𝟙_ C)
  | ⟨[], [], d⟩ => some (d.eval G)
  | _ => none

/-- A closed graph has no line to twist: two closed graphs are twists of each other exactly when
they denote the same morphism.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem isTwist_closed_iff (d e : M.PlanarGraph 𝓡 [] []) :
    PlanarGraph.IsTwist G ⟨[], [], d⟩ ⟨[], [], e⟩ ↔ d.eval G = e.eval G := by
  refine ⟨fun h ↦ ?_, fun h ↦ .rel _ _ (.inr ⟨e, h.symm, rfl⟩)⟩
  have key : ∀ x y, PlanarGraph.IsTwist G x y → closedValue G x = closedValue G y := by
    intro x y h
    unfold PlanarGraph.IsTwist at h
    induction h with
    | rel x y hr =>
      rcases hr with hr | ⟨z, hz, rfl⟩
      · cases hr with
        | downRight d => rename_i a b _; cases a <;> cases b <;> rfl
        | downLeft d => rename_i a b _; cases a <;> rfl
        | upRight d => rename_i a b _; cases a <;> cases b <;> rfl
        | upLeft d => rename_i a b _; cases a <;> rfl
      · obtain ⟨_ | ⟨_, a⟩, _ | ⟨_, b⟩, x⟩ := x
        · exact congrArg some hz.symm
        all_goals rfl
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  exact Option.some_injective _ (key _ _ h)

/-- The end dot twisted up on the left is the start dot: the two dots are twists of each other
once `B_s` has its counit (a splitting vertex with a dot on its right leg is a strand).
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem isTwist_endDot_startDot
    (hc : G.split s ≫ G.obj s ◁ G.endDot s ≫ (ρ_ _).hom = 𝟙 (G.obj s)) :
    PlanarGraph.IsTwist G ⟨[s], [], (.layer [] (GraphPiece.endDot s) [] (.id _) :
        M.PlanarGraph 𝓡 [s] [])⟩ ⟨[], [s], dotGraph s⟩ := by
  refine .trans _ _ _ (.rel _ _ (.inl (.upLeft (a := []) _))) (.rel _ _ (.inr ⟨_, ?_, rfl⟩))
  change StringDiagram.layerHom G.obj [] (GraphPiece.eval G (.startDot s)) [] ≫ 𝟙 _ =
    StringDiagram.layerHom G.obj [] (GraphPiece.eval G (.cup s)) [] ≫
      StringDiagram.layerHom G.obj [s] (GraphPiece.eval G (.endDot s)) [] ≫ 𝟙 _
  have hd : G.startDot s = G.cup s ≫ G.obj s ◁ G.endDot s ≫ (ρ_ _).hom := by
    rw [Realization.SoergelGenerators.cup, Category.assoc, hc, Category.comp_id]
  dsimp only [StringDiagram.layerHom, List.nil_append, List.cons_append, List.append_nil,
    StringDiagram.tensorWordAppend, GraphPiece.eval, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, StringDiagram.tensorWord]
  repeat (first | erw [Iso.trans_hom] | erw [Iso.trans_inv] | erw [Iso.symm_hom] |
    erw [Iso.symm_inv] | erw [whiskerLeftIso_hom] | erw [whiskerLeftIso_inv])
  rw [hd]
  monoidal

/-- The merging vertex twisted up on the left is the splitting vertex: the two trivalent vertices
are twists of each other once `B_s` has its unit and the Frobenius relation.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem isTwist_merge_split
    (hu : (λ_ _).inv ≫ G.startDot s ▷ G.obj s ≫ G.merge s = 𝟙 (G.obj s))
    (hf : G.merge s ≫ G.split s = G.split s ▷ G.obj s ≫ (α_ _ _ _).hom ≫ G.obj s ◁ G.merge s) :
    PlanarGraph.IsTwist G ⟨[s, s], [s], (.layer [] (GraphPiece.merge s) [] (.id _) :
        M.PlanarGraph 𝓡 [s, s] [s])⟩ ⟨[s], [s, s], (.layer [] (GraphPiece.split s) [] (.id _) :
        M.PlanarGraph 𝓡 [s] [s, s])⟩ := by
  refine .trans _ _ _ (.rel _ _ (.inl (.upLeft (a := [s]) _))) (.rel _ _ (.inr ⟨_, ?_, rfl⟩))
  change StringDiagram.layerHom G.obj [] (GraphPiece.eval G (.split s)) [] ≫ 𝟙 _ =
    StringDiagram.layerHom G.obj [] (GraphPiece.eval G (.cup s)) [s] ≫
      StringDiagram.layerHom G.obj [s] (GraphPiece.eval G (.merge s)) [] ≫ 𝟙 _
  have hs : G.split s =
      (λ_ _).inv ≫ G.cup s ▷ G.obj s ≫ (α_ _ _ _).hom ≫ G.obj s ◁ G.merge s := by
    rw [Realization.SoergelGenerators.cup, comp_whiskerRight, Category.assoc, ← hf, reassoc_of% hu]
  dsimp only [StringDiagram.layerHom, List.nil_append, List.cons_append, List.append_nil,
    StringDiagram.tensorWordAppend, GraphPiece.eval, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv, StringDiagram.tensorWord]
  repeat (first | erw [Iso.trans_hom] | erw [Iso.trans_inv] | erw [Iso.symm_hom] |
    erw [Iso.symm_inv] | erw [whiskerLeftIso_hom] | erw [whiskerLeftIso_inv])
  rw [hs]
  monoidal

/-- In the calculus, start dot and end dot are twists of each other, and so are the merging and
the splitting trivalent vertex (Elias–Khovanov, p. 19).
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem isTwist_dots_and_trivalent {W : Type*} [Group W] {cs : CoxeterSystem M W}
    (D : P.DiagrammaticHeckeModel cs) :
    PlanarGraph.IsTwist D.gens ⟨[s], [], (.layer [] (GraphPiece.endDot s) [] (.id _) :
        M.PlanarGraph 𝓡 [s] [])⟩ ⟨[], [s], dotGraph s⟩ ∧
      PlanarGraph.IsTwist D.gens ⟨[s, s], [s], (.layer [] (GraphPiece.merge s) [] (.id _) :
        M.PlanarGraph 𝓡 [s, s] [s])⟩ ⟨[s], [s, s], (.layer [] (GraphPiece.split s) [] (.id _) :
        M.PlanarGraph 𝓡 [s] [s, s])⟩ :=
  ⟨isTwist_endDot_startDot s D.gens (D.counit' s),
    isTwist_merge_split s D.gens (D.unit s) (D.frobenius s)⟩

end Eval

end CoxeterMatrix

namespace CategoryTheory

/-- The identity is cyclic for any fixed biadjunction.
Catalogue: rt-def-cyclic-morphism. -/
theorem isCyclicMorphism_id {C : Type*} [Category C] [MonoidalCategory C] {X X' : C}
    (p : ExactPairing X X') (q : ExactPairing X' X) : IsCyclicMorphism p q p q (𝟙 X) := by
  unfold IsCyclicMorphism
  rw [@rightAdjointMate_id _ _ _ X (@HasRightDual.mk _ _ _ X X' p)]
  exact @rightAdjointMate_id _ _ _ X' (@HasRightDual.mk _ _ _ X' X q)

/-- Multiplication by `2` on the unit of `ModuleCat ℚ`, as an isomorphism. -/
noncomputable def twoIso : 𝟙_ (ModuleCat.{0} ℚ) ≅ 𝟙_ (ModuleCat.{0} ℚ) where
  hom := ModuleCat.ofHom (X := 𝟙_ (ModuleCat.{0} ℚ)) (Y := 𝟙_ (ModuleCat.{0} ℚ))
    ((2 : ℚ) • LinearMap.id)
  inv := ModuleCat.ofHom (X := 𝟙_ (ModuleCat.{0} ℚ)) (Y := 𝟙_ (ModuleCat.{0} ℚ))
    ((1 / 2 : ℚ) • LinearMap.id)
  hom_inv_id := by ext; norm_num [smul_smul]
  inv_hom_id := by ext; norm_num [smul_smul]

/-- The identity of `𝟙` in `ModuleCat ℚ` is not cyclic when the first pairing of `𝟙 ⊣ 𝟙 ⊣ 𝟙`
is rescaled by `2` (its 360° rotation is `½`): cyclicity depends on the fixed adjunctions.
Catalogue: rt-def-cyclic-morphism. -/
theorem not_isCyclicMorphism_rescaled :
    ¬IsCyclicMorphism (exactPairingCongrLeft twoIso) exactPairingUnit exactPairingUnit
      exactPairingUnit (𝟙 (𝟙_ (ModuleCat.{0} ℚ))) := by
  intro h
  unfold IsCyclicMorphism at h
  have key : twoIso.inv = 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) := by
    have e₁ : @ExactPairing.coevaluation' _ _ _ _ _ (exactPairingCongrLeft twoIso) =
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ twoIso.inv ▷ 𝟙_ (ModuleCat.{0} ℚ) := rfl
    have e₂ : @ExactPairing.coevaluation' _ _ _ _ _ (exactPairingUnit (C := ModuleCat.{0} ℚ)) =
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).inv := rfl
    have e₃ : @ExactPairing.evaluation' _ _ _ _ _ (exactPairingUnit (C := ModuleCat.{0} ℚ)) =
        (ρ_ (𝟙_ (ModuleCat.{0} ℚ))).hom := rfl
    rw [← h]
    simp only [rightAdjointMate, ExactPairing.coevaluation, ExactPairing.evaluation]
    erw [e₁, e₂, e₃]
    monoidal
  have := congrArg (fun g ↦ g.hom (1 : ℚ)) key
  norm_num [twoIso] at this

end CategoryTheory

namespace CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {R : Type v}

/-- If a composite has no horizontal tangent, neither has its upper part. -/
theorem PlanarGraph.hasNoTurn_of_comp_right {a b c : List B} (d : M.PlanarGraph R a b)
    (e : M.PlanarGraph R b c) (h : PlanarGraph.HasNoTurn (StringDiagram.comp d e)) :
    e.HasNoTurn := by
  induction d with
  | id _ => exact h
  | layer l f r rest ih => exact ih e h.2

/-- If a composite has no horizontal tangent, neither has its lower part. -/
theorem PlanarGraph.hasNoTurn_of_comp_left {a b c : List B} (d : M.PlanarGraph R a b)
    (e : M.PlanarGraph R b c) (h : PlanarGraph.HasNoTurn (StringDiagram.comp d e)) :
    d.HasNoTurn := by
  induction d with
  | id _ => trivial
  | layer l f r rest ih => exact ⟨h.1, ih e h.2⟩

/-- Transport along equalities of boundary words keeps the absence of horizontal tangents. -/
theorem PlanarGraph.hasNoTurn_of_cast {a b a' b' : List B} (ha : a = a') (hb : b = b')
    (d : M.PlanarGraph R a b) (h : PlanarGraph.HasNoTurn (StringDiagram.cast ha hb d)) :
    d.HasNoTurn := by
  subst ha
  subst hb
  exact h

/-- Every simple twist of a graph has a horizontal tangent: the cap or cup that it adds. -/
theorem PlanarGraph.SimpleTwist.not_hasNoTurn
    {d e : (a : List B) × (b : List B) × M.PlanarGraph R a b}
    (h : PlanarGraph.SimpleTwist d e) : ¬e.2.2.HasNoTurn := by
  intro hn
  cases h with
  | downRight d =>
    exact Bool.noConfusion (PlanarGraph.hasNoTurn_of_cast _ _ _
      (PlanarGraph.hasNoTurn_of_comp_right _ _ hn)).1
  | downLeft d => exact Bool.noConfusion (PlanarGraph.hasNoTurn_of_comp_right _ _ hn).1
  | upRight d =>
    exact Bool.noConfusion (PlanarGraph.hasNoTurn_of_cast _ _ _
      (PlanarGraph.hasNoTurn_of_comp_left _ _ hn)).1
  | upLeft d => exact Bool.noConfusion (PlanarGraph.hasNoTurn_of_comp_left _ _ hn).1

variable (s : B)

/-- The Merge graph (one layer) is not a simple twist of the Split graph: the graph-level relation
relates representatives by literal equality, and every simple twist adds a cap or cup layer,
which the Merge graph has not. Elias–Khovanov p. 19 make Merge a simple twist of Split as a
morphism, by relations (3.6), (3.7).
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem not_simpleTwist_split_merge :
    ¬PlanarGraph.SimpleTwist
      ⟨[s], [s, s], (.layer [] (GraphPiece.split s) [] (.id _) : M.PlanarGraph R [s] [s, s])⟩
      ⟨[s, s], [s], (.layer [] (GraphPiece.merge s) [] (.id _) : M.PlanarGraph R [s, s] [s])⟩ :=
  fun h ↦ h.not_hasNoTurn ⟨rfl, trivial⟩

/-- The Split graph twisted down on the right (a Split layer, then a cap on the right: two layers)
is a simple twist of the Split graph.
Catalogue: rt-def-twist-diagrammatic-morphism. -/
theorem simpleTwist_split_twistDownRight :
    PlanarGraph.SimpleTwist
      ⟨[s], [s, s], (.layer [] (GraphPiece.split s) [] (.id _) : M.PlanarGraph R [s] [s, s])⟩
      ⟨[s, s], [s], PlanarGraph.twistDownRight (b := [s])
        (.layer [] (GraphPiece.split s) [] (.id _) : M.PlanarGraph R [s] [s, s])⟩ :=
  .downRight (b := [s]) _

end CoxeterMatrix
