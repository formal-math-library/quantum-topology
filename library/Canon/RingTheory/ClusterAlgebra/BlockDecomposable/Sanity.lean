import Canon.RingTheory.ClusterAlgebra.BlockDecomposable

namespace ClusterAlgebra

open BlockType

/-- A gluing map given by a table: vertex `i` of block `b` goes to `L[b][i]`. -/
def tableGlue {n : ℕ} (type : Fin n → BlockType) (k : ℕ) [NeZero k] (L : List (List ℕ)) :
    (Σ b : Fin n, Fin (type b).card) → Fin k :=
  fun w => Fin.ofNat k ((L.getD w.1 []).getD w.2 0)

/-- A two-variable statement over finite types, proved through one binder over the product. -/
theorem forall₂_of_prod {α β : Type*} {P : α → β → Prop} (h : ∀ p : α × β, P p.1 p.2) :
    ∀ a b, P a b := fun a b => h (a, b)

/-- A three-variable statement over finite types, proved through one binder over the product. -/
theorem forall₃_of_prod {α β γ : Type*} {P : α → β → γ → Prop}
    (h : ∀ p : α × β × γ, P p.1 p.2.1 p.2.2) : ∀ a b c, P a b c := fun a b c => h (a, b, c)

/-- `fromRel r` on `Fin (k + 1)` is connected if a parent map reaches `0` in `k` steps along
`r`-edges. -/
theorem connected_fromRel_of_parent {k : ℕ} (r : Fin (k + 1) → Fin (k + 1) → Prop)
    (p : Fin (k + 1) → Fin (k + 1)) (hp0 : p 0 = 0)
    (hp : ∀ v, v = 0 ∨ (p v ≠ v ∧ (r (p v) v ∨ r v (p v)))) (hroot : ∀ v, p^[k] v = 0) :
    (SimpleGraph.fromRel r).Connected := by
  have key : ∀ m v, (SimpleGraph.fromRel r).Reachable (p^[m] v) v := by
    intro m
    induction m with
    | zero => intro v; exact SimpleGraph.Reachable.refl _
    | succ m ih =>
      intro v
      rw [Function.iterate_succ_apply]
      rcases hp v with h | h
      · subst h; rw [hp0]; exact ih 0
      · exact (ih (p v)).trans ((SimpleGraph.fromRel_adj r _ _).2 h).reachable
  refine (SimpleGraph.connected_iff_exists_forall_reachable _).2 ⟨0, fun v => ?_⟩
  rw [← hroot v]
  exact key k v

/-- Two blocks of type I, glued along both outlet pairs in the same direction. -/
def gluingDouble : BlockGluing (Fin 2) where
  n := 2
  type := ![.one, .one]
  glue := tableGlue ![.one, .one] 2 [[0, 1], [0, 1]]
  surjective := by decide +kernel
  outlet_of_glue := by decide +kernel
  fiber_le_two := by decide +kernel

/-- Two blocks of type I, glued along both outlet pairs in opposite directions. -/
def gluingOpposite : BlockGluing (Fin 2) where
  n := 2
  type := ![.one, .one]
  glue := tableGlue ![.one, .one] 2 [[0, 1], [1, 0]]
  surjective := by decide +kernel
  outlet_of_glue := by decide +kernel
  fiber_le_two := by decide +kernel

/-- Two blocks of type I, glued along one outlet pair. -/
def gluingPath : BlockGluing (Fin 3) where
  n := 2
  type := ![.one, .one]
  glue := tableGlue ![.one, .one] 3 [[0, 1], [1, 2]]
  surjective := by decide +kernel
  outlet_of_glue := by decide +kernel
  fiber_le_two := by decide +kernel

/-- A block of type IV (identity labels) and a block of type I glued to its outlets reversed. -/
def gluingFourOne : BlockGluing (Fin 4) where
  n := 2
  type := ![.four, .one]
  glue := tableGlue ![.four, .one] 4 [[0, 1, 2, 3], [1, 0]]
  surjective := by decide +kernel
  outlet_of_glue := by decide +kernel
  fiber_le_two := by decide +kernel

/-- The quiver `Ã(2,2)`: `1 → 2 → 0` and `1 → 3 → 0`. -/
def affineA22 : Matrix (Fin 4) (Fin 4) ℕ :=
  Matrix.of fun i j => if (i.val, j.val) ∈ [(1, 2), (2, 0), (1, 3), (3, 0)] then 1 else 0

/-- `Γ(1,1)` (labels `a₁ b₀ b₁ b₂ b'₀`) from blocks II, I and IIIa. -/
def gluingAnnulus : BlockGluing (Fin 5) where
  n := 3
  type := ![.two, .one, .threeA]
  glue := tableGlue ![.two, .one, .threeA] 5 [[0, 3, 2], [0, 3], [2, 1, 4]]
  surjective := by decide +kernel
  outlet_of_glue := by decide +kernel
  fiber_le_two := by decide +kernel

/-- `Γ(1,1,1)` (labels `a₁ b₀ b₁ b₂ b₃ c₁`) from blocks II, I, I, II and I. -/
def gluingPants : BlockGluing (Fin 6) where
  n := 5
  type := ![.two, .one, .one, .two, .one]
  glue := tableGlue ![.two, .one, .one, .two, .one] 6
    [[0, 4, 3], [0, 4], [3, 2], [5, 1, 2], [5, 1]]
  surjective := by decide +kernel
  outlet_of_glue := by decide +kernel
  fiber_le_two := by decide +kernel

/-- `A₂` with its alternating colouring. -/
def colouringA2 : (⊤ : SimpleGraph (Fin 2)).Coloring Bool :=
  SimpleGraph.Coloring.mk (fun i => decide (i = 0)) fun {v w} h =>
    (by decide +kernel : ∀ p : Fin 2 × Fin 2, p.1 ≠ p.2 → decide (p.1 = 0) ≠ decide (p.2 = 0))
      (v, w) h

/-- `D₄` as the star on `Fin 4` with centre `0`. -/
def graphD4 : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun i j => i = 0 ∧ j ≠ 0

instance : DecidableRel graphD4.Adj := fun a b =>
  decidable_of_iff (a ≠ b ∧ ((a = 0 ∧ b ≠ 0) ∨ (b = 0 ∧ a ≠ 0))) 
    (SimpleGraph.fromRel_adj (fun i j : Fin 4 => i = 0 ∧ j ≠ 0) a b).symm

/-- `D₄` with its alternating colouring. -/
def colouringD4 : graphD4.Coloring Bool :=
  SimpleGraph.Coloring.mk (fun i => decide (i = 0)) fun {v w} h =>
    (by decide +kernel : ∀ p : Fin 4 × Fin 4, graphD4.Adj p.1 p.2 →
      decide (p.1 = 0) ≠ decide (p.2 = 0)) (v, w) h

/-- `Γ(2,2)`, abbreviated. -/
abbrev gamma22 := puncturedAnnulusDiagram 2 2

/-- `Γ(2,1,2)`, abbreviated. -/
abbrev gamma212 := pantsDiagram 2 1 2

/-- Every block is a graph without isolated vertices. -/
theorem blocks_no_isolated_vertex : ∀ t ∈ [one, two, threeA, threeB, four, five],
    ∀ k : Fin t.card, 0 < ∑ j : Fin t.card, (t.arrows k j + t.arrows j k) := by
  decide +kernel

/-- The outlets of block IV are exactly its vertices of degree 3 (the two sides of the digon). -/
theorem outlets_four : ∀ k : Fin 4,
    k.val < four.numOutlets ↔ ∑ j : Fin 4, (four.arrows k j + four.arrows j k) = 3 := by
  decide +kernel

/-- The outlet of block V is its unique vertex with two incoming and two outgoing arrows. -/
theorem outlets_five : ∀ k : Fin 5, k.val < five.numOutlets ↔
    (∑ j : Fin 5, five.arrows k j = 2 ∧ ∑ j : Fin 5, five.arrows j k = 2) := by
  decide +kernel

/-- A relabelled oriented triangle is a block (of type II). -/
theorem isBlock_orientedTriangle :
    IsBlock (Matrix.of fun i j : Fin 3 =>
      if (i.val, j.val) ∈ [(0, 2), (2, 1), (1, 0)] then 1 else 0) :=
  ⟨.two, Equiv.swap 1 2, forall₂_of_prod (by decide +kernel)⟩

/-- Two vertices and no arrows do not form a block. -/
theorem not_isBlock_twoIsolated : ¬ IsBlock (0 : Matrix (Fin 2) (Fin 2) ℕ) := by
  rintro ⟨t, e, h⟩
  have hc := Fintype.card_congr e
  simp only [Fintype.card_fin] at hc
  cases t
  case one =>
    have := h (e.symm ⟨0, by decide⟩) (e.symm ⟨1, by decide⟩)
    simp [BlockType.arrows, BlockType.edges] at this
  all_goals simp [BlockType.card] at hc

/-- FST Example 13.2: the two-vertex quiver with a double arrow is block-decomposable. -/
theorem isBlockDecomposable_doubleEdge :
    IsBlockDecomposable (Matrix.of ![![0, 2], ![0, 0]] : Matrix (Fin 2) (Fin 2) ℕ) :=
  ⟨gluingDouble, connected_fromRel_of_parent _ ![0, 0] rfl (by decide +kernel) (by decide +kernel),
    forall₂_of_prod (by decide +kernel)⟩

/-- FST Example 13.2: two isolated vertices form a block-decomposable quiver (two type I blocks
glued in opposite directions, then the 2-cycle removed). -/
theorem isBlockDecomposable_twoIsolated : IsBlockDecomposable (0 : Matrix (Fin 2) (Fin 2) ℕ) :=
  ⟨gluingOpposite,
    connected_fromRel_of_parent _ ![0, 0] rfl (by decide +kernel) (by decide +kernel),
    forall₂_of_prod (by decide +kernel)⟩

/-- FST Example 13.2: the oriented `A₃` quiver `0 → 1 → 2` is block-decomposable. -/
theorem isBlockDecomposable_pathA3 :
    IsBlockDecomposable (Matrix.of fun i j : Fin 3 => if j.val = i.val + 1 then 1 else 0) :=
  ⟨gluingPath, connected_fromRel_of_parent _ ![0, 0, 1] rfl (by decide +kernel) (by decide +kernel),
    forall₂_of_prod (by decide +kernel)⟩

/-- FST Remark 13.4: gluing a block of type I to a block of type IV gives `Ã(2,2)`. -/
theorem affineA22_eq_gluingFourOne :
    (∀ v v', affineA22 v v' = gluingFourOne.glued v v' - gluingFourOne.glued v' v) ∧
      IsBlockDecomposable affineA22 :=
  have h : ∀ v v', affineA22 v v' = gluingFourOne.glued v v' - gluingFourOne.glued v' v :=
    forall₂_of_prod (by decide +kernel)
  ⟨h, gluingFourOne,
    connected_fromRel_of_parent _ ![0, 0, 0, 0] rfl (by decide +kernel) (by decide +kernel), h⟩

/-- The empty quiver is not block-decomposable (its glued quiver is not connected). -/
theorem not_isBlockDecomposable_empty : ¬ IsBlockDecomposable (0 : Matrix (Fin 0) (Fin 0) ℕ) := by
  rintro ⟨g, hc, -⟩
  exact hc.nonempty.some.elim0

/-- A single vertex is not block-decomposable: every block has two vertices, which cannot be
glued to each other. -/
theorem not_isBlockDecomposable_singleVertex :
    ¬ IsBlockDecomposable (0 : Matrix (Fin 1) (Fin 1) ℕ) := by
  rintro ⟨g, -, -⟩
  obtain ⟨w, -⟩ := g.surjective 0
  have h2 : 2 ≤ (g.type w.1).card := by
    generalize g.type w.1 = t
    cases t <;> decide
  have := g.outlet_of_glue ⟨w.1, ⟨0, by omega⟩⟩ ⟨w.1, ⟨1, by omega⟩⟩ (Subsingleton.elim _ _)
    (fun h => absurd (congrArg (fun x : (Σ b, Fin (g.type b).card) => (x.2 : ℕ)) h) Nat.zero_ne_one)
  exact this.1 rfl

/-- `A₂ □ A₂` is an oriented square: every vertex has one outgoing and one incoming arrow, and
there are no 2-cycles. -/
theorem squareProduct_A2_A2 :
    (∀ x, ∑ y, squareProduct colouringA2 colouringA2 x y = 1 ∧
      ∑ y, squareProduct colouringA2 colouringA2 y x = 1) ∧
    ∀ x y, squareProduct colouringA2 colouringA2 x y = 0 ∨
      squareProduct colouringA2 colouringA2 y x = 0 :=
  ⟨by decide +kernel, forall₂_of_prod (by decide +kernel)⟩

/-- `A₂ □ D₄` (FST Figure 29) has 10 arrows and no 2-cycles. -/
theorem squareProduct_A2_D4 :
    ∑ x, ∑ y, squareProduct colouringA2 colouringD4 x y = 10 ∧
    ∀ x y, squareProduct colouringA2 colouringD4 x y = 0 ∨
      squareProduct colouringA2 colouringD4 y x = 0 :=
  ⟨by decide +kernel, forall₂_of_prod (by decide +kernel)⟩

/-- In `Γ(2,2)` the only double arrow is `a₂ ⇒ b₃`, and there are no 2-cycles. -/
theorem puncturedAnnulusDiagram_two_two_doubleArrow : ∀ x y,
    (puncturedAnnulusDiagram 2 2 x y = 2 ↔ x.val = 1 ∧ y.val = 5) ∧
      (puncturedAnnulusDiagram 2 2 x y = 0 ∨ puncturedAnnulusDiagram 2 2 y x = 0) :=
  forall₂_of_prod (by decide +kernel)

/-- Every triangle of `Γ(2,2)` is oriented. -/
theorem puncturedAnnulusDiagram_two_two_triangles : ∀ x y z,
    0 < gamma22 x y + gamma22 y x → 0 < gamma22 y z + gamma22 z y →
      0 < gamma22 z x + gamma22 x z →
      (0 < gamma22 x y ∧ 0 < gamma22 y z ∧ 0 < gamma22 z x) ∨
        (0 < gamma22 y x ∧ 0 < gamma22 z y ∧ 0 < gamma22 x z) :=
  forall₃_of_prod (by decide +kernel)

/-- `Γ(1,1)` is block-decomposable (FST Theorem 13.3: it comes from the once-punctured annulus). -/
theorem isBlockDecomposable_puncturedAnnulusDiagram_one_one :
    IsBlockDecomposable (puncturedAnnulusDiagram 1 1) :=
  ⟨gluingAnnulus,
    connected_fromRel_of_parent _ ![0, 2, 0, 0, 2] rfl (by decide +kernel) (by decide +kernel),
    forall₂_of_prod (by decide +kernel)⟩

/-- In `Γ(2,1,2)` the double arrows are exactly `a₂ ⇒ b₃` and `c₂ ⇒ b₀`, with no 2-cycles. -/
theorem pantsDiagram_two_one_two_doubleArrows : ∀ x y,
    (pantsDiagram 2 1 2 x y = 2 ↔ (x.val = 1 ∧ y.val = 5) ∨ (x.val = 7 ∧ y.val = 2)) ∧
      (pantsDiagram 2 1 2 x y = 0 ∨ pantsDiagram 2 1 2 y x = 0) :=
  forall₂_of_prod (by decide +kernel)

/-- Every triangle of `Γ(2,1,2)` is oriented. -/
theorem pantsDiagram_two_one_two_triangles : ∀ x y z,
    0 < gamma212 x y + gamma212 y x → 0 < gamma212 y z + gamma212 z y →
      0 < gamma212 z x + gamma212 x z →
      (0 < gamma212 x y ∧ 0 < gamma212 y z ∧ 0 < gamma212 z x) ∨
        (0 < gamma212 y x ∧ 0 < gamma212 z y ∧ 0 < gamma212 x z) :=
  forall₃_of_prod (by decide +kernel)

/-- `Γ(1,1,1)` is block-decomposable (FST Theorem 13.3: it comes from the pair of pants). -/
theorem isBlockDecomposable_pantsDiagram_one_one_one :
    IsBlockDecomposable (pantsDiagram 1 1 1) :=
  ⟨gluingPants,
    connected_fromRel_of_parent _ ![0, 5, 3, 0, 0, 2] rfl (by decide +kernel) (by decide +kernel),
    forall₂_of_prod (by decide +kernel)⟩

/-- `Γ(1,1)` is glued from three blocks. -/
theorem gluingAnnulus_n : gluingAnnulus.n = 3 := rfl

/-- The three blocks of `gluingAnnulus` have pairwise different types (II, I and IIIa). -/
theorem gluingAnnulus_type_injective : Function.Injective gluingAnnulus.type := by
  decide +kernel

/-- Eight block vertices are glued onto the five vertices of `Γ(1,1)`. -/
theorem gluingAnnulus_card_blockVertices :
    Fintype.card (Σ b : Fin gluingAnnulus.n, Fin (gluingAnnulus.type b).card) = 8 := by
  decide +kernel

/-- The gluing map of `Γ(1,1)` identifies vertices: it is not injective. -/
theorem gluingAnnulus_glue_not_injective : ¬ Function.Injective gluingAnnulus.glue := by
  decide +kernel

/-- The vertices `a₁`, `b₁`, `b₂` (labels `0`, `2`, `3`) of `Γ(1,1)` are the glued outlets, each
with two preimages; `b₀` and `b'₀` have one. -/
theorem gluingAnnulus_fiber_card : ∀ v : Fin 5,
    (Finset.univ.filter fun w => gluingAnnulus.glue w = v).card =
      if v.val ∈ [0, 2, 3] then 2 else 1 := by
  decide +kernel

end ClusterAlgebra
