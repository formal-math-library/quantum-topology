import Canon.RepresentationTheory.Soergel.Diagrammatic.PathMorphism
import Canon.RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Standard
import Mathlib.CategoryTheory.Category.Preorder
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

open CategoryTheory MonoidalCategory

namespace CoxeterSystem

/-- The coloured-dot sequence determines the expression (and so `BS(x)`): distinct colours.
Catalogue: rt-not-coloring-simple-reflections. -/
theorem coloredDots_injective {B Col : Type*} (c : _) :
    Function.Injective (coloredDots (B := B) (Col := Col) c) :=
  fun _ _ h ↦ List.map_injective_iff.mpr c.injective h

/-- The dots of `BS(x y) = BS(x) ⊗ BS(y)` are those of `x` followed by those of `y`.
Catalogue: rt-not-coloring-simple-reflections. -/
theorem coloredDots_append {B Col : Type*} (c : B ↪ Col) (x y : List B) :
    coloredDots c (x ++ y) = coloredDots c x ++ coloredDots c y :=
  List.map_append

/-- Degenerate case: only the empty expression (`BS(∅) = R`) has the empty dot sequence.
Catalogue: rt-not-coloring-simple-reflections. -/
theorem coloredDots_eq_nil_iff {B Col : Type*} (c : B ↪ Col) (x : List B) :
    coloredDots c x = [] ↔ x = [] :=
  List.map_eq_nil_iff

/-- Colouring `s₀, s₁` by `0, 1`, the expression `s₀ s₀ s₁` gives the dots `0, 0, 1`, in order.
Catalogue: rt-not-coloring-simple-reflections. -/
theorem coloredDots_fin_two :
    coloredDots Fin.valEmbedding ([0, 0, 1] : List (Fin 2)) = [0, 0, 1] :=
  rfl

end CoxeterSystem

namespace CoxeterMatrix

/-- In type `A`, `j` is far apart from `i` exactly when `m_ij = 2` (the colours commute).
Catalogue: rt-not-color-convention-strand-labels-far-apart-indices. -/
theorem isFarApart_singleton_iff {n : ℕ} (i j : Fin n) :
    IsFarApart {i} j ↔ CoxeterMatrix.A n i j = 2 := by
  change (∀ i' ∈ ({i} : Set (Fin n)), 1 < |(j : ℤ) - i'|) ↔
    (if i = j then 1 else if (j : ℕ) + 1 = i ∨ (i : ℕ) + 1 = j then 3 else 2) = 2
  simp only [Set.mem_singleton_iff, forall_eq, lt_abs]
  split_ifs with h₁ h₂ <;> (try rw [Fin.ext_iff] at h₁) <;> constructor <;> intro _ <;> omega

/-- Elias–Khovanov's rule: far apart from a picture coloured `i, i + 1` means `j < i - 1` or
`j > i + 2`.
Catalogue: rt-not-color-convention-strand-labels-far-apart-indices. -/
theorem isFarApart_pair_iff {n : ℕ} (i i' j : Fin n) (hi : (i' : ℕ) = i + 1) :
    IsFarApart {i, i'} j ↔ (j : ℕ) + 1 < i ∨ (i : ℕ) + 2 < j := by
  simp only [IsFarApart, Set.mem_insert_iff, Set.mem_singleton_iff, forall_eq_or_imp, forall_eq,
    lt_abs]
  constructor <;> intro _ <;> omega

/-- Degenerate case: every colour is far apart from the empty picture.
Catalogue: rt-not-color-convention-strand-labels-far-apart-indices. -/
theorem isFarApart_empty {n : ℕ} (j : Fin n) : IsFarApart ∅ j :=
  fun _ h ↦ h.elim

/-- No colour is far apart from a picture of its own colour.
Catalogue: rt-not-color-convention-strand-labels-far-apart-indices. -/
theorem not_isFarApart_self {n : ℕ} (i : Fin n) : ¬ IsFarApart {i} i := by
  simp [IsFarApart]

/-- Type `A₄` (colours `Fin 4`): colour `2` is far apart from a picture coloured `0`, colour `1`
(adjacent to `0`) is not.
Catalogue: rt-not-color-convention-strand-labels-far-apart-indices. -/
theorem isFarApart_fin_four :
    IsFarApart ({0} : Set (Fin 4)) 2 ∧ ¬ IsFarApart ({0} : Set (Fin 4)) 1 := by
  simp only [IsFarApart, Set.mem_singleton_iff, forall_eq]
  decide

end CoxeterMatrix

namespace Quiver.Path

/-- On two vertices `0 ≤ 1`, the empty path at `0` is not complete.
Catalogue: rt-def-complete-path-graph. -/
theorem not_isComplete_nil_fin_two : ¬ (Quiver.Path.nil : Quiver.Path (0 : Fin 2) 0).IsComplete :=
  fun h ↦ absurd (h 1) (by decide)

/-- Catalogue: rt-def-complete-path-graph. -/
theorem isComplete_fin_two :
    ((Quiver.Path.nil.cons (𝟙 (0 : Fin 2))).cons
      (homOfLE (by decide) : (0 : Fin 2) ⟶ 1)).IsComplete :=
  by unfold Quiver.Path.IsComplete; decide

/-- A complete path in a finite graph has at least `|V| - 1` edges.
Catalogue: rt-def-complete-path-graph. -/
theorem IsComplete.card_le_length_add_one {V : Type*} [Quiver V] [Fintype V] [DecidableEq V]
    {a b : V} {p : Quiver.Path a b} (hp : p.IsComplete) : Fintype.card V ≤ p.length + 1 := by
  rw [← Quiver.Path.vertices_length]
  calc Fintype.card V = (Finset.univ : Finset V).card := Finset.card_univ.symm
    _ ≤ p.vertices.toFinset.card := Finset.card_le_card fun v _ ↦ List.mem_toFinset.mpr (hp v)
    _ ≤ p.vertices.length := List.toFinset_card_le _

end Quiver.Path

namespace CoxeterMatrix.Realization.SoergelGenerators

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {C : Type*}
  [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C] (G : P.SoergelGenerators C)
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {w : W}

/-- The path morphism of a concatenation is the composite, in order.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem pathMorphism_comp {x y z : cs.RexGraph w} (p : Quiver.Path x y) (q : Quiver.Path y z) :
    G.pathMorphism (p.comp q) = G.pathMorphism p ≫ G.pathMorphism q := by
  induction q with
  | nil => exact (Category.comp_id _).symm
  | cons q e ih =>
    change G.pathMorphism (p.comp q) ≫ G.braidMoveHom e =
      G.pathMorphism p ≫ G.pathMorphism q ≫ G.braidMoveHom e
    rw [ih, Category.assoc]

/-- If the `2m_st`-valent vertices are invertible (as in `D^std`), every path morphism is.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem isIso_pathMorphism (hv : ∀ s t hst hm, IsIso (G.vertex s t hst hm))
    {x y : cs.RexGraph w} (p : Quiver.Path x y) : IsIso (G.pathMorphism p) := by
  induction p with
  | nil => exact inferInstanceAs (IsIso (𝟙 _))
  | cons p e ih =>
    have := hv (Subtype.val e).s (Subtype.val e).t (Subtype.val e).ne (Subtype.val e).finite
    have : IsIso (G.braidMoveHom e) := by unfold braidMoveHom; infer_instance
    exact inferInstanceAs (IsIso (G.pathMorphism p ≫ G.braidMoveHom e))

/-- No path morphism takes `s` to the right when `ws > w`.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem not_isPathMorphismTakingRight {x y : cs.RexGraph w} {s : B} (hs : ¬ cs.IsRightDescent w s)
    (f : G.wordObj x.word ⟶ G.wordObj y.word) : ¬ G.IsPathMorphismTakingRight x s f := by
  rintro ⟨hy, -⟩
  obtain ⟨l, hl⟩ := List.getLast?_eq_some_iff.mp hy
  have hr : cs.length (cs.wordProd y.word) = y.word.length := y.reduced
  have h1 : cs.length w = l.length + 1 := by
    rw [← y.prod, hr, hl, List.length_append, List.length_singleton]
  have h2 : w * cs.simple s = cs.wordProd l := by
    rw [← y.prod, hl, cs.wordProd_append, cs.wordProd_singleton, mul_assoc,
      cs.simple_mul_simple_self, mul_one]
  apply hs
  change cs.length (w * cs.simple s) < cs.length w
  rw [h2, h1]
  exact Nat.lt_succ_of_le (cs.length_wordProd_le l)

/-- A reduced expression already ending in `s` is taken to the right by the empty path: the
identity is a path morphism taking `s` to the right.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem isPathMorphismTakingRight_id {x : cs.RexGraph w} {s : B}
    (hx : x.word.getLast? = some s) :
    G.IsPathMorphismTakingRight x s (𝟙 _) :=
  ⟨hx, .nil, rfl⟩

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterSystem.A2Model

open CoxeterSystem RT.Witnesses.RepresentationTheory.Soergel.Diagrammatic.Standard

/-- The Coxeter system of type `A₂` (`W ≅ S₃`). -/
abbrev csA2 : CoxeterSystem (CoxeterMatrix.A 2) (CoxeterMatrix.A 2).Group := cs₂

/-- The longest element `w₀ = s₀ s₁ s₀` of `W(A₂)`. -/
noncomputable def w₀ : (CoxeterMatrix.A 2).Group := csA2.wordProd [0, 1, 0]

/-- `s₁s₀s₁` is the braid word `braidWord M 0 1`; `s₀s₁s₀` is `braidWord M 1 0`. -/
theorem braidWord_01 : braidWord (CoxeterMatrix.A 2) 0 1 = [1, 0, 1] := by decide

/-- `s₀s₁s₀` is the braid word `braidWord M 1 0` of type `A₂` (`m₁₀ = 3`). -/
theorem braidWord_10 : braidWord (CoxeterMatrix.A 2) 1 0 = [0, 1, 0] := by decide

/-- The braid relation `s₀s₁s₀ = s₁s₀s₁` in `W(A₂)`. -/
theorem wordProd_101 : csA2.wordProd [1, 0, 1] = w₀ := by
  rw [w₀, ← braidWord_01, ← braidWord_10, wordProd_braidWord_eq]

/-- The vertex `s₀s₁s₀` of `Rex(w₀)` in type `A₂` (Standard's `rexSTS`).
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.3 (p. 41). -/
noncomputable def rex010 : csA2.RexGraph w₀ := rexSTS

/-- The vertex `s₁s₀s₁` of `Rex(w₀)` in type `A₂`. -/
noncomputable def rex101 : csA2.RexGraph w₀ where
  word := [1, 0, 1]
  reduced := by
    unfold CoxeterSystem.IsReduced
    rw [wordProd_101]
    exact isReduced_sts
  prod := wordProd_101

/-- The braid move `sts ↦ tst` of the `6`-valent vertex in type `A₂` (`s = s₀`, `t = s₁`,
`m_st = 3`, empty prefix and suffix): `s₁s₀s₁ ↦ s₀s₁s₀`. -/
def braidMove101 : (CoxeterMatrix.A 2).BraidMove where
  pre := []
  s := 0
  t := 1
  post := []
  ne := by decide
  finite := by decide

/-- The arrow `s₁s₀s₁ → s₀s₁s₀` of `Rex(w₀)` in type `A₂`: the braid move `braidMove101`.
See more: Libedinsky, *Gentle introduction to Soergel bimodules I*, §6.3 (p. 41). -/
noncomputable def arrow101 : rex101 ⟶ rex010 :=
  ⟨braidMove101, by decide, by decide⟩

/-- `Rex(w₀)` in type `A₂` has a path of length one between its two vertices. -/
noncomputable def pathA2 : Quiver.Path rex101 rex010 :=
  arrow101.toPath

end CoxeterSystem.A2Model

namespace CoxeterMatrix.Realization.SoergelGenerators

open CoxeterSystem.A2Model

/-- Test (type `A₂`, Libedinsky §6.3): the single braid move `s₁s₀s₁ → s₀s₁s₀` (the
`6`-valent vertex) is a path morphism from `s₁s₀s₁` taking `s₀` to the right.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem isPathMorphismTakingRight_pathA2 {k h : Type*} [CommRing k] [AddCommGroup h]
    [Module k h] [Module.Free k h] [Module.Finite k h] {P : (CoxeterMatrix.A 2).Realization k h}
    {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear k C]
    (G : P.SoergelGenerators C) :
    G.IsPathMorphismTakingRight rex101 0 (G.pathMorphism pathA2) :=
  ⟨rfl, pathA2, rfl⟩

end CoxeterMatrix.Realization.SoergelGenerators

namespace CoxeterMatrix.Realization.SoergelGenerators

/-- With invertible `2m_st`-valent vertices every path morphism is invertible, in type `I₂(2)`
over `ModuleCat (ZMod 2)`: fails if the empty path gives `0`, or a braid move forgets the vertex.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem isIso_pathMorphism_typeI :
    ∀ (P : (CoxeterMatrix.I 0).Realization (ZMod 2) (ZMod 2))
      (G : P.SoergelGenerators (ModuleCat.{0} (ZMod 2))),
      (∀ s t hst hm, IsIso (G.vertex s t hst hm)) → ∀ {w : (CoxeterMatrix.I 0).Group}
      {x y : (CoxeterMatrix.I 0).toCoxeterSystem.RexGraph w} (p : Quiver.Path x y),
      IsIso (G.pathMorphism p) :=
  fun _ G hv _ _ _ p ↦ isIso_pathMorphism G hv p

/-- In type `I₂(2)` over `ModuleCat (ZMod 2)`, a reduced expression ending in `s` is taken to
the right by the identity: fails if `s` is read at the start of the word.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem isPathMorphismTakingRight_id_typeI :
    ∀ (P : (CoxeterMatrix.I 0).Realization (ZMod 2) (ZMod 2))
      (G : P.SoergelGenerators (ModuleCat.{0} (ZMod 2))) {w : (CoxeterMatrix.I 0).Group}
      (x : (CoxeterMatrix.I 0).toCoxeterSystem.RexGraph w) (s : Fin 2),
      x.word.getLast? = some s → G.IsPathMorphismTakingRight x s (𝟙 _) :=
  fun _ G _ _ _ hx ↦ isPathMorphismTakingRight_id G hx

/-- In type `I₂(2)` over `ModuleCat (ZMod 2)`, nothing takes `s` to the right when `ws > w`:
fails if the condition that the target ends in `s` is dropped.
Catalogue: rt-def-path-morphism-reduced-expression-taking-simple-reflection-ri. -/
theorem not_isPathMorphismTakingRight_typeI :
    ∀ (P : (CoxeterMatrix.I 0).Realization (ZMod 2) (ZMod 2))
      (G : P.SoergelGenerators (ModuleCat.{0} (ZMod 2))) {w : (CoxeterMatrix.I 0).Group}
      {x y : (CoxeterMatrix.I 0).toCoxeterSystem.RexGraph w} {s : Fin 2},
      ¬ (CoxeterMatrix.I 0).toCoxeterSystem.IsRightDescent w s →
      ∀ f : G.wordObj x.word ⟶ G.wordObj y.word, ¬ G.IsPathMorphismTakingRight x s f :=
  fun _ G _ _ _ _ hs f ↦ not_isPathMorphismTakingRight G hs f

end CoxeterMatrix.Realization.SoergelGenerators
