import Canon.RepresentationTheory.Soergel.Bimodule
import Canon.RepresentationTheory.Soergel.PolynomialRing
import Mathlib.Algebra.FreeMonoid.Basic
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Graphs of the Soergel calculus as products of layers

A graph of the Soergel calculus of a realization, cut into horizontal slices each of which holds
one generator with vertical strands to its left and to its right, is a word in layers. Formal
linear combinations of such words form a monoid algebra, in which stacking is multiplication and
placing strands at the two sides is an algebra map. Words are not typed: `IsGraph` records that
a word composes from a bottom colour sequence to a top one, and its degree.

## Main definitions

* `CoxeterMatrix.Realization.Generator`: dots, trivalent vertices, `2m`-valent vertices, boxes.
* `CoxeterMatrix.Realization.IsGraph`: a word of layers is a graph of given boundary and degree.
* `CoxeterMatrix.Realization.graphCombinations`: the linear combinations of such graphs.
-/

noncomputable section

open Module
open CoxeterSystem (braidWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)

/-- The generators of the Soergel calculus of a realization: for each colour the two dots and the
two trivalent vertices, for two colours `s ≠ t` with `m_st` finite the `2m_st`-valent vertex, and
boxes holding a homogeneous element of `R = Sym(𝔥^*)`, with `𝔥^*` in degree two. Both orientations
of each dot and trivalent vertex are generators, as are both orders `(s, t)` and `(t, s)` of a
`2m`-valent vertex.

See more: elias-williamson-soergel-calculus p.37 -/
inductive Generator (P : M.Realization k h) : Type _
  /-- The dot whose strand leaves through the top. -/
  | startDot (s : B)
  /-- The dot whose strand enters from the bottom. -/
  | endDot (s : B)
  /-- The trivalent vertex with two strands below and one above. -/
  | merge (s : B)
  /-- The trivalent vertex with one strand below and two above. -/
  | split (s : B)
  /-- The `2m_st`-valent vertex. -/
  | vertex (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0)
  /-- A box holding the element `f` of `R`, of degree `i`. -/
  | box (i : ℤ) (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)

variable {P}

namespace Generator

/-- The colours of the strands at the bottom of a generator. -/
def bottom : P.Generator → List B
  | .startDot _ => []
  | .endDot s => [s]
  | .merge s => [s, s]
  | .split s => [s]
  | .vertex s t _ _ => braidWord M s t
  | .box _ _ => []

/-- The colours of the strands at the top of a generator. -/
def top : P.Generator → List B
  | .startDot s => [s]
  | .endDot _ => []
  | .merge s => [s]
  | .split s => [s, s]
  | .vertex s t _ _ => braidWord M t s
  | .box _ _ => []

/-- The degree of a generator: `1` for a dot, `-1` for a trivalent vertex, `0` for a
`2m`-valent vertex, and that of its polynomial for a box. -/
def degree : P.Generator → ℤ
  | .startDot _ => 1
  | .endDot _ => 1
  | .merge _ => -1
  | .split _ => -1
  | .vertex _ _ _ _ => 0
  | .box i _ => i

end Generator

variable (P) in
/-- A horizontal slice of a graph: strands on the left, one generator, strands on the right. -/
abbrev Layer : Type _ := List B × P.Generator × List B

namespace Layer

/-- The strands left of the generator. -/
def left (a : P.Layer) : List B := a.1

/-- The generator. -/
def gen (a : P.Layer) : P.Generator := a.2.1

/-- The strands right of the generator. -/
def right (a : P.Layer) : List B := a.2.2

@[simp] theorem left_mk (l r : List B) (g : P.Generator) : left (l, g, r) = l := rfl

@[simp] theorem gen_mk (l r : List B) (g : P.Generator) : gen (l, g, r) = g := rfl

@[simp] theorem right_mk (l r : List B) (g : P.Generator) : right (l, g, r) = r := rfl

/-- The colour sequence at the bottom of a layer. -/
def bottom (a : P.Layer) : List B := a.left ++ (a.gen.bottom ++ a.right)

/-- The colour sequence at the top of a layer. -/
def top (a : P.Layer) : List B := a.left ++ (a.gen.top ++ a.right)

/-- A layer with further strands `l` on its left and `r` on its right. -/
def whisker (l r : List B) (a : P.Layer) : P.Layer := ⟨l ++ a.left, a.gen, a.right ++ r⟩

@[simp] theorem whisker_nil (a : P.Layer) : a.whisker [] [] = a := by
  obtain ⟨l, g, r⟩ := a
  simp only [whisker, left_mk, gen_mk, right_mk, List.nil_append, List.append_nil]

theorem whisker_whisker (l l' r r' : List B) (a : P.Layer) :
    (a.whisker l r).whisker l' r' = a.whisker (l' ++ l) (r ++ r') := by
  simp only [whisker, left_mk, gen_mk, right_mk, List.append_assoc]

theorem bottom_whisker (l r : List B) (a : P.Layer) :
    (a.whisker l r).bottom = l ++ (a.bottom ++ r) := by
  simp [bottom, whisker]

theorem top_whisker (l r : List B) (a : P.Layer) :
    (a.whisker l r).top = l ++ (a.top ++ r) := by
  simp [top, whisker]

end Layer

/-- A word of layers, read from bottom to top, is a Soergel graph from the colour sequence `x` to
`y` of degree `n`: the layers fit, and the degrees of their generators add up to `n`.

See more: elias-williamson-soergel-calculus p.37 ; elias-williamson-soergel-calculus p.38
Convention: a graph is given by its horizontal slices, one vertex or box in each, both orientations of each vertex being allowed; cups and caps are composites, and isotopy is imposed by the relations. -/
def IsGraph : List P.Layer → List B → List B → ℤ → Prop
  | [], x, y, n => x = y ∧ n = 0
  | a :: ls, x, y, n => x = a.bottom ∧ IsGraph ls a.top y (n - a.gen.degree)

namespace IsGraph

theorem nil (x : List B) : IsGraph ([] : List P.Layer) x x 0 := ⟨rfl, rfl⟩

theorem cons (a : P.Layer) {ls : List P.Layer} {y : List B} {n : ℤ} (h : IsGraph ls a.top y n) :
    IsGraph (a :: ls) a.bottom y (a.gen.degree + n) :=
  ⟨rfl, by rwa [add_sub_cancel_left]⟩

/-- Induction on the layers of a graph. -/
theorem induction {motive : ∀ (ls : List P.Layer) (x y : List B) (n : ℤ), IsGraph ls x y n → Prop}
    (nil : ∀ x, motive [] x x 0 (.nil x))
    (cons : ∀ (a : P.Layer) {ls : List P.Layer} {y : List B} {n : ℤ} (h : IsGraph ls a.top y n),
      motive ls a.top y n h → motive (a :: ls) a.bottom y (a.gen.degree + n) (.cons a h))
    {ls : List P.Layer} {x y : List B} {n : ℤ} (h : IsGraph ls x y n) : motive ls x y n h := by
  induction ls generalizing x n with
  | nil =>
    obtain ⟨rfl, rfl⟩ := h
    exact nil x
  | cons a ls ih =>
    obtain ⟨rfl, h'⟩ := h
    obtain ⟨m, rfl⟩ : ∃ m, n = a.gen.degree + m := ⟨n - a.gen.degree, by ring⟩
    rw [add_sub_cancel_left] at h'
    exact cons a h' (ih h')

theorem append {ls ls' : List P.Layer} {x y z : List B} {m n : ℤ} (h : IsGraph ls x y m)
    (h' : IsGraph ls' y z n) : IsGraph (ls ++ ls') x z (m + n) := by
  induction h using IsGraph.induction with
  | nil x => simpa using h'
  | cons a _ ih =>
    rw [List.cons_append, add_assoc]
    exact .cons a (ih h')

theorem whisker (l r : List B) {ls : List P.Layer} {x y : List B} {n : ℤ}
    (h : IsGraph ls x y n) :
    IsGraph (ls.map (Layer.whisker l r)) (l ++ (x ++ r)) (l ++ (y ++ r)) n := by
  induction h using IsGraph.induction with
  | nil x => exact .nil _
  | cons a _ ih =>
    rw [List.map_cons, ← Layer.bottom_whisker]
    rw [← Layer.top_whisker] at ih
    exact .cons (a.whisker l r) ih

theorem single (a : P.Layer) : IsGraph [a] a.bottom a.top a.gen.degree := by
  simpa using IsGraph.cons a (IsGraph.nil a.top)

end IsGraph

theorem isGraph_nil_iff {x y : List B} {n : ℤ} :
    IsGraph ([] : List P.Layer) x y n ↔ x = y ∧ n = 0 :=
  Iff.rfl

theorem isGraph_cons_iff {a : P.Layer} {ls : List P.Layer} {x y : List B} {n : ℤ} :
    IsGraph (a :: ls) x y n ↔ x = a.bottom ∧ IsGraph ls a.top y (n - a.gen.degree) :=
  Iff.rfl

variable (P) in
/-- Formal `k`-linear combinations of words of layers; the product puts the right factor on top. -/
abbrev LayerAlgebra : Type _ := MonoidAlgebra k (FreeMonoid P.Layer)

/-- The combination consisting of one word of layers. -/
def word (ls : List P.Layer) : P.LayerAlgebra := MonoidAlgebra.of k _ (FreeMonoid.ofList ls)

theorem word_nil : word ([] : List P.Layer) = 1 := map_one (MonoidAlgebra.of k _)

theorem word_append (ls ls' : List P.Layer) : word (ls ++ ls') = word ls * word ls' :=
  map_mul (MonoidAlgebra.of k _) (FreeMonoid.ofList ls) (FreeMonoid.ofList ls')

/-- Placing the strands `l` on the left and `r` on the right of every layer. -/
def whisker (l r : List B) : P.LayerAlgebra →ₐ[k] P.LayerAlgebra :=
  MonoidAlgebra.mapDomainAlgHom k k (FreeMonoid.map (Layer.whisker l r))

theorem whisker_word (l r : List B) (ls : List P.Layer) :
    whisker l r (word ls) = word (ls.map (Layer.whisker l r)) :=
  MonoidAlgebra.mapDomain_single ..

variable (P) in
/-- The linear combinations of graphs from `x` to `y` of degree `n`. -/
def graphCombinations (x y : List B) (n : ℤ) : Submodule k P.LayerAlgebra :=
  Submodule.span k (word '' {ls | IsGraph ls x y n})

theorem word_mem {ls : List P.Layer} {x y : List B} {n : ℤ} (h : IsGraph ls x y n) :
    word ls ∈ P.graphCombinations x y n :=
  Submodule.subset_span ⟨ls, h, rfl⟩

theorem one_mem_graphCombinations (x : List B) : (1 : P.LayerAlgebra) ∈ P.graphCombinations x x 0 :=
  word_nil (P := P) ▸ word_mem (.nil x)

theorem mul_mem_graphCombinations {c d : P.LayerAlgebra} {x y z : List B} {m n p : ℤ}
    (hc : c ∈ P.graphCombinations x y m) (hd : d ∈ P.graphCombinations y z n)
    (hp : m + n = p) : c * d ∈ P.graphCombinations x z p := by
  subst hp
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul t a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    induction hd using Submodule.span_induction with
    | zero => simp
    | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
    | smul t a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ t ha
    | mem b hb =>
      obtain ⟨ls', hls', rfl⟩ := hb
      rw [← word_append]
      exact word_mem (hls.append hls')

theorem whisker_mem_graphCombinations (l r : List B) {c : P.LayerAlgebra} {x y : List B} {n : ℤ}
    (hc : c ∈ P.graphCombinations x y n) :
    whisker l r c ∈ P.graphCombinations (l ++ (x ++ r)) (l ++ (y ++ r)) n := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    rw [whisker_word]
    exact word_mem (hls.whisker l r)

@[simp] theorem whisker_nil_nil (c : P.LayerAlgebra) : whisker [] [] c = c := by
  have h : Layer.whisker ([] : List B) [] = (id : P.Layer → P.Layer) :=
    funext Layer.whisker_nil
  simp [whisker, h]

theorem whisker_whisker (l l' r r' : List B) (c : P.LayerAlgebra) :
    whisker l' r' (whisker l r c) = whisker (l' ++ l) (r ++ r') c := by
  rw [← AlgHom.comp_apply, whisker, whisker, ← MonoidAlgebra.mapDomainAlgHom_comp, ←
      FreeMonoid.map_comp]
  rw [show Layer.whisker l' r' ∘ Layer.whisker l r = (Layer.whisker (l' ++ l) (r ++ r') : P.Layer →
      P.Layer)
    from funext (Layer.whisker_whisker l l' r r')]
  rfl

end CoxeterMatrix.Realization
