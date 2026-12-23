import Canon.RepresentationTheory.Soergel.Diagrammatic.Basic
import Canon.RepresentationTheory.Soergel.Diagrammatic.GraphCategory

/-!
# The generators of the category of graphs

The dots, the trivalent and `2m`-valent vertices and the polynomials as morphisms of the category of
graphs of the Soergel calculus.

## Main definitions

* `ComplementaryLemmas.GraphCategory.generator`: the graph with one vertex.
* `ComplementaryLemmas.GraphCategory.box`: a polynomial in an empty region.
* `ComplementaryLemmas.GraphCategory.generators`: the generators of the calculus in the category of graphs.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory CoxeterMatrix.Realization
open CoxeterSystem (braidWord)

universe u v w

namespace ComplementaryLemmas.GraphCategory

variable {B : Type u} {M : CoxeterMatrix B} {k : Type v} {h : Type w} [CommRing k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  {P : M.Realization k h}

theorem word_mem_combinations {ls : List P.Layer} {x y : List B} {n : ℤ} (hls : IsGraph ls x y n) :
    CoxeterMatrix.Realization.word ls ∈ combinations P x y :=
  mem_combinations (word_mem hls)

theorem generator_mem (g : P.Generator) :
    CoxeterMatrix.Realization.word [(⟨[], g, []⟩ : P.Layer)] ∈ combinations P g.bottom g.top := by
  simpa [Layer.bottom, Layer.top] using
    word_mem_combinations (IsGraph.single (⟨[], g, []⟩ : P.Layer))

variable [IsDomain k] {W : Type*} [Group W] {cs : CoxeterSystem M W}

/-- Combinations of graphs that differ by a defining relation are the same morphism. -/
theorem graph_eq_of_relation {X Y : GraphCategory P cs} {n : ℤ} {c d e : P.LayerAlgebra}
    {hc : c ∈ combinations P X.word Y.word} {hd : d ∈ combinations P X.word Y.word}
    (he : P.IsDefiningRelation cs X.word Y.word n e) (hcd : c - d = e) :
    graph X Y c hc = graph X Y d hd :=
  graph_eq_graph_iff.2 (mem_consequences (hcd ▸ relation_mem_relationCombinations he))

variable (P cs)

/-- The graph whose only vertex, dot or box is `g`. -/
def generator (g : P.Generator) : (mk g.bottom : GraphCategory P cs) ⟶ mk g.top :=
  graph _ _ (CoxeterMatrix.Realization.word [⟨[], g, []⟩]) (generator_mem g)

/-- The box holding a homogeneous polynomial. -/
def homogeneousBox (i : ℤ) : SymmetricAlgebra.doubledIntGrading k (Dual k h) i →ₗ[k]
    End (𝟙_ (GraphCategory P cs)) where
  toFun f := generator P cs (.box i f)
  map_add' f g := (graph_eq_of_relation (.boxAdd i f g) (sub_sub _ _ _).symm).trans
    (graph_add _ _ (generator_mem (.box i f)) (generator_mem (.box i g))).symm
  map_smul' c f := (graph_eq_of_relation (.boxSMul i c f) rfl).trans
    (smul_graph c _ (generator_mem (.box i f))).symm

theorem homogeneousBox_one : homogeneousBox P cs 0 ⟨1, SetLike.one_mem_graded _⟩ = 1 :=
  graph_eq_of_relation .boxOne rfl

theorem homogeneousBox_comp {i j : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (g : SymmetricAlgebra.doubledIntGrading k (Dual k h) j) :
    homogeneousBox P cs i f ≫ homogeneousBox P cs j g = homogeneousBox P cs (i + j)
      ⟨f * g, SetLike.mul_mem_graded f.2 g.2⟩ :=
  (graph_comp _ _ (generator_mem (.box i f)) (generator_mem (.box j g))).trans
    (graph_eq_of_relation (.boxMul i j f g) (by rw [← word_append]; rfl)).symm

theorem homogeneousBox_mul {i j : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (g : SymmetricAlgebra.doubledIntGrading k (Dual k h) j) :
    homogeneousBox P cs (i + j) ⟨f * g, SetLike.mul_mem_graded f.2 g.2⟩ =
      homogeneousBox P cs i f * homogeneousBox P cs j g := by
  have key {a b : ℤ} (hab : a = b) {p q : SymmetricAlgebra k (Dual k h)} (hpq : p = q)
      (hp : p ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) a)
      (hq : q ∈ SymmetricAlgebra.doubledIntGrading k (Dual k h) b) :
      homogeneousBox P cs a ⟨p, hp⟩ = homogeneousBox P cs b ⟨q, hq⟩ := by subst hab hpq; rfl
  exact (key (add_comm i j) (mul_comm _ _) _ _).trans (homogeneousBox_comp P cs g f).symm

/-- The box holding a polynomial, in an empty region: the sum of the boxes holding its homogeneous
parts. -/
def box : SymmetricAlgebra k (Dual k h) →ₐ[k] End (𝟙_ (GraphCategory P cs)) :=
  (DirectSum.toAlgebra k (fun i => SymmetricAlgebra.doubledIntGrading k (Dual k h) i)
    (homogeneousBox P cs) (homogeneousBox_one P cs) (homogeneousBox_mul P cs)).comp
      (DirectSum.decomposeAlgEquiv (SymmetricAlgebra.doubledIntGrading k (Dual k h))).toAlgHom

/-- The box holding a homogeneous polynomial is the graph with that box. -/
theorem box_coe {i : ℤ} (f : SymmetricAlgebra.doubledIntGrading k (Dual k h) i) :
    box P cs f = generator P cs (.box i f) := by
  change DirectSum.toAlgebra k _ (homogeneousBox P cs) (homogeneousBox_one P cs)
    (homogeneousBox_mul P cs) (DirectSum.decompose _ _) = _
  rw [DirectSum.decompose_coe]
  exact DirectSum.toModule_lof k (M := fun j => SymmetricAlgebra.doubledIntGrading k (Dual k h) j)
    i f

theorem foldr_obj_word (x : List B) :
    ((x.map fun s => (mk [s] : GraphCategory P cs)).foldr (· ⊗ ·) (𝟙_ _)).word = x := by
  induction x with
  | nil => rfl
  | cons s x ih => exact congrArg (s :: ·) ih

theorem vertex_mem (s t : B) (hst : s ≠ t) (hm : M s t ≠ 0) :
    CoxeterMatrix.Realization.word [(⟨[], .vertex s t hst hm, []⟩ : P.Layer)] ∈ combinations P
      (((braidWord M s t).map fun s => (mk [s] : GraphCategory P cs)).foldr (· ⊗ ·) (𝟙_ _)).word
      (((braidWord M t s).map fun s => (mk [s] : GraphCategory P cs)).foldr (· ⊗ ·) (𝟙_ _)).word := by
  rw [foldr_obj_word, foldr_obj_word]
  exact generator_mem (.vertex s t hst hm)

/-- The generators of the Soergel calculus in the category of graphs: the dots, the trivalent and the
`2m`-valent vertices are the graphs with this one vertex.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.1. -/
def generators : P.SoergelGenerators (GraphCategory P cs) where
  obj s := mk [s]
  box := box P cs
  startDot s := generator P cs (.startDot s)
  endDot s := generator P cs (.endDot s)
  merge s := generator P cs (.merge s)
  split s := generator P cs (.split s)
  vertex s t hst hm := graph _ _ _ (vertex_mem P cs s t hst hm)

variable {P cs}

/-- The morphisms of degree `d`: the classes of the combinations of graphs of degree `d`.
See more: Elias–Williamson, *Soergel calculus*, Definition 5.2. -/
def homogeneous (X Y : GraphCategory P cs) (d : ℤ) : Submodule k (X ⟶ Y) where
  carrier := {f | ∃ c, ∃ hc : c ∈ P.graphCombinations X.word Y.word d,
    f = graph X Y c (mem_combinations hc)}
  add_mem' := by
    rintro _ _ ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    exact ⟨c + d, add_mem hc hd, graph_add _ _ _ _⟩
  zero_mem' := ⟨0, zero_mem _, (graph_zero X Y).symm⟩
  smul_mem' := by
    rintro t _ ⟨c, hc, rfl⟩
    exact ⟨t • c, Submodule.smul_mem _ t hc, smul_graph _ _ _⟩

end ComplementaryLemmas.GraphCategory
