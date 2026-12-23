import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Localization
import Canon.RepresentationTheory.Soergel.Demazure

/-!
# The relations of the Soergel calculus

The relations between graphs: exchanging the heights of two generators on disjoint strands;
linearity and multiplicativity of boxes; the one-colour relations (Frobenius object, vanishing
needle, barbell, polynomial forcing); and the relations in two and in three colours, which are
taken as all linear combinations of graphs coloured by a finitary set of two or three colours
whose localization matrix vanishes.

## Main definitions

* `CoxeterMatrix.Realization.IsDefiningRelation`: the relations.
* `CoxeterMatrix.Realization.relationCombinations`: their consequences between two colour
  sequences in a given degree.
* `CoxeterMatrix.Realization.GraphSpace`: linear combinations of graphs modulo the relations.
-/

noncomputable section

open Module

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] (P : M.Realization k h)
  {W : Type*} [Group W] (cs : CoxeterSystem M W)

omit [IsDomain k] in
theorem root_mem_doubledIntGrading (s : B) :
    SymmetricAlgebra.ι k _ (P.root s) ∈ ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) (2 : ℤ))
        :=
  Submodule.mem_iSup_of_mem 1 <| Submodule.mem_iSup_of_mem (by norm_num)
    (by rw [pow_one]; exact LinearMap.mem_range_self _ _)

variable {P}

/-- A word of layers uses only the colours in `J`. -/
def UsesColours (J : Finset B) (ls : List P.Layer) : Prop :=
  ∀ a ∈ ls, ∀ s ∈ a.bottom ++ a.top, s ∈ J

variable (P) in
/-- The defining relations: `IsDefiningRelation x y n c` says that the combination `c` of graphs
from `x` to `y` of degree `n` is one of the relations to be set to zero.

See more: elias-williamson-soergel-calculus p.38 ; elias-williamson-soergel-calculus p.40 ; elias-williamson-soergel-calculus p.53
Convention: 2- and 3-colour relations: combinations with zero localisation matrix, as the source does for H₃. Sliding on disjoint strands is a relation; isotopy follows. Any realization: the source's set if balanced and Demazure surjective, else forcing and these relations use only colours of nonzero roots. -/
inductive IsDefiningRelation : List B → List B → ℤ → P.LayerAlgebra → Prop
  /-- Two generators separated by strands `y` may be slid past each other. -/
  | interchange (g g' : P.Generator) (y : List B) :
      IsDefiningRelation (g.bottom ++ (y ++ g'.bottom)) (g.top ++ (y ++ g'.top))
        (g.degree + g'.degree)
        (word [⟨[], g, y ++ g'.bottom⟩, ⟨g.top ++ y, g', []⟩] -
          word [⟨g.bottom ++ y, g', []⟩, ⟨[], g, y ++ g'.top⟩])
  /-- Boxes are additive. -/
  | boxAdd (i : ℤ) (f g : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) :
      IsDefiningRelation [] [] i (word [⟨[], .box i (f + g), []⟩] -
        word [⟨[], .box i f, []⟩] - word [⟨[], .box i g, []⟩])
  /-- Boxes are homogeneous over `k`. -/
  | boxSMul (i : ℤ) (c : k) (f : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) :
      IsDefiningRelation [] [] i
        (word [⟨[], .box i (c • f), []⟩] - c • word [⟨[], .box i f, []⟩])
  /-- Two boxes in one region multiply. -/
  | boxMul (i j : ℤ) (f : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (g :
      ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) j)) :
      IsDefiningRelation [] [] (i + j)
        (word [⟨[], .box (i + j) ⟨(f : (SymmetricAlgebra k (Dual k h))) * (g : (SymmetricAlgebra k
            (Dual k h))), SetLike.mul_mem_graded f.2 g.2⟩, []⟩] -
          word [⟨[], .box i f, []⟩, ⟨[], .box j g, []⟩])
  /-- The box holding `1` is the empty graph. -/
  | boxOne : IsDefiningRelation [] [] 0
      (word [⟨[], .box 0 ⟨1, SetLike.one_mem_graded _⟩, []⟩] - 1)
  /-- The barbell of colour `s` is the box holding `α_s`. -/
  | barbell (s : B) : IsDefiningRelation [] [] 2
      (word [⟨[], .startDot s, []⟩, ⟨[], .endDot s, []⟩] -
        word [⟨[], .box 2 ⟨_, P.root_mem_doubledIntGrading s⟩, []⟩])
  /-- Polynomial forcing: a box `f` left of an `s`-strand is the box `s(f)` right of it plus
  `∂_s f = (f - s(f)) / α_s` times the broken strand, for `α_s ≠ 0`. -/
  | forcing (s : B) (i : ℤ) (f f' : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (g :
      ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) (i - 2)))
      (hs : P.root s ≠ 0)
      (hf : (f' : (SymmetricAlgebra k (Dual k h))) = P.polyAction cs (cs.simple s) f)
      (hg : SymmetricAlgebra.ι k _ (P.root s) * (g : (SymmetricAlgebra k (Dual k h))) = (f :
          (SymmetricAlgebra k (Dual k h))) - f') :
      IsDefiningRelation [s] [s] i
        (word [⟨[], .box i f, [s]⟩] - word [⟨[s], .box i f', []⟩] -
          word [⟨[], .endDot s, []⟩, ⟨[], .box (i - 2) g, []⟩, ⟨[], .startDot s, []⟩])
  /-- A start dot on the left input of a merge vertex disappears. -/
  | unitLeft (s : B) : IsDefiningRelation [s] [s] 0
      (word [⟨[], .startDot s, [s]⟩, ⟨[], .merge s, []⟩] - 1)
  /-- A start dot on the right input of a merge vertex disappears. -/
  | unitRight (s : B) : IsDefiningRelation [s] [s] 0
      (word [⟨[s], .startDot s, []⟩, ⟨[], .merge s, []⟩] - 1)
  /-- An end dot on the left output of a split vertex disappears. -/
  | counitLeft (s : B) : IsDefiningRelation [s] [s] 0
      (word [⟨[], .split s, []⟩, ⟨[], .endDot s, [s]⟩] - 1)
  /-- An end dot on the right output of a split vertex disappears. -/
  | counitRight (s : B) : IsDefiningRelation [s] [s] 0
      (word [⟨[], .split s, []⟩, ⟨[s], .endDot s, []⟩] - 1)
  /-- Merging is associative. -/
  | assoc (s : B) : IsDefiningRelation [s, s, s] [s] (-2)
      (word [⟨[], .merge s, [s]⟩, ⟨[], .merge s, []⟩] -
        word [⟨[s], .merge s, []⟩, ⟨[], .merge s, []⟩])
  /-- Splitting is coassociative. -/
  | coassoc (s : B) : IsDefiningRelation [s] [s, s, s] (-2)
      (word [⟨[], .split s, []⟩, ⟨[], .split s, [s]⟩] -
        word [⟨[], .split s, []⟩, ⟨[s], .split s, []⟩])
  /-- The Frobenius relation with the split vertex on the left. -/
  | frobeniusLeft (s : B) : IsDefiningRelation [s, s] [s, s] (-2)
      (word [⟨[], .split s, [s]⟩, ⟨[s], .merge s, []⟩] -
        word [⟨[], .merge s, []⟩, ⟨[], .split s, []⟩])
  /-- The Frobenius relation with the split vertex on the right. -/
  | frobeniusRight (s : B) : IsDefiningRelation [s, s] [s, s] (-2)
      (word [⟨[s], .split s, []⟩, ⟨[], .merge s, [s]⟩] -
        word [⟨[], .merge s, []⟩, ⟨[], .split s, []⟩])
  /-- The needle is zero. -/
  | needle (s : B) : IsDefiningRelation [s] [s] (-2)
      (word [⟨[], .split s, []⟩, ⟨[], .merge s, []⟩])
  /-- The relations in two and in three colours: the combinations of graphs in the colours of a
  finitary set `J` of two or three colours with nonzero roots, by which the localization divides,
  whose localization matrix vanishes. -/
  | multiColour (J : Finset B) (hJ : J.card = 2 ∨ J.card = 3)
      (hfin : Finite (Subgroup.closure (cs.simple '' (J : Set B)) : Subgroup W))
      (hroot : ∀ s ∈ J, P.root s ≠ 0)
      {x y : List B} {n : ℤ} (hx : ∀ s ∈ x, s ∈ J) (hy : ∀ s ∈ y, s ∈ J) {c : P.LayerAlgebra}
      (hc : c ∈ Submodule.span k (word '' {ls | IsGraph ls x y n ∧ UsesColours J ls}))
      (hzero : ∀ e f : List Bool, e.length = x.length → f.length = y.length →
        matrixEntry cs e f c = 0) :
      IsDefiningRelation x y n c

variable (P) in
/-- The consequences of the relations between the colour sequences `x` and `y` in degree `n`:
the span of the relations with strands at their sides and graphs below and above. -/
def relationCombinations (x y : List B) (n : ℤ) : Submodule k P.LayerAlgebra :=
  Submodule.span k {z | ∃ (u v l r : List B) (m m₁ m₂ : ℤ) (c pre post : P.LayerAlgebra),
    P.IsDefiningRelation cs u v m c ∧ pre ∈ P.graphCombinations x (l ++ (u ++ r)) m₁ ∧
      post ∈ P.graphCombinations (l ++ (v ++ r)) y m₂ ∧ m₁ + m + m₂ = n ∧
        z = pre * whisker l r c * post}

variable (P) in
/-- The graphs from `x` to `y` of degree `n` modulo the relations: a `k`-module. -/
abbrev GraphSpace (x y : List B) (n : ℤ) : Type _ :=
  P.graphCombinations x y n ⧸
    (P.relationCombinations cs x y n).comap (P.graphCombinations x y n).subtype

variable {cs}

theorem mul_mem_relationCombinations_left {c d : P.LayerAlgebra} {x y z : List B} {m n p : ℤ}
    (hc : c ∈ P.graphCombinations x y m) (hd : d ∈ P.relationCombinations cs y z n)
    (hp : m + n = p) : c * d ∈ P.relationCombinations cs x z p := by
  induction hd using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [mul_add]; exact add_mem ha hb
  | smul t a _ ha => rw [mul_smul_comm]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨u, v, l, r, e, m₁, m₂, c', pre, post, hR, hpre, hpost, hn, rfl⟩ := ha
    exact Submodule.subset_span ⟨u, v, l, r, e, m + m₁, m₂, c', c * pre, post, hR,
      mul_mem_graphCombinations hc hpre rfl, hpost, by omega, by simp only [mul_assoc]⟩

theorem mul_mem_relationCombinations_right {c d : P.LayerAlgebra} {x y z : List B} {m n p : ℤ}
    (hc : c ∈ P.relationCombinations cs x y m) (hd : d ∈ P.graphCombinations y z n)
    (hp : m + n = p) : c * d ∈ P.relationCombinations cs x z p := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
  | smul t a _ ha => rw [smul_mul_assoc]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨u, v, l, r, e, m₁, m₂, c', pre, post, hR, hpre, hpost, hn, rfl⟩ := ha
    exact Submodule.subset_span ⟨u, v, l, r, e, m₁, m₂ + n, c', pre, post * d, hR, hpre,
      mul_mem_graphCombinations hpost hd rfl, by omega, by simp only [mul_assoc]⟩

theorem whisker_mem_relationCombinations (l r : List B) {c : P.LayerAlgebra} {x y : List B} {n : ℤ}
    (hc : c ∈ P.relationCombinations cs x y n) :
    whisker l r c ∈ P.relationCombinations cs (l ++ (x ++ r)) (l ++ (y ++ r)) n := by
  induction hc using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul t a _ ha => rw [map_smul]; exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨u, v, l', r', e, m₁, m₂, c', pre, post, hR, hpre, hpost, hn, rfl⟩ := ha
    refine Submodule.subset_span ⟨u, v, l ++ l', r' ++ r, e, m₁, m₂, c', whisker l r pre,
      whisker l r post, hR, ?_, ?_, hn, by rw [map_mul, map_mul, whisker_whisker]⟩
    · simpa only [List.append_assoc] using whisker_mem_graphCombinations l r hpre
    · simpa only [List.append_assoc] using whisker_mem_graphCombinations l r hpost

theorem relation_mem_relationCombinations {x y : List B} {n : ℤ} {c : P.LayerAlgebra}
    (hc : P.IsDefiningRelation cs x y n c) : c ∈ P.relationCombinations cs x y n :=
  Submodule.subset_span ⟨x, y, [], [], n, 0, 0, c, 1, 1, hc,
    by simpa using one_mem_graphCombinations x, by simpa using one_mem_graphCombinations y,
    by omega, by simp⟩

end CoxeterMatrix.Realization
