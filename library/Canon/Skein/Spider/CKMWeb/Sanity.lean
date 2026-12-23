/-
Tests of the spider of SL(n) webs.
-/
import Canon.Lemmas.QuantumGroup.ExteriorPowerHom
import Canon.Lemmas.QuantumGroup.ExteriorWebs.Bigon
import Canon.Lemmas.QuantumGroup.GenericParameter
import Canon.Lemmas.QuantumGroup.QNumber
import Canon.Lemmas.Tilting.RankOneTwist
import Canon.Lemmas.WebCategory.CKM.ModelGamma
import Canon.Lemmas.WebCategory.CKM.SplitSide
import Canon.Lemmas.WebCategory.CKM.Symmetry
import Canon.Lemmas.WebCategory.CKM.Tags
import Canon.Lemmas.WebCategory.CKM.Webs
import Canon.Skein.Spider.CKMWeb
import Mathlib.Algebra.Field.Rat
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Tests of the spider of `SL(n)` webs

The legs of the vertices under the two symmetries, relations as equalities in the spider (for
four and three colours with numeral labels), the tags as mutually inverse morphisms, the boundary
words and constant terms of relations, and a
model of the spider for two colours in which none of the relations forces a collapse: every web
has the value given by a sign for each tag, at a parameter with `v + v⁻¹ = 1`.  For any number
of colours and a parameter that is not a root of unity, the quantum exterior powers keep the
empty web, the trivalent vertices and their composite apart from zero and from the straight
strands.  With the tag of a split of `n` on the other side of its arc the relations would collapse.
-/

namespace Skein.CKM.Sanity

open CategoryTheory MonoidalCategory PresentedBicategory PlanarWebSignature QuantumGroup

universe u

variable {n : ℕ}

/-- A merge has two incoming legs and one outgoing, read upwards. -/
theorem legs_merge (k l : Label n) (h : k.1 + l.1 < n) :
    (signature n).legs ⟨.merge k l h, (0 : Fin 3)⟩ = [downward l, downward k, upward (k.add l h)] :=
  rfl

/-- A turned merge starts with its next leg. -/
theorem legs_merge_turned (k l : Label n) (h : k.1 + l.1 < n) :
    (signature n).legs ⟨.merge k l h, (1 : Fin 3)⟩ = [downward k, upward (k.add l h), downward l] :=
  rfl

/-- A tag that both strands leave carries complementary labels. -/
theorem legs_tagOut (k : Label n) :
    (signature n).legs ⟨.tagOut k, (0 : Fin 2)⟩ = [upward k, upward k.compl] :=
  rfl

/-- A mirror reverses the order of the legs. -/
theorem legs_mirrorVertex (x : Vertex n) :
    (signature n).legs (mirrorVertex x) = ((signature n).legs x).reverse := by
  obtain ⟨x | x | x | x, i⟩ := x <;>
    simp only [VertexKind.arity] at i <;> fin_cases i <;>
      simp [mirrorVertex, signature, VertexKind.baseLegs, VertexKind.arity, List.rotate,
        Fin.sub, Label.compl_compl, Label.add, Nat.add_comm]

/-- Reversal of arrows dualises every leg. -/
theorem legs_reverseVertex (x : Vertex n) :
    (signature n).legs (reverseVertex x) = ((signature n).legs x).map (signature n).dual := by
  obtain ⟨x | x | x | x, i⟩ := x <;>
    simp only [VertexKind.arity] at i <;> fin_cases i <;>
      simp [reverseVertex, signature, VertexKind.baseLegs, VertexKind.arity, List.rotate,
        Fin.add, Label.add, Nat.add_comm]

/-- Duality reverses a strand and keeps its label. -/
theorem dual_upward :
    (signature 4).dual (upward (⟨1, by decide⟩ : Label 4)) = downward ⟨1, by decide⟩ ∧
      (signature 4).dual (downward (⟨3, by decide⟩ : Label 4)) = upward ⟨3, by decide⟩ :=
  ⟨rfl, rfl⟩

/-- The colours are the six oriented labels of four colours. -/
theorem card_colour : Nat.card (signature 4).Colour = 6 := by
  have e : Label 4 ≃ Fin 3 :=
    ⟨fun k => ⟨k.1 - 1, by have := k.2; omega⟩, fun i => ⟨i.1 + 1, by omega, by omega⟩,
      fun k => Subtype.ext (by have := k.2; dsimp; omega), fun i => Fin.ext (by simp)⟩
  change Nat.card (Label 4 × ℤˣ) = 6
  rw [Nat.card_prod, Nat.card_congr e, Nat.card_fin, Nat.card_eq_fintype_card]
  rfl

/-- For two colours the vertices are the two tags on the label `1`, without merge or split. -/
theorem card_vertexKind_two : Nat.card (VertexKind 2) = 2 := by
  have h1 : ∀ k : Label 2, k = ⟨1, by decide⟩ := fun k => Subtype.ext (by have := k.2; dsimp; omega)
  have e : VertexKind 2 ≃ Bool :=
    ⟨fun x => match x with | .tagIn _ => true | _ => false,
      fun b => if b then .tagIn ⟨1, by decide⟩ else .tagOut ⟨1, by decide⟩,
      fun x => by
        cases x with
        | merge k l h => have := k.2; have := l.2; omega
        | split k l h => have := k.2; have := l.2; omega
        | tagIn k => simp [h1 k]
        | tagOut k => simp [h1 k],
      fun b => by cases b <;> rfl⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The kind of a vertex and its labels as numbers. -/
def kindCode : VertexKind n → ℕ × ℕ × ℕ
  | .merge k l _ => (0, k.1, l.1)
  | .split k l _ => (1, k.1, l.1)
  | .tagIn k => (2, k.1, 0)
  | .tagOut k => (3, k.1, 0)

/-- The kind and the labels determine a vertex. -/
theorem kindCode_injective : Function.Injective (kindCode (n := n)) := by
  rintro (⟨k, l, h⟩ | ⟨k, l, h⟩ | k | k) (⟨k', l', h'⟩ | ⟨k', l', h'⟩ | k' | k') e <;>
    simp [kindCode, Subtype.ext_iff] at e ⊢ <;> exact e

/-- For four colours the merges are `1 1`, `1 2`, `2 1`, the splits likewise, and there is one
tag of each of the two kinds on each label: twelve kinds in all. -/
theorem range_kindCode_four :
    Set.range (kindCode (n := 4)) = {(0, 1, 1), (0, 1, 2), (0, 2, 1), (1, 1, 1), (1, 1, 2),
      (1, 2, 1), (2, 1, 0), (2, 2, 0), (2, 3, 0), (3, 1, 0), (3, 2, 0), (3, 3, 0)} := by
  ext ⟨a, b, c⟩
  constructor
  · rintro ⟨x, hx⟩
    rw [← hx]
    clear hx
    rcases x with ⟨⟨k, hk, hk'⟩, ⟨l, hl, hl'⟩, h⟩ | ⟨⟨k, hk, hk'⟩, ⟨l, hl, hl'⟩, h⟩ |
      ⟨k, hk, hk'⟩ | ⟨k, hk, hk'⟩
    · change k + l < 4 at h
      interval_cases k <;> interval_cases l <;>
        first | omega | simp [kindCode]
    · change k + l < 4 at h
      interval_cases k <;> interval_cases l <;>
        first | omega | simp [kindCode]
    · interval_cases k <;> simp [kindCode]
    · interval_cases k <;> simp [kindCode]
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with e | e | e | e | e | e | e | e | e | e | e | e <;> rw [e]
    exacts [⟨.merge ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide), rfl⟩,
      ⟨.merge ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), rfl⟩,
      ⟨.merge ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide), rfl⟩,
      ⟨.split ⟨1, by decide⟩ ⟨1, by decide⟩ (by decide), rfl⟩,
      ⟨.split ⟨1, by decide⟩ ⟨2, by decide⟩ (by decide), rfl⟩,
      ⟨.split ⟨2, by decide⟩ ⟨1, by decide⟩ (by decide), rfl⟩,
      ⟨.tagIn ⟨1, by decide⟩, rfl⟩, ⟨.tagIn ⟨2, by decide⟩, rfl⟩, ⟨.tagIn ⟨3, by decide⟩, rfl⟩,
      ⟨.tagOut ⟨1, by decide⟩, rfl⟩, ⟨.tagOut ⟨2, by decide⟩, rfl⟩,
      ⟨.tagOut ⟨3, by decide⟩, rfl⟩]

/-- Strands with a label out of range are erased. -/
theorem strand_values : strand 3 0 = [] ∧ strand 3 3 = [] ∧ (strand 3 2).length = 1 := by
  decide

/-- The charge of a word modulo `n`: the sum of its labels, downward ones negative. -/
def charge (x : List (signature n).Colour) : ZMod n :=
  (x.map fun c => ((c.2 : ℤ) : ZMod n) * (c.1.1 : ZMod n)).sum

/-- The charge of a concatenation. -/
theorem charge_append (x y : List (signature n).Colour) :
    charge (x ++ y) = charge x + charge y := by
  simp [charge]

/-- The charge of a strand in range is its label. -/
theorem charge_strand {a : ℕ} (h : a ≤ n) : charge (strand n a) = (a : ZMod n) := by
  by_cases h0 : 0 < a ∧ a < n
  · rw [strand, dif_pos h0]; simp [charge]
  · rw [strand, dif_neg h0]
    rcases Nat.eq_zero_or_pos a with rfl | hp
    · simp [charge]
    · obtain rfl : a = n := by omega
      simp [charge]

/-- The legs of every vertex, read upwards, have charge zero: labels are conserved. -/
theorem charge_legs (x : Vertex n) :
    (((signature n).legs x).map fun c => ((c.2 : ℤ) : ZMod n) * (c.1.1 : ZMod n)).sum = 0 := by
  obtain ⟨x, i⟩ := x
  change ((x.baseLegs.rotate i).map fun c : Label n × ℤˣ =>
    ((c.2 : ℤ) : ZMod n) * (c.1.1 : ZMod n)).sum = 0
  rw [((List.rotate_perm x.baseLegs i).map _).sum_eq]
  cases x <;> simp [VertexKind.baseLegs, Label.add, Label.compl] <;>
    (try rename_i k; try rw [Nat.cast_sub k.2.2.le]) <;> simp

/-- A merge of `k` and `l` is a web from the strands `k`, `l`, in this order, to the strand
`k + l`. -/
theorem mergeWeb_mem_upward :
    ∀ {n : ℕ} (k l : Label n) (h : k.1 + l.1 < n),
      mergeWeb ℚ k.1 l.1 ∈ webSpan ℚ [upward k, upward l] [upward (k.add l h)] :=
  fun {n} k l h => by
    simpa [strand_of_mem k.2, strand_of_mem l.2,
      strand_of_mem (show 0 < k.1 + l.1 ∧ k.1 + l.1 < n from ⟨by have := k.2; omega, h⟩),
      Label.add] using mergeWeb_mem (K := ℚ) (n := n) k.1 l.1

section Equalities

variable {K : Type u} [CommRing K] {v : Kˣ}

/-- The relations only join words of the same charge. -/
theorem charge_eq_of_baseRelation {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : baseRelation n v x y m) : charge x = charge y := by
  cases h with
  | mergeAssoc a b c h =>
    rw [charge_append, charge_append, charge_strand (by omega), charge_strand (by omega),
      charge_strand (by omega), charge_strand (by omega)]
    push_cast; ring
  | splitAssoc a b c h =>
    rw [charge_append, charge_append, charge_strand (by omega), charge_strand (by omega),
      charge_strand (by omega), charge_strand (by omega)]
    push_cast; ring
  | bigon a b h => rfl
  | bigon' k l h => rfl
  | squareRemoval a b r s ha hrs hb =>
    rw [charge_append, charge_append, charge_strand ha, charge_strand (by omega),
      charge_strand (by omega), charge_strand (by omega), Nat.cast_sub hrs]
    push_cast; ring
  | squareSwitch a b r s a' b' ha hb ha' hb' h₁ h₂ =>
    rw [charge_append, charge_append, charge_strand ha, charge_strand hb, charge_strand ha',
      charge_strand hb', ← Nat.cast_add, ← Nat.cast_add, show a + b = a' + b' by omega]
  | switchTag k => simp [charge, Label.compl, Nat.cast_sub k.2.2.le]
  | tagMigration k l h =>
    simp [charge, Label.compl, Label.add, Nat.cast_sub h.le]
    try ring
  | tagMigration' k l h =>
    simp [charge, Label.compl, Label.add, Nat.cast_sub l.2.2.le]
    try ring

/-- The relations only join words with the same sum of signed labels modulo `n`. -/
theorem label_sum_eq_of_baseRelation {x y : List (signature n).Colour}
    {m : (signature n).Diagram K} (h : baseRelation n v x y m) :
    (x.map fun c => ((c.2 : ℤ) : ZMod n) * (c.1.1 : ZMod n)).sum =
      (y.map fun c => ((c.2 : ℤ) : ZMod n) * (c.1.1 : ZMod n)).sum :=
  charge_eq_of_baseRelation h

/-- Merging and splitting with an empty strand do nothing. -/
theorem merge_split_zero :
    (mergeWeb ℚ 1 0 : (signature 3).Diagram ℚ) = 1 ∧
      (splitWeb ℚ 1 0 : (signature 3).Diagram ℚ) = 1 := by
  refine ⟨?_, ?_⟩
  · simp [mergeWeb]
  · simp [splitWeb]

/-- An empty rung does nothing. -/
theorem rung_zero :
    (rungE ℚ 0 1 1 : (signature 3).Diagram ℚ) = 1 ∧
      (rungF ℚ 0 1 1 : (signature 3).Diagram ℚ) = 1 := by
  refine ⟨?_, ?_⟩
  · simp [rungE, mergeWeb, splitWeb]
  · simp [rungF, mergeWeb, splitWeb]

/-- A merge whose sum exceeds `n` is zero. -/
theorem mergeWeb_of_lt {a b : ℕ} (h : n < a + b) : (mergeWeb K a b : (signature n).Diagram K) = 0 :=
  if_pos h

/-- Merging with an empty strand does nothing. -/
theorem mergeWeb_zero {a : ℕ} (h : a ≤ n) : (mergeWeb K a 0 : (signature n).Diagram K) = 1 := by
  rw [mergeWeb, if_neg (by omega), dif_neg (by omega)]

/-- A relation makes its two sides equal in the spider. -/
theorem homMk_eq_of_mem_relations {s t : Spider n v} {m m' : (signature n).Diagram K}
    {hm : m ∈ webSpan K s.word t.word} {hm' : m' ∈ webSpan K s.word t.word}
    (h : m - m' ∈ relations n v s.word t.word) :
    PlanarWebCategory.homMk (s := s) (t := t) m hm = PlanarWebCategory.homMk m' hm' :=
  Hom₂.mk_eq_mk_iff.2 (Submodule.subset_span ⟨[], [], s.word, t.word, m - m', 1, 1,
    .inl (.inr h), sub_mem hm hm', by simpa using one_mem_cells (k := K) () s.word,
    by simpa using one_mem_cells (k := K) () t.word, by simp⟩)

/-- A loop of either orientation is a binomial coefficient. -/
theorem cup_comp_cap (k : Label n) (e : ℤˣ) :
    PlanarWebCategory.cup (relations n v) (k, e) ≫ PlanarWebCategory.cap (relations n v) (k, e) =
      qBinomial v n k.1 • 𝟙 (𝟙_ (Spider n v)) :=
  homMk_eq_of_mem_relations (m' := qBinomial v n k.1 • 1)
    (hm' := Submodule.smul_mem _ _ (one_mem_cells () _)) (loop_mem_relations v k e)

/-- The loop of the first strand of three has the value `v ^ 2 + 1 + v ^ (-2)`. -/
theorem loop_three :
    qBinomial v 3 1 = ((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K) := by
  simp [qBinomial]
  ring_nf
  simp

/-- Two combinations of diagrams between two words are the same morphism of the spider. -/
def SameMorphism (v : Kˣ) (x y : List (signature n).Colour)
    (m m' : (signature n).Diagram K) : Prop :=
  ∃ (hm : m ∈ webSpan K x y) (hm' : m' ∈ webSpan K x y),
    PlanarWebCategory.homMk (s := (⟨x⟩ : Spider n v)) (t := ⟨y⟩) m hm =
      PlanarWebCategory.homMk m' hm'

/-- A relation gives one morphism. -/
theorem SameMorphism.of_mem {x y : List (signature n).Colour} {m m' : (signature n).Diagram K}
    (hm : m ∈ webSpan K x y) (hm' : m' ∈ webSpan K x y) (h : m - m' ∈ relations n v x y) :
    SameMorphism v x y m m' :=
  ⟨hm, hm', homMk_eq_of_mem_relations h⟩

/-- The label `1` of four colours. -/
abbrev one₄ : Label 4 := ⟨1, by decide⟩

/-- The label `2` of four colours. -/
abbrev two₄ : Label 4 := ⟨2, by decide⟩

/-- The label `3` of four colours. -/
abbrev three₄ : Label 4 := ⟨3, by decide⟩

/-- The label `1` of three colours. -/
abbrev one₃ : Label 3 := ⟨1, by decide⟩

/-- Four colours: the trivalent vertex with an incoming edge `2` and two outgoing edges `3`, built
from a merge and three tags. -/
theorem builtVertex_four :
    whisk K [] [downward three₄] (cotagWebRight K three₄) *
        whisk K [upward one₄] [] (cotagWebRight K three₄) * mergeWeb K 1 1 * tagWebRight K two₄ ∈
      webSpan K [downward three₄, downward three₄] [downward two₄] :=
  mul_mem_cells (mul_mem_cells (mul_mem_cells
    (whisk_mem _ _ (cotagWebRight_mem three₄) rfl rfl)
    (whisk_mem _ _ (cotagWebRight_mem three₄) rfl rfl)) (mergeWeb_mem 1 1))
    (tagWebRight_mem_webSpan two₄)

/-- Four colours: the trivalent vertices with three incoming edges `1`, `1`, `2`, built with the
tag on the edge `2` and with the tag on an edge `1`, are one morphism of the spider. -/
theorem builtVertexInward_four :
    SameMorphism v [upward one₄, upward one₄, upward two₄] []
      (whisk K [] [upward two₄] (mergeWeb K 1 1 * tagWebRight K two₄) *
        layer K [] (.cap (downward two₄)) [])
      (whisk K [] [upward two₄] (whisk K [upward one₄] [] (tagWebRight K one₄) *
            layer K [] (.cup (downward two₄)) [upward one₄, downward three₄] *
          whisk K [downward two₄] [downward three₄] (mergeWeb K 2 1) *
        layer K [downward two₄] (.cap (upward three₄)) []) *
        layer K [] (.cap (downward two₄)) []) := by
  have d := (PlanarWebCategory.diagEq_of_rel (rel := relations 4 v) (x := [upward one₄, upward one₄])
    (y := [downward two₄]) (.inl (.tagMigration one₄ one₄ (by norm_num)))
    (mul_mem_cells (mergeWeb_mem 1 1) (tagWebRight_mem_webSpan two₄))
    (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (whisk_mem _ _ (tagWebRight_mem_webSpan one₄) rfl rfl) (layer_mem_webSpan rfl rfl))
      (whisk_mem _ _ (mergeWeb_mem 2 1) rfl rfl)) (layer_mem_webSpan rfl rfl))).whisk []
        [upward two₄]
  have d' := d.mul (PlanarWebCategory.DiagEq.refl (rel := relations 4 v)
    (show layer K [] (.cap (downward two₄)) [] ∈ webSpan K [downward two₄, upward two₄] [] from
      layer_mem_webSpan rfl rfl))
  exact ⟨d'.mem_left, d'.mem_right, d'.mk_eq⟩

/-- Merging three strands `1` in the two orders is one morphism. -/
theorem mergeAssoc_four :
    SameMorphism v [upward one₄, upward one₄, upward one₄] [upward three₄]
      (whisk K [] [upward one₄] (mergeWeb K 1 1) * mergeWeb K 2 1)
      (whisk K [upward one₄] [] (mergeWeb K 1 1) * mergeWeb K 1 2) :=
  .of_mem (mul_mem_cells (whisk_mem _ _ (mergeWeb_mem 1 1) rfl rfl) (mergeWeb_mem 2 1))
    (mul_mem_cells (whisk_mem _ _ (mergeWeb_mem 1 1) rfl rfl) (mergeWeb_mem 1 2))
    (.inl (.mergeAssoc 1 1 1 (by norm_num)))

/-- Splitting a strand `3` in the two orders is one morphism. -/
theorem splitAssoc_four :
    SameMorphism v [upward three₄] [upward one₄, upward one₄, upward one₄]
      (splitWeb K 2 1 * whisk K [] [upward one₄] (splitWeb K 1 1))
      (splitWeb K 1 2 * whisk K [upward one₄] [] (splitWeb K 1 1)) :=
  .of_mem (mul_mem_cells (splitWeb_mem 2 1) (whisk_mem _ _ (splitWeb_mem 1 1) rfl rfl))
    (mul_mem_cells (splitWeb_mem 1 2) (whisk_mem _ _ (splitWeb_mem 1 1) rfl rfl))
    (.inl (.splitAssoc 1 1 1 (by norm_num)))

/-- The values of the coefficients that occur below. -/
theorem coefficient_values :
    qBinomial v 2 1 = (v : K) + ((v⁻¹ : Kˣ) : K) ∧
      qBinomial v 3 1 = ((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K) := by
  refine ⟨?_, loop_three⟩
  simp [qBinomial]
  ring

/-- Four colours: splitting `2` into `1, 1` and merging back is `v + v⁻¹`. -/
theorem bigon_four :
    SameMorphism v [upward two₄] [upward two₄] (splitWeb K 1 1 * mergeWeb K 1 1)
      (((v : K) + ((v⁻¹ : Kˣ) : K)) • 1) := by
  refine .of_mem (mul_mem_cells (splitWeb_mem 1 1) (mergeWeb_mem 1 1))
    (Submodule.smul_mem _ _ (one_mem_cells () _)) ?_
  rw [← coefficient_values.1]
  exact .inl (.bigon 1 1 (by norm_num))

/-- Four colours: the bigon on a strand `1` with a downward edge `1` is `[3]`. -/
theorem bigon'_four :
    SameMorphism v [upward one₄] [upward one₄]
      (layer K [] (.cup (downward one₄)) [upward one₄] *
            whisk K [downward one₄] [] (mergeWeb K 1 1) *
          whisk K [downward one₄] [] (splitWeb K 1 1) *
        layer K [] (.cap (downward one₄)) [upward one₄])
      ((((v ^ (2 : ℤ) : Kˣ) : K) + 1 + ((v ^ (-2 : ℤ) : Kˣ) : K)) • 1) := by
  refine .of_mem (mul_mem_cells (mul_mem_cells (mul_mem_cells (layer_mem_webSpan rfl rfl)
    (whisk_mem _ _ (mergeWeb_mem 1 1) rfl rfl)) (whisk_mem _ _ (splitWeb_mem 1 1) rfl rfl))
      (layer_mem_webSpan rfl rfl)) (Submodule.smul_mem _ _ (one_mem_cells () _)) ?_
  rw [← coefficient_values.2]
  exact .inl (.bigon' 1 one₄ (by norm_num))

/-- Four colours: two rungs `1` in one direction on `(3, 1)` are `v + v⁻¹` rungs `2`. -/
theorem squareRemoval_four :
    SameMorphism v [upward three₄, upward one₄] [upward one₄, upward three₄]
      (rungF K 1 3 1 * rungF K 1 2 2) (((v : K) + ((v⁻¹ : Kˣ) : K)) • rungF K 2 3 1) := by
  refine .of_mem (mul_mem_cells (rungF_mem (s := 1) (a := 3) (b := 1) (a' := 2) (b' := 2) rfl rfl)
    (rungF_mem (s := 1) (a := 2) (b := 2) (a' := 1) (b' := 3) rfl rfl))
    (Submodule.smul_mem _ _ (rungF_mem (s := 2) (a := 3) (b := 1) (a' := 1) (b' := 3) rfl rfl)) ?_
  have h := baseRelation.squareRemoval (v := v) (n := 4) 3 1 1 1 (by norm_num) (by norm_num)
    (by norm_num)
  simp only [Nat.reduceAdd, Nat.reduceSub, coefficient_values.1] at h
  exact .inl h

/-- Four colours: on `(1, 1)` the two opposite rungs commute, as the coefficient is `[0]`. -/
theorem squareSwitch_one_one :
    SameMorphism v [upward one₄, upward one₄] [upward one₄, upward one₄]
      (rungF K 1 1 1 * rungE K 1 0 2) (rungE K 1 1 1 * rungF K 1 2 0) := by
  refine .of_mem (mul_mem_cells (rungF_mem (s := 1) (a := 1) (b := 1) (a' := 0) (b' := 2) rfl rfl)
    (rungE_mem (r := 1) (a := 0) (b := 2) (a' := 1) (b' := 1) rfl rfl))
    (mul_mem_cells (rungE_mem (r := 1) (a := 1) (b := 1) (a' := 2) (b' := 0) rfl rfl)
      (rungF_mem (s := 1) (a := 2) (b := 0) (a' := 1) (b' := 1) rfl rfl)) ?_
  have h := baseRelation.squareSwitch (v := v) (n := 4) 1 1 1 1 1 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl
  simp [Finset.sum_range_succ, qBinomialInt, qBinomial] at h
  exact .inl h

/-- Four colours: on `(2, 1)` the two opposite rungs differ by the identity, as the coefficient is
`[1]`. -/
theorem squareSwitch_two_one :
    SameMorphism v [upward two₄, upward one₄] [upward two₄, upward one₄]
      (rungF K 1 2 1 * rungE K 1 1 2) (rungE K 1 2 1 * rungF K 1 3 0 + 1) := by
  refine .of_mem (mul_mem_cells (rungF_mem (s := 1) (a := 2) (b := 1) (a' := 1) (b' := 2) rfl rfl)
    (rungE_mem (r := 1) (a := 1) (b := 2) (a' := 2) (b' := 1) rfl rfl)) (add_mem (mul_mem_cells
      (rungE_mem (r := 1) (a := 2) (b := 1) (a' := 3) (b' := 0) rfl rfl)
        (rungF_mem (s := 1) (a := 3) (b := 0) (a' := 2) (b' := 1) rfl rfl))
        (one_mem_cells () _)) ?_
  have h := baseRelation.squareSwitch (v := v) (n := 4) 2 1 1 1 2 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl
  have e₁ : (rungE K 0 2 1 : (signature 4).Diagram K) = 1 := by
    simp [rungE, mergeWeb, splitWeb]
  have e₂ : (rungF K 0 2 1 : (signature 4).Diagram K) = 1 := by
    simp [rungF, mergeWeb, splitWeb]
  simp [Finset.sum_range_succ, qBinomialInt, qBinomial, e₁, e₂] at h
  exact .inl h

/-- For every integer upper argument `[m choose t] [t]! = [m] [m - 1] ⋯ [m - t + 1]`, the
factors below zero being read by `[-j] = -[j]`. -/
theorem qFactorial_mul_qBinomialInt_eq (m : ℤ) (t : ℕ) :
    qFactorial v t * qBinomialInt v m t = ∏ i ∈ Finset.range t, qInt v (m - i) := by
  have h := qFactorial_mul_qBinomialInt v (m - t) t
  rw [sub_add_cancel] at h
  rw [h, ← Finset.prod_range_reflect]
  refine Finset.prod_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  congr 1
  omega

/-- An integer upper argument gives the quantum integer, so `[-m] = -[m]`. -/
theorem qBinomialInt_one_neg (m : ℤ) :
    qBinomialInt v m 1 = qInt v m ∧ qBinomialInt v (-m) 1 = -qBinomialInt v m 1 := by
  have h : ∀ m : ℤ, qBinomialInt v m 1 = qInt v m := fun m => by
    simpa [qFactorial] using qFactorial_mul_qBinomialInt_eq (v := v) m 1
  exact ⟨h m, by rw [h, h, qInt_neg]⟩

/-- Four colours: on `(1, 2)` the two opposite rungs differ by minus the identity, as the
coefficient is `[-1] = -1`. -/
theorem squareSwitch_one_two :
    SameMorphism v [upward one₄, upward two₄] [upward one₄, upward two₄]
      (rungF K 1 1 2 * rungE K 1 0 3) (rungE K 1 1 2 * rungF K 1 2 1 - 1) := by
  refine .of_mem (mul_mem_cells (rungF_mem (s := 1) (a := 1) (b := 2) (a' := 0) (b' := 3) rfl rfl)
    (rungE_mem (r := 1) (a := 0) (b := 3) (a' := 1) (b' := 2) rfl rfl)) (sub_mem (mul_mem_cells
      (rungE_mem (r := 1) (a := 1) (b := 2) (a' := 2) (b' := 1) rfl rfl)
        (rungF_mem (s := 1) (a := 2) (b := 1) (a' := 1) (b' := 2) rfl rfl))
        (one_mem_cells () _)) ?_
  have h := baseRelation.squareSwitch (v := v) (n := 4) 1 2 1 1 1 2 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl
  have e₁ : (rungE K 0 1 2 : (signature 4).Diagram K) = 1 := by
    simp [rungE, mergeWeb, splitWeb]
  have e₂ : (rungF K 0 1 2 : (signature 4).Diagram K) = 1 := by
    simp [rungF, mergeWeb, splitWeb]
  simp [Finset.sum_range_succ, qBinomialInt, qBinomial, e₁, e₂] at h
  refine .inl ?_
  convert h using 1 <;> first | rfl | (simp [sub_eq_add_neg]; try abel)

/-- Four colours: on `(1, 3)` the two opposite rungs differ by `-(v + v⁻¹)` times the identity,
as the coefficient is `[-2] = -[2]`. -/
theorem squareSwitch_one_three :
    SameMorphism v [upward one₄, upward three₄] [upward one₄, upward three₄]
      (rungF K 1 1 3 * rungE K 1 0 4)
      (rungE K 1 1 3 * rungF K 1 2 2 - ((v : K) + ((v⁻¹ : Kˣ) : K)) • 1) := by
  refine .of_mem (mul_mem_cells (rungF_mem (s := 1) (a := 1) (b := 3) (a' := 0) (b' := 4) rfl rfl)
    (rungE_mem (r := 1) (a := 0) (b := 4) (a' := 1) (b' := 3) rfl rfl)) (sub_mem (mul_mem_cells
      (rungE_mem (r := 1) (a := 1) (b := 3) (a' := 2) (b' := 2) rfl rfl)
        (rungF_mem (s := 1) (a := 2) (b := 2) (a' := 1) (b' := 3) rfl rfl))
        (Submodule.smul_mem _ _ (one_mem_cells () _))) ?_
  have h := baseRelation.squareSwitch (v := v) (n := 4) 1 3 1 1 1 3 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl
  have e₁ : (rungE K 0 1 3 : (signature 4).Diagram K) = 1 := by
    simp [rungE, mergeWeb, splitWeb]
  have e₂ : (rungF K 0 1 3 : (signature 4).Diagram K) = 1 := by
    simp [rungF, mergeWeb, splitWeb]
  have hq : qBinomialInt v (-2) 1 = -((v : K) + ((v⁻¹ : Kˣ) : K)) := by
    rw [← coefficient_values.1]
    simp [qBinomialInt]
  have h0 : qBinomialInt v (-2) 0 = 1 := by simp [qBinomialInt, qBinomial_zero_right]
  simp [Finset.sum_range_succ, hq, h0, e₁, e₂] at h
  refine .inl ?_
  convert h using 1 <;> first | rfl | (simp [sub_eq_add_neg]; try module)

/-- Four colours: on `(3, 1)` two opposite double rungs give `[2]` times two single ones and the
identity, as the coefficients are `[2 choose 1]` and `[2 choose 2]`.  This holds over every ring, also
where `[2]` is zero and single rungs do not determine double ones. -/
theorem squareSwitch_double_four :
    SameMorphism v [upward three₄, upward one₄] [upward three₄, upward one₄]
      (rungF K 2 3 1 * rungE K 2 1 3)
      (((v : K) + ((v⁻¹ : Kˣ) : K)) • (rungE K 1 3 1 * rungF K 1 4 0) + 1) := by
  refine .of_mem (mul_mem_cells (rungF_mem (s := 2) (a := 3) (b := 1) (a' := 1) (b' := 3) rfl rfl)
    (rungE_mem (r := 2) (a := 1) (b := 3) (a' := 3) (b' := 1) rfl rfl)) (add_mem
      (Submodule.smul_mem _ _ (mul_mem_cells
        (rungE_mem (r := 1) (a := 3) (b := 1) (a' := 4) (b' := 0) rfl rfl)
        (rungF_mem (s := 1) (a := 4) (b := 0) (a' := 3) (b' := 1) rfl rfl)))
        (one_mem_cells () _)) ?_
  have h := baseRelation.squareSwitch (v := v) (n := 4) 3 1 2 2 3 1 (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) rfl rfl
  have e₀ : (rungE K 2 3 1 : (signature 4).Diagram K) = 0 := by simp [rungE]
  have e₁ : (rungE K 0 3 1 : (signature 4).Diagram K) = 1 := by
    simp [rungE, mergeWeb, splitWeb]
  have e₂ : (rungF K 0 3 1 : (signature 4).Diagram K) = 1 := by
    simp [rungF, mergeWeb, splitWeb]
  have hq : qBinomialInt v 2 1 = (v : K) + ((v⁻¹ : Kˣ) : K) := coefficient_values.1
  have hq' : qBinomialInt v 2 2 = (1 : K) := qBinomial_self v 2
  simp [Finset.sum_range_succ, hq, hq', e₀, e₁, e₂] at h
  exact .inl h

/-- The tag on a strand is a web to the complementary strand. -/
theorem tagWeb_mem_webSpan (k : Label n) :
    tagWeb K k ∈ webSpan K [upward k] [downward k.compl] := by
  refine mul_mem_cells (y := [upward k, downward k, downward k.compl])
    (layer_mem_webSpan rfl ?_) (layer_mem_webSpan rfl rfl)
  simp [Piece.cod, signature, VertexKind.baseLegs]; rfl

/-- Four colours: a tag changes its sign with its side on a strand `1`, not on a strand `2`. -/
theorem switchTag_four :
    SameMorphism v [upward one₄] [downward three₄] (tagWeb K one₄) (-tagWebRight K one₄) ∧
      SameMorphism v [upward two₄] [downward two₄] (tagWeb K two₄) (tagWebRight K two₄) := by
  refine ⟨.of_mem (tagWeb_mem_webSpan one₄) (neg_mem (tagWebRight_mem_webSpan one₄)) ?_,
    .of_mem (tagWeb_mem_webSpan two₄) (tagWebRight_mem_webSpan two₄) ?_⟩
  · have h := baseRelation.switchTag (v := v) (n := 4) one₄
    norm_num at h
    rw [sub_neg_eq_add]
    exact .inl h
  · have h := baseRelation.switchTag (v := v) (n := 4) two₄
    norm_num at h
    exact .inl h

/-- The tags are mutually inverse when they lie on opposite sides of the strand: a strand `k`
upwards is isomorphic to a strand `n - k` downwards. -/
theorem tag_inverse (k : Label n) :
    SameMorphism v [upward k] [upward k] (tagWebRight K k * cotagWebRight K k.compl) 1 ∧
      SameMorphism v [downward k] [downward k] (cotagWebRight K k * tagWebRight K k.compl) 1 :=
  ⟨⟨(tag_cotag v k).mem_left, (tag_cotag v k).mem_right, (tag_cotag v k).mk_eq⟩,
    ⟨(cotag_tag v k).mem_left, (cotag_tag v k).mem_right, (cotag_tag v k).mk_eq⟩⟩

/-- An upward strand `k` is isomorphic to a downward strand `n - k`. -/
theorem nonempty_tag_iso (k : Label n) :
    Nonempty ((⟨[upward k]⟩ : Spider n v) ≅ ⟨[downward k.compl]⟩) := by
  have h₂ : cotagWebRight K k.compl ∈ webSpan K [downward k.compl] [upward k] := by
    simpa only [Label.compl_compl] using cotagWebRight_mem (K := K) k.compl
  have h' := cotag_tag (K := K) v k.compl
  simp only [Label.compl_compl] at h'
  exact ⟨{ hom := PlanarWebCategory.homMk _ (tagWebRight_mem_webSpan k)
           inv := PlanarWebCategory.homMk _ h₂
           hom_inv_id := (tag_cotag v k).mk_eq
           inv_hom_id := h'.mk_eq }⟩

/-- In the spider of three colours the tag on a strand `1` followed by the opposite tag is the
straight strand. -/
theorem tag_cotag_three :
    ∀ hm : tagWebRight ℚ (⟨1, by decide⟩ : Label 3) *
        cotagWebRight ℚ (Label.compl (⟨1, by decide⟩ : Label 3)) ∈
          webSpan ℚ [upward (⟨1, by decide⟩ : Label 3)] [upward (⟨1, by decide⟩ : Label 3)],
    ∀ hm' : (1 : (signature 3).Diagram ℚ) ∈
        webSpan ℚ [upward (⟨1, by decide⟩ : Label 3)] [upward (⟨1, by decide⟩ : Label 3)],
      PlanarWebCategory.homMk (s := (⟨[upward (⟨1, by decide⟩ : Label 3)]⟩ : Spider 3 (1 : ℚˣ)))
        (t := ⟨[upward (⟨1, by decide⟩ : Label 3)]⟩) _ hm = PlanarWebCategory.homMk _ hm' :=
  fun _ _ => (tag_cotag (1 : ℚˣ) one₃).mk_eq

/-- The split of `n` into `k` and `n - k` as it is drawn, with its tag above the arc, followed by the
merge back into `n` has the value of the loop `k`, with the sign `+`. -/
theorem tagLoop (k : Label n) :
    SameMorphism v [] []
      (layer K [] (.vertex (S := signature n) ⟨.tagOut k.compl, 1⟩) [] * mergeWeb K k.1 k.compl.1)
      (qBinomial v n k.1 • 1) := by
  have hk := k.2
  have hc : k.compl.1 = n - k.1 := rfl
  have hs := splitWeb_compl (K := K) v k
  have hm : mergeWeb K k.1 k.compl.1 ∈ webSpan K [upward k, upward k.compl] [] := by
    have h := mergeWeb_mem (n := n) (K := K) k.1 k.compl.1
    rwa [strand_of_mem k.2, strand_of_mem k.compl.2, strand_of_le (by omega)] at h
  have e := hs.symm.mul (PlanarWebCategory.DiagEq.refl (rel := relations n v) hm)
  have b : PlanarWebCategory.DiagEq (relations n v) [] []
      (splitWeb K k.1 k.compl.1 * mergeWeb K k.1 k.compl.1) (qBinomial v n k.1 • 1) := by
    refine PlanarWebCategory.diagEq_of_rel ?_ (mul_mem_cells hs.mem_left hm)
      (Submodule.smul_mem _ _ (one_mem_cells () _))
    have h := baseRelation.bigon (v := v) (n := n) k.1 k.compl.1 (by omega)
    rw [show k.1 + k.compl.1 = n by omega, strand_of_le le_rfl] at h
    exact .inl h
  exact ⟨(e.trans b).mem_left, (e.trans b).mem_right, (e.trans b).mk_eq⟩

/-- The side of the tag in a split of `4` is forced: with the tag on the other side of the arc, the
bigons, the associativity of merges, the switch of tags and the arrow reversals of these make every
web zero. -/
theorem otherSide_eq_zero
    {s t : PlanarWebCategory (signature 4) (SplitSide.relations 4 (1 : ℚˣ))} (f : s ⟶ t) :
    f = 0 := by
  obtain ⟨m, hm, rfl⟩ := Hom₂.exists_mk f
  have hq : qBinomial (1 : ℚˣ) 3 1 * qBinomial (1 : ℚˣ) 4 1 +
      qBinomial (1 : ℚˣ) 2 1 * qBinomial (1 : ℚˣ) 4 2 = 24 := by
    simp [qBinomial]
    norm_num
  have h := (SplitSide.collapse (1 : ℚˣ)).smul (24 : ℚ)⁻¹
  rw [hq, smul_smul, smul_zero, inv_mul_cancel₀ (by norm_num), one_smul] at h
  have h' := (h.whisk s.word []).mul
    (PlanarWebCategory.DiagEq.refl (rel := SplitSide.relations 4 (1 : ℚˣ)) (by simpa using hm))
  rw [map_one, one_mul, map_zero, zero_mul] at h'
  exact (h'.cast (by simp) rfl).mk_eq

/-- The tag below a merge of `1, 1` into `2` moves to the right lower strand. -/
theorem tagMigration_three :
    SameMorphism v [upward one₃, upward one₃] [downward one₃]
      (mergeWeb K 1 1 * tagWebRight K (⟨2, by decide⟩ : Label 3))
      (whisk K [upward one₃] [] (tagWebRight K one₃) *
            layer K [] (.cup (downward one₃)) [upward one₃, downward ⟨2, by decide⟩] *
          whisk K [downward one₃] [downward ⟨2, by decide⟩] (mergeWeb K 1 1) *
        layer K [downward one₃] (.cap (upward (⟨2, by decide⟩ : Label 3))) []) := by
  refine .of_mem ?_ ?_ (.inl (.tagMigration one₃ one₃ (by norm_num)))
  · exact mul_mem_cells (mergeWeb_mem 1 1)
      (tagWebRight_mem_webSpan (⟨2, by decide⟩ : Label 3))
  · exact mul_mem_cells (mul_mem_cells (mul_mem_cells
      (whisk_mem _ _ (tagWebRight_mem_webSpan one₃) rfl rfl) (layer_mem_webSpan rfl rfl))
      (whisk_mem _ _ (mergeWeb_mem 1 1) rfl rfl)) (layer_mem_webSpan rfl rfl)

/-- The mirror image of associativity is a relation. -/
theorem mergeAssoc_mirror_four :
    SameMorphism v [upward one₄, upward one₄, upward one₄] [upward three₄]
      (mirror K (whisk K [] [upward one₄] (mergeWeb K 1 1) * mergeWeb K 2 1))
      (mirror K (whisk K [upward one₄] [] (mergeWeb K 1 1) * mergeWeb K 1 2)) := by
  refine .of_mem (mirror_mem (x := [upward one₄, upward one₄, upward one₄]) (y := [upward three₄])
    (mergeAssoc_four (v := v)).choose) (mirror_mem (x := [upward one₄, upward one₄, upward one₄])
      (y := [upward three₄]) (mergeAssoc_four (v := v)).choose_spec.choose) ?_
  rw [← map_sub]
  exact .inr (.inl ⟨_, _, _, .mergeAssoc 1 1 1 (by norm_num), rfl, rfl, rfl⟩)

/-- The bigon with all arrows reversed is a relation. -/
theorem bigon_reversed_four :
    SameMorphism v [downward two₄] [downward two₄]
      (reverseArrows K (splitWeb K 1 1 * mergeWeb K 1 1))
      (((v : K) + ((v⁻¹ : Kˣ) : K)) • 1) := by
  refine .of_mem (reverseArrows_mem (x := [upward two₄]) (y := [upward two₄])
    (mul_mem_cells (splitWeb_mem 1 1) (mergeWeb_mem 1 1)))
    (Submodule.smul_mem _ _ (one_mem_cells () _)) ?_
  refine .inr (.inr (.inl ⟨_, _, _, .bigon 1 1 (by norm_num), rfl, rfl, ?_⟩))
  rw [map_sub, map_smul, map_one, coefficient_values.1]

/-- A tag migrates from the outgoing strand of a merge of `1, 1` to an incoming one. -/
theorem exists_tagMigration_three :
    (relations 3 (1 : ℚˣ) [upward (⟨1, by decide⟩ : Label 3), upward (⟨1, by decide⟩ : Label 3)]
      [downward (⟨1, by decide⟩ : Label 3)]).Nonempty :=
  ⟨_, .inl (.tagMigration one₃ one₃ (by norm_num))⟩

/-- A tag migrates across a vertex with strands of both orientations below. -/
theorem exists_tagMigration'_three :
    (relations 3 (1 : ℚˣ) [upward ⟨2, by decide⟩, downward one₃]
      [downward ⟨2, by decide⟩]).Nonempty :=
  ⟨_, .inl (.tagMigration' one₃ one₃ (by norm_num))⟩

/-- The mirror image of the migration across a vertex with strands of both orientations below
is a relation. -/
theorem exists_tagMigration'_mirror_three :
    (relations 3 (1 : ℚˣ) [downward one₃, upward ⟨2, by decide⟩]
      [downward ⟨2, by decide⟩]).Nonempty :=
  ⟨_, .inr (.inl ⟨_, _, _, .tagMigration' one₃ one₃ (by norm_num), rfl, rfl, rfl⟩)⟩

/-- With all arrows reversed a tag migrates across a split: the reversed relation joins two
downward strands `1` to an upward `1`. -/
theorem exists_tagMigration_reversed_three :
    (relations 3 (1 : ℚˣ) [downward one₃, downward one₃] [upward one₃]).Nonempty :=
  ⟨_, .inr (.inr (.inl ⟨_, _, _, .tagMigration one₃ one₃ (by norm_num), rfl, rfl, rfl⟩))⟩

/-- The mirror image of the reversed migration across a mixed vertex is a relation. -/
theorem exists_tagMigration'_mirror_reversed_three :
    (relations 3 (1 : ℚˣ) [upward one₃, downward ⟨2, by decide⟩] [upward ⟨2, by decide⟩]).Nonempty :=
  ⟨_, .inr (.inr (.inr ⟨_, _, _, .tagMigration' one₃ one₃ (by norm_num), rfl, rfl, rfl⟩))⟩

/-- The mirror of reversed arrows is the reversal of the mirror image. -/
theorem mirror_reverseArrows (m : (signature n).Diagram K) :
    mirror K (reverseArrows K m) = reverseArrows K (mirror K m) := by
  have h : (mirror (n := n) K).comp (reverseArrows K) = (reverseArrows K).comp (mirror K) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rcases x with ⟨l, c | c | ⟨k | k | k | k, i⟩, r⟩ <;>
      simp only [mirror, reverseArrows, Function.comp_apply, AlgHom.coe_comp,
        FreeAlgebra.lift_ι_apply, mirrorPiece, reversePiece, mirrorVertex, reverseVertex,
        List.map_reverse, Label.compl_compl]
    all_goals
      simp only [VertexKind.arity] at i
      fin_cases i <;> simp [Fin.sub, Fin.add, VertexKind.arity] <;> rfl
  exact DFunLike.congr_fun h m

/-- The relations contain the mirror image and the arrow reversal of each of their members. -/
theorem relations_closed {x y : List (signature n).Colour} {m : (signature n).Diagram K}
    (h : m ∈ relations n v x y) :
    mirror K m ∈ relations n v x.reverse y.reverse ∧
      reverseArrows K m ∈ relations n v (x.map (signature n).dual) (y.map (signature n).dual) := by
  rcases h with h | ⟨x', y', m', h, rfl, rfl, rfl⟩ | ⟨x', y', m', h, rfl, rfl, rfl⟩ |
    ⟨x', y', m', h, rfl, rfl, rfl⟩
  · exact ⟨.inr (.inl ⟨_, _, _, h, rfl, rfl, rfl⟩), .inr (.inr (.inl ⟨_, _, _, h, rfl, rfl, rfl⟩))⟩
  · refine ⟨.inl (by rwa [mirror_mirror, List.reverse_reverse, List.reverse_reverse]), ?_⟩
    exact .inr (.inr (.inr ⟨_, _, _, h, List.map_reverse, List.map_reverse,
      (mirror_reverseArrows m').symm⟩))
  · refine ⟨.inr (.inr (.inr ⟨_, _, _, h, rfl, rfl, rfl⟩)), .inl ?_⟩
    rwa [reverseArrows_reverseArrows, map_dual_map_dual, map_dual_map_dual]
  · refine ⟨.inr (.inr (.inl ⟨_, _, _, h, ?_, ?_, ?_⟩)), .inr (.inl ⟨_, _, _, h, ?_, ?_, ?_⟩)⟩
    · rw [List.reverse_reverse]
    · rw [List.reverse_reverse]
    · rw [mirror_mirror]
    · rw [List.map_reverse, map_dual_map_dual]
    · rw [List.map_reverse, map_dual_map_dual]
    · rw [mirror_reverseArrows, reverseArrows_reverseArrows]

/-- The constant term of a merge. -/
theorem constantTerm_mergeWeb (a b : ℕ) :
    FreeAlgebra.algebraMapInv (mergeWeb (n := n) K a b) =
      if a + b ≤ n ∧ (a = 0 ∨ b = 0) then (1 : K) else 0 := by
  unfold mergeWeb
  split_ifs <;> first | omega | simp [FreeAlgebra.algebraMapInv, vertexLayer, layer]

/-- The constant term of a split. -/
theorem constantTerm_splitWeb (a b : ℕ) :
    FreeAlgebra.algebraMapInv (splitWeb (n := n) K a b) =
      if a + b ≤ n ∧ (a = 0 ∨ b = 0) then (1 : K) else 0 := by
  unfold splitWeb
  split_ifs <;> first | omega | simp [FreeAlgebra.algebraMapInv, vertexLayer, layer]

/-- Strands beside a web keep its constant term. -/
theorem constantTerm_whisk (u w : List (signature n).Colour) (m : (signature n).Diagram K) :
    FreeAlgebra.algebraMapInv (whisk K u w m) = (FreeAlgebra.algebraMapInv m : K) := by
  have h : (FreeAlgebra.algebraMapInv : (signature n).Diagram K →ₐ[K] K).comp (whisk K u w) =
      FreeAlgebra.algebraMapInv := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [FreeAlgebra.algebraMapInv, PresentedBicategory.whisk]
  exact DFunLike.congr_fun h m

/-- A mirror keeps the constant term. -/
theorem constantTerm_mirror (m : (signature n).Diagram K) :
    FreeAlgebra.algebraMapInv (mirror K m) = (FreeAlgebra.algebraMapInv m : K) := by
  have h : (FreeAlgebra.algebraMapInv : (signature n).Diagram K →ₐ[K] K).comp (mirror K) =
      FreeAlgebra.algebraMapInv := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    simp [FreeAlgebra.algebraMapInv, mirror]
  exact DFunLike.congr_fun h m

/-- The constant term of a rung to the left. -/
theorem constantTerm_rungE (r a b : ℕ) (ha : 0 < a) (ha' : a ≤ n) (hb : b ≤ n) :
    FreeAlgebra.algebraMapInv (rungE (n := n) K r a b) = if r = 0 then (1 : K) else 0 := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp [rungE, constantTerm_whisk, constantTerm_mergeWeb, constantTerm_splitWeb, ha', hb,
      show ¬ n < a by omega]
  · rw [rungE, if_neg hr.ne']
    split_ifs
    · simp
    · simp [constantTerm_whisk, constantTerm_mergeWeb, constantTerm_splitWeb, ha.ne', hr.ne']

/-- The constant term of a rung to the right. -/
theorem constantTerm_rungF (s a b : ℕ) (hb : 0 < b) (hb' : b ≤ n) (ha : a ≤ n) :
    FreeAlgebra.algebraMapInv (rungF (n := n) K s a b) = if s = 0 then (1 : K) else 0 := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · simp [rungF, constantTerm_whisk, constantTerm_mergeWeb, constantTerm_splitWeb, hb', ha,
      show ¬ n < b by omega]
  · rw [rungF, if_neg hs.ne']
    split_ifs
    · simp
    · simp [constantTerm_whisk, constantTerm_mergeWeb, constantTerm_splitWeb, hb.ne', hs.ne']

/-- No relation writes the identity of two strands `1` through other webs: on these words every
relation has constant term zero. -/
theorem constantTerm_two_strands :
    ∀ m ∈ relations 3 (1 : ℚˣ) [upward (⟨1, by decide⟩ : Label 3), upward (⟨1, by decide⟩ : Label 3)]
        [upward (⟨1, by decide⟩ : Label 3), upward (⟨1, by decide⟩ : Label 3)],
      (FreeAlgebra.algebraMapInv m : ℚ) = 0 := by
  intro m hm
  have base : ∀ (e : ℤˣ) x y m₀, baseRelation 3 (1 : ℚˣ) x y m₀ → x = [(one₃, e), (one₃, e)] →
      y = [(one₃, e), (one₃, e)] → e = 1 ∧ (FreeAlgebra.algebraMapInv m₀ : ℚ) = 0 := by
    intro e x y m₀ h hx hy
    have len : ∀ a : ℕ, (strand 3 a).length ≤ 1 := fun a => by
      unfold strand; split_ifs <;> simp
    have val : ∀ a, strand 3 a = [(one₃, e)] → a = 1 ∧ e = 1 := by
      intro a h
      unfold strand at h
      split_ifs at h
      have h' := List.head_eq_of_cons_eq h
      exact ⟨congrArg (fun c => c.1.1) h', (congrArg Prod.snd h').symm⟩
    have two : ∀ a b, strand 3 a ++ strand 3 b = [(one₃, e), (one₃, e)] →
        a = 1 ∧ b = 1 ∧ e = 1 := by
      intro a b h
      have h1 : (strand 3 a ++ strand 3 b).length = 2 := congrArg List.length h
      rw [List.length_append] at h1
      have := len a
      have := len b
      have hl : (strand 3 a).length = 1 := by omega
      obtain ⟨h2, h3⟩ := List.append_inj h (hl.trans rfl : _ = [(one₃, e)].length)
      exact ⟨(val a h2).1, (val b h3).1, (val a h2).2⟩
    cases h with
    | mergeAssoc a b c h =>
      have := len (a + b + c)
      rw [hy] at this
      exact absurd (show 2 ≤ 1 from this) (by decide)
    | splitAssoc a b c h =>
      have := len (a + b + c)
      rw [hx] at this
      exact absurd (show 2 ≤ 1 from this) (by decide)
    | bigon a b h =>
      have := len (a + b)
      rw [hx] at this
      exact absurd (show 2 ≤ 1 from this) (by decide)
    | bigon' k l h =>
      have := len k
      rw [hx] at this
      exact absurd (show 2 ≤ 1 from this) (by decide)
    | squareRemoval a b r s ha hrs hb =>
      obtain ⟨rfl, rfl, he⟩ := two a b hx
      obtain ⟨h4, -, -⟩ := two _ _ hy
      obtain ⟨rfl, rfl⟩ : r = 0 ∧ s = 0 := by omega
      exact ⟨he, by simp [constantTerm_rungF, qBinomial]⟩
    | squareSwitch a b r s a' b' ha hb ha' hb' h₁ h₂ =>
      obtain ⟨rfl, rfl, he⟩ := two a b hx
      obtain ⟨rfl, rfl, -⟩ := two _ _ hy
      obtain rfl : s = r := by omega
      refine ⟨he, ?_⟩
      rw [map_sub, map_mul, map_sum, sub_eq_zero, Finset.sum_eq_single s]
      · rcases Nat.eq_zero_or_pos s with rfl | hr
        · simp [constantTerm_rungE, constantTerm_rungF, qBinomialInt]
        · simp [constantTerm_rungF, hr.ne', qBinomialInt,
            qBinomial_eq_zero_of_lt _ hr]
      · intro t ht htr
        simp at ht
        simp [constantTerm_rungE, show s - t ≠ 0 by omega]
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    | switchTag k => exact absurd (show 1 = 2 from congrArg List.length hx) (by decide)
    | tagMigration k l h => exact absurd (show 1 = 2 from congrArg List.length hy) (by decide)
    | tagMigration' k l h => exact absurd (show 1 = 2 from congrArg List.length hy) (by decide)
  rcases hm with h | ⟨x, y, m₀, h, hx, hy, rfl⟩ | ⟨x, y, m₀, h, hx, hy, rfl⟩ |
    ⟨x, y, m₀, h, hx, hy, rfl⟩
  · exact (base 1 _ _ m h rfl rfl).2
  · rw [constantTerm_mirror]
    exact (base 1 _ _ _ h (List.reverse_eq_iff.1 hx.symm) (List.reverse_eq_iff.1 hy.symm)).2
  · refine absurd (base (-1) _ _ _ h ?_ ?_).1 (by decide)
    · exact (map_dual_map_dual x).symm.trans (congrArg (List.map (signature 3).dual) hx.symm)
    · exact (map_dual_map_dual y).symm.trans (congrArg (List.map (signature 3).dual) hy.symm)
  · refine absurd (base (-1) _ _ _ h ?_ ?_).1 (by decide)
    · exact (map_dual_map_dual x).symm.trans (congrArg (List.map (signature 3).dual)
        (List.reverse_eq_iff.1 hx.symm))
    · exact (map_dual_map_dual y).symm.trans (congrArg (List.map (signature 3).dual)
        (List.reverse_eq_iff.1 hy.symm))

/-- The parameter of the spider is the one of its relations: a loop of two colours has the value
`v + v⁻¹` of that parameter. -/
theorem loop_two_parameter :
    ∀ (v : (ZMod 7)ˣ)
    (hm : layer (ZMod 7) [] (.cup ((⟨1, by decide⟩ : Label 2), (1 : ℤˣ))) [] *
        layer (ZMod 7) [] (.cap ((⟨1, by decide⟩ : Label 2), (1 : ℤˣ))) [] ∈
      webSpan (ZMod 7) ([] : List (signature 2).Colour) [])
    (hm' : qBinomial v 2 1 • (1 : (signature 2).Diagram (ZMod 7)) ∈
      webSpan (ZMod 7) ([] : List (signature 2).Colour) []),
      PlanarWebCategory.homMk (s := (⟨[]⟩ : Spider 2 v)) (t := ⟨[]⟩) _ hm =
        PlanarWebCategory.homMk _ hm' :=
  fun _ _ _ => homMk_eq_of_mem_relations (loop_mem_relations _ _ _)

end Equalities

/-- For one colour no label is left, so the empty word is the only object. -/
theorem subsingleton_one : ∀ v : (ZMod 7)ˣ, Subsingleton (Spider 1 v) := fun v =>
  have h : IsEmpty (signature 1).Colour := ⟨fun c => absurd c.1.2 (by omega)⟩
  ⟨fun ⟨x⟩ ⟨y⟩ => by
    cases x with
    | nil => cases y with
      | nil => rfl
      | cons c _ => exact h.elim c
    | cons c _ => exact h.elim c⟩

section Model

/-- The parameter `3` modulo `7`, for which `v + v⁻¹ = 1`. -/
def param : (ZMod 7)ˣ :=
  ⟨3, 5, by decide, by decide⟩

/-- A sign for each tag: its turn and the number of strands on one side of it. -/
def weight (e : ℤˣ) (side : Bool) (x : (signature 2).Layer) : ZMod 7 :=
  match x.2.1 with
  | .vertex w => ((e * (-1) ^ ((if side then x.1.length else x.2.2.length) + w.2.1) : ℤˣ) : ℤ)
  | _ => 1

/-- The value of a combination of webs of two colours. -/
def val (e : ℤˣ) (side : Bool) : (signature 2).Diagram (ZMod 7) →ₐ[ZMod 7] ZMod 7 :=
  FreeAlgebra.lift (ZMod 7) (weight e side)

/-- The value of a layer. -/
theorem val_layer (e : ℤˣ) (side : Bool) (l : List (signature 2).Colour)
    (p : (signature 2).Piece) (r : List (signature 2).Colour) :
    val e side (layer (ZMod 7) l p r) = weight e side (l, p, r) := by
  simp [val, layer]

/-- Strands beside a web change the sign. -/
theorem val_whisk (e : ℤˣ) (side : Bool) (u w : List (signature 2).Colour)
    (m : (signature 2).Diagram (ZMod 7)) :
    val e side (whisk (ZMod 7) u w m) =
      val (e * (-1) ^ (if side then u.length else w.length)) side m := by
  have h : (val e side).comp (whisk (ZMod 7) u w) =
      val (e * (-1) ^ (if side then u.length else w.length)) side := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rcases x with ⟨l, _ | _ | _, r⟩ <;> cases side <;>
      simp [val, weight, pow_add, mul_comm, mul_left_comm, mul_assoc]
  exact DFunLike.congr_fun h m

/-- Two colours leave only the label `1`. -/
theorem label_two (k : Label 2) : k.1 = 1 := by
  have := k.2
  omega

/-- The value of a mirror image. -/
theorem val_mirror (e : ℤˣ) (side : Bool) (m : (signature 2).Diagram (ZMod 7)) :
    val e side (mirror (ZMod 7) m) = val e (!side) m := by
  have h : (val e side).comp (mirror (ZMod 7)) = val e (!side) := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rcases x with ⟨l, _ | _ | ⟨k | k | k | k, i⟩, r⟩
    all_goals first
      | (rename_i h; exact absurd h (by rw [label_two, label_two]; decide))
      | (cases side <;> simp [val, weight, mirror, mirrorPiece, mirrorVertex])
  exact DFunLike.congr_fun h m

/-- The value after reversing all arrows. -/
theorem val_reverseArrows (e : ℤˣ) (side : Bool) (m : (signature 2).Diagram (ZMod 7)) :
    val e side (reverseArrows (ZMod 7) m) = val e side m := by
  have h : (val e side).comp (reverseArrows (ZMod 7)) = val e side := by
    refine FreeAlgebra.hom_ext (funext fun x => ?_)
    rcases x with ⟨l, _ | _ | ⟨k | k | k | k, i⟩, r⟩
    all_goals first
      | (rename_i h; exact absurd h (by rw [label_two, label_two]; decide))
      | (cases side <;> simp [val, weight, reverseArrows, reversePiece, reverseVertex])
  exact DFunLike.congr_fun h m

/-- The value of the merge, and of the split, of `a` and `b`. -/
def mergeVal (e : ℤˣ) (a b : ℕ) : ZMod 7 :=
  if 2 < a + b then 0 else if a = 1 ∧ b = 1 then -(((e : ℤ)) : ZMod 7) else 1

/-- The sign of a strand with a given label. -/
def strandSign (a : ℕ) : ℤˣ :=
  if a = 1 then -1 else 1

/-- The length of an erasable strand as a sign. -/
theorem neg_one_pow_strand (a : ℕ) :
    (-1 : ℤˣ) ^ (strand 2 a).length = strandSign a := by
  by_cases h : a = 1
  · subst h; simp [strand, strandSign]
  · rw [strand, dif_neg (show ¬(0 < a ∧ a < 2) by omega)]; simp [strandSign, h]

/-- The value of a merge. -/
theorem val_mergeWeb (e : ℤˣ) (side : Bool) (a b : ℕ) :
    val e side (mergeWeb (ZMod 7) a b) = mergeVal e a b := by
  unfold mergeWeb mergeVal
  split_ifs
  all_goals first
    | omega
    | (simp; done)
    | (cases side <;>
        simp [val_whisk, tagWebRight, vertexLayer, val_layer, weight, pow_succ, VertexKind.arity])

/-- The value of a split. -/
theorem val_splitWeb (e : ℤˣ) (side : Bool) (a b : ℕ) :
    val e side (splitWeb (ZMod 7) a b) = mergeVal e a b := by
  unfold splitWeb mergeVal
  split_ifs
  all_goals first
    | omega
    | (simp; done)
    | (cases side <;>
        simp [val_whisk, cotagWebRight, vertexLayer, val_layer, weight, pow_succ, VertexKind.arity])

/-- The value of the rung `E`. -/
def valE (e : ℤˣ) (side : Bool) (r a b : ℕ) : ZMod 7 :=
  if b < r ∨ 2 < a + r then 0
  else mergeVal (if side then e * strandSign a else e) r (b - r) *
    mergeVal (if side then e else e * strandSign (b - r)) a r

/-- The value of the rung `F`. -/
def valF (e : ℤˣ) (side : Bool) (s a b : ℕ) : ZMod 7 :=
  if a < s ∨ 2 < b + s then 0
  else mergeVal (if side then e else e * strandSign b) (a - s) s *
    mergeVal (if side then e * strandSign (a - s) else e) s b

/-- The value of the rung `E` as computed. -/
theorem val_rungE (e : ℤˣ) (side : Bool) (r a b : ℕ) :
    val e side (rungE (ZMod 7) r a b) = valE e side r a b := by
  unfold rungE valE
  split_ifs <;> simp_all [val_whisk, val_mergeWeb, val_splitWeb, neg_one_pow_strand]

/-- The value of the rung `F` as computed. -/
theorem val_rungF (e : ℤˣ) (side : Bool) (s a b : ℕ) :
    val e side (rungF (ZMod 7) s a b) = valF e side s a b := by
  unfold rungF valF
  split_ifs <;> simp_all [val_whisk, val_mergeWeb, val_splitWeb, neg_one_pow_strand]

/-- The coefficient `[t + 1]` repeats after six steps. -/
theorem qBinomial_diag (t : ℕ) :
    qBinomial param (t + 1) t = [1, 1, 0, 6, 6, 0].getD (t % 6) 0 := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [qBinomial_succ_succ, qBinomial_self, ih, mul_one]
    have hp : param ^ (6 : ℤ) = 1 := by decide
    have e : ((t + 1 : ℕ) : ℤ) - (t : ℤ) = 1 := by omega
    rw [e]
    have hm : -((t : ℤ) + 1) = -(((t + 1) % 6 : ℕ) : ℤ) + 6 * -(((t + 1) / 6 : ℕ) : ℤ) := by
      omega
    rw [hm, zpow_add, zpow_mul, hp, one_zpow, mul_one,
      show (t + 1) % 6 = (t % 6 + 1) % 6 by omega]
    have : t % 6 < 6 := Nat.mod_lt _ (by norm_num)
    interval_cases t % 6 <;> decide

/-- The coefficient of a square switch for large index. -/
def switchCoeff (m : ℤ) (ρ : ℕ) : ZMod 7 :=
  if m = -1 then (-1) ^ ρ else if m = -2 then (-1) ^ ρ * [1, 1, 0, 6, 6, 0].getD ρ 0 else 0

/-- The coefficient only depends on the index modulo `6` from `3` on. -/
theorem qBinomialInt_eq (m : ℤ) (h : -2 ≤ m) (h' : m ≤ 2) (t : ℕ) (ht : 3 ≤ t) :
    qBinomialInt param m t = switchCoeff m (t % 6) := by
  have hs : (-1 : ZMod 7) ^ t = (-1) ^ (t % 6) := by
    conv_lhs => rw [← Nat.mod_add_div t 6, pow_add, pow_mul]
    norm_num
  interval_cases m <;> simp only [qBinomialInt, switchCoeff] <;> norm_num
  · rw [show Int.toNat 2 + t - 1 = t + 1 by simp; omega, qBinomial_diag, hs]; rfl
  · exact hs
  all_goals exact qBinomial_eq_zero_of_lt _ (by omega)

/-- The square switch with small indices, checked case by case. -/
theorem switch_small : ∀ (e : ℤˣ) (side : Bool) (a b a' b' : Fin 3) (r : Fin 5) (s : Fin 7),
    a'.1 + s.1 = a.1 + r.1 → b'.1 + r.1 = b.1 + s.1 →
    valF e side s.1 a.1 b.1 * valE e side r.1 (a.1 - s.1) (b.1 + s.1) =
      ∑ t ∈ Finset.range (min r.1 s.1 + 1),
        qBinomialInt param ((a.1 : ℤ) - b.1 + r.1 - s.1) t *
          (valE e side (r.1 - t) a.1 b.1 *
            valF e side (s.1 - t) (a.1 + (r.1 - t)) (b.1 - (r.1 - t))) := by
  decide +kernel

/-- The sum that is left of a square switch with large indices. -/
theorem switch_tail : ∀ (e : ℤˣ) (side : Bool) (a b a' : Fin 3) (ρ : Fin 6),
    ∑ i ∈ Finset.range (3 - (a'.1 - a.1)),
      switchCoeff ((a'.1 : ℤ) - b.1) ((ρ.1 + i) % 6) *
        (valE e side (2 - i) a.1 b.1 *
          valF e side (a.1 + 2 - a'.1 - i) (a.1 + (2 - i)) (b.1 - (2 - i))) = 0 := by
  decide +kernel

/-- Square removal, checked case by case. -/
theorem removal : ∀ (e : ℤˣ) (side : Bool) (a b r s : Fin 3),
    r.1 + s.1 ≤ a.1 → b.1 + (r.1 + s.1) ≤ 2 →
    valF e side s.1 a.1 b.1 * valF e side r.1 (a.1 - s.1) (b.1 + s.1) =
      qBinomial param (r.1 + s.1) r.1 * valF e side (r.1 + s.1) a.1 b.1 := by
  decide +kernel

/-- Associativity, checked case by case. -/
theorem assoc_cases : ∀ (e : ℤˣ) (side : Bool) (a b c : Fin 3), a.1 + b.1 + c.1 ≤ 2 →
    mergeVal (if side then e else e * strandSign c.1) a.1 b.1 * mergeVal e (a.1 + b.1) c.1 =
      mergeVal (if side then e * strandSign a.1 else e) b.1 c.1 *
        mergeVal e a.1 (b.1 + c.1) := by
  decide +kernel

/-- The bigon, checked case by case. -/
theorem bigon_cases : ∀ (e : ℤˣ) (a b : Fin 3), a.1 + b.1 ≤ 2 →
    mergeVal e a.1 b.1 * mergeVal e a.1 b.1 = qBinomial param (a.1 + b.1) a.1 := by
  decide +kernel

/-- The bigon with a downward edge, checked case by case. -/
theorem bigon'_cases : ∀ (e : ℤˣ) (side : Bool) (k : Fin 2),
    mergeVal (if side then -e else e) 1 k.1 * mergeVal (if side then -e else e) 1 k.1 =
      qBinomial param (2 - k.1) 1 := by
  decide +kernel

/-- The square switch holds for every index. -/
theorem switch (e : ℤˣ) (side : Bool) (a b r s a' b' : ℕ) (ha : a ≤ 2) (hb : b ≤ 2)
    (ha' : a' ≤ 2) (hb' : b' ≤ 2) (h₁ : a' + s = a + r) (h₂ : b' + r = b + s) :
    valF e side s a b * valE e side r (a - s) (b + s) =
      ∑ t ∈ Finset.range (min r s + 1), qBinomialInt param ((a : ℤ) - b + r - s) t *
        (valE e side (r - t) a b * valF e side (s - t) (a + (r - t)) (b - (r - t))) := by
  by_cases hr : r < 5
  · exact switch_small e side ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨a', by omega⟩ ⟨b', by omega⟩ ⟨r, hr⟩
      ⟨s, by omega⟩ h₁ h₂
  have hzero : valF e side s a b = 0 := if_pos (.inl (by omega))
  rw [hzero, zero_mul, Finset.range_eq_Ico,
    ← Finset.sum_Ico_consecutive _ (Nat.zero_le (r - 2)) (by omega),
    Finset.sum_eq_zero (s := Finset.Ico 0 (r - 2)) fun t ht => ?_, zero_add,
    Finset.sum_Ico_eq_sum_range, show min r s + 1 - (r - 2) = 3 - (a' - a) by omega]
  · refine ((Finset.sum_congr rfl fun i hi => ?_).trans
      (switch_tail e side ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨a', by omega⟩
        ⟨(r - 2) % 6, Nat.mod_lt _ (by norm_num)⟩)).symm
    rw [Finset.mem_range] at hi
    rw [qBinomialInt_eq _ (by omega) (by omega) _ (by omega),
      show r - (r - 2 + i) = 2 - i by omega, show s - (r - 2 + i) = a + 2 - a' - i by omega,
      show (a : ℤ) - b + r - s = (a' : ℤ) - b by omega,
      show (r - 2 + i) % 6 = ((r - 2) % 6 + i) % 6 by omega]
  · rw [Finset.mem_Ico] at ht
    rw [show valE e side (r - t) a b = 0 from if_pos (.inl (by omega)), zero_mul, mul_zero]

/-- Every relation of the spider of two colours has the value zero. -/
theorem val_baseRelation (e : ℤˣ) (side : Bool) {x y : List (signature 2).Colour}
    {m : (signature 2).Diagram (ZMod 7)} (h : baseRelation 2 param x y m) :
    val e side m = 0 := by
  cases h with
  | mergeAssoc a b c h =>
    simp only [map_sub, map_mul, val_whisk, val_mergeWeb, sub_eq_zero]
    have := assoc_cases e side ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h
    cases side <;> simpa [neg_one_pow_strand] using this
  | splitAssoc a b c h =>
    simp only [map_sub, map_mul, val_whisk, val_splitWeb, sub_eq_zero]
    have := assoc_cases e side ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨c, by omega⟩ h
    cases side <;> simpa [neg_one_pow_strand, mul_comm] using this
  | bigon a b h =>
    simp only [map_sub, map_mul, map_smul, map_one, val_mergeWeb, val_splitWeb, sub_eq_zero,
      smul_eq_mul, mul_one]
    exact bigon_cases e ⟨a, by omega⟩ ⟨b, by omega⟩ h
  | bigon' k l h =>
    have hl := label_two l
    simp only [map_sub, map_mul, map_smul, map_one, val_whisk, val_mergeWeb, val_splitWeb,
      val_layer, weight, sub_eq_zero, smul_eq_mul, one_mul, mul_one, hl] at *
    have := bigon'_cases e side ⟨k, by omega⟩
    cases side <;> simpa using this
  | squareRemoval a b r s ha hrs hb =>
    simp only [map_sub, map_mul, map_smul, val_rungF, sub_eq_zero, smul_eq_mul]
    exact removal e side ⟨a, by omega⟩ ⟨b, by omega⟩ ⟨r, by omega⟩ ⟨s, by omega⟩ hrs hb
  | squareSwitch a b r s a' b' ha hb ha' hb' h₁ h₂ =>
    simp only [map_sub, map_mul, map_sum, map_smul, val_rungE, val_rungF, sub_eq_zero,
      smul_eq_mul]
    exact switch e side a b r s a' b' ha hb ha' hb' h₁ h₂
  | switchTag k =>
    simp [tagWeb, tagWebRight, vertexLayer, val_layer, weight, label_two k, pow_succ,
      VertexKind.arity]
  | tagMigration k l h => exact absurd h (by rw [label_two, label_two]; decide)
  | tagMigration' k l h => exact absurd h (by rw [label_two, label_two]; decide)

/-- Two colours: a piece changes the number of strands by an even number. -/
theorem neg_one_pow_cod (p : (signature 2).Piece) :
    (-1 : ℤˣ) ^ p.cod.length = (-1) ^ p.dom.length := by
  rcases p with _ | _ | ⟨k | k | k | k, i⟩
  all_goals first
    | (rename_i h; exact absurd h (by rw [label_two, label_two]; decide))
    | rfl
    | (simp [Piece.dom, Piece.cod, signature, VertexKind.baseLegs]; done)
    | exact Int.units_sq _
    | exact (Int.units_sq _).symm

/-- The value of two distant pieces does not depend on their order. -/
theorem val_exchange (e : ℤˣ) (side : Bool) (a : List (signature 2).Colour)
    (p : (signature 2).Piece) (b : List (signature 2).Colour) (p' : (signature 2).Piece)
    (c : List (signature 2).Colour) :
    weight e side (a, p, b ++ p'.dom ++ c) * weight e side (a ++ p.cod ++ b, p', c) =
      weight e side (a ++ p.dom ++ b, p', c) * weight e side (a, p, b ++ p'.cod ++ c) := by
  rcases p with _ | _ | w <;> rcases p' with _ | _ | w' <;> cases side <;>
    simp [weight, pow_add, neg_one_pow_cod, mul_comm, mul_left_comm]

/-- Isotopy and the relations have the value zero. -/
theorem val_allRelations {e : ℤˣ} {side : Bool} {x y : List (signature 2).Colour}
    {m : (signature 2).Diagram (ZMod 7)}
    (h : m ∈ PlanarWebCategory.allRelations (relations 2 param) () x y) : val e side m = 0 := by
  rcases h with ⟨d, d', hd, rfl⟩ | h | h | h | h
  · simp only [layerProd, map_sub, map_list_prod, sub_eq_zero, List.map_map]
    cases hd with
    | exchange a p b p' c =>
      simpa [val] using val_exchange e side a p b p' c
    | zigzagLeft c => simp [val, weight]
    | zigzagRight c => simp [val, weight]
    | turn w c t hw =>
      obtain ⟨k | k | k | k, i⟩ := w
      all_goals first
        | (rename_i h; exact absurd h (by rw [label_two, label_two]; decide))
        | (simp only [VertexKind.arity] at i; fin_cases i <;> cases side <;>
            simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
              Function.comp_apply, val, signature] <;>
            erw [FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply,
              FreeAlgebra.lift_ι_apply] <;>
            simp [weight, VertexKind.arity, pow_succ] <;>
            erw [List.length_singleton, List.length_nil] <;> simp)
  · exact val_baseRelation e side h
  · obtain ⟨_, _, m₀, h₀, -, -, rfl⟩ := h
    rw [val_mirror]; exact val_baseRelation e _ h₀
  · obtain ⟨_, _, m₀, h₀, -, -, rfl⟩ := h
    rw [val_reverseArrows]; exact val_baseRelation e _ h₀
  · obtain ⟨_, _, m₀, h₀, -, -, rfl⟩ := h
    rw [val_mirror, val_reverseArrows]; exact val_baseRelation e _ h₀

/-- The value is an invariant of morphisms of the spider. -/
theorem val_eq_of_homMk_eq {s t : Spider 2 param} {m m' : (signature 2).Diagram (ZMod 7)}
    {hm : m ∈ webSpan (ZMod 7) s.word t.word} {hm' : m' ∈ webSpan (ZMod 7) s.word t.word}
    (h : PlanarWebCategory.homMk (s := s) (t := t) m hm = PlanarWebCategory.homMk m' hm') :
    val 1 true m = val 1 true m' := by
  suffices ∀ x ∈ ideal (ZMod 7) (fun _ _ => ()) (fun _ => ()) Piece.dom Piece.cod
      (PlanarWebCategory.allRelations (relations 2 param)) () s.word t.word, val 1 true x = 0 from
    sub_eq_zero.1 (by rw [← map_sub]; exact this _ (Hom₂.mk_eq_mk_iff.1 h))
  intro x hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, w, x', y', ρ, α, β, hρ, -, -, -, rfl⟩ := hx
    rw [map_mul, map_mul, val_whisk]
    rcases hρ with hR | ⟨p, g, q, g', r, -, -, rfl⟩
    · simp [val_allRelations hR]
    · have he := val_exchange ((-1) ^ u.length) true p g q g' r
      simp only [List.append_assoc] at he
      simp [val, he]
  | zero => simp
  | add a b _ _ ha hb => simp [ha, hb]
  | smul c a _ ha => simp [ha]

/-- The spider of two colours does not collapse: the empty web is not zero. -/
theorem id_unit_ne_zero : (𝟙 (𝟙_ (Spider 2 param)) : _ ⟶ _) ≠ 0 := fun h => by
  have e := val_eq_of_homMk_eq (hm' := zero_mem _) h
  simp at e
  exact absurd e (by decide)

end Model

section Colours

open TensorProduct
open PlanarWebCategory (DiagEq diagEq_of_rel diagEq_exchange diagEq_zigzagRight layer_mem_webSpan
  whisk_layer)

variable {K : Type} [Field K] (q : Kˣ) [Fact (∀ m : ℕ, m ≠ 0 → q ^ m ≠ 1)]

/-- The basis vector of one letter and another one are disjoint. -/
theorem disjoint_letters {a b : Fin n} (h : a ≠ b) :
    Disjoint ({a} : Finset (Fin n)) {b} :=
  Finset.disjoint_singleton.2 h

/-- The empty web is not zero, for any number of colours. -/
theorem id_unit_ne_zero' : (𝟙 (𝟙_ (Spider n q)) : _ ⟶ _) ≠ 0 := fun h => by
  let Γ := modelGamma (n := n) q
  have e : 𝟙 (Γ.functor.obj (𝟙_ (Spider n q))) = 0 := by
    rw [← CategoryTheory.Functor.map_id, h, Functor.map_zero]
  have e' : Functor.LaxMonoidal.ε Γ.functor ≫ 𝟙 _ ≫ Functor.OplaxMonoidal.η Γ.functor = 0 := by
    rw [e, Limits.zero_comp, Limits.comp_zero]
  rw [Category.id_comp, Functor.Monoidal.ε_η] at e'
  have e₁ := LinearMap.congr_fun (congrArg Subtype.val e') (1 : K)
  exact one_ne_zero (α := K) e₁

/-- A merge is not zero. -/
theorem mergeHom_ne_zero (k l : Label n) (h : k.1 + l.1 < n) : Spider.mergeHom q k l h ≠ 0 := by
  intro e
  have em := (modelGamma q).map_merge k l h
  rw [e, Functor.map_zero, Limits.zero_comp, Limits.comp_zero, Limits.comp_zero] at em
  obtain ⟨U, -, hU⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin n)))
    (n := k.1 + l.1) (by rw [Finset.card_univ, Fintype.card_fin]; exact h.le)
  obtain ⟨S, hSU, hS⟩ := Finset.exists_subset_card_eq (s := U) (n := k.1) (by omega)
  have hT : (U \ S).card = l.1 := by
    rw [Finset.card_sdiff_of_subset hSU, hU, hS, Nat.add_sub_cancel_left]
  have e' := LinearMap.congr_fun em
    ((Finsupp.single ⟨S, hS⟩ (1 : K) : exteriorPower.Subsets n k.1 →₀ K) ⊗ₜ[K]
      (Finsupp.single ⟨U \ S, hT⟩ (1 : K) : exteriorPower.Subsets n l.1 →₀ K))
  simp only [exteriorPower.wedge] at e'
  erw [TensorProduct.lift.tmul, Finsupp.linearCombination_single, one_smul,
    Finsupp.linearCombination_single, one_smul, dif_pos disjoint_sdiff_self_right] at e'
  exact pow_ne_zero _ (neg_ne_zero.2 q.ne_zero) (Finsupp.single_eq_zero.1 e'.symm)

/-- A merge followed by a split is no multiple of two straight strands. -/
theorem merge_split_ne_smul (hn : 1 + 1 < n) (c : K) :
    Spider.mergeHom q ⟨1, Nat.one_pos, by omega⟩ ⟨1, Nat.one_pos, by omega⟩ hn ≫
        Spider.splitHom q ⟨1, Nat.one_pos, by omega⟩ ⟨1, Nat.one_pos, by omega⟩ hn ≠
      c • 𝟙 _ := by
  set k : Label n := ⟨1, Nat.one_pos, by omega⟩
  let Γ := modelGamma (n := n) q
  intro e
  have e₀ : ((((Γ.upIso k).inv ⊗ₘ (Γ.upIso k).inv) ≫ Functor.LaxMonoidal.μ Γ.functor _ _ ≫
        Γ.functor.map (Spider.mergeHom q k k hn) ≫ (Γ.upIso (k.add k hn)).hom) ≫
      ((Γ.upIso (k.add k hn)).inv ≫ Γ.functor.map (Spider.splitHom q k k hn) ≫
        Functor.OplaxMonoidal.δ Γ.functor _ _ ≫ ((Γ.upIso k).hom ⊗ₘ (Γ.upIso k).hom))) =
      c • 𝟙 _ := by
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [← Functor.map_comp_assoc, e, Functor.map_smul, CategoryTheory.Functor.map_id]
    simp [tensorHom_comp_tensorHom]
  have e₁ : exteriorPower.comultiply q 1 1 ∘ₗ exteriorPower.wedge q 1 1 =
      c • (LinearMap.id : (exteriorPower.Subsets n 1 →₀ K) ⊗[K] (exteriorPower.Subsets n 1 →₀ K)
        →ₗ[K] _) := by
    rw [← Γ.map_merge k k hn, ← Γ.map_split k k hn]
    exact congrArg Subtype.val e₀
  let x (a : Fin n) : exteriorPower.Subsets n 1 →₀ K :=
    Finsupp.single ⟨{a}, Finset.card_singleton a⟩ 1
  have hw : ∀ a, exteriorPower.wedge q 1 1 (x a ⊗ₜ[K] x a) = 0 := fun a => by
    simp [x, exteriorPower.wedge]
  have hc : c = 0 := by
    have e₂ := LinearMap.congr_fun e₁ (x ⟨0, by omega⟩ ⊗ₜ[K] x ⟨0, by omega⟩)
    rw [LinearMap.comp_apply, hw, map_zero, LinearMap.smul_apply, LinearMap.id_apply] at e₂
    have e₃ := congrArg ((TensorProduct.lid K K).toLinearMap ∘ₗ TensorProduct.map
      (Finsupp.lapply ⟨{(⟨0, by omega⟩ : Fin n)}, Finset.card_singleton _⟩)
      (Finsupp.lapply ⟨{(⟨0, by omega⟩ : Fin n)}, Finset.card_singleton _⟩)) e₂
    simpa [x] using e₃.symm
  subst hc
  rw [zero_smul] at e₁
  have h01 : (⟨0, by omega⟩ : Fin n) ≠ ⟨1, by omega⟩ := by simp
  have hb : ∀ U : exteriorPower.Subsets n (1 + 1),
      exteriorPower.wedge q 1 1 (exteriorPower.comultiply q 1 1 (Finsupp.single U 1)) =
        qBinomial q (1 + 1) 1 • Finsupp.single U 1 := fun U => by
    refine exteriorPower.toWedge_injective (1 + 1) ?_
    rw [exteriorPower.toWedge_wedge, exteriorPower.toWedge_comultiply, map_smul,
      exteriorPower.toWedge_single]
    exact (ExteriorWebs.mul_split q 1 U.1).trans (by rw [U.2]; rfl)
  have e₂ := congrArg (exteriorPower.wedge q 1 1)
    (LinearMap.congr_fun e₁ (x ⟨0, by omega⟩ ⊗ₜ[K] x ⟨1, by omega⟩))
  rw [LinearMap.comp_apply, LinearMap.zero_apply, map_zero] at e₂
  simp only [x, exteriorPower.wedge, TensorProduct.lift.tmul, Finsupp.linearCombination_single,
    one_smul] at e₂
  rw [dif_pos (disjoint_letters h01), ← Finsupp.smul_single_one, map_smul, map_smul,
    ← exteriorPower.wedge] at e₂
  rw [hb, smul_smul, smul_eq_zero, mul_eq_zero, qBinomial_one_right] at e₂
  rcases e₂ with (e₂ | e₂) | e₂
  · exact pow_ne_zero _ (neg_ne_zero.2 q.ne_zero) e₂
  · exact qInt_ne_zero q (eq_zero_of_zpow_eq_one q) (by omega) e₂
  · exact one_ne_zero (Finsupp.single_eq_zero.1 e₂)

/-- A split of a strand `3` of four colours is not zero. -/
theorem splitHom_four_ne_zero (h : one₄.1 + two₄.1 < 4) :
    Spider.splitHom q one₄ two₄ h ≠ 0 := by
  intro e
  have hb : DiagEq (relations 4 q) [upward three₄] [upward three₄]
      (splitWeb K 1 2 * mergeWeb K 1 2) (qBinomial q (1 + 2) 1 • 1) :=
    diagEq_of_rel (.inl (.bigon 1 2 (by norm_num)))
      (mul_mem_cells (splitWeb_mem 1 2) (mergeWeb_mem 1 2))
      (Submodule.smul_mem _ _ (one_mem_cells () _))
  have e₁ : Spider.splitHom q one₄ two₄ h ≫ Spider.mergeHom q one₄ two₄ h =
      qBinomial q (1 + 2) 1 • 𝟙 _ := hb.mk_eq.trans (Hom₂.mk_smul _ (one_mem_cells () _))
  rw [e, Limits.zero_comp] at e₁
  have hq : qBinomial q (1 + 2) 1 ≠ 0 := by
    rw [qBinomial_one_right]
    exact qInt_ne_zero q (eq_zero_of_zpow_eq_one q) (by omega)
  have e₂ : 𝟙 (Spider.up q (one₄.add two₄ h)) = 0 :=
    (smul_eq_zero.1 e₁.symm).resolve_left hq
  refine mergeHom_ne_zero q one₄ two₄ h ?_
  rw [← Category.comp_id (Spider.mergeHom q one₄ two₄ h), e₂, Limits.comp_zero]

/-- Four colours: on `(1, 2)` no coefficient but `-1` makes the square switch hold, so the
strands are not zero and the sign of `[-1]` is forced. -/
theorem squareSwitch_one_two_scalar (c : K)
    (h : SameMorphism q [upward one₄, upward two₄] [upward one₄, upward two₄]
      (rungF K 1 1 2 * rungE K 1 0 3) (rungE K 1 1 2 * rungF K 1 2 1 + c • 1)) : c = -1 := by
  obtain ⟨hm, hm', e⟩ := h
  obtain ⟨hm₀, hm'', e₀⟩ := squareSwitch_one_two (v := q)
  have d : DiagEq (relations 4 q) [upward one₄, upward two₄] [upward one₄, upward two₄]
      (rungE K 1 1 2 * rungF K 1 2 1 + c • 1) (rungE K 1 1 2 * rungF K 1 2 1 - 1) :=
    ⟨hm', hm'', Hom₂.mk_eq_mk_iff.1 (e.symm.trans e₀)⟩
  have hX : rungE K 1 1 2 * rungF K 1 2 1 ∈
      webSpan K [upward one₄, upward two₄] [upward one₄, upward two₄] :=
    mul_mem_cells (rungE_mem (r := 1) (a := 1) (b := 2) (a' := 2) (b' := 1) rfl rfl)
      (rungF_mem (s := 1) (a := 2) (b := 1) (a' := 1) (b' := 2) rfl rfl)
  have h1 : (1 : (signature 4).Diagram K) ∈
      webSpan K [upward one₄, upward two₄] [upward one₄, upward two₄] := one_mem_cells () _
  have d₂ : DiagEq (relations 4 q) [upward one₄, upward two₄] [upward one₄, upward two₄]
      ((c + 1) • 1) 0 := by
    have := (d.sub (DiagEq.refl (rel := relations 4 q) hX)).add (DiagEq.refl h1)
    simpa [add_smul] using this
  by_contra hc
  have hc' : c + 1 ≠ 0 := fun h0 => hc (eq_neg_of_add_eq_zero_left h0)
  have d₃ := d₂.smul (c + 1)⁻¹
  rw [smul_smul, inv_mul_cancel₀ hc', one_smul, smul_zero] at d₃
  have hl : one₄.1 + two₄.1 < 4 := by norm_num
  have hmg : mergeWeb K 1 2 ∈ webSpan K [upward one₄, upward two₄] [upward three₄] :=
    mergeWeb_mem (n := 4) 1 2
  have d₄ := d₃.mul (DiagEq.refl (rel := relations 4 q) hmg)
  rw [one_mul, zero_mul] at d₄
  exact mergeHom_ne_zero q one₄ two₄ hl (d₄.symm.mk_eq.symm.trans Hom₂.mk_zero)

/-- Four colours: the tag above the merge of `2, 1` equals exactly the migrated tag, with the
sides as drawn; another side of either tag would change the sign. -/
theorem tagMigration_scalar (c : K)
    (h : SameMorphism q [upward two₄, upward one₄] [downward one₄]
      (mergeWeb K 2 1 * tagWebRight K three₄)
      (c • (whisk K [upward two₄] [] (tagWebRight K one₄) *
            layer K [] (.cup (downward one₄)) [upward two₄, downward three₄] *
          whisk K [downward one₄] [downward three₄] (mergeWeb K 1 2) *
        layer K [downward one₄] (.cap (upward three₄)) []))) : c = 1 := by
  obtain ⟨hm, hm', e⟩ := h
  have hl : two₄.1 + one₄.1 < 4 := by norm_num
  set R := whisk K [upward two₄] [] (tagWebRight K one₄) *
        layer K [] (.cup (downward one₄)) [upward two₄, downward three₄] *
      whisk K [downward one₄] [downward three₄] (mergeWeb K 1 2) *
    layer K [downward one₄] (.cap (upward three₄)) [] with hR
  have hRm : R ∈ webSpan K [upward two₄, upward one₄] [downward one₄] :=
    mul_mem_cells (mul_mem_cells (mul_mem_cells
      (whisk_mem _ _ (tagWebRight_mem_webSpan one₄) rfl rfl) (layer_mem_webSpan rfl rfl))
      (whisk_mem _ _ (mergeWeb_mem 1 2) rfl rfl)) (layer_mem_webSpan rfl rfl)
  have r : DiagEq (relations 4 q) [upward two₄, upward one₄] [downward one₄]
      (mergeWeb K 2 1 * tagWebRight K three₄) R :=
    diagEq_of_rel (.inl (.tagMigration two₄ one₄ hl)) hm hRm
  have d : DiagEq (relations 4 q) [upward two₄, upward one₄] [downward one₄]
      (mergeWeb K 2 1 * tagWebRight K three₄) (c • R) :=
    ⟨hm, hm', Hom₂.mk_eq_mk_iff.1 e⟩
  have d' := d.trans (r.symm.smul c)
  have inv : DiagEq (relations 4 q) [upward three₄] [upward three₄]
      (tagWebRight K three₄ * cotagWebRight K one₄) 1 := tag_cotag q three₄
  have hcot : cotagWebRight K one₄ ∈ webSpan K [downward one₄] [upward three₄] :=
    cotagWebRight_mem one₄
  have hmg : mergeWeb K 2 1 ∈ webSpan K [upward two₄, upward one₄] [upward three₄] :=
    mergeWeb_mem (n := 4) 2 1
  have cancel : DiagEq (relations 4 q) [upward two₄, upward one₄] [upward three₄]
      (mergeWeb K 2 1 * tagWebRight K three₄ * cotagWebRight K one₄) (mergeWeb K 2 1) := by
    have := (DiagEq.refl (rel := relations 4 q) hmg).mul inv
    rwa [← mul_assoc, mul_one] at this
  have d₃ := d'.mul (DiagEq.refl (rel := relations 4 q) hcot)
  rw [smul_mul_assoc] at d₃
  have d'' := cancel.symm.trans (d₃.trans (cancel.smul c))
  have e₁ : Spider.mergeHom q two₄ one₄ hl = c • Spider.mergeHom q two₄ one₄ hl :=
    d''.mk_eq.trans (Hom₂.mk_smul _ hmg)
  by_contra hc
  have e₂ : (1 - c) • Spider.mergeHom q two₄ one₄ hl = 0 := by
    rw [sub_smul, one_smul, ← e₁, sub_self]
  exact mergeHom_ne_zero q two₄ one₄ hl
    ((smul_eq_zero.1 e₂).resolve_left (sub_ne_zero.2 (Ne.symm hc)))

/-- Four colours: the tag above the mixed vertex equals exactly the migrated tag, with the sides
as drawn; another side of either tag would change the sign. -/
theorem tagMigration'_scalar (c : K)
    (h : SameMorphism q [upward three₄, downward two₄] [downward three₄]
      (whisk K [] [downward two₄] (splitWeb K 1 2) *
          layer K [upward one₄] (.cap (upward two₄)) [] * tagWeb K one₄)
      (c • (whisk K [] [downward two₄] (tagWeb K three₄) *
              layer K [] (.cup (downward three₄)) [downward one₄, downward two₄] *
            whisk K [downward three₄] [downward one₄, downward two₄] (splitWeb K 2 1) *
            layer K [downward three₄, upward two₄] (.cap (upward one₄)) [downward two₄] *
          layer K [downward three₄] (.cap (upward two₄)) []))) : c = 1 := by
  obtain ⟨hm, hm', e⟩ := h
  have hl : two₄.1 + one₄.1 < 4 := by norm_num
  have hl' : one₄.1 + two₄.1 < 4 := by norm_num
  set P := whisk K [] [downward two₄] (splitWeb K 1 2) *
    layer K [upward one₄] (.cap (upward two₄)) [] with hP
  set R := whisk K [] [downward two₄] (tagWeb K three₄) *
        layer K [] (.cup (downward three₄)) [downward one₄, downward two₄] *
      whisk K [downward three₄] [downward one₄, downward two₄] (splitWeb K 2 1) *
      layer K [downward three₄, upward two₄] (.cap (upward one₄)) [downward two₄] *
    layer K [downward three₄] (.cap (upward two₄)) [] with hR
  have hRm : R ∈ webSpan K [upward three₄, downward two₄] [downward three₄] :=
    mul_mem_cells (mul_mem_cells (mul_mem_cells (mul_mem_cells
      (whisk_mem _ _ (tagWeb_mem_webSpan three₄) rfl rfl) (layer_mem_webSpan rfl rfl))
      (whisk_mem _ _ (splitWeb_mem 2 1) rfl rfl)) (layer_mem_webSpan rfl rfl))
      (layer_mem_webSpan rfl rfl)
  have hsp : splitWeb K 1 2 ∈ webSpan K [upward three₄] [upward one₄, upward two₄] :=
    splitWeb_mem (n := 4) 1 2
  have hPm : P ∈ webSpan K [upward three₄, downward two₄] [upward one₄] :=
    mul_mem_cells (whisk_mem [] [downward two₄] hsp rfl rfl) (layer_mem_webSpan rfl rfl)
  have r : DiagEq (relations 4 q) [upward three₄, downward two₄] [downward three₄]
      (P * tagWeb K one₄) R :=
    diagEq_of_rel (.inl (.tagMigration' two₄ one₄ hl)) hm hRm
  have d : DiagEq (relations 4 q) [upward three₄, downward two₄] [downward three₄]
      (P * tagWeb K one₄) (c • R) := ⟨hm, hm', Hom₂.mk_eq_mk_iff.1 e⟩
  have d' := d.trans (r.symm.smul c)
  have hcot : cotagWebRight K three₄ ∈ webSpan K [downward three₄] [upward one₄] :=
    cotagWebRight_mem three₄
  have hsw : DiagEq (relations 4 q) [upward one₄] [downward three₄] (tagWeb K one₄)
      ((-1 : K) ^ (1 * (4 - 1)) • tagWebRight K one₄) :=
    diagEq_of_rel (.inl (.switchTag one₄)) (tagWeb_mem_webSpan one₄)
      (Submodule.smul_mem _ _ (tagWebRight_mem_webSpan one₄))
  have inv : DiagEq (relations 4 q) [upward one₄] [upward one₄]
      (tagWeb K one₄ * cotagWebRight K three₄) ((-1 : K) • 1) := by
    have h₁ := (hsw.mul (DiagEq.refl hcot))
    rw [smul_mul_assoc] at h₁
    have h₂ := h₁.trans ((tag_cotag (K := K) q one₄).smul _)
    norm_num at h₂ ⊢
    exact h₂
  have cancel : DiagEq (relations 4 q) [upward three₄, downward two₄] [upward one₄]
      (P * tagWeb K one₄ * cotagWebRight K three₄) ((-1 : K) • P) := by
    have := (DiagEq.refl (rel := relations 4 q) hPm).mul inv
    rwa [← mul_assoc, mul_smul_comm, mul_one] at this
  have d₃ := d'.mul (DiagEq.refl (rel := relations 4 q) hcot)
  rw [smul_mul_assoc] at d₃
  have d'' := (cancel.symm.trans (d₃.trans (cancel.smul c))).smul (-1 : K)
  simp only [smul_smul, neg_mul, mul_neg, one_mul, neg_neg, one_smul, mul_one] at d''
  have hcup : layer K [upward three₄] (.cup (downward two₄)) [] ∈
      webSpan K [upward three₄] [upward three₄, downward two₄, upward two₄] :=
    layer_mem_webSpan rfl rfl
  have bend : DiagEq (relations 4 q) [upward three₄] [upward one₄, upward two₄]
      (layer K [upward three₄] (.cup (downward two₄)) [] * whisk K [] [upward two₄] P)
      (splitWeb K 1 2) := by
    have hc : layer K [] (.cup (downward two₄)) [] ∈
        webSpan K [] [downward two₄, upward two₄] := layer_mem_webSpan rfl rfl
    have h₁ : DiagEq (relations 4 q) [upward three₄]
        [upward one₄, upward two₄, downward two₄, upward two₄]
        (whisk K [] [] (splitWeb K 1 2) *
          whisk K [upward one₄, upward two₄] [] (layer K [] (.cup (downward two₄)) []))
        (whisk K [upward three₄] [] (layer K [] (.cup (downward two₄)) []) *
          whisk K [] [downward two₄, upward two₄] (splitWeb K 1 2)) := by
      simpa using diagEq_exchange (rel := relations 4 q) hc hsp
    have hcap : layer K [upward one₄] (.cap (upward two₄)) [upward two₄] ∈
        webSpan K [upward one₄, upward two₄, downward two₄, upward two₄]
          [upward one₄, upward two₄] := layer_mem_webSpan rfl rfl
    have h₂ := h₁.symm.mul (DiagEq.refl hcap)
    have z := ((diagEq_zigzagRight (K := K) (rel := relations 4 q) (upward two₄)).whisk
      [upward one₄] [])
    have h₃ := (DiagEq.refl (rel := relations 4 q) hsp).mul z
    simp only [map_one, mul_one, map_mul, whisk_layer, whisk_nil, whisk_whisk, List.nil_append,
      List.append_nil, List.singleton_append, hP, mul_assoc,
      show (signature 4).dual (upward two₄) = downward two₄ from rfl] at h₂ h₃ ⊢
    exact h₂.trans h₃
  have s₁ : DiagEq (relations 4 q) [upward three₄] [upward one₄, upward two₄]
      (splitWeb K 1 2) (c • splitWeb K 1 2) := by
    have := bend.symm.trans ((DiagEq.refl hcup).mul (d''.whisk [] [upward two₄]))
    rw [map_smul, mul_smul_comm] at this
    exact this.trans (bend.smul c)
  have e₁ : Spider.splitHom q one₄ two₄ hl' = c • Spider.splitHom q one₄ two₄ hl' :=
    s₁.mk_eq.trans (Hom₂.mk_smul _ hsp)
  by_contra hc
  have e₂ : (1 - c) • Spider.splitHom q one₄ two₄ hl' = 0 := by
    rw [sub_smul, one_smul, ← e₁, sub_self]
  exact splitHom_four_ne_zero q hl'
    ((smul_eq_zero.1 e₂).resolve_left (sub_ne_zero.2 (Ne.symm hc)))

end Colours

end Skein.CKM.Sanity
