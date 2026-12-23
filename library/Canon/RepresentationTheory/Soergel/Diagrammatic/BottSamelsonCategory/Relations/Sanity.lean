import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Relations
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the relations of the Soergel calculus

Every relation has zero localization matrix, a strand alone is no relation, and polynomial forcing
gives the sum of the two sides of a root on a strand. For `A₁ × A₁ × A₁` on `ℚ³` the relations of
two and three colours of the source are among the relations.
-/

noncomputable section

open Module
open CoxeterSystem (braidWord alternatingWord)

namespace CoxeterMatrix.Realization

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W}

theorem relation_matrix_zero (hd : P.IsDemazureSurjective) {x y : List B} {n : ℤ}
    {c : P.LayerAlgebra} (hc : P.IsDefiningRelation cs x y n c) {e f : List Bool}
    (he : e.length = x.length) (hf : f.length = y.length) : matrixEntry cs e f c = 0 :=
  hc.matrixEntry_eq_zero (fractionRoot_ne_zero hd) he hf

theorem strand_not_relation (hd : P.IsDemazureSurjective) (s : B) :
    ¬ P.IsDefiningRelation cs [s] [s] 0 (1 : P.LayerAlgebra) := fun h0 => by
  have h1 := h0.matrixEntry_eq_zero (fractionRoot_ne_zero hd) (e := [true]) (f := [true]) rfl rfl
  simp [← word_nil, matrixEntry_word, wordEntry] at h1

theorem root_forcing (hd : P.IsDemazureSurjective) (s : B) :
    word [(⟨[], .box 2 ⟨_, P.root_mem_doubledIntGrading s⟩, [s]⟩ : P.Layer)] -
        word [⟨[s], .box 2 (-⟨_, P.root_mem_doubledIntGrading s⟩), []⟩] -
        word [⟨[], .endDot s, []⟩,
          ⟨[], .box (2 - 2) ⟨1 + 1,
            by rw [sub_self]; exact add_mem (SetLike.one_mem_graded _) (SetLike.one_mem_graded _)⟩,
            []⟩,
          ⟨[], .startDot s, []⟩] ∈
      P.relationCombinations cs [s] [s] 2 := by
  refine relation_mem_relationCombinations (IsDefiningRelation.forcing s 2 _ _ _ (hd.root_ne_zero s) ?_ ?_)
  · rw [polyAction_simple_root]; rfl
  · rw [Submodule.coe_neg, sub_neg_eq_add, mul_add, mul_one]

theorem unit_two_sided (s : B) :
    (word [(⟨[], .startDot s, [s]⟩ : P.Layer), ⟨[], .merge s, []⟩] -
        word [⟨[s], .startDot s, []⟩, ⟨[], .merge s, []⟩]) ∈
      P.relationCombinations cs [s] [s] 0 := by
  have h1 := sub_mem
    (relation_mem_relationCombinations (IsDefiningRelation.unitLeft (cs := cs) (P := P) s))
    (relation_mem_relationCombinations (IsDefiningRelation.unitRight (cs := cs) (P := P) s))
  simpa using h1

theorem endDot_not_relation (hd : P.IsDemazureSurjective) (s : B) :
    ¬ P.IsDefiningRelation cs [s] [] 1 (word [(⟨[], .endDot s, []⟩ : P.Layer)]) := fun h0 => by
  have h1 := h0.matrixEntry_eq_zero (fractionRoot_ne_zero hd) (e := [false]) (f := []) rfl rfl
  simp only [matrixEntry_word, wordEntry, Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.top,
    Generator.top, List.append_nil, List.length_nil] at h1
  simp only [bitLists, Finset.sum_singleton, Layer.entry_endDot] at h1
  simp [Generator.entry, subexpression, fractionAction_one] at h1

/-- Dots on two strands may be slid past each other. -/
theorem slide_dots (s t : B) :
    word [(⟨[], .startDot s, [t]⟩ : P.Layer), ⟨[s], .endDot t, []⟩] -
        word [⟨[], .endDot t, []⟩, ⟨[], .startDot s, []⟩] ∈
      P.relationCombinations cs [t] [s] 2 :=
  relation_mem_relationCombinations
    (IsDefiningRelation.interchange (cs := cs) (Generator.startDot s) (Generator.endDot t) [])

/-! ### The example `A₁ × A₁ × A₁` on `ℚ³` -/

/-- The Coxeter matrix of `A₁ × A₁ × A₁`. -/
def M₀ : CoxeterMatrix (Fin 3) where
  M := Matrix.of fun i j => if i = j then 1 else 2
  isSymm := Matrix.IsSymm.ext fun i j => by simp [eq_comm]
  diagonal i := by simp
  off_diagonal i j hij := by simp [hij]

theorem M₀_apply {i j : Fin 3} (hij : i ≠ j) : M₀ i j = 2 := if_neg hij

/-- The simple reflections of the example act on `ℚ³` by sign changes of the coordinates. -/
def P₀ : M₀.Realization ℚ (Fin 3 → ℚ) where
  coroot s := Pi.single s 1
  root s := (2 : ℚ) • LinearMap.proj s
  root_coroot s := by simp
  isLiftable i j := by
    refine LinearMap.ext fun v => funext fun r => ?_
    fin_cases i <;> fin_cases j <;> fin_cases r <;>
      simp [M₀, pow_two, preReflection_apply] <;> ring
  twoColorQuantum_eq_zero s t hst _ := by
    rw [M₀_apply hst]
    simp [twoColorQuantum, hst, hst.symm]

theorem hb₀ : P₀.IsBalanced := fun s t hst _ _ => by
  rw [M₀_apply hst]; rfl

theorem hd₀ : P₀.IsDemazureSurjective := fun s =>
  ⟨fun c => ⟨Pi.single s (c / 2), by simp [P₀]; ring⟩,
    fun c => ⟨c • LinearMap.proj s, by simp [P₀]⟩⟩

theorem root_ne_zero₀ (s : Fin 3) : P₀.root s ≠ 0 := hd₀.root_ne_zero s

/-- The Coxeter system of the example. -/
abbrev cs₀ : CoxeterSystem M₀ M₀.Group := M₀.toCoxeterSystem

theorem simple_comm (s t : Fin 3) : cs₀.simple s * cs₀.simple t = cs₀.simple t * cs₀.simple s := by
  rcases eq_or_ne s t with rfl | hst
  · rfl
  · have h2 := cs₀.simple_mul_simple_pow s t
    rw [M₀_apply hst, pow_two, mul_eq_one_iff_eq_inv, mul_inv_rev, CoxeterSystem.inv_simple,
      CoxeterSystem.inv_simple] at h2
    exact h2

theorem finite_group : Finite M₀.Group := by
  refine Finite.of_surjective (fun p : Bool × Bool × Bool =>
    subexpression cs₀ [0, 1, 2] [p.1, p.2.1, p.2.2]) fun w => ?_
  induction w using cs₀.simple_induction_left with
  | one => exact ⟨(false, false, false), by simp [subexpression]⟩
  | mul_simple_left w i ih =>
    obtain ⟨⟨a, b, c⟩, rfl⟩ := ih
    have comm : ∀ (i j : Fin 3) (x : M₀.Group),
        cs₀.simple i * (cs₀.simple j * x) = cs₀.simple j * (cs₀.simple i * x) := fun i j x => by
      rw [← mul_assoc, simple_comm, mul_assoc]
    fin_cases i
    · refine ⟨(!a, b, c), ?_⟩
      cases a <;> simp only [subexpression, Bool.not_true, Bool.not_false, cond_true, cond_false,
        one_mul, mul_one, cs₀.simple_mul_simple_cancel_left, Fin.zero_eta]
    · refine ⟨(a, !b, c), ?_⟩
      cases a <;> cases b <;> simp only [subexpression, Bool.not_true, Bool.not_false, cond_true,
        cond_false, one_mul, mul_one, cs₀.simple_mul_simple_cancel_left, comm 1 0, Fin.mk_one]
    · refine ⟨(a, b, !c), ?_⟩
      cases a <;> cases b <;> cases c <;> simp only [subexpression, Bool.not_true, Bool.not_false,
        cond_true, cond_false, one_mul, mul_one,
        cs₀.simple_mul_simple_self, simple_comm 2 0, simple_comm 2 1, comm 2 0, comm 2 1,
        Fin.reduceFinMk]

theorem fractionAction_root_of_ne {s t : Fin 3} (hst : s ≠ t) :
    P₀.fractionAction cs₀ (cs₀.simple s) (P₀.fractionRoot t) = P₀.fractionRoot t := by
  rw [fractionRoot, fractionAction_algebraMap]
  congr 1
  simp only [polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply,
    CoxeterSystem.inv_simple, representation_simple]
  congr 1
  refine LinearMap.ext fun v => ?_
  simp [P₀, preReflection_apply, LinearMap.dualMap_apply, hst.symm]

theorem subexpression_eq_iff {s t : Fin 3} (hst : s ≠ t) (a b c d : Bool) :
    subexpression cs₀ [s, t] [a, b] = subexpression cs₀ [t, s] [c, d] ↔ c = b ∧ d = a := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' := congrArg (fun w => P₀.representation cs₀ w (fun _ => (1 : ℚ))) h
    have hs := congrFun h' s
    have ht := congrFun h' t
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [subexpression, cond_true, cond_false, one_mul, mul_one, map_mul, map_one,
        End.mul_apply, End.one_apply, representation_simple] at hs ht <;>
      simp [preReflection_apply, P₀, hst, hst.symm] at hs ht ⊢
    all_goals first | (norm_num at ht; done) | norm_num at hs
  · rintro ⟨rfl, rfl⟩
    cases c <;> cases d <;>
      simp [subexpression, simple_comm s t, -CoxeterMatrix.toCoxeterSystem_simple]

theorem braidWord₀ {s t : Fin 3} (hst : s ≠ t) : braidWord M₀ s t = [s, t] := by
  rw [braidWord, M₀_apply hst]
  rfl

/-- In the example the `4`-valent vertex permutes the coordinates. -/
theorem vertex_entry {s t : Fin 3} (hst : s ≠ t) (hm : M₀ s t ≠ 0) (e f : List Bool) :
    (Generator.vertex (P := P₀) s t hst hm).entry cs₀ e f =
      ((if e.length = 2 ∧ f = e.reverse then 1 else 0 : ℕ) : FractionRing _) := by
  have hc : (e.length = (braidWord M₀ s t).length ∧ f.length = (braidWord M₀ t s).length ∧
      subexpression cs₀ (braidWord M₀ s t) e = subexpression cs₀ (braidWord M₀ t s) f) ↔
      e.length = 2 ∧ f = e.reverse := by
    rw [braidWord₀ hst, braidWord₀ hst.symm]
    rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨b', e⟩⟩⟩ <;> try (simp; done)
    rcases f with _ | ⟨c, _ | ⟨d, _ | ⟨d', f⟩⟩⟩ <;> try (simp; done)
    simp [subexpression_eq_iff hst]
  simp only [Generator.entry]
  by_cases h2 : e.length = 2 ∧ f = e.reverse
  · rw [if_pos (hc.2 h2), if_pos h2, Nat.cast_one, braidWord₀ hst]
    obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 h2.1
    have hs := fractionRoot_ne_zero hd₀ s
    have ht := fractionRoot_ne_zero hd₀ t
    cases a <;> cases b <;>
      simp [subexpression, subexpressionProduct, rootProduct, fractionAction_one,
        fractionAction_mul, fractionAction_root_of_ne hst, fractionAction_root_of_ne hst.symm,
        fractionAction_simple_root, hs, ht, -CoxeterMatrix.toCoxeterSystem_simple]
  · rw [if_neg (fun h => h2 (hc.1 h)), if_neg h2, Nat.cast_zero]

/-- The localization matrix of a slice with one `4`-valent vertex after `n` strands. -/
def swapEntry (n : ℕ) (e f : List Bool) : ℕ :=
  if e.take n = f.take n ∧ e.drop (n + 2) = f.drop (n + 2) ∧
    ((e.drop n).take 2).length = 2 ∧ (f.drop n).take 2 = ((e.drop n).take 2).reverse then 1 else 0

theorem layer_vertex_entry {s t : Fin 3} (hst : s ≠ t) (hm : M₀ s t ≠ 0) (l r : List (Fin 3))
    (e f : List Bool) :
    Layer.entry (P := P₀) cs₀ ⟨l, .vertex s t hst hm, r⟩ e f =
      (swapEntry l.length e f : FractionRing _) := by
  have hb : (Generator.vertex (P := P₀) s t hst hm).bottom.length = 2 := by
    simp [Generator.bottom, braidWord₀ hst]
  have ht : (Generator.vertex (P := P₀) s t hst hm).top.length = 2 := by
    simp [Generator.top, braidWord₀ hst.symm]
  simp only [Layer.entry, Layer.left_mk, Layer.gen_mk, hb, ht, vertex_entry, map_natCast, swapEntry]
  split_ifs <;> simp_all

theorem vertex_isGraph {s t : Fin 3} (hst : s ≠ t) (hm : M₀ s t ≠ 0) (l r : List (Fin 3)) :
    IsGraph [(⟨l, .vertex s t hst hm, r⟩ : P₀.Layer)] (l ++ ([s, t] ++ r)) (l ++ ([t, s] ++ r))
      0 := by
  simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, Generator.degree, braidWord₀ hst, braidWord₀ hst.symm]

theorem vertex_maps_one_to_one {s t : Fin 3} (hst : s ≠ t) (hm : M₀ s t ≠ 0) (f : List Bool)
    (hf : f.length = 2) :
    ∑ e ∈ bitLists 2, (Generator.vertex (P := P₀) s t hst hm).entry cs₀ e f = 1 := by
  have key : ∀ f ∈ bitLists 2,
      (∑ e ∈ bitLists 2, if e.length = 2 ∧ f = e.reverse then 1 else 0 : ℕ) = 1 := by decide
  simp only [vertex_entry, ← Nat.cast_sum, key f (mem_bitLists.2 hf), Nat.cast_one]

/-- The two-colour relation of two commuting colours: crossing twice is the identity. -/
theorem crossing_involution {s t : Fin 3} (hst : s ≠ t) (hm : M₀ s t ≠ 0) (hm' : M₀ t s ≠ 0) :
    P₀.IsDefiningRelation cs₀ [s, t] [s, t] 0
      (word [⟨[], .vertex s t hst hm, []⟩, ⟨[], .vertex t s hst.symm hm', []⟩] - word []) := by
  refine IsDefiningRelation.multiColour {s, t} (.inl (Finset.card_pair hst)) ?_
    (fun u _ => root_ne_zero₀ u) (by simp) (by simp) ?_ ?_
  · have := finite_group
    infer_instance
  · refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
      (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · simpa using (vertex_isGraph hst hm [] []).append (vertex_isGraph hst.symm hm' [] [])
    · simp [UsesColours, Layer.bottom, Layer.top, Generator.bottom, Generator.top, braidWord₀ hst,
        braidWord₀ hst.symm]
      tauto
    · simpa using IsGraph.nil (P := P₀) [s, t]
    · simp [UsesColours]
  · intro e f he hf
    rw [map_sub, matrixEntry_word, matrixEntry_word]
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, wordEntry, layer_vertex_entry,
      Layer.top, Generator.top,
      braidWord₀ hst, braidWord₀ hst.symm, List.nil_append, List.length_cons, List.length_nil,
      List.cons_append]
    have key : ∀ e ∈ bitLists 2, ∀ f ∈ bitLists 2, (∑ g ∈ bitLists 2, swapEntry 0 e g *
        ∑ g' ∈ bitLists 2, swapEntry 0 g g' * (if g' = f then 1 else 0)) =
        if e = f then 1 else 0 := by decide
    have h1 := congrArg (fun n : ℕ => (n : FractionRing (SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)))))
      (key e (mem_bitLists.2 he) f (mem_bitLists.2 hf))
    push_cast at h1
    rw [sub_eq_zero]
    exact h1

/-- A dot slides through the crossing of two commuting colours. -/
theorem dot_through_crossing {s t : Fin 3} (hst : s ≠ t) (hm : M₀ s t ≠ 0) :
    P₀.IsDefiningRelation cs₀ [s, t] [s] 1
      (word [⟨[], .vertex s t hst hm, []⟩, ⟨[], .endDot t, [s]⟩] -
        word [⟨[s], .endDot t, []⟩]) := by
  refine IsDefiningRelation.multiColour {s, t} (.inl (Finset.card_pair hst)) ?_
    (fun u _ => root_ne_zero₀ u) (by simp) (by simp) ?_ ?_
  · have := finite_group
    infer_instance
  · refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
      (Submodule.subset_span ⟨_, ⟨?_, ?_⟩, rfl⟩)
    · simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree, braidWord₀ hst, braidWord₀ hst.symm]
    · simp [UsesColours, Layer.bottom, Layer.top, Generator.bottom, Generator.top, braidWord₀ hst,
        braidWord₀ hst.symm]
      tauto
    · simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
        Generator.top, Generator.degree]
    · simp [UsesColours, Layer.bottom, Layer.top, Generator.bottom, Generator.top]
  · intro e f he hf
    rcases e with _ | ⟨a, _ | ⟨b, _ | ⟨b', e⟩⟩⟩ <;> simp at he
    rcases f with _ | ⟨c, _ | ⟨c', f⟩⟩ <;> simp at hf
    rw [map_sub, matrixEntry_word, matrixEntry_word]
    simp only [wordEntry, layer_vertex_entry, Layer.top, Layer.left_mk, Layer.gen_mk,
      Layer.right_mk, Generator.top, braidWord₀ hst.symm, List.nil_append, List.append_nil,
      List.length_cons, List.length_nil, sum_bitLists_succ]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_endDot]
    cases a <;> cases b <;> cases c <;>
      simp [swapEntry, Generator.entry, subexpression, fractionAction_one,
        -CoxeterMatrix.toCoxeterSystem_simple]

/-- One side of the relation of type `A₁ × A₁ × A₁`. -/
def leftPath : List P₀.Layer :=
  [⟨[], .vertex 0 1 (by decide) (by decide), [2]⟩, ⟨[1], .vertex 0 2 (by decide) (by decide), []⟩,
    ⟨[], .vertex 1 2 (by decide) (by decide), [0]⟩]

/-- The other side of the relation of type `A₁ × A₁ × A₁`. -/
def rightPath : List P₀.Layer :=
  [⟨[0], .vertex 1 2 (by decide) (by decide), []⟩, ⟨[], .vertex 0 2 (by decide) (by decide), [1]⟩,
    ⟨[2], .vertex 0 1 (by decide) (by decide), []⟩]

theorem leftPath_isGraph : IsGraph leftPath [0, 1, 2] [2, 1, 0] 0 := by
  simp [leftPath, isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, Generator.degree, braidWord₀]

theorem rightPath_isGraph : IsGraph rightPath [0, 1, 2] [2, 1, 0] 0 := by
  simp [rightPath, isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
    Generator.top, Generator.degree, braidWord₀]

theorem three_colour_zero :
    P₀.IsDefiningRelation cs₀ [0, 1, 2] [2, 1, 0] 0 (word leftPath - word rightPath) := by
  refine IsDefiningRelation.multiColour {0, 1, 2} (.inr rfl) ?_ (fun u _ => root_ne_zero₀ u)
    (by decide) (by decide) ?_ ?_
  · have := finite_group
    infer_instance
  · refine Submodule.sub_mem _ (Submodule.subset_span ⟨_, ⟨leftPath_isGraph, ?_⟩, rfl⟩)
      (Submodule.subset_span ⟨_, ⟨rightPath_isGraph, ?_⟩, rfl⟩) <;>
    intro a _ s _ <;> fin_cases s <;> decide
  · intro e f he hf
    rw [map_sub, matrixEntry_word, matrixEntry_word, sub_eq_zero]
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, leftPath, rightPath, wordEntry,
      layer_vertex_entry, Layer.top, Generator.top,
      List.length_append, List.length_cons, List.length_nil]
    simp only [braidWord₀ (s := (1 : Fin 3)) (t := 0) (by decide),
      braidWord₀ (s := (2 : Fin 3)) (t := 0) (by decide),
      braidWord₀ (s := (2 : Fin 3)) (t := 1) (by decide), List.length_cons, List.length_nil]
    have key : ∀ e ∈ bitLists 3, ∀ f ∈ bitLists 3,
        (∑ g ∈ bitLists 3, swapEntry 0 e g * ∑ g' ∈ bitLists 3, swapEntry 1 g g' *
          ∑ g'' ∈ bitLists 3, swapEntry 0 g' g'' * (if g'' = f then 1 else 0)) =
        ∑ g ∈ bitLists 3, swapEntry 1 e g * ∑ g' ∈ bitLists 3, swapEntry 0 g g' *
          ∑ g'' ∈ bitLists 3, swapEntry 1 g' g'' * (if g'' = f then 1 else 0) := by decide
    have h1 := congrArg (fun n : ℕ => (n : FractionRing (SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ)))))
      (key e (mem_bitLists.2 he) f (mem_bitLists.2 hf))
    push_cast at h1
    exact h1

end CoxeterMatrix.Realization

end
