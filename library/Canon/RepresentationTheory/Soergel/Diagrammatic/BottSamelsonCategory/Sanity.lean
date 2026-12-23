import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Relations.Sanity
import Canon.RepresentationTheory.Soergel.Diagrammatic.BottSamelsonCategory.Soundness
import Mathlib.LinearAlgebra.StdBasis

/-!
# Tests for the diagrammatic Bott–Samelson category

General tests: the objects and their tensor products, the iterates of the shift, the parity of
degrees, the relations seen in the category, and morphisms that the localization matrix shows to
be nonzero. The example is the realization of `A₁ × A₁ × A₁` on `ℚ³`.
-/

noncomputable section

open Module CategoryTheory MonoidalCategory
open CoxeterSystem (braidWord alternatingWord)

namespace CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

variable {B : Type*} [Finite B] {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [IsDomain k]
  [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h}
  {W : Type*} [Group W] {cs : CoxeterSystem M W} {hb : P.IsBalanced}
  {hd : P.IsDemazureSurjective}

/-! ### Objects, tensor product and shift -/

theorem eq_shift_bottSamelson (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    (gradingShift X.shift).functor.obj ((bottSamelson cs hb hd) X.word) = X := by
  show ((mk (X.word) (0 + X.shift)) : (DiagrammaticBottSamelsonCategory P cs hb hd)) = X
  rw [zero_add, mk_word_shift]

theorem bottSamelson_tensor (w v : List B) (m n : ℤ) :
    (shiftFunctor m).obj ((bottSamelson cs hb hd) w) ⊗ (shiftFunctor n).obj ((bottSamelson cs hb
        hd) v) =
      (shiftFunctor (m + n)).obj ((bottSamelson cs hb hd) (w ++ v)) := by
  show ((mk (w ++ v) ((0 + m) + (0 + n))) : (DiagrammaticBottSamelsonCategory P cs hb hd)) =
    (mk (w ++ v) (0 + (m + n)))
  rw [zero_add, zero_add, zero_add]

theorem tensorUnit_eq_bottSamelson : 𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd) =
    (bottSamelson cs hb hd) [] := rfl

theorem strict (X Y Z : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    (X ⊗ Y) ⊗ Z = X ⊗ (Y ⊗ Z) ∧ 𝟙_ (DiagrammaticBottSamelsonCategory P cs hb hd) ⊗ X = X ∧ X ⊗ 𝟙_
        (DiagrammaticBottSamelsonCategory P cs hb hd) = X :=
  ⟨congrArg₂ mk (List.append_assoc ..) (add_assoc ..),
    congrArg₂ mk (List.nil_append _) (zero_add _), congrArg₂ mk (List.append_nil _) (add_zero _)⟩

theorem associator_eq_eqToHom (X Y Z : (DiagrammaticBottSamelsonCategory P cs hb hd)) :
    (α_ X Y Z).hom = eqToHom (strict X Y Z).1 := rfl

theorem shift_obj_iterate (X : (DiagrammaticBottSamelsonCategory P cs hb hd)) (n : ℕ) :
    (gradingShift 1).functor.obj^[n] X = (gradingShift (n : ℤ)).functor.obj X ∧
      (gradingShift 1).inverse.obj^[n] X = (gradingShift (-n : ℤ)).functor.obj X := by
  induction n with
  | zero =>
    refine ⟨?_, ?_⟩ <;>
      exact congrArg₂ mk rfl (show X.shift = X.shift + _ by simp)
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih.1, ih.2]
    refine ⟨congrArg₂ mk rfl ?_, congrArg₂ mk rfl ?_⟩
    · show X.shift + n + 1 = X.shift + ((n + 1 : ℕ) : ℤ)
      push_cast; ring
    · show X.shift + -(n : ℤ) + -1 = X.shift + -((n + 1 : ℕ) : ℤ)
      push_cast; ring

/-! ### The localization matrix of a morphism -/

theorem matrixEntry_eq_of_homMk_eq {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} {c d :
    P.LayerAlgebra}
    {hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)}
    {hc' : d ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)}
    (hcd : homMk X Y c hc = homMk X Y d hc') {e f : List Bool} (he : e.length = X.word.length)
    (hf : f.length = Y.word.length) : matrixEntry cs e f c = matrixEntry cs e f d := by
  have h0 := matrixEntry_eq_zero_of_mem_relationCombinations hd
    (homMk_eq_homMk_iff.1 hcd) he hf
  rwa [map_sub, sub_eq_zero] at h0

theorem homMk_zero (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) : homMk X Y 0 (zero_mem _)
    = 0 := rfl

theorem homMk_ne_zero {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)} {c : P.LayerAlgebra}
    {hc : c ∈ P.graphCombinations X.word Y.word (Y.shift - X.shift)} {e f : List Bool}
    (he : e.length = X.word.length) (hf : f.length = Y.word.length)
    (h0 : matrixEntry cs e f c ≠ 0) : homMk X Y c hc ≠ 0 := fun h1 =>
  h0 ((matrixEntry_eq_of_homMk_eq (h1.trans (homMk_zero X Y).symm) he hf).trans (map_zero _))

/-! ### The generators as morphisms -/

variable (cs hb hd) in
/-- The box `f` of degree `i` as a morphism `B_∅ ⟶ B_∅(i)`. -/
def boxHom (i : ℤ) (f : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) : ((mk [] 0) :
    (DiagrammaticBottSamelsonCategory P cs hb hd)) ⟶ (mk [] i) :=
  homMk _ _ (Realization.word [⟨[], .box i f, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

variable (cs hb hd) in
/-- The start dot as a morphism `B_∅(n) ⟶ B_s(n + 1)`. -/
def startDotHom (s : B) (n : ℤ) :
    ((mk [] n) : (DiagrammaticBottSamelsonCategory P cs hb hd)) ⟶ (mk [s] (n + 1)) :=
  homMk _ _ (Realization.word [⟨[], .startDot s, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

variable (cs hb hd) in
/-- The end dot as a morphism `B_s(n) ⟶ B_∅(n + 1)`. -/
def endDotHom (s : B) (n : ℤ) :
    ((mk [s] n) : (DiagrammaticBottSamelsonCategory P cs hb hd)) ⟶ (mk [] (n + 1)) :=
  homMk _ _ (Realization.word [⟨[], .endDot s, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

variable (cs hb hd) in
/-- The merge vertex as a morphism `B_{ss}(n) ⟶ B_s(n - 1)`. -/
def mergeHom (s : B) (n : ℤ) : ((mk [s, s] n) : (DiagrammaticBottSamelsonCategory P cs hb hd)) ⟶
    (mk [s] (n - 1)) :=
  homMk _ _ (Realization.word [⟨[], .merge s, []⟩]) (Realization.word_mem (by
    simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
      Generator.top, Generator.degree]))

theorem boxHom_injective (i : ℤ) : Function.Injective (boxHom cs hb hd i) := fun f g hfg => by
  have h1 := matrixEntry_eq_of_homMk_eq hfg (e := []) (f := []) rfl rfl
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, matrixEntry_word, wordEntry, Layer.top,
    Generator.top, List.append_nil,
    List.length_nil, bitLists, Finset.sum_singleton, Layer.entry_box, List.take_nil,
    List.drop_nil, subexpression, fractionAction_one, RingHom.id_apply] at h1
  simp [Generator.entry] at h1
  exact h1

theorem startDotHom_ne_zero (s : B) (n : ℤ) : startDotHom cs hb hd s n ≠ 0 :=
  homMk_ne_zero (e := []) (f := [false]) rfl rfl (by
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, matrixEntry_word, wordEntry, Layer.top,
      Generator.top, List.append_nil,
      List.nil_append, List.length_cons, List.length_nil, sum_bitLists_succ]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_startDot]
    simp [Generator.entry, subexpression, fractionAction_one, fractionRoot_ne_zero hd s])

theorem endDotHom_ne_zero (s : B) (n : ℤ) : endDotHom cs hb hd s n ≠ 0 :=
  homMk_ne_zero (e := [false]) (f := []) rfl rfl (by
    simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, matrixEntry_word, wordEntry, Layer.top,
      Generator.top, List.append_nil,
      List.length_nil]
    simp only [bitLists, Finset.sum_singleton, Layer.entry_endDot]
    simp [Generator.entry, subexpression, fractionAction_one])

theorem barbell_eq_root (s : B) :
    startDotHom cs hb hd s 0 ≫ endDotHom cs hb hd s (0 + 1) =
      boxHom cs hb hd 2 ⟨_, P.root_mem_doubledIntGrading s⟩ := by
  refine homMk_eq_homMk_iff.2 ?_
  rw [← word_append]
  exact relation_mem_relationCombinations (IsDefiningRelation.barbell s)

theorem merge_unit (s : B) :
    startDotHom cs hb hd s 0 ▷ ((mk [s] 0) : (DiagrammaticBottSamelsonCategory P cs hb hd)) ≫
        mergeHom cs hb hd s ((0 + 1) + 0) =
      eqToHom (congrArg₂ mk (List.nil_append [s]) (by simp [])) := by
  simp only [startDotHom, mergeHom, homMk_whiskerRight, eqToHom_eq]
  refine homMk_eq_homMk_iff.2 ?_
  simp only [whisker_word, ← word_append]
  exact relation_mem_relationCombinations (IsDefiningRelation.unitLeft s)

/-! ### Degrees -/

omit [Finite B] [IsDomain k] [Module.Free k h] [Module.Finite k h] in
theorem doubledIntGrading_eq_zero {i : ℤ} (hi : ¬ Even i) (f : ((SymmetricAlgebra.doubledIntGrading
    k (Dual k h)) i)) : f = 0 := by
  have hbot : (SymmetricAlgebra.doubledIntGrading k (Dual k h) i) ≤ ⊥ :=
    iSup₂_le fun n hn => absurd ⟨(n : ℤ), by omega⟩ hi
  exact Subtype.ext ((Submodule.mem_bot k).1 (hbot f.2))

omit [Finite B] in
theorem word_mem_relations_or_even {ls : List P.Layer} {x y : List B} {n : ℤ}
    (hls : IsGraph ls x y n) :
    Realization.word ls ∈ P.relationCombinations cs x y n ∨
      Even (n + x.length + y.length : ℤ) := by
  induction hls using IsGraph.induction with
  | nil x => exact .inr ⟨x.length, by ring⟩
  | @cons a ls y n hls ih =>
    by_cases hev : Even (a.gen.degree + a.bottom.length + a.top.length : ℤ)
    · rcases ih with ih | ih
      · refine .inl ?_
        have := mul_mem_relationCombinations_left (word_mem (IsGraph.single a)) ih rfl
        rwa [← word_append] at this
      · refine .inr ?_
        obtain ⟨p, hp⟩ := hev
        obtain ⟨q, hq⟩ := ih
        exact ⟨p + q - a.top.length, by omega⟩
    · obtain ⟨l, g, r⟩ := a
      rcases g with s | s | s | s | ⟨s, t, hst, hm⟩ | ⟨i, f⟩
      case box =>
        simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top,
          Generator.bottom, Generator.top, Generator.degree]
          at hev
        have hi : ¬ Even i := fun ⟨p, hp⟩ =>
          hev ⟨p + (l ++ ([] ++ r)).length, by omega⟩
        refine .inl ?_
        have h1 := whisker_mem_relationCombinations l r (relation_mem_relationCombinations
          (IsDefiningRelation.boxSMul (cs := cs) (P := P) i 0 f))
        simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, zero_smul, sub_zero,
          ← doubledIntGrading_eq_zero hi f, whisker_word,
          List.map_cons, List.map_nil, Layer.whisker, List.append_nil, List.nil_append] at h1
        have := mul_mem_relationCombinations_right h1 (word_mem hls) rfl
        rw [← word_append] at this
        simpa [Layer.bottom, Layer.top, Generator.bottom, Generator.top, Generator.degree]
          using this
      case vertex =>
        refine absurd ⟨(l.length : ℤ) + r.length + M s t, ?_⟩ hev
        simp [Layer.bottom, Layer.top, Generator.bottom, Generator.top, Generator.degree,
          braidWord, M.symmetric t s]
        ring
      all_goals
        refine absurd ?_ hev
        simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, Layer.bottom, Layer.top,
          Generator.bottom, Generator.top, Generator.degree,
          List.length_append, List.length_cons, List.length_nil]
        exact ⟨(l.length : ℤ) + r.length + 1, by omega⟩

theorem hom_eq_zero_of_odd {X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)}
    (hodd : ¬ Even (Y.shift - X.shift + X.word.length + Y.word.length : ℤ)) (f : X ⟶ Y) :
    f = 0 := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  rw [← homMk_zero, homMk_eq_homMk_iff, sub_zero]
  induction hc using Submodule.span_induction with
  | zero => exact zero_mem _
  | add a b _ _ ha hb => exact add_mem ha hb
  | smul t a _ ha => exact Submodule.smul_mem _ t ha
  | mem a ha =>
    obtain ⟨ls, hls, rfl⟩ := ha
    exact (word_mem_relations_or_even hls).resolve_right hodd

theorem hom_unit_color_even_degree (s : B) (n : ℤ) (f : ((mk [] 0) :
    (DiagrammaticBottSamelsonCategory P cs hb hd)) ⟶ (mk [s] (2 * n))) :
    f = 0 :=
  hom_eq_zero_of_odd (by
    rintro ⟨p, hp⟩
    simp only [word_mk, shift_mk, List.length_nil, List.length_cons] at hp
    omega) f

/-! ### The actions of `R` -/

/-- In the module over `⨁ i, R_i` a homogeneous box acts on a morphism through `boxAction`. -/
theorem leftGmodule_smul_of (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) {i j : ℤ} (a :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (f : X ⟶ (shiftFunctor j).obj Y) :
    @DirectSum.Gmodule.smulAddMonoidHom ℤ ℤ (fun i : ℤ => (SymmetricAlgebra.doubledIntGrading k
        (Dual k h)) i)
        (fun n : ℤ => X ⟶ (shiftFunctor n).obj Y) _ _ _ _ _ _ _ (leftGmodule X Y)
        (DirectSum.of (fun i : ℤ => (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) i a)
        (DirectSum.of (fun n : ℤ => X ⟶ (shiftFunctor n).obj Y) j f) =
      DirectSum.of (fun n : ℤ => X ⟶ (shiftFunctor n).obj Y) (i +ᵥ j)
        ((leftGmodule X Y).smul a f) :=
  @DirectSum.Gmodule.smulAddMonoidHom_apply_of_of ℤ ℤ (fun i : ℤ =>
      (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)
    (fun n : ℤ => X ⟶ (shiftFunctor n).obj Y) _ _ _ _ _ _ _ (leftGmodule X Y) i j a f

theorem gmodule_smul (X Y : (DiagrammaticBottSamelsonCategory P cs hb hd)) {i j : ℤ} (a :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (f : X ⟶ (shiftFunctor j).obj Y) :
    (leftGmodule X Y).smul a f = boxAction X Y [] Y.word rfl a f ∧
      (rightGmodule X Y).smul a f = boxAction X Y Y.word [] (List.append_nil _) a f :=
  ⟨rfl, rfl⟩

/-- On the unit object the action on the left multiplies boxes. -/
theorem boxAction_unit {i j : ℤ} (a : ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)) (b :
    ((SymmetricAlgebra.doubledIntGrading k (Dual k h)) j)) :
    boxAction ((mk [] 0) : (DiagrammaticBottSamelsonCategory P cs hb hd)) (mk [] 0) [] [] (by simp) a
        (homMk ((mk [] 0) : (DiagrammaticBottSamelsonCategory P cs hb hd))
          ((shiftFunctor j).obj (mk [] 0)) (Realization.word [⟨[], .box j b, []⟩])
          (Realization.word_mem (by
          simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
            Generator.top, Generator.degree, shiftFunctor]))) =
      homMk ((mk [] 0) : (DiagrammaticBottSamelsonCategory P cs hb hd)) ((shiftFunctor (i + j)).obj
          (mk [] 0)) (Realization.word [⟨[], .box (j + i) ⟨(b : SymmetricAlgebra k (Dual k h)) *
          (a : SymmetricAlgebra k (Dual k h)), SetLike.mul_mem_graded b.2 a.2⟩, []⟩])
        (Realization.word_mem (by
          simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
            Generator.top, Generator.degree, shiftFunctor, add_comm])) := by
  erw [boxAction_homMk]
  refine homMk_eq_homMk_iff.2 ?_
  rw [← word_append]
  have h1 := neg_mem (relation_mem_relationCombinations
    (IsDefiningRelation.boxMul (cs := cs) (P := P) j i b a))
  rw [neg_sub] at h1
  simpa [shiftFunctor, add_comm] using h1

theorem forcing_hom (s : B) {i : ℤ} (a a' : (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)
    (g : (SymmetricAlgebra.doubledIntGrading k (Dual k h)) (i - 2))
    (ha : (a' : SymmetricAlgebra k (Dual k h)) = P.polyAction cs (cs.simple s) a)
    (hg : SymmetricAlgebra.ι k _ (P.root s) * (g : SymmetricAlgebra k (Dual k h)) =
      (a : SymmetricAlgebra k (Dual k h)) - a') :
    homMk ((mk [s] 0) : DiagrammaticBottSamelsonCategory P cs hb hd) (mk [s] i)
        (Realization.word [⟨[], .box i a, [s]⟩] - Realization.word [⟨[s], .box i a', []⟩])
        (Submodule.sub_mem _
          (by simpa using GraphSpace.boxWord_mem (P := P) a (List.nil_append [s]))
          (by simpa using GraphSpace.boxWord_mem (P := P) a' (List.append_nil [s]))) =
      homMk (mk [s] 0) (mk [s] i)
        (Realization.word [⟨[], .endDot s, []⟩, ⟨[], .box (i - 2) g, []⟩, ⟨[], .startDot s, []⟩])
        (Realization.word_mem (by
          simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
            Generator.top, Generator.degree])) := by
  refine homMk_eq_homMk_iff.2 ?_
  simpa using relation_mem_relationCombinations
    (IsDefiningRelation.forcing s i a a' g (hd.root_ne_zero s) ha hg)

/-! ### The bundled category -/

theorem data_bottSamelson_shift (w : List B) (n : ℤ) :
    (((diagrammaticHeckeCategory P cs hb hd).2.2.2.1 n).functor.obj
      ((diagrammaticHeckeCategory P cs hb hd).2.2.1 w)).shift = n :=
  zero_add n

theorem data_bottSamelson_word (w : List B) :
    ((diagrammaticHeckeCategory P cs hb hd).2.2.1 w).word = w :=
  rfl

theorem monoidalCategory_tensorObj (w v : List B) (a b : ℤ) :
    (monoidalCategory (P := P) (cs := cs) (hb := hb) (hd := hd)).tensorObj (mk w a) (mk v b) =
      mk (w ++ v) (a + b) :=
  rfl

/-- Composition stacks the second graph on the first: two dots make a barbell, the root. -/
theorem category_comp_barbell (s : B) :
    homMk (mk [] 0) (mk [s] 1) (Realization.word [⟨[], .startDot s, []⟩])
          (Realization.word_mem (by simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom,
            Layer.top, Generator.bottom, Generator.top, Generator.degree])) ≫
        homMk (mk [s] 1) (mk [] 2) (Realization.word [⟨[], .endDot s, []⟩])
          (Realization.word_mem (by simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom,
            Layer.top, Generator.bottom, Generator.top, Generator.degree])) =
      (homMk (mk [] 0) (mk [] 2)
        (Realization.word [⟨[], .box 2 ⟨_, P.root_mem_doubledIntGrading s⟩, []⟩])
          (Realization.word_mem (by simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom,
            Layer.top, Generator.bottom, Generator.top, Generator.degree])) :
        (mk [] 0 : DiagrammaticBottSamelsonCategory P cs hb hd) ⟶ mk [] 2) := by
  refine homMk_eq_homMk_iff.2 ?_
  rw [← word_append]
  exact relation_mem_relationCombinations (IsDefiningRelation.barbell s)

theorem category_id (X : DiagrammaticBottSamelsonCategory P cs hb hd) :
    (category (P := P) (cs := cs) (hb := hb) (hd := hd)).id X = 𝟙 X :=
  rfl

theorem boxBimodule_smul (X Y : DiagrammaticBottSamelsonCategory P cs hb hd) {i j : ℤ}
    (a : (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) (f : X ⟶ (shiftFunctor j).obj Y) :
    ((boxBimodule P cs hb hd).1 X Y).1.smul a f = boxAction X Y [] Y.word rfl a f ∧
      ((boxBimodule P cs hb hd).1 X Y).2.smul a f =
        boxAction X Y Y.word [] (List.append_nil _) a f :=
  ⟨rfl, rfl⟩

/-- In the bimodule the first action puts the box left of the strands of the target. -/
theorem boxBimodule_left_box (t : B) {i : ℤ}
    (a : (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i) :
    ((boxBimodule P cs hb hd).1 (mk [t] 0) (mk [t] 0)).1.smul a
        (homMk (mk [t] 0) ((shiftFunctor 0).obj (mk [t] 0)) 1
          (by simpa [shiftFunctor] using one_mem_graphCombinations (P := P) [t])) =
      homMk (mk [t] 0) ((shiftFunctor (i + 0)).obj (mk [t] 0))
        (Realization.word [⟨[], .box i a, [t]⟩])
        (Realization.word_mem (by
          simp [isGraph_cons_iff, isGraph_nil_iff, Layer.bottom, Layer.top, Generator.bottom,
            Generator.top, Generator.degree, shiftFunctor])) :=
  (boxBimodule_smul (mk [t] 0) (mk [t] 0) a _).1.trans
    ((boxAction_homMk ..).trans (homMk_congr (one_mul _)))

/-- **Sliding.** A polynomial invariant under `s` acts alike on the left and on the right of the
morphisms to `B_s(n)`: its box passes through the strand. -/
theorem boxBimodule_slide (X : DiagrammaticBottSamelsonCategory P cs hb hd) (s : B) (n : ℤ)
    {i j : ℤ} (a : (SymmetricAlgebra.doubledIntGrading k (Dual k h)) i)
    (ha : P.polyAction cs (cs.simple s) (a : SymmetricAlgebra k (Dual k h)) = a)
    (f : X ⟶ (shiftFunctor j).obj (mk [s] n)) :
    ((boxBimodule P cs hb hd).1 X (mk [s] n)).1.smul a f =
      ((boxBimodule P cs hb hd).1 X (mk [s] n)).2.smul a f := by
  obtain ⟨c, hc, rfl⟩ := exists_homMk f
  refine (boxAction_homMk ..).trans (Eq.trans ?_ (boxAction_homMk ..).symm)
  refine homMk_eq_homMk_iff.2 ?_
  have h1 := relation_mem_relationCombinations
    (IsDefiningRelation.forcing (cs := cs) s i a a 0 (hd.root_ne_zero s) ha.symm (by simp))
  have h2 := relation_mem_relationCombinations
    (IsDefiningRelation.boxSMul (cs := cs) (P := P) (i - 2) 0 0)
  rw [zero_smul, zero_smul, sub_zero] at h2
  have h3 := mul_mem_relationCombinations_left (word_mem (IsGraph.single (⟨[], .endDot s, []⟩ :
    P.Layer))) (mul_mem_relationCombinations_right h2 (word_mem (IsGraph.single (⟨[], .startDot s,
      []⟩ : P.Layer))) rfl) (p := i) (by simp [Generator.degree]; ring)
  rw [← word_append, ← word_append] at h3
  have h4 := mul_mem_relationCombinations_left hc (add_mem h1 h3) (p := n + (i + j) - X.shift)
    (by simp [shiftFunctor]; ring)
  simp only [List.cons_append, List.nil_append, sub_add_cancel, mul_sub] at h4
  exact h4

/-! ### The example `A₁ × A₁ × A₁` on `ℚ³` -/

/-- The `4`-valent vertex `B_{st} ⟶ B_{ts}` of the example. -/
def vertexHom (s t : Fin 3) (hst : s ≠ t) :
    ((mk [s, t] 0) : (DiagrammaticBottSamelsonCategory P₀ cs₀ hb₀ hd₀)) ⟶ (mk [t, s] 0) :=
  homMk _ _ (Realization.word [⟨[], .vertex s t hst (by simp [M₀_apply hst]), []⟩])
    (Realization.word_mem (by simpa using vertex_isGraph hst (by simp [M₀_apply hst]) [] []))

theorem vertexHom_ne_zero (s t : Fin 3) (hst : s ≠ t) : vertexHom s t hst ≠ 0 :=
  homMk_ne_zero (e := [false, true]) (f := [true, false]) rfl rfl (by
    simp only [matrixEntry_word, wordEntry, layer_vertex_entry]
    simp [Layer.top, Generator.top, braidWord₀ hst.symm, bitLists, swapEntry])

theorem vertexHom_comp_self (s t : Fin 3) (hst : s ≠ t) :
    vertexHom s t hst ≫ vertexHom t s hst.symm = 𝟙 _ := by
  have hm : M₀ s t ≠ 0 := by simp [M₀_apply hst]
  have hm' : M₀ t s ≠ 0 := by simp [M₀_apply hst.symm]
  rw [vertexHom, vertexHom, id_eq, homMk_comp]
  refine homMk_eq_homMk_iff.2 (relation_mem_relationCombinations ?_)
  rw [← word_append, ← word_nil]
  exact crossing_involution hst hm hm'

theorem three_colour_relation :
    homMk ((mk [0, 1, 2] 0) : (DiagrammaticBottSamelsonCategory P₀ cs₀ hb₀ hd₀)) (mk [2, 1, 0] 0)
        (Realization.word leftPath)
        (Realization.word_mem leftPath_isGraph) =
      homMk ((mk [0, 1, 2] 0) : (DiagrammaticBottSamelsonCategory P₀ cs₀ hb₀ hd₀)) (mk [2, 1, 0] 0)
          (Realization.word rightPath)
        (Realization.word_mem rightPath_isGraph) := by
  refine homMk_eq_homMk_iff.2 (relation_mem_relationCombinations ?_)
  exact three_colour_zero

/-- The action on the left differs from the action on the right. -/
theorem left_action_ne_right_action :
    boxAction ((mk [0] 0) : (DiagrammaticBottSamelsonCategory P₀ cs₀ hb₀ hd₀)) (mk [0] 0) [] [0]
        (by simp) ⟨_, P₀.root_mem_doubledIntGrading 0⟩
        (homMk _ ((shiftFunctor 0).obj (mk [0] 0)) 1
          (by simpa [shiftFunctor] using one_mem_graphCombinations (P := P₀) [0])) ≠
      boxAction ((mk [0] 0) : (DiagrammaticBottSamelsonCategory P₀ cs₀ hb₀ hd₀)) (mk [0] 0) [0] []
          (by simp) ⟨_, P₀.root_mem_doubledIntGrading 0⟩
        (homMk _ ((shiftFunctor 0).obj (mk [0] 0)) 1
          (by simpa [shiftFunctor] using one_mem_graphCombinations (P := P₀) [0])) := by
  erw [boxAction_homMk, boxAction_homMk]
  intro h0
  have h1 := matrixEntry_eq_of_homMk_eq h0 (e := [true]) (f := [true]) rfl rfl
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, one_mul, matrixEntry_word, wordEntry,
    Layer.top, Generator.top, List.nil_append,
    List.append_nil, List.length_cons, List.length_nil, sum_bitLists_succ] at h1
  simp only [bitLists, Finset.sum_singleton, Layer.entry_box] at h1
  simp [Generator.entry, subexpression, fractionAction_one,
    -CoxeterMatrix.toCoxeterSystem_simple] at h1
  rw [← fractionRoot, fractionAction_simple_root, eq_neg_iff_add_eq_zero, ← two_mul] at h1
  refine mul_ne_zero ?_ (fractionRoot_ne_zero hd₀ 0) h1
  rw [← map_ofNat (algebraMap ℚ (FractionRing (SymmetricAlgebra ℚ (Dual ℚ (Fin 3 → ℚ))))) 2]
  exact (map_ne_zero _).2 two_ne_zero

/-- In the bundled category a root acting on the left of `B_s` is itself at the second coordinate,
and acting on the right it is its image under the reflection, its negative. -/
theorem data_action_entries :
    ∀ c hc c' hc',
      ((diagrammaticHeckeCategory P₀ cs₀ hb₀ hd₀).2.2.2.2.1 (mk [0] 0) (mk [0] 0)).1.smul
          ⟨_, P₀.root_mem_doubledIntGrading 0⟩
          (homMk _ ((shiftFunctor 0).obj (mk [0] 0)) 1
            (by simpa [shiftFunctor] using one_mem_graphCombinations (P := P₀) [0])) =
        homMk _ ((shiftFunctor (2 + 0)).obj (mk [0] 0)) c hc →
      ((diagrammaticHeckeCategory P₀ cs₀ hb₀ hd₀).2.2.2.2.1 (mk [0] 0) (mk [0] 0)).2.smul
          ⟨_, P₀.root_mem_doubledIntGrading 0⟩
          (homMk _ ((shiftFunctor 0).obj (mk [0] 0)) 1
            (by simpa [shiftFunctor] using one_mem_graphCombinations (P := P₀) [0])) =
        homMk _ ((shiftFunctor (2 + 0)).obj (mk [0] 0)) c' hc' →
      matrixEntry cs₀ [true] [true] c = P₀.fractionRoot 0 ∧
        matrixEntry cs₀ [true] [true] c' = -P₀.fractionRoot 0 := by
  intro c hc c' hc' h₁ h₂
  replace h₁ : homMk _ _ _ _ = homMk _ _ c hc := (boxAction_homMk ..).symm.trans h₁
  replace h₂ : homMk _ _ _ _ = homMk _ _ c' hc' := (boxAction_homMk ..).symm.trans h₂
  rw [← matrixEntry_eq_of_homMk_eq h₁ (e := [true]) (f := [true]) rfl rfl,
    ← matrixEntry_eq_of_homMk_eq h₂ (e := [true]) (f := [true]) rfl rfl]
  simp only [Layer.left_mk, Layer.gen_mk, Layer.right_mk, one_mul, matrixEntry_word, wordEntry,
    Layer.top, Generator.top, List.nil_append,
    List.append_nil]
  simp only [Layer.entry_box]
  simp [Generator.entry, subexpression, fractionAction_one,
    -CoxeterMatrix.toCoxeterSystem_simple]
  rw [← fractionRoot]
  exact ⟨rfl, fractionAction_simple_root 0⟩

/-- `B_s` is not isomorphic to any shift of the unit object. -/
theorem not_iso_unit (n : ℤ) : IsEmpty (((mk [0] 0) : (DiagrammaticBottSamelsonCategory P₀ cs₀ hb₀
    hd₀)) ≅ (mk [] n)) := ⟨fun i => by
  obtain ⟨c, hc, hi⟩ := exists_homMk i.hom
  obtain ⟨d, hd', hj⟩ := exists_homMk i.inv
  have h0 := i.hom_inv_id
  rw [← hi, ← hj, homMk_comp, id_eq] at h0
  have hm : ∀ a b : Bool, matrixEntry cs₀ [a] [] c * matrixEntry cs₀ [] [b] d =
      if a = b then 1 else 0 := fun a b => by
    have h1 := matrixEntry_eq_of_homMk_eq h0 (e := [a]) (f := [b]) rfl rfl
    rw [matrixEntry_mul hc hd' rfl, ← word_nil, matrixEntry_word] at h1
    simpa [bitLists, wordEntry] using h1
  have h00 := hm false false
  have h11 := hm true true
  have h01 := hm false true
  simp only [Bool.false_eq_true, if_false, if_true] at h00 h11 h01
  rcases mul_eq_zero.1 h01 with h | h
  · simp [h] at h00
  · simp [h] at h11⟩

end CoxeterMatrix.Realization.DiagrammaticBottSamelsonCategory

end
