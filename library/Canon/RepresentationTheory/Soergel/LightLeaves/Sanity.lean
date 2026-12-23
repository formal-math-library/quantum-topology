import Canon.RepresentationTheory.Soergel.LightLeaves
import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.CategoryTheory.Linear.FunctorCategory
import Mathlib.CategoryTheory.Monoidal.End
import Mathlib.CategoryTheory.Monoidal.Subcategory
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis

open Module TensorProduct CategoryTheory MonoidalCategory

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel

variable {B : Type*} {M : CoxeterMatrix B} {k h : Type*} [CommRing k] [AddCommGroup h]
  [Module k h] [Module.Free k h] [Module.Finite k h] {P : M.Realization k h} {W : Type*}
  [Group W] {cs : CoxeterSystem M W} (D : P.DiagrammaticHeckeModel cs)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

/-- A light leaf of `(x, e)` lands in a reduced expression `w` for the element `x^e` expressed by
the subexpression (and `e` has the length of `x`).
Catalogue: rt-con-light-leaves-morphism. -/
theorem isLightLeaf_target {x : List B} {e : List Bool} {w : List B} {φ : D.word x ⟶ D.word w}
    {ψ : D.word w ⟶ D.word x} (hl : D.IsLightLeaf x e w φ ψ) :
    x.length = e.length ∧ cs.IsReduced w ∧
      cs.wordProd w = ((x.zip e).map fun p ↦ if p.2 then cs.simple p.1 else 1).prod := by
  induction hl with
  | nil =>
    simp only [List.length_nil, CoxeterSystem.IsReduced, CoxeterSystem.wordProd_nil,
      CoxeterSystem.length_one, List.zip_nil_right, List.map_nil, List.prod_nil, and_self]
  | upZero s _ _ ih =>
    obtain ⟨hl, hr, hp⟩ := ih
    exact ⟨by
      simp only [List.length_append, hl, List.length_cons, List.length_nil, zero_add], hr, by
      rw [List.zip_append hl]
      simp only [hp, List.zip_cons_cons, List.zip_nil_right, List.map_append, List.map_cons,
        Bool.false_eq_true, ↓reduceIte, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]⟩
  | @upOne s x e w φ ψ _ hs ih =>
    obtain ⟨hl, hr, hp⟩ := ih
    refine ⟨by
      simp only [List.length_append, hl, List.length_cons, List.length_nil, zero_add], ?_, by
      rw [List.zip_append hl]
      simp only [cs.wordProd_append, hp, CoxeterSystem.wordProd_singleton, List.zip_cons_cons,
        List.zip_nil_right, List.map_append, List.map_cons, ↓reduceIte, List.map_nil,
        List.prod_append, List.prod_cons, List.prod_nil, mul_one]⟩
    have h1 := cs.not_isRightDescent_iff.mp hs
    unfold CoxeterSystem.IsReduced at hr ⊢
    rw [cs.wordProd_append, cs.wordProd_singleton, h1, hr, List.length_append,
      List.length_singleton]
  | downZero s _ ih =>
    obtain ⟨hl, hr, hp⟩ := ih
    exact ⟨by
      simp only [List.length_append, hl, List.length_cons, List.length_nil, zero_add], hr, by
      rw [List.zip_append hl]
      simp only [hp, List.zip_cons_cons, List.zip_nil_right, List.map_append, List.map_cons,
        Bool.false_eq_true, ↓reduceIte, List.map_nil, List.prod_append, List.prod_cons,
        List.prod_nil, mul_one]⟩
  | @downOne s x e w φ ψ _ ih =>
    obtain ⟨hl, hr, hp⟩ := ih
    refine ⟨by
      simp only [List.length_append, hl, List.length_cons, List.length_nil, zero_add],
      by simpa only [List.take_left'] using hr.take w.length, ?_⟩
    rw [List.zip_append hl, List.map_append, List.prod_append, ← hp, cs.wordProd_append]
    simp only [CoxeterSystem.wordProd_singleton, List.zip_cons_cons, List.zip_nil_right,
      List.map_cons, ↓reduceIte, List.map_nil, List.prod_cons, List.prod_nil, mul_one, mul_assoc,
      CoxeterSystem.simple_mul_simple_self]
  | @braid m x e φ ψ _ ih =>
    obtain ⟨hl, hr, hp⟩ := ih
    have hprod : cs.wordProd m.tgt = cs.wordProd m.src := by
      rw [CoxeterMatrix.BraidMove.tgt, CoxeterMatrix.BraidMove.src, cs.wordProd_append,
        cs.wordProd_append, cs.wordProd_append, cs.wordProd_append,
        cs.wordProd_braidWord_eq m.t m.s]
    have hlen : m.tgt.length = m.src.length := by
      simp only [CoxeterMatrix.BraidMove.tgt, List.append_assoc, List.length_append,
        CoxeterSystem.length_alternatingWord, CoxeterMatrix.BraidMove.src, M.symmetric m.s m.t]
    refine ⟨hl, ?_, hprod.trans hp⟩
    unfold CoxeterSystem.IsReduced at hr ⊢
    rw [hprod, hr, hlen]

/-- `LL_{s,0} : B_s → B_∅` is the end dot (U0).
Catalogue: rt-con-light-leaves-morphism. -/
theorem isLightLeaf_endDot (s : B) :
    ∃ ψ, D.IsLightLeaf [s] [false] [] ((ρ_ _).hom ≫ D.gens.endDot s) ψ := by
  have hs : ¬cs.IsRightDescent (cs.wordProd []) s := by
    simpa only [CoxeterSystem.wordProd_nil] using cs.not_isRightDescent_one s
  obtain ⟨φ, ψ, hl, rfl⟩ : ∃ φ ψ, D.IsLightLeaf [s] [false] [] φ ψ ∧
      φ = (ρ_ _).hom ≫ D.gens.endDot s := ⟨_, _, (IsLightLeaf.nil (D := D)).upZero s hs, by
    erw [eqToHom_refl]
    dsimp only [onLeft, onRight, wordAppend, word, List.nil_append, Iso.symm_hom, Iso.symm_inv,
      List.map_cons, List.map_nil, List.foldr_cons, List.foldr_nil, eqToHom_refl]
    monoidal⟩
  exact ⟨ψ, hl⟩

/-- `LL_{ss,11} : B_{ss} → B_∅` is the cap (U1 then D1).
Catalogue: rt-con-light-leaves-morphism. -/
theorem isLightLeaf_cap (s : B) :
    ∃ ψ, D.IsLightLeaf [s, s] [true, true] []
      (D.gens.obj s ◁ (ρ_ _).hom ≫ D.gens.merge s ≫ D.gens.endDot s) ψ := by
  have hs : ¬cs.IsRightDescent (cs.wordProd []) s := by
    simpa only [CoxeterSystem.wordProd_nil] using cs.not_isRightDescent_one s
  have hid : ∀ x z : List B, D.onLeft z (𝟙 (D.word x)) = 𝟙 _ := fun x z ↦ by
    simp only [onLeft, id_whiskerRight, Category.id_comp, Iso.hom_inv_id]
  have hr : ∀ {y z : List B} (g : D.word y ⟶ D.word z), D.onRight [] g = g := by
    intro y z g
    change (λ_ (D.word y)).inv ≫ 𝟙_ D.C ◁ g ≫ (λ_ (D.word z)).hom = g
    simp only [id_whiskerLeft, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_hom_id_assoc]
  obtain ⟨φ, ψ, hl, rfl⟩ : ∃ φ ψ, D.IsLightLeaf [s, s] [true, true] [] φ ψ ∧
      φ = D.gens.obj s ◁ (ρ_ _).hom ≫ D.gens.merge s ≫ D.gens.endDot s :=
    ⟨_, _, ((IsLightLeaf.nil (D := D)).upOne s hs).downOne (w := []) s, by
      erw [eqToHom_refl, eqToHom_refl]
      simp only [hid, hr, Category.id_comp, Category.comp_id]
      rfl⟩
  exact ⟨ψ, hl⟩

/-- `id_{B_s}` is a double leaf `LL_{s,1,1}` for some choice (for `x = y = w`
and `e = f = (1, …, 1)` the double leaf is the identity).
Catalogue: rt-con-double-leaves-morphism. -/
theorem id_mem_doubleLeaves (s : B) : 𝟙 (D.word [s]) ∈ D.allDoubleLeaves [s] [s] := by
  have hs : ¬cs.IsRightDescent (cs.wordProd []) s := by
    simpa only [CoxeterSystem.wordProd_nil] using cs.not_isRightDescent_one s
  have hl := IsLightLeaf.upOne (D := D) s IsLightLeaf.nil hs
  exact ⟨[true], [true], [s], _, _, _, _, hl, hl, by
    dsimp only [onLeft, wordAppend, word, Iso.symm_hom, Iso.symm_inv, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    monoidal⟩

/-- The end dot `B_s → B_∅` is a double leaf through `w = 1` with `e = 0`, `f = ∅` (for some
choice).
Catalogue: rt-con-double-leaves-morphism. -/
theorem endDot_mem_doubleLeaves (s : B) :
    ((ρ_ _).hom ≫ D.gens.endDot s : D.word [s] ⟶ D.word []) ∈ D.allDoubleLeaves [s] [] := by
  obtain ⟨ψ, hl⟩ := D.isLightLeaf_endDot s
  exact ⟨[false], [], [], _, _, _, _, hl, IsLightLeaf.nil, by simp only [Category.comp_id]⟩

/-- The subexpression `e` of the one-letter word `s` expresses `s` if `e = 1`, else `1`. -/
private theorem subexpressionEndpoint_singleton (s : B) (e : Fin [s].length → Bool) :
    cs.subexpressionEndpoint [s] e = if e 0 then cs.simple s else 1 := by
  simp only [CoxeterSystem.subexpressionEndpoint, CoxeterSystem.bruhatStroll, List.length_cons,
    List.length_nil, Nat.reduceAdd, Fin.reduceLast, Fin.coe_ofNat_eq_mod, Nat.mod_succ, zero_add,
    List.ofFn_succ, Fin.isValue, Fin.cast_eq_self, List.get_eq_getElem, Fin.val_eq_zero,
    List.getElem_cons_zero, List.ofFn_zero, List.take_succ_cons, List.take_nil, List.prod_cons,
    List.prod_nil, mul_one]

/-- For every choice of light leaves, `LL_{s,s}` consists of the double leaf through `w = 1`
(`e = f = 0`) and the one through `w = s` (`e = f = 1`): the mixed pairs `(0, 1)`, `(1, 0)`
express different elements and give no double leaf.
Catalogue: rt-con-double-leaves-morphism. -/
theorem LightLeavesChoice.doubleLeaves_singleton (c : D.LightLeavesChoice) (s : B) :
    c.doubleLeaves [s] [s] =
      {c.doubleLeaf (x := [s]) (y := [s]) (fun _ ↦ false) (fun _ ↦ false) rfl,
        c.doubleLeaf (x := [s]) (y := [s]) (fun _ ↦ true) (fun _ ↦ true) rfl} := by
  have hfun : ∀ e : Fin [s].length → Bool, e = fun _ ↦ e 0 :=
    fun e ↦ funext fun i ↦ by
      obtain ⟨_ | n, hi⟩ := i
      · rfl
      · exact absurd hi (by simp only [List.length_cons, List.length_nil]; omega)
  have hs : cs.simple s ≠ 1 := fun h ↦ by
    have := congrArg cs.length h
    rw [cs.length_simple, cs.length_one] at this
    exact one_ne_zero this
  ext φ
  simp only [LightLeavesChoice.doubleLeaves, Set.mem_ofPred_eq, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨e, f, h, rfl⟩
    have h' := h
    rw [subexpressionEndpoint_singleton, subexpressionEndpoint_singleton] at h'
    cases he : e 0 <;> cases hf : f 0 <;> rw [he, hf] at h'
    · obtain rfl : e = fun _ ↦ false := (hfun e).trans (by rw [he])
      obtain rfl : f = fun _ ↦ false := (hfun f).trans (by rw [hf])
      exact Or.inl rfl
    · exact absurd h'.symm (by simpa only [↓reduceIte, Bool.false_eq_true, ne_eq] using hs)
    · exact absurd h' (by simpa only [↓reduceIte, Bool.false_eq_true, ne_eq] using hs)
    · obtain rfl : e = fun _ ↦ true := (hfun e).trans (by rw [he])
      obtain rfl : f = fun _ ↦ true := (hfun f).trans (by rw [hf])
      exact Or.inr rfl
  · rintro (rfl | rfl) <;> exact ⟨_, _, _, rfl⟩

/-- A light leaf transported along an equality `w = w'` of its target rex is a light leaf into `w'`.
Catalogue: rt-con-light-leaves-morphism. -/
theorem isLightLeaf_target_congr {x : List B} {e : List Bool} {w w' : List B}
    {φ : D.word x ⟶ D.word w} {ψ : D.word w ⟶ D.word x} (hw : w = w')
    (hl : D.IsLightLeaf x e w φ ψ) :
    D.IsLightLeaf x e w' (φ ≫ eqToHom (congrArg D.word hw))
      (eqToHom (congrArg D.word hw).symm ≫ ψ) := by
  subst hw
  simpa only [eqToHom_refl, Category.comp_id, Category.id_comp] using hl

/-- For every choice `c` of light leaves, the source's `LL_{x,y}` of `c` lies in the set of double
leaves with independently chosen light leaves.
Catalogue: rt-con-double-leaves-morphism. -/
theorem LightLeavesChoice.doubleLeaves_subset (c : D.LightLeavesChoice) (x y : List B) :
    c.doubleLeaves x y ⊆ D.allDoubleLeaves x y := by
  rintro φ ⟨e, f, h, rfl⟩
  have hw : (c.rex (cs.subexpressionEndpoint x e)).word =
      (c.rex (cs.subexpressionEndpoint y f)).word := by rw [h]
  exact ⟨List.ofFn e, List.ofFn f, _, _, _, _, _,
    D.isLightLeaf_target_congr hw (c.isLightLeaf x e), c.isLightLeaf y f,
    by simp only [LightLeavesChoice.doubleLeaf, Category.assoc]⟩

/-- Rotating the start dot `B_∅ → B_s` by 180° gives the end dot `B_s → B_∅`.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
theorem rotate_startDot (s : B) :
    D.rotate (x := []) (y := [s]) (D.gens.startDot s ≫ (ρ_ _).inv) =
      (ρ_ _).hom ≫ D.gens.endDot s := by
  have key : D.rotate (x := []) (y := [s]) (D.gens.startDot s ≫ (ρ_ _).inv) = (ρ_ _).hom ≫
      ((λ_ _).inv ≫ D.gens.startDot s ▷ D.gens.obj s ≫ D.gens.merge s) ≫ D.gens.endDot s := by
    simp only [rotate]
    erw [eqToHom_refl]
    dsimp only [evAux, coevAux, word, List.reverse, List.reverseAux, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    monoidal
  rw [key, D.unit, Category.id_comp]

/-- Rotating the end dot `B_s → B_∅` by 180° gives the start dot `B_∅ → B_s`.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
theorem rotate_endDot (s : B) :
    D.rotate (x := [s]) (y := []) ((ρ_ _).hom ≫ D.gens.endDot s) =
      D.gens.startDot s ≫ (ρ_ _).inv := by
  have key : D.rotate (x := [s]) (y := []) ((ρ_ _).hom ≫ D.gens.endDot s) = D.gens.startDot s ≫
      (D.gens.split s ≫ D.gens.obj s ◁ D.gens.endDot s ≫ (ρ_ _).hom) ≫ (ρ_ _).inv := by
    simp only [rotate]
    erw [eqToHom_refl]
    dsimp only [evAux, coevAux, word, List.reverse, List.reverseAux, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    monoidal
  rw [key, D.counit', Category.id_comp]

/-- On `End(B_∅)` the rotation is the identity.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
theorem rotate_nil (f : D.word [] ⟶ D.word []) : D.rotate f = f := by
  simp only [rotate]
  erw [eqToHom_refl]
  dsimp only [evAux, coevAux, word, List.reverse, List.reverseAux, List.map_nil, List.foldr_nil]
  monoidal

/-- On one strand the rotation of `id_{B_s}` is `id_{B_s}`: the zig-zag of the cup `coevAux [s] ∅`
and the cap `evAux [s] ∅` in the library's handedness (Frobenius law, unit, counit).
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
theorem rotate_id_singleton (s : B) : D.rotate (𝟙 (D.word [s])) = 𝟙 _ := by
  have key : D.rotate (𝟙 (D.word [s])) = (ρ_ _).hom ≫ ((λ_ _).inv ≫
      (D.gens.startDot s ≫ D.gens.split s) ▷ D.gens.obj s ≫ (α_ _ _ _).hom ≫
      D.gens.obj s ◁ (D.gens.merge s ≫ D.gens.endDot s) ≫ (ρ_ _).hom) ≫ (ρ_ _).inv := by
    simp only [rotate]
    erw [eqToHom_refl]
    dsimp only [evAux, coevAux, word, List.reverse, List.reverseAux, List.map_cons,
      List.map_nil, List.foldr_cons, List.foldr_nil]
    monoidal
  have hz : (λ_ _).inv ≫ (D.gens.startDot s ≫ D.gens.split s) ▷ D.gens.obj s ≫
      (α_ _ _ _).hom ≫ D.gens.obj s ◁ (D.gens.merge s ≫ D.gens.endDot s) ≫ (ρ_ _).hom =
        𝟙 (D.gens.obj s) := by
    simp only [comp_whiskerRight, MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← reassoc_of% (D.frobenius s), reassoc_of% (D.unit s), D.counit']
  rw [key, hz, Category.id_comp, Iso.hom_inv_id]
  rfl

variable {D} (DQ : P.LocalizedDiagrammaticCategory cs)
  (L : GeneratorFunctor D.gens DQ.gens id (AlgHom.id k (SymmetricAlgebra k (Dual k h))))

/-- Into `B_∅` a lower term is a map killed by the localization: nothing lies below the unit.
Catalogue: rt-def-lower-terms. -/
theorem isLowerTerm_nil_iff {x : List B} (φ : D.word x ⟶ D.word []) :
    IsLowerTerm DQ L φ ↔ L.functor.map φ = 0 := by
  simp only [IsLowerTerm, localizeHom, LocalizedDiagrammaticCategory.idemWord, Category.comp_id,
    Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]

/-- A map into `B_s` whose localization factors through the summand `Q ⊂ B_s` (the idempotent of
`e = 0`) is a lower term, when `α_s` is invertible in `Q`.
Catalogue: rt-def-lower-terms. -/
theorem isLowerTerm_of_factors (s : B)
    (hα : IsUnit (algebraMap 𝓡 (FractionRing 𝓡) (SymmetricAlgebra.ι k _ (P.root s))))
    {x : List B} (φ : D.word x ⟶ D.word [s]) (g : DQ.word x ⟶ DQ.word [s])
    (hφ : localizeHom DQ L φ = g ≫ DQ.idemWord [s] (fun _ ↦ false)) : IsLowerTerm DQ L φ := by
  have hE : DQ.gens.startDot s ≫ DQ.gens.endDot s ≫ (DQ.boxQ (Ring.inverse (algebraMap 𝓡
      (FractionRing 𝓡) (SymmetricAlgebra.ι k _ (P.root s)))) : 𝟙_ DQ.C ⟶ 𝟙_ DQ.C) ≫
      DQ.gens.startDot s = DQ.gens.startDot s := by
    rw [← Category.assoc, DQ.barbell, ← DQ.boxQ_algebraMap, ← Category.assoc, ← End.mul_def,
      ← map_mul, Ring.inverse_mul_cancel _ hα, map_one, End.one_def, Category.id_comp]
  have h2 : DQ.idem s false ≫ DQ.idem s true = 0 := by
    simp only [LocalizedDiagrammaticCategory.idem, cond_false, cond_true, Preadditive.comp_sub,
      Category.comp_id, Category.assoc, hE, sub_self]
  have h3 : (DQ.idem s false ⊗ₘ 𝟙 (𝟙_ DQ.C)) ≫ (DQ.idem s true ⊗ₘ 𝟙 (𝟙_ DQ.C)) = 0 := by
    simp only [tensorHom_id]
    rw [← comp_whiskerRight, h2]
    simp only [whiskerRight_id, Limits.zero_comp, Limits.comp_zero]
  rw [IsLowerTerm, hφ, Category.assoc]
  exact (congrArg (g ≫ ·) h3).trans Limits.comp_zero

/-- Every map out of `B_∅` is Bruhat upper-triangular with respect to `w = 1` (the only
subexpression of `∅` expresses `1 ≤ 1`).
Catalogue: rt-def-bruhat-upper-triangularity. -/
theorem isBruhatUpperTriangular_nil {y : List B} (φ : D.word [] ⟶ D.word y) :
    IsBruhatUpperTriangular DQ L 1 φ := by
  intro f f' _
  have hf : cs.subexpressionEndpoint [] f = 1 := rfl
  rw [hf]
  exact Relation.ReflTransGen.refl

/-- `id_{B_s}` is Bruhat upper-triangular with respect to `w = s`: both `1` and `s` lie below `s`.
Catalogue: rt-def-bruhat-upper-triangularity. -/
theorem isBruhatUpperTriangular_id (s : B) :
    IsBruhatUpperTriangular DQ L (cs.simple s) (𝟙 (D.word [s])) := by
  intro f f' _
  rw [subexpressionEndpoint_singleton]
  split
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single
      ⟨cs.simple s, cs.isReflection_simple s, (one_mul _).symm, by
        simp only [CoxeterSystem.length_one, cs.length_simple, Order.lt_one_iff]⟩

/-- The length does not decrease along the Bruhat order. -/
private theorem length_le_of_bruhatLE {u w : W} (h : cs.BruhatLE u w) :
    cs.length u ≤ cs.length w := by
  unfold CoxeterSystem.BruhatLE at h
  induction h with
  | refl => exact le_rfl
  | tail _ hbc ih => obtain ⟨_, _, _, hlt⟩ := hbc; exact ih.trans hlt.le

/-- `s ≰ 1` in the Bruhat order. -/
private theorem not_bruhatLE_simple_one (s : B) : ¬ cs.BruhatLE (cs.simple s) 1 := fun h ↦ by
  have hle := length_le_of_bruhatLE h
  rw [cs.length_simple, cs.length_one] at hle
  exact Nat.not_succ_le_zero 0 hle

/-- Negative case: `id_{B_s}` is not Bruhat upper-triangular with respect to `w = 1` unless the
`Q_s`-idempotent vanishes, because its `(1, 1)` entry is that idempotent and `s ≰ 1`.
Catalogue: rt-def-bruhat-upper-triangularity. -/
theorem not_isBruhatUpperTriangular_id (s : B) (hs : DQ.idem s true ≠ 0) :
    ¬ IsBruhatUpperTriangular DQ L 1 (𝟙 (D.word [s])) := by
  intro H
  have hloc : localizeHom DQ L (𝟙 (D.word [s])) = 𝟙 _ := by
    rw [localizeHom]
    erw [CategoryTheory.Functor.map_id, Category.id_comp, Iso.inv_hom_id]
  have hz : ∀ b : Bool,
      DQ.idemWord [s] (fun _ ↦ true) ≫ DQ.idemWord [s] (fun _ ↦ b) = 0 := fun b ↦ by
    by_contra hne
    apply not_bruhatLE_simple_one (cs := cs) s
    have := H (fun _ ↦ true) (fun _ ↦ b) (by
      simpa only [LocalizedDiagrammaticCategory.localizationMatrix, Matrix.of_apply, hloc,
        Category.id_comp, ne_eq] using hne)
    rwa [subexpressionEndpoint_singleton] at this
  have hsum : DQ.idem s false + DQ.idem s true = 𝟙 _ := by
    simp only [LocalizedDiagrammaticCategory.idem, cond_false, cond_true, add_sub_cancel]
  have hz' : ∀ b : Bool,
      (DQ.idem s true ⊗ₘ 𝟙 (DQ.word [])) ≫ (DQ.idem s b ⊗ₘ 𝟙 (DQ.word [])) = 0 := hz
  have h1 : DQ.idem s true ⊗ₘ 𝟙 (DQ.word []) = 0 := by
    have e : DQ.idem s true ⊗ₘ 𝟙 (DQ.word []) = (DQ.idem s true ⊗ₘ 𝟙 (DQ.word [])) ≫
        ((DQ.idem s false + DQ.idem s true) ⊗ₘ 𝟙 (DQ.word [])) := by
      rw [hsum, id_tensorHom_id, Category.comp_id]
    rw [e, MonoidalPreadditive.add_tensor, Preadditive.comp_add, hz' false, hz' true, add_zero]
  have h1' : DQ.idem s true ▷ 𝟙_ DQ.C = 0 := by
    erw [← tensorHom_id]
    exact h1
  apply hs
  calc DQ.idem s true = (ρ_ _).inv ≫ DQ.idem s true ▷ 𝟙_ DQ.C ≫ (ρ_ _).hom := by
        rw [rightUnitor_naturality, Iso.inv_hom_id_assoc]
    _ = 0 := by rw [h1', Limits.zero_comp, Limits.comp_zero]

/-- Positive case where an entry must vanish: the end dot `B_s → B_∅` is Bruhat upper-triangular
with respect to `w = 1` when `α_s` is invertible in `Q`; its `(1, ∅)` entry, the
`Q_s`-idempotent followed by the end dot, is zero (barbell).
Catalogue: rt-def-bruhat-upper-triangularity. -/
theorem isBruhatUpperTriangular_endDot (s : B)
    (hα : IsUnit (algebraMap 𝓡 (FractionRing 𝓡) (SymmetricAlgebra.ι k _ (P.root s)))) :
    IsBruhatUpperTriangular DQ L 1
      ((ρ_ _).hom ≫ D.gens.endDot s : D.word [s] ⟶ D.word []) := by
  intro f f' hne
  rw [subexpressionEndpoint_singleton]
  cases hf : f 0
  · exact Relation.ReflTransGen.refl
  · exfalso
    apply hne
    have hloc : localizeHom DQ L ((ρ_ _).hom ≫ D.gens.endDot s : D.word [s] ⟶ D.word []) =
        (ρ_ _).hom ≫ DQ.gens.endDot s := by
      have hinv : (localizedWordIso DQ L [s]).inv =
          ((L.objIso s).inv ⊗ₘ Functor.LaxMonoidal.ε L.functor) ≫
            Functor.LaxMonoidal.μ L.functor _ _ := by
        dsimp only [localizedWordIso, SoergelGenerators.mapWordIso]
        erw [Iso.trans_inv, eqToIso.inv, eqToHom_refl, Category.id_comp]
        rfl
      have hhom : (localizedWordIso DQ L []).hom = Functor.OplaxMonoidal.η L.functor := by
        dsimp only [localizedWordIso, SoergelGenerators.mapWordIso]
        erw [Iso.trans_hom, eqToIso.hom, eqToHom_refl, Category.comp_id]
        rfl
      rw [localizeHom, hinv, hhom]
      erw [CategoryTheory.Functor.map_comp, Category.assoc, Category.assoc,
        L.map_endDot, tensorHom_def, Category.assoc,
        ← Functor.LaxMonoidal.right_unitality_assoc, rightUnitor_naturality_assoc,
        Iso.inv_hom_id_assoc]
      rfl
    have hE : DQ.idem s true ≫ DQ.gens.endDot s = 0 := by
      simp only [LocalizedDiagrammaticCategory.idem, cond_true, Preadditive.sub_comp,
        Category.id_comp, Category.assoc]
      rw [DQ.barbell, ← DQ.boxQ_algebraMap, ← End.mul_def, ← map_mul,
        Ring.mul_inverse_cancel _ hα, map_one, End.one_def, Category.comp_id, sub_self]
    have hw : DQ.idemWord [s] f = DQ.idem s (f 0) ⊗ₘ 𝟙 (DQ.word []) := rfl
    have hw0 : DQ.idemWord [] f' = 𝟙 _ := rfl
    rw [hf] at hw
    simp only [LocalizedDiagrammaticCategory.localizationMatrix, Matrix.of_apply, hloc, hw, hw0]
    erw [Category.comp_id, tensorHom_id, rightUnitor_naturality_assoc, hE, Limits.comp_zero]
    rfl

variable (D) in
/-- `rotate` is Mathlib's left adjoint mate `ᘁf` (`CategoryTheory.leftAdjointMate`) for exact
pairings `(B_{ω(x)}, B_x)` and `(B_{ω(y)}, B_y)` whose coevaluation is the nested cups `coevAux`
and whose evaluation is the nested caps `evAux`.
Catalogue: rt-con-rotation-light-leaves-double-leaves-map-reversal-sequence. -/
theorem rotate_eq_leftAdjointMate {x y : List B} (f : D.word x ⟶ D.word y)
    [ExactPairing (D.word x.reverse) (D.word x)] [ExactPairing (D.word y.reverse) (D.word y)]
    (hx : η_ (D.word x.reverse) (D.word x) =
      D.coevAux x.reverse [] ≫ D.word x.reverse ◁ eqToHom (congrArg D.word x.reverse_reverse))
    (hy : ε_ (D.word y.reverse) (D.word y) = D.evAux y []) :
    D.rotate f = @leftAdjointMate _ _ _ _ _ ⟨D.word x.reverse⟩ ⟨D.word y.reverse⟩ f := by
  simp only [rotate, leftAdjointMate]
  erw [hx, hy]
  monoidal

end CoxeterMatrix.Realization.DiagrammaticHeckeModel

noncomputable section

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel.LightLeavesA1

universe u

section Std

open CoxeterMatrix

variable {B : Type u} {M : CoxeterMatrix B} {W : Type u} [Group W] (cs : CoxeterSystem M W)
  {k h : Type u} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h] [Module.Finite k h]
  (P : M.Realization k h)

local notation "𝓡" => SymmetricAlgebra k (Dual k h)

theorem polyAction_mul (w w' : W) :
    P.polyAction cs (w * w') = (P.polyAction cs w).comp (P.polyAction cs w') := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  show P.polyAction cs (w * w') (SymmetricAlgebra.ι k _ φ) =
    P.polyAction cs w (P.polyAction cs w' (SymmetricAlgebra.ι k _ φ))
  simp only [Realization.polyAction, SymmetricAlgebra.lift_ι_apply, LinearMap.comp_apply]
  congr 1
  refine LinearMap.ext fun v ↦ ?_
  simp only [mul_inv_rev, map_mul, LinearMap.dualMap_apply, End.mul_apply]

theorem polyAction_one : P.polyAction cs 1 = AlgHom.id k 𝓡 := by
  apply SymmetricAlgebra.algHom_ext
  refine LinearMap.ext fun φ ↦ ?_
  simp [Realization.polyAction, Module.End.one_eq_id, LinearMap.dualMap_id]

end Std

section A1

/-- The Coxeter system of `A₁`. -/
abbrev cs₁ : CoxeterSystem (CoxeterMatrix.A 1) (CoxeterMatrix.A 1).Group :=
  (CoxeterMatrix.A 1).toCoxeterSystem

theorem preReflection_mul_self {x : ℚ} {f : Dual ℚ ℚ} (hf : f x = 2) :
    preReflection x f * preReflection x f = 1 :=
  LinearMap.ext fun v ↦ involutive_preReflection hf v

/-- The realization `𝔥 = ℚ`, `α_s^∨ = 1`, `α_s = 2 · id` of `A₁`. -/
def realA1 : (CoxeterMatrix.A 1).Realization ℚ ℚ where
  coroot _ := 1
  root _ := 2 • LinearMap.id
  root_coroot _ := by norm_num
  isLiftable i i' := by
    rw [Subsingleton.elim i' i, (CoxeterMatrix.A 1).diagonal i, pow_one]
    exact preReflection_mul_self (by norm_num)
  twoColorQuantum_eq_zero s t hst := (hst (Subsingleton.elim s t)).elim

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)

theorem polyAction_simple_root (s : Fin 1) :
    realA1.polyAction cs₁ (cs₁.simple s) (SymmetricAlgebra.ι ℚ _ (realA1.root s)) =
      -SymmetricAlgebra.ι ℚ _ (realA1.root s) := by
  simp only [CoxeterMatrix.Realization.polyAction, SymmetricAlgebra.lift_ι_apply,
    LinearMap.comp_apply, CoxeterSystem.inv_simple, CoxeterMatrix.Realization.representation_simple]
  rw [← map_neg]
  congr 1
  ext
  rw [LinearMap.dualMap_apply, Module.preReflection_apply, map_sub, map_smul, realA1.root_coroot,
    smul_eq_mul, LinearMap.neg_apply]
  ring

end A1

section Localized

attribute [local instance] CategoryTheory.endofunctorMonoidalCategory

local notation "R₁" => SymmetricAlgebra ℚ (Dual ℚ ℚ)
local notation "Q₁" => FractionRing (SymmetricAlgebra ℚ (Dual ℚ ℚ))

/-- The simple reflection acting on `R`. -/
def ps : R₁ →ₐ[ℚ] R₁ := realA1.polyAction cs₁ (cs₁.simple 0)

theorem ps_ps (f : R₁) : ps (ps f) = f := by
  rw [ps, ← AlgHom.comp_apply, ← polyAction_mul, cs₁.simple_mul_simple_self,
    polyAction_one, AlgHom.id_apply]

theorem ps_injective : Function.Injective ps := fun a b hab ↦ by
  rw [← ps_ps a, hab, ps_ps]

/-- The simple reflection acting on `Q = Frac(R)`. -/
def σ : Q₁ →+* Q₁ := IsLocalization.map Q₁ ps.toRingHom
  (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ ps_injective)

theorem σ_alg (f : R₁) : σ (algebraMap R₁ Q₁ f) = algebraMap R₁ Q₁ (ps f) :=
  IsLocalization.map_eq _ _

theorem σ_σ (q : Q₁) : σ (σ q) = q := by
  have : σ.comp σ = RingHom.id Q₁ := IsLocalization.ringHom_ext (nonZeroDivisors R₁)
    (RingHom.ext fun f ↦ by simp [σ_alg, ps_ps])
  exact congrArg (fun φ : Q₁ →+* Q₁ ↦ φ q) this

theorem σ_rat (c : ℚ) : σ (algebraMap ℚ Q₁ c) = algebraMap ℚ Q₁ c := by
  rw [IsScalarTower.algebraMap_apply ℚ R₁ Q₁, σ_alg, AlgHom.commutes]

/-- The root `α_s ∈ Q`. -/
def αQ : Q₁ := algebraMap R₁ Q₁ (SymmetricAlgebra.ι ℚ _ (realA1.root 0))

theorem σ_αQ : σ αQ = -αQ := by
  rw [αQ, σ_alg, ps, polyAction_simple_root 0, map_neg]

theorem αQ_ne_zero : αQ ≠ 0 := by
  intro h
  have h1 : SymmetricAlgebra.ι ℚ _ (realA1.root 0) = 0 :=
    IsFractionRing.injective R₁ Q₁ (h.trans (map_zero _).symm)
  have h2 := congrArg (SymmetricAlgebra.lift (Module.Dual.eval ℚ ℚ 1)) h1
  simp [realA1] at h2

/-- `M ↦ M^s`: `M` with `Q` acting through `s`. -/
abbrev Tw : ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁ := ModuleCat.restrictScalars σ

/-- `B_s = - ⊗_Q (Q ⊕ Q_s)`: `M ↦ M ⊕ M^s`. -/
def Bf : ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁ where
  obj M := ModuleCat.of Q₁ (M × Tw.obj M)
  map f := ModuleCat.ofHom (f.hom.prodMap (Tw.map f).hom)
  map_id _ := rfl
  map_comp _ _ := rfl

variable {M N : ModuleCat.{0} Q₁}

/-- `M^s → M`, the identity of the underlying group. -/
def un (m : Tw.obj M) : M := m

/-- `M → M^s`, the identity of the underlying group. -/
def tw (m : M) : Tw.obj M := m

@[simp] theorem un_tw (m : M) : un (tw m) = m := rfl
@[simp] theorem tw_un (m : Tw.obj M) : tw (un m) = m := rfl
@[simp] theorem un_add (m m' : Tw.obj M) : un (m + m') = un m + un m' := rfl
@[simp] theorem un_sub (m m' : Tw.obj M) : un (m - m') = un m - un m' := rfl
@[simp] theorem un_neg (m : Tw.obj M) : un (-m) = -un m := rfl
@[simp] theorem un_zero : un (0 : Tw.obj M) = 0 := rfl
@[simp] theorem un_smul (q : Q₁) (m : Tw.obj M) : un (q • m) = σ q • un m := rfl
theorem ext_tw (m m' : Tw.obj M) (h : un m = un m') : m = m' := h

@[simp] theorem Bf_map_apply (f : M ⟶ N) (x : Bf.obj M) :
    (Bf.map f).hom x = (f.hom x.1, tw (f.hom (un x.2))) := rfl

instance : Bf.Additive where
  map_add := rfl

instance : Bf.Linear ℚ where
  map_smul f c := by
    ext x
    refine Prod.ext rfl (ext_tw _ _ ?_)
    change (c • f).hom (un x.2) = σ (algebraMap ℚ Q₁ c) • f.hom (un x.2)
    rw [σ_rat]
    rfl

variable (M)

/-- The start dot `m ↦ (α_s m, 0)`. -/
def dotS : M →ₗ[Q₁] Bf.obj M where
  toFun m := (αQ • m, 0)
  map_add' m m' := Prod.ext (smul_add _ _ _) (add_zero _).symm
  map_smul' q m := Prod.ext (smul_comm αQ q m) (smul_zero _).symm

/-- The end dot `(a, b) ↦ a`. -/
def dotE : Bf.obj M →ₗ[Q₁] M := LinearMap.fst Q₁ M (Tw.obj M)

/-- The merge `((a, b), (c, d)) ↦ (α_s⁻¹ (a - d), α_s⁻¹ (c - b))`. -/
def mergeL : Bf.obj (Bf.obj M) →ₗ[Q₁] Bf.obj M where
  toFun x := (αQ⁻¹ • (x.1.1 - un (un x.2).2), tw (αQ⁻¹ • ((un x.2).1 - un x.1.2)))
  map_add' x y := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • ((x.1.1 + y.1.1) - (un (un x.2).2 + un (un y.2).2)) =
        αQ⁻¹ • (x.1.1 - un (un x.2).2) + αQ⁻¹ • (y.1.1 - un (un y.2).2)
      rw [← smul_add]; congr 1; abel
    · change αQ⁻¹ • (((un x.2).1 + (un y.2).1) - (un x.1.2 + un y.1.2)) =
        αQ⁻¹ • ((un x.2).1 - un x.1.2) + αQ⁻¹ • ((un y.2).1 - un y.1.2)
      rw [← smul_add]; congr 1; abel
  map_smul' q x := by
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (q • x.1.1 - σ (σ q) • un (un x.2).2) = q • (αQ⁻¹ • (x.1.1 - un (un x.2).2))
      rw [σ_σ, ← smul_sub, smul_comm]
    · change αQ⁻¹ • (σ q • (un x.2).1 - σ q • un x.1.2) =
        σ q • (αQ⁻¹ • ((un x.2).1 - un x.1.2))
      rw [← smul_sub, smul_comm]

/-- The split `(u, v) ↦ ((u, v), (v, u))`. -/
def splitL : Bf.obj M →ₗ[Q₁] Bf.obj (Bf.obj M) where
  toFun x := ((x.1, x.2), tw (un x.2, tw x.1))
  map_add' x y := rfl
  map_smul' q x := by
    refine Prod.ext rfl (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    change q • x.1 = σ (σ q) • x.1
    rw [σ_σ]

variable {M}

@[simp] theorem dotS_apply (m : M) : dotS M m = (αQ • m, 0) := rfl
@[simp] theorem dotE_apply (x : Bf.obj M) : dotE M x = x.1 := rfl
@[simp] theorem mergeL_apply (x : Bf.obj (Bf.obj M)) : mergeL M x =
    (αQ⁻¹ • (x.1.1 - un (un x.2).2), tw (αQ⁻¹ • ((un x.2).1 - un x.1.2))) := rfl
@[simp] theorem splitL_apply (x : Bf.obj M) :
    splitL M x = ((x.1, x.2), tw (un x.2, tw x.1)) := rfl

/-- Bott–Samelson functors `B_x = B_{x₁} ⋙ ⋯ ⋙ B_{xₙ}`. -/
def word : List (Fin 1) → (ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁)
  | [] => 𝟭 _
  | _ :: x => Bf ⋙ word x

instance word_additive : ∀ x, (word x).Additive
  | [] => inferInstanceAs (𝟭 _).Additive
  | _ :: x => have := word_additive x; inferInstanceAs (Bf ⋙ word x).Additive

instance word_linear : ∀ x, (word x).Linear ℚ
  | [] => inferInstanceAs ((𝟭 _).Linear ℚ)
  | _ :: x => have := word_linear x; inferInstanceAs ((Bf ⋙ word x).Linear ℚ)

/-- Being a Bott–Samelson functor. -/
def Pw : ObjectProperty (ModuleCat.{0} Q₁ ⥤ ModuleCat.{0} Q₁) := fun F ↦ ∃ x, F = word x

theorem word_append (x y : List (Fin 1)) : word x ⋙ word y = word (x ++ y) := by
  induction x with
  | nil => rfl
  | cons s x ih => exact congrArg (Bf ⋙ ·) ih

instance : Pw.IsMonoidal where
  prop_unit := ⟨[], rfl⟩
  prop_tensor := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    exact ⟨x ++ y, word_append x y⟩

/-- `D_Q` for `A₁`: the Bott–Samelson functors on `Q`-modules and all natural transformations. -/
abbrev CQ : Type 1 := Pw.FullSubcategory

instance (Z : CQ) : Z.obj.Additive := by
  obtain ⟨F, x, rfl⟩ := Z
  exact word_additive x

instance (Z : CQ) : Z.obj.Linear ℚ := by
  obtain ⟨F, x, rfl⟩ := Z
  exact word_linear x

instance : MonoidalPreadditive CQ where
  whiskerLeft_zero := by intros; ext; rfl
  zero_whiskerRight {X Y Z} := by
    ext M : 3
    exact X.obj.map_zero _ _
  whiskerLeft_add _ _ := by ext; rfl
  add_whiskerRight {X Y Z} f g := by
    ext M : 3
    exact X.obj.map_add

instance : MonoidalLinear ℚ CQ where
  whiskerLeft_smul _ _ _ _ _ := by ext; rfl
  smul_whiskerRight c {Y Z} f X := by
    ext M : 3
    exact X.obj.map_smul _ _

/-- The start dot `𝟙 → B_s`. -/
def startDotT : 𝟭 (ModuleCat.{0} Q₁) ⟶ Bf where
  app M := ModuleCat.ofHom (dotS M)
  naturality _ _ f := by
    ext x
    exact Prod.ext (map_smul f.hom αQ x).symm (map_zero f.hom).symm

/-- The end dot `B_s → 𝟙`. -/
def endDotT : Bf ⟶ 𝟭 (ModuleCat.{0} Q₁) where
  app M := ModuleCat.ofHom (dotE M)

/-- The merge `B_s B_s → B_s`. -/
def mergeT : Bf ⋙ Bf ⟶ Bf where
  app M := ModuleCat.ofHom (mergeL M)
  naturality _ _ f := by
    ext x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (f.hom x.1.1 - f.hom (un (un x.2).2)) = f.hom (αQ⁻¹ • (x.1.1 - un (un x.2).2))
      rw [map_smul, map_sub]
    · change αQ⁻¹ • (f.hom (un x.2).1 - f.hom (un x.1.2)) =
        f.hom (αQ⁻¹ • ((un x.2).1 - un x.1.2))
      rw [map_smul, map_sub]

/-- The split `B_s → B_s B_s`. -/
def splitT : Bf ⟶ Bf ⋙ Bf where
  app M := ModuleCat.ofHom (splitL M)

/-- Multiplication by `q` on every `Q`-module. -/
def boxNat (q : Q₁) : 𝟭 (ModuleCat.{0} Q₁) ⟶ 𝟭 _ where
  app M := ModuleCat.ofHom (q • LinearMap.id)
  naturality _ _ f := by
    ext x
    exact (map_smul f.hom q x).symm

theorem end_ext {φ ψ : End (𝟙_ CQ)}
    (h : ∀ M x, ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app M).hom x = ((ψ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app M).hom x) :
    φ = ψ :=
  ObjectProperty.hom_ext _ (NatTrans.ext (funext fun M ↦ ModuleCat.hom_ext (LinearMap.ext (h M))))

/-- `Q`-boxes: `q ↦ (q · -)`. -/
def boxQ1 : Q₁ →ₐ[ℚ] End (𝟙_ CQ) where
  toFun q := ObjectProperty.homMk (boxNat q)
  map_one' := end_ext fun _ _ ↦ one_smul _ _
  map_mul' q q' := end_ext fun _ x ↦ mul_smul q q' x
  map_zero' := end_ext fun _ _ ↦ zero_smul _ _
  map_add' q q' := end_ext fun _ x ↦ add_smul q q' x
  commutes' _ := end_ext fun _ _ ↦ rfl

/-- `B_s` in `D_Q`. -/
def objB : CQ := ⟨Bf, [0], (Functor.comp_id Bf).symm⟩

/-- The Elias–Williamson generators of `D_Q` for `A₁`. -/
def gensQ : realA1.SoergelGenerators CQ where
  obj _ := objB
  box := boxQ1.comp (IsScalarTower.toAlgHom ℚ R₁ Q₁)
  startDot _ := ObjectProperty.homMk startDotT
  endDot _ := ObjectProperty.homMk endDotT
  merge _ := ObjectProperty.homMk mergeT
  split _ := ObjectProperty.homMk splitT
  vertex s t h := (h (Subsingleton.elim s t)).elim

theorem foldr_obj (x : List (Fin 1)) :
    ((x.map gensQ.obj).foldr (· ⊗ ·) (𝟙_ CQ)).obj = word x := by
  induction x with
  | nil => rfl
  | cons s x ih =>
    change Bf ⋙ _ = Bf ⋙ word x
    rw [ih]

theorem σ_αQ_inv : σ αQ⁻¹ = -αQ⁻¹ := by
  rw [map_inv₀, σ_αQ, inv_neg]

theorem assoc_aux (a d g f : M) :
    αQ⁻¹ • (αQ⁻¹ • (a - d) - αQ⁻¹ • (g - f)) = αQ⁻¹ • (αQ⁻¹ • (a - g) - σ αQ⁻¹ • (f - d)) := by
  rw [σ_αQ_inv, neg_smul, sub_neg_eq_add, ← smul_sub, ← smul_add]
  congr 2
  abel

theorem frob_aux (a b : M) : αQ⁻¹ • (a - b) = σ αQ⁻¹ • (b - a) := by
  rw [σ_αQ_inv, neg_smul, ← smul_neg, neg_sub]

theorem forcing_aux (f g : R₁)
    (hfg : SymmetricAlgebra.ι ℚ _ (realA1.root 0) * g = f - realA1.polyAction cs₁ (cs₁.simple 0) f)
    (m : M) : algebraMap R₁ Q₁ f • m = algebraMap R₁ Q₁ (realA1.polyAction cs₁ (cs₁.simple 0) f) •
      m + αQ • (algebraMap R₁ Q₁ g • m) := by
  rw [smul_smul, ← add_smul]
  congr 1
  rw [αQ, ← map_mul, hfg, ← map_add]
  congr 1
  ring

theorem forcing_aux' (f : R₁) (m : M) :
    algebraMap R₁ Q₁ f • m = σ (algebraMap R₁ Q₁ (ps f)) • m + 0 := by
  rw [add_zero, σ_alg, ps_ps]

/-- `D_Q` for `A₁` as a diagrammatic Hecke category (one-colour relations). -/
abbrev heckeQ : realA1.DiagrammaticHeckeModel cs₁ where
  C := CQ
  gens := gensQ
  root_surjective _ y := ⟨y / 2, by simp [realA1]; ring⟩
  multiColour J hJ := absurd hJ (by
    have := J.card_le_univ
    simp only [Fintype.card_fin] at this
    omega)
  obj_iso X := by
    obtain ⟨F, x, rfl⟩ := X
    exact ⟨x, ⟨Pw.isoMk (eqToIso (foldr_obj x).symm)⟩⟩
  box_injective f g hfg := by
    have := congrArg (fun φ : End (𝟙_ CQ) ↦
      ((φ : 𝟙_ CQ ⟶ 𝟙_ CQ).hom.app (ModuleCat.of Q₁ Q₁)).hom (1 : Q₁)) hfg
    exact IsFractionRing.injective R₁ Q₁ (by simpa [gensQ, boxQ1, boxNat] using this)
  unit _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (αQ • x.1 - 0) = x.1
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
    · change αQ⁻¹ • (αQ • un x.2 - 0) = un x.2
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
  unit' _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (αQ • x.1 - 0) = x.1
      rw [sub_zero, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
    · change αQ⁻¹ • (0 - σ αQ • un x.2) = un x.2
      rw [σ_αQ, zero_sub, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ αQ_ne_zero, one_smul]
  counit _ := by
    ext M x
    rfl
  counit' _ := by
    ext M x
    rfl
  assoc _ := by
    ext M y
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact assoc_aux y.1.1.1 (un (un y.1.2).2) (un (un y.2).2).1 (un (un y.2).1.2)
    · exact assoc_aux (un y.2).1.1 (un (un (un y.2).2).2) (un y.1.2).1 (un y.1.1.2)
  coassoc _ := by
    ext M x
    rfl
  frobenius _ := by
    ext M x
    refine Prod.ext (Prod.ext rfl (ext_tw _ _ ?_)) (ext_tw _ _ (Prod.ext rfl (ext_tw _ _ ?_)))
    · exact frob_aux (un x.2).1 (un x.1.2)
    · exact frob_aux x.1.1 (un (un x.2).2)
  needle _ := by
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · change αQ⁻¹ • (x.1 - x.1) = 0
      rw [sub_self, smul_zero]
    · change αQ⁻¹ • (un x.2 - un x.2) = 0
      rw [sub_self, smul_zero]
  barbell _ := by
    ext M x
    rfl
  forcing s f g hfg := by
    obtain rfl : s = 0 := Subsingleton.elim _ _
    ext M x
    refine Prod.ext ?_ (ext_tw _ _ ?_)
    · exact forcing_aux f g hfg x.1
    · exact forcing_aux' f (un x.2)

end Localized

section Choice

/-- `W(A₁) = {1, s}`. -/
theorem eq_one_or_eq_simple (w : (CoxeterMatrix.A 1).Group) : w = 1 ∨ w = cs₁.simple 0 := by
  obtain ⟨l, rfl⟩ := cs₁.wordProd_surjective w
  induction l with
  | nil => exact Or.inl cs₁.wordProd_nil
  | cons a l ih =>
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [cs₁.wordProd_cons]
    rcases ih with h | h <;> rw [h]
    · exact Or.inr (mul_one _)
    · exact Or.inl (cs₁.simple_mul_simple_self 0)

theorem simple_ne_one : cs₁.simple 0 ≠ 1 := fun h ↦ by
  have := congrArg cs₁.length h
  rw [cs₁.length_simple, cs₁.length_one] at this
  exact one_ne_zero this

open scoped Classical in
/-- The chosen rex of `w ∈ W(A₁)`: `∅` for `w = 1`, `s` for `w = s`. -/
def rexA1 (w : (CoxeterMatrix.A 1).Group) : cs₁.RexGraph w :=
  if hw : w = 1 then
    ⟨[], show cs₁.length (cs₁.wordProd []) = 0 by rw [cs₁.wordProd_nil, cs₁.length_one],
      by rw [hw, cs₁.wordProd_nil]⟩
  else
    ⟨[0], show cs₁.length (cs₁.wordProd [0]) = 1 by rw [cs₁.wordProd_singleton, cs₁.length_simple],
      by rw [cs₁.wordProd_singleton]; exact ((eq_one_or_eq_simple w).resolve_left hw).symm⟩

open scoped Classical in
theorem rexA1_word (w : (CoxeterMatrix.A 1).Group) :
    (rexA1 w).word = if w = 1 then [] else [0] := by
  unfold rexA1
  split_ifs <;> rfl

/-- The subexpression `e` of `x` expresses the product of the letters it keeps. -/
theorem subexpressionEndpoint_eq (x : List (Fin 1)) (e : Fin x.length → Bool) :
    cs₁.subexpressionEndpoint x e =
      ((x.zip (List.ofFn e)).map fun p ↦ if p.2 then cs₁.simple p.1 else 1).prod := by
  unfold CoxeterSystem.subexpressionEndpoint CoxeterSystem.bruhatStroll
  rw [Fin.val_last, List.take_of_length_le (by simp)]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp [List.getElem_zip, List.getElem_ofFn]

variable {k h : Type*} [CommRing k] [AddCommGroup h] [Module k h] [Module.Free k h]
  [Module.Finite k h] {P : (CoxeterMatrix.A 1).Realization k h}
  (D : P.DiagrammaticHeckeModel cs₁)

theorem exists_isLightLeaf_replicate (e : List Bool) : ∃ w : List (Fin 1), (w = [] ∨ w = [0]) ∧
    ∃ φ ψ, D.IsLightLeaf (List.replicate e.length 0) e w φ ψ := by
  induction e using List.reverseRecOn with
  | nil => exact ⟨[], Or.inl rfl, _, _, IsLightLeaf.nil⟩
  | append_singleton e b ih =>
    obtain ⟨w, hw, φ, ψ, hl⟩ := ih
    have hs : ¬cs₁.IsRightDescent (cs₁.wordProd []) 0 := by
      simpa only [CoxeterSystem.wordProd_nil] using cs₁.not_isRightDescent_one 0
    rw [List.length_append, List.length_singleton, List.replicate_succ']
    rcases hw with rfl | rfl <;> cases b
    · exact ⟨[], Or.inl rfl, _, _, hl.upZero 0 hs⟩
    · exact ⟨[0], Or.inr rfl, _, _, hl.upOne 0 hs⟩
    · exact ⟨[0], Or.inr rfl, _, _, IsLightLeaf.downZero (w := []) 0 hl⟩
    · exact ⟨[], Or.inl rfl, _, _, IsLightLeaf.downOne (w := []) 0 hl⟩

theorem exists_isLightLeaf (e : List Bool) (x : List (Fin 1)) (hx : x.length = e.length) :
    ∃ w : List (Fin 1), (w = [] ∨ w = [0]) ∧ ∃ φ ψ, D.IsLightLeaf x e w φ ψ := by
  obtain rfl : x = List.replicate e.length 0 :=
    List.eq_replicate_iff.mpr ⟨hx, fun _ _ ↦ Subsingleton.elim _ _⟩
  exact exists_isLightLeaf_replicate D e

/-- The light leaf of `(x, e)` lands in the chosen rex of `x^e`. -/
theorem exists_isLightLeaf_rex (x : List (Fin 1)) (e : Fin x.length → Bool) :
    ∃ φ ψ, D.IsLightLeaf x (List.ofFn e) (rexA1 (cs₁.subexpressionEndpoint x e)).word φ ψ := by
  obtain ⟨w, hw, φ, ψ, hl⟩ := exists_isLightLeaf D (List.ofFn e) x (List.length_ofFn).symm
  have hprod := (D.isLightLeaf_target hl).2.2
  rw [← subexpressionEndpoint_eq] at hprod
  have hw' : (rexA1 (cs₁.subexpressionEndpoint x e)).word = w := by
    rw [rexA1_word, ← hprod]
    rcases hw with rfl | rfl
    · rw [cs₁.wordProd_nil, if_pos rfl]
    · rw [cs₁.wordProd_singleton, if_neg simple_ne_one]
  rw [hw']
  exact ⟨φ, ψ, hl⟩

/-- The choice of light leaves of `A₁` in any `D`: rexes `∅` and `s`, and for each `(x, e)` its
light leaf (unique, as `A₁` has no braid moves). -/
def lightLeavesChoiceOf : D.LightLeavesChoice where
  rex := rexA1
  leaf x e := (exists_isLightLeaf_rex D x e).choose
  flip x e := (exists_isLightLeaf_rex D x e).choose_spec.choose
  isLightLeaf x e := (exists_isLightLeaf_rex D x e).choose_spec.choose_spec

end Choice

end CoxeterMatrix.Realization.DiagrammaticHeckeModel.LightLeavesA1

namespace CoxeterMatrix.Realization.DiagrammaticHeckeModel

open LightLeavesA1 in
/-- A choice of light leaves (Elias–Williamson, *Soergel calculus*, §1.5) for `A₁` over `ℚ` in
`D_Q` (`B_s : M ↦ M ⊕ M^s` on `Q`-modules, `Q = Frac(R)`, `α_s ≠ 0`): the rex `∅` of `1` and `s`
of `s`, and for each subexpression `e` of `x = s⋯s` the light leaf `LL_{x,e}` built by
U0/U1/D0/D1.
Catalogue: rt-con-double-leaves-morphism. -/
def lightLeavesChoiceA1_prepWitness : heckeQ.LightLeavesChoice := lightLeavesChoiceOf heckeQ

end CoxeterMatrix.Realization.DiagrammaticHeckeModel

end

