import Canon.AlgebraicTopology.Quasicategory.Operad.Bimodule


universe u

open CategoryTheory Limits MonoidalCategory MonoidalClosed CartesianMonoidalCategory Simplicial
  Opposite SSet

noncomputable section

namespace QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Bimodule

theorem assHom_ext_of_fibre {m n : ℕ} (f g : Ass.Hom m n) (h : f.fibre = g.fibre) : f = g := by
  refine Ass.Hom.ext (InducedCategory.hom_ext (Pointed.Hom.ext (funext fun o => ?_))) h
  cases o with
  | none => exact f.toFinPointed.hom.map_point.trans g.toFinPointed.hom.map_point.symm
  | some i =>
    cases hf : f.toFinPointed.hom.toFun (some i) with
    | some j =>
      have := (f.mem_fibre i j).2 hf
      rw [h] at this
      exact ((g.mem_fibre i j).1 this).symm
    | none =>
      cases hg : g.toFinPointed.hom.toFun (some i) with
      | none => rfl
      | some j =>
        have := (g.mem_fibre i j).2 hg
        rw [← h, f.mem_fibre, hf] at this
        exact absurd this (by simp)

namespace FoldMap

variable (x : LM)

theorem mem_aPoints {i : Fin x.n} : i ∈ x.aPoints ↔ x.col i = .a := by
  simp [LM.aPoints]

theorem foldCopy_eq_some_iff {i : Fin x.n} {c : Fin (x.n + x.aPoints.length)} :
    x.foldCopy i = some c ↔ x.col i = .a ∧ (c : ℕ) = x.n + x.aPoints.idxOf i := by
  unfold LM.foldCopy
  rw [← mem_aPoints, ← List.idxOf_lt_length_iff]
  split_ifs with h
  · simp only [Option.some.injEq, Fin.ext_iff]
    omega
  · simp only [false_iff, not_and]
    omega

theorem foldCopy_eq_none_iff {i : Fin x.n} : x.foldCopy i = none ↔ x.col i = .m := by
  have e : x.col i = .m ↔ ¬ x.col i = .a := by cases x.col i <;> simp
  rw [e, ← mem_aPoints, ← List.idxOf_lt_length_iff]
  unfold LM.foldCopy
  split_ifs with h <;> simp <;> omega

theorem le_of_foldCopy {i : Fin x.n} {c} (h : x.foldCopy i = some c) : x.n ≤ c := by
  rw [(foldCopy_eq_some_iff x).1 h |>.2]; omega

theorem foldCopy_inj {i i' : Fin x.n} {c} (h : x.foldCopy i = some c)
    (h' : x.foldCopy i' = some c) : i = i' := by
  obtain ⟨ha, hc⟩ := (foldCopy_eq_some_iff x).1 h
  obtain ⟨ha', hc'⟩ := (foldCopy_eq_some_iff x).1 h'
  have e : x.aPoints.idxOf i = x.aPoints.idxOf i' := by omega
  have := List.getElem?_idxOf ((mem_aPoints x).2 ha)
  rw [e, List.getElem?_idxOf ((mem_aPoints x).2 ha')] at this
  exact (Option.some_injective _ this).symm

theorem cases_ext (c : Fin (x.n + x.aPoints.length)) :
    (∃ p : Fin x.n, c = Fin.castAdd _ p) ∨ ∃ i, x.foldCopy i = some c := by
  by_cases h : (c : ℕ) < x.n
  · exact .inl ⟨⟨c, h⟩, rfl⟩
  · have ht : (c : ℕ) - x.n < x.aPoints.length := by omega
    refine .inr ⟨x.aPoints[(c : ℕ) - x.n], (foldCopy_eq_some_iff x).2 ⟨(mem_aPoints x).1
      (List.getElem_mem ht), ?_⟩⟩
    have hnd : x.aPoints.Nodup := (List.nodup_finRange _).filter _
    rw [hnd.idxOf_getElem]
    omega


variable {x} {y : LM} (α : x ⟶ y)

theorem foldBase_castAdd (p : Fin x.n) :
    LM.foldBase α (Fin.castAdd _ p) = (α.toAss.toFun p).map (Fin.castAdd _) := by
  unfold LM.foldBase
  rw [dif_pos (show ((Fin.castAdd _ p : Fin _) : ℕ) < x.n from p.isLt)]
  rfl

theorem foldBase_copy {i : Fin x.n} {c} (h : x.foldCopy i = some c) :
    LM.foldBase α c = (α.toAss.toFun i).bind fun j =>
      if y.col j = .m then some (Fin.castAdd _ j) else y.foldCopy j := by
  obtain ⟨ha, hc⟩ := (foldCopy_eq_some_iff x).1 h
  unfold LM.foldBase
  rw [dif_neg (by omega), show (c : ℕ) - x.n = x.aPoints.idxOf i by omega,
    List.getElem?_idxOf ((mem_aPoints x).2 ha), Option.bind_some]

theorem foldFibre_castAdd (j : Fin y.n) :
    LM.foldFibre α (Fin.castAdd _ j) = (α.toAss.fibre j).map (Fin.castAdd _) ++
      if y.col j = .m then (α.toAss.fibre j).reverse.filterMap x.foldCopy else [] := by
  unfold LM.foldFibre
  rw [dif_pos (show ((Fin.castAdd _ j : Fin _) : ℕ) < y.n from j.isLt)]
  rfl

theorem foldFibre_copy {j : Fin y.n} {c} (h : y.foldCopy j = some c) :
    LM.foldFibre α c = (α.toAss.fibre j).reverse.filterMap x.foldCopy := by
  obtain ⟨ha, hc⟩ := (foldCopy_eq_some_iff y).1 h
  unfold LM.foldFibre
  rw [dif_neg (by omega), show (c : ℕ) - y.n = y.aPoints.idxOf j by omega,
    List.getElem?_idxOf ((mem_aPoints y).2 ha), Option.map_some, Option.getD_some]

variable (x) in
theorem castAdd_not_mem_copies (p : Fin x.n) (l : List (Fin x.n)) :
    Fin.castAdd _ p ∉ l.filterMap x.foldCopy := by
  simp only [List.mem_filterMap, not_exists, not_and]
  intro i _ h
  have := le_of_foldCopy x h
  simp at this
  omega

theorem mem_copies {i : Fin x.n} {c} (h : x.foldCopy i = some c) (l : List (Fin x.n)) :
    c ∈ l.filterMap x.foldCopy ↔ i ∈ l := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨i', hi', h'⟩ => foldCopy_inj x h' h ▸ hi', fun hi => ⟨i, hi, h⟩⟩

theorem castAdd_ne_of_foldCopy {i : Fin x.n} {c} (h : x.foldCopy i = some c) (p : Fin x.n) :
    Fin.castAdd _ p ≠ c := by
  rintro rfl
  have := le_of_foldCopy x h
  simp at this
  omega

theorem nodup_copies (l : List (Fin x.n)) (hl : l.Nodup) : (l.filterMap x.foldCopy).Nodup :=
  hl.filterMap fun _ _ _ h h' => foldCopy_inj x h h'

theorem nodup_foldFibre (j : Fin (y.n + y.aPoints.length)) : (LM.foldFibre α j).Nodup := by
  rcases cases_ext y j with ⟨j, rfl⟩ | ⟨j₀, h⟩
  · rw [foldFibre_castAdd]
    refine List.nodup_append.2 ⟨(α.toAss.nodup j).map (Fin.castAdd_injective _ _), ?_, ?_⟩
    · split_ifs
      exacts [nodup_copies _ (List.nodup_reverse.2 (α.toAss.nodup j)), List.nodup_nil]
    · intro a ha b hb hab
      subst hab
      obtain ⟨p, -, rfl⟩ := List.mem_map.1 ha
      split_ifs at hb
      exacts [castAdd_not_mem_copies x p _ hb, List.not_mem_nil hb]
  · rw [foldFibre_copy α h]
    exact nodup_copies _ (List.nodup_reverse.2 (α.toAss.nodup j₀))

theorem mem_foldFibre (i : Fin (x.n + x.aPoints.length)) (j : Fin (y.n + y.aPoints.length)) :
    i ∈ LM.foldFibre α j ↔ LM.foldBase α i = some j := by
  have hf (p : Fin x.n) (j : Fin y.n) : p ∈ α.toAss.fibre j ↔ α.toAss.toFun p = some j :=
    α.toAss.mem_fibre p j
  rcases cases_ext x i with ⟨p, rfl⟩ | ⟨i₀, hi⟩ <;>
    rcases cases_ext y j with ⟨j, rfl⟩ | ⟨j₀, hj⟩
  · rw [foldFibre_castAdd, foldBase_castAdd, List.mem_append,
      List.mem_map_of_injective (Fin.castAdd_injective _ _), hf]
    have : Fin.castAdd _ p ∉
        (if y.col j = .m then (α.toAss.fibre j).reverse.filterMap x.foldCopy else []) := by
      split_ifs
      exacts [castAdd_not_mem_copies x p _, List.not_mem_nil]
    simp only [this, or_false, Option.map_eq_some_iff]
    exact ⟨fun h => ⟨j, h, rfl⟩, fun ⟨j', h, e⟩ => Fin.castAdd_injective _ _ e ▸ h⟩
  · rw [foldFibre_copy α hj, foldBase_castAdd]
    simp only [castAdd_not_mem_copies x p, false_iff, Option.map_eq_some_iff, not_exists,
      not_and]
    exact fun j' _ e => castAdd_ne_of_foldCopy hj j' e
  · have hn : i ∉ (α.toAss.fibre j).map (Fin.castAdd _) := fun h => by
      obtain ⟨p, -, e⟩ := List.mem_map.1 h
      exact castAdd_ne_of_foldCopy hi p e
    rw [foldFibre_castAdd, foldBase_copy α hi, List.mem_append, or_iff_right hn]
    cases hα : α.toAss.toFun i₀ with
    | none =>
      simp only [Option.bind_none, reduceCtorEq, iff_false]
      split_ifs
      · rw [mem_copies hi, List.mem_reverse, hf, hα]; simp
      · exact List.not_mem_nil
    | some j' =>
      simp only [Option.bind_some]
      by_cases hm : y.col j' = .m
      · rw [if_pos hm, Option.some_inj, (Fin.castAdd_injective _ _).eq_iff]
        split_ifs with hm'
        · rw [mem_copies hi, List.mem_reverse, hf, hα, Option.some_inj]
        · simp only [List.not_mem_nil, false_iff]
          rintro rfl; exact hm' hm
      · rw [if_neg hm]
        have : y.foldCopy j' ≠ some (Fin.castAdd _ j) := fun h =>
          castAdd_ne_of_foldCopy h j rfl
        simp only [this, iff_false]
        split_ifs with hm'
        · rw [mem_copies hi, List.mem_reverse, hf, hα, Option.some_inj]
          rintro rfl; exact hm hm'
        · exact List.not_mem_nil
  · rw [foldFibre_copy α hj, foldBase_copy α hi, mem_copies hi, List.mem_reverse, hf]
    cases hα : α.toAss.toFun i₀ with
    | none => simp
    | some j' =>
      simp only [Option.bind_some, Option.some_inj]
      by_cases hm : y.col j' = .m
      · rw [if_pos hm, Option.some_inj]
        have ha := ((foldCopy_eq_some_iff y).1 hj).1
        constructor
        · rintro rfl; rw [hm] at ha; cases ha
        · intro e; exact absurd e (castAdd_ne_of_foldCopy hj j')
      · rw [if_neg hm]
        exact ⟨fun e => e ▸ hj, fun h => foldCopy_inj y h hj⟩

def foldAss : Ass.Hom (x.n + x.aPoints.length) (y.n + y.aPoints.length) where
  toFinPointed := FinPointed.ofPartial (LM.foldBase α)
  fibre := LM.foldFibre α
  nodup := nodup_foldFibre α
  mem_fibre i j := mem_foldFibre α i j

variable (x) in
theorem foldFibre_id (j : Fin (x.n + x.aPoints.length)) : LM.foldFibre (𝟙 x) j = [j] := by
  rcases cases_ext x j with ⟨j, rfl⟩ | ⟨j₀, h⟩
  · rw [foldFibre_castAdd]
    change [Fin.castAdd _ j] ++ (if x.col j = .m then [j].reverse.filterMap x.foldCopy else []) = _
    split_ifs with hm
    · rw [List.reverse_singleton, List.filterMap_cons_none ((foldCopy_eq_none_iff x).2 hm)]
      rfl
    · rfl
  · rw [foldFibre_copy _ h]
    change [j₀].reverse.filterMap x.foldCopy = _
    rw [List.reverse_singleton, List.filterMap_cons_some h]
    rfl

theorem flatMap_copies {l : List (Fin y.n)} :
    (l.filterMap y.foldCopy).flatMap (LM.foldFibre α) = l.flatMap fun j =>
      if y.col j = .a then (α.toAss.fibre j).reverse.filterMap x.foldCopy else [] := by
  induction l with
  | nil => rfl
  | cons j l ih =>
    rw [List.flatMap_cons]
    cases h : y.foldCopy j with
    | none =>
      rw [List.filterMap_cons_none h, ih, if_neg (by rw [(foldCopy_eq_none_iff y).1 h]; simp),
        List.nil_append]
    | some c =>
      rw [List.filterMap_cons_some h, List.flatMap_cons, ih, foldFibre_copy α h,
        if_pos ((foldCopy_eq_some_iff y).1 h).1]

theorem foldFibre_comp {z : LM} (β : y ⟶ z) (k : Fin (z.n + z.aPoints.length)) :
    LM.foldFibre (α ≫ β) k = (LM.foldFibre β k).flatMap (LM.foldFibre α) := by
  rcases cases_ext z k with ⟨k, rfl⟩ | ⟨k₀, h⟩
  · rw [foldFibre_castAdd, foldFibre_castAdd, List.flatMap_append, List.flatMap_map]
    change List.map _ ((β.toAss.fibre k).flatMap α.toAss.fibre) ++
      (if z.col k = .m then ((β.toAss.fibre k).flatMap α.toAss.fibre).reverse.filterMap
        x.foldCopy else []) = _
    obtain ⟨r, hr⟩ := β.colouring k
    generalize β.toAss.fibre k = l at hr ⊢
    generalize z.col k = Z at hr ⊢
    by_cases hZ : Z = .m
    · subst hZ
      simp only [if_true] at hr ⊢
      rw [flatMap_copies]
      induction l generalizing r with
      | nil => simp at hr
      | cons j l ih =>
        rcases r with _ | r
        · simp only [List.map_cons, List.replicate_zero, List.nil_append, List.cons.injEq,
            List.map_eq_nil_iff] at hr
          obtain ⟨hm, rfl⟩ := hr
          simp [foldFibre_castAdd, hm]
        · simp only [List.map_cons, List.replicate_succ, List.cons_append, List.cons.injEq] at hr
          have hm : y.col j ≠ .m := by rw [hr.1]; simp
          rw [List.flatMap_cons, List.flatMap_cons, List.map_append, List.reverse_append,
            List.filterMap_append, foldFibre_castAdd, if_neg hm, List.reverse_cons,
            List.flatMap_append, List.flatMap_singleton, if_pos hr.1]
          simp only [List.append_nil]
          rw [List.append_assoc, ← List.append_assoc (List.map _ (List.flatMap _ l)), ih r hr.2]
          simp only [List.append_assoc]
    · rw [if_neg hZ, List.append_nil] at hr
      simp only [if_neg hZ, List.flatMap_nil, List.append_nil, List.map_flatMap]
      refine List.flatMap_congr fun j hj => ?_
      have hj' := List.mem_map_of_mem (f := y.col) hj
      rw [hr] at hj'
      rw [foldFibre_castAdd, if_neg (by rw [List.eq_of_mem_replicate hj']; simp), List.append_nil]
  · rw [foldFibre_copy _ h, foldFibre_copy _ h, flatMap_copies]
    change ((β.toAss.fibre k₀).flatMap α.toAss.fibre).reverse.filterMap x.foldCopy = _
    obtain ⟨r, hr⟩ := β.colouring k₀
    rw [if_neg (by rw [((foldCopy_eq_some_iff z).1 h).1]; simp), List.append_nil] at hr
    have ha : ∀ j ∈ (β.toAss.fibre k₀).reverse, y.col j = .a := fun j hj =>
      List.eq_of_mem_replicate (hr ▸ List.mem_map_of_mem (List.mem_reverse.1 hj))
    rw [List.reverse_flatMap, List.filterMap_flatMap]
    exact List.flatMap_congr fun j hj => by rw [if_pos (ha j hj)]; rfl

end FoldMap

def foldMap : LM.FoldMap where
  map α := FoldMap.foldAss α
  map_id x := assHom_ext_of_fibre _ _ (funext (FoldMap.foldFibre_id x))
  map_comp α β := assHom_ext_of_fibre _ _ (funext (FoldMap.foldFibre_comp α β))
  map_base _ _ := rfl
  map_fibre _ := rfl


namespace Diagonal

variable {C : SSet.{u}} (q : C ⟶ assNerve.{u})

def U (m : SimplexCategoryᵒᵖ) (z : (relativeFunctorSpace cutNerve q).obj m) :
    deltaOpNerve.{u} ⊗ SSet.stdSimplex.obj m.unop ⟶ C :=
  uncurry (yonedaEquiv.symm ((pullback.fst ((ihom deltaOpNerve.{u}).map q)
    (const (X := Δ[0]) (yonedaEquiv (curry (fst deltaOpNerve.{u} Δ[0] ≫ cutNerve))))).app m z))

theorem U_map {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') (z) :
    U q m' ((relativeFunctorSpace cutNerve q).map f z) =
      (deltaOpNerve.{u} ◁ SSet.stdSimplex.map f.unop) ≫ U q m z := by
  unfold U
  rw [← uncurry_natural_left, yonedaEquiv_symm_naturality_left, Quiver.Hom.op_unop,
    NatTrans.naturality_apply]

theorem U_comp (m : SimplexCategoryᵒᵖ) (z) : U q m z ≫ q = fst _ _ ≫ cutNerve := by
  unfold U
  rw [← uncurry_natural_right, yonedaEquiv_symm_comp, ← ConcreteCategory.comp_apply,
    ← NatTrans.comp_app, pullback.condition, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ← yonedaEquiv_symm_comp, comp_const,
    ← comp_const (const (yonedaEquiv (𝟙 Δ[0])) : SSet.stdSimplex.obj m.unop ⟶ Δ[0]),
    ← yonedaEquiv_symm_zero, Equiv.symm_apply_apply, uncurry_natural_left, uncurry_curry,
    whiskerLeft_fst_assoc]

open Classical in
def deltaMap : deltaOpNerve.{u} ⊗ (fibrationAInfinityAlgebras q : SSet.{u}) ⟶
    bimodule00 q where
  app m := ↾fun x => ⟨(x.1, fun k a y =>
    if deltaOpNerve.map a.op x.1 = (step0Incl ≫ stepTarget).app _ y then
      some ((U q m x.2.1).app (op k) (step0Source.app _ y, SSet.stdSimplex.objEquiv.symm a))
    else none), fun k a y => by
      dsimp only
      split_ifs with h
      · simpa only [Option.isSome_some, true_iff] using h
      · simpa only [Option.isSome_none, Bool.false_eq_true, false_iff] using h,
    fun k j b a y c h => by
      dsimp only at h ⊢
      split_ifs at h with hc
      cases h
      rw [if_pos (by rw [op_comp, Functor.map_comp_apply, hc, NatTrans.naturality_apply])]
      refine congrArg some (Eq.trans ?_ (NatTrans.naturality_apply (U q m x.2.1) b.op _))
      exact congrArg _ (Prod.ext (NatTrans.naturality_apply step0Source b.op y)
        (SSet.stdSimplex.map_objEquiv_symm a b.op).symm), fun k a y c h => by
      dsimp only at h
      split_ifs at h with hc
      cases h
      exact (congrArg (fun φ : deltaOpNerve.{u} ⊗ SSet.stdSimplex.obj m.unop ⟶ assNerve.{u} =>
        φ.app (op k)
        (step0Source.app _ y, SSet.stdSimplex.objEquiv.symm a)) (U_comp q m x.2.1)).trans rfl⟩
  naturality m m' f := by
    ext x
    refine Subtype.ext (Prod.ext rfl (funext fun k => funext fun a => funext fun y => ?_))
    change (if _ then _ else _) = if _ then _ else _
    rw [show (a ≫ f.unop).op = f ≫ a.op from rfl, Functor.map_comp_apply]
    split_ifs with h1 h2 h2
    · congr 1
      change (U q m' ((relativeFunctorSpace cutNerve q).map f x.2.1)).app _ _ = _
      rw [U_map]
      rfl
    · exact absurd h1 h2
    · exact absurd h2 h1
    · rfl

def diagonal : Bimodule00Diagonal q where
  map := deltaMap q
  map_base := rfl
  map_value _ _ _ _ _ := rfl

end Diagonal

structure MonoidOperad (M : Type) [Monoid M] : Type where
  n : ℕ
  X : Fin n → M

namespace MonoidOperad
variable {M : Type} [Monoid M]

theorem prod_flatMap {α : Type} (l : List α) (h : α → List M) :
    (l.flatMap h).prod = (l.map fun j => (h j).prod).prod := by
  induction l with
  | nil => rfl
  | cons j l ih => rw [List.flatMap_cons, List.prod_append, ih, List.map_cons, List.prod_cons]

instance : Category (MonoidOperad M) where
  Hom a b := {f : Ass.Hom a.n b.n // ∀ j, ((f.fibre j).map a.X).prod = b.X j}
  id a := ⟨𝟙 (show Assoc from a.n), fun _ => List.prod_singleton⟩
  comp {a b c} f g := ⟨@CategoryStruct.comp Assoc _ a.n b.n c.n f.1 g.1, fun k => by
    change (((g.1.fibre k).flatMap f.1.fibre).map a.X).prod = c.X k
    rw [List.map_flatMap, prod_flatMap, ← g.2 k]
    simp only [f.2]⟩
  id_comp f := Subtype.ext (Category.id_comp (obj := Assoc) f.1)
  comp_id f := Subtype.ext (Category.comp_id (obj := Assoc) f.1)
  assoc f g h := Subtype.ext (Category.assoc (obj := Assoc) f.1 g.1 h.1)

def toAss : MonoidOperad M ⥤ Assoc where
  obj a := show Assoc from a.n
  map f := f.1

end MonoidOperad

def monoidOperadProj (M : Type) [Monoid M] :
    (uliftFunctor.obj (nerve (MonoidOperad M)) : SSet.{u}) ⟶ assNerve.{u} :=
  uliftFunctor.map (nerveMap MonoidOperad.toAss)

def monoidDiagonal : Bimodule00Diagonal (monoidOperadProj.{u} ℕ) := Diagonal.diagonal _

end QT.Witnesses.AlgebraicTopology.Quasicategory.Operad.Bimodule
