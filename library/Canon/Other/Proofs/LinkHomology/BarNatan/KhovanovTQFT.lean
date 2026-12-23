import Canon.Other.Proofs.LinkHomology.BarNatan.Dotted
import Canon.Other.Proofs.LinkHomology.BarNatan.StateSum
import Canon.Other.Proofs.LinkHomology.Khovanov.Algebra
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Khovanov's TQFT on dotted cobordisms

A finite set of circles goes to the free module on its labellings by `1` and `x`, the tensor
power of `V = ⟨v₊, v₋⟩`. A cobordism goes to the matrix whose entries are products over its
components, obtained from multiplication, comultiplication, unit and counit; a dot multiplies
by `x`. The local relations of dotted cobordisms are respected, so this is a functor on
`DottedCob k 0`.
-/

universe u

namespace Canon.BarNatan

open ComponentData Sum CategoryTheory LinkHomology

variable (k : Type u) [CommRing k]

/-- The weight of a boundary circle of a cobordism: `1` for an incoming `x` and for an outgoing
`1`, each of which uses up the one dot that a component may carry. -/
def labelWeight {S T : Smoothing 0} (x : S.Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    Atom S T → ℕ :=
  Sum.elim (fun c => if x c = .x then 1 else 0)
    (Sum.elim (fun c => if y c = .one then 1 else 0) fun i => i.elim0)

/-- The matrix entry of a cobordism from the labelling `x` to the labelling `y`. -/
def cobordismCoeff {S T : Smoothing 0} (f : Cobordism S T) (x : S.Circle → KhovanovLabel)
    (y : T.Circle → KhovanovLabel) : k :=
  stateValue k (labelWeight x y) f.components

/-- The linear map of labellings given by a cobordism. -/
noncomputable def cobordismMap {S T : Smoothing 0} (f : Cobordism S T) :
    ((S.Circle → KhovanovLabel) → k) →ₗ[k] ((T.Circle → KhovanovLabel) → k) :=
  Matrix.mulVecLin (Matrix.of fun y x => cobordismCoeff k f x y)

variable {k} {S T U : Smoothing 0}

lemma isClosedFamily_stack (f : Cobordism S T) (g : Cobordism T U) :
    IsClosedFamily (∅ : Finset (S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0)))))
      (f.components.map (ComponentData.map (Sum.map id (Sum.map id (inr ∘ inr)))) +
        g.components.map (ComponentData.map (inr ∘ inr))) where
  countP_eq a := by
    rw [Multiset.countP_add, Multiset.countP_map, Multiset.countP_map,
      ← Multiset.countP_eq_card_filter, ← Multiset.countP_eq_card_filter,
      if_neg (Finset.notMem_empty a)]
    rcases a with c | c | c | c | i
    · simpa using f.countP_eq_one (inl c)
    · simpa using f.countP_eq_one (inr (inl c))
    · simpa using g.countP_eq_one (inl c)
    · simpa using g.countP_eq_one (inr (inl c))
    · exact i.elim0
  hasGenus p hp := by
    rw [Multiset.mem_add, Multiset.mem_map, Multiset.mem_map] at hp
    rcases hp with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · obtain ⟨g', hg⟩ := q.isSurface_zero_iff.1 (f.isSurface q hq)
      refine ⟨g', ?_⟩
      rw [map_degree, map_boundary, Finset.card_image_of_injective]
      · exact hg
      · exact Function.injective_id.sumMap
          (Function.injective_id.sumMap fun x : Fin 0 => x.elim0)
    · obtain ⟨g', hg⟩ := q.isSurface_zero_iff.1 (g.isSurface q hq)
      exact ⟨g', by
        rw [map_degree, map_boundary,
          Finset.card_image_of_injective _ (inr_injective.comp inr_injective)]
        exact hg⟩

lemma map_erase_insertComponent {A : Type*} [DecidableEq A] {p : ComponentData A} {s : Finset A}
    (hp : Disjoint p.boundary s) (F : Multiset (ComponentData A)) :
    (insertComponent p F).map (ComponentData.erase s) =
      insertComponent p (F.map (ComponentData.erase s)) := by
  have hps : p.erase s = p := ComponentData.ext (Finset.sdiff_eq_self_of_disjoint hp) rfl rfl
  have hm : ∀ q, Meets p (q.erase s) ↔ Meets p q := fun q => by
    simp only [meets_iff, erase_boundary, Finset.mem_sdiff]
    exact ⟨fun ⟨a, ha, hb, _⟩ => ⟨a, ha, hb⟩,
      fun ⟨a, ha, hb⟩ => ⟨a, ha, hb, Finset.disjoint_left.1 hp ha⟩⟩
  simp only [insertComponent, Multiset.map_cons, erase_add, erase_sum, hps, Multiset.filter_map,
    Function.comp_def, hm]

/-- Functoriality: the matrix of a composite is the product of the matrices. -/
theorem cobordismCoeff_comp (f : Cobordism S T) (g : Cobordism T U)
    (x : S.Circle → KhovanovLabel) (z : U.Circle → KhovanovLabel) :
    cobordismCoeff k (f.comp g) x z =
      ∑ y, cobordismCoeff k f x y * cobordismCoeff k g y z := by
  classical
  let out : T.Circle → S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))) :=
    fun t => inr (inl t)
  let inn : T.Circle → S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))) :=
    fun t => inr (inr (inl t))
  let cyl : T.Circle → ComponentData (S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0)))) :=
    fun t => ⟨{out t, inn t}, 0, 0⟩
  let ends : Finset T.Circle → Finset (S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0)))) :=
    fun M => M.image out ∪ M.image inn
  let F₀ := f.components.map (ComponentData.map (Sum.map id (Sum.map id (inr ∘ inr)))) +
    g.components.map (ComponentData.map
      (inr ∘ inr : Atom T U → S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0)))))
  let G : Finset T.Circle →
      Multiset (ComponentData (S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))))) :=
    fun M => ((M.val.map cyl).foldr insertComponent F₀).map (ComponentData.erase (ends M))
  have G_empty : G ∅ = F₀ := by
    simp only [G, ends, Finset.empty_val, Multiset.map_zero, Multiset.foldr_zero,
      Finset.image_empty, Finset.union_empty]
    conv_rhs => rw [← Multiset.map_id' F₀]
    exact Multiset.map_congr rfl fun p _ => ComponentData.ext Finset.sdiff_empty rfl rfl
  have not_mem : ∀ M (m : T.Circle), m ∉ M → out m ∉ ends M ∧ inn m ∉ ends M := by
    intro M m hm
    simp [ends, out, inn, hm]
  have G_insert : ∀ M m, m ∉ M → G (insert m M) = gluePair (out m) (inn m) (G M) := by
    intro M m hm
    have hdis : Disjoint (cyl m).boundary (ends M) := by
      simp [cyl, not_mem M m hm]
    have hends : ends (insert m M) = ends M ∪ {out m, inn m} := by
      ext a
      simp only [ends, Finset.image_insert, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton]
      tauto
    simp only [G, gluePair, Finset.insert_val_of_notMem hm, Multiset.map_cons,
      Multiset.foldr_cons]
    rw [show (⟨{out m, inn m}, 0, 0⟩ : ComponentData _) = cyl m from rfl,
      ← map_erase_insertComponent hdis, Multiset.map_map]
    simp only [Function.comp_def, erase_erase, hends]
  have G_closed : ∀ M, IsClosedFamily (ends M) (G M) := by
    intro M
    induction M using Finset.induction_on with
    | empty =>
      rw [G_empty, show ends ∅ = ∅ from rfl]
      exact isClosedFamily_stack f g
    | insert m M hm ih =>
      rw [G_insert M m hm]
      have hends : ends (insert m M) = ends M ∪ {out m, inn m} := by
        ext a
        simp only [ends, Finset.image_insert, Finset.mem_union, Finset.mem_insert,
          Finset.mem_singleton]
        tauto
      rw [hends]
      exact ih.gluePair (by simp [out, inn]) (not_mem M m hm).1 (not_mem M m hm).2
  let w : (T.Circle → KhovanovLabel) → (S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))) →
      ℕ) := fun y =>
    Sum.elim (fun c => if x c = .x then 1 else 0) (Sum.elim (fun c => if y c = .one then 1 else 0)
      (Sum.elim (fun c => if y c = .x then 1 else 0)
        (Sum.elim (fun c => if z c = .one then 1 else 0) fun i => i.elim0)))
  have step : ∀ M, ∑ y, stateValue k (w y) (G ∅) =
      ∑ y ∈ ({y | ∀ t ∈ M, y t = .one} : Finset (T.Circle → KhovanovLabel)),
        stateValue k (w y) (G M) := by
    intro M
    induction M using Finset.induction_on with
    | empty => simp
    | insert m M hm ih =>
      rw [ih, ← Finset.sum_filter_add_sum_filter_not _ (fun y => y m = KhovanovLabel.one),
        Finset.filter_filter, Finset.filter_filter]
      have hset : ({y | (∀ t ∈ M, y t = KhovanovLabel.one) ∧ y m = .one} :
          Finset (T.Circle → KhovanovLabel)) =
          ({y | ∀ t ∈ insert m M, y t = KhovanovLabel.one} : Finset _) := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert]
        exact and_comm
      have hflip : (∑ y ∈ ({y | (∀ t ∈ M, y t = KhovanovLabel.one) ∧ ¬y m = .one} :
            Finset (T.Circle → KhovanovLabel)), stateValue k (w y) (G M)) =
          ∑ y ∈ ({y | ∀ t ∈ insert m M, y t = KhovanovLabel.one} : Finset _),
            stateValue k (w (Function.update y m .x)) (G M) := by
        refine Finset.sum_nbij' (fun y => Function.update y m .one)
          (fun y => Function.update y m .x) ?_ ?_ ?_ ?_ ?_
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert] at hy ⊢
          refine ⟨by simp, fun t ht => ?_⟩
          rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hm), hy.1 t ht]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert] at hy ⊢
          refine ⟨fun t ht => ?_, by simp⟩
          rw [Function.update_of_ne (ne_of_mem_of_not_mem ht hm), hy.2 t ht]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hx : y m = .x := by
            cases hv : y m
            · exact absurd hv hy.2
            · rfl
          simp [← hx]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert] at hy
          simp [← hy.1]
        · intro y hy
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
          have hx : y m = .x := by
            cases hv : y m
            · exact absurd hv hy.2
            · rfl
          simp [← hx]
      rw [hset, hflip, ← Finset.sum_add_distrib, G_insert M m hm]
      refine Finset.sum_congr rfl fun y hy => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.forall_mem_insert] at hy
      rw [← (G_closed M).stateValue_gluePair (by simp [out, inn]) (not_mem M m hm).1
        (not_mem M m hm).2 (w y)]
      congr 1 <;> refine stateValue_congr fun p _ a _ => ?_
      · by_cases hin : a = inn m
        · subst hin
          rw [Function.update_self]
          show (if y m = .x then 1 else 0) = 0
          simp [hy.1]
        rw [Function.update_of_ne hin]
        by_cases hout : a = out m
        · subst hout
          rw [Function.update_self]
          show (if y m = .one then 1 else 0) = 1
          simp [hy.1]
        rw [Function.update_of_ne hout]
      · by_cases hin : a = inn m
        · subst hin
          rw [Function.update_self]
          show (if Function.update y m .x m = .x then 1 else 0) = 1
          simp
        rw [Function.update_of_ne hin]
        by_cases hout : a = out m
        · subst hout
          rw [Function.update_self]
          show (if Function.update y m .x m = .one then 1 else 0) = 0
          simp
        rw [Function.update_of_ne hout]
        rcases a with c | c | c | c | i
        · rfl
        · have hc : c ≠ m := fun e => hout (by rw [e])
          show (if Function.update y m .x c = .one then 1 else 0) = if y c = .one then 1 else 0
          rw [Function.update_of_ne hc]
        · have hc : c ≠ m := fun e => hin (by rw [e])
          show (if Function.update y m .x c = .x then 1 else 0) = if y c = .x then 1 else 0
          rw [Function.update_of_ne hc]
        · rfl
        · exact i.elim0
  -- the two ends of the identity
  have hstart : ∀ y, stateValue k (w y) (G ∅) =
      cobordismCoeff k f x y * cobordismCoeff k g y z := by
    intro y
    rw [G_empty, stateValue_add, stateValue_map, stateValue_map]
    · congr 1 <;>
      · refine stateValue_congr fun p _ a _ => ?_
        rcases a with c | c | i
        · rfl
        · rfl
        · exact i.elim0
    · exact inr_injective.comp inr_injective
    · exact Function.injective_id.sumMap (Function.injective_id.sumMap fun a : Fin 0 => a.elim0)
  have hF₀ : amalgamate F₀ = F₀ := IsSeparated.amalgamate_eq fun a =>
    ((isClosedFamily_stack f g).countP_eq a).le.trans (by simp)
  have hid : (Cobordism.idComponents T).map (ComponentData.map
      (inr ∘ Sum.map id (Sum.map id inr) :
        Atom T T → S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))))) =
      (Finset.univ : Finset T.Circle).val.map cyl := by
    simp [Cobordism.idComponents, Multiset.map_map, Function.comp_def, cyl, out, inn,
      Cobordism.cylinder, ComponentData.map]
  have hend : cobordismCoeff k (f.comp g) x z = stateValue k (w fun _ => .one) (G Finset.univ) := by
    conv_lhs => rw [← Cobordism.comp_id f]
    rw [cobordismCoeff, Cobordism.comp_components, Cobordism.comp_components,
      Cobordism.id_components, Cobordism.compComponents_nested, hid, add_right_comm,
      amalgamate_add, hF₀]
    let o : Atom S U → S.Circle ⊕ (T.Circle ⊕ (T.Circle ⊕ (U.Circle ⊕ Fin 0))) :=
      Sum.map id (inr ∘ inr)
    have ho : Function.Injective o :=
      Function.injective_id.sumMap (inr_injective.comp inr_injective)
    show stateValue k (labelWeight x z)
      ((((Finset.univ : Finset T.Circle).val.map cyl).foldr insertComponent F₀).map
        (ComponentData.comap o)) = _
    have hG : G Finset.univ = ((((Finset.univ : Finset T.Circle).val.map cyl).foldr
        insertComponent F₀).map (ComponentData.comap o)).map (ComponentData.map o) := by
      simp only [G, Multiset.map_map]
      refine Multiset.map_congr rfl fun p _ => ?_
      simp only [Function.comp_apply]
      refine ComponentData.ext (Finset.ext fun a => ?_) rfl rfl
      simp only [erase_boundary, map_boundary, Finset.mem_sdiff, Finset.mem_image,
        mem_comap_boundary, ends, Finset.mem_union, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨ha, hne⟩
        rcases a with c | c | c | c | i
        · exact ⟨inl c, ha, rfl⟩
        · exact absurd (.inl ⟨c, rfl⟩) hne
        · exact absurd (.inr ⟨c, rfl⟩) hne
        · exact ⟨inr (inl c), ha, rfl⟩
        · exact i.elim0
      · rintro ⟨b, hb, rfl⟩
        refine ⟨hb, ?_⟩
        rcases b with b | b | b <;> simp [o, out, inn]
    rw [hG, stateValue_map ho]
    refine stateValue_congr fun p _ a _ => ?_
    rcases a with c | c | i
    · rfl
    · rfl
    · exact i.elim0
  have hfilter : ({y | ∀ t ∈ (Finset.univ : Finset T.Circle), y t = KhovanovLabel.one} :
      Finset (T.Circle → KhovanovLabel)) = {fun _ => .one} := by
    ext y
    simp [funext_iff]
  rw [← Finset.sum_congr rfl fun y _ => hstart y, step Finset.univ, hfilter, Finset.sum_singleton,
    hend]

/-- The matrix of a product cobordism is the identity. -/
theorem cobordismCoeff_id (x y : S.Circle → KhovanovLabel) :
    cobordismCoeff k (Cobordism.id S) x y = if x = y then 1 else 0 := by
  have hid : Cobordism.idComponents S =
      (Finset.univ : Finset S.Circle).val.map Cobordism.cylinder := by
    simp [Cobordism.idComponents]
  have hval : ∀ c, componentValue k (labelWeight x y) (Cobordism.cylinder c) =
      if x c = y c then 1 else 0 := by
    intro c
    have hg : (Cobordism.cylinder c).genus = 0 := genus_eq (by simp [Cobordism.cylinder])
    rw [componentValue, hg]
    cases hx : x c <;> cases hy : y c <;>
      simp [Cobordism.cylinder, labelWeight, hx, hy]
  rw [cobordismCoeff, Cobordism.id_components, hid, stateValue, Multiset.map_map,
    Finset.prod_map_val]
  simp only [Function.comp_apply, hval]
  rw [Finset.prod_boole]
  simp [funext_iff]

lemma cobordismMap_comp (f : Cobordism S T) (g : Cobordism T U) :
    cobordismMap k (f.comp g) = cobordismMap k g ∘ₗ cobordismMap k f := by
  rw [cobordismMap, cobordismMap, cobordismMap, ← Matrix.mulVecLin_mul]
  congr 1
  ext z x
  simp [Matrix.mul_apply, cobordismCoeff_comp, mul_comm]

lemma cobordismMap_id (S : Smoothing 0) : cobordismMap k (Cobordism.id S) = LinearMap.id := by
  rw [cobordismMap, ← Matrix.mulVecLin_one]
  congr 1
  ext y x
  simp [cobordismCoeff_id, Matrix.one_apply, eq_comm]

lemma cobordismCoeff_sideBySide {C : Type} [Fintype C] [DecidableEq C] (g : Cobordism S T)
    (P : Cobordism (Smoothing.ofCircles C) Smoothing.empty)
    (x : (S.addCircles C).Circle → KhovanovLabel) (y : T.Circle → KhovanovLabel) :
    cobordismCoeff k (Cobordism.sideBySide g P) x y =
      cobordismCoeff k g (x ∘ inl) y * cobordismCoeff k P (x ∘ inr) Fin.elim0 := by
  rw [cobordismCoeff, cobordismCoeff, cobordismCoeff]
  simp only [Cobordism.sideBySide, stateValue_add]
  rw [stateValue_map, stateValue_map]
  · congr 1 <;> refine stateValue_congr fun p _ a _ => ?_ <;>
      rcases a with c | c | i <;> first | rfl | exact i.elim0 | exact c.elim0
  · exact inr_injective.sumMap (fun a => a.elim (fun i => i.elim0) (fun i => i.elim0))
  · exact inl_injective.sumMap (Function.injective_id.sumMap Function.injective_id)

/-- The value of the local pictures vanishes on every relation. -/
lemma dottedRelations_eval {r : LocalPicture k} (hr : r ∈ dottedRelations k)
    (l : Fin r.1 → KhovanovLabel) :
    (r.2.sum fun P c => c * cobordismCoeff k P l Fin.elim0) = 0 := by
  simp only [dottedRelations, Set.mem_insert_iff, Set.mem_singleton_iff] at hr
  have hclosed : ∀ d, cobordismCoeff k (Cobordism.closedSurface 0 d) (Fin.elim0 : Fin 0 → _)
      Fin.elim0 = if d = 1 then 1 else 0 := by
    intro d
    have hg : (⟨∅, 2 - 2 * ((0 : ℕ) : ℤ), d⟩ :
        ComponentData (Atom (Smoothing.ofCircles (Fin 0)) Smoothing.empty)).genus = 0 :=
      genus_eq (by simp)
    simp [cobordismCoeff, Cobordism.closedSurface, stateValue, componentValue, genus]
  have hcaps : ∀ {m : ℕ} (d : Fin m → ℕ) (l : Fin m → KhovanovLabel),
      cobordismCoeff k (Cobordism.caps d) l Fin.elim0 =
        ∏ c, if d c + (if l c = .x then 1 else 0) = 1 then 1 else 0 := by
    intro m d l
    rw [cobordismCoeff, stateValue]
    simp only [Cobordism.caps, Multiset.map_map, Finset.prod_map_val]
    refine Finset.prod_congr rfl fun c _ => ?_
    simp [componentValue, genus, labelWeight]
  rcases hr with rfl | rfl | rfl | rfl
  · simp only at l ⊢
    rw [Finsupp.sum_single_index (by simp), one_mul, Subsingleton.elim l Fin.elim0, hclosed]
    simp
  · simp only at l ⊢
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), one_mul, one_mul, Subsingleton.elim l Fin.elim0,
      hclosed, cobordismCoeff_id]
    simp
  · simp only at l ⊢
    rw [Finsupp.sum_single_index (by simp), one_mul, hcaps]
    simp
    split_ifs <;> simp_all
  · simp only at l ⊢
    rw [Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _),
      Finsupp.sum_sub_index (fun _ _ _ => sub_mul _ _ _), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp), one_mul, one_mul,
      one_mul, hcaps, hcaps]
    have htube : cobordismCoeff k (Cobordism.tube (0 : Fin 2) 1 Fin.zero_ne_one) l Fin.elim0 =
        if (if l 0 = .x then 1 else 0) + (if l 1 = .x then 1 else 0) = 1 then 1 else 0 := by
      have h0 : (({0, 1} : Finset (Fin 2))ᶜ).val = 0 := by decide
      simp only [cobordismCoeff, Cobordism.tube, stateValue, Multiset.map_cons, h0,
        Multiset.map_zero, Multiset.prod_cons, Multiset.prod_zero, mul_one]
      simp [componentValue, genus, labelWeight]
    rw [htube, Fin.prod_univ_two, Fin.prod_univ_two]
    cases l 0 <;> cases l 1 <;> simp

lemma cobordismMap_mem_ker {R : Set (LocalPicture k)}
    (hR : ∀ r ∈ R, ∀ l : Fin r.1 → KhovanovLabel,
      (r.2.sum fun P c => c * cobordismCoeff k P l Fin.elim0) = 0)
    {x : Cobordism S T →₀ k} (hx : x ∈ localSubmodule R S T) :
    Finsupp.linearCombination k (cobordismMap k) x = 0 := by
  refine LinearMap.mem_ker.1 ((Submodule.span_le.2 ?_ :
    localSubmodule R S T ≤ LinearMap.ker (Finsupp.linearCombination k _)) hx)
  rintro _ ⟨r, hr, X, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, glueLocal, Finsupp.linearCombination_mapDomain,
    Finsupp.linearCombination_apply]
  simp only [Function.comp_apply, cobordismMap_comp]
  have hzero : (r.2.sum fun P c =>
      c • cobordismMap k (Cobordism.sideBySide (Cobordism.id T) P)) = 0 := by
    refine LinearMap.ext fun v => funext fun y => ?_
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul, LinearMap.zero_apply, Pi.zero_apply, cobordismMap,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun l _ => ?_
    simp only [cobordismCoeff_sideBySide, cobordismCoeff_id]
    split_ifs
    · have h := hR r hr (l ∘ inr)
      rw [Finsupp.sum] at h
      simp only [one_mul, ← mul_assoc, ← Finset.sum_mul, h, zero_mul]
    · simp
  refine LinearMap.ext fun v => ?_
  have h := LinearMap.congr_fun hzero (cobordismMap k X v)
  simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply] at h
  simp only [Finsupp.sum, LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.smul_apply, h,
    LinearMap.zero_apply]

variable (k)

/-- The linear map given by a combination of cobordisms modulo the local relations. -/
noncomputable def dottedHomMap (S T : Smoothing 0) :
    LocalHom (dottedRelations k) S T →ₗ[k]
      (((S.Circle → KhovanovLabel) → k) →ₗ[k] ((T.Circle → KhovanovLabel) → k)) :=
  Submodule.liftQ _ (Finsupp.linearCombination k (cobordismMap k)) fun _ hx =>
    LinearMap.mem_ker.2 (cobordismMap_mem_ker (fun _ hr => dottedRelations_eval hr) hx)

@[simp] lemma dottedHomMap_localClass (f : Cobordism S T) :
    dottedHomMap k S T (localClass _ f) = cobordismMap k f := by
  simp [dottedHomMap, localClass]

lemma dottedHomMap_comp (x : LocalHom (dottedRelations k) S T)
    (y : LocalHom (dottedRelations k) T U) :
    dottedHomMap k S U (localComp x y) = dottedHomMap k T U y ∘ₗ dottedHomMap k S T x := by
  induction x using Submodule.Quotient.induction_on with | _ x => ?_
  induction y using Submodule.Quotient.induction_on with | _ y => ?_
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x x' h h' => simp [h, h', LinearMap.comp_add]
  | single f a =>
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add y y' h h' => simp [h, h', LinearMap.add_comp]
    | single g b =>
      simp [dottedHomMap, localComp, cobordismMap_comp, LinearMap.comp_smul, LinearMap.smul_comp,
        smul_smul]

/-- Khovanov's TQFT on the category of dotted cobordisms without ends: circles go to the free
module on their labellings by `1 = v₊` and `x = v₋`, which is the tensor power of `V`, and a
component of genus `g` with `d` dots sends labels to the coefficient `2 ^ g` when `d`, `g`, the
incoming `x`s and the outgoing `1`s add up to `1`, and to `0` otherwise.



-/
noncomputable def khovanovTQFT : DottedCob k 0 ⥤ ModuleCat.{u} k where
  obj X := ModuleCat.of k ((X.smoothing.Circle → KhovanovLabel) → k)
  map φ := ModuleCat.ofHom (dottedHomMap k _ _ φ)
  map_id X := ModuleCat.hom_ext
    ((dottedHomMap_localClass k (Cobordism.id X.smoothing)).trans (cobordismMap_id _))
  map_comp φ ψ := ModuleCat.hom_ext (dottedHomMap_comp k φ ψ)

end Canon.BarNatan
