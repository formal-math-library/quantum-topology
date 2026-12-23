/-
Extended spaces of a glued surface.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Union
import Mathlib.Algebra.DirectSum.Module

/-!
# Extended spaces of a glued surface

When the space of a simple labelling of a glued surface is the sum over the classes `p` of the
spaces with `p` and the class `σ p` of the duals at the two glued circles, the extended space of
arbitrary labels is the sum over `p` of those with `p.out` and its dual there.

## Main results

* `BordismPresentation.ModularFunctor.Labels.Ext.glueEquiv`: the isomorphism.
-/

universe v u

open CategoryTheory CategoryTheory.Semisimple MonoidalCategory TensorCat
open BordismB BordismB.ParametrizedSurface
open scoped TensorProduct DirectSum

noncomputable section

namespace BordismPresentation.ModularFunctor.Labels

variable {S T : ParametrizedSurface} {a b : S.index} (G : Gluing S a b T)

/-- A circle of the surface to be glued stays or is one of the two glued circles. -/
theorem keep_cases (j : S.index) : (∃ k, G.keep k = j) ∨ a = j ∨ b = j := by
  by_cases h : j ∈ Set.range G.keep
  · exact .inl h
  · rw [G.range_keep] at h
    simp only [Set.mem_compl_iff, not_not, Set.mem_insert_iff, Set.mem_singleton_iff] at h
    exact .inr (h.imp Eq.symm Eq.symm)

/-- The circles which stay are different from the first glued one. -/
theorem keep_ne_fst (k : T.index) : G.keep k ≠ a := fun h => by
  have h' : a ∈ Set.range G.keep := ⟨k, h⟩
  rw [G.range_keep] at h'
  simp at h'

/-- The circles which stay are different from the second glued one. -/
theorem keep_ne_snd (k : T.index) : G.keep k ≠ b := fun h => by
  have h' : b ∈ Set.range G.keep := ⟨k, h⟩
  rw [G.range_keep] at h'
  simp at h'

section Lab

variable {β : Type*} (x y : β) (lab : T.index → β)

/-- A circle which stays keeps its label. -/
theorem glueLab_keep (k : T.index) : glueLab G x y lab (G.keep k) = lab k := by
  have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
  rw [glueLab, dif_pos h, G.injective_keep h.choose_spec]

/-- The first glued circle has the first added label. -/
theorem glueLab_fst : glueLab G x y lab a = x := by
  rw [glueLab, dif_neg fun ⟨k, h⟩ => keep_ne_fst G k h, if_pos rfl]

/-- The second glued circle has the second added label. -/
theorem glueLab_snd : glueLab G x y lab b = y := by
  rw [glueLab, dif_neg fun ⟨k, h⟩ => keep_ne_snd G k h, if_neg G.ne.symm]

/-- Every labelling of the surface to be glued is one of these. -/
theorem glueLab_restrict {L : S.index → β} (hx : L a = x) (hy : L b = y) :
    glueLab G x y (fun k => L (G.keep k)) = L := funext fun j => by
  rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · rw [glueLab_keep]
  · rw [glueLab_fst, hx]
  · rw [glueLab_snd, hy]

end Lab

section Labels

variable {C : Type u} [Category.{v} C] (X Y : C) (l : T.index → C)

/-- A circle which stays keeps its object. -/
theorem labels_keep (k : T.index) : G.labels X Y l (G.keep k) = l k := by
  have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
  have hc : h.choose = k := G.injective_keep h.choose_spec
  simp only [Gluing.labels, Gluing.labelsAt, dif_pos h, Pi.eval_obj, hc]

/-- The first glued circle has the first added object. -/
theorem labels_fst : G.labels X Y l a = X := by
  have h : ¬∃ k, G.keep k = a := fun ⟨k, h⟩ => keep_ne_fst G k h
  rw [Gluing.labels, Gluing.labelsAt, dif_neg h, if_pos rfl]
  rfl

/-- The second glued circle has the second added object. -/
theorem labels_snd : G.labels X Y l b = Y := by
  have h : ¬∃ k, G.keep k = b := fun ⟨k, h⟩ => keep_ne_snd G k h
  rw [Gluing.labels, Gluing.labelsAt, dif_neg h, if_neg G.ne.symm]
  rfl

variable {l} {l' : T.index → C} (η : l ⟶ l')

/-- Morphisms of labels act at the circles which stay. -/
theorem labelsMap_keep (k : T.index) :
    eqToHom (labels_keep G X Y l k).symm ≫ G.labelsMap X Y η (G.keep k) =
      η k ≫ eqToHom (labels_keep G X Y l' k).symm := by
  have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
  have e : G.labelsAt X Y (G.keep k) = Pi.eval (fun _ => C) k := by
    rw [Gluing.labelsAt, dif_pos h, G.injective_keep h.choose_spec]
  simp [Gluing.labelsMap, Functor.congr_hom e η]
  exact Ext.eqToHom_cancel _ _ _

/-- Morphisms of labels do nothing at the first glued circle. -/
theorem labelsMap_fst : eqToHom (labels_fst G X Y l).symm ≫ G.labelsMap X Y η a =
    eqToHom (labels_fst G X Y l').symm := by
  have e : G.labelsAt X Y a = (Functor.const (T.index → C)).obj X := by
    rw [Gluing.labelsAt, dif_neg fun ⟨k, h⟩ => keep_ne_fst G k h, if_pos rfl]
  simp [Gluing.labelsMap, Functor.congr_hom e η]
  exact eqToHom_trans _ _

/-- Morphisms of labels do nothing at the second glued circle. -/
theorem labelsMap_snd : eqToHom (labels_snd G X Y l).symm ≫ G.labelsMap X Y η b =
    eqToHom (labels_snd G X Y l').symm := by
  have e : G.labelsAt X Y b = (Functor.const (T.index → C)).obj Y := by
    rw [Gluing.labelsAt, dif_neg fun ⟨k, h⟩ => keep_ne_snd G k h, if_neg G.ne.symm]
  simp [Gluing.labelsMap, Functor.congr_hom e η]
  exact eqToHom_trans _ _

end Labels

namespace Ext

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [RightRigidCategory C] (l : T.index → C)

section Family

variable (p q : SimpleClass C) (d : (p.out)ᘁ ⟶ q.out) (lab : T.index → SimpleClass C)

open Classical in
omit [Linear ℂ C] in
/-- The morphisms at the circles of the surface to be glued: those given where the circles stay,
the identity at the first glued circle and `d` at the second. -/
def glueFamily (φ : ∀ k, l k ⟶ (lab k).out) (j : S.index) :
    G.labels p.out (p.out)ᘁ l j ⟶ (glueLab G p q lab j).out :=
  if h : ∃ k, G.keep k = j then
    eqToHom ((congrArg _ h.choose_spec.symm).trans (labels_keep G _ _ l h.choose)) ≫ φ h.choose ≫
      eqToHom (congrArg SimpleClass.out
        ((congrArg _ h.choose_spec.symm).trans (glueLab_keep G p q lab h.choose)).symm)
  else if ha : j = a then
    eqToHom ((congrArg _ ha).trans (labels_fst G _ _ l)) ≫ eqToHom (congrArg SimpleClass.out
      ((congrArg _ ha).trans (glueLab_fst G p q lab)).symm)
  else
    have hb : j = b := (((keep_cases G j).resolve_left h).resolve_left (Ne.symm ha)).symm
    eqToHom ((congrArg _ hb).trans (labels_snd G _ _ l)) ≫ d ≫ eqToHom (congrArg SimpleClass.out
      ((congrArg _ hb).trans (glueLab_snd G p q lab)).symm)

omit [Linear ℂ C] in
/-- The family at a circle which stays. -/
theorem glueFamily_keep (φ : ∀ k, l k ⟶ (lab k).out) (k : T.index) :
    glueFamily G l p q d lab φ (G.keep k) = eqToHom (labels_keep G _ _ l k) ≫ φ k ≫
      eqToHom (congrArg SimpleClass.out (glueLab_keep G p q lab k).symm) := by
  have h : ∃ k', G.keep k' = G.keep k := ⟨k, rfl⟩
  have hc : h.choose = k := G.injective_keep h.choose_spec
  rw [glueFamily, dif_pos h]
  generalize_proofs p1 p2
  revert p1 p2
  rw [hc]
  intros
  rfl

omit [Linear ℂ C] in
/-- The family at the first glued circle. -/
theorem glueFamily_fst (φ : ∀ k, l k ⟶ (lab k).out) :
    glueFamily G l p q d lab φ a = eqToHom (labels_fst G _ _ l) ≫
      eqToHom (congrArg SimpleClass.out (glueLab_fst G p q lab).symm) := by
  rw [glueFamily, dif_neg fun ⟨k, h⟩ => keep_ne_fst G k h, dif_pos rfl]

omit [Linear ℂ C] in
/-- The family at the second glued circle. -/
theorem glueFamily_snd (φ : ∀ k, l k ⟶ (lab k).out) :
    glueFamily G l p q d lab φ b = eqToHom (labels_snd G _ _ l) ≫ d ≫
      eqToHom (congrArg SimpleClass.out (glueLab_snd G p q lab).symm) := by
  rw [glueFamily, dif_neg fun ⟨k, h⟩ => keep_ne_snd G k h, dif_neg G.ne.symm]

omit [Linear ℂ C] in
/-- Changing one morphism changes the family at the circle kept from it alone. -/
theorem glueFamily_update [DecidableEq T.index] [DecidableEq S.index]
    (φ : ∀ k, l k ⟶ (lab k).out) (k : T.index) (v : l k ⟶ (lab k).out) :
    glueFamily G l p q d lab (Function.update φ k v) =
      Function.update (glueFamily G l p q d lab φ) (G.keep k)
        (eqToHom (labels_keep G _ _ l k) ≫ v ≫
          eqToHom (congrArg SimpleClass.out (glueLab_keep G p q lab k).symm)) := funext fun j => by
  rcases keep_cases G j with ⟨k', rfl⟩ | rfl | rfl
  · by_cases h : k' = k
    · subst h
      rw [glueFamily_keep, Function.update_self, Function.update_self]
    · rw [glueFamily_keep, Function.update_of_ne h,
        Function.update_of_ne (G.injective_keep.ne h), glueFamily_keep]
  · rw [glueFamily_fst, Function.update_of_ne (keep_ne_fst G k).symm, glueFamily_fst]
  · rw [glueFamily_snd, Function.update_of_ne (keep_ne_snd G k).symm, glueFamily_snd]

omit [Linear ℂ C] in
/-- The morphism at a circle which stays, of a family on the surface to be glued. -/
def restrictKeep {L : S.index → SimpleClass C}
    (ψ : ∀ j, G.labels p.out (p.out)ᘁ l j ⟶ (L j).out) (k : T.index) :
    l k ⟶ (L (G.keep k)).out :=
  eqToHom (labels_keep G _ _ l k).symm ≫ ψ (G.keep k)

end Family

variable {VS : (S.index → SimpleClass C) → FGModuleCat.{0} ℂ}
  {VT : (T.index → SimpleClass C) → FGModuleCat.{0} ℂ}
  (σ : SimpleClass C → SimpleClass C) (d : ∀ p : SimpleClass C, (p.out)ᘁ ≅ (σ p).out)
  (g : ∀ lab p, VS (glueLab G p (σ p) lab) →ₗ[ℂ] VT lab)

/-- The element of the glued surface of one of a summand. -/
def ofSummand (p : SimpleClass C) :
    Ext VS (G.labels p.out (p.out)ᘁ l) →ₗ[ℂ] Ext VT l where
  toFun F lab :=
    { toFun := fun φ => g lab p (F _ (glueFamily G l p (σ p) (d p).hom lab φ))
      map_update_add' := fun φ k x y => by
        classical
        simp only [glueFamily_update, Preadditive.add_comp, Preadditive.comp_add,
          MultilinearMap.map_update_add, map_add]
      map_update_smul' := fun φ k z x => by
        classical
        simp only [glueFamily_update, Linear.smul_comp, Linear.comp_smul,
          MultilinearMap.map_update_smul, map_smul] }
  map_add' F F' := funext fun lab => MultilinearMap.ext fun φ => by simp
  map_smul' z F := funext fun lab => MultilinearMap.ext fun φ => by simp

/-- The values of the element of one of a summand. -/
theorem ofSummand_apply (p : SimpleClass C) (F : Ext VS (G.labels p.out (p.out)ᘁ l))
    (lab : T.index → SimpleClass C) (φ : ∀ k, l k ⟶ (lab k).out) :
    ofSummand G l σ d g p F lab φ = g lab p (F _ (glueFamily G l p (σ p) (d p).hom lab φ)) :=
  rfl

open Classical in
/-- The element of the glued surface of a family of elements of the summands. -/
def ofSum : (⨁ p : SimpleClass C, Ext VS (G.labels p.out (p.out)ᘁ l)) →ₗ[ℂ] Ext VT l :=
  DirectSum.toModule ℂ _ _ fun p => ofSummand G l σ d g p

variable [IsFusion ℂ C]

/-- An element vanishing at the families that come from the glued surface is zero. -/
theorem eq_zero_of_glueFamily [Fintype S.index] (p : SimpleClass C)
    (F : Ext VS (G.labels p.out (p.out)ᘁ l))
    (h : ∀ lab φ, F _ (glueFamily G l p (σ p) (d p).hom lab φ) = 0) : F = 0 := by
  refine funext fun L => MultilinearMap.ext fun ψ => ?_
  by_cases hp : L a = p
  swap
  · refine (F L).map_coord_zero a ?_
    have h0 := eq_zero_of_ne (Ne.symm hp) (eqToHom (labels_fst G _ _ l).symm ≫ ψ a)
    have h1 := congrArg (eqToHom (labels_fst G p.out (p.out)ᘁ l) ≫ ·) h0
    simpa using h1
  by_cases hq : L b = σ p
  swap
  · refine (F L).map_coord_zero b ?_
    have h0 := eq_zero_of_ne (Ne.symm hq) ((d p).inv ≫ eqToHom (labels_snd G _ _ l).symm ≫ ψ b)
    have h1 := congrArg (fun f => eqToHom (labels_snd G p.out (p.out)ᘁ l) ≫ (d p).hom ≫ f) h0
    simpa using h1
  classical
  have hL := glueLab_restrict G p (σ p) hp hq
  let lab : T.index → SimpleClass C := fun k => L (G.keep k)
  let φ : ∀ k, l k ⟶ (lab k).out := restrictKeep G l p ψ
  let m : ∀ j, G.labels p.out (p.out)ᘁ l j ⟶ (L j).out := fun j =>
    glueFamily G l p (σ p) (d p).hom lab φ j ≫ eqToHom (congrArg SimpleClass.out (congrFun hL j))
  have hm : F L m = 0 := by
    rw [← eval_congr F hL (φ := glueFamily G l p (σ p) (d p).hom lab φ) (φ' := m) fun _ => rfl,
      h, map_zero]
  let z : S.index → ℂ := fun j =>
    if j = a then coef p (L a) (eqToHom (labels_fst G _ _ l).symm ≫ ψ a)
    else if j = b then coef (σ p) (L b) ((d p).inv ≫ eqToHom (labels_snd G _ _ l).symm ≫ ψ b)
    else 1
  have hψ : ψ = fun j => z j • m j := funext fun j => by
    rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
    · simp [z, m, φ, restrictKeep, glueFamily_keep, keep_ne_fst G k, keep_ne_snd G k]
    · have h0 := eq_coef_smul hp.symm (eqToHom (labels_fst G _ _ l).symm ≫ ψ a)
      have h1 := congrArg (eqToHom (labels_fst G p.out (p.out)ᘁ l) ≫ ·) h0
      simp only [z, m, glueFamily_fst, if_pos]
      simpa using h1
    · have h0 := eq_coef_smul hq.symm ((d p).inv ≫ eqToHom (labels_snd G _ _ l).symm ≫ ψ b)
      have h1 := congrArg (fun f => eqToHom (labels_snd G p.out (p.out)ᘁ l) ≫ (d p).hom ≫ f) h0
      simp only [z, m, glueFamily_snd, if_neg G.ne.symm, if_pos]
      simpa using h1
  rw [hψ, MultilinearMap.map_smul_univ, hm, smul_zero]
  rfl

/-- An element of a summand with prescribed values at the families from the glued surface. -/
def liftSummand (p : SimpleClass C)
    (M : ∀ lab : T.index → SimpleClass C,
      MultilinearMap ℂ (fun k => l k ⟶ (lab k).out) (VS (glueLab G p (σ p) lab))) :
    Ext VS (G.labels p.out (p.out)ᘁ l) := fun L =>
  open Classical in
  if hL : glueLab G p (σ p) (fun k => L (G.keep k)) = L then
    { toFun := fun ψ =>
        (coef p (L a) (eqToHom (labels_fst G _ _ l).symm ≫ ψ a) *
          coef (σ p) (L b) ((d p).inv ≫ eqToHom (labels_snd G _ _ l).symm ≫ ψ b)) •
            congrLab VS hL (M _ (restrictKeep G l p ψ))
      map_update_add' := fun ψ j x y => by
        classical
        rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
        · have hk : ∀ v, restrictKeep G l p (Function.update ψ (G.keep k) v) =
              Function.update (restrictKeep G l p ψ) k
                (eqToHom (labels_keep G _ _ l k).symm ≫ v) := fun v => funext fun k' => by
            by_cases h : k' = k
            · subst h; simp [restrictKeep]
            · simp [restrictKeep, h, G.injective_keep.ne h]
          simp [hk, (keep_ne_fst G k).symm, (keep_ne_snd G k).symm, Preadditive.comp_add]
        · have hk : ∀ v, restrictKeep G l p (Function.update ψ a v) = restrictKeep G l p ψ :=
            fun v => funext fun k' => by simp [restrictKeep, keep_ne_fst G k']
          simp [hk, G.ne.symm, Preadditive.comp_add, add_mul, add_smul]
        · have hk : ∀ v, restrictKeep G l p (Function.update ψ b v) = restrictKeep G l p ψ :=
            fun v => funext fun k' => by simp [restrictKeep, keep_ne_snd G k']
          simp [hk, G.ne, Preadditive.comp_add, mul_add, add_smul]
      map_update_smul' := fun ψ j z x => by
        classical
        rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
        · have hk : ∀ v, restrictKeep G l p (Function.update ψ (G.keep k) v) =
              Function.update (restrictKeep G l p ψ) k
                (eqToHom (labels_keep G _ _ l k).symm ≫ v) := fun v => funext fun k' => by
            by_cases h : k' = k
            · subst h; simp [restrictKeep]
            · simp [restrictKeep, h, G.injective_keep.ne h]
          simp [hk, (keep_ne_fst G k).symm, (keep_ne_snd G k).symm, Linear.comp_smul,
            smul_smul, mul_comm]
        · have hk : ∀ v, restrictKeep G l p (Function.update ψ a v) = restrictKeep G l p ψ :=
            fun v => funext fun k' => by simp [restrictKeep, keep_ne_fst G k']
          simp [hk, G.ne.symm, Linear.comp_smul, smul_smul, mul_assoc]
        · have hk : ∀ v, restrictKeep G l p (Function.update ψ b v) = restrictKeep G l p ψ :=
            fun v => funext fun k' => by simp [restrictKeep, keep_ne_snd G k']
          simp [hk, G.ne, Linear.comp_smul, smul_smul, mul_left_comm] }
  else 0

/-- The prescribed values. -/
theorem liftSummand_glueFamily (p : SimpleClass C)
    (M : ∀ lab : T.index → SimpleClass C,
      MultilinearMap ℂ (fun k => l k ⟶ (lab k).out) (VS (glueLab G p (σ p) lab)))
    (lab : T.index → SimpleClass C) (φ : ∀ k, l k ⟶ (lab k).out) :
    liftSummand G l σ d p M _ (glueFamily G l p (σ p) (d p).hom lab φ) = M lab φ := by
  have hk : (fun k => glueLab G p (σ p) lab (G.keep k)) = lab :=
    funext fun k => glueLab_keep G p (σ p) lab k
  have hL := glueLab_restrict G p (σ p) (glueLab_fst G p (σ p) lab) (glueLab_snd G p (σ p) lab)
  have hr : restrictKeep G l p (glueFamily G l p (σ p) (d p).hom lab φ) = fun k =>
      φ k ≫ eqToHom (congrArg SimpleClass.out (congrFun hk k).symm) := funext fun k => by
    simp [restrictKeep, glueFamily_keep]
  have key : ∀ (lab' : T.index → SimpleClass C) (e : lab' = lab)
      (h : glueLab G p (σ p) lab' = glueLab G p (σ p) lab),
      congrLab VS h (M lab' fun k => φ k ≫ eqToHom (congrArg SimpleClass.out (congrFun e k).symm)) =
        M lab φ := by
    rintro lab' rfl h
    simp
  simp only [liftSummand, dif_pos hL, MultilinearMap.coe_mk, glueFamily_fst, glueFamily_snd, hr]
  rw [key _ hk hL]
  simp [coef_eqToHom (glueLab_fst G p (σ p) lab).symm,
    coef_eqToHom (glueLab_snd G p (σ p) lab).symm]

variable [Fintype S.index]
  (hg : ∀ lab, open Classical in
    Function.Bijective (DirectSum.toModule ℂ (SimpleClass C) (VT lab) (g lab)))

include hg in
/-- The sum of the summands is the extended space of the glued surface. -/
theorem ofSum_bijective : Function.Bijective (ofSum G l σ d g) := by
  classical
  have := SimpleClass.finite_of_isFiniteAbelian ℂ C
  have := Fintype.ofFinite (SimpleClass C)
  constructor
  · rw [injective_iff_map_eq_zero]
    intro x hx
    refine DirectSum.ext_component ℂ fun p => ?_
    rw [map_zero]
    refine eq_zero_of_glueFamily G l σ d p _ fun lab φ => ?_
    let ev : ∀ q, Ext VS (G.labels q.out (q.out)ᘁ l) →ₗ[ℂ] VS (glueLab G q (σ q) lab) := fun q =>
      { toFun := fun F => F _ (glueFamily G l q (σ q) (d q).hom lab φ)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsq : ∀ y, DirectSum.toModule ℂ _ _ (g lab) (DirectSum.lmap ev y) =
        ofSum G l σ d g y lab φ := by
      intro y
      induction y using DirectSum.induction_on with
      | zero => simp
      | of q F => simp [ofSum, ev, ← DirectSum.lof_eq_of ℂ, DirectSum.lmap_lof,
        DirectSum.toModule_lof,
          ofSummand_apply]
      | add y y' h h' => simp [map_add, h, h']
    have h0 : DirectSum.lmap ev x = 0 := (hg lab).1 (by rw [hsq x, hx]; simp)
    exact congrArg (fun y => y p) h0
  · intro H
    let inv := fun lab => (LinearEquiv.ofBijective _ (hg lab)).symm.toLinearMap
    refine ⟨∑ p, DirectSum.lof ℂ _ _ p (liftSummand G l σ d p fun lab =>
      (DirectSum.component ℂ (SimpleClass C) (fun p => (VS (glueLab G p (σ p) lab) : Type)) p ∘ₗ
        inv lab).compMultilinearMap (H lab)), ?_⟩
    refine funext fun lab => MultilinearMap.ext fun φ => ?_
    simp only [ofSum, map_sum, DirectSum.toModule_lof, Finset.sum_apply, sum_apply,
      ofSummand_apply, liftSummand_glueFamily, LinearMap.compMultilinearMap_apply,
      LinearMap.comp_apply]
    refine Eq.trans ?_ ((LinearEquiv.ofBijective _ (hg lab)).apply_symm_apply (H lab φ))
    generalize inv lab (H lab φ) = y
    conv_rhs => rw [← DirectSum.sum_univ_of y]
    simp [map_sum, ← DirectSum.lof_eq_of ℂ, DirectSum.component]
    rfl

/-- The extended space of the glued surface as the sum over the classes. -/
def glueEquiv : Ext VT l ≃ₗ[ℂ] ⨁ p : SimpleClass C, Ext VS (G.labels p.out (p.out)ᘁ l) :=
  (LinearEquiv.ofBijective (ofSum G l σ d g) (ofSum_bijective G l σ d g hg)).symm

open Classical in
/-- The inverse on a summand. -/
theorem glueEquiv_symm_lof (p : SimpleClass C) (F : Ext VS (G.labels p.out (p.out)ᘁ l)) :
    (glueEquiv G l σ d g hg).symm (DirectSum.lof ℂ _ _ p F) = ofSummand G l σ d g p F := by
  simp [glueEquiv, ofSum]

omit [IsFusion ℂ C] [Fintype S.index] in
/-- Morphisms of labels act summand by summand. -/
theorem map_ofSummand {l' : T.index → C} (η : l ⟶ l') (p : SimpleClass C)
    (F : Ext VS (G.labels p.out (p.out)ᘁ l)) :
    map η (ofSummand G l σ d g p F) =
      ofSummand G l' σ d g p (map (G.labelsMap p.out (p.out)ᘁ η) F) := by
  refine funext fun lab => MultilinearMap.ext fun φ => ?_
  rw [map_apply, ofSummand_apply, ofSummand_apply, map_apply]
  refine congrArg (fun m => g lab p (F _ m)) (funext fun j => ?_)
  rcases keep_cases G j with ⟨k, rfl⟩ | rfl | rfl
  · have h := congrArg (eqToHom (labels_keep G p.out (p.out)ᘁ l k) ≫ ·)
      (labelsMap_keep G p.out (p.out)ᘁ η k)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
    simp [glueFamily_keep, h]
  · have h := congrArg (eqToHom (labels_fst G p.out (p.out)ᘁ l) ≫ ·)
      (labelsMap_fst G p.out (p.out)ᘁ η)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
    simp [glueFamily_fst, h]
  · have h := congrArg (eqToHom (labels_snd G p.out (p.out)ᘁ l) ≫ ·)
      (labelsMap_snd G p.out (p.out)ᘁ η)
    simp only [eqToHom_trans_assoc, eqToHom_refl, Category.id_comp] at h
    simp [glueFamily_snd, h]

end Ext

end BordismPresentation.ModularFunctor.Labels

end
