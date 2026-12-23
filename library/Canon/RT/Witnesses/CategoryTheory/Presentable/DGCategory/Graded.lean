import Canon.CategoryTheory.Presentable.DGCategory.Graded
import Mathlib.CategoryTheory.GradedObject

universe u

open CategoryTheory

namespace RT.Witnesses.CategoryTheory.Presentable.DGCategory.Graded

variable (k : Type u) [Field k]

/-- Bigraded `k`-vector spaces `M_{(i,n)}`, degree `i`, weight `n`. -/
abbrev BigradedVect : Type (u + 1) :=
  GradedObject (ℤ × ℤ) (ModuleCat.{u} k)

instance : Preadditive (BigradedVect k) where
  homGroup X Y := Pi.addCommGroup (f := fun p : ℤ × ℤ => X p ⟶ Y p)
  add_comp P Q R f f' g :=
    funext fun p => Preadditive.add_comp (P p) (Q p) (R p) (f p) (f' p) (g p)
  comp_add P Q R f g g' :=
    funext fun p => Preadditive.comp_add (P p) (Q p) (R p) (f p) (g p) (g' p)

instance : Linear k (BigradedVect k) where
  homModule X Y := Pi.module (ℤ × ℤ) (fun p : ℤ × ℤ => X p ⟶ Y p) k
  smul_comp P Q R r f g :=
    funext fun p => Linear.smul_comp (P p) (Q p) (R p) r (f p) (g p)
  comp_smul P Q R f r g :=
    funext fun p => Linear.comp_smul (P p) (Q p) (R p) (f p) r (g p)

@[simp]
lemma eqToHom_apply {X Y : BigradedVect k} (h : X = Y) (p : ℤ × ℤ) :
    (eqToHom h : X ⟶ Y) p = eqToHom (congrFun h p) := by
  subst h
  rfl

/-- The action of the line `k(n)[m]`: `(k(n)[m] ⊗ M)_{(i,w)} = M_{(i+m,w-n)}`. -/
instance : HasShift (BigradedVect k) (ℤ × ℤ) :=
  hasShiftMk _ _
    { F := fun a => GradedObject.comap (ModuleCat.{u} k) fun p => (p.1 + a.1, p.2 - a.2)
      zero := GradedObject.comapEq (ModuleCat.{u} k) (by funext p; simp) ≪≫
        Pi.comapId (ℤ × ℤ) fun _ => ModuleCat.{u} k
      add := fun a b =>
        GradedObject.comapEq (ModuleCat.{u} k) (by
          funext p
          ext <;> simp only [Function.comp_apply, Prod.fst_add, Prod.snd_add] <;> abel) ≪≫
          (Pi.comapComp _ _ _).symm
      assoc_hom_app := by
        intros; funext p
        simp [Pi.comapComp, GradedObject.comapEq, Pi.comap, Iso.trans_hom, NatTrans.comp_app]
      zero_add_hom_app := by
        intros; funext p
        simp [Pi.comapComp, Pi.comapId, GradedObject.comapEq, Pi.comap, Iso.trans_hom,
          NatTrans.comp_app]
      add_zero_hom_app := by
        intros; funext p
        simp [Pi.comapComp, Pi.comapId, GradedObject.comapEq, Pi.comap, Iso.trans_hom,
          NatTrans.comp_app] }

@[simp]
lemma shiftFunctor_obj_apply (X : BigradedVect k) (a p : ℤ × ℤ) :
    (shiftFunctor (BigradedVect k) a).obj X p = X (p.1 + a.1, p.2 - a.2) :=
  rfl

@[simp]
lemma shiftFunctor_map_apply {X Y : BigradedVect k} (f : X ⟶ Y) (a p : ℤ × ℤ) :
    (shiftFunctor (BigradedVect k) a).map f p = f (p.1 + a.1, p.2 - a.2) :=
  rfl

/-- `Rep(𝔾_m)` as a graded category over itself, the regular `Rep(𝔾_m)`-module, 1-categorically:
bigraded `k`-vector spaces `M_{(i,n)}` (the homotopy category of `Rep(𝔾_m)`, complexes of vector
spaces being formal over a field), the line `k(n)[m]` acting by
`(k(n)[m] ⊗ M)_{(i,w)} = M_{(i+m,w-n)}`. It is the model example `A-mod^gr` of the source at
`A = k` (equivalently `QC(X/𝔾_m)` at `X = pt`).
See more: Ben-Zvi–Sakellaridis–Venkatesh, Relative Langlands duality, §6.3.1, unnumbered.
Catalogue: rt-def-graded-category. -/
def regularGraded : GmGradedCategory.{u, u, u + 1} k where
  carrier := BigradedVect k
  shift_additive _ := ⟨fun {_ _ _ _} => rfl⟩
  shift_linear _ := ⟨fun {_ _} _ _ => rfl⟩

/-- The unit `k = k(0)[0]` of `Rep(𝔾_m)`: `k` in bidegree `(0, 0)`, zero elsewhere. -/
def unitObj : BigradedVect k :=
  fun p => ModuleCat.of k (Fin (if p = 0 then 1 else 0) → k)

/-- The line `k(n)[m] = k(n)[m] ⊗ k` is `k` in degree `-m` and weight `n`. -/
theorem nontrivial_shift_unitObj_iff (m n : ℤ) (p : ℤ × ℤ) :
    Nontrivial (((shiftFunctor (regularGraded k) (m, n)).obj (unitObj k) : BigradedVect k) p) ↔
      p = (-m, n) := by
  have h (q : ℤ × ℤ) : Nontrivial (unitObj k q) ↔ q = 0 := by
    change Nontrivial (Fin (if q = 0 then 1 else 0) → k) ↔ _
    split_ifs with hq
    · exact iff_of_true inferInstance hq
    · exact iff_of_false (fun _ => not_subsingleton (Fin 0 → k) inferInstance) hq
  exact (h (p.1 + m, p.2 - n)).trans
    (by simp [Prod.ext_iff, add_eq_zero_iff_eq_neg, sub_eq_zero])

/-- Non-degeneracy: the weight twist `k(1) ⊗ -` of `regularGraded` is not the identity; it moves
the unit `k` out of weight `0`, so `k(1) ⊗ k ≇ k`. -/
theorem not_nonempty_twist_unitObj_iso :
    ¬ Nonempty ((shiftFunctor (regularGraded k) ((0 : ℤ), (1 : ℤ))).obj (unitObj k) ≅
      unitObj k) := by
  rintro ⟨e⟩
  have : Nontrivial (unitObj k (0, 1)) := by
    have := (nontrivial_shift_unitObj_iff k 0 1 (0, 1)).2 (by simp)
    exact (Pi.isoApp e (0, 1)).toLinearEquiv.toEquiv.symm.nontrivial
  exact not_subsingleton (unitObj k (0, 1)) (inferInstanceAs (Subsingleton (Fin 0 → k)))

end RT.Witnesses.CategoryTheory.Presentable.DGCategory.Graded
