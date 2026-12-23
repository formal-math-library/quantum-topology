import Canon.Published2.FamilyLoops
import Mathlib.CategoryTheory.Yoneda

/-!
# Tests for loops in a presheaf of families
-/

namespace Published2.FamilyLoops.Sanity

open CategoryTheory Opposite
open scoped unitInterval

universe u

/-- Loops in the presheaf of maps to a space are maps to the loop space. -/
theorem nonempty_loops_yoneda_iso (X : TopCat.{0}) (x : X) (q : ℕ) :
    Nonempty (loops (yoneda.obj X) (TopCat.ofHom (.const _ x)) q ≅
      yoneda.obj (TopCat.of (GenLoop (Fin q) X x))) := by
  refine ⟨NatIso.ofComponents (fun P => Equiv.toIso
    { toFun := fun s => TopCat.ofHom ⟨fun p => ⟨s.family.hom.curry p, fun y hy =>
          ConcreteCategory.congr_hom s.restrict_boundary (p, ⟨y, hy⟩)⟩,
        s.family.hom.curry.continuous.subtype_mk _⟩
      invFun := fun f => ⟨TopCat.ofHom (ContinuousMap.uncurry
          ⟨fun p => (f.hom p).1, continuous_subtype_val.comp f.hom.continuous⟩),
        ConcreteCategory.hom_ext _ _ fun y => (f.hom y.1).2 y.2 y.2.2⟩
      left_inv := fun s => LoopFamily.ext (ConcreteCategory.hom_ext _ _ fun _ => rfl)
      right_inv := fun f => ConcreteCategory.hom_ext _ _ fun _ => rfl }) ?_⟩
  intro P Q f
  ext s
  rfl

/-- The identity path of the interval is not a loop. -/
theorem family_ne_snd (s : LoopFamily (yoneda.obj (TopCat.of I)) (TopCat.ofHom (.const _ 0)) 1
    (TopCat.of PUnit)) : ∃ t : I, s.family.hom (PUnit.unit, fun _ => t) ≠ t :=
  ⟨1, fun h => zero_ne_one ((ConcreteCategory.congr_hom s.restrict_boundary
    (PUnit.unit, ⟨fun _ => 1, 0, .inr rfl⟩)).symm.trans h)⟩

/-- Loops of dimension zero are the families themselves, if there is only one family over the empty
space. -/
theorem nonempty_loops_zero_iso (F : TopCat.{0}ᵒᵖ ⥤ Type u)
    (hF : ∀ E : TopCat.{0}, IsEmpty E → Subsingleton (F.obj (op E)))
    (b : F.obj (op (TopCat.of PUnit))) : Nonempty (loops F b 0 ≅ F) := by
  let e (P : TopCat.{0}) : TopCat.of (P × (Fin 0 → I)) ≅ P := TopCat.isoOfHomeo
    (Homeomorph.prodUnique P (Fin 0 → I))
  have hE (P : TopCat.{0}) : IsEmpty (TopCat.of (P × Cube.boundary (Fin 0))) :=
    ⟨fun y => y.2.2.choose.elim0⟩
  have hi {A B : TopCat.{0}} (i : A ≅ B) (t : F.obj (op A)) :
      F.map i.hom.op (F.map i.inv.op t) = t := by
    rw [← Functor.map_comp_apply, ← op_comp, Iso.hom_inv_id, op_id, Functor.map_id_apply]
  refine ⟨NatIso.ofComponents (fun P => Equiv.toIso
    { toFun := fun s => F.map (e P.unop).inv.op s.family
      invFun := fun s => ⟨F.map (e P.unop).hom.op s, (hF _ (hE _)).elim _ _⟩
      left_inv := fun s => LoopFamily.ext (hi (e P.unop) _)
      right_inv := fun s => hi (e P.unop).symm s }) ?_⟩
  intro P Q f
  ext s
  have h := F.map_comp_apply (e P.unop).inv.op f s.family
  exact (F.map_comp_apply _ _ _).symm.trans h

variable {F G H : TopCat.{0}ᵒᵖ ⥤ Type u} {b : F.obj (op (TopCat.of PUnit))}

/-- The identity induces the identity. -/
theorem loopsMap_id (q : ℕ) : loopsMap (𝟙 F) (b := b) rfl q = 𝟙 _ :=
  rfl

/-- A composition induces the composition. -/
theorem loopsMap_comp (η : F ⟶ G) (θ : G ⟶ H) (q : ℕ) :
    loopsMap (η ≫ θ) (b := b) rfl q = loopsMap η rfl q ≫ loopsMap θ rfl q :=
  rfl

/-- A continuous map acts on loops by composition. -/
theorem loopsMap_yoneda {X Y : TopCat.{0}} (f : X ⟶ Y) (x : X) (q : ℕ) (P : TopCat.{0})
    (s : LoopFamily (yoneda.obj X) (TopCat.ofHom (.const _ x)) q P) (y : P × (Fin q → I)) :
    ((loopsMap (yoneda.map f) rfl q).app (op P) s).family.hom y = f (s.family.hom y) :=
  rfl

end Published2.FamilyLoops.Sanity
