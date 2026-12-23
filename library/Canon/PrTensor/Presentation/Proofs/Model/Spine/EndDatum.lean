import Canon.PrTensor.Presentation.Proofs.Model.Collage

/-!
# Ends of two-point collages

An `EndDatum` packages what a collage on two points adds to its first point: a coded presentable
category for the edge, a coded monoidal category at the far point and the coherent actions of both
points on the edge. Unlike the collage itself it can be moved along an equality of first points.

## Main definitions

* `EndDatum`, with `EndDatum.ofCollage` and the action `EndDatum.leftAction`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k]

/-- An edge leaving the point of `V`: its category, the monoidal category at the far end and the
actions of both ends, with their coherence. -/
structure EndDatum (V : Collage k PUnit.{1}) where
  /-- The category of the edge. -/
  edge : PrCode k
  /-- The category of the end. -/
  last : PrCode k
  /-- The action of the first point. -/
  act : V.Cell PUnit.unit PUnit.unit le_rfl ⥤ edge.Obj ⥤ edge.Obj
  /-- The action of the end. -/
  ract : edge.Obj ⥤ last.Obj ⥤ edge.Obj
  /-- The product of the end. -/
  mul : last.Obj ⥤ last.Obj ⥤ last.Obj
  /-- The first action is cocontinuous in the edge. -/
  act_left : ∀ c, IsCocontinuousLinear k (act.obj c)
  /-- The first action is cocontinuous in the acting object. -/
  act_right : ∀ n, IsCocontinuousLinear k (act.flip.obj n)
  /-- The action of the end is cocontinuous in the acting object. -/
  ract_left : ∀ n, IsCocontinuousLinear k (ract.obj n)
  /-- The action of the end is cocontinuous in the edge. -/
  ract_right : ∀ t, IsCocontinuousLinear k (ract.flip.obj t)
  /-- The product of the end is cocontinuous in the second factor. -/
  mul_left : ∀ t, IsCocontinuousLinear k (mul.obj t)
  /-- The product of the end is cocontinuous in the first factor. -/
  mul_right : ∀ t, IsCocontinuousLinear k (mul.flip.obj t)
  /-- The unit of the end. -/
  unit : last.Obj
  /-- The unit of the first point acts trivially. -/
  actUnitor : act.obj (V.unit PUnit.unit) ≅ 𝟭 _
  /-- The unit of the end acts trivially. -/
  ractUnitor : ract.flip.obj unit ≅ 𝟭 _
  /-- The left unitor of the end. -/
  mulLeftUnitor : mul.obj unit ≅ 𝟭 _
  /-- The right unitor of the end. -/
  mulRightUnitor : mul.flip.obj unit ≅ 𝟭 _
  /-- The associator of the first action. -/
  actAssoc : ∀ c d n, (act.obj (V.mul le_rfl le_rfl c d)).obj n ≅
    (act.obj c).obj ((act.obj d).obj n)
  /-- The two actions commute. -/
  middle : ∀ c n t, (ract.obj ((act.obj c).obj n)).obj t ≅ (act.obj c).obj ((ract.obj n).obj t)
  /-- The associator of the action of the end. -/
  ractAssoc : ∀ n t t', (ract.obj ((ract.obj n).obj t)).obj t' ≅
    (ract.obj n).obj ((mul.obj t).obj t')
  /-- The associator of the end. -/
  mulAssoc : ∀ t t' t'', (mul.obj ((mul.obj t).obj t')).obj t'' ≅
    (mul.obj t).obj ((mul.obj t').obj t'')
  /-- `actAssoc` is natural in the first object. -/
  actAssoc_left : ∀ {c c'} (f : c ⟶ c') d n,
    (act.map (V.mulRight le_rfl le_rfl f d)).app n ≫ (actAssoc c' d n).hom =
      (actAssoc c d n).hom ≫ (act.map f).app ((act.obj d).obj n)
  /-- `actAssoc` is natural in the second object. -/
  actAssoc_middle : ∀ c {d d'} (g : d ⟶ d') n,
    (act.map (V.mulLeft le_rfl le_rfl c g)).app n ≫ (actAssoc c d' n).hom =
      (actAssoc c d n).hom ≫ (act.obj c).map ((act.map g).app n)
  /-- `actAssoc` is natural on the edge. -/
  actAssoc_right : ∀ c d {n n'} (e : n ⟶ n'),
    (act.obj (V.mul le_rfl le_rfl c d)).map e ≫ (actAssoc c d n').hom =
      (actAssoc c d n).hom ≫ (act.obj c).map ((act.obj d).map e)
  /-- `middle` is natural in the object of the first point. -/
  middle_left : ∀ {c c'} (f : c ⟶ c') n t,
    (ract.map ((act.map f).app n)).app t ≫ (middle c' n t).hom =
      (middle c n t).hom ≫ (act.map f).app ((ract.obj n).obj t)
  /-- `middle` is natural on the edge. -/
  middle_middle : ∀ c {n n'} (g : n ⟶ n') t,
    (ract.map ((act.obj c).map g)).app t ≫ (middle c n' t).hom =
      (middle c n t).hom ≫ (act.obj c).map ((ract.map g).app t)
  /-- `middle` is natural in the object of the end. -/
  middle_right : ∀ c n {t t'} (e : t ⟶ t'),
    (ract.obj ((act.obj c).obj n)).map e ≫ (middle c n t').hom =
      (middle c n t).hom ≫ (act.obj c).map ((ract.obj n).map e)
  /-- `ractAssoc` is natural on the edge. -/
  ractAssoc_left : ∀ {n n'} (f : n ⟶ n') t t',
    (ract.map ((ract.map f).app t)).app t' ≫ (ractAssoc n' t t').hom =
      (ractAssoc n t t').hom ≫ (ract.map f).app ((mul.obj t).obj t')
  /-- `ractAssoc` is natural in the first object of the end. -/
  ractAssoc_middle : ∀ n {t t'} (g : t ⟶ t') s,
    (ract.map ((ract.obj n).map g)).app s ≫ (ractAssoc n t' s).hom =
      (ractAssoc n t s).hom ≫ (ract.obj n).map ((mul.map g).app s)
  /-- `ractAssoc` is natural in the second object of the end. -/
  ractAssoc_right : ∀ n t {s s'} (e : s ⟶ s'),
    (ract.obj ((ract.obj n).obj t)).map e ≫ (ractAssoc n t s').hom =
      (ractAssoc n t s).hom ≫ (ract.obj n).map ((mul.obj t).map e)
  /-- `mulAssoc` is natural in the first factor. -/
  mulAssoc_left : ∀ {t t'} (f : t ⟶ t') r s,
    (mul.map ((mul.map f).app r)).app s ≫ (mulAssoc t' r s).hom =
      (mulAssoc t r s).hom ≫ (mul.map f).app ((mul.obj r).obj s)
  /-- `mulAssoc` is natural in the middle factor. -/
  mulAssoc_middle : ∀ t {r r'} (g : r ⟶ r') s,
    (mul.map ((mul.obj t).map g)).app s ≫ (mulAssoc t r' s).hom =
      (mulAssoc t r s).hom ≫ (mul.obj t).map ((mul.map g).app s)
  /-- `mulAssoc` is natural in the last factor. -/
  mulAssoc_right : ∀ t r {s s'} (e : s ⟶ s'),
    (mul.obj ((mul.obj t).obj r)).map e ≫ (mulAssoc t r s').hom =
      (mulAssoc t r s).hom ≫ (mul.obj t).map ((mul.obj r).map e)
  /-- Pentagon for three objects of the first point. -/
  pentagon_act : ∀ c d e n,
    (act.map (V.assoc le_rfl le_rfl le_rfl c d e).hom).app n ≫
        (actAssoc c (V.mul le_rfl le_rfl d e) n).hom ≫ (act.obj c).map (actAssoc d e n).hom =
      (actAssoc (V.mul le_rfl le_rfl c d) e n).hom ≫ (actAssoc c d ((act.obj e).obj n)).hom
  /-- Pentagon for two objects of the first point and one of the end. -/
  pentagon_actMiddle : ∀ c d n t,
    (ract.map (actAssoc c d n).hom).app t ≫ (middle c ((act.obj d).obj n) t).hom ≫
        (act.obj c).map (middle d n t).hom =
      (middle (V.mul le_rfl le_rfl c d) n t).hom ≫ (actAssoc c d ((ract.obj n).obj t)).hom
  /-- Pentagon for one object of the first point and two of the end. -/
  pentagon_middleRact : ∀ c n t t',
    (ract.map (middle c n t).hom).app t' ≫ (middle c ((ract.obj n).obj t) t').hom ≫
        (act.obj c).map (ractAssoc n t t').hom =
      (ractAssoc ((act.obj c).obj n) t t').hom ≫ (middle c n ((mul.obj t).obj t')).hom
  /-- Pentagon for three objects of the end. -/
  pentagon_ract : ∀ n t t' t'',
    (ract.map (ractAssoc n t t').hom).app t'' ≫ (ractAssoc n ((mul.obj t).obj t') t'').hom ≫
        (ract.obj n).map (mulAssoc t t' t'').hom =
      (ractAssoc ((ract.obj n).obj t) t' t'').hom ≫ (ractAssoc n t ((mul.obj t').obj t'')).hom
  /-- Pentagon for the product of the end. -/
  pentagon_mul : ∀ t r s q,
    (mul.map (mulAssoc t r s).hom).app q ≫ (mulAssoc t ((mul.obj r).obj s) q).hom ≫
        (mul.obj t).map (mulAssoc r s q).hom =
      (mulAssoc ((mul.obj t).obj r) s q).hom ≫ (mulAssoc t r ((mul.obj s).obj q)).hom
  /-- Triangle for the first action. -/
  triangle_act : ∀ c n,
    (actAssoc c (V.unit PUnit.unit) n).hom ≫ (act.obj c).map (actUnitor.hom.app n) =
      (act.map (V.ru le_rfl c).hom).app n
  /-- Triangle for the action of the end. -/
  triangle_ract : ∀ n t,
    (ractAssoc n unit t).hom ≫ (ract.obj n).map (mulLeftUnitor.hom.app t) =
      (ract.map (ractUnitor.hom.app n)).app t
  /-- `middle` at the unit of the end is given by the unitors. -/
  middle_unit : ∀ c n,
    (middle c n unit).hom ≫ (act.obj c).map (ractUnitor.hom.app n) =
      ractUnitor.hom.app ((act.obj c).obj n)
  /-- Triangle for the product of the end. -/
  triangle_mul : ∀ t s,
    (mulAssoc t unit s).hom ≫ (mul.obj t).map (mulLeftUnitor.hom.app s) =
      (mul.map (mulRightUnitor.hom.app t)).app s

namespace EndDatum

/-- The end datum read off from a collage on two points. -/
def ofCollage (K : Collage k (WithTop PUnit.{1})) :
    EndDatum (K.restrict (OrderHom.const PUnit.{1}
        ((PUnit.unit : PUnit.{1}) : WithTop PUnit))) where
  edge := K.hom (PUnit.unit : PUnit.{1}) ⊤ le_top
  last := K.hom ⊤ ⊤ le_rfl
  act := K.comp le_rfl le_top
  ract := K.comp le_top le_rfl
  mul := K.comp le_rfl le_rfl
  act_left := K.cocontinuous_left le_rfl le_top
  act_right := K.cocontinuous_right le_rfl le_top
  ract_left := K.cocontinuous_left le_top le_rfl
  ract_right := K.cocontinuous_right le_top le_rfl
  mul_left := K.cocontinuous_left le_rfl le_rfl
  mul_right := K.cocontinuous_right le_rfl le_rfl
  unit := K.unit ⊤
  actUnitor := K.leftUnitor le_top
  ractUnitor := K.rightUnitor le_top
  mulLeftUnitor := K.leftUnitor le_rfl
  mulRightUnitor := K.rightUnitor le_rfl
  actAssoc := K.assoc le_rfl le_rfl le_top
  middle := K.assoc le_rfl le_top le_rfl
  ractAssoc := K.assoc le_top le_rfl le_rfl
  mulAssoc := K.assoc le_rfl le_rfl le_rfl
  actAssoc_left f d n := K.assoc_naturality_left le_rfl le_rfl le_top f d n
  actAssoc_middle c _ _ g n := K.assoc_naturality_middle le_rfl le_rfl le_top c g n
  actAssoc_right c d _ _ e := K.assoc_naturality_right le_rfl le_rfl le_top c d e
  middle_left f n t := K.assoc_naturality_left le_rfl le_top le_rfl f n t
  middle_middle c _ _ g t := K.assoc_naturality_middle le_rfl le_top le_rfl c g t
  middle_right c n _ _ e := K.assoc_naturality_right le_rfl le_top le_rfl c n e
  ractAssoc_left f t t' := K.assoc_naturality_left le_top le_rfl le_rfl f t t'
  ractAssoc_middle n _ _ g s := K.assoc_naturality_middle le_top le_rfl le_rfl n g s
  ractAssoc_right n t _ _ e := K.assoc_naturality_right le_top le_rfl le_rfl n t e
  mulAssoc_left f r s := K.assoc_naturality_left le_rfl le_rfl le_rfl f r s
  mulAssoc_middle t _ _ g s := K.assoc_naturality_middle le_rfl le_rfl le_rfl t g s
  mulAssoc_right t r _ _ e := K.assoc_naturality_right le_rfl le_rfl le_rfl t r e
  pentagon_act := K.pentagon le_rfl le_rfl le_rfl le_top
  pentagon_actMiddle := K.pentagon le_rfl le_rfl le_top le_rfl
  pentagon_middleRact := K.pentagon le_rfl le_top le_rfl le_rfl
  pentagon_ract := K.pentagon le_top le_rfl le_rfl le_rfl
  pentagon_mul := K.pentagon le_rfl le_rfl le_rfl le_rfl
  triangle_act := K.triangle le_rfl le_top
  triangle_ract := K.triangle le_top le_rfl
  middle_unit := K.assoc_ru le_rfl le_top
  triangle_mul := K.triangle le_rfl le_rfl

variable {V : Collage k PUnit.{1}} (D : EndDatum V)

/-- At the unit of the first point the middle associator reduces to the left unitor. -/
theorem middle_actUnitor (n : D.edge.Obj) (t : D.last.Obj) :
    (D.middle (V.unit PUnit.unit) n t).hom ≫ D.actUnitor.hom.app ((D.ract.obj n).obj t) =
      (D.ract.map (D.actUnitor.hom.app n)).app t := by
  let U := V.unit PUnit.unit
  have inj : ∀ {x y : D.edge.Obj} {a b : x ⟶ y},
      (D.act.obj U).map a = (D.act.obj U).map b → a = b := fun {x y a b} e ↦ by
    have ha := D.actUnitor.hom.naturality a
    have hb := D.actUnitor.hom.naturality b
    rw [e] at ha
    exact (cancel_epi (D.actUnitor.hom.app x)).1 (ha.symm.trans hb)
  apply inj
  rw [← cancel_epi (D.middle U ((D.act.obj U).obj n) t).hom,
    ← cancel_epi ((D.ract.map (D.actAssoc U U n).hom).app t)]
  simp only [Functor.map_comp]
  rw [reassoc_of% (D.pentagon_actMiddle U U n t), D.triangle_act U ((D.ract.obj n).obj t),
    ← D.middle_left, ← D.middle_middle U (D.actUnitor.hom.app n) t, ← NatTrans.comp_app_assoc,
    ← Functor.map_comp, D.triangle_act U n]
  rfl

section Views

attribute [local instance] Collage.monoidal

/-- The edge as a left module category over the first point. -/
@[implicit_reducible]
def leftAction : MonoidalLeftAction (V.Cell PUnit.unit PUnit.unit le_rfl) D.edge.Obj :=
  letI : MonoidalLeftActionStruct (V.Cell PUnit.unit PUnit.unit le_rfl) D.edge.Obj :=
    { actionObj := fun c n ↦ (D.act.obj c).obj n
      actionHomLeft := fun f n ↦ (D.act.map f).app n
      actionHomRight := fun c _ _ g ↦ (D.act.obj c).map g
      actionAssocIso := fun c c' n ↦ D.actAssoc c c' n
      actionUnitIso := fun n ↦ D.actUnitor.app n }
  { actionHomRight_id := fun c n ↦ (D.act.obj c).map_id n
    id_actionHomLeft := fun c n ↦ (NatTrans.congr_app (D.act.map_id c) n).trans rfl
    actionHom_def := fun _ _ ↦ rfl
    actionHom_comp := fun {c c' c'' n n' n''} f₁ f₂ g₁ g₂ ↦ by
      change (D.act.map (f₁ ≫ f₂)).app n ≫ (D.act.obj c'').map (g₁ ≫ g₂) =
        ((D.act.map f₁).app n ≫ (D.act.obj c').map g₁) ≫
          (D.act.map f₂).app n' ≫ (D.act.obj c'').map g₂
      simp
    actionAssocIso_hom_naturality := fun {c₁ c₂ c₃ c₄ n₁ n₂} f g e ↦ by
      change ((D.act.map (V.mulRight _ _ f c₃ ≫ V.mulLeft _ _ c₂ g)).app n₁ ≫
        (D.act.obj (V.mul _ _ c₂ c₄)).map e) ≫ (D.actAssoc c₂ c₄ n₂).hom =
          (D.actAssoc c₁ c₃ n₁).hom ≫ (D.act.map f).app _ ≫
            (D.act.obj c₂).map ((D.act.map g).app n₁ ≫ (D.act.obj c₄).map e)
      simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
      rw [D.actAssoc_right, reassoc_of% (D.actAssoc_middle c₂ g n₁),
        reassoc_of% (D.actAssoc_left f c₃ n₁)]
    actionUnitIso_hom_naturality := fun f ↦ (D.actUnitor.hom.naturality f).symm
    whiskerLeft_actionHomLeft := fun c _ _ f n ↦ by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact D.actAssoc_middle c f n
    whiskerRight_actionHomLeft := fun c f n ↦ by
      rw [← Category.assoc, Iso.eq_comp_inv]
      exact D.actAssoc_left f c n
    associator_actionHom := fun c₁ c₂ c₃ n ↦ D.pentagon_act c₁ c₂ c₃ n
    leftUnitor_actionHom := fun c n ↦ by
      change (D.act.map (V.lu le_rfl c).hom).app n =
        (D.actAssoc (V.unit PUnit.unit) c n).hom ≫ D.actUnitor.hom.app ((D.act.obj c).obj n)
      have inj : ∀ {x y : D.edge.Obj} {a b : x ⟶ y}, (D.act.obj (V.unit PUnit.unit)).map a =
          (D.act.obj (V.unit PUnit.unit)).map b → a = b := fun {x y a b} e ↦ by
        have ha := D.actUnitor.hom.naturality a
        have hb := D.actUnitor.hom.naturality b
        rw [e] at ha
        exact (cancel_epi (D.actUnitor.hom.app x)).1 (ha.symm.trans hb)
      let U := V.unit PUnit.unit
      apply inj
      rw [← cancel_epi (D.actAssoc U (V.mul le_rfl le_rfl U c) n).hom,
        ← cancel_epi ((D.act.map (V.assoc le_rfl le_rfl le_rfl U U c).hom).app n)]
      rw [← D.actAssoc_middle U (V.lu le_rfl c).hom n, ← NatTrans.comp_app_assoc,
        ← Functor.map_comp]
      simp only [Functor.map_comp]
      rw [reassoc_of% (D.pentagon_act U U c n), D.triangle_act U _, ← D.actAssoc_left,
        ← Functor.map_comp]
      exact congrArg (fun t ↦ (D.act.map t).app n ≫ (D.actAssoc U c n).hom)
        (V.triangle le_rfl le_rfl U c)
    rightUnitor_actionHom := fun c n ↦ (D.triangle_act c n).symm }

end Views

end EndDatum

end BraidedDualizability.TensModel

end
