/-
The linear maps of gluings between the spaces of simply labelled surfaces.
-/
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.ArcFamily
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueMor
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.GlueUnion
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Handle.Linear
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Labels.Glue
import Canon.TensorCat.ExtendedModularFunctor.Proofs.Union.Fields

/-!
# The linear maps of gluings

A field theory gives a linear map to the gluing morphism of every pairing of the labels of two
glued circles.  In a theory that respects evaluations it depends linearly on the pairing, and it
commutes with the maps of compatible morphisms of surfaces.

## Main definitions

* `BordismPresentation.ModularFunctor.GraphTheory.glueMap G l p q c`: the map of a gluing.

## Main results

* `BordismPresentation.ModularFunctor.RespectsEval.sum_smul_map_glueMor_eq_zero`.
* `BordismPresentation.ModularFunctor.GraphTheory.glueMap_smul`, `glueMap_natural`,
  `glueMap_union`.
-/

open scoped Manifold ContDiff
open BordismB BordismB.ParametrizedSurface CategoryTheory MonoidalCategory DGGPR DGGPR.Spanning
open TensorCat
open scoped TensorProduct

noncomputable section

universe v u

namespace BordismPresentation.ModularFunctor

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]

omit [Linear ℂ C] [MonoidalLinear ℂ C] in
/-- The mate is additive. -/
theorem mate_add {p q : C} (c d : q ⊗ p ⟶ 𝟙_ C) : mate (c + d) = mate c + mate d := by
  simp [mate, tensorRightHomEquiv, Preadditive.comp_add, Preadditive.add_comp,
    MonoidalPreadditive.add_whiskerRight]

/-- The mate commutes with scalars. -/
theorem mate_smul {p q : C} (z : ℂ) (c : q ⊗ p ⟶ 𝟙_ C) : mate (z • c) = z • mate c := by
  simp [mate, tensorRightHomEquiv, MonoidalLinear.smul_whiskerRight]

/-- The mate as a linear map. -/
def mateHom (p q : C) : (q ⊗ p ⟶ 𝟙_ C) →ₗ[ℂ] (q ⟶ pᘁ) where
  toFun := mate
  map_add' := mate_add
  map_smul' := mate_smul

variable [BraidedCategory C] {θ : 𝟭 C ≅ 𝟭 C} {Th : GraphTheory C} {S T : ParametrizedSurface}
  {a b : S.index}

/-- **Linearity.**  A linear relation between pairings holds between the maps of their gluing
morphisms. -/
theorem RespectsEval.sum_smul_map_glueMor_eq_zero (h : RespectsEval θ Th) (G : Gluing S a b T)
    {lS : S.index → C} {l : T.index → C} {p q : C} (ha : lS a = p) (hb : lS b = q)
    (hl : ∀ j, lS (G.keep j) = l j) {ι : Type} [Fintype ι] (z : ι → ℂ)
    (c : ι → (q ⊗ p ⟶ 𝟙_ C)) (hsum : ∑ i, z i • c i = 0)
    (x : Th.functor.obj ⟨(model S).decorate lS⟩) :
    ∑ i, z i • Th.functor.map (glueMor G ha hb hl (c i)) x = 0 := by
  obtain ⟨Y, B, r, hr⟩ := exists_isHandleMap (swapGluing G) (model S)
  choose W hψ hW using fun i => exists_isHandle hr hb ha hl (mate (c i))
  let Q := cylinderMor Y (model T) (Morphism.id T) l
  have hm : ∀ i, glueMor G ha hb hl (c i) = Cob.homMk (S := (⟨(model S).decorate lS⟩ :
      Cob (cobordismLaws C))) (T := ⟨Y.decorate l⟩) (W i) (hW i).isAdmissible ≫ Q := fun i => by
    rw [← glueMor_eq G ha hb hl (c i) (hW i)]
    show cylinderMor _ _ _ _ ≫ _ ≫ _ = _
    rw [cylinderMor_id]
    exact Category.id_comp _
  have h0 := h.sum_smul_map_eq_zero z
    (by simp [RibbonDiagramB.ends]) (?_ : ∑ i, z i • RibbonDiagramB.eval θ
      (RibbonDiagramB.coupon (.of (q, true)) (.of (p, false)) (mate (c i))) = 0)
    (hr.isCubeFamily hψ) (fun i => (hW i).isAdmissible) x
  · refine (Finset.sum_congr rfl fun i _ => ?_).trans (((map_sum (Th.functor.map Q).hom.hom _
      _).symm.trans (congrArg (Th.functor.map Q).hom.hom h0)).trans (map_zero _))
    rw [hm i]
    exact (congrArg (fun φ : Th.functor.obj (⟨(model S).decorate lS⟩ : Cob (cobordismLaws C)) ⟶
      Th.functor.obj ⟨(model T).decorate l⟩ => z i • φ x) (Th.functor.map_comp _ Q)).trans
        (map_smul (Th.functor.map Q).hom.hom _ _).symm
  · have h2 := congrArg (mateHom p q) hsum
    rw [map_sum, map_zero] at h2
    exact (Finset.sum_congr rfl fun i _ => (map_smul (mateHom p q) (z i) (c i)).symm).trans h2

namespace GraphTheory

variable (Th : GraphTheory C)

/-- The map of a gluing of two circles with the labels `p`, `q` for a pairing of them. -/
def glueMap (G : Gluing S a b T) (l : T.index → SimpleClass C) (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C) : Th.space S (glueLab G p q l) →ₗ[ℂ] Th.space T l :=
  (Th.functor.map (glueMor G (congrArg SimpleClass.out (Labels.glueLab_fst G p q l))
    (congrArg SimpleClass.out (Labels.glueLab_snd G p q l))
    (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q l j)) c)).hom.hom

/-- It is homogeneous in the pairing. -/
theorem glueMap_smul (h : RespectsEval θ Th) (G : Gluing S a b T) (l : T.index → SimpleClass C)
    (p q : SimpleClass C) (z : ℂ) (c : q.out ⊗ p.out ⟶ 𝟙_ C) :
    Th.glueMap G l p q (z • c) = z • Th.glueMap G l p q c := by
  refine LinearMap.ext fun x => ?_
  have h0 := h.sum_smul_map_glueMor_eq_zero G
    (congrArg SimpleClass.out (Labels.glueLab_fst G p q l))
    (congrArg SimpleClass.out (Labels.glueLab_snd G p q l))
    (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q l j)) ![1, -z] ![z • c, c]
    (by simp [Fin.sum_univ_two]) x
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_smul, neg_smul,
    ← sub_eq_add_neg, sub_eq_zero] at h0
  exact h0

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- **Naturality.**  Compatible morphisms of surfaces of one weight commute with the maps of
gluings. -/
theorem glueMap_natural {S' T' : ParametrizedSurface} {a' b' : S'.index} (G : Gluing S a b T)
    (G' : Gluing S' a' b' T') {f : Morphism S S'} {g : Morphism T T'}
    {hf : S.surface.carrier ≃ₜ S'.surface.carrier} {hg : T.surface.carrier ≃ₜ T'.surface.carrier}
    (hfr : f.IsRepresentedBy hf) (hgr : g.IsRepresentedBy hg)
    (hbody : ∀ x ∈ S.body, hg (G.toFun x) = G'.toFun (hf x)) (hfa : f.perm a = a')
    (hfb : f.perm b = b') (hkeep : ∀ j, f.perm (G.keep j) = G'.keep (g.perm j))
    (hweight : g.weight = f.weight) (l : T'.index → SimpleClass C) (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (hl : glueLab G p q (fun j => l (g.perm j)) = fun j => glueLab G' p q l (f.perm j))
    (x : Th.space S (glueLab G p q fun j => l (g.perm j))) :
    Th.spaceMap g l (Th.glueMap G _ p q c x) =
      Th.glueMap G' l p q c (Th.spaceMap f _ (congrLab (Th.space S) hl x)) := by
  rw [Th.congrLab_space hl x]
  have key : ∀ {L : S.index → SimpleClass C} (e : L = fun j => glueLab G' p q l (f.perm j))
      (ha : (L a).out = p.out) (hb : (L b).out = q.out)
      (hj : ∀ j, (L (G.keep j)).out = (l (g.perm j)).out),
      glueMor G (lS := fun i => (L i).out) (l := fun j => (l (g.perm j)).out) ha hb hj c ≫
          cylinderMor (model T) (model T') g (fun j => (l j).out) =
        eqToHom (congrArg (labelObj S) e) ≫
          cylinderMor (model S) (model S') f (fun i => (glueLab G' p q l i).out) ≫
          glueMor G' (congrArg SimpleClass.out (Labels.glueLab_fst G' p q l))
            (congrArg SimpleClass.out (Labels.glueLab_snd G' p q l))
            (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G' p q l j)) c := by
    rintro _ rfl ha hb hj
    rw [eqToHom_refl]
    refine ((Category.id_comp _).trans ?_).symm
    exact glueMor_natural G G' hfr hgr hbody hfa hfb hkeep hweight
      (lS' := fun i => (glueLab G' p q l i).out) (l' := fun j => (l j).out) _ _ _ c
  have h := congrArg (fun φ => Th.functor.map φ x) (key hl
    (congrArg SimpleClass.out (Labels.glueLab_fst G p q _))
    (congrArg SimpleClass.out (Labels.glueLab_snd G p q _))
    fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q _ j))
  have e : ∀ {A B D : Cob (cobordismLaws C)} (φ : A ⟶ B) (ψ : B ⟶ D) (y : Th.functor.obj A),
      Th.functor.map (φ ≫ ψ) y = Th.functor.map ψ (Th.functor.map φ y) := fun φ ψ y => by
    rw [Functor.map_comp]
    rfl
  exact ((e _ _ x).symm.trans h).trans ((e _ _ x).trans (e _ _ _))

omit [Preadditive C] [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C]
  [BraidedCategory C] in
/-- The functor takes a map into one factor of a product to a map into that factor. -/
theorem map_triangle_δ {A A' B W W' W'' : Cob (cobordismLaws C)} (e : W ⟶ W')
    (u' : W' ⟶ A' ⊗ B) (i : W ⟶ W'') (u : W'' ⟶ A ⊗ B) (a : A ⟶ A')
    (h : e ≫ u' = i ≫ u ≫ (a ⊗ₘ 𝟙 B)) :
    Th.functor.map e ≫ Th.functor.map u' ≫ (Th.monoidal.μIso A' B).inv =
      Th.functor.map i ≫ (Th.functor.map u ≫ (Th.monoidal.μIso A B).inv) ≫
        (Th.functor.map a ⊗ₘ 𝟙 (Th.functor.obj B)) := by
  let := Th.monoidal.toOplaxMonoidal
  change _ ≫ _ ≫ Functor.OplaxMonoidal.δ Th.functor _ _ =
    _ ≫ (_ ≫ Functor.OplaxMonoidal.δ Th.functor _ _) ≫ _
  rw [← Functor.map_comp_assoc, h, Functor.map_comp, Functor.map_comp, Category.assoc,
    Category.assoc, Category.assoc, ← CategoryTheory.Functor.map_id,
    Functor.OplaxMonoidal.δ_natural]

omit [Linear ℂ C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C] in
/-- **Gluing commutes with disjoint union.** -/
theorem glueMap_union {S' X X' : ParametrizedSurface} {a b : S.index} (G : Gluing S a b S')
    (P : Union S T X) (P' : Union S' T X')
    (G' : Gluing X (P.indexEquiv.symm (.inl a)) (P.indexEquiv.symm (.inl b)) X')
    (hfun : ∀ x ∈ X.body, P'.homeo (G'.toFun x) = Sum.map G.toFun id (P.homeo x))
    (hkeep : ∀ k, P.indexEquiv (G'.keep k) = Sum.map G.keep id (P'.indexEquiv k))
    (l : S'.index → SimpleClass C) (m : T.index → SimpleClass C) (p q : SimpleClass C)
    (c : q.out ⊗ p.out ⟶ 𝟙_ C)
    (hl : glueLab G' p q (unionLab P' l m) = unionLab P (glueLab G p q l) m)
    (x : Th.space X (glueLab G' p q (unionLab P' l m))) :
    Th.unionIso P' l m (Th.glueMap G' _ p q c x) =
      TensorProduct.map (Th.glueMap G l p q c) LinearMap.id
        (Th.unionIso P _ m (congrLab (Th.space X) hl x)) := by
  rw [Th.congrLab_space hl x]
  have key : ∀ {L : X.index → SimpleClass C} (e : L = unionLab P (glueLab G p q l) m)
      (ha : (L (P.indexEquiv.symm (.inl a))).out = p.out)
      (hb : (L (P.indexEquiv.symm (.inl b))).out = q.out)
      (hj : ∀ j, (L (G'.keep j)).out = (unionLab P' l m j).out),
      glueMor G' (lS := fun i => (L i).out) (l := fun j => (unionLab P' l m j).out) ha hb hj c ≫
          (unionObjIso P' l m).hom =
        eqToHom (congrArg (labelObj X) e) ≫ (unionObjIso P (glueLab G p q l) m).hom ≫
          (glueMor G (congrArg SimpleClass.out (Labels.glueLab_fst G p q l))
            (congrArg SimpleClass.out (Labels.glueLab_snd G p q l))
            (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G p q l j)) c ⊗ₘ
              𝟙 (labelObj T m)) := by
    rintro _ rfl ha hb hj
    rw [eqToHom_refl]
    refine Eq.trans ?_ (Category.id_comp _).symm
    exact glueClass_unionCob (G := swapGluing G) (G' := swapGluing G') hfun hkeep _
      (unionLab_out P (glueLab G p q l) m) (unionLab_out P' l m) _ _ (model S) (model S') (model T)
      (model X) (model X')
  have h := key hl (congrArg SimpleClass.out (Labels.glueLab_fst G' p q _))
    (congrArg SimpleClass.out (Labels.glueLab_snd G' p q _))
    (fun j => congrArg SimpleClass.out (Labels.glueLab_keep G' p q _ j))
  exact congrArg (fun φ => φ x) (Th.map_triangle_δ (glueMor G' _ _ _ c) _ _ _ _ h)

end GraphTheory

end BordismPresentation.ModularFunctor

end
