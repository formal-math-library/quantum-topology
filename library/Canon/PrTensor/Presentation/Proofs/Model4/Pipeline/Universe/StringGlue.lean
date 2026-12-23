import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.StringComparison
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Gluing strings along the first direction

Over one point, strings of length `1` on `[a + 1]` are, over their ends, pairs of strings on `[a]`
and on `[1]` with an isomorphism of their restrictions to the common point, and every such pair of
diagrams comes from one on `[a + 1]`.
-/

open CategoryTheory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon

namespace TensorMoritaDiagram

variable (P : TensorMoritaDiagram)

/-- Restrictions in the two simplicial directions commute. -/
theorem restrB_restrA {m a a' b b' : ℕ} (f : (⦋a'⦌ : SimplexCategory) ⟶ ⦋a⦌)
    (g : (⦋b'⦌ : SimplexCategory) ⟶ ⦋b⦌) :
    P.restrB m a g ⋙ P.restrA m f b' = P.restrA m f b ⋙ P.restrB m a' g := by
  refine congrArg Cat.Hom.toFunctor ((P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans
    (P.map_comp _ _)))
  refine Prod.ext rfl (Prod.ext ?_ ?_)
  · exact (Category.id_comp f.op).trans (Category.comp_id f.op).symm
  · exact (Category.comp_id g.op).trans (Category.id_comp g.op).symm

/-- The last vertex of the front is the first vertex of the last edge. -/
theorem restrFront_restrLast (m a b : ℕ) :
    P.restrFront m a b ⋙ P.restrLast m a b = P.restrBack m a b ⋙ P.restrFirst m b := by
  refine congrArg Cat.Hom.toFunctor ((P.map_comp _ _).symm.trans ((congrArg P.map ?_).trans
    (P.map_comp _ _)))
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  exact congrArg Quiver.Hom.op (SimplicialSpace.frontIncl_comp_last a 1)

variable (a b : ℕ)

/-- Pairs of diagrams on `[a]` and on `[1]` with isomorphic middles. -/
abbrev GluingData : Type _ := CategoricalPullback (P.restrLast 1 a b) (P.restrFirst 1 b)

/-- The front and the last edge. -/
@[simps]
def glueFunctor : P.cat 1 (a + 1) b ⥤ P.GluingData a b where
  obj z := ⟨(P.restrFront 1 a b).obj z, (P.restrBack 1 a b).obj z,
    eqToIso (Functor.congr_obj (P.restrFront_restrLast 1 a b) z)⟩
  map u :=
    { fst := (P.restrFront 1 a b).map u
      snd := (P.restrBack 1 a b).map u
      w := by
        have := Functor.congr_hom (P.restrFront_restrLast 1 a b) u
        simp only [Functor.comp_map] at this
        simp [this] }

variable {P a}

/-- The ends of a pair with isomorphic middles. -/
@[simps]
def gluingEnd (h : P.IsStringDiagram) (a : ℕ) (i : Fin 2) :
    P.GluingData a 1 ⥤ P.GluingData a 0 where
  obj q := ⟨(P.restrB 1 a (SimplexCategory.δ i)).obj q.fst,
    (P.restrB 1 1 (SimplexCategory.δ i)).obj q.snd,
    eqToIso (Functor.congr_obj (P.restrB_restrA _ _) q.fst) ≪≫
      (P.restrB 1 0 (SimplexCategory.δ i)).mapIso q.iso ≪≫
      eqToIso (Functor.congr_obj (P.restrB_restrA _ _) q.snd).symm⟩
  map u :=
    { fst := (P.restrB 1 a (SimplexCategory.δ i)).map u.fst
      snd := (P.restrB 1 1 (SimplexCategory.δ i)).map u.snd
      w := (h.isThin 1 0 _ _).allEq _ _ }

/-- The ends of a glued string are glued. -/
theorem glueFunctor_gluingEnd (h : P.IsStringDiagram) (a : ℕ) (i : Fin 2) :
    P.restrB 1 (a + 1) (SimplexCategory.δ i) ⋙ P.glueFunctor a 0 =
      P.glueFunctor a 1 ⋙ gluingEnd h a i := by
  have h₁ := P.restrB_restrA (m := 1) (SimplicialSpace.frontIncl a 1) (SimplexCategory.δ i)
  have h₂ := P.restrB_restrA (m := 1) (SimplicialSpace.backIncl a 1) (SimplexCategory.δ i)
  refine CategoryTheory.Functor.ext (fun z ↦ ?_) fun _ _ _ ↦ CategoricalPullback.Hom.ext
    ((h.isThin 1 a _ _).allEq _ _) ((h.isThin 1 1 _ _).allEq _ _)
  have key : ∀ q q' : P.GluingData a 0, q.fst = q'.fst → q.snd = q'.snd → q = q' := by
    rintro ⟨x, y, e⟩ ⟨x', y', e'⟩ rfl rfl
    obtain rfl : e = e' := Iso.ext ((h.isThin 1 0 _ _).allEq _ _)
    rfl
  exact key _ _ (Functor.congr_obj h₁ z) (Functor.congr_obj h₂ z)

/-- The ends of strings of length `1` on `[a + 1]`, glued. -/
abbrev endsGlueFunctor (a : ℕ) : (∀ _ : Fin 2, P.cat 1 (a + 1) 0) ⥤ ∀ _ : Fin 2, P.GluingData a 0 :=
  Functor.pi' fun i ↦ Pi.eval _ i ⋙ P.glueFunctor a 0

/-- The ends of glued strings. -/
abbrev gluingEnds (h : P.IsStringDiagram) (a : ℕ) :
    P.GluingData a 1 ⥤ ∀ _ : Fin 2, P.GluingData a 0 :=
  Functor.pi' fun i ↦ gluingEnd h a i

theorem endsFunctor_endsGlueFunctor (h : P.IsStringDiagram) (a : ℕ) :
    P.endsFunctor 1 (a + 1) ⋙ endsGlueFunctor a = P.glueFunctor a 1 ⋙ gluingEnds h a :=
  Functor.pi_ext _ _ fun i ↦ glueFunctor_gluingEnd h a i

/-- Every pair of diagrams with isomorphic middles comes from a diagram. -/
theorem IsSegalDiagram.essSurj_glueFunctor (hs : P.IsSegalDiagram) (h : P.IsStringDiagram)
    (a : ℕ) : (P.glueFunctor a 0).EssSurj where
  mem_essImage q := by
    obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := hs.exists_glue q.fst q.snd ⟨q.iso⟩
    exact ⟨z, ⟨CategoricalPullback.mkIso e e' ((h.isThin 1 0 _ _).allEq _ _)⟩⟩

/-- Over their ends, strings of length `1` on `[a + 1]` are pairs with isomorphic middles. -/
theorem IsSegalDiagram.isCategoricalPullback_glue (hs : P.IsSegalDiagram)
    (h : P.IsStringDiagram) (a : ℕ) :
    IsCategoricalPullback (P.endsFunctor 1 (a + 1)) (P.glueFunctor a 1) (endsGlueFunctor a)
      (gluingEnds h a) (endsFunctor_endsGlueFunctor h a) where
  hom_ext u v _ hq :=
    hs.glue_hom_ext u v (congrArg CategoricalPullback.Hom.fst hq)
      (congrArg CategoricalPullback.Hom.snd hq)
  exists_hom f g u v _ := by
    have := h.isGroupoid_zero 1 (a + 1)
    have hfg : P.SameEnds f g := fun i ↦ ⟨@asIso _ _ _ _ _ (IsGroupoid.all_isIso (u i))⟩
    have key : ∀ {p p' q q' : P.cat 1 0 1} (e : p = q) (e' : p' = q') (s : p ⟶ p') (t : q ⟶ q'),
        s ≫ eqToHom e' = eqToHom e ≫ t → HEq s t := by
      rintro p p' q q' rfl rfl s t hst
      simpa using hst
    obtain ⟨w, hw, hw'⟩ := hs.exists_glue_hom hfg v.fst v.snd
      (key (Functor.congr_obj (P.restrFront_restrLast 1 a 1) f)
        (Functor.congr_obj (P.restrFront_restrLast 1 a 1) g) _ _ v.w)
    exact ⟨w, funext fun i ↦ (h.isThin 1 (a + 1) _ _).allEq _ _,
      CategoricalPullback.Hom.ext hw hw'⟩
  exists_obj z q e := by
    have hδ : P.restrA 1 (SimplexCategory.δ 1) 1 = P.restrFirst 1 1 :=
      congrArg (fun φ ↦ P.restrA 1 φ 1) (by ext i; fin_cases i; rfl)
    have := h.isGroupoid_zero 1 0
    let w : Fin 2 → P.cat 1 0 1 :=
      ![(P.restrA 1 (SimplexCategory.δ 0) 1).obj q.snd, (P.restrLast 1 a 1).obj q.fst]
    let ε : ∀ i : Fin 2, (P.restrA 1 (SimplexCategory.δ i) 1).obj q.snd ≅ w i :=
      Fin.cases (Iso.refl _)
        (Fin.cases (eqToIso (Functor.congr_obj hδ q.snd) ≪≫ q.iso.symm) (fun i ↦ i.elim0))
    obtain ⟨t, u, hu⟩ := hs.exists_lift q.snd w ε
    obtain ⟨hu₁, hu₂⟩ := hu 1
    have ht : (P.restrLast 1 a 1).obj q.fst = (P.restrFirst 1 1).obj t :=
      hu₁.symm.trans (Functor.congr_obj hδ t)
    let e' := fun i ↦ (Pi.eval _ i).mapIso e
    obtain ⟨f, s, s', hz, hm⟩ := hs.exists_glue_edge z q.fst t ht fun i ↦
      ⟨⟨((CategoricalPullback.π₁ _ _).mapIso (e' i)).symm⟩,
        ⟨(P.restrB 1 1 (SimplexCategory.δ i)).mapIso u.symm ≪≫
          ((CategoricalPullback.π₂ _ _).mapIso (e' i)).symm⟩⟩
    refine ⟨f, Pi.isoMk fun i ↦ (hz i).some, CategoricalPullback.mkIso s (s' ≪≫ u.symm) ?_,
      funext fun _ ↦ CategoricalPullback.Hom.ext ((h.isThin 1 a _ _).allEq _ _)
        ((h.isThin 1 1 _ _).allEq _ _)⟩
    have key : ∀ {p p' r r' x : P.cat 1 0 1} (hp : p = r) (hp' : p' = r') (α : p ⟶ p')
        (β : r ⟶ r') (γ : x ⟶ r') (ι : p' ≅ x), HEq α β → γ = ι.inv ≫ eqToHom hp' →
          ∀ (δ : r' ⟶ x), δ ≫ γ = 𝟙 r' → α ≫ ι.hom = eqToHom hp ≫ β ≫ δ := by
      rintro p p' r r' x rfl rfl α β γ ι hαβ hγ δ hδγ
      obtain rfl := eq_of_heq hαβ
      subst hγ
      simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at hδγ ⊢
      rw [← cancel_mono ι.inv, Category.assoc, Category.assoc, hδγ, Iso.hom_inv_id]
    have hu' : (P.restrFirst 1 1).map u.hom = q.iso.inv ≫ eqToHom ht := by
      have h₁ : HEq ((P.restrFirst 1 1).map u.hom)
          ((P.restrA 1 (SimplexCategory.δ 1) 1).map u.hom) :=
        congr_arg_heq (fun F : P.cat 1 1 1 ⥤ P.cat 1 0 1 ↦ F.map u.hom) hδ.symm
      have h₂ : HEq (ε 1).hom (q.iso.inv ≫ eqToHom ht) := by
        change HEq (eqToHom (Functor.congr_obj hδ q.snd) ≫ q.iso.inv) _
        exact (eqToHom_comp_heq _ _).trans (comp_eqToHom_heq _ _).symm
      exact eq_of_heq ((h₁.trans hu₂).trans h₂)
    refine (key (Functor.congr_obj (P.restrFront_restrLast 1 a 1) f) ht _ _ _ q.iso hm hu'
      ((P.restrFirst 1 1).map u.inv) (by
        rw [← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id])).trans ?_
    exact congrArg (eqToHom _ ≫ ·) ((P.restrFirst 1 1).map_comp _ _).symm

end TensorMoritaDiagram

end BraidedDualizability.BrTensModel.Universe
