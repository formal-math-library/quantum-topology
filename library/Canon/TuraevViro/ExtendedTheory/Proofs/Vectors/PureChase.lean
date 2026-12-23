/-
Vectors at pure tensors: the identities behind the comparison of the vectors of sentences.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Pieces.LinearSystem

open CategoryTheory Bicategory
open CategoryTheory.FinSemisimpleLinCat CategoryTheory.FinSemisimpleLinCat.DeligneSymMonBicat

universe w v u'

noncomputable section

namespace ShortProofs.TuraevViroExtended.Pieces

/-- A natural comparison, after a change of the object. -/
theorem shift_chase {M M' N N' : Type*} [Category M] [Category M'] [Category N] [Category N']
    (E : M ⥤ N) (E' : M' ⥤ N') (R : M' ⥤ M) (R' : N' ⥤ N) (n : R ⋙ E ⟶ E' ⋙ R')
    {w' w : M'} {r' r : M} {o : N} {q : N'} (j : w' ≅ w) (j₂ : r' ≅ r) {e : R.obj w' ≅ r'}
    {e' : R.obj w ≅ r} (h₁ : e ≪≫ j₂ = R.mapIso j ≪≫ e') {f : E.obj r' ⟶ o}
    {g : E'.obj w' ⟶ q} {g' : R'.obj q ⟶ o} (h₂ : E.map e.hom ≫ f = n.app w' ≫ R'.map g ≫ g') :
    E.map e'.hom ≫ E.map j₂.inv ≫ f = n.app w ≫ R'.map (E'.map j.inv ≫ g) ≫ g' := by
  have h₃ : e'.hom ≫ j₂.inv = R.map j.inv ≫ e.hom := by
    rw [Iso.comp_inv_eq, Category.assoc]
    exact ((congrArg (R.map j.inv ≫ ·) (congrArg Iso.hom h₁)).trans
      ((R.mapIso j).inv_hom_id_assoc e'.hom)).symm
  have h₄ := n.naturality j.inv
  simp only [Functor.comp_map] at h₄
  rw [← Functor.map_comp_assoc, h₃, Functor.map_comp_assoc, h₂, reassoc_of% h₄, Functor.map_comp,
    Category.assoc]

/-- A natural comparison at a value of the second functor, after a change of the object. -/
theorem shift_chase_one {M M' N N' : Type*} [Category M] [Category M'] [Category N] [Category N']
    (E : M ⥤ N) (E' : M' ⥤ N') (R : M' ⥤ M) (R' : N' ⥤ N) (n : R ⋙ E ⟶ E' ⋙ R')
    {w' w : M'} {r : M} {q : N'} (j : w' ≅ w) {e : R.obj w' ≅ r} {e' : R.obj w ≅ r}
    (h₁ : e = R.mapIso j ≪≫ e') {g : E'.obj w' ⟶ q} {g' : R'.obj q ⟶ E.obj r}
    (h₂ : E.map e.hom = n.app w' ≫ R'.map g ≫ g') :
    E.map e'.hom = n.app w ≫ R'.map (E'.map j.inv ≫ g) ≫ g' := by
  have h := shift_chase E E' R R' n j (Iso.refl r) ((Iso.trans_refl e).trans h₁) (f := 𝟙 _)
    ((Category.comp_id _).trans h₂)
  rwa [Iso.refl_inv, E.map_id, Category.comp_id, Category.comp_id] at h

/-- A comparison natural in a map, after isomorphisms of the two objects. -/
theorem conj_chase {M N : Type*} [Category M] [Category N] (E : M ⥤ N) {p p' q q' : M} (e : p ≅ q)
    (e' : p' ≅ q') {f : q ⟶ q'} (f' : p ⟶ p') (h₁ : f' ≫ e'.hom = e.hom ≫ f) {o o' : N}
    {t : E.obj p ⟶ o} {t' : E.obj p' ⟶ o'} {g : o ⟶ o'} (h : E.map f' ≫ t' = t ≫ g) :
    E.map f ≫ E.map e'.inv ≫ t' = (E.map e.inv ≫ t) ≫ g := by
  have h₂ : f ≫ e'.inv = e.inv ≫ f' := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc, h₂, Functor.map_comp_assoc, h, Category.assoc]

variable {k : Type w} [Field k] (V : DeligneSymMonBicat.{w, v, u'} k)
  {M : Type*} [Category M] {C D C₁ C₂ C₃ C₄ : FinSemisimpleLinCat.{w, v, u'} k}

/-- A vector of a tensor product of functors, compared with the product of two vectors. -/
theorem union_chase (S : C₁ ⟶ C₃) (T : C₂ ⟶ C₄) (E : M ⥤ V.monoidal.tensorObj C₃ C₄)
    {r s t : M} (f : r ⟶ s) (e : t ≅ s) {x x₁ : C₁} {x' x₁' : C₂} {y y₁ z : C₃} {y' y₁' z' : C₄}
    (p' : E.obj r ≅ V.box.pure y y') (q : E.obj s ≅ V.box.pure z z')
    {w : V.monoidal.tensorObj C₁ C₂} (p : w ≅ V.box.pure x x')
    (n : E.obj t ⟶ (V.monoidal.tensorHom S T).functor.obj w)
    (g : y ⟶ z) (g' : y' ⟶ z') (l : z ⟶ S.functor.obj x) (l' : z' ⟶ T.functor.obj x')
    (κ : x ≅ x₁) (κ' : x' ≅ x₁') (μ : y ≅ y₁) (μ' : y' ≅ y₁')
    (h₁ : E.map e.hom ≫ q.hom ≫ V.box.pureHom l l' =
      n ≫ (V.monoidal.tensorHom S T).functor.map p.hom ≫ (V.box.mapPure S T x x').hom)
    (h₂ : E.map f ≫ q.hom = p'.hom ≫ V.box.pureHom g g') :
    (p' ≪≫ V.pureIso μ μ').inv ≫ E.map (f ≫ e.inv) ≫ n ≫
        (V.monoidal.tensorHom S T).functor.map (p ≪≫ V.pureIso κ κ').hom =
      V.box.pureHom (μ.inv ≫ g ≫ l ≫ S.functor.map κ.hom)
        (μ'.inv ≫ g' ≫ l' ≫ T.functor.map κ'.hom) ≫ (V.box.mapPure S T x₁ x₁').inv := by
  have h₃ : (V.monoidal.tensorHom S T).functor.map (V.box.pureHom κ.hom κ'.hom) ≫
      (V.box.mapPure S T x₁ x₁').hom = (V.box.mapPure S T x x').hom ≫
        V.box.pureHom (S.functor.map κ.hom) (T.functor.map κ'.hom) := V.mapPure_natural S T _ _
  have h₄ : E.map e.inv ≫ n ≫ (V.monoidal.tensorHom S T).functor.map p.hom =
      q.hom ≫ V.box.pureHom l l' ≫ (V.box.mapPure S T x x').inv := by
    rw [← Functor.mapIso_inv, Iso.inv_comp_eq, ← cancel_mono (V.box.mapPure S T x x').hom]
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.mapIso_hom]
    exact h₁.symm
  have h₅ : (V.box.mapPure S T x x').inv ≫
      (V.monoidal.tensorHom S T).functor.map (V.box.pureHom κ.hom κ'.hom) =
        V.box.pureHom (S.functor.map κ.hom) (T.functor.map κ'.hom) ≫
          (V.box.mapPure S T x₁ x₁').inv := by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← h₃, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₆ : (p' ≪≫ V.pureIso μ μ').inv = V.box.pureHom μ.inv μ'.inv ≫ p'.inv := rfl
  have h₇ : (p ≪≫ V.pureIso κ κ').hom = p.hom ≫ V.box.pureHom κ.hom κ'.hom := rfl
  rw [h₆, h₇, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% h₄,
    h₅, reassoc_of% h₂, Iso.inv_hom_id_assoc, V.box.pureHom_comp, V.box.pureHom_comp,
    V.box.pureHom_comp]
  simp only [Category.assoc]

/-- The exchange of a pure tensor, after a change of the two objects. -/
theorem braid_chase (E : M ⥤ V.monoidal.tensorObj D C) {r s : M} (e : r ≅ s) {x x' : C} {y y' : D}
    {w : V.monoidal.tensorObj C D} (p : E.obj s ≅ V.box.pure y x) (q : w ≅ V.box.pure x y)
    (n : E.obj r ⟶ (V.symmetric.braiding.bApp C D).functor.obj w)
    (h : E.map e.hom ≫ p.hom =
      n ≫ (V.symmetric.braiding.bApp C D).functor.map q.hom ≫ (V.braidPure x y).hom)
    (κ : x ≅ x') (μ : y ≅ y') :
    (p ≪≫ V.pureIso μ κ).inv ≫ E.map e.inv ≫ n ≫
        (V.symmetric.braiding.bApp C D).functor.map (q ≪≫ V.pureIso κ μ).hom =
      (V.braidPure x' y').inv := by
  have h₁ := V.braidPure_natural κ.hom μ.hom
  rw [Iso.inv_comp_eq, ← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    Iso.trans_hom, Iso.trans_hom, Functor.map_comp, Functor.mapIso_hom, reassoc_of% h,
    Category.assoc, Category.assoc]
  exact congrArg (fun f => n ≫ (V.symmetric.braiding.bApp C D).functor.map q.hom ≫ f) h₁

/-- The left unitor at a pure tensor, after a change of the object. -/
theorem leftUnitor_chase (E : M ⥤ C) {r s : M} (e : r ≅ s) {x' : C}
    {o : V.monoidal.tensorUnit.unit} {w : V.monoidal.tensorObj V.monoidal.tensorUnit.unit C}
    (q : w ≅ V.box.pure o (E.obj s)) (i : o ≅ V.unitObj)
    (n : E.obj r ⟶ (V.monoidal.tensorUnit.lApp C).functor.obj w)
    (h : E.map e.hom = n ≫ (V.monoidal.tensorUnit.lApp C).functor.map
      (q.hom ≫ (V.pureIso i (Iso.refl _)).hom) ≫ (V.leftPure (E.obj s)).hom) (κ : E.obj s ≅ x') :
    κ.inv ≫ E.map e.inv ≫ n ≫
        (V.monoidal.tensorUnit.lApp C).functor.map (q ≪≫ V.pureIso i κ).hom =
      (V.leftPure x').inv := by
  have h₁ := V.leftPure_natural κ.hom
  have h₂ : (V.pureIso i κ).hom =
      (V.pureIso i (Iso.refl _)).hom ≫ V.box.pureHom (𝟙 _) κ.hom := by
    refine Eq.trans ?_ (V.box.pureHom_comp _ _ _ _)
    exact congrArg₂ V.box.pureHom (Category.comp_id _).symm (Category.id_comp _).symm
  rw [Iso.inv_comp_eq, ← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    Functor.mapIso_hom, h, Iso.trans_hom, h₂, ← Category.assoc q.hom, Functor.map_comp,
    Category.assoc, Category.assoc, Category.assoc, h₁, Category.assoc]

/-- The associator at a pure tensor, after a change of the three objects. -/
theorem assoc_chase (E : M ⥤ V.monoidal.tensorObj C₁ (V.monoidal.tensorObj C₂ C₃)) {r s : M}
    (e : r ≅ s) {x x' : C₁} {y y' : C₂} {z z' : C₃} {w₁ : V.monoidal.tensorObj C₂ C₃}
    {w₂ : V.monoidal.tensorObj C₁ C₂} {w : V.monoidal.tensorObj (V.monoidal.tensorObj C₁ C₂) C₃}
    (p : E.obj s ≅ V.box.pure x w₁) (p' : w₁ ≅ V.box.pure y z)
    (q : w ≅ V.box.pure w₂ z) (q' : w₂ ≅ V.box.pure x y)
    (n : E.obj r ⟶ (V.monoidal.assocApp C₁ C₂ C₃).functor.obj w)
    (h : E.map e.hom ≫ p.hom ≫ (V.pureIso (Iso.refl x) p').hom =
      n ≫ (V.monoidal.assocApp C₁ C₂ C₃).functor.map (q.hom ≫ (V.pureIso q' (Iso.refl z)).hom) ≫
        (V.assocPure x y z).hom) (κ : x ≅ x') (μ : y ≅ y') (ν : z ≅ z') :
    (p ≪≫ V.pureIso κ (p' ≪≫ V.pureIso μ ν)).inv ≫ E.map e.inv ≫ n ≫
        (V.monoidal.assocApp C₁ C₂ C₃).functor.map
          (q ≪≫ V.pureIso (q' ≪≫ V.pureIso κ μ) ν).hom =
      (V.assocPure x' y' z').inv := by
  have h₁ := V.assocPure_natural κ.hom μ.hom ν.hom
  have h₂ : (V.pureIso κ (p' ≪≫ V.pureIso μ ν)).hom =
      (V.pureIso (Iso.refl x) p').hom ≫ V.box.pureHom κ.hom (V.box.pureHom μ.hom ν.hom) := by
    refine Eq.trans ?_ (V.box.pureHom_comp _ _ _ _)
    exact congrArg₂ V.box.pureHom (Category.id_comp _).symm rfl
  have h₃ : (V.pureIso (q' ≪≫ V.pureIso κ μ) ν).hom =
      (V.pureIso q' (Iso.refl z)).hom ≫ V.box.pureHom (V.box.pureHom κ.hom μ.hom) ν.hom := by
    refine Eq.trans ?_ (V.box.pureHom_comp _ _ _ _)
    exact congrArg₂ V.box.pureHom rfl (Category.id_comp _).symm
  rw [Iso.inv_comp_eq, ← Functor.mapIso_inv, Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv,
    Functor.mapIso_hom, Iso.trans_hom, Iso.trans_hom, h₂, h₃, reassoc_of% h, ← Category.assoc q.hom,
    Functor.map_comp, Category.assoc, Category.assoc, h₁]

/-- A comparison of pure tensors, after isomorphisms of the two objects. -/
theorem pair_chase (E : M ⥤ V.monoidal.tensorObj C D) {r p q : M} (i : r ≅ p) (j : p ≅ q)
    {x₀ x₁ x₂ : C} {y₀ y₁ y₂ : D} {t : E.obj r ⟶ V.box.pure x₁ y₁} {t' : E.obj q ⟶ V.box.pure x₀ y₀}
    {f : x₀ ⟶ x₁} {g : y₀ ⟶ y₁}
    (h : E.map j.inv ≫ E.map i.inv ≫ t = t' ≫ V.box.pureHom f g) {f' : x₁ ⟶ x₂} {g' : y₁ ⟶ y₂}
    {f'' : x₀ ⟶ x₂} {g'' : y₀ ⟶ y₂} (hf : f ≫ f' = f'') (hg : g ≫ g' = g'') :
    t' ≫ V.box.pureHom f'' g'' = E.map (i ≪≫ j).inv ≫ t ≫ V.box.pureHom f' g' := by
  rw [← hf, ← hg, V.box.pureHom_comp, ← reassoc_of% h, Iso.trans_inv, Functor.map_comp,
    Category.assoc]

end ShortProofs.TuraevViroExtended.Pieces

end
