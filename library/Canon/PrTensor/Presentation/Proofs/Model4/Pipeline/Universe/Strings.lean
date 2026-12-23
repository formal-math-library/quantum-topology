import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CategoricalSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.Diagram

/-!
# Gluing strings

In a simplicial category of strings a string of length `m + l` is, up to a unique compatible
isomorphism, a pair of strings of lengths `m` and `l` with isomorphic common vertex.
-/

universe w

open CategoryTheory Simplicial Opposite

namespace BraidedDualizability.BrTensModel.Universe

open Canon

variable {C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}}

theorem restrictFunctor_comp {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) :
    restrictFunctor C (f ≫ g) = restrictFunctor C g ⋙ restrictFunctor C f :=
  congrArg Cat.Hom.toFunctor (C.map_comp g.op f.op)

/-- Restrictions along equal composites agree. -/
def restrictIso {a b c b' : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (f' : a ⟶ b') (g' : b' ⟶ c)
    (h : f ≫ g = f' ≫ g') :
    restrictFunctor C g ⋙ restrictFunctor C f ≅ restrictFunctor C g' ⋙ restrictFunctor C f' :=
  eqToIso (((restrictFunctor_comp f g).symm.trans (congrArg _ h)).trans
      (restrictFunctor_comp f' g'))

/-- Restriction along a composite is the composite of the restrictions. -/
def restrictCompIso {a b c : SimplexCategory} (f : a ⟶ b) (g : b ⟶ c) (k : a ⟶ c)
    (h : k = f ≫ g) : restrictFunctor C k ≅ restrictFunctor C g ⋙ restrictFunctor C f :=
  eqToIso ((congrArg _ h).trans (restrictFunctor_comp f g))

variable (C) in
/-- A vertex of a string. -/
abbrev stringVertex {a : SimplexCategory} (i : Fin (a.len + 1)) :
    C.obj (op a) ⥤ C.obj (op ⦋0⦌) :=
  restrictFunctor C (SimplexCategory.const ⦋0⦌ a i)

/-- The vertices of a restriction. -/
def stringVertexIso {a b : SimplexCategory} (f : a ⟶ b) (i : Fin (a.len + 1))
    {j : Fin (b.len + 1)} (h : f.toOrderHom i = j) :
    restrictFunctor C f ⋙ stringVertex C i ≅ stringVertex C j :=
  (restrictCompIso (SimplexCategory.const ⦋0⦌ a i) f _ (by subst h; ext; rfl)).symm

/-- Two restrictions exhibit the strings on `N` as pairs of strings with isomorphic vertices at
the junction. -/
structure IsStringGluing (C : SimplexCategoryᵒᵖ ⥤ Cat.{w, w}) {N : SimplexCategory} {m l : ℕ}
    (u : (⦋m⦌ : SimplexCategory) ⟶ N) (v : (⦋l⦌ : SimplexCategory) ⟶ N) : Prop where
  /-- A morphism is known by its two restrictions. -/
  hom_ext : ∀ {x y : C.obj (op N)} (s t : x ⟶ y),
    (restrictFunctor C u).map s = (restrictFunctor C u).map t →
      (restrictFunctor C v).map s = (restrictFunctor C v).map t → s = t
  /-- Morphisms of the two restrictions combine. -/
  exists_hom : ∀ {x y : C.obj (op N)} (s : (restrictFunctor C u).obj x ⟶
      (restrictFunctor C u).obj y)
    (t : (restrictFunctor C v).obj x ⟶ (restrictFunctor C v).obj y),
    ∃ w : x ⟶ y, (restrictFunctor C u).map w = s ∧ (restrictFunctor C v).map w = t
  /-- Strings with isomorphic vertices at the junction glue. -/
  exists_obj : ∀ (x : C.obj (op ⦋m⦌)) (y : C.obj (op ⦋l⦌)),
    Nonempty ((stringVertex C (Fin.last m)).obj x ≅ (stringVertex C 0).obj y) →
      ∃ z : C.obj (op N), Nonempty ((restrictFunctor C u).obj z ≅ x) ∧
        Nonempty ((restrictFunctor C v).obj z ≅ y)

namespace IsStringGluing

variable {N : SimplexCategory} {m l : ℕ} {u : (⦋m⦌ : SimplexCategory) ⟶ N}
  {v : (⦋l⦌ : SimplexCategory) ⟶ N}

/-- Isomorphisms of both restrictions give an isomorphism. -/
theorem nonempty_iso (h : IsStringGluing C u v) {x y : C.obj (op N)}
    (s : (restrictFunctor C u).obj x ≅ (restrictFunctor C u).obj y)
    (t : (restrictFunctor C v).obj x ≅ (restrictFunctor C v).obj y) : Nonempty (x ≅ y) := by
  obtain ⟨a, ha, ha'⟩ := h.exists_hom s.hom t.hom
  obtain ⟨b, hb, hb'⟩ := h.exists_hom s.inv t.inv
  exact ⟨⟨a, b, h.hom_ext _ _ (by simp [ha, hb]) (by simp [ha', hb']),
    h.hom_ext _ _ (by simp [ha, hb]) (by simp [ha', hb'])⟩⟩

end IsStringGluing

namespace IsStringColumn

variable (hC : IsStringColumn C)

include hC

/-- The step: a string and one further edge. -/
theorem isStringGluing_succ (n : ℕ) :
    IsStringGluing C (SimplicialSpace.frontIncl n 1) (SimplicialSpace.backIncl n 1) where
  hom_ext := hC.hom_ext
  exists_hom := hC.exists_hom
  exists_obj x y := by
    rintro ⟨e⟩
    obtain ⟨x', ⟨ex⟩, hx'⟩ := hC.exists_lift (Fin.last n) x ((stringVertex C 0).obj y) e
    obtain ⟨z, ⟨ez⟩, hy⟩ := hC.exists_obj x' y hx'
    exact ⟨z, ⟨ez ≪≫ ex.symm⟩, hy⟩

/-- Strings of length `m + l` are pairs of strings of lengths `m` and `l`. -/
theorem isStringGluing (m l : ℕ) :
    IsStringGluing C (SimplicialSpace.frontIncl m l) (SimplicialSpace.backIncl m l) := by
  induction l with
  | zero =>
    have e : SimplicialSpace.frontIncl m 0 = 𝟙 _ := by ext i; rfl
    let ι : restrictFunctor C (SimplicialSpace.frontIncl m 0) ≅ 𝟭 _ :=
      eqToIso ((congrArg _ e).trans (congrArg Cat.Hom.toFunctor (C.map_id _)))
    have := hC.isThin
    refine ⟨fun {x y} s t h _ ↦ ?_, fun {x y} s t ↦ ?_, fun x y ⟨f⟩ ↦ ?_⟩
    · exact (NatIso.naturality_1 ι s).symm.trans
        ((congrArg (fun q ↦ ι.inv.app x ≫ q ≫ ι.hom.app y) h).trans (NatIso.naturality_1 ι t))
    · refine ⟨ι.inv.app x ≫ s ≫ ι.hom.app y, ?_, Subsingleton.elim _ _⟩
      rw [← cancel_mono (ι.hom.app y), ι.hom.naturality]
      simp
    · refine ⟨x, ⟨ι.app x⟩, ⟨?_⟩⟩
      let α : restrictFunctor C (SimplicialSpace.backIncl m 0) ≅ stringVertex C (Fin.last m) :=
        eqToIso (congrArg _ (by ext i; fin_cases i; rfl))
      let β : stringVertex C (0 : Fin (⦋0⦌ : SimplexCategory).len.succ) ≅ 𝟭 _ :=
        eqToIso ((congrArg (restrictFunctor C) (show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ by
          exact Subsingleton.elim _ _)).trans (congrArg Cat.Hom.toFunctor (C.map_id _)))
      exact α.app x ≪≫ f ≪≫ β.app y
  | succ l ih =>
    let α := restrictCompIso (C := C) (SimplicialSpace.frontIncl m l)
      (SimplicialSpace.frontIncl (m + l) 1) (SimplicialSpace.frontIncl m (l + 1)) (by ext i; rfl)
    let β := restrictIso (C := C) (SimplicialSpace.frontIncl l 1)
      (SimplicialSpace.backIncl m (l + 1)) (SimplicialSpace.backIncl m l)
      (SimplicialSpace.frontIncl (m + l) 1) (by ext i; rfl)
    let γ := restrictCompIso (C := C) (SimplicialSpace.backIncl l 1)
      (SimplicialSpace.backIncl m (l + 1)) (SimplicialSpace.backIncl (m + l) 1)
      (by ext i; exact Nat.add_assoc m l i)
    have hs := hC.isStringGluing_succ (m + l)
    have hl := hC.isStringGluing_succ l
    refine ⟨fun {x y} s t h h' ↦ hs.hom_ext s t (ih.hom_ext _ _ ?_ ?_) ?_,
      fun {x y} s t ↦ ?_, fun x y ⟨f⟩ ↦ ?_⟩
    · exact (NatIso.naturality_1 α s).symm.trans
        ((congrArg (fun q ↦ α.inv.app x ≫ q ≫ α.hom.app y) h).trans (NatIso.naturality_1 α t))
    · exact (NatIso.naturality_1 β s).symm.trans
        ((congrArg (fun q ↦ β.inv.app x ≫
          (restrictFunctor C (SimplicialSpace.frontIncl l 1)).map q ≫ β.hom.app y) h').trans
          (NatIso.naturality_1 β t))
    · exact (NatIso.naturality_2 γ s).symm.trans
        ((congrArg (fun q ↦ γ.hom.app x ≫
          (restrictFunctor C (SimplicialSpace.backIncl l 1)).map q ≫ γ.inv.app y) h').trans
          (NatIso.naturality_2 γ t))
    · obtain ⟨w₁, hw₁, hw₁'⟩ := ih.exists_hom (α.inv.app x ≫ s ≫ α.hom.app y)
        (β.inv.app x ≫ (restrictFunctor C (SimplicialSpace.frontIncl l 1)).map t ≫ β.hom.app y)
      obtain ⟨w, hw, hw'⟩ := hs.exists_hom w₁
        (γ.hom.app x ≫ (restrictFunctor C (SimplicialSpace.backIncl l 1)).map t ≫ γ.inv.app y)
      refine ⟨w, ?_, hl.hom_ext _ _ ?_ ?_⟩
      · rw [← NatIso.naturality_2 α w, Functor.comp_map, hw, hw₁]
        simp
      · have := NatIso.naturality_2 β w
        simp only [Functor.comp_map] at this
        rw [← this, hw, hw₁']
        simp
      · have := NatIso.naturality_1 γ w
        simp only [Functor.comp_map] at this
        rw [← this, hw']
        simp
    · let y₁ := (restrictFunctor C (SimplicialSpace.frontIncl l 1)).obj y
      let y₂ := (restrictFunctor C (SimplicialSpace.backIncl l 1)).obj y
      obtain ⟨z₁, ⟨e₁⟩, ⟨e₁'⟩⟩ := ih.exists_obj x y₁ ⟨f ≪≫
        ((stringVertexIso (SimplicialSpace.frontIncl l 1) 0 rfl).app y).symm⟩
      obtain ⟨z, ⟨e⟩, ⟨e'⟩⟩ := hs.exists_obj z₁ y₂
        ⟨((stringVertexIso (SimplicialSpace.backIncl m l) (Fin.last l) rfl).app z₁).symm ≪≫
          (stringVertex C (Fin.last l)).mapIso e₁' ≪≫
          (stringVertexIso (SimplicialSpace.frontIncl l 1) (Fin.last l) rfl).app y ≪≫
          ((stringVertexIso (SimplicialSpace.backIncl l 1) 0 rfl).app y).symm⟩
      refine ⟨z, ⟨α.app z ≪≫ (restrictFunctor C _).mapIso e ≪≫ e₁⟩, hl.nonempty_iso
        (β.app z ≪≫ (restrictFunctor C _).mapIso e ≪≫ e₁') ((γ.app z).symm ≪≫ e')⟩

end IsStringColumn

end BraidedDualizability.BrTensModel.Universe
