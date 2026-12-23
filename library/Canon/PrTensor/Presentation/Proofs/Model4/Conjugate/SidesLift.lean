import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.Boundary
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.StringLift
import Canon.PrTensor.Presentation.Proofs.Model4.Conjugate.VerticesLift
import Canon.PrTensor.Presentation.Proofs.Model4.Labels.Diagram

/-!
# Lifting isomorphisms of sides and of ends relative to the sides

Isomorphisms of two opposite sides of a string of grids which are identities at the corners lift
to an isomorphism which is the identity on the other two sides, since they agree on overlaps with
the identities there. Isomorphisms of the ends of a string of grids which fix its sides lift to
one fixing them.

## Main results

* `BraidedDualizability.BrTensModel.GridString.exists_lift_sides`: isomorphisms of sides lift.
* `BraidedDualizability.BrTensModel.GridCondition.exists_lift_sides_stringDiagram`,
  `GridCondition.exists_lift_ends_stringDiagram`: the liftings on squares over one point.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite

open Canon

namespace BraidedDualizability.BrTensModel

open BraidedDualizability.TensModel Universe

variable {k : Type u} [Field k] {m : ℕ} {P Q R : Type} [Preorder P] [Preorder Q] [Preorder R]

variable {ι κ : Type}

namespace GridHom

/-- An isomorphism which is an identity on a restriction is trivial on its boxes. -/
private theorem heq_boxIso_of_eqToHom {L L' : GridData k m P Q} {P' Q' : Type} [Preorder P']
    [Preorder Q'] (c : P' →o P) (d : Q' →o Q) {F G : GridHom L L'} (η : F ≅ G)
    (h : F.pullback (ColourMap.id m) c d = G.pullback (ColourMap.id m) c d)
    (w : (pullbackFunctor (ColourMap.id m) c d).map η.hom = eqToHom h) (S : Fin m → Bool)
    {p q : Q'} (g : p ≤ q) {i j : P'} (l : i ≤ j) :
    HEq ((G.hom S).box (d.monotone g) (c.monotone l)) ((F.hom S).box (d.monotone g)
        (c.monotone l)) ∧
      HEq (PlaneHom.boxIso (colourIso η S) (d.monotone g) (c.monotone l))
        (Iso.refl ((F.hom S).box (d.monotone g) (c.monotone l))) := by
  have key : ∀ {A B : GridHom (L.pullback (ColourMap.id m) c d)
      (L'.pullback (ColourMap.id m) c d)} (ψ : A ≅ B) (hAB : A = B), ψ.hom = eqToHom hAB →
      HEq ((B.hom S).box g l) ((A.hom S).box g l) ∧
        HEq (PlaneHom.boxIso (colourIso ψ S) g l) (Iso.refl ((A.hom S).box g l)) := by
    intro A B ψ hAB hψ
    subst hAB
    obtain rfl : ψ = Iso.refl A := Iso.ext hψ
    exact ⟨HEq.rfl, heq_of_eq (Iso.ext rfl)⟩
  exact key ((pullbackFunctor (ColourMap.id m) c d).mapIso η) h w

end GridHom

namespace GridString

variable {V : R → GridData k m P Q}

/-- Isomorphisms of horizontal sides which are identities at the corners lift to an isomorphism
which is the identity on the vertical sides. -/
theorem exists_lift_sides (x : GridString V) {a : ι → P} {b : κ → Q}
    (hb : Function.Injective b)
    (y : ∀ i, GridString fun β ↦
      (V β).pullback (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i)))
    (φ : ∀ i, x.pullback (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i))
      OrderHom.id ≅ y i)
    (hφ : ∀ i j {β γ : R} (l : β ≤ γ) (S : Fin m → Bool),
      HEq ((((y i).map l).hom S).box (le_refl (0 : Fin 1)) (le_refl (a j)))
          (((x.map l).hom S).box (le_refl (b i)) (le_refl (a j))) ∧
        HEq (PlaneHom.boxIso (GridHom.colourIso (appIso (φ i) l) S) (le_refl (0 : Fin 1))
            (le_refl (a j)))
          (Iso.refl (((x.map l).hom S).box (le_refl (b i)) (le_refl (a j))))) :
    ∃ (x' : GridString V) (v : x ≅ x'),
      (∀ i, x'.pullback (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i)) OrderHom.id =
          y i ∧
        HEq ((pullbackFunctor (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i))
          OrderHom.id).map v.hom) (φ i).hom) ∧
      ∀ j, x'.pullback (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id OrderHom.id =
          x.pullback (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id OrderHom.id ∧
        HEq ((pullbackFunctor (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
            OrderHom.id).map v.hom)
          (𝟙 (x.pullback (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
            OrderHom.id)) := by
  let w : ∀ t, GridString fun β ↦
      (V β).pullback (ColourMap.id m) (sideMapP (κ := κ) a t) (sideMapQ b t)
    | .inl i => y i
    | .inr j => x.pullback (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id OrderHom.id
  let ψ : ∀ t, x.pullback (ColourMap.id m) (sideMapP a t) (sideMapQ b t) OrderHom.id ≅ w t
    | .inl i => φ i
    | .inr j => Iso.refl _
  have H : x.AgreeOnBoxes (sideMapP a) (sideMapQ b) w ψ := by
    intro β γ l S t t' c c' hc p q g d d' hd p' q' g' e₁ e₂ e₃ e₄
    have corner : ∀ i j (c : P) (hc : c ≤ c) (p : Fin 1), c = a j →
        HEq (((((y i).map l).hom S).row p p le_rfl).app c c hc)
            (((((x.map l).hom S).row (b i) (b i) le_rfl)).app c c hc) ∧
          HEq (PlaneHom.boxIso (GridHom.colourIso (appIso (φ i) l) S) (le_refl p) hc)
            (Iso.refl (((x.map l).hom S).box (le_refl (b i)) hc)) := by
      intro i j c hc p hcj
      subst hcj
      obtain rfl := Subsingleton.elim p 0
      exact hφ i j l S
    rcases t with i | j <;> rcases t' with i' | j'
    · obtain rfl := hb e₃
      obtain rfl := Subsingleton.elim p p'
      obtain rfl := Subsingleton.elim q q'
      cases e₁
      cases e₂
      exact ⟨HEq.rfl, HEq.rfl⟩
    · cases e₁
      cases e₂
      cases e₃
      cases e₄
      obtain rfl := Subsingleton.elim p q
      exact corner i j' _ hc p rfl
    · cases e₁
      cases e₂
      cases e₃
      cases e₄
      obtain rfl := Subsingleton.elim p' q'
      exact ⟨(corner i' j _ hd p' rfl).1.symm, (corner i' j _ hd p' rfl).2.symm⟩
    · have hj : a j = a j' := e₁
      cases e₃
      cases e₄
      have key : ∀ {i₁ i₂ : P} (h₁ : i₁ ≤ i₁) (h₂ : i₂ ≤ i₂), i₁ = i₂ →
          HEq (((x.map l).hom S).box g h₁) (((x.map l).hom S).box g h₂) ∧
            HEq (Iso.refl (((x.map l).hom S).box g h₁))
              (Iso.refl (((x.map l).hom S).box g h₂)) := by
        rintro i₁ _ h₁ h₂ rfl
        exact ⟨HEq.rfl, HEq.rfl⟩
      obtain rfl := Subsingleton.elim c c'
      obtain rfl := Subsingleton.elim d d'
      exact key ((sideMapP a (Sum.inr j : κ ⊕ ι)).monotone hc)
        ((sideMapP a (Sum.inr j' : κ ⊕ ι)).monotone hd) hj
  obtain ⟨x', v, hv⟩ := x.exists_lift_boxes (sideMapP a) (sideMapQ b) w ψ H
  exact ⟨x', v, fun i ↦ hv (.inl i), fun j ↦ hv (.inr j)⟩

end GridString

namespace GridCondition

variable {C : GridCondition k}

/-- An isomorphism out of a string with given vertices comes from one keeping the vertices. -/
private theorem exists_iso_of_iso {V : R → C.Obj m P Q} {x : C.StringsWith V}
    {z : C.StringCat m P Q R} (e : (⟨V, x⟩ : C.StringCat m P Q R) ≅ z) :
    ∃ (t : C.StringsWith V) (η : x ≅ t) (h : (⟨V, t⟩ : C.StringCat m P Q R) = z),
      e.hom = (C.stringIncl V).map η.hom ≫ eqToHom h := by
  obtain ⟨W, t⟩ := z
  obtain rfl : V = W := fst_eq e.hom
  exact ⟨t, (C.stringIncl V).preimageIso e, rfl,
    ((Category.comp_id _).trans ((C.stringIncl V).map_preimage e.hom)).symm⟩

/-- A morphism of strings with given vertices included as an identity is one at every edge. -/
private theorem app_eq_eqToHom_of_map {W : R → C.Obj m P Q} {a b : C.StringsWith W} (f : a ⟶ b)
    (e : a = b) (e' : (⟨W, a⟩ : C.StringCat m P Q R) = ⟨W, b⟩)
    (h : (C.stringIncl W).map f = eqToHom e') {β γ : R} (l : β ≤ γ) :
    GridString.Icon.app f l = eqToHom (congrArg (fun z : GridString _ ↦ z.map l) e) := by
  subst e
  obtain rfl : f = 𝟙 a := (C.stringIncl W).map_injective
    (h.trans ((eqToHom_refl _ _).trans ((C.stringIncl W).map_id a).symm))
  rfl

/-- A morphism equal as a morphism to an identity of its source is an identity. -/
private theorem exists_eqToHom_of_heq {A : Type (u + 1)} [Category.{u + 1} A] {a b : A}
    (f : a ⟶ b) (h : b = a) (hf : HEq f (𝟙 a)) : ∃ h' : a = b, f = eqToHom h' := by
  subst h
  exact ⟨rfl, (eq_of_heq hf).trans (eqToHom_refl _ rfl).symm⟩

/-- Isomorphisms of the horizontal sides of a string which are identities at the corners lift to
one which is the identity on the vertical sides. -/
theorem exists_lift_sides (x : C.StringCat m P Q R) {a : ι → P} {b : κ → Q}
    (hb : Function.Injective b) (y : κ → C.StringCat m P (Fin 1) R)
    (φ : ∀ i, (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i))
      OrderHom.id).obj x ≅ y i)
    (hφ : ∀ i j, ∃ h : (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j))
        OrderHom.id OrderHom.id).obj ((restrictStrings (ColourMap.id m) OrderHom.id
          (OrderHom.const (Fin 1) (b i)) OrderHom.id).obj x) =
        (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
          OrderHom.id).obj (y i),
      (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
        OrderHom.id).map (φ i).hom = eqToHom h) :
    ∃ (x' : C.StringCat m P Q R) (u : x ≅ x'),
      (∀ i, (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i))
          OrderHom.id).obj x' = y i ∧
        HEq ((restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i))
          OrderHom.id).map u.hom) (φ i).hom) ∧
      ∀ j, ∃ h : (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
          OrderHom.id).obj x =
          (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
            OrderHom.id).obj x',
        (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
          OrderHom.id).map u.hom = eqToHom h := by
  obtain ⟨V, s⟩ := x
  choose t η ht he using fun i ↦ exists_iso_of_iso
    (V := fun β ↦ (V β).pullback (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i)))
    (x := s.pullback (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b i)) OrderHom.id) (φ i)
  obtain ⟨s', u, hy, hA⟩ := s.exists_lift_sides (a := a) hb t η fun i j β γ l S ↦ by
    obtain ⟨h, hh⟩ := hφ i j
    have h₁ := h.trans (congrArg (restrictStrings (ColourMap.id m)
      (OrderHom.const (Fin 1) (a j)) OrderHom.id OrderHom.id).obj (ht i).symm)
    have h₂ := eq_of_heq (Sigma.mk.inj h₁).2
    rw [he i] at hh
    erw [Functor.map_comp, eqToHom_map] at hh
    have hw := app_eq_eqToHom_of_map (W := fun β ↦ ((V β).pullback (ColourMap.id m) OrderHom.id
      (OrderHom.const (Fin 1) (b i))).pullback (ColourMap.id m) (OrderHom.const (Fin 1) (a j))
        OrderHom.id) _ h₂ h₁ (((comp_eqToHom_iff _ _ _).1 hh).trans (eqToHom_trans _ _)) l
    exact GridHom.heq_boxIso_of_eqToHom (OrderHom.const (Fin 1) (a j)) OrderHom.id
      (GridString.appIso (η i) l) (congrArg (fun z : GridString _ ↦ z.map l) h₂)
      hw S (le_refl (0 : Fin 1)) (le_refl (0 : Fin 1))
  refine ⟨⟨V, s'⟩, (C.stringIncl V).mapIso u, fun i ↦ ?_, fun j ↦ ?_⟩
  · refine ⟨(congrArg (Sigma.mk (fun β ↦ (V β).pullback (ColourMap.id m) OrderHom.id
      (OrderHom.const (Fin 1) (b i)))) (hy i).1).trans (ht i), ?_⟩
    rw [he i]
    refine (stringIncl_map_heq rfl HEq.rfl (heq_of_eq (hy i).1) (hy i).2).trans ?_
    exact (heq_of_eq (Category.comp_id _).symm).trans (heq_comp rfl rfl (ht i) HEq.rfl
      (eqToHom_heq_id_dom _ _ (ht i)).symm)
  · obtain ⟨h, hh⟩ := exists_eqToHom_of_heq _ (hA j).1 (hA j).2
    exact ⟨congrArg (Sigma.mk _) h, (congrArg (C.stringIncl _).map hh).trans (eqToHom_map _ h)⟩

/-- Isomorphisms of distinct vertices of a string which are identities on its sides lift to one
which is the identity on the sides. -/
theorem exists_lift_ends {g : κ → R} (x : C.StringCat m P Q R) (hg : Function.Injective g)
    (a : ι → P) {ι' : Type} (b : ι' → Q) (y : κ → C.StringCat m P Q (Fin 1))
    (e : ∀ i, (restrictVertices (OrderHom.const (Fin 1) (g i))).obj x ≅ y i)
    (hP : ∀ i j, ∃ h : (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
        OrderHom.id).obj ((restrictVertices (OrderHom.const (Fin 1) (g i))).obj x) =
        (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
          OrderHom.id).obj (y i),
      (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
        OrderHom.id).map (e i).hom = eqToHom h)
    (hQ : ∀ i j, ∃ h : (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b j))
        OrderHom.id).obj ((restrictVertices (OrderHom.const (Fin 1) (g i))).obj x) =
        (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b j))
          OrderHom.id).obj (y i),
      (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b j))
        OrderHom.id).map (e i).hom = eqToHom h) :
    ∃ (x' : C.StringCat m P Q R) (u : x ≅ x'),
      (∀ j, ∃ h : (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
          OrderHom.id).obj x =
          (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
            OrderHom.id).obj x',
        (restrictStrings (ColourMap.id m) (OrderHom.const (Fin 1) (a j)) OrderHom.id
          OrderHom.id).map u.hom = eqToHom h) ∧
      (∀ j, ∃ h : (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b j))
          OrderHom.id).obj x =
          (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b j))
            OrderHom.id).obj x',
        (restrictStrings (ColourMap.id m) OrderHom.id (OrderHom.const (Fin 1) (b j))
          OrderHom.id).map u.hom = eqToHom h) ∧
      ∀ i, (restrictVertices (OrderHom.const (Fin 1) (g i))).obj x' = y i ∧
        HEq ((restrictVertices (OrderHom.const (Fin 1) (g i))).map u.hom) (e i).hom := by
  have comm : ∀ i {P' Q' : Type} [Preorder P'] [Preorder Q'] (f : P' →o P) (d : Q' →o Q),
      restrictVertices (C := C) (OrderHom.const (Fin 1) (g i)) ⋙
        restrictStrings (ColourMap.id m) f d OrderHom.id =
      restrictStrings (ColourMap.id m) f d OrderHom.id ⋙
        restrictVertices (OrderHom.const (Fin 1) (g i)) := by
    intro i P' Q' _ _ f d
    rw [← restrictStrings_id_eq, ← restrictStrings_id_eq, ← restrictStrings_comp,
      ← restrictStrings_comp]
    rfl
  obtain ⟨x', u, hy, hA⟩ := exists_lift_vertices g hg (sideMapP (κ := ι') a) (sideMapQ b) x y e
    fun i t ↦ by
      rcases t with j | j
      · exact (hQ i j).1.symm.trans (Functor.congr_obj
          (comm i OrderHom.id (OrderHom.const (Fin 1) (b j))) x)
      · exact (hP i j).1.symm.trans (Functor.congr_obj
          (comm i (OrderHom.const (Fin 1) (a j)) OrderHom.id) x)
  refine ⟨x', u, fun j ↦ exists_eqToHom_of_heq _ (hA (.inr j)).1 (hA (.inr j)).2,
    fun j ↦ exists_eqToHom_of_heq _ (hA (.inl j)).1 (hA (.inl j)).2, fun i ↦ ⟨hy i, ?_⟩⟩
  have := isThin_stringCat (C := C) (m := m) (P := P) (Q := Q) (R := Fin 1)
  have key : ∀ {p q q' : C.StringCat m P Q (Fin 1)} (v : p ⟶ q) (w : p ⟶ q'), q = q' →
      HEq v w := by
    rintro p q _ v w rfl
    exact heq_of_eq ((this p q).elim v w)
  exact key _ _ (hy i)

variable (C)

/-- The restriction of the diagram in the first direction. -/
theorem restrP_stringDiagram {p p' : ℕ} (f : (⦋p'⦌ : SimplexCategory) ⟶ ⦋p⦌) (q l : ℕ) :
    C.stringDiagram.restrP m f q l =
      restrictStrings (C := C) (P := Fin (p + 1)) (Q := Fin (q + 1)) (R := Fin (l + 1))
        (ColourMap.id m) f.toOrderHom OrderHom.id OrderHom.id :=
  C.restrA_atSecond ⦋q⦌ m f l

/-- The restriction of the diagram in the second direction. -/
theorem restrQ_stringDiagram (p : ℕ) {q q' : ℕ} (f : (⦋q'⦌ : SimplexCategory) ⟶ ⦋q⦌) (l : ℕ) :
    C.stringDiagram.restrQ m p f l =
      restrictStrings (C := C) (P := Fin (p + 1)) (Q := Fin (q + 1)) (R := Fin (l + 1))
        (ColourMap.id m) OrderHom.id f.toOrderHom OrderHom.id :=
  C.restrA_atFirst ⦋p⦌ m f l

/-- The restriction of the diagram in the lengths of strings. -/
theorem restrS_stringDiagram (p q : ℕ) {l l' : ℕ} (f : (⦋l'⦌ : SimplexCategory) ⟶ ⦋l⦌) :
    C.stringDiagram.restrS m p q f =
      restrictVertices (C := C) (m := m) (P := Fin (p + 1)) (Q := Fin (q + 1)) f.toOrderHom :=
  C.map_lengths (SegalGamma.mk m) (op ⦋p⦌) (op ⦋q⦌) f

/-- The two points of an edge. -/
private theorem toOrderHom_δ (i : Fin 2) :
    (SimplexCategory.δ i : (⦋0⦌ : SimplexCategory) ⟶ ⦋1⦌).toOrderHom =
      OrderHom.const (Fin 1) i.rev :=
  OrderHom.ext _ _ (funext fun a ↦ by fin_cases i <;> fin_cases a <;> rfl)

/-- On squares over one point, isomorphisms of the sides in the second direction which fix their
ends lift to one fixing the sides in the first direction. -/
theorem exists_lift_sides_stringDiagram {l : ℕ} (x : C.stringDiagram.cat 1 1 1 l)
    (y : Fin 2 → C.stringDiagram.cat 1 1 0 l)
    (e : ∀ i : Fin 2, (C.stringDiagram.restrQ 1 1 (SimplexCategory.δ i) l).obj x ≅ y i)
    (he : ∀ i, GridDiagram.FixesP (e i).hom) :
    ∃ (x' : C.stringDiagram.cat 1 1 1 l) (u : x ≅ x'), GridDiagram.FixesP u.hom ∧
      ∀ i : Fin 2, (C.stringDiagram.restrQ 1 1 (SimplexCategory.δ i) l).obj x' = y i ∧
        HEq ((C.stringDiagram.restrQ 1 1 (SimplexCategory.δ i) l).map u.hom) (e i).hom := by
  suffices H : ∀ (F : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (l + 1)) ⥤
        C.StringCat 1 (Fin (1 + 1)) (Fin 1) (Fin (l + 1))))
      (G : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin 1) (Fin (l + 1)) ⥤
        C.StringCat 1 (Fin 1) (Fin 1) (Fin (l + 1))))
      (H : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (l + 1)) ⥤
        C.StringCat 1 (Fin 1) (Fin (1 + 1)) (Fin (l + 1)))),
      (F = fun i ↦ restrictStrings (ColourMap.id 1) OrderHom.id
        (OrderHom.const (Fin 1) i.rev) OrderHom.id) →
      (G = fun j ↦ restrictStrings (ColourMap.id 1) (OrderHom.const (Fin 1) j.rev) OrderHom.id
        OrderHom.id) →
      (H = fun j ↦ restrictStrings (ColourMap.id 1) (OrderHom.const (Fin 1) j.rev) OrderHom.id
        OrderHom.id) →
      ∀ φ : ∀ i, (F i).obj x ≅ y i,
        (∀ i j, ∃ h : (G j).obj ((F i).obj x) = (G j).obj (y i),
          (G j).map (φ i).hom = eqToHom h) →
        ∃ (x' : C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (l + 1))) (u : x ≅ x'),
          (∀ j, ∃ h : (H j).obj x = (H j).obj x', (H j).map u.hom = eqToHom h) ∧
            ∀ i, (F i).obj x' = y i ∧ HEq ((F i).map u.hom) (φ i).hom from
    H _ _ _ (funext fun i ↦ by rw [C.restrQ_stringDiagram, toOrderHom_δ])
      (funext fun i ↦ by rw [C.restrP_stringDiagram, toOrderHom_δ])
      (funext fun i ↦ by rw [C.restrP_stringDiagram, toOrderHom_δ]) e he
  rintro _ _ _ rfl rfl rfl φ hφ
  obtain ⟨x', u, hy, hA⟩ := exists_lift_sides (C := C) x (a := fun j : Fin 2 ↦ j.rev)
    Fin.rev_injective y φ hφ
  exact ⟨x', u, hA, hy⟩

/-- On squares over one point, isomorphisms of the ends of a string which fix the sides lift to
one fixing the sides. -/
theorem exists_lift_ends_stringDiagram (x : C.stringDiagram.cat 1 1 1 1)
    (y : Fin 2 → C.stringDiagram.cat 1 1 1 0)
    (e : ∀ i : Fin 2, (C.stringDiagram.restrS 1 1 1 (SimplexCategory.δ i)).obj x ≅ y i)
    (hP : ∀ i, GridDiagram.FixesP (e i).hom) (hQ : ∀ i, GridDiagram.FixesQ (e i).hom) :
    ∃ (x' : C.stringDiagram.cat 1 1 1 1) (u : x ≅ x'), GridDiagram.FixesP u.hom ∧
      GridDiagram.FixesQ u.hom ∧
      ∀ i : Fin 2, (C.stringDiagram.restrS 1 1 1 (SimplexCategory.δ i)).obj x' = y i ∧
        HEq ((C.stringDiagram.restrS 1 1 1 (SimplexCategory.δ i)).map u.hom) (e i).hom := by
  suffices H : ∀ (F : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (1 + 1)) ⥤
        C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin 1)))
      (G₀ : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin 1) ⥤
        C.StringCat 1 (Fin 1) (Fin (1 + 1)) (Fin 1)))
      (G₁ : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (1 + 1)) ⥤
        C.StringCat 1 (Fin 1) (Fin (1 + 1)) (Fin (1 + 1))))
      (H₀ : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin 1) ⥤
        C.StringCat 1 (Fin (1 + 1)) (Fin 1) (Fin 1)))
      (H₁ : Fin 2 → (C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (1 + 1)) ⥤
        C.StringCat 1 (Fin (1 + 1)) (Fin 1) (Fin (1 + 1)))),
      (F = fun i ↦ restrictVertices (OrderHom.const (Fin 1) i.rev)) →
      (G₀ = fun j ↦ restrictStrings (ColourMap.id 1) (OrderHom.const (Fin 1) j.rev) OrderHom.id
        OrderHom.id) →
      (G₁ = fun j ↦ restrictStrings (ColourMap.id 1) (OrderHom.const (Fin 1) j.rev) OrderHom.id
        OrderHom.id) →
      (H₀ = fun j ↦ restrictStrings (ColourMap.id 1) OrderHom.id (OrderHom.const (Fin 1) j.rev)
        OrderHom.id) →
      (H₁ = fun j ↦ restrictStrings (ColourMap.id 1) OrderHom.id (OrderHom.const (Fin 1) j.rev)
        OrderHom.id) →
      ∀ φ : ∀ i, (F i).obj x ≅ y i,
        (∀ i j, ∃ h : (G₀ j).obj ((F i).obj x) = (G₀ j).obj (y i),
          (G₀ j).map (φ i).hom = eqToHom h) →
        (∀ i j, ∃ h : (H₀ j).obj ((F i).obj x) = (H₀ j).obj (y i),
          (H₀ j).map (φ i).hom = eqToHom h) →
        ∃ (x' : C.StringCat 1 (Fin (1 + 1)) (Fin (1 + 1)) (Fin (1 + 1))) (u : x ≅ x'),
          (∀ j, ∃ h : (G₁ j).obj x = (G₁ j).obj x', (G₁ j).map u.hom = eqToHom h) ∧
          (∀ j, ∃ h : (H₁ j).obj x = (H₁ j).obj x', (H₁ j).map u.hom = eqToHom h) ∧
            ∀ i, (F i).obj x' = y i ∧ HEq ((F i).map u.hom) (φ i).hom from
    H _ _ _ _ _ (funext fun i ↦ by rw [C.restrS_stringDiagram, toOrderHom_δ])
      (funext fun i ↦ by rw [C.restrP_stringDiagram, toOrderHom_δ])
      (funext fun i ↦ by rw [C.restrP_stringDiagram, toOrderHom_δ])
      (funext fun i ↦ by rw [C.restrQ_stringDiagram, toOrderHom_δ])
      (funext fun i ↦ by rw [C.restrQ_stringDiagram, toOrderHom_δ]) e hP hQ
  rintro _ _ _ _ _ rfl rfl rfl rfl rfl φ hP hQ
  exact exists_lift_ends (C := C) x Fin.rev_injective (fun j : Fin 2 ↦ j.rev)
    (fun j : Fin 2 ↦ j.rev) y φ hP hQ

end GridCondition

end BraidedDualizability.BrTensModel

end
