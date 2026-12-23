import Canon.PrTensor.Presentation.Proofs.Model.ColourInduction
import Canon.PrTensor.Presentation.Proofs.Model.LevelBases
import Canon.PrTensor.Presentation.Proofs.Model.LevelComparison
import Canon.PrTensor.Presentation.Proofs.Model.UnitIcon

/-!
# Icons of morphisms of level diagrams from icons at the points

In a Morita level diagram the pairs of every product are a base, so an icon on a union is the
product of icons on its parts. By induction on the largest member, icons at the singletons
correspond to icons of the whole diagram.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4; Johnson, Yau,
2-Dimensional Categories, arXiv:2002.06055, Example 4.6.10 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Limits

namespace BraidedDualizability.TensModel

open Canon

universe u

variable {k : Type u} [Field k] {m : ℕ} {P : Type} [Preorder P] {L L' : LevelData k m P}

namespace LevelHom

variable {F G : LevelHom L L'} {T U V TU UV W : Fin m → Bool}

/-- A family of icons, one for each subset, is compatible with the product comparison of one
splitting. -/
def CommutesAt (η : ∀ S, F.hom S ⟶ G.hom S) (s : IsColourSum T U W) : Prop :=
  ∀ ⦃i j : P⦄ (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h),
    (F.ν s h X Y).hom ≫ ((η W).app i j h).app (L.times s h X Y) =
      (L'.prod s).map h (((η T).app i j h).app X) (((η U).app i j h).app Y) ≫ (G.ν s h X Y).hom

/-- An icon at the union is unique once its values on pure products are fixed. -/
theorem app_ext_of_sum {s : IsColourSum T U W}
    (hb : ∀ i j h, IsBase k ((L.prod s).pairs i j h))
    {α β : F.hom W ⟶ G.hom W}
    (w : ∀ {i j : P} (h : i ≤ j) (X : (L.collage T).Cell i j h) (Y : (L.collage U).Cell i j h),
      (α.app i j h).app (L.times s h X Y) = (β.app i j h).app (L.times s h X Y)) : α = β :=
  CollageHom.hom_ext fun i j h ↦ (hb i j h).natTrans_ext ((F.hom W).cocontinuous i j h)
    ((G.hom W).cocontinuous i j h) fun x ↦ w h x.1 x.2

/-- Two icons at the parts have a product icon at the union. -/
theorem exists_icon_of_sum {s : IsColourSum T U W}
    (hb : ∀ i j h, IsBase k ((L.prod s).pairs i j h))
    (a : F.hom T ⟶ G.hom T) (b : F.hom U ⟶ G.hom U) :
    ∃ c : F.hom W ⟶ G.hom W, ∀ {i j : P} (h : i ≤ j) (X : (L.collage T).Cell i j h)
      (Y : (L.collage U).Cell i j h),
      (F.ν s h X Y).hom ≫ (c.app i j h).app (L.times s h X Y) =
        (L'.prod s).map h ((a.app i j h).app X) ((b.app i j h).app Y) ≫ (G.ν s h X Y).hom := by
  choose c hc using fun (i j : P) (h : i ≤ j) ↦ (hb i j h).exists_natTrans
    ((F.hom W).cocontinuous i j h) ((G.hom W).cocontinuous i j h)
    { app := fun x ↦ (F.ν s h x.1 x.2).inv ≫
        (L'.prod s).map h ((a.app i j h).app x.1) ((b.app i j h).app x.2) ≫ (G.ν s h x.1 x.2).hom
      naturality := fun {x y} f ↦ by
        change ((F.hom W).app i j h).map ((L.prod s).map h f.1 f.2) ≫ _ ≫ _ ≫ _ =
          (_ ≫ _ ≫ _) ≫ ((G.hom W).app i j h).map ((L.prod s).map h f.1 f.2)
        rw [← cancel_epi (F.ν s h x.1 x.2).hom, ← reassoc_of% F.ν_naturality s h f.1 f.2,
          Iso.hom_inv_id_assoc, CollageProduct.map_comp_assoc, NatTrans.naturality,
          NatTrans.naturality, ← CollageProduct.map_comp_assoc, G.ν_naturality]
        simp only [Category.assoc, Iso.hom_inv_id_assoc] }
  have hone : ∀ {i j : P} (h : i ≤ j) (X : (L.collage T).Cell i j h)
      (Y : (L.collage U).Cell i j h), (F.ν s h X Y).hom ≫ (c i j h).app (L.times s h X Y) =
        (L'.prod s).map h ((a.app i j h).app X) ((b.app i j h).app Y) ≫ (G.ν s h X Y).hom :=
    fun {i j} h X Y ↦ by
      change _ ≫ (c i j h).app (((L.prod s).pairs i j h).obj (X, Y)) = _
      rw [hc]
      exact Iso.hom_inv_id_assoc _ _
  refine ⟨{ app := c, μ_comm := fun {i j l} h h' Z Z' ↦ ?_, ε_comm := fun i ↦ ?_ }, hone⟩
  · refine (hb i j h).app_eq
      (((F.hom W).cocontinuous i j h).comp
        ((L'.collage W).cocontinuous_right h h' (((F.hom W).app j l h').obj Z')))
      (((L.collage W).cocontinuous_right h h' Z').comp ((G.hom W).cocontinuous i l _))
      (fun Z ↦ ((F.hom W).μ h h' Z Z').hom ≫ (c i l (h.trans h')).app ((L.collage W).mul h h' Z Z'))
      (fun Z ↦ (L'.collage W).mulRight h h' ((c i j h).app Z) _ ≫
        (L'.collage W).mulLeft h h' _ ((c j l h').app Z') ≫ ((G.hom W).μ h h' Z Z').hom)
      (fun {Z Z₁} f ↦ ?_) (fun {Z Z₁} f ↦ ?_) (fun x ↦ ?_) Z
    · change (L'.collage W).mulRight h h' (((F.hom W).app i j h).map f) _ ≫ _ =
        _ ≫ ((G.hom W).app i l _).map ((L.collage W).mulRight h h' f Z')
      rw [reassoc_of% (F.hom W).μ_naturality_left h h' f Z', NatTrans.naturality, Category.assoc]
    · change (L'.collage W).mulRight h h' (((F.hom W).app i j h).map f) _ ≫ _ =
        _ ≫ ((G.hom W).app i l _).map ((L.collage W).mulRight h h' f Z')
      rw [← (L'.collage W).mulRight_comp_assoc, NatTrans.naturality,
        (L'.collage W).mulRight_comp_assoc, ← reassoc_of% (L'.collage W).exchange h h',
        (G.hom W).μ_naturality_left]
      simp only [Category.assoc]
    refine (hb j l h').app_eq
      (((F.hom W).cocontinuous j l h').comp
        ((L'.collage W).cocontinuous_left h h' _))
      (((L.collage W).cocontinuous_left h h' (((L.prod s).pairs i j h).obj x)).comp
        ((G.hom W).cocontinuous i l _))
      (fun Z' ↦ ((F.hom W).μ h h' _ Z').hom ≫
        (c i l (h.trans h')).app ((L.collage W).mul h h' (((L.prod s).pairs i j h).obj x) Z'))
      (fun Z' ↦ (L'.collage W).mulRight h h'
          ((c i j h).app (((L.prod s).pairs i j h).obj x)) _ ≫
        (L'.collage W).mulLeft h h' _ ((c j l h').app Z') ≫ ((G.hom W).μ h h' _ Z').hom)
      (fun {Y Y₁} f ↦ ?_) (fun {Y Y₁} f ↦ ?_) (fun y ↦ ?_) Z'
    · change (L'.collage W).mulLeft h h' _ (((F.hom W).app j l h').map f) ≫ _ =
        _ ≫ ((G.hom W).app i l _).map ((L.collage W).mulLeft h h' _ f)
      rw [reassoc_of% (F.hom W).μ_naturality_right h h' _ f, NatTrans.naturality, Category.assoc]
    · change (L'.collage W).mulLeft h h' _ (((F.hom W).app j l h').map f) ≫ _ =
        _ ≫ ((G.hom W).app i l _).map ((L.collage W).mulLeft h h' _ f)
      rw [← reassoc_of% (L'.collage W).exchange h h', ← (L'.collage W).mulLeft_comp_assoc,
        NatTrans.naturality, (L'.collage W).mulLeft_comp_assoc,
        reassoc_of% (L'.collage W).exchange h h', reassoc_of% (L'.collage W).exchange h h',
        (G.hom W).μ_naturality_right]
      simp only [Category.assoc]
    obtain ⟨X, Y⟩ := x
    obtain ⟨X', Y'⟩ := y
    change ((F.hom W).μ h h' (L.times s h X Y) (L.times s h' X' Y')).hom ≫ _ =
      (L'.collage W).mulRight h h' ((c i j h).app (L.times s h X Y)) _ ≫
        (L'.collage W).mulLeft h h' _ ((c j l h').app (L.times s h' X' Y')) ≫
          ((G.hom W).μ h h' (L.times s h X Y) (L.times s h' X' Y')).hom
    have : IsIso ((L'.collage W).mulHom h h' (F.ν s h X Y).hom (F.ν s h' X' Y').hom) :=
      ⟨(L'.collage W).mulHom h h' (F.ν s h X Y).inv (F.ν s h' X' Y').inv,
        by simp [Collage.mulHom_comp], by simp [Collage.mulHom_comp]⟩
    rw [← cancel_epi ((L'.collage W).mulHom h h' (F.ν s h X Y).hom (F.ν s h' X' Y').hom),
      ← Category.assoc ((L'.collage W).mulRight h h' _ _), ← Collage.mulHom,
      (L'.collage W).mulHom_comp_assoc, hone, hone, ← (L'.collage W).mulHom_comp_assoc,
      ← cancel_mono (((G.hom W).app i l (h.trans h')).map
        ((L.prod s).interchange h h' X Y X' Y').hom)]
    simp only [Category.assoc, ← NatTrans.naturality]
    rw [← reassoc_of% F.ν_comp s h h', hone, ← G.ν_comp s h h',
      reassoc_of% (L'.prod s).interchange_naturality h h', CollageProduct.map_comp_assoc,
      CollageProduct.map_comp_assoc, a.μ_comm, b.μ_comm]
    simp only [Collage.mulHom, Category.assoc]
  · rw [← cancel_mono (((G.hom W).app i i le_rfl).map ((L.prod s).unitIso i).hom),
      Category.assoc, ← NatTrans.naturality, ← reassoc_of% F.ν_unit s i, hone,
      CollageProduct.map_comp_assoc, a.ε_comm, b.ε_comm, G.ν_unit]

variable {η : ∀ S, F.hom S ⟶ G.hom S}

/-- Compatibility at a splitting gives it at the exchanged one. -/
theorem CommutesAt.symm {s : IsColourSum T U W} (hc : CommutesAt η s) (s' : IsColourSum U T W) :
    CommutesAt η s' := fun i j h X Y ↦ by
  rw [← cancel_mono (((G.hom W).app i j h).map (L.σ s' s h X Y).hom), Category.assoc,
    ← NatTrans.naturality, reassoc_of% F.ν_σ s' s h X Y, hc h Y X,
    ← reassoc_of% L'.σ_naturality s' s h, Category.assoc, G.ν_σ]

/-- Compatibility at three splittings of an associativity square gives it at the fourth. -/
theorem CommutesAt.of_assoc {h₁ : IsColourSum T U TU} {h₂ : IsColourSum TU V W}
    {h₃ : IsColourSum U V UV} {h₄ : IsColourSum T UV W}
    (hb : ∀ i j h, IsBase k ((L.prod h₁).pairs i j h)) (c₁ : CommutesAt η h₁)
    (c₃ : CommutesAt η h₃) (c₄ : CommutesAt η h₄) : CommutesAt η h₂ := by
  intro i j h X Z
  refine (hb i j h).app_eq
    (((F.hom TU).cocontinuous i j h).comp
      ((L'.prod h₂).cocontinuous_right i j h (((F.hom V).app i j h).obj Z)))
    (((L.prod h₂).cocontinuous_right i j h Z).comp ((G.hom W).cocontinuous i j h))
    (fun X ↦ (F.ν h₂ h X Z).hom ≫ ((η W).app i j h).app (L.times h₂ h X Z))
    (fun X ↦ (L'.prod h₂).map h (((η TU).app i j h).app X) (((η V).app i j h).app Z) ≫
      (G.ν h₂ h X Z).hom)
    (fun {X X₁} f ↦ ?_) (fun {X X₁} f ↦ ?_) (fun x ↦ ?_) X
  · change (((L'.prod h₂).functor i j h).map _).app _ ≫ _ =
      _ ≫ ((G.hom W).app i j h).map ((((L.prod h₂).functor i j h).map f).app Z)
    simp only [CollageProduct.map_app]
    rw [← CategoryTheory.Functor.map_id ((F.hom V).app i j h), reassoc_of% F.ν_naturality h₂ h f,
      NatTrans.naturality, Category.assoc]
  · change (((L'.prod h₂).functor i j h).map _).app _ ≫ _ =
      _ ≫ ((G.hom W).app i j h).map ((((L.prod h₂).functor i j h).map f).app Z)
    simp only [CollageProduct.map_app, Category.assoc]
    rw [← G.ν_naturality h₂ h f (𝟙 Z), CollageProduct.map_comp_assoc,
      CollageProduct.map_comp_assoc, NatTrans.naturality, Category.id_comp,
      CategoryTheory.Functor.map_id, Category.comp_id]
  obtain ⟨X, Y⟩ := x
  change (F.ν h₂ h (L.times h₁ h X Y) Z).hom ≫ ((η W).app i j h).app _ =
    (L'.prod h₂).map h (((η TU).app i j h).app (L.times h₁ h X Y)) _ ≫
      (G.ν h₂ h (L.times h₁ h X Y) Z).hom
  have : IsIso ((L'.prod h₂).map h (F.ν h₁ h X Y).hom (𝟙 (((F.hom V).app i j h).obj Z))) :=
    inferInstanceAs (IsIso (((L'.prod h₂).pairs i j h).map
      ((Iso.prod (F.ν h₁ h X Y) (Iso.refl _)).hom)))
  rw [← cancel_epi ((L'.prod h₂).map h (F.ν h₁ h X Y).hom (𝟙 (((F.hom V).app i j h).obj Z))),
    CollageProduct.map_comp_assoc, c₁ h X Y, Category.id_comp,
    ← Category.comp_id (((η V).app i j h).app Z), ← CollageProduct.map_comp_assoc,
    ← cancel_mono (((G.hom W).app i j h).map (L.α h₁ h₂ h₃ h₄ h X Y Z).hom)]
  simp only [Category.assoc, ← NatTrans.naturality]
  rw [reassoc_of% F.ν_α h₁ h₂ h₃ h₄, c₄ h X _, CollageProduct.map_comp_assoc, c₃ h Y Z,
    G.ν_α h₁ h₂ h₃ h₄, reassoc_of% L'.α_naturality h₁ h₂ h₃ h₄, CollageProduct.map_comp_assoc,
    Category.id_comp, Category.comp_id]

variable {single : Fin m → Fin m → Bool} (hs : IsSingleColour single)

include hs in
/-- An icon is known by its components at singletons. -/
theorem icon_ext_single (hL : L.IsMoritaLevel) {θ θ' : F ⟶ G}
    (w : ∀ a, θ.app (single a) = θ'.app (single a)) : θ = θ' := by
  classical
  refine LevelHom.hom_ext fun S ↦ ?_
  suffices h : ∀ (n : ℕ) (S : Fin m → Bool), (∀ x : Fin m, S x = true → x.1 < n) →
      θ.app S = θ'.app S from h m S fun x _ ↦ x.2
  intro n
  induction n with
  | zero =>
    intro S hS
    have hE : IsColourEmpty S := fun x ↦ by
      cases e : S x
      · rfl
      · exact absurd (hS x e) (Nat.not_lt_zero _)
    refine app_ext_of_isUnitCollage hL.isUnitCollage hE fun i j e ↦ ?_
    rw [← cancel_epi (F.oneIso hE e).hom, θ.oneIso_comm, θ'.oneIso_comm]
  | succ n ih =>
    intro S hS
    by_cases hn : ∃ x : Fin m, S x = true ∧ x.1 = n
    · obtain ⟨x, hx, rfl⟩ := hn
      obtain ⟨S', s, hS'⟩ := hs.exists_rest hx
      have h' := ih S' fun y hy ↦ by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y (s.apply_right hy))) fun e ↦ ?_
        rw [Fin.ext e, hS'] at hy
        exact Bool.noConfusion hy
      refine app_ext_of_sum (hL.isBase_pairs s) fun {i j} h X Y ↦ ?_
      rw [← cancel_epi (F.ν s h X Y).hom, θ.ν_comm, θ'.ν_comm, w x, h']
    · exact ih S fun y hy ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y hy))
        fun e ↦ hn ⟨y, hy, e⟩

include hs in
/-- Any icons at the singletons are the components of one icon. -/
theorem exists_icon_single (hL : L.IsMoritaLevel)
    (η₁ : ∀ a, F.hom (single a) ⟶ G.hom (single a)) :
    ∃ θ : F ⟶ G, ∀ a, θ.app (single a) = η₁ a := by
  classical
  let E : Fin m → Bool := fun _ ↦ false
  have hE : IsColourEmpty E := fun _ ↦ rfl
  have eqE : ∀ {S}, IsColourEmpty S → S = E := fun h ↦ funext fun x ↦ h x
  obtain ⟨η₀, hη₀⟩ := exists_unit_icon hL.isUnitCollage hE F G
  -- some component at every subset
  have key : ∀ (n : ℕ) (S : Fin m → Bool), (∀ x : Fin m, S x = true → x.1 < n) →
      Nonempty (F.hom S ⟶ G.hom S) := by
    intro n
    induction n with
    | zero =>
      intro S hS
      obtain rfl := eqE (S := S) fun x ↦ by
        cases e : S x
        · rfl
        · exact absurd (hS x e) (Nat.not_lt_zero _)
      exact ⟨η₀⟩
    | succ n ih =>
      intro S hS
      by_cases hn : ∃ x : Fin m, S x = true ∧ x.1 = n
      · obtain ⟨x, hx, rfl⟩ := hn
        obtain ⟨S', s, hS'⟩ := hs.exists_rest hx
        obtain ⟨b⟩ := ih S' fun y hy ↦ by
          refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y (s.apply_right hy))) fun e ↦ ?_
          rw [Fin.ext e, hS'] at hy
          exact Bool.noConfusion hy
        obtain ⟨c, -⟩ := exists_icon_of_sum (hL.isBase_pairs s) (η₁ x) b
        exact ⟨c⟩
      · exact ih S fun y hy ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y hy))
          fun e ↦ hn ⟨y, hy, e⟩
  suffices h : ∀ n : ℕ, ∃ η : ∀ S, F.hom S ⟶ G.hom S, (∀ a, η (single a) = η₁ a) ∧ η E = η₀ ∧
      ∀ {T U W : Fin m → Bool} (s : IsColourSum T U W),
        (∀ x : Fin m, W x = true → x.1 < n) → CommutesAt η s by
    obtain ⟨η, h₁, h₂, h₃⟩ := h m
    refine ⟨{ app := η
              ν_comm := fun {T U W} s {i j} h X Y ↦ h₃ s (fun x _ ↦ x.2) h X Y
              oneIso_comm := fun {S} hS {i j} h ↦ ?_ }, h₁⟩
    obtain rfl := eqE hS
    rw [h₂]
    exact hη₀ i j h
  intro n
  induction n with
  | zero =>
    have hex : ∀ S, ∃ c : F.hom S ⟶ G.hom S,
        (∀ a, S = single a → HEq c (η₁ a)) ∧ (S = E → HEq c η₀) := fun S ↦ by
      by_cases h : ∃ a, S = single a
      · obtain ⟨a, rfl⟩ := h
        refine ⟨η₁ a, fun b e ↦ ?_, fun e ↦ absurd (e ▸ hE) (hs.not_isColourEmpty a)⟩
        obtain rfl := hs.injective e
        exact HEq.rfl
      · by_cases h' : S = E
        · subst h'
          exact ⟨η₀, fun a e ↦ absurd ⟨a, e⟩ h, fun _ ↦ HEq.rfl⟩
        · obtain ⟨c⟩ := key m S fun x _ ↦ x.2
          exact ⟨c, fun a e ↦ absurd ⟨a, e⟩ h, fun e ↦ absurd e h'⟩
    choose η h₁ h₂ using hex
    refine ⟨η, fun a ↦ eq_of_heq (h₁ _ a rfl), eq_of_heq (h₂ _ rfl), fun {T U W} s hW ↦ ?_⟩
    obtain rfl := eqE (S := W) fun x ↦ by
      cases e : W x
      · rfl
      · exact absurd (hW x e) (Nat.not_lt_zero _)
    obtain rfl := eqE (S := T) fun x ↦ (s.apply_eq_false (hE x)).1
    obtain rfl := eqE (S := U) fun x ↦ (s.apply_eq_false (hE x)).2
    intro i j h X Y
    refine ν_comm_of_isColourEmpty_left η hL.isUnitCollage hE s h ?_ X Y
    rw [eq_of_heq (h₂ _ rfl)]
    exact hη₀ i j h
  | succ n ih =>
    obtain ⟨η, h₁, h₂, h₃⟩ := ih
    by_cases hn : n < m
    swap
    · exact ⟨η, h₁, h₂, fun s _ ↦ h₃ s fun x _ ↦ lt_of_lt_of_le x.2 (not_lt.1 hn)⟩
    let a : Fin m := ⟨n, hn⟩
    have hex : ∀ S, ∃ c : F.hom S ⟶ G.hom S,
        (∀ S' (s : IsColourSum (single a) S' S), (∀ x : Fin m, S' x = true → x.1 < n) →
          ∀ {i j : P} (h : i ≤ j) (X : (L.collage (single a)).Cell i j h)
            (Y : (L.collage S').Cell i j h),
            (F.ν s h X Y).hom ≫ (c.app i j h).app (L.times s h X Y) =
              (L'.prod s).map h (((η (single a)).app i j h).app X) (((η S').app i j h).app Y) ≫
                (G.ν s h X Y).hom) ∧
        ((∀ S', IsColourSum (single a) S' S → (∀ x : Fin m, S' x = true → x.1 < n) →
          IsColourEmpty S') → c = η S) := fun S ↦ by
      by_cases h : ∃ S', IsColourSum (single a) S' S ∧ (∀ x : Fin m, S' x = true → x.1 < n) ∧
          ¬ IsColourEmpty S'
      · obtain ⟨S', s, hS', hne⟩ := h
        obtain ⟨c, hc⟩ := exists_icon_of_sum (hL.isBase_pairs s) (η (single a)) (η S')
        refine ⟨c, fun S'' s' _ ↦ ?_, fun h ↦ absurd (h S' s hS') hne⟩
        obtain rfl := s.right_unique s'
        exact hc
      · refine ⟨η S, fun S' s hS' ↦ ?_, fun _ ↦ rfl⟩
        have hemp : IsColourEmpty S' := by
          by_contra hne
          exact h ⟨S', s, hS', hne⟩
        obtain rfl := eqE hemp
        obtain rfl := (hE.sum (single a)).symm.total_unique s
        exact fun {i j} h X Y ↦ ν_comm_of_isColourEmpty_right η hL.isUnitCollage hE s h
          (by rw [h₂]; exact hη₀ i j h) X Y
    choose η' hnew hkeep using hex
    have keep : ∀ S, S a = false → η' S = η S := fun S hS ↦ hkeep S fun S' s _ ↦ by
      rw [s.apply_left (hs.apply_self a)] at hS
      exact Bool.noConfusion hS
    have keep₁ : ∀ b, η' (single b) = η (single b) := fun b ↦ hkeep _ fun S' s _ x ↦ by
      obtain rfl : a = b := (hs b a).1 (s.apply_left (hs.apply_self a))
      cases e : S' x
      · rfl
      · rw [← s.apply_disjoint (T := single a) (x := x)
          (by rw [(hs a x).2 ((hs a x).1 (s.apply_right e))])]
        exact e.symm
    have h₂' : η' E = η₀ := (hkeep E fun S' s _ x ↦ (s.apply_eq_false (hE x)).2).trans h₂
    refine ⟨η', fun b ↦ (keep₁ b).trans (h₁ b), h₂', ?_⟩
    have below : ∀ {S : Fin m → Bool}, (∀ x : Fin m, S x = true → x.1 < n + 1) → S a = false →
        ∀ x : Fin m, S x = true → x.1 < n :=
      fun {S} hS h x hx ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS x hx)) fun e ↦ by
        rw [show x = a from Fin.ext e, h] at hx
        exact Bool.noConfusion hx
    have old : ∀ {T U W} (s : IsColourSum T U W), (∀ x : Fin m, W x = true → x.1 < n + 1) →
        W a = false → CommutesAt η' s := fun {T U W} s hW hA i j h X Y ↦ by
      rw [keep W hA, keep T (s.apply_eq_false hA).1, keep U (s.apply_eq_false hA).2]
      exact h₃ s (below hW hA) h X Y
    have atTop : ∀ {S' S} (s : IsColourSum (single a) S' S),
        (∀ x : Fin m, S x = true → x.1 < n + 1) → CommutesAt η' s := fun {S' S} s hS i j h X Y ↦ by
      have hS'a : S' a = false := s.apply_disjoint (hs.apply_self a)
      have hS' : ∀ x : Fin m, S' x = true → x.1 < n :=
        below (fun x hx ↦ hS x (s.apply_right hx)) hS'a
      rw [keep₁, keep S' hS'a]
      exact hnew S S' s hS' h X Y
    have hleft : ∀ {T U W} (s : IsColourSum T U W), (∀ x : Fin m, W x = true → x.1 < n + 1) →
        T a = true → CommutesAt η' s := fun {T U W} s hW hT ↦ by
      obtain ⟨T', ta, hT'a⟩ := hs.exists_rest hT
      obtain ⟨W', tw, wa⟩ := ta.exists_left s
      exact CommutesAt.of_assoc (h₂ := s) (hL.isBase_pairs ta)
        (atTop ta fun x hx ↦ hW x (s.apply_left hx))
        (old tw (fun x hx ↦ hW x (wa.apply_right hx)) (wa.apply_disjoint (hs.apply_self a)))
        (atTop wa hW)
    intro T U W s hW
    cases hA : W a
    · exact old s hW hA
    · rcases s.apply_or hA with hT | hU
      · exact hleft s hW hT
      · exact (hleft s.symm hW hU).symm s

include hs in
/-- An icon is invertible between two points as soon as it is there at every singleton. -/
theorem isIso_app_of_single (hL : L.IsMoritaLevel) (θ : F ⟶ G) {i j : P} (h : i ≤ j)
    (w : ∀ a, IsIso ((θ.app (single a)).app i j h)) (S : Fin m → Bool) :
    IsIso ((θ.app S).app i j h) := by
  classical
  suffices key : ∀ (n : ℕ) (S : Fin m → Bool), (∀ x : Fin m, S x = true → x.1 < n) →
      IsIso ((θ.app S).app i j h) from key m S fun x _ ↦ x.2
  intro n
  induction n with
  | zero =>
    intro S hS
    have hE : IsColourEmpty S := fun x ↦ by
      cases e : S x
      · rfl
      · exact absurd (hS x e) (Nat.not_lt_zero _)
    obtain ⟨e, he⟩ := LevelData.IsUnitCollage.exists_natIso hL.isUnitCollage hE h
      ((F.hom S).cocontinuous i j h) ((G.hom S).cocontinuous i j h)
      ((F.oneIso hE h).symm ≪≫ G.oneIso hE h)
    have heq : (θ.app S).app i j h = e.hom :=
      NatTrans.ext (funext fun X ↦ LevelData.IsUnitCollage.app_eq hL.isUnitCollage hE h
        ((F.hom S).cocontinuous i j h) ((G.hom S).cocontinuous i j h)
        ((θ.app S).app i j h).app e.hom.app
        (fun v ↦ ((θ.app S).app i j h).naturality v) (fun v ↦ e.hom.naturality v)
        (by rw [he, Iso.trans_hom, Iso.symm_hom, Iso.eq_inv_comp]; exact θ.oneIso_comm hE h) X)
    rw [heq]
    infer_instance
  | succ n ih =>
    intro S hS
    by_cases hn : ∃ x : Fin m, S x = true ∧ x.1 = n
    · obtain ⟨x, hx, rfl⟩ := hn
      obtain ⟨S', s, hS'⟩ := hs.exists_rest hx
      have := ih S' fun y hy ↦ by
        refine lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y (s.apply_right hy))) fun e ↦ ?_
        rw [Fin.ext e, hS'] at hy
        exact Bool.noConfusion hy
      have := w x
      refine (hL.isBase_pairs s i j h).isIso_of_isIso_app ((F.hom S).cocontinuous i j h)
        ((G.hom S).cocontinuous i j h) _ fun p ↦ ?_
      have : IsIso ((L'.prod s).map h (((θ.app (single x)).app i j h).app p.1)
          (((θ.app S').app i j h).app p.2)) :=
        inferInstanceAs (IsIso (((L'.prod s).pairs i j h).map
          (Iso.prod (asIso (((θ.app (single x)).app i j h).app p.1))
            (asIso (((θ.app S').app i j h).app p.2))).hom))
      have : IsIso ((F.ν s h p.1 p.2).hom ≫
          ((θ.app S).app i j h).app (L.times s h p.1 p.2)) := by
        rw [θ.ν_comm]
        infer_instance
      exact IsIso.of_isIso_comp_left (F.ν s h p.1 p.2).hom
        (((θ.app S).app i j h).app (L.times s h p.1 p.2))
    · exact ih S fun y hy ↦ lt_of_le_of_ne (Nat.lt_succ_iff.1 (hS y hy))
        fun e ↦ hn ⟨y, hy, e⟩

end LevelHom

end BraidedDualizability.TensModel

end
