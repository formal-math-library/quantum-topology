import Canon.RepresentationTheory.HarishChandraBimodule.CharacterDModule

universe v₁ v₂ v₃ v u₁ u₂ u₃ u

open CategoryTheory MonoidalCategory

namespace CategoryTheory.HorocycleCorrespondence

variable (DG : Type u₃) [Category.{v₃} DG] [HasShift DG ℤ]

/-- The identity correspondence of relative dimension `n` (all four functors `𝟭`). -/
def idCorr (n : ℕ) : HorocycleCorrespondence DG DG DG where
  pullF := 𝟭 DG
  pushF := 𝟭 DG
  pushPr := 𝟭 DG
  shriekPr := 𝟭 DG
  adjF := Adjunction.id
  adjPr := Adjunction.id
  dimB := n

/-- For the identity correspondence of relative dimension `n`, `ĈH` is the shift `[n]`
(not `[-n]`, not `𝟭`). -/
theorem chFunctor_idCorr (n : ℕ) : (idCorr DG n).chFunctor = shiftFunctor DG (n : ℤ) := by
  rfl

/-- For the identity correspondence of relative dimension `n`, `ĤC` is the shift `[-n]`. -/
theorem hcFunctor_idCorr (n : ℕ) : (idCorr DG n).hcFunctor = shiftFunctor DG (-(n : ℤ)) := by
  rfl

/-- The correspondence on the one-object category: all four functors `𝟭`, `dim B = 0`.
Degenerate (the point); the source's `D_G(G)`, `D_G(G × B)`, `DPζ̂` are not in Mathlib/Canon. -/
def pointCorr :
    HorocycleCorrespondence (Discrete PUnit.{1}) (Discrete PUnit.{1}) (Discrete PUnit.{1}) where
  pullF := 𝟭 _
  pushF := 𝟭 _
  pushPr := 𝟭 _
  shriekPr := 𝟭 _
  adjF := Adjunction.id
  adjPr := Adjunction.id
  dimB := 0

variable {DP : Type u₁} [Category.{v₁} DP] {DGB : Type u₂} [Category.{v₂} DGB]
  {DG} (h : HorocycleCorrespondence DP DGB DG)

/-- `ĤC` is right adjoint to `ĈH` (from `f^* ⊣ f_*`, `pr_* ⊣ pr^!`, `[d] ⊣ [-d]`). -/
theorem nonempty_chFunctor_adjunction : Nonempty (h.chFunctor ⊣ h.hcFunctor) :=
  ⟨h.adjF.comp (h.adjPr.comp (shiftEquiv DG (h.dimB : ℤ)).toAdjunction)⟩

variable [Preadditive DG] [Limits.HasZeroObject DG] [∀ n : ℤ, (shiftFunctor DG n).Additive]
  [Pretriangulated DG]

/-- Every shift `ĈH(A)[m]` lies in `DCSζ̂(G)`. -/
theorem shift_chFunctor_mem_derivedCharacterSheaves (A : DP) (m : ℤ) :
    h.derivedCharacterSheaves ((h.chFunctor.obj A)⟦m⟧) :=
  fun P _ _ hQ => P.le_shift m _ (hQ _ ⟨A, ⟨Iso.refl _⟩⟩)

/-- `DCSζ̂(G)` is contained in every isomorphism-closed triangulated subcategory containing all
`ĈH(A)`. -/
theorem derivedCharacterSheaves_le (P : ObjectProperty DG) [P.IsTriangulated]
    [P.IsClosedUnderIsomorphisms] (hP : ∀ A, P (h.chFunctor.obj A)) :
    h.derivedCharacterSheaves ≤ P :=
  fun _ hX => hX P inferInstance inferInstance fun _ ⟨A, ⟨e⟩⟩ => P.prop_of_iso e (hP A)

/-- Character sheaves are perverse objects of `DCSζ̂(G)`. -/
theorem characterSheaves_le (t : Triangulated.TStructure DG) :
    h.characterSheaves t ≤ h.derivedCharacterSheaves ∧ h.characterSheaves t ≤ t.heart :=
  ⟨inf_le_left, inf_le_right⟩

/-- A perverse `ĈH(A)` is a character sheaf. -/
theorem chFunctor_mem_characterSheaves (t : Triangulated.TStructure DG) (A : DP)
    (hA : t.heart (h.chFunctor.obj A)) : h.characterSheaves t (h.chFunctor.obj A) :=
  ⟨fun _ _ _ hQ => hQ _ ⟨A, ⟨Iso.refl _⟩⟩, hA⟩

/-- Degenerate case: for the identity correspondence `ĈH = [n]` is essentially surjective, so
`DCSζ̂(G)` is everything and `CSζ̂` is the whole heart of `t`. -/
theorem characterSheaves_idCorr (n : ℕ) (t : Triangulated.TStructure DG) :
    (idCorr DG n).characterSheaves t = t.heart :=
  le_antisymm inf_le_right fun X hX => ⟨fun _ _ _ hQ => hQ _
    ⟨X⟦-(n : ℤ)⟧, ⟨(shiftFunctorCompIsoId DG (-(n : ℤ)) n (by omega)).app X⟩⟩, hX⟩

/-- Degenerate case: if `DPζ̂` has no objects, `DCSζ̂(G)` consists exactly of the zero objects of
`D_G(G)`. -/
theorem derivedCharacterSheaves_of_isEmpty [IsEmpty DP] (X : DG) :
    h.derivedCharacterSheaves X ↔ Limits.IsZero X := by
  constructor
  · intro hX
    let P : ObjectProperty DG := fun Y => Limits.IsZero Y
    have : P.IsClosedUnderIsomorphisms := ⟨fun e hY => hY.of_iso e.symm⟩
    have : P.IsTriangulated :=
      { exists_zero := ⟨_, Limits.isZero_zero DG, Limits.isZero_zero DG⟩
        isStableUnderShiftBy := fun a => ⟨fun Y hY => (shiftFunctor DG a).map_isZero hY⟩
        ext₂' := fun T hT h₁ h₃ =>
          P.le_isoClosure _ (Pretriangulated.Triangle.isZero₂_of_isZero₁₃ _ hT h₁ h₃) }
    exact hX P inferInstance inferInstance fun _ ⟨A, _⟩ => isEmptyElim A
  · intro hX P _ _ _
    obtain ⟨Z, hZ, hPZ⟩ := P.exists_prop_of_containsZero
    exact P.prop_of_iso (hZ.iso hX) hPZ

end CategoryTheory.HorocycleCorrespondence

namespace CategoryTheory.MonoidalCategory

open MonoidalLeftAction Functor.LaxLeftLinear

open scoped MonoidalLeftAction

/-- The monoidal functor `x ↦ x²` of `Discrete (Multiplicative ℕ)` (`n ↦ 2n` additively). -/
abbrev squareFunctor : Discrete (Multiplicative ℕ) ⥤ Discrete (Multiplicative ℕ) :=
  Discrete.monoidalFunctor (powMonoidHom 2)

/-- Restricting the regular action of `Multiplicative ℕ` along `x ↦ x²`: `3 ⊙ 1 = 2·3 + 1 = 7`
(additively), not `1` (trivial action) nor `4` (no restriction). -/
theorem restrictAction_squareFunctor :
    Discrete.as (MonoidalLeftActionStruct.actionObj
      (D := RestrictAction squareFunctor (Discrete (Multiplicative ℕ)))
        (Discrete.mk (Multiplicative.ofAdd 3)) (Discrete.mk (Multiplicative.ofAdd 1)) :
          Discrete (Multiplicative ℕ)) =
      Multiplicative.ofAdd 7 := by
  rfl

section Restrict

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {D : Type u} [Category.{v} D]
  [MonoidalLeftAction B D]

/-- An object of `D` seen in `res_f D`. -/
abbrev restrictActionUp (d : D) : RestrictAction F D := d

/-- The associator of `res_f D` is that of `D` after `δ F : F(a ⊗ a') → F a ⊗ F a'`:
`(a ⊗ a') ⊙ d = F(a ⊗ a') ⊙ d → (F a ⊗ F a') ⊙ d → F a ⊙ (F a' ⊙ d)`. -/
theorem restrictAction_associator_hom (a a' : A) (d : D) :
    ((αₗ a a' (restrictActionUp F d)).hom :
      (a ⊗ a') ⊙ₗ restrictActionUp F d ⟶ a ⊙ₗ a' ⊙ₗ restrictActionUp F d) =
      (δ F a a' ⊵ₗ d) ≫ (αₗ (F.obj a) (F.obj a') d).hom := by
  rfl

/-- The unitor of `res_f D` is that of `D` after `η F : F(𝟙) → 𝟙`. -/
theorem restrictAction_leftUnitor_hom (d : D) :
    ((λₗ[A] (restrictActionUp F d)).hom : 𝟙_ A ⊙ₗ restrictActionUp F d ⟶ restrictActionUp F d) =
      (η F ⊵ₗ d) ≫ (λₗ[B] d).hom := by
  rfl

end Restrict

namespace RegularInduction

open Functor.OplaxLeftLinear Functor.LaxMonoidal Functor.OplaxMonoidal

section Helper

variable {C : Type*} [Category* C] [MonoidalCategory C] {D : Type*} [Category* D]
  {D' : Type*} [Category* D'] [MonoidalLeftAction C D] [MonoidalLeftAction C D']

/-- A left-linear structure from invertible lineators satisfying the lax axioms. -/
@[instance_reducible]
def leftLinearOfIso (G : D ⥤ D') (m : ∀ (c : C) (d : D), c ⊙ₗ G.obj d ≅ G.obj (c ⊙ₗ d))
    (h₁ : ∀ {c c' : C} (f : c ⟶ c') (d : D),
      f ⊵ₗ G.obj d ≫ (m c' d).hom = (m c d).hom ≫ G.map (f ⊵ₗ d))
    (h₂ : ∀ (c : C) {d d' : D} (f : d ⟶ d'),
      c ⊴ₗ G.map f ≫ (m c d').hom = (m c d).hom ≫ G.map (c ⊴ₗ f))
    (h₃ : ∀ (c c' : C) (d : D), (m (c ⊗ c') d).hom ≫ G.map (αₗ c c' d).hom =
      (αₗ c c' (G.obj d)).hom ≫ c ⊴ₗ (m c' d).hom ≫ (m c (c' ⊙ₗ d)).hom)
    (h₄ : ∀ d : D, (λₗ (G.obj d)).hom = (m (𝟙_ C) d).hom ≫ G.map (λₗ d).hom) :
    G.LeftLinear C where
  μₗ c d := (m c d).hom
  δₗ c d := (m c d).inv
  μₗ_naturality_left := h₁
  μₗ_naturality_right := h₂
  μₗ_associativity := h₃
  μₗ_unitality := h₄
  δₗ_naturality_left f d := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact (h₁ f d).symm
  δₗ_naturality_right c _ _ f := by
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]; exact (h₂ c f).symm
  δₗ_associativity c c' d := by
    rw [← cancel_epi (m (c ⊗ c') d).hom, Iso.hom_inv_id_assoc, ← Category.assoc,
      ← Category.assoc, h₃]
    simp [← actionHomRight_comp]
  δₗ_unitality_inv d := by
    rw [← cancel_mono (m (𝟙_ C) d).hom, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      Iso.inv_comp_eq, h₄]
    simp [← G.map_comp]
  μₗ_comp_δₗ c d := (m c d).hom_inv_id
  δₗ_comp_μₗ c d := (m c d).inv_hom_id

end Helper

section Regular

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]

/-- `F` as a functor `A → res_F B`, the unit of `ind_F A = B`. -/
def unitFun : A ⥤ RestrictAction F B := F

/-- `F` is `A`-linear `A → res_F B`, with lineator the monoidal structure `μ` of `F`. -/
instance unitFun.leftLinear : (unitFun F).LeftLinear A :=
  leftLinearOfIso (unitFun F) (fun a x => Functor.Monoidal.μIso F a x)
    (fun f x => μ_natural_left F f x) (fun a _ _ f => μ_natural_right F a f)
    (fun a a' x => by
      change μ F _ _ ≫ F.map (α_ a a' x).hom =
        ((δ F a a' ▷ F.obj x) ≫ (α_ _ _ _).hom) ≫ F.obj a ◁ μ F a' x ≫ μ F a (a' ⊗ x)
      rw [Category.assoc, ← Functor.LaxMonoidal.associativity, ← comp_whiskerRight_assoc]
      simp)
    (fun x => by
      change (η F ▷ F.obj x) ≫ (λ_ _).hom = μ F _ _ ≫ F.map (λ_ x).hom
      simp)

/-- The lineator of the unit `F` is the monoidal structure `μ F`. -/
theorem unitFun_μₗ (a x : A) : μₗ (unitFun F) a x = μ F a x := rfl

variable {E : Type u₂} [Category.{v₂} E] [MonoidalLeftAction B E]

/-- `b ↦ b ⊙ e`, the free `B`-module functor on `e`. -/
@[simps]
def actR (e : E) : B ⥤ E where
  obj b := b ⊙ₗ e
  map f := f ⊵ₗ e

/-- `b ↦ b ⊙ e` is `B`-linear, with lineator the inverse associator. -/
instance actR.leftLinear (e : E) : (actR (B := B) e).LeftLinear B :=
  leftLinearOfIso (actR e) (fun b b' => (αₗ b b' e).symm)
    (fun f b' => by
      change f ⊵ₗ (b' ⊙ₗ e) ≫ (αₗ _ b' e).inv = (αₗ _ b' e).inv ≫ (f ▷ b') ⊵ₗ e
      rw [whiskerRight_actionHomLeft]; simp)
    (fun b _ _ f => by
      change b ⊴ₗ (f ⊵ₗ e) ≫ (αₗ b _ e).inv = (αₗ b _ e).inv ≫ (b ◁ f) ⊵ₗ e
      rw [whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc])
    (fun b b' b'' => by
      change (αₗ (b ⊗ b') b'' e).inv ≫ (α_ b b' b'').hom ⊵ₗ e =
        (αₗ b b' (b'' ⊙ₗ e)).hom ≫ b ⊴ₗ (αₗ b' b'' e).inv ≫ (αₗ b (b' ⊗ b'') e).inv
      rw [Iso.inv_comp_eq, ← associator_actionHom_assoc]
      simp [← actionHomRight_comp_assoc])
    (fun b => by
      change (λₗ (b ⊙ₗ e)).hom = (αₗ (𝟙_ B) b e).inv ≫ (λ_ b).hom ⊵ₗ e
      simp)

section Kappa

variable (H : B ⥤ E) [H.LeftLinear B]

/-- A `B`-linear `H : B → E` is `b ↦ b ⊙ H 𝟙`: `H b → H(b ⊗ 𝟙) → b ⊙ H 𝟙`. -/
def kap (b : B) : H.obj b ⟶ b ⊙ₗ H.obj (𝟙_ B) := H.map (ρ_ b).inv ≫ δₗ H b (𝟙_ B)

/-- The inverse of `kap`. -/
def kapInv (b : B) : b ⊙ₗ H.obj (𝟙_ B) ⟶ H.obj b := μₗ H b (𝟙_ B) ≫ H.map (ρ_ b).hom

/-- `kapInv` is a right inverse of `kap`. -/
@[reassoc (attr := simp)]
theorem kap_kapInv (b : B) : kap H b ≫ kapInv H b = 𝟙 _ := by
  simp [kap, kapInv]

/-- `kapInv` is a left inverse of `kap`. -/
@[reassoc (attr := simp)]
theorem kapInv_kap (b : B) : kapInv H b ≫ kap H b = 𝟙 _ := by
  simp only [kap, kapInv, Category.assoc, ← H.map_comp_assoc, Iso.hom_inv_id, H.map_id,
    Category.id_comp]
  exact Functor.LeftLinear.μₗ_comp_δₗ H b (𝟙_ B)

instance (b : B) : IsIso (kap H b) := ⟨kapInv H b, kap_kapInv H b, kapInv_kap H b⟩

/-- `kap` is natural. -/
@[reassoc]
theorem kap_natural {b b' : B} (f : b ⟶ b') :
    H.map f ≫ kap H b' = kap H b ≫ f ⊵ₗ H.obj (𝟙_ B) := by
  change H.map f ≫ H.map (ρ_ b').inv ≫ δₗ H b' (𝟙_ B) =
    (H.map (ρ_ b).inv ≫ δₗ H b (𝟙_ B)) ≫ f ⊵ₗ H.obj (𝟙_ B)
  rw [Category.assoc, ← δₗ_naturality_left, ← H.map_comp_assoc, ← H.map_comp_assoc]
  congr 2
  exact (rightUnitor_inv_naturality f)

/-- `kap` is compatible with the lineator of `H`. -/
theorem kap_linear (b y : B) :
    μₗ H b y ≫ kap H (b ⊙ₗ y) = (b ⊴ₗ kap H y) ≫ (αₗ b y (H.obj (𝟙_ B))).inv := by
  unfold kap
  rw [← cancel_mono (αₗ b y (H.obj (𝟙_ B))).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  erw [δₗ_associativity]
  have hh : (ρ_ (b ⊙ₗ y)).inv ≫ (αₗ b y (𝟙_ B)).hom = b ⊴ₗ (ρ_ y).inv := by
    change (ρ_ (b ⊗ y)).inv ≫ (α_ b y _).hom = b ◁ (ρ_ y).inv
    simp
  rw [← H.map_comp_assoc, hh, ← μₗ_naturality_right_assoc]
  erw [Functor.LeftLinear.μₗ_comp_δₗ_assoc]
  rw [actionHomRight_comp]

/-- `kapInv` is natural. -/
@[reassoc]
theorem kapInv_natural {b b' : B} (f : b ⟶ b') :
    f ⊵ₗ H.obj (𝟙_ B) ≫ kapInv H b' = kapInv H b ≫ H.map f := by
  rw [← cancel_epi (kap H b), ← kap_natural_assoc]
  simp

/-- `kapInv` is compatible with the lineator of `H`. -/
theorem kapInv_linear (b y : B) :
    (αₗ b y (H.obj (𝟙_ B))).inv ≫ kapInv H (b ⊙ₗ y) = (b ⊴ₗ kapInv H y) ≫ μₗ H b y := by
  rw [← cancel_epi (b ⊴ₗ kap H y), ← reassoc_of% kap_linear H]
  simp only [kap_kapInv, Category.comp_id, ← actionHomRight_comp_assoc, Category.id_comp,
    actionHomRight_id]

end Kappa

variable {H₁ H₂ : B ⥤ E} [H₁.LeftLinear B] [H₂.LeftLinear B]

/-- The `B`-linear transformation `H₁ → H₂` determined by `φ : H₁ 𝟙 → H₂ 𝟙`. -/
@[simps]
def extNat (φ : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B)) : H₁ ⟶ H₂ where
  app b := kap H₁ b ≫ b ⊴ₗ φ ≫ kapInv H₂ b
  naturality {b b'} f := by
    rw [reassoc_of% kap_natural H₁ f, ← action_exchange_assoc, kapInv_natural]
    simp

/-- `extNat φ` is `B`-linear. -/
theorem extNat_linear (φ : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B)) (b y : B) :
    μₗ H₁ b y ≫ (extNat φ).app (b ⊙ₗ y) = (b ⊴ₗ (extNat φ).app y) ≫ μₗ H₂ b y := by
  have hn : (αₗ b y (H₁.obj (𝟙_ B))).inv ≫ (b ⊙ₗ y) ⊴ₗ φ =
      b ⊴ₗ y ⊴ₗ φ ≫ (αₗ b y (H₂.obj (𝟙_ B))).inv := by
    simp
  simp only [extNat_app, reassoc_of% kap_linear H₁, actionHomRight_comp_assoc]
  rw [reassoc_of% hn, kapInv_linear]

/-- A `B`-linear transformation out of `B` is `extNat` of its value at `𝟙`. -/
theorem eq_extNat (τ : H₁ ⟶ H₂)
    (hτ : ∀ b y : B, μₗ H₁ b y ≫ τ.app (b ⊙ₗ y) = (b ⊴ₗ τ.app y) ≫ μₗ H₂ b y) :
    τ = extNat (τ.app (𝟙_ B)) := by
  ext b
  rw [extNat_app, kap, kapInv, Category.assoc, ← reassoc_of% (hτ b (𝟙_ B)),
    Functor.LeftLinear.δₗ_comp_μₗ_assoc]
  have := τ.naturality (ρ_ b).inv
  erw [reassoc_of% this]
  simp [← H₂.map_comp]

/-- `extNat` preserves composition. -/
theorem extNat_comp (φ : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B)) {H₃ : B ⥤ E} [H₃.LeftLinear B]
    (ψ : H₂.obj (𝟙_ B) ⟶ H₃.obj (𝟙_ B)) : extNat φ ≫ extNat ψ = extNat (φ ≫ ψ) := by
  ext b
  simp [actionHomRight_comp]

/-- `extNat` preserves identities. -/
theorem extNat_id : extNat (𝟙 (H₁.obj (𝟙_ B))) = 𝟙 H₁ := by
  ext b
  simp

section Lift

variable (G : A ⥤ RestrictAction F E) [G.LeftLinear A]

/-- `G` read as an `E`-valued functor. -/
def Gd : A ⥤ E := G

/-- The lineator of `G`, read in `E`: `F a ⊙ G x → G (a ⊗ x)`. -/
def μd (a x : A) : F.obj a ⊙ₗ (Gd F G).obj x ⟶ (Gd F G).obj (a ⊗ x) := μₗ G a x

/-- The inverse lineator of `G`, read in `E`. -/
def δd (a x : A) : (Gd F G).obj (a ⊗ x) ⟶ F.obj a ⊙ₗ (Gd F G).obj x := δₗ G a x

/-- `μd` then `δd` is the identity. -/
@[reassoc (attr := simp)]
theorem μd_δd (a x : A) : μd F G a x ≫ δd F G a x = 𝟙 _ :=
  Functor.LeftLinear.μₗ_comp_δₗ G a x

/-- `δd` then `μd` is the identity. -/
@[reassoc (attr := simp)]
theorem δd_μd (a x : A) : δd F G a x ≫ μd F G a x = 𝟙 _ :=
  Functor.LeftLinear.δₗ_comp_μₗ G a x

/-- `μd` is natural in the acting object. -/
@[reassoc]
theorem μd_natural_left {a a' : A} (f : a ⟶ a') (x : A) :
    F.map f ⊵ₗ (Gd F G).obj x ≫ μd F G a' x = μd F G a x ≫ (Gd F G).map (f ▷ x) :=
  μₗ_naturality_left G f x

/-- `μd` is natural in the acted-on object. -/
@[reassoc]
theorem μd_natural_right (a : A) {x x' : A} (f : x ⟶ x') :
    F.obj a ⊴ₗ (Gd F G).map f ≫ μd F G a x' = μd F G a x ≫ (Gd F G).map (a ◁ f) :=
  μₗ_naturality_right G a f

/-- `μd` is associative, through the restricted associator. -/
@[reassoc]
theorem μd_assoc (a a' x : A) :
    μd F G (a ⊗ a') x ≫ (Gd F G).map (α_ a a' x).hom =
      δ F a a' ⊵ₗ (Gd F G).obj x ≫ (αₗ (F.obj a) (F.obj a') ((Gd F G).obj x)).hom ≫
        F.obj a ⊴ₗ μd F G a' x ≫ μd F G a (a' ⊗ x) := by
  have h := μₗ_associativity G a a' x
  rw [restrictAction_associator_hom F (D := E) a a' (G.obj x)] at h
  exact h.trans (Category.assoc _ _ _)

/-- `F a ⊙ G 𝟙 ≅ G (a ⊗ 𝟙) ≅ G a`. -/
@[simps]
def liftIsoApp (a : A) : F.obj a ⊙ₗ (Gd F G).obj (𝟙_ A) ≅ (Gd F G).obj a where
  hom := μd F G a (𝟙_ A) ≫ (Gd F G).map (ρ_ a).hom
  inv := (Gd F G).map (ρ_ a).inv ≫ δd F G a (𝟙_ A)
  hom_inv_id := by
    rw [Category.assoc, ← Functor.map_comp_assoc, Iso.hom_inv_id]
    erw [CategoryTheory.Functor.map_id]
    simp
  inv_hom_id := by
    rw [Category.assoc, δd_μd_assoc, ← Functor.map_comp, Iso.inv_hom_id]
    erw [CategoryTheory.Functor.map_id]

/-- The isomorphism `unit ⋙ H ≅ G` of the lift, `H = (− ⊙ G 𝟙)`. -/
def liftIso : F ⋙ actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A)) ≅ Gd F G :=
  NatIso.ofComponents (fun a => liftIsoApp F G a)
    (fun {a a'} f => by
      change F.map f ⊵ₗ _ ≫ μd F G a' (𝟙_ A) ≫ (Gd F G).map (ρ_ a').hom =
        (μd F G a (𝟙_ A) ≫ (Gd F G).map (ρ_ a).hom) ≫ (Gd F G).map f
      rw [μd_natural_left_assoc, ← Functor.map_comp, rightUnitor_naturality, Functor.map_comp,
        Category.assoc])

/-- `liftIso` is `A`-linear. -/
theorem liftIso_compat (a x : A) :
    μₗ (actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A))) (F.obj a) ((unitFun F).obj x) ≫
        (actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A))).map (μₗ (unitFun F) a x) ≫
          (liftIso F G).hom.app (a ⊙ₗ x) =
      (F.obj a ⊴ₗ (liftIso F G).hom.app x) ≫ μd F G a x := by
  change (αₗ (F.obj a) (F.obj x) ((Gd F G).obj (𝟙_ A))).inv ≫ (μ F a x ⊵ₗ _) ≫
      μd F G (a ⊗ x) (𝟙_ A) ≫ (Gd F G).map (ρ_ (a ⊗ x)).hom =
    F.obj a ⊴ₗ (μd F G x (𝟙_ A) ≫ (Gd F G).map (ρ_ x).hom) ≫ μd F G a x
  rw [rightUnitor_tensor_hom, Functor.map_comp, μd_assoc_assoc, ← comp_actionHomLeft_assoc,
    Functor.Monoidal.μ_δ, id_actionHomLeft, Category.id_comp, Iso.inv_hom_id_assoc,
    ← μd_natural_right, actionHomRight_comp_assoc]

end Lift

section Unique

/-- `kap` at `F a`, against `ε F`. -/
@[reassoc]
theorem kap_F (H : B ⥤ E) [H.LeftLinear B] (a : A) :
    kap H (F.obj a) ≫ F.obj a ⊴ₗ H.map (ε F) =
      H.map (F.map (ρ_ a).inv ≫ δ F a (𝟙_ A)) ≫ δₗ H (F.obj a) (F.obj (𝟙_ A)) := by
  unfold kap
  rw [Category.assoc, ← δₗ_naturality_right, ← H.map_comp_assoc]
  congr 2
  change (ρ_ (F.obj a)).inv ≫ F.obj a ◁ ε F = _
  simp

/-- `kapInv` at `F a`, against `η F`. -/
theorem kapInv_F (H : B ⥤ E) [H.LeftLinear B] (a : A) :
    F.obj a ⊴ₗ H.map (η F) ≫ kapInv H (F.obj a) =
      μₗ H (F.obj a) (F.obj (𝟙_ A)) ≫ H.map (μ F a (𝟙_ A) ≫ F.map (ρ_ a).hom) := by
  unfold kapInv
  rw [μₗ_naturality_right_assoc, ← H.map_comp]
  congr 2
  change F.obj a ◁ η F ≫ (ρ_ (F.obj a)).hom = _
  simp

variable (θ : F ⋙ H₁ ≅ F ⋙ H₂)

/-- `H₁ 𝟙 → H₁ (F 𝟙) → H₂ (F 𝟙) → H₂ 𝟙`, the value at `𝟙` of the lifted isomorphism. -/
def phi : H₁.obj (𝟙_ B) ⟶ H₂.obj (𝟙_ B) := H₁.map (ε F) ≫ θ.hom.app (𝟙_ A) ≫ H₂.map (η F)

omit [MonoidalLeftAction B E] [H₁.LeftLinear B] [H₂.LeftLinear B] in
/-- `phi θ ≫ phi θ.symm = 𝟙`. -/
theorem phi_comp_phi_symm : phi F θ ≫ phi F θ.symm = 𝟙 _ := by
  simp [phi, ← H₂.map_comp_assoc]

/-- The `B`-linear isomorphism `H₁ ≅ H₂` lifting `θ`. -/
@[simps]
def liftIsoB : H₁ ≅ H₂ where
  hom := extNat (phi F θ)
  inv := extNat (phi F θ.symm)
  hom_inv_id := by rw [extNat_comp, phi_comp_phi_symm, extNat_id]
  inv_hom_id := by
    have h := phi_comp_phi_symm F θ.symm
    rw [Iso.symm_symm_eq] at h
    rw [extNat_comp, h, extNat_id]

/-- `liftIsoB θ` restricts to `θ` along the unit. -/
theorem liftIsoB_app (a : A)
    (h : μₗ H₁ (F.obj a) (F.obj (𝟙_ A)) ≫ H₁.map (μ F a (𝟙_ A)) ≫ θ.hom.app (a ⊗ 𝟙_ A) =
      (F.obj a ⊴ₗ θ.hom.app (𝟙_ A)) ≫ μₗ H₂ (F.obj a) (F.obj (𝟙_ A)) ≫
        H₂.map (μ F a (𝟙_ A))) :
    (extNat (phi F θ)).app (F.obj a) = θ.hom.app a := by
  rw [extNat_app, phi, actionHomRight_comp, actionHomRight_comp]
  simp only [Category.assoc]
  rw [kap_F_assoc, kapInv_F, H₂.map_comp, ← reassoc_of% h,
    Functor.LeftLinear.δₗ_comp_μₗ_assoc, ← H₁.map_comp_assoc]
  simp only [Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  have hn := θ.hom.naturality (ρ_ a).inv
  erw [reassoc_of% hn]
  simp [← H₂.map_comp, ← F.map_comp]

/-- `liftIsoB θ` is the only `B`-linear lift of `θ`. -/
theorem liftIsoB_unique (θ' : H₁ ≅ H₂)
    (h : Functor.isoWhiskerLeft (unitFun F) θ' = θ)
    (hl : ∀ (b y : B), μₗ H₁ b y ≫ θ'.hom.app (b ⊙ₗ y) = (b ⊴ₗ θ'.hom.app y) ≫ μₗ H₂ b y) :
    θ' = liftIsoB F θ := by
  ext1
  rw [eq_extNat θ'.hom hl, liftIsoB_hom]
  congr 1
  have h1 : θ'.hom.app (F.obj (𝟙_ A)) = θ.hom.app (𝟙_ A) := by
    rw [← h]; rfl
  rw [phi, ← h1, θ'.hom.naturality_assoc, ← H₂.map_comp]
  simp

end Unique

/-- `ind_F A = B`: `B` with its regular action and the unit `F : A → res_F B` is the
induction of the regular `A`-module category `A` along a monoidal functor `F : A → B`. -/
def regularInduction : Induction F A B where
  unit := unitFun F
  exists_lift E _ _ G _ := ⟨actR (B := B) (E := E) ((Gd F G).obj (𝟙_ A)), inferInstance,
    liftIso F G, liftIso_compat F G⟩
  unique_lift E _ _ H₁ H₂ _ _ θ hθ := ⟨liftIsoB F θ,
    ⟨fun b y => extNat_linear _ b y, by
      ext a
      exact liftIsoB_app F θ a (hθ a (𝟙_ A))⟩,
    fun θ' ⟨hl, h⟩ => liftIsoB_unique F θ θ' h hl⟩

end Regular

end RegularInduction

section Regular

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal]

/-- The source's example `ind_f QCoh(Y₂) = QCoh(Y₁)`: `B` with its regular action (unit `F`) is
the induction of the regular `A`-module category `A` along a monoidal functor `F : A → B`. -/
theorem nonempty_induction_regular : Nonempty (Induction F A B) :=
  ⟨RegularInduction.regularInduction F⟩

/-- Degenerate case `F = 𝟭`: the regular `A`-module category `A` is its own induction along the
identity (`ind_𝟭 A = A`, unit `𝟭 A`). -/
theorem nonempty_induction_id : Nonempty (Induction (𝟭 A) A A) :=
  ⟨RegularInduction.regularInduction (𝟭 A)⟩

end Regular

section RestrictLeftLinear

open Functor.OplaxLeftLinear

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] (F : A ⥤ B) [F.Monoidal] {D : Type u} [Category.{v} D]
  [MonoidalLeftAction B D] {E : Type u₃} [Category.{v₃} E] [MonoidalLeftAction B E]

/-- `res_f` on 1-morphisms: the lineator of `res_f H` at `(a, d)` is the lineator `μ_H(f^*a, d)`
of `H`. Proved through the inverse lineators (`μ = δ⁻¹` on both sides), not by unfolding `μ`. -/
theorem restrictLeftLinear_μₗ (H : D ⥤ E) [H.LeftLinear B] (a : A) (d : D) :
    letI := restrictLeftLinear F H
    μₗ (show RestrictAction F D ⥤ RestrictAction F E from H) a d = μₗ H (F.obj a) d :=
  letI := restrictLeftLinear F H
  (Functor.LeftLinear.inv_δₗ (show RestrictAction F D ⥤ RestrictAction F E from H) a d).symm.trans
    (Functor.LeftLinear.inv_δₗ H (F.obj a) d)

/-- Degenerate case `F = 𝟭`: restricting a `B`-linear `H` along the identity keeps its lineator,
`μ_{res H}(b, d) = μ_H(b, d)`. -/
theorem restrictLeftLinear_id_μₗ (H : D ⥤ E) [H.LeftLinear B] (b : B) (d : D) :
    letI := restrictLeftLinear (𝟭 B) H
    μₗ (show RestrictAction (𝟭 B) D ⥤ RestrictAction (𝟭 B) E from H) b d = μₗ H b d :=
  restrictLeftLinear_μₗ (𝟭 B) H b d

end RestrictLeftLinear

/-- The monoidal category `Discrete (Multiplicative ℕ)`. -/
abbrev DMul : Type := Discrete (Multiplicative ℕ)

/-- The free module functor `b ↦ b ⊙ e` (lineator `α⁻¹`) restricted along `x ↦ x²`: its
restricted lineator at `(a, b)` is `(αₗ (a²) b e)⁻¹ : a² ⊙ (b ⊙ e) → (a² ⊗ b) ⊙ e`, at the
acting object `F a = a²` (not `a`, not `𝟙`). -/
theorem restrictLeftLinear_actR_squareFunctor {E : Type} [Category.{0} E]
    [MonoidalLeftAction DMul E] (e : E) (a b : DMul) :
    μₗ (self := (restrictLeftLinear squareFunctor
      (RegularInduction.actR (B := DMul) e)).toLaxLeftLinear) _ a b =
        (αₗ (squareFunctor.obj a) b e).inv :=
  restrictLeftLinear_μₗ squareFunctor (RegularInduction.actR (B := DMul) e) a b

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A] {B : Type u₂} [Category.{v₂} B]
  [MonoidalCategory B] {F : A ⥤ B} [F.Monoidal] {C₂ : Type u} [Category.{v} C₂]
  [MonoidalLeftAction A C₂] {obj : Type u₃} [Category.{v₃} obj] [MonoidalLeftAction B obj]

/-- `B`-linear isomorphisms out of `ind_f C₂` are determined by their values on the image of the
unit. -/
theorem Induction.iso_ext (I : Induction F C₂ obj) {E : Type u₃} [Category.{v₃} E]
    [MonoidalLeftAction B E] {H₁ H₂ : obj ⥤ E} [H₁.LeftLinear B] [H₂.LeftLinear B]
    (θ₁ θ₂ : H₁ ≅ H₂)
    (h₁ : ∀ (b : B) (y : obj), μₗ H₁ b y ≫ θ₁.hom.app (b ⊙ₗ y) = (b ⊴ₗ θ₁.hom.app y) ≫ μₗ H₂ b y)
    (h₂ : ∀ (b : B) (y : obj), μₗ H₁ b y ≫ θ₂.hom.app (b ⊙ₗ y) = (b ⊴ₗ θ₂.hom.app y) ≫ μₗ H₂ b y)
    (h : ∀ x, θ₁.hom.app (I.unit.obj x) = θ₂.hom.app (I.unit.obj x)) : θ₁ = θ₂ := by
  have hθ : ∀ (a : A) (x : C₂), μₗ H₁ (F.obj a) (I.unit.obj x) ≫ H₁.map (μₗ I.unit a x) ≫
      (Functor.isoWhiskerLeft I.unit θ₁).hom.app (a ⊙ₗ x) =
        (F.obj a ⊴ₗ (Functor.isoWhiskerLeft I.unit θ₁).hom.app x) ≫
          μₗ H₂ (F.obj a) (I.unit.obj x) ≫ H₂.map (μₗ I.unit a x) := by
    intro a x
    have hn := θ₁.hom.naturality (μₗ I.unit a x)
    have h1 := h₁ (F.obj a) (I.unit.obj x)
    calc _ = μₗ H₁ (F.obj a) (I.unit.obj x) ≫ θ₁.hom.app _ ≫ H₂.map (μₗ I.unit a x) :=
          congrArg (μₗ H₁ (F.obj a) (I.unit.obj x) ≫ ·) hn
      _ = _ := by rw [← Category.assoc, h1, Category.assoc]; rfl
  obtain ⟨θ, -, hu⟩ := I.unique_lift E H₁ H₂ _ hθ
  refine (hu θ₁ ⟨h₁, rfl⟩).trans (hu θ₂ ⟨h₂, ?_⟩).symm
  ext x
  exact (h x).symm

/-- The `A`-lineator that `Induction` writes inline for `unit ⋙ H`,
`μ_H(f^*a, u x) ≫ H(μ_u(a, x))`, is the lineator of `res_f H` (`restrictLeftLinear`) at
`(a, u x)` followed by `H(μ_u(a, x))`: `Induction`'s `A`-linearity condition is that of
`unit ⋙ res_f H`. -/
theorem Induction.μₗ_comp_eq_restrictLeftLinear (I : Induction F C₂ obj) {E : Type u₃}
    [Category.{v₃} E] [MonoidalLeftAction B E] (H : obj ⥤ E) [H.LeftLinear B] (a : A)
    (x : C₂) :
    letI := restrictLeftLinear F H
    μₗ H (F.obj a) (I.unit.obj x) ≫ H.map (μₗ I.unit a x) =
      μₗ (show RestrictAction F obj ⥤ RestrictAction F E from H) a (I.unit.obj x) ≫
        H.map (μₗ I.unit a x) :=
  congrArg (· ≫ H.map (μₗ I.unit a x)) (restrictLeftLinear_μₗ F H a (I.unit.obj x)).symm

end CategoryTheory.MonoidalCategory
