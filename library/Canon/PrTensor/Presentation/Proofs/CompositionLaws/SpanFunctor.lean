import Canon.PrTensor.Presentation.Proofs.BrFus.Reading.NaturalSpan
import Canon.PrTensor.Presentation.Proofs.Model.Bridge.SpanLift

/-!
# The functor of two variables of a pair span

Let `α : P ⟶ A` and `β : P ⟶ B` form a pair span and let `γ : P ⟶ C` be a third map, as for the
witnesses of composition over three objects with their three sides. An inverse of the equivalence
to pairs, followed by `γ`, is a functor of two variables on homotopy categories: composition. A
family of arrows that corresponds through the span has witnesses, which can be chosen functorially,
exactly when this functor carries the first two members of the family to the third, naturally.

## Main definitions

* `BraidedDualizability.Reading.IsPairSpan.thirdSide`: the functor of two variables.
* `BraidedDualizability.Reading.CarriesTriples`: a functor of two variables carries the first two
  members of a family to the third, naturally.

## Main results

* `BraidedDualizability.Reading.thirdSide_isPairSpan_comp`: for the witnesses of composition the
  functor is composition.
* `BraidedDualizability.Reading.IsPairSpan.carriesTriples_of_isNaturalSpan`: a natural span gives
  this.
* `BraidedDualizability.Reading.IsPairSpan.exists_isSpanFamily`: this gives arrows between the
  witnesses that respect composites and identities.
-/

noncomputable section

universe v

open CategoryTheory HigherCat HigherCat.NUpleSimplicialSpace
open PrTensor.BrTensPresentation (IsNaturalSpan)
open PrTensor.TensPresentation (IsSpanFamily)
open TensorCat (IsCompositeArrow)
open BraidedDualizability.TensModel

namespace BraidedDualizability.Reading

section Third

variable {𝒲 𝒜 ℬ 𝒞 : Type*} [Category* 𝒲] [Category* 𝒜] [Category* ℬ] [Category* 𝒞] {K : 𝒲 ⥤ 𝒜}
  {L : 𝒲 ⥤ ℬ} {M : 𝒲 ⥤ 𝒞} {G : 𝒜 × ℬ ⥤ 𝒞} (κ : Functor.prod' K L ⋙ G ≅ M)

/-- When `G` carries the images of an object under `K` and `L` to that under `M`, identifications
of the first two with objects `x` and `y` and of `G (x, y)` with `z` identify the third with `z`. -/
def identifyThird (p : 𝒲) {x : 𝒜} {y : ℬ} {z : 𝒞} (a : K.obj p ≅ x) (b : L.obj p ≅ y)
    (φ : G.obj (x, y) ≅ z) : M.obj p ≅ z :=
  κ.symm.app p ≪≫ G.mapIso (a.prod b) ≪≫ φ

/-- The identification of the third image is natural. -/
theorem identifyThird_natural {p p' : 𝒲} (w : p ⟶ p') {x x' : 𝒜} {y y' : ℬ} {z z' : 𝒞}
    {a : K.obj p ≅ x} {a' : K.obj p' ≅ x'} {b : L.obj p ≅ y} {b' : L.obj p' ≅ y'}
    {φ : G.obj (x, y) ≅ z} {φ' : G.obj (x', y') ≅ z'} {f : x ⟶ x'} {g : y ⟶ y'} {k : z ⟶ z'}
    (ha : K.map w ≫ a'.hom = a.hom ≫ f) (hb : L.map w ≫ b'.hom = b.hom ≫ g)
    (hφ : G.map (Prod.mkHom f g) ≫ φ'.hom = φ.hom ≫ k) :
    M.map w ≫ (identifyThird κ p' a' b' φ').hom = (identifyThird κ p a b φ).hom ≫ k := by
  have e : G.map (Prod.mkHom (K.map w) (L.map w)) ≫ G.map (Prod.mkHom a'.hom b'.hom) =
      G.map (Prod.mkHom a.hom b.hom) ≫ G.map (Prod.mkHom f g) := by
    rw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg G.map (Prod.ext ha hb)
  have hκ : M.map w ≫ κ.inv.app p' = κ.inv.app p ≫ G.map (Prod.mkHom (K.map w) (L.map w)) :=
    κ.inv.naturality w
  show M.map w ≫ κ.inv.app p' ≫ G.map (Prod.mkHom a'.hom b'.hom) ≫ φ'.hom =
    (κ.inv.app p ≫ G.map (Prod.mkHom a.hom b.hom) ≫ φ.hom) ≫ k
  rw [reassoc_of% hκ, reassoc_of% e, hφ, Category.assoc, Category.assoc]

end Third

variable {m : ℕ} {P A B C : NUpleSimplicialSpace.{v} (m + 1)} {α : P ⟶ A} {β : P ⟶ B}

/-- The functor of two variables of a pair span and a third map: objects `a` and `b` go to the
third image of a witness whose first two images are `a` and `b`. For the witnesses of composition
over three objects it is the composition functor `BraidedDualizability.Reading.compFunctor`
(`thirdSide_isPairSpan_comp`). -/
def IsPairSpan.thirdSide (h : IsPairSpan α β) (γ : P ⟶ C) : hoCat A × hoCat B ⥤ hoCat C :=
  have := h.isEquivalence
  (Functor.prod' (hoCat.map α) (hoCat.map β)).inv ⋙ hoCat.map γ

/-- The functor of two variables carries the first two images of a witness to the third. -/
def IsPairSpan.thirdSideIso (h : IsPairSpan α β) (γ : P ⟶ C) :
    Functor.prod' (hoCat.map α) (hoCat.map β) ⋙ h.thirdSide γ ≅ hoCat.map γ :=
  have := h.isEquivalence
  (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight
    (Functor.prod' (hoCat.map α) (hoCat.map β)).asEquivalence.unitIso.symm _ ≪≫
      Functor.leftUnitor _

/-- For the witnesses of composition the functor of two variables is composition. -/
theorem thirdSide_isPairSpan_comp {n : ℕ} {X : NUpleSimplicialSpace.{v} (n + 2)}
    (hX : IsCompleteNFoldSegal X) (x y z : X.Obj) :
    (isPairSpan_comp hX x y z).thirdSide (X.compComposite x y z) = compFunctor hX x y z :=
  rfl

variable {T : Type*} {S : T → T → Type*}

/-- A functor `G` of two variables carries the first two objects of each triple `F τ` to the
third, by isomorphisms that are natural in the triples `Fm s` of arrows. -/
def CarriesTriples (G : hoCat A × hoCat B ⥤ hoCat C) (F : T → A.Obj × B.Obj × C.Obj)
    (Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
      (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj) : Prop :=
  ∃ φ : ∀ τ, G.obj (hoCat.mk (F τ).1, hoCat.mk (F τ).2.1) ≅ hoCat.mk (F τ).2.2,
    ∀ {τ τ' : T} (s : S τ τ'),
      G.map (Prod.mkHom (hoCat.homMk (Fm s).1) (hoCat.homMk (Fm s).2.1)) ≫ (φ τ').hom =
        (φ τ).hom ≫ hoCat.homMk (Fm s).2.2

variable {F : T → A.Obj × B.Obj × C.Obj}
  {Fm : ∀ {τ τ' : T}, S τ τ' → (A.homSpace (F τ).1 (F τ').1).Obj ×
    (B.homSpace (F τ).2.1 (F τ').2.1).Obj × (C.homSpace (F τ).2.2 (F τ').2.2).Obj} {γ : P ⟶ C}

/-- When the arrows of a family correspond through the span, naturally, the functor of two
variables carries the first two members of the family to the third. -/
theorem IsPairSpan.carriesTriples_of_isNaturalSpan (h : IsPairSpan α β)
    (hF : IsNaturalSpan α β γ F Fm) : CarriesTriples (h.thirdSide γ) F Fm := by
  obtain ⟨R⟩ := nonempty_spanReading hF
  exact ⟨R.composeIso (h.thirdSideIso γ), R.composeIso_natural (h.thirdSideIso γ)⟩

/-- **Functorial arrows between witnesses.** When the functor of two variables carries the first two
members of a family to the third, then witnesses `t τ` whose first two images are identified with
those members have arrows between them with the given images. These form a family of arrows through
the span and respect composites and identities. -/
theorem IsPairSpan.exists_isSpanFamily (h : IsPairSpan α β) (hC : IsCompleteNFoldSegal C)
    (hF : CarriesTriples (h.thirdSide γ) F Fm) (t : T → P.Obj)
    (a : ∀ τ, hoCat.mk (objMap α (t τ)) ≅ hoCat.mk (F τ).1)
    (b : ∀ τ, hoCat.mk (objMap β (t τ)) ≅ hoCat.mk (F τ).2.1) :
    ∃ u : ∀ {τ τ' : T}, S τ τ' → (P.homSpace (t τ) (t τ')).Obj,
      (∀ {τ τ' : T} (s : S τ τ'),
        hoCat.homMk (objMap (homSpaceMap α (t τ) (t τ')) (u s)) ≫ (a τ').hom =
            (a τ).hom ≫ hoCat.homMk (Fm s).1 ∧
          hoCat.homMk (objMap (homSpaceMap β (t τ) (t τ')) (u s)) ≫ (b τ').hom =
            (b τ).hom ≫ hoCat.homMk (Fm s).2.1) ∧
      IsSpanFamily α β γ F Fm t u ∧
      (∀ {τ τ' τ'' : T} (s : S τ τ') (s' : S τ' τ'') (s'' : S τ τ''),
        hoCat.homMk (Fm s).1 ≫ hoCat.homMk (Fm s').1 = hoCat.homMk (Fm s'').1 →
        hoCat.homMk (Fm s).2.1 ≫ hoCat.homMk (Fm s').2.1 = hoCat.homMk (Fm s'').2.1 →
          IsCompositeArrow P (u s) (u s') (u s'')) ∧
      ∀ {τ : T} (s : S τ τ), hoCat.homMk (Fm s).1 = 𝟙 _ → hoCat.homMk (Fm s).2.1 = 𝟙 _ →
        IsEquivalentObj _ (u s) (P.idHom (t τ)) := by
  have := h.isEquivalence
  have hA := h.fst_complete
  have hB := h.snd_complete
  obtain ⟨φ, hφ⟩ := hF
  have hu : ∀ {τ τ' : T} (s : S τ τ'), ∃ u : (P.homSpace (t τ) (t τ')).Obj,
      hoCat.homMk (objMap (homSpaceMap α (t τ) (t τ')) u) =
          (a τ).hom ≫ hoCat.homMk (Fm s).1 ≫ (a τ').inv ∧
        hoCat.homMk (objMap (homSpaceMap β (t τ) (t τ')) u) =
          (b τ).hom ≫ hoCat.homMk (Fm s).2.1 ≫ (b τ').inv := by
    intro τ τ' s
    obtain ⟨u, hu⟩ := (Functor.prod' (hoCat.map α) (hoCat.map β)).map_surjective
      (X := hoCat.mk (t τ)) (Y := hoCat.mk (t τ'))
      (Prod.mkHom ((a τ).hom ≫ hoCat.homMk (Fm s).1 ≫ (a τ').inv)
        ((b τ).hom ≫ hoCat.homMk (Fm s).2.1 ≫ (b τ').inv))
    obtain ⟨u, rfl⟩ := hoCat.exists_homMk_eq h.segal.isSegalSpace_zeroSlice u
    exact ⟨u, (hoCat.map_map_homMk α u).symm.trans (congrArg Prod.fst hu),
      (hoCat.map_map_homMk β u).symm.trans (congrArg Prod.snd hu)⟩
  choose u hu₁ hu₂ using @hu
  have hua : ∀ {τ τ' : T} (s : S τ τ'),
      hoCat.homMk (objMap (homSpaceMap α (t τ) (t τ')) (u s)) ≫ (a τ').hom =
        (a τ).hom ≫ hoCat.homMk (Fm s).1 := fun s => by
    rw [hu₁, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hub : ∀ {τ τ' : T} (s : S τ τ'),
      hoCat.homMk (objMap (homSpaceMap β (t τ) (t τ')) (u s)) ≫ (b τ').hom =
        (b τ).hom ≫ hoCat.homMk (Fm s).2.1 := fun s => by
    rw [hu₂, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  let c : ∀ τ, hoCat.mk (objMap γ (t τ)) ≅ hoCat.mk (F τ).2.2 := fun τ =>
    identifyThird (h.thirdSideIso γ) (hoCat.mk (t τ)) (a τ) (b τ) (φ τ)
  have huc : ∀ {τ τ' : T} (s : S τ τ'),
      hoCat.homMk (objMap (homSpaceMap γ (t τ) (t τ')) (u s)) ≫ (c τ').hom =
        (c τ).hom ≫ hoCat.homMk (Fm s).2.2 := fun {τ τ'} s =>
    (congrArg (· ≫ (c τ').hom) (hoCat.map_map_homMk γ (u s)).symm).trans
      (identifyThird_natural (h.thirdSideIso γ) (hoCat.homMk (u s))
        ((congrArg (· ≫ (a τ').hom) (hoCat.map_map_homMk α (u s))).trans (hua s))
        ((congrArg (· ≫ (b τ').hom) (hoCat.map_map_homMk β (u s))).trans (hub s)) (hφ s))
  choose a' ha ha' using fun τ => exists_isInvertibleArrow hA (a τ)
  choose b' hb hb' using fun τ => exists_isInvertibleArrow hB (b τ)
  choose c' hc hc' using fun τ => exists_isInvertibleArrow hC (c τ)
  refine ⟨@u, fun s => ⟨hua s, hub s⟩, ⟨a', b', c', fun τ => ⟨ha τ, hb τ, hc τ⟩, fun {τ τ'} s =>
    ⟨isCommutingSquare_of_homMk_comp_eq hA ?_, isCommutingSquare_of_homMk_comp_eq hB ?_,
      isCommutingSquare_of_homMk_comp_eq hC ?_⟩⟩, fun {τ τ' τ''} s s' s'' e₁ e₂ => ?_,
    fun {τ} s e₁ e₂ => ?_⟩
  · rw [ha', ha']
    exact hua s
  · rw [hb', hb']
    exact hub s
  · rw [hc', hc']
    exact huc s
  · refine isCompositeArrow_of_pair h rfl rfl rfl rfl rfl rfl ?_ ?_
    · simp only [homSpaceMapOfEq_rfl, hu₁, Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% e₁]
    · simp only [homSpaceMapOfEq_rfl, hu₂, Category.assoc, Iso.inv_hom_id_assoc]
      rw [reassoc_of% e₂]
  · refine isEquivalentObj_idHom_of_pair h rfl rfl ?_ ?_
    · rw [homSpaceMapOfEq_rfl, hu₁, e₁, Category.id_comp, Iso.hom_inv_id]
    · rw [homSpaceMapOfEq_rfl, hu₂, e₂, Category.id_comp, Iso.hom_inv_id]

end BraidedDualizability.Reading

end
