/-
Pointings that are units of adjunctions.
-/
import Canon.CobordismLow.DimensionTwo.Proofs.Universal.CapSerre
import Canon.Lemmas.Bicategory.QuasiInverse
import Canon.Lemmas.CategoryTheory.Bicategory.ConjugateLoop
import Canon.Lemmas.CobordismGeneral.Values.AdjunctionReflect
import Canon.Lemmas.CobordismLow.DimensionTwo.InvertibleMorphism
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
import Mathlib.CategoryTheory.Bicategory.Product
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# Unit pointings

A pointing `π : r ⟶ q ≫ g` is a unit pointing when `g` has a left adjoint `l` and the transpose
`r ≫ l ⟶ q` of `π` is invertible: up to that identification it is the unit whiskered by `r`.
Such a pointing is universal among 2-morphisms out of `r` into composites with `g`. So an
invertible 1-morphism whose pointing composes with one to one has an invertible pointing. Unit
pointings are kept by pseudofunctors, composites and invertible changes, and are detected by a
pair of pseudofunctors which is an equivalence on categories of 1-morphisms.

* `BraidedDualizability.IsUnitPointing`: the unit pointings.
* `BraidedDualizability.IsUnitPointing.bijective`: universality.
* `BraidedDualizability.IsUnitPointing.isIso_of_comp`: the invertible pointings.
* `BraidedDualizability.IsUnitPointing.map`, `IsUnitPointing.of_map`,
  `IsUnitPointing.of_map_pair`: preservation and detection.
-/

universe w₁ w₂ w₃ v₁ v₂ v₃ u₁ u₂ u₃

noncomputable section

open CategoryTheory Bicategory
open CobordismLow.DimensionTwo.DualPart

namespace BraidedDualizability

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type u₂} [Bicategory.{w₂, v₂} C]
  {D : Type u₃} [Bicategory.{w₃, v₃} D] {o x y z : B}

/-- A pointing of a right adjoint which is the unit up to an identification. -/
def IsUnitPointing {r : o ⟶ x} {q : o ⟶ y} {g : y ⟶ x} (π : r ⟶ q ≫ g) : Prop :=
  ∃ (l : x ⟶ y) (adj : l ⊣ g), IsIso (adj.homEquiv₂.symm π)

namespace IsUnitPointing

variable {r : o ⟶ x} {q : o ⟶ y} {g g' : y ⟶ x} {π : r ⟶ q ≫ g}

/-- Unit pointings are universal. -/
theorem bijective (h : IsUnitPointing π) (t : o ⟶ y) :
    Function.Bijective fun m : q ⟶ t => π ≫ m ▷ g := by
  obtain ⟨l, adj, hi⟩ := h
  have e : (fun m : q ⟶ t => π ≫ m ▷ g) =
      adj.homEquiv₂ ∘ (adj.homEquiv₂.symm π ≫ ·) := by
    funext m
    conv_lhs => rw [← adj.homEquiv₂.apply_symm_apply π]
    simp [Bicategory.Adjunction.homEquiv₂]
  rw [e]
  refine adj.homEquiv₂.bijective.comp ⟨fun a b e' => (cancel_epi _).1 e', fun a =>
    ⟨inv (adj.homEquiv₂.symm π) ≫ a, IsIso.hom_inv_id_assoc _ a⟩⟩

/-- Unit pointings stay so after an invertible 2-morphism of the 1-morphism. -/
theorem comp_iso (h : IsUnitPointing π) (φ : g ≅ g') : IsUnitPointing (π ≫ q ◁ φ.hom) := by
  obtain ⟨l, adj, hi⟩ := h
  refine ⟨l, adj.ofIsoRight φ, ?_⟩
  have e : (adj.ofIsoRight φ).homEquiv₂.symm (π ≫ q ◁ φ.hom) = adj.homEquiv₂.symm π := by
    simp only [Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk, Adjunction.ofIsoRight]
    calc _ = 𝟙 _ ⊗≫ π ▷ l ⊗≫ q ◁ ((φ.hom ≫ φ.inv) ▷ l ≫ adj.counit) ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [Iso.hom_inv_id]; bicategory
  rwa [e]

/-- An invertible pointing of an invertible 1-morphism is a unit pointing. -/
theorem of_isInvertible (hg : IsInvertible g) [IsIso π] : IsUnitPointing π := by
  obtain ⟨e, rfl⟩ := isInvertible_iff_exists_equivalence.1 hg
  refine ⟨e.inv, ⟨e.counit.inv, e.unit.inv, ?_, ?_⟩, ?_⟩
  · calc leftZigzag e.counit.inv e.unit.inv = (rightZigzagIso e.unit e.counit).inv := by
          simp [leftZigzag, bicategoricalComp]
      _ = _ := by rw [e.right_triangle]; simp
  · calc rightZigzag e.counit.inv e.unit.inv = (leftZigzagIso e.unit e.counit).inv := by
          simp [rightZigzag, bicategoricalComp]
      _ = _ := by rw [e.left_triangle]; simp
  · simp only [Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk]
    infer_instance

/-- Composites of unit pointings are unit pointings. -/
theorem comp {s : o ⟶ z} {k : x ⟶ z} {π' : s ⟶ r ≫ k} (h : IsUnitPointing π)
    (h' : IsUnitPointing π') : IsUnitPointing (π' ≫ π ▷ k ≫ (α_ q g k).hom) := by
  obtain ⟨l, adj, hi⟩ := h
  obtain ⟨l', adj', hi'⟩ := h'
  refine ⟨l' ≫ l, adj'.comp adj, ?_⟩
  have e : (adj'.comp adj).homEquiv₂.symm (π' ≫ π ▷ k ≫ (α_ q g k).hom) =
      (α_ s l' l).inv ≫ adj'.homEquiv₂.symm π' ▷ l ≫ adj.homEquiv₂.symm π := by
    simp only [Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk,
      Bicategory.Adjunction.comp_counit, Bicategory.Adjunction.compCounit]
    calc _ = 𝟙 _ ⊗≫ π' ▷ l' ▷ l ⊗≫ (π ▷ (k ≫ l') ≫ (q ≫ g) ◁ adj'.counit) ▷ l ⊗≫
          q ◁ adj.counit ⊗≫ 𝟙 _ := by bicategory
      _ = _ := by rw [← whisker_exchange]; bicategory
  rw [e]
  infer_instance

/-- An invertible 1-morphism whose pointing composes with a unit pointing to that pointing has an
invertible pointing. -/
theorem isIso_of_comp (h : IsUnitPointing π) {b : y ⟶ y} (hb : IsInvertible b) {μ : q ⟶ q ≫ b}
    (θ : g ≅ b ≫ g) (e : π ≫ μ ▷ g ≫ (α_ q b g).hom = π ≫ q ◁ θ.hom) : IsIso μ := by
  obtain ⟨b', ⟨η⟩, ⟨e₀⟩⟩ := hb
  have key : ∀ t : o ⟶ y, Function.Bijective fun m : q ⟶ t => μ ≫ m ▷ b := fun t => by
    have hc := (h.comp_iso θ).bijective t
    have hd : (fun m : q ⟶ t => (π ≫ q ◁ θ.hom) ≫ m ▷ (b ≫ g)) =
        (fun n : q ⟶ t ≫ b => (π ≫ n ▷ g) ≫ (α_ t b g).hom) ∘ fun m => μ ≫ m ▷ b := by
      funext m
      simp [← e]
    rw [hd] at hc
    have hn : Function.Bijective fun n : q ⟶ t ≫ b => (π ≫ n ▷ g) ≫ (α_ t b g).hom :=
      Function.Bijective.comp (g := fun n => n ≫ (α_ t b g).hom)
        ⟨fun a c e' => (cancel_mono _).1 e', fun a => ⟨a ≫ (α_ t b g).inv, by simp⟩⟩
        (h.bijective (t ≫ b))
    exact (Function.Bijective.of_comp_iff' hn _).1 hc
  have e₂ : ∀ t : o ⟶ y, Function.Bijective fun n : q ≫ b ⟶ t ≫ b => μ ≫ n := fun t => by
    let E : Bicategory.Equivalence y y := Bicategory.Equivalence.mkOfAdjointifyCounit η e₀
    have hw : Function.Bijective fun m : q ⟶ t => m ▷ b :=
      ⟨(E.postcompEquivalence o).functor.map_injective,
        (E.postcompEquivalence o).functor.map_surjective⟩
    exact (Function.Bijective.of_comp_iff (fun n : q ≫ b ⟶ t ≫ b => μ ≫ n) hw).1 (key t)
  -- every 1-morphism is a composite with `b`
  have e₃ : ∀ t : o ⟶ y, Function.Bijective fun n : q ≫ b ⟶ t => μ ≫ n := fun t => by
    let i : t ≅ (t ≫ b') ≫ b := (ρ_ t).symm ≪≫ whiskerLeftIso t e₀.symm ≪≫ (α_ t b' b).symm
    refine ⟨fun a c e' => (cancel_mono i.hom).1 ((e₂ _).1 (by simp [reassoc_of% e'])),
      fun a => ?_⟩
    obtain ⟨n, hn⟩ := (e₂ _).2 (a ≫ i.hom)
    exact ⟨n ≫ i.inv, by simp [reassoc_of% hn]⟩
  obtain ⟨v, hv⟩ := (e₃ q).2 (𝟙 q)
  simp only at hv
  exact ⟨v, hv, (e₃ _).1 (by simp [reassoc_of% hv])⟩

/-- The transpose of an image is the image of the transpose. -/
theorem map₂_homEquiv₂_symm (F : B ⥤ᵖ C) {l : x ⟶ y} (adj : l ⊣ g) (π : r ⟶ q ≫ g) :
    F.map₂ (adj.homEquiv₂.symm π) = (F.mapComp r l).hom ≫
      (F.mapAdjunction adj).homEquiv₂.symm (F.map₂ π ≫ (F.mapComp q g).hom) := by
  simp [Bicategory.Adjunction.homEquiv₂]

/-- Pseudofunctors keep unit pointings. -/
theorem map (h : IsUnitPointing π) (F : B ⥤ᵖ C) :
    IsUnitPointing (F.map₂ π ≫ (F.mapComp q g).hom) := by
  obtain ⟨l, adj, hi⟩ := h
  refine ⟨F.map l, F.mapAdjunction adj, ?_⟩
  have : IsIso ((F.mapComp r l).hom ≫
      (F.mapAdjunction adj).homEquiv₂.symm (F.map₂ π ≫ (F.mapComp q g).hom)) := by
    rw [← map₂_homEquiv₂_symm]
    exact (F.mapFunctor o y).map_isIso (adj.homEquiv₂.symm π)
  exact IsIso.of_isIso_comp_left (F.mapComp r l).hom _

/-- A pseudofunctor which is an equivalence on 1-morphisms detects unit pointings. -/
theorem of_map (F : B ⥤ᵖ C) (hF : ∀ a b : B, (F.mapFunctor a b).IsEquivalence)
    (h : IsUnitPointing (F.map₂ π ≫ (F.mapComp q g).hom)) : IsUnitPointing π := by
  obtain ⟨l', adj', hi⟩ := h
  have := hF x y
  have := hF y x
  have := hF x x
  have := hF y y
  have := hF o y
  let l := (F.mapFunctor x y).objPreimage l'
  let i : F.map l ≅ l' := (F.mapFunctor x y).objObjPreimageIso l'
  obtain ⟨adj, -, hc⟩ := CobordismGeneral.Values.exists_adjunction_of_map F (f := l) (g := g)
    (adj'.ofIsoLeft i.symm)
  refine ⟨l, adj, ?_⟩
  have e : F.map₂ (adj.homEquiv₂.symm π) = (F.mapComp r l).hom ≫ F.map r ◁ i.hom ≫
      adj'.homEquiv₂.symm (F.map₂ π ≫ (F.mapComp q g).hom) := by
    rw [map₂_homEquiv₂_symm]
    simp only [Bicategory.Adjunction.homEquiv₂, Equiv.coe_fn_symm_mk,
      Pseudofunctor.mapAdjunction_counit, hc, Adjunction.ofIsoLeft]
    simp
    simp [whisker_exchange_assoc]
  have : IsIso ((F.mapFunctor o y).map (adj.homEquiv₂.symm π)) := by
    change IsIso (F.map₂ (adj.homEquiv₂.symm π))
    rw [e]
    infer_instance
  exact isIso_of_reflects_iso _ (F.mapFunctor o y)

section Pair

/-- The adjunction of two adjunctions in a product. -/
def prodAdjunction {a b : C} {a' b' : D} {f : a ⟶ b} {g : b ⟶ a} {f' : a' ⟶ b'} {g' : b' ⟶ a'}
    (h : f ⊣ g) (h' : f' ⊣ g') :
    Bicategory.Adjunction (a := (a, a')) (b := (b, b')) (Prod.mkHom f f') (Prod.mkHom g g') where
  unit := (h.unit, h'.unit)
  counit := (h.counit, h'.counit)
  left_triangle := by
    refine Prod.ext ?_ ?_
    · simpa [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h.left_triangle
    · simpa [leftZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h'.left_triangle
  right_triangle := by
    refine Prod.ext ?_ ?_
    · simpa [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h.right_triangle
    · simpa [rightZigzag, bicategoricalComp, BicategoricalCoherence.iso] using h'.right_triangle

/-- The pseudofunctor into a product given by two pseudofunctors. -/
def pairPseudofunctor (F : B ⥤ᵖ C) (G : B ⥤ᵖ D) : B ⥤ᵖ C × D where
  obj a := (F.obj a, G.obj a)
  map f := (F.map f, G.map f)
  map₂ φ := (F.map₂ φ, G.map₂ φ)
  mapId a := (F.mapId a).prod (G.mapId a)
  mapComp f g := (F.mapComp f g).prod (G.mapComp f g)

/-- Two pseudofunctors whose pair is an equivalence on 1-morphisms detect unit pointings. -/
theorem of_map_pair (F : B ⥤ᵖ C) (G : B ⥤ᵖ D)
    (hp : ∀ a b : B, ((F.mapFunctor a b).prod' (G.mapFunctor a b)).IsEquivalence)
    (h₁ : IsUnitPointing (F.map₂ π ≫ (F.mapComp q g).hom))
    (h₂ : IsUnitPointing (G.map₂ π ≫ (G.mapComp q g).hom)) : IsUnitPointing π := by
  refine of_map (pairPseudofunctor F G) hp ?_
  obtain ⟨l₁, adj₁, hi₁⟩ := h₁
  obtain ⟨l₂, adj₂, hi₂⟩ := h₂
  refine ⟨_, prodAdjunction adj₁ adj₂, ?_⟩
  exact (isIso_prod_iff _ _).2 ⟨hi₁, hi₂⟩

end Pair

end IsUnitPointing

end BraidedDualizability

end
