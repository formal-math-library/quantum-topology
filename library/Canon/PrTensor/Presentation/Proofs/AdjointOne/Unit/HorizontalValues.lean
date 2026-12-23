/-
The values of a horizontal composite with an identity bimodule, crossed by pairs.
-/
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Counit.Cross
import Canon.PrTensor.Presentation.Proofs.AdjointOne.Unit.CrossedValues

/-!
# Crossed values in a horizontal composite

In a horizontal composite of a bimodule from `C` to itself with a bimodule from `G` to `D`, fix an
object of the first on which the two actions agree, as the unit of the identity bimodule. A pair in
`C × D` acting on its pairings from the right is the first entry acting on translated pairings from
the left, and its pairings move past `G`.

* `BraidedDualizability.AdjointOne.CentralObject`: an object on which the two actions agree.
* `BraidedDualizability.AdjointOne.unitCentralObject`: the unit of the identity bimodule.
* `BraidedDualizability.AdjointOne.crossValue`: the crossing by a pair.
* `BraidedDualizability.AdjointOne.crossedValues`: pairings of a central object are crossed values.
* `BraidedDualizability.AdjointOne.crossedValues_middle`: the middle isomorphisms under crossing.
-/

noncomputable section

open CategoryTheory MonoidalCategory
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal
open scoped CategoryTheory.Prod

namespace BraidedDualizability.AdjointOne

open Canon

universe w v u

attribute [local instance] CenteredBimodule.outerRightAction CenteredBimodule.outerLeftAction

variable {k : Type w} [CommRing k] {A₁ A₂ A₃ : BraidedTensorCat.{w, v, u} k}

section Pair

variable {C₁ D₁ : CentralAlgebra A₁ A₂} {C₂ D₂ : CentralAlgebra A₂ A₃} {X Y : CentralAlgebra A₁ A₃}
  {γ : CentralAlgebraComposition C₁ C₂ X} {γ' : CentralAlgebraComposition D₁ D₂ Y}
  {M : CenteredBimodule C₁ D₁} {N : CenteredBimodule C₂ D₂} {Z : CenteredBimodule X Y}
  (n : HorizontalComposition γ γ' M N Z)

/-- The first algebra acting on the source commutes with pairs acting on the target. -/
theorem leftAt_rightIso (c : C₁.carrier) (m : M.carrier) (x : N.carrier)
    (q : D₁.carrier × D₂.carrier) :
    (leftAt n c m x).hom ⊵ᵣ γ'.proj.obj q ≫ (n.rightIso (c ⊙ₗ m) x q).hom ≫
        (n.toFunctor.map (BimoduleCategory.middle k c m q.1).hom).app _ =
      (BimoduleCategory.middle k _ _ _).hom ≫
        γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (n.rightIso m x q).hom ≫
          (leftAt n c (m ⊙ᵣ q.1) (x ⊙ᵣ q.2)).hom := by
  have h := rightIso_naturality_both n (𝟙 (c ⊙ₗ m)) (λₗ[C₂.carrier] x).hom q
  simp at h
  rw [leftAt_hom, leftAt_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    reassoc_of% h, ← reassoc_of% (n.actions_commute (c, 𝟙_ C₂.carrier) m x q)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← BimoduleCategory.triangle_left (k := k) x q.2, Functor.map_comp, Category.assoc,
    NatTrans.naturality, NatTrans.naturality_assoc]

/-- The second algebra acting on the source commutes with pairs acting on the target. -/
theorem objLeftIso_rightIso (d : C₂.carrier) (m : M.carrier) (x : N.carrier)
    (q : D₁.carrier × D₂.carrier) :
    (objLeftIso n d m x).hom ⊵ᵣ γ'.proj.obj q ≫ (n.rightIso m (d ⊙ₗ x) q).hom ≫
        (n.toFunctor.obj _).map (BimoduleCategory.middle k d x q.2).hom =
      (BimoduleCategory.middle k _ _ _).hom ≫
        γ.proj.obj (𝟙_ C₁.carrier, d) ⊴ₗ (n.rightIso m x q).hom ≫
          (objLeftIso n d (m ⊙ᵣ q.1) (x ⊙ᵣ q.2)).hom := by
  have h := rightIso_naturality_both n (λₗ[C₁.carrier] m).hom (𝟙 (d ⊙ₗ x)) q
  simp at h
  rw [objLeftIso_hom, objLeftIso_hom, MonoidalRightAction.comp_actionHomLeft, Category.assoc,
    reassoc_of% h, ← reassoc_of% (n.actions_commute (𝟙_ C₁.carrier, d) m x q)]
  refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
  rw [← BimoduleCategory.triangle_left (k := k) m q.1, Functor.map_comp, NatTrans.comp_app,
    Category.assoc, NatTrans.naturality]

/-- The comparison at a product of objects of the first algebra on the source, read backwards. -/
theorem leftAt_tensor_δ (c c' : C₁.carrier) (m : M.carrier) (x : N.carrier) :
    δ (inclLeft C₁.carrier C₂.carrier ⋙ γ.proj) c c' ⊵ₗ (n.toFunctor.obj m).obj x ≫
        (αₗ _ _ _).hom ≫ γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (leftAt n c' m x).hom ≫
          (leftAt n c (c' ⊙ₗ m) x).hom =
      (leftAt n (c ⊗ c') m x).hom ≫ (n.toFunctor.map (αₗ c c' m).hom).app x := by
  erw [leftAt_tensor, Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    Functor.Monoidal.δ_μ]
  simp
  rfl

/-- Pairing is natural in the second entry under the first algebra on the source. -/
theorem leftAt_naturality_snd (c : C₁.carrier) (m : M.carrier) {x x' : N.carrier} (g : x ⟶ x') :
    γ.proj.obj (c, 𝟙_ C₂.carrier) ⊴ₗ (n.toFunctor.obj m).map g ≫ (leftAt n c m x').hom =
      (leftAt n c m x).hom ≫ (n.toFunctor.obj (c ⊙ₗ m)).map g := by
  have h := leftIso_naturality_both n (c, 𝟙_ C₂.carrier) (𝟙 m) g
  simp at h
  rw [leftAt_hom, leftAt_hom, reassoc_of% h, Category.assoc]
  simp [← Functor.map_comp]

end Pair

section Central

variable {C : CentralAlgebra A₁ A₂} {G D : CentralAlgebra A₂ A₃} {P K : CentralAlgebra A₁ A₃}
  {γ₀ : CentralAlgebraComposition C G P} {γ : CentralAlgebraComposition C D K}
  {M : CenteredBimodule C C} {J : CenteredBimodule G D} {Z : CenteredBimodule P K}

/-- An object of a bimodule from an algebra to itself on which the two actions agree. -/
structure CentralObject (M : CenteredBimodule C C) where
  /-- The object. -/
  obj : M.carrier
  /-- Acting from the right is acting from the left. -/
  swap (c : C.carrier) : obj ⊙ᵣ c ≅ c ⊙ₗ obj
  swap_natural {c c' : C.carrier} (f : c ⟶ c') :
    obj ⊴ᵣ f ≫ (swap c').hom = (swap c).hom ≫ f ⊵ₗ obj
  swap_tensor (c c' : C.carrier) :
    (swap (c ⊗ c')).hom ≫ (αₗ c c' obj).hom =
      (αᵣ obj c c').hom ≫ (swap c).hom ⊵ᵣ c' ≫
        (BimoduleCategory.middle k c obj c').hom ≫ c ⊴ₗ (swap c').hom
  swap_unit : (swap (𝟙_ C.carrier)).hom ≫ (λₗ obj).hom = (ρᵣ obj).hom
  /-- On the images of the second braided category it is the centred structure. -/
  centered_swap (a : A₂.carrier) :
    (M.centeredRight.iso a obj).hom ≫ (swap (C.central.right.obj a).1).hom = 𝟙 _

variable (n : HorizontalComposition γ₀ γ M J Z) (o : CentralObject M)

/-- The pasting of a crossing with the middle isomorphisms. -/
private theorem middle_paste {W : Type*} [Category W] {o₁ s₁ p₁ p₂ q₁ r₁ r₂ z z' : W}
    {sw : o₁ ⟶ s₁} {li : s₁ ⟶ p₁} {l' : p₁ ⟶ s₁} {pr : p₁ ⟶ p₂} {mid : p₂ ⟶ q₁} {ob : q₁ ⟶ z}
    {l : p₂ ⟶ r₁} {a' : s₁ ⟶ r₁} {t : r₁ ⟶ r₂} {bal : r₂ ⟶ z} {a : o₁ ⟶ r₂} {sw' : r₂ ⟶ r₁}
    {c : z ⟶ z'} (hmid : mid ≫ ob = l ≫ t ≫ bal) (hl : pr ≫ l = l' ≫ a') (hli : li ≫ l' = 𝟙 _)
    (hs : sw ≫ a' = a ≫ sw') (ht : sw' ≫ t = 𝟙 _) :
    sw ≫ li ≫ pr ≫ mid ≫ ob ≫ c = a ≫ bal ≫ c := by
  rw [reassoc_of% hmid, reassoc_of% hl, reassoc_of% hli, reassoc_of% hs, reassoc_of% ht]

/-- A pair crosses a pairing of a central object to its first entry acting from the left. -/
def crossValue (x : J.carrier) (w : C.carrier × D.carrier) :
    (n.toFunctor.obj o.obj).obj x ⊙ᵣ γ.proj.obj w ≅
      γ₀.proj.obj (w.1, 𝟙_ G.carrier) ⊙ₗ (n.toFunctor.obj o.obj).obj (x ⊙ᵣ w.2) :=
  n.rightIso o.obj x w ≪≫ (n.toFunctor.mapIso (o.swap w.1)).app _ ≪≫
    (leftAt n w.1 o.obj (x ⊙ᵣ w.2)).symm

theorem crossValue_hom (x : J.carrier) (w : C.carrier × D.carrier) :
    (crossValue n o x w).hom = (n.rightIso o.obj x w).hom ≫
      (n.toFunctor.map (o.swap w.1).hom).app _ ≫ (leftAt n w.1 o.obj (x ⊙ᵣ w.2)).inv :=
  rfl

theorem crossValue_naturality (x : J.carrier) {w w' : C.carrier × D.carrier} (q : w ⟶ w') :
    (n.toFunctor.obj o.obj).obj x ⊴ᵣ γ.proj.map q ≫ (crossValue n o x w').hom =
      (crossValue n o x w).hom ≫ γ₀.proj.map ((q.1 ×ₘ 𝟙 (𝟙_ G.carrier)) :
          (w.1, 𝟙_ G.carrier) ⟶ (w'.1, 𝟙_ G.carrier)) ⊵ₗ _ ≫
        γ₀.proj.obj (w'.1, 𝟙_ G.carrier) ⊴ₗ (n.toFunctor.obj o.obj).map (x ⊴ᵣ q.2) := by
  have h := n.rightIso_naturality (𝟙 o.obj) (𝟙 x) q
  simp at h
  have h' := n.leftIso_naturality ((q.1 ×ₘ 𝟙 (𝟙_ G.carrier)) :
      (w.1, 𝟙_ G.carrier) ⟶ (w'.1, 𝟙_ G.carrier)) (𝟙 o.obj) (𝟙 (x ⊙ᵣ w.2))
  simp at h'
  rw [← cancel_mono (leftAt n w'.1 o.obj (x ⊙ᵣ w'.2)).hom]
  simp only [Category.assoc, crossValue_hom, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h, leftAt_naturality_snd, leftAt_hom n w'.1 o.obj, Category.assoc,
    reassoc_of% h']
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.naturality_assoc (n.toFunctor.map (q.1 ⊵ₗ o.obj)),
    ← reassoc_of% (leftAt_hom n w.1 o.obj (x ⊙ᵣ w.2)),
    Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, ← o.swap_natural,
    Functor.map_comp, NatTrans.comp_app, Category.assoc, NatTrans.naturality]

theorem crossValue_naturality_snd {x x' : J.carrier} (g : x ⟶ x') (w : C.carrier × D.carrier) :
    (n.toFunctor.obj o.obj).map g ⊵ᵣ γ.proj.obj w ≫ (crossValue n o x' w).hom =
      (crossValue n o x w).hom ≫ γ₀.proj.obj (w.1, 𝟙_ G.carrier) ⊴ₗ
        (n.toFunctor.obj o.obj).map (g ⊵ᵣ w.2) := by
  have h := rightIso_naturality_both n (𝟙 o.obj) g w
  simp at h
  rw [← cancel_mono (leftAt n w.1 o.obj (x' ⊙ᵣ w.2)).hom]
  simp only [Category.assoc, crossValue_hom, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% h, leftAt_naturality_snd, Iso.inv_hom_id_assoc, NatTrans.naturality]

theorem crossValue_tensor (x : J.carrier) (w w' : C.carrier × D.carrier) :
    (crossValue n o x (w ⊗ w')).hom ≫
        (γ₀.proj.map ((𝟙 _ ×ₘ (λ_ (𝟙_ G.carrier)).inv) :
            ((w.1 ⊗ w'.1, 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶
              (w.1, 𝟙_ G.carrier) ⊗ (w'.1, 𝟙_ G.carrier)) ≫ δ γ₀.proj _ _) ⊵ₗ _ ≫
          (αₗ (γ₀.proj.obj (w.1, 𝟙_ G.carrier)) (γ₀.proj.obj (w'.1, 𝟙_ G.carrier)) _).hom ≫
            γ₀.proj.obj (w.1, 𝟙_ G.carrier) ⊴ₗ (γ₀.proj.obj (w'.1, 𝟙_ G.carrier) ⊴ₗ
              (n.toFunctor.obj o.obj).map (αᵣ x w.2 w'.2).hom) =
      (n.toFunctor.obj o.obj).obj x ⊴ᵣ δ γ.proj w w' ≫ (αᵣ _ _ _).hom ≫
        (crossValue n o x w).hom ⊵ᵣ γ.proj.obj w' ≫
          (BimoduleCategory.middle k (γ₀.proj.obj (w.1, 𝟙_ G.carrier))
              ((n.toFunctor.obj o.obj).obj (x ⊙ᵣ w.2)) (γ.proj.obj w')).hom ≫
            γ₀.proj.obj (w.1, 𝟙_ G.carrier) ⊴ₗ (crossValue n o (x ⊙ᵣ w.2) w').hom := by
  obtain ⟨c, d⟩ := w
  obtain ⟨c', d'⟩ := w'
  let p := γ₀.proj.obj (c, 𝟙_ G.carrier)
  have hδ : γ₀.proj.map ((𝟙 _ ×ₘ (λ_ (𝟙_ G.carrier)).inv) :
      ((c ⊗ c', 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶
        (c, 𝟙_ G.carrier) ⊗ (c', 𝟙_ G.carrier)) ≫ δ γ₀.proj _ _ =
      δ (inclLeft C.carrier G.carrier ⋙ γ₀.proj) c c' := by
    rw [comp_δ]
    refine congrArg (γ₀.proj.map · ≫ _) (Prod.ext (by simp) (by simp; rfl))
  have hn := rightIso_naturality_both n (o.swap c).hom (𝟙 (x ⊙ᵣ d)) (c', d')
  simp at hn
  rw [← cancel_mono (p ⊴ₗ (leftAt n c' o.obj ((x ⊙ᵣ d) ⊙ᵣ d')).hom ≫
    (leftAt n c (c' ⊙ₗ o.obj) ((x ⊙ᵣ d) ⊙ᵣ d')).hom)]
  simp only [Category.assoc, crossValue_hom, MonoidalLeftAction.actionHomRight_comp,
    MonoidalRightAction.comp_actionHomLeft, p, prodMonoidal_tensorObj]
  rw [MonoidalLeftAction.actionHomRight_inv_hom_assoc, leftAt_naturality_fst,
    ← MonoidalLeftAction.actionHomRight_comp_assoc _ (_ ⊴ₗ _) (leftAt n c' o.obj _).hom,
    leftAt_naturality_snd, MonoidalLeftAction.actionHomRight_comp_assoc, leftAt_naturality_snd]
  have hS : (γ₀.proj.map ((𝟙 _ ×ₘ (λ_ (𝟙_ G.carrier)).inv) :
        ((c ⊗ c', 𝟙_ G.carrier) : C.carrier × G.carrier) ⟶
          (c, 𝟙_ G.carrier) ⊗ (c', 𝟙_ G.carrier)) ≫ δ γ₀.proj _ _) ⊵ₗ
        (n.toFunctor.obj o.obj).obj (x ⊙ᵣ (d ⊗ d')) ≫
      (αₗ (γ₀.proj.obj (c, 𝟙_ G.carrier)) (γ₀.proj.obj (c', 𝟙_ G.carrier))
          ((n.toFunctor.obj o.obj).obj (x ⊙ᵣ (d ⊗ d')))).hom ≫
        γ₀.proj.obj (c, 𝟙_ G.carrier) ⊴ₗ (leftAt n c' o.obj (x ⊙ᵣ (d ⊗ d'))).hom ≫
          (leftAt n c (c' ⊙ₗ o.obj) (x ⊙ᵣ (d ⊗ d'))).hom =
      (leftAt n (c ⊗ c') o.obj (x ⊙ᵣ (d ⊗ d'))).hom ≫
        (n.toFunctor.map (αₗ c c' o.obj).hom).app (x ⊙ᵣ (d ⊗ d')) :=
    (congrArg (fun t : _ ⟶ _ ↦ t ⊵ₗ _ ≫ _) hδ).trans (leftAt_tensor_δ n c c' o.obj _)
  rw [reassoc_of% hS]
  rw [← reassoc_of% (leftAt_rightIso n c o.obj (x ⊙ᵣ d) (c', d')),
    MonoidalRightAction.inv_hom_actionHomLeft_assoc, reassoc_of% hn,
    ← reassoc_of% (n.rightIso_assoc o.obj x (c, d) (c', d')), Iso.inv_hom_id_assoc]
  refine congrArg (_ ≫ ·) ?_
  rw [← NatTrans.comp_app_assoc, ← Functor.map_comp, o.swap_tensor]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc, ← NatTrans.naturality,
    ← NatTrans.naturality_assoc]

theorem crossValue_unit (x : J.carrier) :
    (crossValue n o x (𝟙_ (C.carrier × D.carrier))).hom ≫ η γ₀.proj ⊵ₗ _ ≫
        (λₗ _).hom ≫ (n.toFunctor.obj o.obj).map (ρᵣ x).hom =
      (n.toFunctor.obj o.obj).obj x ⊴ᵣ η γ.proj ≫ (ρᵣ _).hom := by
  let y := x ⊙ᵣ 𝟙_ D.carrier
  have h : η γ₀.proj ⊵ₗ (n.toFunctor.obj o.obj).obj y ≫ (λₗ _).hom =
      (leftAt n (𝟙_ C.carrier) o.obj y).hom ≫
        (n.toFunctor.map (λₗ[C.carrier] o.obj).hom).app y := by
    rw [leftAt_hom, Category.assoc, NatTrans.naturality]
    exact (n.leftIso_unit o.obj y).symm
  rw [← n.rightIso_unit o.obj x, crossValue_hom]
  erw [reassoc_of% h]
  simp only [Category.assoc]
  erw [Iso.inv_hom_id_assoc, ← NatTrans.comp_app_assoc, ← Functor.map_comp, o.swap_unit]

/-- Crossing commutes with moving past `G` by exchanging the images of the pairs. -/
theorem crossValue_move (g : G.carrier) (x : J.carrier) (w : C.carrier × D.carrier) :
    (objLeftIso n g o.obj x).hom ⊵ᵣ γ.proj.obj w ≫ (crossValue n o (g ⊙ₗ x) w).hom ≫
        γ₀.proj.obj (w.1, 𝟙_ G.carrier) ⊴ₗ
          (n.toFunctor.obj o.obj).map (BimoduleCategory.middle k g x w.2).hom =
      (BimoduleCategory.middle k (γ₀.proj.obj (𝟙_ C.carrier, g))
          ((n.toFunctor.obj o.obj).obj x) (γ.proj.obj w)).hom ≫
        γ₀.proj.obj (𝟙_ C.carrier, g) ⊴ₗ (crossValue n o x w).hom ≫ (αₗ _ _ _).inv ≫
          (imageExchange γ₀.proj w.1 g).hom ⊵ₗ (n.toFunctor.obj o.obj).obj (x ⊙ᵣ w.2) ≫
            (αₗ _ _ _).hom ≫ γ₀.proj.obj (w.1, 𝟙_ G.carrier) ⊴ₗ
              (objLeftIso n g o.obj (x ⊙ᵣ w.2)).hom := by
  have he : imageExchange γ₀.proj w.1 g = (factorExchange γ₀ w.1 g).symm := by
    ext
    simp [imageExchange, factorExchange]
  rw [← cancel_mono (leftAt n w.1 o.obj (g ⊙ₗ x ⊙ᵣ w.2)).hom]
  simp only [Category.assoc, crossValue_hom, he, Iso.symm_hom,
    MonoidalLeftAction.actionHomRight_comp, leftAt_exchange, leftAt_naturality_snd,
    Iso.hom_inv_id_assoc, MonoidalLeftAction.inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc,
    MonoidalLeftAction.actionHomRight_inv_hom_assoc]
  rw [objLeftIso_naturality_fst, ← reassoc_of% (objLeftIso_rightIso n g o.obj x w),
    NatTrans.naturality]

/-- The pairings of a central object are values moving past `G` and crossed by pairs. -/
def crossedValues :
    CrossedValues k γ₀.proj γ.proj (n.toFunctor.obj o.obj) (BimoduleCategory.middle k) where
  cross := crossValue n o
  move g x := objLeftIso n g o.obj x
  cross_natural x _ _ q := crossValue_naturality n o x q
  cross_natural_snd f w := crossValue_naturality_snd n o f w
  cross_tensor := crossValue_tensor n o
  cross_unit := crossValue_unit n o
  move_natural f x := (n.toComponentwiseBalancedFunctor.inclRightActionIso o.obj x).hom.naturality f
  move_natural_snd g x x' f := by
    rw [objLeftIso_hom, objLeftIso_hom, n.leftIso_naturality_snd_assoc, Category.assoc,
      NatTrans.naturality]
  move_tensor g g' x := by
    refine Eq.trans ?_ ((n.toComponentwiseBalancedFunctor.objLeftLinear_assoc o.obj g g' x).symm)
    simp only [Category.assoc]
    rfl
  move_unit x := by
    rw [objLeftIso_hom, Category.assoc]
    exact (n.leftIso_unit o.obj x).symm
  cross_move := crossValue_move n o

/-- The middle isomorphisms correspond under the crossing. -/
theorem crossedValues_middle (a : A₂.carrier) (x : J.carrier) :
    (n.toFunctor.obj o.obj).obj x ⊴ᵣ γ.middle.hom.app a ≫
        (crossValue n o x (𝟙_ C.carrier, (D.central.left.obj a).1)).hom ≫
          η γ₀.proj ⊵ₗ _ ≫ (λₗ _).hom =
      (crossValue n o x ((C.central.right.obj a).1, 𝟙_ D.carrier)).hom ≫
        γ₀.proj.obj ((C.central.right.obj a).1, 𝟙_ G.carrier) ⊴ₗ
            (n.toFunctor.obj o.obj).map (ρᵣ x).hom ≫
          γ₀.middle.hom.app a ⊵ₗ (n.toFunctor.obj o.obj).obj x ≫
            (objLeftIso n (G.central.left.obj a).1 o.obj x).hom ≫
              (n.toFunctor.obj o.obj).map (J.centeredLeft.iso a x).hom := by
  let y := x ⊙ᵣ (D.central.left.obj a).1
  have h : η γ₀.proj ⊵ₗ (n.toFunctor.obj o.obj).obj y ≫ (λₗ _).hom =
      (leftAt n (𝟙_ C.carrier) o.obj y).hom ≫
        (n.toFunctor.map (λₗ[C.carrier] o.obj).hom).app y := by
    rw [leftAt_hom, Category.assoc, NatTrans.naturality]
    exact (n.leftIso_unit o.obj y).symm
  erw [h]
  rw [crossValue_hom, crossValue_hom]
  erw [Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← NatTrans.comp_app,
    ← Functor.map_comp, o.swap_unit, ← n.rightIso_middle a o.obj x]
  rw [Category.assoc, Category.assoc]
  refine congrArg (_ ≫ ·) ?_
  have hmid : γ₀.middle.hom.app a ⊵ₗ (n.toFunctor.obj o.obj).obj x ≫
      (objLeftIso n (G.central.left.obj a).1 o.obj x).hom =
      (leftAt n (C.central.right.obj a).1 o.obj x).hom ≫
        (n.toFunctor.map (M.centeredRight.iso a o.obj).hom).app x ≫
          (n.balance o.obj a x).hom := by
    rw [leftAt_hom, Category.assoc]
    erw [NatTrans.naturality_assoc]
    exact (n.leftIso_middle a o.obj x).symm
  have hR : (o.swap (C.central.right.obj a).1).hom ≫ (M.centeredRight.iso a o.obj).hom = 𝟙 _ := by
    rw [← cancel_epi (M.centeredRight.iso a o.obj).hom, reassoc_of% (o.centered_swap a),
      Category.comp_id]
  exact (middle_paste hmid (leftAt_naturality_snd n (C.central.right.obj a).1 o.obj (ρᵣ x).hom)
    (Iso.inv_hom_id _) ((n.toFunctor.map (o.swap (C.central.right.obj a).1).hom).naturality
      (ρᵣ x).hom).symm
    (by rw [← NatTrans.comp_app, ← Functor.map_comp, hR, CategoryTheory.Functor.map_id,
      NatTrans.id_app])).symm

end Central

/-- On the unit of the identity bimodule the two actions agree. -/
def unitCentralObject (C : CentralAlgebra A₁ A₂) : CentralObject C.identityBimodule where
  obj := 𝟙_ C.carrier
  swap (c : C.carrier) := (λ_ c ≪≫ (ρ_ c).symm : 𝟙_ C.carrier ⊗ c ≅ c ⊗ 𝟙_ C.carrier)
  swap_natural f := by
    change 𝟙_ C.carrier ◁ f ≫ (λ_ _).hom ≫ (ρ_ _).inv = ((λ_ _).hom ≫ (ρ_ _).inv) ≫ f ▷ 𝟙_ _
    simp
  swap_tensor c c' := by
    change ((λ_ (c ⊗ c')).hom ≫ (ρ_ (c ⊗ c')).inv) ≫ (α_ c c' (𝟙_ C.carrier)).hom =
      (α_ (𝟙_ C.carrier) c c').inv ≫ ((λ_ c).hom ≫ (ρ_ c).inv) ▷ c' ≫
        (α_ c (𝟙_ C.carrier) c').hom ≫ c ◁ ((λ_ c').hom ≫ (ρ_ c').inv)
    monoidal
  swap_unit := by
    change ((λ_ (𝟙_ C.carrier)).hom ≫ (ρ_ (𝟙_ C.carrier)).inv) ≫ (λ_ _).hom = (ρ_ _).hom
    simp [unitors_equal]
  centered_swap a := by
    change ((C.central.right.obj a).2.β (𝟙_ C.carrier)).hom ≫ (λ_ _).hom ≫ (ρ_ _).inv = 𝟙 _
    simp [DrinfeldCenter.halfBraiding_unit]

end BraidedDualizability.AdjointOne

end
