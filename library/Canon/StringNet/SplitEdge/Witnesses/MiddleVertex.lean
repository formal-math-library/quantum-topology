import Canon.Lemmas.FurtherTheory.SplitEdgeLocal.Reindex
import Canon.Lemmas.StringNet.CrossRelations
import Canon.Lemmas.StringNet.DaggerPivotal
import Canon.Lemmas.StringNet.EdgeLoops
import Canon.Lemmas.StringNet.Project
import Canon.Lemmas.TensorCat.CStar.Inner
import Canon.TensorCat.UnitarySpherical

/-!
# A loop at a vertex in the middle of a link

A vertex in the middle of a link joins the two halves of the link by a coevaluation. A loop next to
the link keeps it one. So merging the loop into the two halves gives there the trace of the two
merging morphisms, one after the other.

## Main results

* `Supplements.LevinWen.cornerVertex_bigon`: the coevaluation with loops is a coevaluation.
* `Supplements.LevinWen.daggerInner_bigon`: the trace of the merging morphisms.
* `Supplements.LevinWen.mergedVertex_heq`: the other vertices do not change.
-/

universe v u t

namespace Supplements.LevinWen

open CategoryTheory MonoidalCategory Autonomous StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The coevaluation of `X`, as a vertex with two legs. -/
def cup (X : C) : 𝟙_ C ⟶ X ⊗ ((Xᘁ : C) ⊗ 𝟙_ C) :=
  η_ X (Xᘁ : C) ≫ X ◁ (ρ_ (Xᘁ : C)).inv

variable [PivotalCategoryB C]

/-- The coevaluation of a strand between the strands of two loops. -/
def nestedCup (X T H : C) : 𝟙_ C ⟶ (((Hᘁ : C) ⊗ X) ⊗ T) ⊗ (((Tᘁ : C) ⊗ (Xᘁ : C)) ⊗ H) :=
  pivotalCoevaluation H ⊗≫ (Hᘁ : C) ◁ (η_ X (Xᘁ : C) ⊗≫ X ◁ η_ T (Tᘁ : C) ▷ (Xᘁ : C)) ▷ H ⊗≫ 𝟙 _

/-- The coevaluation between two loops undoes the evaluation between them. -/
theorem nestedCup_negPairing (X T H : C) :
    nestedCup X T H ▷ (((Hᘁ : C) ⊗ X) ⊗ T) ≫ (α_ _ _ _).hom ≫
      (((Hᘁ : C) ⊗ X) ⊗ T) ◁ negPairing T X H = (λ_ _).hom ≫ (ρ_ _).inv := by
  have hH : pivotalCoevaluation H ▷ (Hᘁ : C) ⊗≫ (Hᘁ : C) ◁ pivotalEvaluation H = ⊗𝟙.hom := by
    have h := pivotalCoevaluation_whiskerRight_comp_whiskerLeft_pivotalEvaluation H
    calc
      _ = pivotalCoevaluation H ▷ (Hᘁ : C) ≫ (α_ (Hᘁ : C) H (Hᘁ : C)).hom ≫
        (Hᘁ : C) ◁ pivotalEvaluation H := by monoidal
      _ = _ := by rw [h]; monoidal
  calc
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation H ▷ (((Hᘁ : C) ⊗ X) ⊗ T) ⊗≫
          (Hᘁ : C) ◁ ((η_ X (Xᘁ : C) ⊗≫ X ◁ η_ T (Tᘁ : C) ▷ (Xᘁ : C)) ▷ (H ⊗ (Hᘁ : C)) ≫
            _ ◁ pivotalEvaluation H) ▷ (X ⊗ T) ⊗≫
          (Hᘁ : C) ◁ (X ⊗ (T ⊗ (Tᘁ : C))) ◁ ε_ X (Xᘁ : C) ▷ T ⊗≫
          (Hᘁ : C) ◁ (X ⊗ T) ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 _ := by
      dsimp only [nestedCup, negPairing]
      monoidal
    _ = 𝟙 _ ⊗≫ (pivotalCoevaluation H ▷ (Hᘁ : C) ⊗≫ (Hᘁ : C) ◁ pivotalEvaluation H) ▷ (X ⊗ T) ⊗≫
          (Hᘁ : C) ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ (η_ T (Tᘁ : C) ▷ ((Xᘁ : C) ⊗ X) ≫
            _ ◁ ε_ X (Xᘁ : C))) ▷ T ⊗≫
          (Hᘁ : C) ◁ (X ⊗ T) ◁ ε_ T (Tᘁ : C) ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = 𝟙 _ ⊗≫ (Hᘁ : C) ◁ (η_ X (Xᘁ : C) ▷ X ⊗≫ X ◁ ε_ X (Xᘁ : C)) ▷ T ⊗≫
          (Hᘁ : C) ◁ X ◁ (η_ T (Tᘁ : C) ▷ T ⊗≫ T ◁ ε_ T (Tᘁ : C)) ⊗≫ 𝟙 _ := by
      rw [hH, ← whisker_exchange]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'', ExactPairing.evaluation_coevaluation'']
      monoidal

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- A morphism that undoes an evaluation is the coevaluation. -/
theorem comp_whiskerLeft_eq_coevaluation {Z W U : C} [ExactPairing Z W] (c : 𝟙_ C ⟶ Z ⊗ U)
    (g : U ⟶ W) (h : c ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ (g ▷ Z ≫ ε_ Z W) = (λ_ Z).hom ≫ (ρ_ Z).inv) :
    c ≫ Z ◁ g = η_ Z W := by
  calc
    _ = 𝟙 _ ⊗≫ (c ▷ 𝟙_ C ≫ (Z ⊗ U) ◁ η_ Z W) ⊗≫ Z ◁ (g ▷ Z ≫ ε_ Z W) ▷ W ⊗≫ 𝟙 _ := by
      have h' : W ◁ η_ Z W ⊗≫ ε_ Z W ▷ W = ⊗𝟙.hom := ExactPairing.coevaluation_evaluation'' Z W
      calc
        _ = c ⊗≫ Z ◁ g ⊗≫ Z ◁ (W ◁ η_ Z W ⊗≫ ε_ Z W ▷ W) ⊗≫ 𝟙 _ := by
          rw [h']
          monoidal
        _ = 𝟙 _ ⊗≫ c ⊗≫ Z ◁ (g ▷ 𝟙_ C ≫ W ◁ η_ Z W) ⊗≫ Z ◁ ε_ Z W ▷ W ⊗≫ 𝟙 _ := by
          monoidal
        _ = _ := by
          rw [← whisker_exchange]
          monoidal
    _ = η_ Z W ⊗≫ (c ▷ Z ≫ (α_ _ _ _).hom ≫ Z ◁ (g ▷ Z ≫ ε_ Z W)) ▷ W ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]
      monoidal
    _ = _ := by
      rw [h]
      monoidal

/-- The strand of colour `Xᘁ` between the loops is the dual of the strand of colour `X` between
them. -/
theorem nestedCup_comp_negConv (X T H : C) :
    nestedCup X T H ≫ (((Hᘁ : C) ⊗ X) ⊗ T) ◁ negConv T X H =
      η_ (((Hᘁ : C) ⊗ X) ⊗ T) ((((Hᘁ : C) ⊗ X) ⊗ T)ᘁ : C) :=
  comp_whiskerLeft_eq_coevaluation _ _ ((congrArg (fun x => _ ≫ _ ≫ _ ◁ x)
    (negConv_whiskerRight_comp_evaluation T X H)).trans (nestedCup_negPairing X T H))

/-- Drawing two loops around a vertex with two legs puts the coevaluation there between them. -/
theorem dress_cup (X T H : C) :
    pivotalCoevaluation H ≫ ((ρ_ (Hᘁ : C)).inv ≫ (Hᘁ : C) ◁ cup X ≫
      threadStep (η_ T (Tᘁ : C)) (threadStep (W := 𝟙_ C) (W' := 𝟙_ C) (η_ H (Hᘁ : C))
        ((ρ_ (Hᘁ : C)).hom ≫ (λ_ (Hᘁ : C)).inv))) ▷ H ≫ (α_ _ _ _).hom ≫
          _ ◁ ε_ H (Hᘁ : C) ≫ (ρ_ _).hom =
      nestedCup X T H ≫ (((Hᘁ : C) ⊗ X) ⊗ T) ◁ (ρ_ _).inv := by
  calc
    _ = 𝟙 _ ⊗≫ pivotalCoevaluation H ⊗≫
          (Hᘁ : C) ◁ (η_ X (Xᘁ : C) ⊗≫ X ◁ η_ T (Tᘁ : C) ▷ (Xᘁ : C)) ▷ H ⊗≫
          (((Hᘁ : C) ⊗ X) ⊗ T) ◁ ((Tᘁ : C) ⊗ (Xᘁ : C)) ◁
            (η_ H (Hᘁ : C) ▷ H ⊗≫ H ◁ ε_ H (Hᘁ : C)) ⊗≫ 𝟙 _ := by
      dsimp only [threadStep, insertCorner, cup]
      monoidal
    _ = _ := by
      rw [ExactPairing.evaluation_coevaluation'']
      dsimp only [nestedCup]
      monoidal

/-- Between two loops the coevaluation of a strand becomes that of the strand with the loops. -/
theorem dress_cup_heq {X T H H' A A' Z Y Y' : C} (hA : A = X) (hA' : A' = (Xᘁ : C)) (hH : H' = H)
    (hZ : ((Hᘁ : C) ⊗ X) ⊗ T = Z) {φ : 𝟙_ C ⟶ A ⊗ (A' ⊗ 𝟙_ C)} (hφ : HEq φ (cup X))
    (e : (H'ᘁ : C) ⊗ H = (Hᘁ : C) ⊗ H) {l₁ : ((Hᘁ : C) ⊗ A) ⊗ T ⟶ Y}
    {l₂ : ((Tᘁ : C) ⊗ A') ⊗ H' ⟶ Y'} (hY : Y = Z) (hY' : Y' = (Zᘁ : C)) (h₁ : HEq l₁ (𝟙 Z))
    (h₂ : HEq l₂ (negConv T X H)) :
    HEq ((pivotalCoevaluation H ≫ ((ρ_ (Hᘁ : C)).inv ≫ (Hᘁ : C) ◁ φ ≫
      threadStep (η_ T (Tᘁ : C)) (threadStep (W := 𝟙_ C) (W' := 𝟙_ C) (η_ H' (H'ᘁ : C))
        ((ρ_ (H'ᘁ : C)).hom ≫ (λ_ (H'ᘁ : C)).inv))) ▷ H ≫ (α_ _ _ _).hom ≫
          _ ◁ (eqToHom e ≫ ε_ H (Hᘁ : C)) ≫ (ρ_ _).hom) ≫ (l₁ ⊗ₘ (l₂ ⊗ₘ 𝟙 (𝟙_ C)))) (cup Z) := by
  subst hA hA' hH hZ hY hY'
  obtain rfl := eq_of_heq hφ
  obtain rfl := eq_of_heq h₁
  obtain rfl := eq_of_heq h₂
  rw [eqToHom_refl, Category.id_comp, dress_cup, cup, ← nestedCup_comp_negConv]
  refine heq_of_eq ?_
  rw [tensorHom_id, id_tensorHom, Category.assoc, Category.assoc,
    ← MonoidalCategory.whiskerLeft_comp, ← MonoidalCategory.whiskerLeft_comp,
    rightUnitor_inv_naturality]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

omit [PivotalCategoryB C] in
/-- The two sides of a face with two sides have the same colour after loops have been added. -/
theorem loopColour_bigon (a : V → C) {X : E → C} {d : D}
    (h2 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) d = 2) (ho : o.1 d = true)
    (ho' : o.1 ((M.rot⁻¹ * M.flip) d) = false)
    (hX : X (M.edge ((M.rot⁻¹ * M.flip) d)) = X (M.edge d)) :
    loopColour o a X (M.edge ((M.rot⁻¹ * M.flip) d)) = loopColour o a X (M.edge d) := by
  have hs : (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) d) = d := by
    have := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := d)
    rwa [h2] at this
  rw [loopColour, loopColour, posDart_edge_of_neg M o ho', posDart_edge_of_pos M o ho, hX,
    vert_next_flip, vert_flip_eq_vert_next, hs]

/-- Loops around the vertices turn the coevaluation in a face with two sides into a coevaluation. -/
theorem cornerVertex_bigon (a : V → C) {X : E → C} {f : F}
    (h2 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) = 2) (ho : o.1 (base f) = true)
    (ho' : o.1 ((M.rot⁻¹ * M.flip) (base f)) = false)
    (hX : X (M.edge ((M.rot⁻¹ * M.flip) (base f))) = X (M.edge (base f)))
    {ψ : 𝟙_ C ⟶ boundaryWord M o base X f} (hψ : HEq ψ (cup (X (M.edge (base f))))) :
    HEq (cornerVertex o base a (fun _ => η_ _ _) X f ψ)
      (cup (loopColour o a X (M.edge (base f)))) := by
  have hs : (M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (base f)) = base f := by
    have := Function.iterate_minimalPeriod (f := ⇑(M.rot⁻¹ * M.flip)) (x := base f)
    rwa [h2] at this
  have cast_heq : ∀ {P Q R : C} (g : P ⟶ Q) (e : Q = R), HEq (g ≫ eqToHom e) g := by
    rintro P Q _ g rfl
    rw [eqToHom_refl, Category.comp_id]
  have hw : ∀ Y : D → C, listObj Y (walk M (base f)) =
      listObj Y (List.iterate (⇑(M.rot⁻¹ * M.flip)) (base f) 2) := fun Y => by rw [walk, h2]
  rw [cornerVertex_eq a (fun _ => η_ _ _) X f ψ rfl h2 (hw _) (by
    rw [Function.iterate_succ_apply, Function.iterate_one, hs]) (hw _).symm]
  refine (cast_heq _ _).trans ?_
  have hv : M.vert ((M.rot⁻¹ * M.flip) ((M.rot⁻¹ * M.flip) (base f))) = M.vert (base f) := by
    rw [hs]
  have hZ : loopColour o a X (M.edge (base f)) = (((a (M.vert (base f)))ᘁ : C) ⊗
      X (M.edge (base f))) ⊗ a (M.vert ((M.rot⁻¹ * M.flip) (base f))) := by
    rw [loopColour, posDart_edge_of_pos M o ho]
  refine dress_cup_heq (X := X (M.edge (base f))) (Z := loopColour o a X (M.edge (base f)))
    (congrArg (fun b => signed b _) ho) ?_ (congrArg a hv) hZ.symm ((cast_heq _ _).trans hψ) _
    (congrArg (fun b => signed b _) ho) ?_ ?_ ?_
  · exact (congrArg (fun b => signed b _) ho').trans (congrArg (signed false) hX)
  · exact (congrArg (fun b => signed b _) ho').trans
      (congrArg (signed false) (loopColour_bigon a h2 ho ho' hX))
  · have key : ∀ b (hb : o.1 (base f) = b), b = true → HEq (loopConvAux o a X (base f) b hb)
        (𝟙 (loopColour o a X (M.edge (base f)))) := by
      rintro _ hb rfl
      have : ∀ {P Q : C} (e : P = Q), HEq (eqToHom e) (𝟙 Q) := by
        rintro P _ rfl
        rfl
      exact this hZ.symm
    exact key _ rfl ho
  · have key : ∀ b (hb : o.1 ((M.rot⁻¹ * M.flip) (base f)) = b), b = false →
        HEq (loopConvAux o a X ((M.rot⁻¹ * M.flip) (base f)) b hb)
          (negConv (a (M.vert ((M.rot⁻¹ * M.flip) (base f)))) (X (M.edge (base f)))
            (a (M.vert (base f)))) := by
      rintro _ hb rfl
      dsimp only [loopConvAux]
      refine (cast_heq _ _).trans ?_
      rw [hX, hs]
      rfl
    exact key _ rfl ho'

omit [PivotalCategoryB C] in
/-- A morphism and a dual on the two legs of the coevaluation can both be put on the first leg. -/
theorem cup_comp_tensorHom {X Y : C} (x : X ⟶ Y) (y : Y ⟶ X) :
    cup X ≫ (x ⊗ₘ ((yᘁ : (Xᘁ : C) ⟶ (Yᘁ : C)) ⊗ₘ 𝟙 (𝟙_ C))) = cup Y ≫ (y ≫ x) ▷ _ := by
  have h := coevaluation_comp_rightAdjointMate y
  rw [tensorHom_id, tensorHom_def']
  calc
    _ = (η_ X (Xᘁ : C) ≫ X ◁ (yᘁ : (Xᘁ : C) ⟶ (Yᘁ : C))) ≫
          x ▷ (Yᘁ : C) ≫ Y ◁ (ρ_ (Yᘁ : C)).inv := by
      dsimp only [cup]
      monoidal
    _ = _ := by
      rw [h]
      dsimp only [cup]
      monoidal

section Dagger

open TensorCat DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [PivotalCategoryB C]
  [IsFusion ℂ C] [DaggerCategory C] [IsUnitarySphericalFusion C]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The inner product with the coevaluation is the trace. -/
theorem daggerInner_cup {X : C} (g : X ⟶ X) :
    daggerInner (cup X ≫ g ▷ _) (cup X) = PivotalCategoryB.scalarTrace ℂ g := by
  have h : (cup X ≫ g ▷ _) ≫ dagger (cup X) = PivotalCategoryB.rightTrace g := by
    rw [cup, dagger_comp, IsUnitarySphericalFusion.dagger_coevaluation,
      IsUnitaryFusion.dagger_whiskerLeft, IsUnitaryFusion.dagger_rightUnitor_inv,
      PivotalCategoryB.rightTrace]
    monoidal
  unfold daggerInner PivotalCategoryB.scalarTrace
  rw [h, IsSpherical.leftTrace_eq_rightTrace]

variable {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} {o : Orientation M}
  {base : F → D}

open FurtherTheory.StringNet in
/-- Loops merged into the two sides of a face with two sides give there the trace of the two merging
morphisms, one after the other. -/
theorem daggerInner_bigon (a : V → C) {X W : E → C} {f : F}
    (h2 : Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f) = 2) (ho : o.1 (base f) = true)
    (ho' : o.1 ((M.rot⁻¹ * M.flip) (base f)) = false)
    (hX : X (M.edge ((M.rot⁻¹ * M.flip) (base f))) = X (M.edge (base f)))
    (hW : W (M.edge ((M.rot⁻¹ * M.flip) (base f))) = W (M.edge (base f)))
    (m : ∀ e, (loopColour o a X e ⟶ W e) × (W e ⟶ loopColour o a X e))
    {y : W (M.edge (base f)) ⟶ loopColour o a X (M.edge (base f))}
    (hy : HEq (m (M.edge ((M.rot⁻¹ * M.flip) (base f)))).2 y) {α β : ℂ}
    {ψ : 𝟙_ C ⟶ boundaryWord M o base X f} (hψ : HEq ψ (α • cup (X (M.edge (base f)))))
    {χ : 𝟙_ C ⟶ boundaryWord M o base W f} (hχ : HEq χ (β • cup (W (M.edge (base f))))) :
    daggerInner (cornerVertex o base a (fun _ => η_ _ _) X f ψ ≫ listMap (fun d =>
        signedMap (o.1 d) (m (M.edge d)).1 (m (M.edge d)).2) (walk M (base f))) χ =
      α * starRingEnd ℂ β * PivotalCategoryB.scalarTrace ℂ (y ≫ (m (M.edge (base f))).1) := by
  have := IsFusion.simple_unit ℂ C
  have hL : walk M (base f) = [base f, (M.rot⁻¹ * M.flip) (base f)] := by
    rw [walk, h2]
    rfl
  have hword : ∀ {Y : E → C}, Y (M.edge ((M.rot⁻¹ * M.flip) (base f))) = Y (M.edge (base f)) →
      boundaryWord M o base Y f = Y (M.edge (base f)) ⊗ ((Y (M.edge (base f)))ᘁ ⊗ 𝟙_ C) := by
    intro Y hY
    rw [boundaryWord, hL]
    exact congrArg₂ (fun A B => A ⊗ (B ⊗ 𝟙_ C)) (congrArg (fun b => signed b _) ho)
      ((congrArg (fun b => signed b _) ho').trans (congrArg (signed false) hY))
  have hZ := loopColour_bigon a h2 ho ho' hX
  obtain ⟨ψ, hψ', rfl⟩ : ∃ ψ₀ : 𝟙_ C ⟶ boundaryWord M o base X f,
      HEq ψ₀ (cup (X (M.edge (base f)))) ∧ ψ = α • ψ₀ := by
    have key : ∀ {P Q : C} (_ : P = Q) (u : 𝟙_ C ⟶ P) (w : 𝟙_ C ⟶ Q), HEq u (α • w) →
        ∃ u₀, HEq u₀ w ∧ u = α • u₀ := by
      rintro P _ rfl u w h
      exact ⟨w, HEq.rfl, eq_of_heq h⟩
    exact key (hword hX) ψ _ hψ
  have hlist : HEq (listMap (fun d => signedMap (o.1 d) (m (M.edge d)).1 (m (M.edge d)).2)
      (walk M (base f))) ((m (M.edge (base f))).1 ⊗ₘ ((yᘁ : ((loopColour o a X
        (M.edge (base f)))ᘁ : C) ⟶ ((W (M.edge (base f)))ᘁ : C)) ⊗ₘ 𝟙 (𝟙_ C))) := by
    rw [hL]
    refine tensorHom_heq (signed_eq ho rfl) (signed_eq ho rfl)
      (congrArg (· ⊗ 𝟙_ C) (signed_eq ho' hZ)) (congrArg (· ⊗ 𝟙_ C) (signed_eq ho' hW)) ?_
      (tensorHom_heq (signed_eq ho' hZ) (signed_eq ho' hW) rfl rfl ?_ HEq.rfl)
    · exact signedMap_heq (b' := true) ho rfl rfl HEq.rfl HEq.rfl
    · have key : ∀ {P P' Q Q' : C} (b : Bool) (_ : b = false) (_ : P = P') (_ : Q = Q') (x : P ⟶ Q)
          {z : Q ⟶ P} {z' : Q' ⟶ P'}, HEq z z' → HEq (signedMap b x z) (rightAdjointMate z') := by
        rintro P _ Q _ _ rfl rfl rfl x z z' h
        rw [eq_of_heq h]
        rfl
      exact key _ ho' hZ hW _ hy
  have hmain := (comp_heq rfl (hword hZ) (hword hW) (cornerVertex_bigon a h2 ho ho' hX hψ')
    hlist).trans (heq_of_eq (cup_comp_tensorHom _ y))
  have key : ∀ {P Q : C} (_ : P = Q) {u u' : 𝟙_ C ⟶ P} {w w' : 𝟙_ C ⟶ Q}, HEq u w → HEq u' w' →
      daggerInner u u' = daggerInner w w' := by
    rintro P _ rfl u u' w w' h h'
    rw [eq_of_heq h, eq_of_heq h']
  rw [cornerVertex_smul, Linear.smul_comp, daggerInner_smul_left, key (hword hW) hmain hχ,
    daggerInner_smul_right, daggerInner_cup, mul_assoc]

end Dagger

section Rename

open FurtherTheory.StringNet

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C] {D V E F D' V' E' F' : Type t} [Finite D] [Finite D']
  {M : CombinatorialMapB D V E F} {M' : CombinatorialMapB D' V' E' F'} {o : Orientation M}
  {o' : Orientation M'} {base : F → D} {base' : F' → D'} (hbase : ∀ f, M.face (base f) = f)
  {φ : D → D'} {f : F} {f' : F'} {a : V → C} {a' : V' → C} {X W : E → C} {X' W' : E' → C}
  (hnext : ∀ d, M.face d = f → φ ((M.rot⁻¹ * M.flip) d) = (M'.rot⁻¹ * M'.flip) (φ d))
  (hinj : ∀ d d', M.face d = f → M.face d' = f → φ d = φ d' → d = d')
  (hfirst : φ (base f) = base' f') (ho : ∀ d, M.face d = f → o'.1 (φ d) = o.1 d)
  (ha : ∀ d, M.face d = f → a' (M'.vert (φ d)) = a (M.vert d))
  (hX : ∀ d, M.face d = f → X' (M'.edge (φ d)) = X (M.edge d))
  (hW : ∀ d, M.face d = f → W' (M'.edge (φ d)) = W (M.edge d))

include hbase hnext hinj hfirst ho ha hX hW in
/-- The vertex with loops merged into its legs, under a renaming of darts. -/
theorem mergedVertex_heq {ψ : 𝟙_ C ⟶ boundaryWord M o base X f}
    {ψ' : 𝟙_ C ⟶ boundaryWord M' o' base' X' f'} (hψ : HEq ψ ψ')
    {m : ∀ e, (loopColour o a X e ⟶ W e) × (W e ⟶ loopColour o a X e)}
    {m' : ∀ e, (loopColour o' a' X' e ⟶ W' e) × (W' e ⟶ loopColour o' a' X' e)}
    (hm : ∀ d, M.face d = f → HEq (m (M.edge d)) (m' (M'.edge (φ d)))) :
    HEq (cornerVertex o base a (fun _ => η_ _ _) X f ψ ≫
        listMap (fun d => signedMap (o.1 d) (m (M.edge d)).1 (m (M.edge d)).2) (walk M (base f)))
      (cornerVertex o' base' a' (fun _ => η_ _ _) X' f' ψ' ≫
        listMap (fun d => signedMap (o'.1 d) (m' (M'.edge d)).1 (m' (M'.edge d)).2)
          (walk M' (base' f'))) := by
  have hZ := fun d (hd : M.face d = f) => loopColour_rename hnext ho ha hX hd
  have key : ∀ {P P' Q Q' : C} (_ : P = P') (_ : Q = Q') {x : (P ⟶ Q) × (Q ⟶ P)}
      {x' : (P' ⟶ Q') × (Q' ⟶ P')}, HEq x x' → HEq x.1 x'.1 ∧ HEq x.2 x'.2 := by
    rintro P _ Q _ rfl rfl x x' h
    rw [eq_of_heq h]
    exact ⟨HEq.rfl, HEq.rfl⟩
  have hlist := listMap_iterate_heq (p := fun j => M.face j = f) (fun j => face_next M j) hnext
    (fun j hj => signed_eq (ho j hj).symm (hZ j hj).symm)
    (fun j hj => signed_eq (ho j hj).symm (hW j hj).symm)
    (g := fun d => signedMap (o.1 d) (m (M.edge d)).1 (m (M.edge d)).2)
    (g' := fun d => signedMap (o'.1 d) (m' (M'.edge d)).1 (m' (M'.edge d)).2)
    (fun j hj => signedMap_heq (ho j hj).symm (hZ j hj).symm (hW j hj).symm
      (key (hZ j hj).symm (hW j hj).symm (hm j hj)).1
      (key (hZ j hj).symm (hW j hj).symm (hm j hj)).2)
    (Function.minimalPeriod (⇑(M.rot⁻¹ * M.flip)) (base f)) (hbase f)
  rw [hfirst] at hlist
  exact comp_heq rfl (boundaryWord_rename hbase hnext hinj hfirst ho hZ).symm
    (boundaryWord_rename hbase hnext hinj hfirst ho hW).symm
    (cornerVertex_heq hbase hnext hinj hfirst ho ha hX hψ)
    (hlist.trans (by rw [← minimalPeriod_rename hbase hnext hinj hfirst]))

end Rename

end Supplements.LevinWen
