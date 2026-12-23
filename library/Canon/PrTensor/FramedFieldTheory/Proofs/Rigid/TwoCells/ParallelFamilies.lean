/-
Functors on diagrams of parallel arrows that commute with evaluation, reindexing and constants.
-/
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Pointwise extensions to diagrams of parallel arrows

An endofunctor of a category extends to diagrams of parallel arrows by composition. An
endofunctor of the diagrams that commutes with evaluations and constant diagrams, and with
restriction to single arrows, has isomorphic values.

* `RigidField.parallelHom`: morphisms of diagrams of parallel arrows.
* `RigidField.nonempty_iso_comp_of_natural`: the comparison.
-/

universe w v u

namespace BraidedDualizability.RigidField

open CategoryTheory CategoryTheory.Limits

open WalkingParallelFamily WalkingParallelFamily.Hom

variable {M : Type u} [Category.{v} M] {I : Type w}

/-- A morphism of diagrams of parallel arrows from its two components. -/
def parallelHom {F G : WalkingParallelFamily I ⥤ M} (a : F.obj zero ⟶ G.obj zero)
    (b : F.obj one ⟶ G.obj one) (w : ∀ e, F.map (line e) ≫ b = a ≫ G.map (line e)) : F ⟶ G where
  app
    | zero => a
    | one => b
  naturality := by
    rintro _ _ (j | e)
    · simp
    · exact w e

/-- Three commutative squares in a row compose. -/
theorem comp_three {A A' B B' C C' D D' : M} {f : A ⟶ B} {g : B ⟶ C} {h : C ⟶ D} {f' : A' ⟶ B'}
    {g' : B' ⟶ C'} {h' : C' ⟶ D'} {a : A ⟶ A'} {b : B ⟶ B'} {c : C ⟶ C'} {d : D ⟶ D'}
    (hf : a ≫ f' = f ≫ b) (hg : b ≫ g' = g ≫ c) (hh : c ≫ h' = h ≫ d) :
    a ≫ f' ≫ g' ≫ h' = (f ≫ g ≫ h) ≫ d := by
  rw [Category.assoc, Category.assoc, ← hh, ← reassoc_of% hg, ← reassoc_of% hf]

/-- An arrow is conjugate to the conjugate of an arrow intertwined with it. -/
theorem eq_comp_conj {A A₀ A₁ A₂ B B₀ B₁ B₂ : M} {x : A ⟶ A₀} {z : A₀ ⟶ B₀} {y : B₀ ⟶ B}
    {r₀ : A₀ ⟶ A₁} {r₁ : B₀ ⟶ B₁} {r₁' : B₁ ⟶ B₀} {z' : A₁ ⟶ B₁} {p : A₁ ⟶ A₂}
    {p' : A₂ ⟶ A₁} {q : B₁ ⟶ B₂} {q' : B₂ ⟶ B₁} (hz : z ≫ r₁ = r₀ ≫ z')
    (hr : r₁ ≫ r₁' = 𝟙 _) (hp : p ≫ p' = 𝟙 _) (hq : q ≫ q' = 𝟙 _) :
    x ≫ z ≫ y = (x ≫ r₀ ≫ p) ≫ (p' ≫ z' ≫ q) ≫ q' ≫ r₁' ≫ y := by
  simp only [Category.assoc]
  rw [reassoc_of% hp, reassoc_of% hq, ← reassoc_of% hz, reassoc_of% hr]

/-- A conjugate of a natural family of arrows, evaluated along a morphism. -/
theorem conj_comp_eq {A A₀ B B₀ B₁ : M} {x : A ⟶ A₀} {z : A₀ ⟶ B₀} {y : B₀ ⟶ A}
    {z' : A₀ ⟶ B₁} {f : B₀ ⟶ B₁} {y' : B₁ ⟶ B} {g : A ⟶ B}
    (hz : z' = z ≫ f) (hy : f ≫ y' = y ≫ g) : x ≫ z' ≫ y' = (x ≫ z ≫ y) ≫ g := by
  rw [hz, Category.assoc, Category.assoc, Category.assoc, hy]

/-- A commuting arrow moves to the end of a composite. -/
theorem comp_push {A A' B B' C D : M} {x : A ⟶ A'} {w w' : A' ⟶ B} {f : B ⟶ B'} {y : B' ⟶ D}
    {y' : B ⟶ C} {g : C ⟶ D} (hy : f ≫ y = y' ≫ g) (hw : w = w') :
    x ≫ (w ≫ f) ≫ y = (x ≫ w' ≫ y') ≫ g := by
  rw [hw, Category.assoc, Category.assoc, Category.assoc, hy]

variable [HasZeroMorphisms M] {N : Type*} [Category N] (Z : M ⥤ N)

/-- A natural endomorphism of the value at the source depends on the source alone. -/
theorem app_eq_app_const_zero
    (α : (evaluation (WalkingParallelFamily I) M).obj zero ⋙ Z ⟶
      (evaluation (WalkingParallelFamily I) M).obj zero ⋙ Z)
    (X : WalkingParallelFamily I ⥤ M) :
    α.app X = α.app ((Functor.const _).obj (X.obj zero)) := by
  let Y : WalkingParallelFamily I ⥤ M := parallelFamily fun _ => (0 : X.obj zero ⟶ X.obj zero)
  have h₁ : Z.map (𝟙 (X.obj zero)) ≫ α.app Y = α.app X ≫ Z.map (𝟙 (X.obj zero)) :=
    α.naturality (parallelHom (F := X) (G := Y) (𝟙 _) (0 : X.obj one ⟶ X.obj zero)
      fun _ => comp_zero.trans comp_zero.symm)
  have h₂ : Z.map (𝟙 (X.obj zero)) ≫ α.app Y =
      α.app ((Functor.const _).obj (X.obj zero)) ≫ Z.map (𝟙 (X.obj zero)) :=
    α.naturality (parallelHom (F := (Functor.const _).obj (X.obj zero)) (G := Y) (𝟙 _)
      (0 : X.obj zero ⟶ X.obj zero) fun _ => comp_zero.trans comp_zero.symm)
  refine (cancel_mono (Z.map (𝟙 (X.obj zero)))).1 (h₁.symm.trans h₂)

/-- A natural endomorphism of the value at the target depends on the target alone. -/
theorem app_eq_app_const_one
    (α : (evaluation (WalkingParallelFamily I) M).obj one ⋙ Z ⟶
      (evaluation (WalkingParallelFamily I) M).obj one ⋙ Z)
    (X : WalkingParallelFamily I ⥤ M) :
    α.app X = α.app ((Functor.const _).obj (X.obj one)) := by
  let Y : WalkingParallelFamily I ⥤ M := parallelFamily fun _ => (0 : X.obj one ⟶ X.obj one)
  have h₁ : Z.map (𝟙 (X.obj one)) ≫ α.app X = α.app Y ≫ Z.map (𝟙 (X.obj one)) :=
    α.naturality (parallelHom (F := Y) (G := X) (0 : X.obj one ⟶ X.obj zero) (𝟙 _)
      fun _ => zero_comp.trans zero_comp.symm)
  have h₂ : Z.map (𝟙 (X.obj one)) ≫ α.app ((Functor.const _).obj (X.obj one)) =
      α.app Y ≫ Z.map (𝟙 (X.obj one)) :=
    α.naturality (parallelHom (F := Y) (G := (Functor.const _).obj (X.obj one))
      (0 : X.obj one ⟶ X.obj one) (𝟙 _) fun _ => zero_comp.trans zero_comp.symm)
  refine (cancel_epi (Z.map (𝟙 (X.obj one)))).1 (h₁.trans h₂.symm)

omit [HasZeroMorphisms M] in
/-- A single arrow is reached from the constant diagram at its source. -/
theorem transport_single (Z₁ : (WalkingParallelFamily PUnit.{w + 1} ⥤ M) ⥤
      (WalkingParallelFamily PUnit.{w + 1} ⥤ M)) (F : M ⥤ M)
    (E : ∀ j, Z₁ ⋙ (evaluation _ M).obj j ≅ (evaluation _ M).obj j ⋙ F)
    (Y : WalkingParallelFamily PUnit.{w + 1} ⥤ M) :
    (E zero).inv.app Y ≫ (Z₁.obj Y).map (line PUnit.unit) ≫ (E one).hom.app Y =
      ((E zero).inv.app ((Functor.const _).obj (Y.obj zero)) ≫
        (Z₁.obj ((Functor.const _).obj (Y.obj zero))).map (line PUnit.unit) ≫
          (E one).hom.app ((Functor.const _).obj (Y.obj zero))) ≫
        F.map (Y.map (line PUnit.unit)) := by
  let κ : (Functor.const _).obj (Y.obj zero) ⟶ Y :=
    parallelHom (𝟙 _) (Y.map (line PUnit.unit)) fun e => by simp
  have h₀ : F.map (𝟙 (Y.obj zero)) ≫ (E zero).inv.app Y =
      (E zero).inv.app _ ≫ (Z₁.map κ).app zero :=
    (E zero).inv.naturality κ
  have h₁ : (Z₁.map κ).app one ≫ (E one).hom.app Y =
      (E one).hom.app ((Functor.const _).obj (Y.obj zero)) ≫ F.map (Y.map (line PUnit.unit)) :=
    (E one).hom.naturality κ
  rw [F.map_id, Category.id_comp] at h₀
  have hn : (Z₁.map κ).app zero ≫ (Z₁.obj Y).map (line PUnit.unit) =
      (Z₁.obj ((Functor.const _).obj (Y.obj zero))).map (line PUnit.unit) ≫
        (Z₁.map κ).app one :=
    ((Z₁.map κ).naturality (line PUnit.unit)).symm
  exact (congrArg (· ≫ _) h₀).trans ((Category.assoc _ _ _).trans
    (((congrArg ((E zero).inv.app _ ≫ ·) (Category.assoc _ _ _).symm)).trans
      (conj_comp_eq hn h₁)))

variable (F : M ⥤ M)
  (ZI : (WalkingParallelFamily I ⥤ M) ⥤ (WalkingParallelFamily I ⥤ M))
  (Z₁ : (WalkingParallelFamily PUnit.{w + 1} ⥤ M) ⥤
    (WalkingParallelFamily PUnit.{w + 1} ⥤ M))

/-- An endofunctor of diagrams of parallel arrows that commutes with evaluations, constant
diagrams and restrictions to single arrows is pointwise. -/
theorem nonempty_iso_comp_of_natural
    (E : ∀ j, ZI ⋙ (evaluation _ M).obj j ≅ (evaluation _ M).obj j ⋙ F)
    (E₁ : ∀ j, Z₁ ⋙ (evaluation _ M).obj j ≅ (evaluation _ M).obj j ⋙ F)
    (K : F ⋙ Functor.const (WalkingParallelFamily I) ≅ Functor.const _ ⋙ ZI)
    (R : ∀ e : I,
      ZI ⋙ (Functor.whiskeringLeft _ _ M).obj (parallelFamily fun _ : PUnit.{w + 1} => line e) ≅
        (Functor.whiskeringLeft _ _ M).obj (parallelFamily fun _ : PUnit.{w + 1} => line e) ⋙ Z₁)
    (X : WalkingParallelFamily I ⥤ M) : Nonempty (ZI.obj X ≅ X ⋙ F) := by
  -- the transport of an arrow, and its value on constant diagrams
  let τ (e : I) (Y : WalkingParallelFamily I ⥤ M) : F.obj (Y.obj zero) ⟶ F.obj (Y.obj one) :=
    (E zero).inv.app Y ≫ (ZI.obj Y).map (line e) ≫ (E one).hom.app Y
  let u (m : M) : F.obj m ≅ F.obj m :=
    ((E zero).app ((Functor.const _).obj m)).symm ≪≫ ((K.app m).app zero).symm ≪≫
      (K.app m).app one ≪≫ (E one).app ((Functor.const _).obj m)
  have hu (e : I) (m : M) : τ e ((Functor.const _).obj m) = (u m).hom := by
    have h := (K.hom.app m).naturality (line e)
    dsimp at h
    simp only [Category.id_comp] at h
    refine congrArg (fun t => (E zero).inv.app _ ≫ t) ?_
    change (ZI.obj ((Functor.const _).obj m)).map (line e) ≫ _ =
      (K.inv.app m).app zero ≫ (K.hom.app m).app one ≫ _
    rw [h, ← Category.assoc, ← Category.assoc]
    congr 1
    have h' := congrArg (fun t => t.app zero) (K.inv_hom_id_app m)
    dsimp at h'
    rw [h']
    simp
  have hτ (e : I) : τ e X = (u (X.obj zero)).hom ≫ F.map (X.map (line e)) := by
    let φ : WalkingParallelFamily PUnit.{w + 1} ⥤ WalkingParallelFamily I :=
      parallelFamily fun _ => line e
    let W := (Functor.whiskeringLeft _ _ M).obj φ
    -- the two corrections between the evaluations
    let a : (evaluation _ M).obj zero ⋙ F ⟶ (evaluation _ M).obj zero ⋙ F :=
      { app Y := (E zero).inv.app Y ≫ ((R e).hom.app Y).app zero ≫ (E₁ zero).hom.app (W.obj Y)
        naturality Y Y' g := by
          have h₁ : (Z₁.map (W.map g)).app zero ≫ (E₁ zero).hom.app (W.obj Y') =
              (E₁ zero).hom.app (W.obj Y) ≫ F.map (g.app zero) :=
            (E₁ zero).hom.naturality (W.map g)
          have h₂ : (ZI.map g).app zero ≫ ((R e).hom.app Y').app zero =
              ((R e).hom.app Y).app zero ≫ (Z₁.map (W.map g)).app zero :=
            congrArg (fun t => t.app zero) ((R e).hom.naturality g)
          have h₃ : F.map (g.app zero) ≫ (E zero).inv.app Y' =
              (E zero).inv.app Y ≫ (ZI.map g).app zero :=
            (E zero).inv.naturality g
          exact comp_three h₃ h₂ h₁ }
    let b : (evaluation _ M).obj one ⋙ F ⟶ (evaluation _ M).obj one ⋙ F :=
      { app Y := (E₁ one).inv.app (W.obj Y) ≫ ((R e).inv.app Y).app one ≫ (E one).hom.app Y
        naturality Y Y' g := by
          have h₁ : F.map (g.app one) ≫ (E₁ one).inv.app (W.obj Y') =
              (E₁ one).inv.app (W.obj Y) ≫ (Z₁.map (W.map g)).app one :=
            (E₁ one).inv.naturality (W.map g)
          have h₂ : (Z₁.map (W.map g)).app one ≫ ((R e).inv.app Y').app one =
              ((R e).inv.app Y).app one ≫ (ZI.map g).app one :=
            congrArg (fun t => t.app one) ((R e).inv.naturality g)
          have h₃ : (ZI.map g).app one ≫ (E one).hom.app Y' =
              (E one).hom.app Y ≫ F.map (g.app one) :=
            (E one).hom.naturality g
          exact comp_three h₁ h₂ h₃ }
    have key (Y : WalkingParallelFamily I ⥤ M) : τ e Y = a.app Y ≫
        ((E₁ zero).inv.app (W.obj Y) ≫ (Z₁.obj (W.obj Y)).map (line PUnit.unit) ≫
          (E₁ one).hom.app (W.obj Y)) ≫ b.app Y := by
      have h := ((R e).hom.app Y).naturality (line PUnit.unit)
      have h' := congrArg (fun t => t.app one) ((R e).hom_inv_id_app Y)
      dsimp [W, φ] at h h'
      change _ = ((E zero).inv.app Y ≫ ((R e).hom.app Y).app zero ≫ (E₁ zero).hom.app (W.obj Y)) ≫
        _ ≫ (E₁ one).inv.app (W.obj Y) ≫ ((R e).inv.app Y).app one ≫ (E one).hom.app Y
      exact eq_comp_conj h h' ((E₁ zero).hom_inv_id_app _) ((E₁ one).hom_inv_id_app _)
    let C (m : M) := (Functor.const (WalkingParallelFamily PUnit.{w + 1})).obj m
    let w₁ (m : M) := (E₁ zero).inv.app (C m) ≫ (Z₁.obj (C m)).map (line PUnit.unit) ≫
      (E₁ one).hom.app (C m)
    have hX : (E₁ zero).inv.app (W.obj X) ≫ (Z₁.obj (W.obj X)).map (line PUnit.unit) ≫
        (E₁ one).hom.app (W.obj X) = w₁ (X.obj zero) ≫ F.map (X.map (line e)) :=
      transport_single Z₁ F E₁ (W.obj X)
    have hC : (E₁ zero).inv.app (W.obj ((Functor.const _).obj (X.obj zero))) ≫
        (Z₁.obj (W.obj ((Functor.const _).obj (X.obj zero)))).map (line PUnit.unit) ≫
        (E₁ one).hom.app (W.obj ((Functor.const _).obj (X.obj zero))) = w₁ (X.obj zero) :=
      (transport_single Z₁ F E₁ (W.obj ((Functor.const _).obj (X.obj zero)))).trans
        ((congrArg (_ ≫ ·) (F.map_id _)).trans (Category.comp_id _))
    have hb : b.app ((Functor.const _).obj (X.obj zero)) ≫ F.map (X.map (line e)) =
        F.map (X.map (line e)) ≫ b.app ((Functor.const _).obj (X.obj one)) :=
      (b.naturality ((Functor.const _).map (X.map (line e)))).symm
    rw [← hu e]
    refine (key X).trans (Eq.trans ?_ (congrArg (fun t => t ≫ F.map (X.map (line e)))
      (key ((Functor.const _).obj (X.obj zero)))).symm)
    refine (congrArg₂ (fun s t => s ≫ t ≫ b.app X) (app_eq_app_const_zero F a X) hX).trans ?_
    refine (congrArg (fun t => a.app ((Functor.const _).obj (X.obj zero)) ≫
        (w₁ (X.obj zero) ≫ F.map (X.map (line e))) ≫ t)
      (app_eq_app_const_one F b X)).trans ?_
    exact comp_push hb.symm hC.symm
  exact ⟨NatIso.ofComponents
    (fun j => match j with
      | zero => (E zero).app X ≪≫ u (X.obj zero)
      | one => (E one).app X)
    (by
      rintro _ _ (j | e)
      · simp
      · change (ZI.obj X).map (line e) ≫ (E one).hom.app X =
          ((E zero).hom.app X ≫ (u (X.obj zero)).hom) ≫ F.map (X.map (line e))
        rw [Category.assoc, ← hτ e]
        exact (Iso.hom_inv_id_app_assoc (E zero) X _).symm)⟩

end BraidedDualizability.RigidField
