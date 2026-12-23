import Canon.Other.Proofs.HigherCategory.SimplicialSpace.HomotopyPullback
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.CategoricalSquare
import Canon.PrTensor.Presentation.Proofs.Model4.Pipeline.Universe.GroupoidNerve
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveFunctor
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic

/-!
# Squares of nerves of groupoids

An equivalence of categories gives a weak equivalence of nerves. Over the nerve of a groupoid the
homotopy fibre product of two nerves is the nerve of the categorical pullback, so a square of
functors which is an equivalence onto the categorical pullback gives a homotopy pullback square.
-/

universe w

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite Limits

namespace BraidedDualizability.BrTensModel.Universe

open Canon

/-- An equivalence of categories gives a weak equivalence of nerves. -/
theorem isWeakEquivalence_nerveMap {C D : Type w} [Category.{w} C] [Category.{w} D] (F : C ⥤ D)
    [F.IsEquivalence] : IsWeakEquivalence (nerveMap F) :=
  IsWeakEquivalence.of_homotopy_inverse _ (nerveMap F.inv)
    (SSet.NerveFunctor.nerveHomotopy F.asEquivalence.unitIso.inv)
    (SSet.NerveFunctor.nerveHomotopy F.asEquivalence.counitIso.hom)

namespace GroupoidNerve

variable {X Y Z : Type w} [Category.{w} X] [Category.{w} Y] [Category.{w} Z] (f : X ⥤ Z) (g : Y ⥤ Z)

/-- The functor on the product of an ordinal with the interval given by a natural transformation
of two chains. -/
def cylinder {l : ℕ} {F G : ComposableArrows Z l} (τ : F ⟶ G) :
    ULift.{w} (Fin (l + 1) × Fin (1 + 1)) ⥤ Z :=
  (Monotone.functor (f := fun x : ULift.{w} (Fin (l + 1) × Fin (1 + 1)) ↦ x.down.1)
      fun x y (h : x ≤ y) ↦ (show x.down ≤ y.down from h).1).prod'
    (Monotone.functor (f := fun x : ULift.{w} (Fin (l + 1) × Fin (1 + 1)) ↦ x.down.2)
      fun x y (h : x ≤ y) ↦ (show x.down ≤ y.down from h).2) ⋙ Functor.uncurry.obj
          (ComposableArrows.mk₁ τ).flip

/-- The family of paths given by a natural transformation of two chains. -/
def path {l : ℕ} {F G : ComposableArrows Z l} (τ : F ⟶ G) : Δ[l] ⊗ Δ[1] ⟶ nerve Z :=
  (SSet.prodStdSimplex.isoNerve l 1).hom ≫ nerveMap (cylinder τ)

theorem ι₀_path {l : ℕ} {F G : ComposableArrows Z l} (τ : F ⟶ G) :
    SSet.ι₀ ≫ path τ = SSet.yonedaEquiv.symm F := by
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b h ↦ ?_
  change F.map h ≫ ((ComposableArrows.mk₁ τ).map (𝟙 (0 : Fin 2))).app _ = _
  rw [(ComposableArrows.mk₁ τ).map_id]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem ι₁_path {l : ℕ} {F G : ComposableArrows Z l} (τ : F ⟶ G) :
    SSet.ι₁ ≫ path τ = SSet.yonedaEquiv.symm G := by
  refine SSet.yonedaEquiv.injective (Eq.trans ?_ (Equiv.apply_symm_apply _ _).symm)
  refine CategoryTheory.Functor.ext (fun _ ↦ rfl) fun a b h ↦ ?_
  change G.map h ≫ ((ComposableArrows.mk₁ τ).map (𝟙 (1 : Fin 2))).app _ = _
  rw [(ComposableArrows.mk₁ τ).map_id]
  exact (Category.comp_id _).trans ((Category.id_comp _).trans (Category.comp_id _)).symm

/-- The map of products with the interval given by an operator. -/
def cylinderShift {l l' : ℕ} (a : ⦋l'⦌ ⟶ ⦋l⦌) :
    ULift.{w} (Fin (l' + 1) × Fin (1 + 1)) ⥤ ULift.{w} (Fin (l + 1) × Fin (1 + 1)) :=
  Monotone.functor (f := fun x : ULift.{w} (Fin (l' + 1) × Fin (1 + 1)) ↦
      (ULift.up.{w} (a.toOrderHom x.down.1, x.down.2)))
    fun x y (h : x ≤ y) ↦ ⟨a.toOrderHom.monotone (show x.down ≤ y.down from h).1,
      (show x.down ≤ y.down from h).2⟩

theorem eq_zero_or_one (e : Fin (1 + 1)) : e = 0 ∨ e = 1 :=
  (Fin.forall_fin_two (p := fun e ↦ e = 0 ∨ e = 1)).2 ⟨.inl rfl, .inr rfl⟩ e

theorem cylinder_whiskerLeft {l l' : ℕ} (a : ⦋l'⦌ ⟶ ⦋l⦌) {F G : ComposableArrows Z l} (τ : F ⟶ G) :
    cylinder (Functor.whiskerLeft (SimplexCategory.toCat.map a).toFunctor τ) =
      cylinderShift a ⋙ cylinder τ := by
  refine CategoryTheory.Functor.ext ?_ ?_
  · rintro ⟨⟨i, e⟩⟩
    obtain rfl | rfl := eq_zero_or_one e
    · rfl
    · rfl
  · rintro ⟨⟨i, e⟩⟩ ⟨⟨j, e'⟩⟩ h
    have he : e ≤ e' := (show (i, e) ≤ (j, e') from (leOfHom h : ULift.up.{w}
        (i, e) ≤ ULift.up.{w} (j, e'))).2
    obtain rfl | rfl := eq_zero_or_one e
    all_goals obtain rfl | rfl := eq_zero_or_one e'
    all_goals first
      | exact absurd he (by decide)
      | exact ((Category.id_comp _).trans (Category.comp_id _)).symm

theorem map_path {l l' : ℕ} (a : ⦋l'⦌ ⟶ ⦋l⦌) {F G : ComposableArrows Z l} (τ : F ⟶ G) :
    path (Functor.whiskerLeft (SimplexCategory.toCat.map a).toFunctor τ) =
      SSet.stdSimplex.map a ▷ Δ[1] ≫ path τ := by
  unfold path
  rw [cylinder_whiskerLeft]
  rfl

variable [IsGroupoid Z] in
/-- A simplex of the nerve of the categorical pullback gives a simplex of the homotopy fibre
product. -/
def toHomotopyFiberProduct :
    haveI := kanComplex_nerve Z
    nerve (CategoricalPullback f g) ⟶ homotopyFiberProduct (nerveMap f) (nerveMap g) :=
  haveI := kanComplex_nerve Z
  { app := fun l ↦ ↾fun (s : ComposableArrows (CategoricalPullback f g) l.unop.len) ↦
      { fst := (s ⋙ CategoricalPullback.π₁ f g : ComposableArrows X l.unop.len)
        snd := (s ⋙ CategoricalPullback.π₂ f g : ComposableArrows Y l.unop.len)
        path := path (Functor.whiskerLeft s (CatCommSq.iso (CategoricalPullback.π₁ f g)
          (CategoricalPullback.π₂ f g) f g).hom)
        path_zero := ι₀_path _
        path_one := ι₁_path _ }
    naturality := fun l l' a ↦ by
      refine ConcreteCategory.hom_ext _ _ fun s ↦ ?_
      refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
      · rfl
      · rfl
      · exact map_path a.unop (Functor.whiskerLeft s
          (CatCommSq.iso (CategoricalPullback.π₁ f g) (CategoricalPullback.π₂ f g) f g).hom) }

theorem cylinder_map_vertical {l : ℕ} {F G : ComposableArrows Z l} (τ : F ⟶ G) (j : Fin (l + 1)) :
    (cylinder τ).map (homOfLE (show (ULift.up.{w} (j, (0 : Fin (1 + 1)))) ≤ ULift.up (j, 1) from
      ⟨le_rfl, Fin.zero_le _⟩)) = τ.app j := by
  change F.map (𝟙 j) ≫ τ.app j = τ.app j
  rw [F.map_id, Category.id_comp]

theorem path_injective {l : ℕ} {F G : ComposableArrows Z l} {τ τ' : F ⟶ G}
    (h : path τ = path τ') : τ = τ' := by
  have h' : cylinder τ = cylinder τ' := by
    have := nerveFunctor.map_injective (X := Cat.of _) (Y := Cat.of Z)
      (a₁ := (cylinder τ).toCatHom) (a₂ := (cylinder τ').toCatHom)
          ((Iso.cancel_iso_hom_left _ _ _).1 h)
    exact congrArg Cat.Hom.toFunctor this
  refine NatTrans.ext (funext fun j ↦ ?_)
  have := Functor.congr_hom h' (homOfLE (show (ULift.up.{w} (j, (0 : Fin (1 + 1)))) ≤
    ULift.up (j, 1) from ⟨le_rfl, Fin.zero_le _⟩))
  rw [cylinder_map_vertical, cylinder_map_vertical] at this
  exact this.trans ((Category.id_comp _).trans (Category.comp_id _))

theorem exists_path_eq {l : ℕ} {F G : ComposableArrows Z l} (γ : Δ[l] ⊗ Δ[1] ⟶ nerve Z)
    (h₀ : SSet.ι₀ ≫ γ = SSet.yonedaEquiv.symm F) (h₁ : SSet.ι₁ ≫ γ = SSet.yonedaEquiv.symm G) :
    ∃ τ : F ⟶ G, path τ = γ := by
  let e := SSet.prodStdSimplex.isoNerve.{w} l 1
  let Φ : ULift.{w} (Fin (l + 1) × Fin (1 + 1)) ⥤ Z :=
    (nerveFunctor.preimage (X := Cat.of _) (Y := Cat.of Z) (e.inv ≫ γ)).toFunctor
  have hΦ : e.hom ≫ nerveMap Φ = γ := by
    have := nerveFunctor.map_preimage (X := Cat.of _) (Y := Cat.of Z) (e.inv ≫ γ)
    exact (congrArg (e.hom ≫ ·) this).trans (e.hom_inv_id_assoc γ)
  let incl : Fin (1 + 1) → Fin (l + 1) ⥤ ULift.{w} (Fin (l + 1) × Fin (1 + 1)) := fun c ↦
    Monotone.functor (f := fun j ↦ ULift.up.{w} (j, c)) fun _ _ h ↦ ⟨h, le_rfl⟩
  have hF : incl 0 ⋙ Φ = F := by
    have := congrArg SSet.yonedaEquiv (hΦ ▸ h₀)
    exact this.trans (Equiv.apply_symm_apply _ _)
  have hG : incl 1 ⋙ Φ = G := by
    have := congrArg SSet.yonedaEquiv (hΦ ▸ h₁)
    exact this.trans (Equiv.apply_symm_apply _ _)
  subst hF hG
  let v : incl 0 ⟶ incl 1 :=
    { app := fun j ↦ homOfLE ⟨le_rfl, Fin.zero_le _⟩
      naturality := fun _ _ _ ↦ Subsingleton.elim _ _ }
  refine ⟨Functor.whiskerRight v Φ, ?_⟩
  have hc : cylinder (Functor.whiskerRight v Φ) = Φ := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨⟨i, c⟩⟩
      obtain rfl | rfl := eq_zero_or_one c
      · rfl
      · rfl
    · rintro ⟨⟨i, c⟩⟩ ⟨⟨j, c'⟩⟩ h
      have hc : c ≤ c' := (show (i, c) ≤ (j, c') from (leOfHom h : ULift.up.{w}
          (i, c) ≤ ULift.up.{w} (j, c'))).2
      have hij : i ≤ j := (show (i, c) ≤ (j, c') from (leOfHom h : ULift.up.{w}
          (i, c) ≤ ULift.up.{w} (j, c'))).1
      obtain rfl | rfl := eq_zero_or_one c
      all_goals obtain rfl | rfl := eq_zero_or_one c'
      all_goals first
        | exact absurd hc (by decide)
        | (refine Eq.trans ?_
            ((Category.id_comp (Φ.map h ≫ 𝟙 _)).trans (Category.comp_id (Φ.map h))).symm
           first
            | exact (Category.comp_id _).trans (congrArg Φ.map (Subsingleton.elim _ _))
            | exact (Φ.map_comp _ _).symm.trans (congrArg Φ.map (Subsingleton.elim _ _)))
  rw [path, hc, hΦ]

variable [IsGroupoid Z] in
/-- The nerve of the categorical pullback is the homotopy fibre product. -/
theorem isIso_toHomotopyFiberProduct : IsIso (toHomotopyFiberProduct f g) := by
  have := kanComplex_nerve Z
  suffices ∀ l, IsIso ((toHomotopyFiberProduct f g).app l) from NatIso.isIso_of_isIso_app _
  intro l
  refine (isIso_iff_bijective _).2 ⟨fun (s t : ComposableArrows _ l.unop.len) h ↦ ?_, fun u ↦ ?_⟩
  · let build : CategoricalPullback.CatCommSqOver f g (Fin (l.unop.len + 1)) → _ := fun S ↦
      (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f g _).obj S
    let over : ComposableArrows (CategoricalPullback f g) l.unop.len →
        CategoricalPullback.CatCommSqOver f g (Fin (l.unop.len + 1)) := fun r ↦
      ⟨r ⋙ CategoricalPullback.π₁ f g, r ⋙ CategoricalPullback.π₂ f g,
        Functor.isoWhiskerLeft r (CatCommSq.iso (CategoricalPullback.π₁ f g)
          (CategoricalPullback.π₂ f g) f g)⟩
    suffices over s = over t from congrArg build this
    have h₁ : (over s).fst = (over t).fst := congrArg HomotopyFiberProductSimplex.fst h
    have h₂ : (over s).snd = (over t).snd := congrArg HomotopyFiberProductSimplex.snd h
    have h₃ : path (over s).iso.hom = path (over t).iso.hom :=
      congrArg HomotopyFiberProductSimplex.path h
    revert h₁ h₂ h₃
    generalize over s = S
    generalize over t = T
    obtain ⟨a, b, c⟩ := S
    obtain ⟨a', b', c'⟩ := T
    intro h₁ h₂ h₃
    subst h₁ h₂
    exact congrArg (CategoricalPullback.CatCommSqOver.mk a b) (Iso.ext (path_injective h₃))
  · obtain ⟨τ, hτ⟩ := exists_path_eq (Z := Z) u.path u.path_zero u.path_one
    have hi : IsIso τ := (NatTrans.isIso_iff_isIso_app τ).2 fun _ ↦ IsGroupoid.all_isIso _
    refine ⟨(CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f g _).obj
      ⟨u.fst, u.snd, @asIso _ _ _ _ τ hi⟩, ?_⟩
    refine HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · rfl
    · rfl
    · exact hτ

theorem path_eqToHom {l : ℕ} {F G : ComposableArrows Z l} (h : F = G) :
    path (eqToHom h) = fst _ _ ≫ SSet.yonedaEquiv.symm F := by
  subst h
  have hc : cylinder (𝟙 F) = Monotone.functor (f := fun x : ULift.{w} (Fin (l + 1) × Fin (1 + 1)) ↦
      x.down.1) (fun x y (h : x ≤ y) ↦ (show x.down ≤ y.down from h).1) ⋙ F := by
    refine CategoryTheory.Functor.ext ?_ ?_
    · rintro ⟨⟨i, c⟩⟩
      obtain rfl | rfl := eq_zero_or_one c
      · rfl
      · rfl
    · rintro ⟨⟨i, c⟩⟩ ⟨⟨j, c'⟩⟩ h
      have hc : c ≤ c' := (show (i, c) ≤ (j, c') from (leOfHom h : ULift.up.{w}
          (i, c) ≤ ULift.up.{w} (j, c'))).2
      obtain rfl | rfl := eq_zero_or_one c
      all_goals obtain rfl | rfl := eq_zero_or_one c'
      all_goals first
        | exact absurd hc (by decide)
        | (refine Eq.trans ?_
            ((Category.id_comp (F.map _ ≫ 𝟙 _)).trans (Category.comp_id (F.map _))).symm
           exact Category.comp_id (F.map _))
  rw [eqToHom_refl, path, hc]
  rfl

end GroupoidNerve

/-- A square of functors over a groupoid which is an equivalence onto the categorical pullback
gives a homotopy pullback square of nerves. -/
theorem isHomotopyPullback_nerveMap {W X Y Z : Type w} [Category.{w} W] [Category.{w} X]
    [Category.{w} Y] [Category.{w} Z] [IsGroupoid Z] {p : W ⥤ X} {q : W ⥤ Y} {f : X ⥤ Z}
    {g : Y ⥤ Z} {w : p ⋙ f = q ⋙ g} (hsq : IsCategoricalPullback p q f g w) :
    haveI := kanComplex_nerve Z
    IsHomotopyPullback (f := nerveMap f) (g := nerveMap g) (nerveMap p) (nerveMap q)
      (congrArg nerveMap w) := by
  have := kanComplex_nerve Z
  let K : W ⥤ CategoricalPullback f g :=
    (CategoricalPullback.CatCommSqOver.toFunctorToCategoricalPullback f g W).obj
      ⟨p, q, eqToIso w⟩
  have app : ∀ a, ((eqToIso w).app a).hom = eqToHom (Functor.congr_obj w a) := fun a ↦
    eqToHom_app w a
  have : K.Faithful := ⟨fun {a b u v} h ↦ hsq.hom_ext u v (congrArg CategoricalPullback.Hom.fst h)
    (congrArg CategoricalPullback.Hom.snd h)⟩
  have : K.Full := ⟨fun {a b} h ↦ by
    obtain ⟨c, hc, hc'⟩ := hsq.exists_hom a b h.fst h.snd (by
      rw [← app, ← app]; exact h.w)
    exact ⟨c, CategoricalPullback.hom_ext hc hc'⟩⟩
  have : K.EssSurj := ⟨fun t ↦ by
    obtain ⟨a, ex, ey, h⟩ := hsq.exists_obj t.fst t.snd t.iso
    exact ⟨a, ⟨CategoricalPullback.mkIso ex ey (by rw [← app] at h; exact h)⟩⟩⟩
  have : K.IsEquivalence := {}
  have key : nerveMap K ≫ GroupoidNerve.toHomotopyFiberProduct f g =
      homotopyFiberProduct.lift (nerveMap p) (nerveMap q) (congrArg nerveMap w) := by
    refine SSet.hom_ext fun l ↦ ConcreteCategory.hom_ext _ _ fun
      (s : ComposableArrows W l.unop.len) ↦ HomotopyFiberProductSimplex.ext ?_ ?_ ?_
    · rfl
    · rfl
    · have h : (s ⋙ p) ⋙ f = (s ⋙ q) ⋙ g := congrArg (s ⋙ ·) w
      refine Eq.trans (congrArg GroupoidNerve.path ?_) (GroupoidNerve.path_eqToHom h)
      exact NatTrans.ext (funext fun j ↦ (eqToHom_app w _).trans (eqToHom_app h j).symm)
  have := GroupoidNerve.isIso_toHomotopyFiberProduct f g
  have := (isWeakEquivalence_nerveMap K).comp
    (IsWeakEquivalence.of_isIso (GroupoidNerve.toHomotopyFiberProduct f g))
  rw [key] at this
  exact this

end BraidedDualizability.BrTensModel.Universe
