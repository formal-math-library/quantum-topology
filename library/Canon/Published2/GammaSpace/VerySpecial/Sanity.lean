/-
Tests for very special Γ-spaces.
-/
import Canon.HigherCat.SpecialGamma.Sanity
import Canon.HigherCat.WeakEquivalence.Sanity
import Canon.Lemmas.Links2.GrouplikeGamma.Replacement
import Canon.Published2.GammaSpace.VerySpecial

/-!
# Tests for very special Γ-spaces

* The component of `X⟨1⟩` that the fold map gives for a component of `X⟨2⟩` is the sum of the two
  components that the Segal morphisms give.
* The Γ-space of a commutative monoid is very special exactly when the monoid is a group; so the
  Γ-space of the integers is very special and that of the natural numbers is not.
* A constant Γ-space on a set of several elements is not very special, since it is not special.
* A levelwise weak equivalence preserves and reflects very special Γ-spaces.  So they are the very
  special functors of `Published2.GrouplikeGamma`, without directions of morphisms.
-/

namespace Published2.GammaSpace.VerySpecialSanity

universe u

open CategoryTheory HigherCat CobordismGeneral Opposite MonoidalCategory CartesianMonoidalCategory

/-- **The sum of components.** -/
theorem mapπ₀_fold {X : SegalGamma ⥤ SSet.{u}} (hX : IsSpecialGamma X)
    (c : SSet.π₀ (X.obj (2 : ℕ))) : letI := componentMonoid hX
    SSet.mapπ₀ (X.map SegalGamma.fold) c =
      SSet.mapπ₀ (X.map (SegalGamma.segalMorphism 2 0)) c +
        SSet.mapπ₀ (X.map (SegalGamma.segalMorphism 2 1)) c :=
  GammaSetMonoid.map_fold (bijective_components hX) c

/-- **The components of the Γ-space of a commutative monoid** are its elements, with their sum. -/
theorem exists_equiv_gammaSet (M : Type u) [AddCommMonoid M]
    (hX : IsSpecialGamma (gammaSet.obj (AddCommMonCat.of M) ⋙ discrete)) :
    letI := componentMonoid hX
    Nonempty (SSet.π₀ ((gammaSet.obj (AddCommMonCat.of M) ⋙ discrete).obj (1 : ℕ)) ≃+ M) := by
  let := componentMonoid hX
  let e : SSet.π₀ (discrete.obj (Fin 1 → M)) ≃ M :=
    (π₀DiscreteEquiv (Fin 1 → M)).trans (Equiv.funUnique (Fin 1) M)
  refine ⟨⟨e, fun a b => ?_⟩⟩
  have hf : ∀ (f : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (x : Fin 2 → M),
      e (SSet.mapπ₀ ((gammaSet.obj (AddCommMonCat.of M) ⋙ discrete).map f)
        ((π₀DiscreteEquiv (Fin 2 → M)).symm x)) = gammaPush f.hom.toFun x 0 := fun _ _ => rfl
  have h := mapπ₀_fold hX ((π₀DiscreteEquiv (Fin 2 → M)).symm ![e a, e b])
  have ha := e.injective ((hf (SegalGamma.segalMorphism 2 0) ![e a, e b]).trans (c := e a)
    (by simp [gammaPush, SegalGamma.segalMorphism]))
  have hb := e.injective ((hf (SegalGamma.segalMorphism 2 1) ![e a, e b]).trans (c := e b)
    (by simp [gammaPush, SegalGamma.segalMorphism]))
  exact (congrArg e (h.trans (congrArg₂ (· + ·) ha hb))).symm.trans
    ((hf _ _).trans (by simp [gammaPush, SegalGamma.fold]))

/-- **The Γ-space of a commutative monoid** is very special exactly when the monoid is a group. -/
theorem isVerySpecial_gammaSet_iff (M : Type u) [AddCommMonoid M] :
    IsVerySpecial (gammaSet.obj (AddCommMonCat.of M) ⋙ discrete) ↔ ∀ a : M, ∃ b, a + b = 0 := by
  have hX := isSpecialGamma_gammaSet M
  let := componentMonoid hX
  obtain ⟨e⟩ := exists_equiv_gammaSet M hX
  simp only [← isAddUnit_iff_exists_neg]
  exact ⟨fun ⟨_, h⟩ a => e.apply_symm_apply a ▸ (h (e.symm a)).map e, fun h =>
    ⟨hX, fun a => e.symm_apply_apply a ▸ (h (e a)).map e.symm⟩⟩

/-- **The constant Γ-space on a set of two elements** is not very special: it is not special. -/
theorem not_isVerySpecial_const_bool :
    ¬ IsVerySpecial ((Functor.const SegalGamma).obj (discrete.obj Bool)) := fun ⟨hX, _⟩ => by
  obtain ⟨u⟩ := (isWeakEquivalence_toUnit_discrete_iff Bool).1 hX.2
  exact Bool.false_ne_true ((u.uniq false).trans (u.uniq true).symm)

variable {X Y : SegalGamma ⥤ SSet.{u}}

/-- A levelwise weak equivalence preserves and reflects special Γ-spaces. -/
theorem isSpecialGamma_iff_of_levelwise (f : X ⟶ Y) (hf : ∀ m, IsWeakEquivalence (f.app m)) :
    IsSpecialGamma X ↔ IsSpecialGamma Y := by
  refine and_congr (forall₂_congr fun k l => ?_) (isWeakEquivalence_toUnit_iff (hf (0 : ℕ)))
  have e : lift (X.map (SegalGamma.collapseLeft k l)) (X.map (SegalGamma.collapseRight k l)) ≫
      (f.app (k : ℕ) ⊗ₘ f.app (l : ℕ)) = f.app (k + l : ℕ) ≫
        lift (Y.map (SegalGamma.collapseLeft k l)) (Y.map (SegalGamma.collapseRight k l)) := by
    simp only [lift_map, comp_lift, f.naturality]
  have ht := isWeakEquivalence_tensorHom (hf (k : ℕ)) (hf (l : ℕ))
  exact ⟨fun h => .of_comp_left (hf _) (e ▸ h.comp ht),
    fun h => .of_comp_right ht (e ▸ (hf _).comp h)⟩

/-- **A levelwise weak equivalence** preserves and reflects very special Γ-spaces. -/
theorem isVerySpecial_iff_of_levelwise (f : X ⟶ Y) (hf : ∀ m, IsWeakEquivalence (f.app m)) :
    IsVerySpecial X ↔ IsVerySpecial Y := by
  have key (hX : IsSpecialGamma X) (hY : IsSpecialGamma Y) :
      letI := componentMonoid hX; letI := componentMonoid hY
      Nonempty (SSet.π₀ (X.obj (1 : ℕ)) ≃+ SSet.π₀ (Y.obj (1 : ℕ))) := by
    let := componentMonoid hX
    let := componentMonoid hY
    have hn (g : @Quiver.Hom SegalGamma _ (2 : ℕ) (1 : ℕ)) (c : SSet.π₀ (X.obj (2 : ℕ))) :
        SSet.mapπ₀ (f.app (1 : ℕ)) (SSet.mapπ₀ (X.map g) c) =
          SSet.mapπ₀ (Y.map g) (SSet.mapπ₀ (f.app (2 : ℕ)) c) := by
      rw [← SSet.mapπ₀_comp_apply, ← SSet.mapπ₀_comp_apply, f.naturality]
    refine ⟨⟨.ofBijective _ (hf (1 : ℕ)).bijective_mapπ₀, fun a b => ?_⟩⟩
    obtain ⟨c, hc⟩ := (bijective_components hX 2).2 ![a, b]
    obtain rfl : _ = a := congrFun hc 0
    obtain rfl : _ = b := congrFun hc 1
    exact (congrArg _ (mapπ₀_fold hX c).symm).trans ((hn _ c).trans
      ((mapπ₀_fold hY _).trans (congrArg₂ _ (hn _ c).symm (hn _ c).symm)))
  have hXY := isSpecialGamma_iff_of_levelwise f hf
  constructor
  · rintro ⟨hX, h⟩
    have hY := hXY.1 hX
    let := componentMonoid hX
    let := componentMonoid hY
    obtain ⟨e⟩ := key hX hY
    exact ⟨hY, fun a => e.apply_symm_apply a ▸ (h (e.symm a)).map e⟩
  · rintro ⟨hY, h⟩
    have hX := hXY.2 hY
    let := componentMonoid hX
    let := componentMonoid hY
    obtain ⟨e⟩ := key hX hY
    exact ⟨hX, fun a => e.symm_apply_apply a ▸ (h (e a)).map e.symm⟩

/-- **Very special Γ-spaces** are the very special functors of `Published2.GrouplikeGamma`, without
directions of morphisms. -/
theorem isVerySpecial_iff_grouplikeGamma (X : SegalGamma ⥤ SSet.{u}) : IsVerySpecial X ↔
    GrouplikeGamma.IsVerySpecial (X ⋙ Functor.const (Fin 0 → SimplexCategory)ᵒᵖ) := by
  obtain ⟨R, η, hR, hη⟩ := exists_functor_isWeakEquivalence_kanComplex.{u}
  let j : X ⟶ X ⋙ R := { app := fun m => η.app _, naturality := fun _ _ _ => η.naturality _ }
  refine (isVerySpecial_iff_of_levelwise j fun m => hη _).trans (Iff.trans ?_
    (GrouplikeGamma.isVerySpecial_iff_of_levelwise (B := (X ⋙ R) ⋙ Functor.const _)
      (Functor.whiskerRight j _) (fun m _ => hR _) fun m _ => hη _).symm)
  have hS := SpecialGammaSanity.isSpecialGamma_iff_forall_isWeakEquivalence_pi_lift (X ⋙ R)
    fun m => hR _
  have h0 (hY : IsSpecialGamma (X ⋙ R)) (e : SSet.π₀ ((X ⋙ R).obj (0 : ℕ))) :
      letI := componentMonoid hY
      SSet.mapπ₀ ((X ⋙ R).map TensorCat.unitMorphism) e = 0 :=
    congrArg _ ((bijective_components hY 0).1 (funext fun i => i.elim0))
  constructor
  · rintro ⟨hY, h⟩
    refine ⟨⟨fun m i => i.elim0, fun m _ => hS.1 hY m⟩, fun m _ => hR _, fun x => ?_⟩
    let := componentMonoid hY
    obtain ⟨b, hb⟩ := isAddUnit_iff_exists_neg.1 (h (SSet.π₀.mk x))
    obtain ⟨c, hc⟩ := (bijective_components hY 2).2 ![SSet.π₀.mk x, b]
    obtain ⟨d, -⟩ := (bijective_components hY 0).2 Fin.elim0
    obtain ⟨q, rfl⟩ := SSet.π₀.mk_surjective c
    obtain ⟨e, rfl⟩ := SSet.π₀.mk_surjective d
    have key := GammaSetMonoid.map_fold (bijective_components hY) (SSet.π₀.mk q)
    rw [hc] at key
    exact ⟨_, q, e, congrFun hc 0, rfl, key.trans (hb.trans (h0 hY (SSet.π₀.mk e)).symm)⟩
  · intro h
    have hY := hS.2 fun m => h.1.2 m (op (zeroIndex 0))
    refine ⟨hY, fun a => ?_⟩
    let := componentMonoid hY
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨y, q, e, h₁, -, h₂⟩ := h.3 x
    have h₃ : SSet.mapπ₀ ((X ⋙ R).map (SegalGamma.segalMorphism 2 0)) (SSet.π₀.mk q) =
      SSet.π₀.mk x := h₁
    exact isAddUnit_iff_exists_neg.2 ⟨_, (congrArg (· + _) h₃.symm).trans
      ((mapπ₀_fold hY (SSet.π₀.mk q)).symm.trans (h₂.trans (h0 hY (SSet.π₀.mk e))))⟩

end Published2.GammaSpace.VerySpecialSanity
