import Canon.HigherCat.HoCat.Witnesses.IsoEquivalent
import Canon.HigherCat.InvertibleObj
import Canon.HigherCat.NFold.Witnesses.CompleteObjects
import Canon.Lemmas.HigherCat.CompositeEquivalence
import Canon.Lemmas.HigherCat.KanEdge

/-!
# Equivalences, units and products in complete fold Segal spaces

In a complete fold Segal space composites of arrows are unique up to equivalence and depend only on
the classes of the arrows. In a symmetric monoidal space with complete values the unit object and
the product of two objects are unique up to equivalence.
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace TensorCat
open TensorCat.TCPresentation (IsInvertibleArrow)

namespace BraidedDualizability.Invertible

/-- Two vertices of a product of Kan complexes lie in one path component as soon as their
components do. -/
theorem π₀_mk_pi_eq {ι : Type} (F : ι → SSet.{u}) [Limits.HasProduct F]
    [∀ β, SSet.KanComplex (F β)] {q q' : (∏ᶜ F) _⦋0⦌}
    (h : ∀ β, SSet.π₀.mk ((Limits.Pi.π F β).app (op ⦋0⦌) q) =
      SSet.π₀.mk ((Limits.Pi.π F β).app (op ⦋0⦌) q')) :
    SSet.π₀.mk q = SSet.π₀.mk q' := by
  have key : ∀ β, ∃ e : Δ[1] ⟶ F β,
      SSet.stdSimplex.δ 1 ≫ e = SSet.const ((Limits.Pi.π F β).app (op ⦋0⦌) q) ∧
        SSet.stdSimplex.δ 0 ≫ e = SSet.const ((Limits.Pi.π F β).app (op ⦋0⦌) q') := by
    intro β
    obtain ⟨e⟩ := nonempty_edge_of_π₀_mk_eq (F β) (h β)
    refine ⟨SSet.yonedaEquiv.symm e.edge, ?_, ?_⟩
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.src_eq, SSet.yonedaEquiv_symm_zero]
    · rw [SSet.stdSimplex.δ_comp_yonedaEquiv_symm, e.tgt_eq, SSet.yonedaEquiv_symm_zero]
  choose e h₁ h₀ using key
  have H₁ : SSet.stdSimplex.δ 1 ≫ Limits.Pi.lift e = SSet.const q := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Limits.Pi.lift_π, h₁, SSet.const_comp]
  have H₀ : SSet.stdSimplex.δ 0 ≫ Limits.Pi.lift e = SSet.const q' := by
    refine Limits.Pi.hom_ext _ _ fun β => ?_
    rw [Category.assoc, Limits.Pi.lift_π, h₀, SSet.const_comp]
  refine SSet.π₀.sound (SSet.Edge.mk (SSet.yonedaEquiv (Limits.Pi.lift e)) ?_ ?_)
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, H₁, SSet.yonedaEquiv_const]
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, H₀, SSet.yonedaEquiv_const]

variable {n : ℕ}

section Arrows

variable {X : NUpleSimplicialSpace.{u} (n + 1)} (h : IsCompleteNFoldSegal X) {x y z : X.Obj}

/-- An invertible arrow makes its source and target equivalent. -/
theorem isEquivalentObj_of_isInvertibleArrow {f : (X.homSpace x y).Obj}
    (hf : IsInvertibleArrow X f) : IsEquivalentObj X x y :=
  let ⟨_, h₁, h₂⟩ := hf
  HigherCat.isEquivalentObj_of_isCompositeArrow X h₁ h₂ rfl rfl

include h

/-- Composites of the same two arrows are equivalent. -/
theorem isEquivalentObj_of_composites {a : (X.homSpace x y).Obj} {b : (X.homSpace y z).Obj}
    {c c' : (X.homSpace x z).Obj} (hc : IsCompositeArrow X a b c)
    (hc' : IsCompositeArrow X a b c') : IsEquivalentObj (X.homSpace x z) c c' := by
  have hxy := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y)
  have hyz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z)
  have hxz := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z)
  obtain ⟨t, h₁, h₂, h₃⟩ := hc
  obtain ⟨t', h₁', h₂', h₃'⟩ := hc'
  have k₁ : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c) :=
    ⟨t, (hxy _ _).1 h₁, (hyz _ _).1 h₂, (hxz _ _).1 h₃⟩
  have k₂ : IsComposite X.zeroSlice (x := X.objZero x) (y := X.objZero y) (z := X.objZero z)
      (SSet.π₀.mk a) (SSet.π₀.mk b) (SSet.π₀.mk c') :=
    ⟨t', (hxy _ _).1 h₁', (hyz _ _).1 h₂', (hxz _ _).1 h₃'⟩
  exact (hxz c c').2 ((existsUnique_isComposite_of_isSegalSpace X.zeroSlice
    (isCompleteSegalSpace_zeroSlice h).1 _ _).unique k₁ k₂)

/-- Composites depend only on the classes of the arrows. -/
theorem isCompositeArrow_congr {a a' : (X.homSpace x y).Obj} {b b' : (X.homSpace y z).Obj}
    {c c' : (X.homSpace x z).Obj} (hc : IsCompositeArrow X a b c)
    (ha : IsEquivalentObj (X.homSpace x y) a a') (hb : IsEquivalentObj (X.homSpace y z) b b')
    (hc' : IsEquivalentObj (X.homSpace x z) c c') : IsCompositeArrow X a' b' c' :=
  let ⟨t, h₁, h₂, h₃⟩ := hc
  ⟨t, isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x y) h₁ ha,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h y z) h₂ hb,
    isEquivalentObj_trans_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h x z) h₃ hc'⟩

/-- Equivalent objects are joined by arrows that compose to identities in both orders. -/
theorem exists_inverse_arrows (hxy : IsEquivalentObj X x y) :
    ∃ (a : (X.homSpace x y).Obj) (b : (X.homSpace y x).Obj),
      IsCompositeArrow X a b (X.idHom x) ∧ IsCompositeArrow X b a (X.idHom y) := by
  have key : ∀ (p q : X.Obj) (a b : (X.homSpace p q).Obj),
      Quot.mk (IsEquivalentObj (X.homSpace p q)) a = Quot.mk _ b →
        IsEquivalentObj (X.homSpace p q) a b := fun p q a b hab => by
    have e := isEquivalentObj_iff_of_isCompleteNFoldSegal (isCompleteNFoldSegal_homSpace h p q)
    exact (e a b).2
      (congrArg (Quot.lift (fun c => SSet.π₀.mk c) fun c c' hc => (e c c').1 hc) hab)
  obtain ⟨u, v, ⟨t, h₁, h₂, h₃⟩, ⟨t', h₁', h₂', h₃'⟩⟩ := hxy
  exact ⟨objMap (X.compFirst x y x) t, objMap (X.compSecond x y x) t,
    ⟨t, .refl _ _, .refl _ _, key _ _ _ _ h₃⟩,
    ⟨t', key _ _ _ _ (h₁'.trans h₂.symm), key _ _ _ _ (h₂'.trans h₁.symm), key _ _ _ _ h₃'⟩⟩

end Arrows

section Monoidal

variable {A : SegalGamma ⥤ NUpleSimplicialSpace.{u} n} (hA : IsSymmetricMonoidal A)
  (hc : IsCompleteNFoldSegal (A.obj (1 : ℕ)))

include hA hc

/-- The images of two objects of `A⟨0⟩` in `A⟨1⟩` are equivalent. -/
theorem isEquivalentObj_objMap_unit (e e' : (A.obj (0 : ℕ)).Obj) :
    IsEquivalentObj (A.obj (1 : ℕ)) (objMap (A.map unitMorphism) e)
      (objMap (A.map unitMorphism) e') := by
  have hb := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 0 (op (zeroIndex n)))).1
  have hs : Subsingleton (SSet.π₀ (∏ᶜ fun _ : Fin 0 =>
      (A.obj (1 : ℕ)).obj (op (zeroIndex n)))) := by
    refine ⟨fun a b => ?_⟩
    obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
    obtain ⟨v', rfl⟩ := SSet.π₀.mk_surjective b
    have h : SSet.yonedaEquiv.symm v = SSet.yonedaEquiv.symm v' :=
      Limits.Pi.hom_ext _ _ fun β => β.elim0
    rw [SSet.yonedaEquiv.symm.injective h]
  exact (isEquivalentObj_iff_of_isCompleteNFoldSegal hc _ _).2
    (congrArg (SSet.mapπ₀ ((A.map unitMorphism).app (op (zeroIndex n))))
      (hb (Subsingleton.elim (SSet.mapπ₀ _ (SSet.π₀.mk e)) (SSet.mapπ₀ _ (SSet.π₀.mk e')))))

/-- An object is a unit object as soon as it is equivalent to one image of `A⟨0⟩`. -/
theorem isEquivalentObj_unit_iff {v : (A.obj (1 : ℕ)).Obj} (hv : IsUnitObj A v)
    (e : (A.obj (0 : ℕ)).Obj) (x : (A.obj (1 : ℕ)).Obj) :
    IsEquivalentObj (A.obj (1 : ℕ)) x (objMap (A.map unitMorphism) e) ↔
      IsEquivalentObj (A.obj (1 : ℕ)) x v := by
  obtain ⟨-, e', he⟩ := hv
  rw [show SegalGamma.unitHom (1 : ℕ) = unitMorphism from SegalGamma.hom_zero_ext _ _] at he
  have h := isEquivalentObj_trans_of_isCompleteNFoldSegal hc
    (isEquivalentObj_objMap_unit hA hc e e') he
  exact ⟨fun hx => isEquivalentObj_trans_of_isCompleteNFoldSegal hc hx h,
    fun hx => isEquivalentObj_trans_of_isCompleteNFoldSegal hc hx h.symm⟩

/-- Two monoidal products of the same objects are equivalent. -/
theorem isEquivalentObj_of_tensor {x y z z' : (A.obj (1 : ℕ)).Obj} (hz : IsTensorObj A x y z)
    (hz' : IsTensorObj A x y z') : IsEquivalentObj (A.obj (1 : ℕ)) z z' := by
  obtain ⟨p, hx, hy, hp⟩ := hz
  obtain ⟨p', hx', hy', hp'⟩ := hz'
  have iff := isEquivalentObj_iff_of_isCompleteNFoldSegal hc
  let F : Fin 2 → SSet.{u} := fun _ => (A.obj (1 : ℕ)).obj (op (zeroIndex n))
  have hF : ∀ β, SSet.KanComplex (F β) := fun _ => hc.2.1 (zeroIndex n)
  have hb := (IsWeakEquivalence.bijective_mapπ₀ (hA.2 2 (op (zeroIndex n)))).1
  have hpp : SSet.π₀.mk p = SSet.π₀.mk p' := by
    apply hb
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    refine @π₀_mk_pi_eq _ F _ hF _ _ fun β => ?_
    have e : ∀ r : (A.obj (2 : ℕ)).Obj,
        (Limits.Pi.π F β).app (op ⦋0⦌)
          ((Limits.Pi.lift fun β : Fin 2 =>
            (A.map (SegalGamma.segalMorphism 2 β)).app (op (zeroIndex n))).app (op ⦋0⦌) r) =
          objMap (A.map (SegalGamma.segalMorphism 2 β)) r := fun r =>
      congrArg (fun φ => φ.app (op ⦋0⦌) r) (Limits.Pi.lift_π (f := F)
        (fun β : Fin 2 => (A.map (SegalGamma.segalMorphism 2 β)).app (op (zeroIndex n))) β)
    rw [e, e]
    fin_cases β
    · exact ((iff _ _).1 hx).trans ((iff _ _).1 hx').symm
    · exact ((iff _ _).1 hy).trans ((iff _ _).1 hy').symm
  exact (iff _ _).2 (((iff _ _).1 hp).symm.trans
    ((congrArg (SSet.mapπ₀ ((A.map foldMorphism).app (op (zeroIndex n)))) hpp).trans
      ((iff _ _).1 hp')))

end Monoidal

end BraidedDualizability.Invertible
