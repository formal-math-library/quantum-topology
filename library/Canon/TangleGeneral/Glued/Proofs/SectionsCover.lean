import Canon.TangleGeneral.Glued.Proofs.Twisted.Sections

/-!
# Sections over a covered base

A section over a base covered by maps of simplicial sets is determined by its restrictions, and
families over the members of the cover with the same values on the simplices they share glue to a
section.

## Main results

* `TangleGeneral.Glued.sectionSpaceRestrict_comp`: restriction along a composite.
* `TangleGeneral.Glued.sectionSpace_hom_ext`: sections are determined by restrictions to a cover.
* `TangleGeneral.Glued.exists_sectionSpace_of_compatible`: compatible families glue.
* `TangleGeneral.Glued.isWeakEquivalence_of_cover`: sections of a fibration are the compatible
  families over a cover of an acyclic subobject of the base.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial Opposite
  Limits HomotopicalAlgebra
open SSet.modelCategoryQuillen

noncomputable section

namespace TangleGeneral.Glued

variable {W W' W'' S S' T Z : SSet.{0}} {π : W ⟶ T} {π' : W' ⟶ S} {b : W' ⟶ W} {a : S ⟶ T}

/-- The values of a restricted family are the restricted values. -/
theorem uncurry_comp_sectionSpaceRestrict (sq : IsPullback π' b a π) (v : Z ⟶ sectionSpace π) :
    uncurry ((v ≫ sectionSpaceRestrict sq) ≫ sectionSpaceι π' ≫ (ihom S).map b) =
      a ▷ Z ≫ uncurry (v ≫ sectionSpaceι π) := by
  rw [Category.assoc, sectionSpaceRestrict_ι, ← Category.assoc, uncurry_pre_app]

/-- The values of a family over the base lie over the map of bases. -/
theorem uncurry_comp_sectionSpaceι_map (sq : IsPullback π' b a π) (u : Z ⟶ sectionSpace π') :
    uncurry (u ≫ sectionSpaceι π' ≫ (ihom S).map b) ≫ π = fst S Z ≫ a := by
  rw [← uncurry_natural_right, Category.assoc, Category.assoc, ← Functor.map_comp, ← sq.w,
    Functor.map_comp, ← Category.assoc (sectionSpaceι π'), sectionSpaceι_map, ← Category.assoc,
    uncurry_natural_right, SSet.comp_const, ← toUnit_idPoint, uncurry_natural_left, idPoint,
    uncurry_curry, whiskerLeft_fst]

/-- Families followed by a composite have the composite values. -/
theorem uncurry_comp_map {A Y W₁ W₂ W₃ B : SSet.{0}} (u : A ⟶ Y) (x : Y ⟶ (ihom B).obj W₁)
    (f : W₁ ⟶ W₂) (g : W₂ ⟶ W₃) :
    uncurry (u ≫ x ≫ (ihom B).map (f ≫ g)) = uncurry (u ≫ x ≫ (ihom B).map f) ≫ g := by
  rw [Functor.map_comp, ← Category.assoc x, ← Category.assoc u, uncurry_natural_right]

/-- Restriction along a composite is the composite of restrictions. -/
theorem sectionSpaceRestrict_comp {π'' : W'' ⟶ S'} {b' : W'' ⟶ W'} {a' : S' ⟶ S}
    {b'' : W'' ⟶ W} {a'' : S' ⟶ T} (sq : IsPullback π' b a π) (sq' : IsPullback π'' b' a' π')
    (sq'' : IsPullback π'' b'' a'' π) (ha : a' ≫ a = a'') (hb : b' ≫ b = b'') :
    sectionSpaceRestrict sq ≫ sectionSpaceRestrict sq' = sectionSpaceRestrict sq'' := by
  subst ha hb
  have := mono_sectionSpaceι_map sq''
  refine (cancel_mono (sectionSpaceι π'' ≫ (ihom S').map (b' ≫ b))).1 ?_
  rw [sectionSpaceRestrict_ι, Category.assoc, Functor.map_comp, sectionSpaceRestrict_ι_assoc,
    ← NatTrans.naturality, sectionSpaceRestrict_ι_assoc, MonoidalClosed.pre_map]
  rfl

variable {I : Type} {B : I → SSet.{0}} {P : I → SSet.{0}} {ρ : ∀ i, P i ⟶ B i}
  {β : ∀ i, P i ⟶ W} {α : ∀ i, B i ⟶ T} (sq : ∀ i, IsPullback (ρ i) (β i) (α i) π)
  (surj : ∀ L (t : T.obj L), ∃ i s, (α i).app L s = t)

include surj

/-- Sections over a covered base are determined by their restrictions. -/
theorem sectionSpace_hom_ext {u v : Z ⟶ sectionSpace π}
    (h : ∀ i, u ≫ sectionSpaceRestrict (sq i) = v ≫ sectionSpaceRestrict (sq i)) : u = v := by
  refine pullback.hom_ext (uncurry_injective (SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _
    fun p ↦ ?_)) (Subsingleton.elim _ _)
  obtain ⟨t, z⟩ := p
  obtain ⟨i, s, rfl⟩ := surj L t
  have e := congrArg (fun w ↦ uncurry (w ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i))) (h i)
  simp only [uncurry_comp_sectionSpaceRestrict] at e
  exact ConcreteCategory.congr_hom (NatTrans.congr_app e L) (show (B i ⊗ Z).obj L from (s, z))

/-- Families with the same values on the simplices they share glue to a section. -/
theorem exists_sectionSpace_of_compatible (u : ∀ i, Z ⟶ sectionSpace (ρ i))
    (compat : ∀ i j L (s : (B i).obj L) (s' : (B j).obj L) (z : Z.obj L),
      (α i).app L s = (α j).app L s' →
        (uncurry (u i ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i))).app L
            (show (B i ⊗ Z).obj L from (s, z)) =
          (uncurry (u j ≫ sectionSpaceι (ρ j) ≫ (ihom (B j)).map (β j))).app L
            (show (B j ⊗ Z).obj L from (s', z))) :
    ∃ v : Z ⟶ sectionSpace π, ∀ i, v ≫ sectionSpaceRestrict (sq i) = u i := by
  choose idx lift' hlift using surj
  let w : ∀ i, B i ⊗ Z ⟶ W := fun i ↦ uncurry (u i ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i))
  let w' : T ⊗ Z ⟶ W :=
    { app := fun L ↦ ↾fun p ↦ (w (idx L p.1)).app L
        (show (B (idx L p.1) ⊗ Z).obj L from (lift' L p.1, p.2))
      naturality := fun L L' θ ↦ by
        refine ConcreteCategory.hom_ext _ _ fun p ↦ ?_
        refine Eq.trans ?_ (NatTrans.naturality_apply (w (idx L p.1)) θ
          (show (B (idx L p.1) ⊗ Z).obj L from (lift' L p.1, p.2)))
        refine compat _ _ L' _ _ _ ((hlift L' _).trans ?_)
        exact ((NatTrans.naturality_apply (α (idx L p.1)) θ (lift' L p.1)).trans
          (congrArg (T.map θ) (hlift L p.1))).symm }
  have hw : w' ≫ π = fst T Z := SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
    (ConcreteCategory.congr_hom (NatTrans.congr_app
      (uncurry_comp_sectionSpaceι_map (sq (idx L p.1)) (u (idx L p.1))) L)
        (show (B (idx L p.1) ⊗ Z).obj L from (lift' L p.1, p.2))).trans (hlift L p.1)
  refine ⟨pullback.lift (curry w') (toUnit _) ?_, fun i ↦ ?_⟩
  · refine uncurry_injective ?_
    rw [uncurry_natural_right, uncurry_curry, hw, uncurry_natural_left, idPoint, uncurry_curry,
      whiskerLeft_fst]
  · have := mono_sectionSpaceι_map (sq i)
    refine (cancel_mono (sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i))).1 (uncurry_injective ?_)
    rw [uncurry_comp_sectionSpaceRestrict, pullback.lift_fst, uncurry_curry]
    exact SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun p ↦
      compat _ i L _ p.1 p.2 (hlift L _)

omit surj

/-- **Sections over a covered acyclic subobject.** Let the simplices of a subobject `K` of the
base, whose inclusion is a weak equivalence, lie in the members of a cover. If the families over
the members with the same values on the simplices they share are represented by `P`, then
sections of a Kan fibration map to `P` by a weak equivalence. -/
theorem isWeakEquivalence_of_cover [SSet.KanComplex T] [Fibration π] {K : SSet.{0}} (k : K ⟶ T)
    [Mono k] (hk : Canon.IsWeakEquivalence k) (a : ∀ i, B i ⟶ K) (ha : ∀ i, a i ≫ k = α i)
    (hmem : ∀ L (t : K.obj L), ∃ i s, (α i).app L s = k.app L t)
    {Q : SSet.{0}} (g : sectionSpace π ⟶ Q) (q : ∀ i, Q ⟶ sectionSpace (ρ i))
    (hg : ∀ i, g ≫ q i = sectionSpaceRestrict (sq i))
    (hq : ∀ i j L (s : (B i).obj L) (s' : (B j).obj L) (z : Q.obj L),
      (α i).app L s = (α j).app L s' →
        (uncurry (q i ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i))).app L
            (show (B i ⊗ Q).obj L from (s, z)) =
          (uncurry (q j ≫ sectionSpaceι (ρ j) ≫ (ihom (B j)).map (β j))).app L
            (show (B j ⊗ Q).obj L from (s', z)))
    (hlim : ∀ {A : SSet.{0}} (u : ∀ i, A ⟶ sectionSpace (ρ i)),
      (∀ i j L (s : (B i).obj L) (s' : (B j).obj L) (z : A.obj L),
        (α i).app L s = (α j).app L s' →
          (uncurry (u i ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i))).app L
              (show (B i ⊗ A).obj L from (s, z)) =
            (uncurry (u j ≫ sectionSpaceι (ρ j) ≫ (ihom (B j)).map (β j))).app L
              (show (B j ⊗ A).obj L from (s', z))) →
        ∃! w : A ⟶ Q, ∀ i, w ≫ q i = u i) :
    HigherCat.IsWeakEquivalence g := by
  have sqk : IsPullback (pullback.snd π k) (pullback.fst π k) k π :=
    (IsPullback.of_hasPullback π k).flip
  let b : ∀ i, P i ⟶ pullback π k := fun i ↦
    pullback.lift (β i) (ρ i ≫ a i) (by rw [Category.assoc, ha, (sq i).w])
  have hb : ∀ i, b i ≫ pullback.fst π k = β i := fun i ↦ pullback.lift_fst _ _ _
  have sqa : ∀ i, IsPullback (ρ i) (b i) (a i) (pullback.snd π k) := fun i ↦ by
    refine (IsPullback.of_right ?_ (pullback.lift_snd _ _ _) sqk.flip).flip
    rw [hb, ha]
    exact (sq i).flip
  have hR : ∀ i, sectionSpaceRestrict sqk ≫ sectionSpaceRestrict (sqa i) =
      sectionSpaceRestrict (sq i) := fun i ↦
    sectionSpaceRestrict_comp sqk (sqa i) (sq i) (ha i) (hb i)
  have hval : ∀ {A : SSet.{0}} i (u : A ⟶ sectionSpace (ρ i)),
      uncurry (u ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (β i)) =
        uncurry (u ≫ sectionSpaceι (ρ i) ≫ (ihom (B i)).map (b i)) ≫ pullback.fst π k :=
    fun i u ↦ by rw [← uncurry_comp_map, hb]
  have hinj : ∀ L, Function.Injective ((pullback.fst π k).app L) := fun L ↦
    (mono_iff_injective _).1 inferInstance
  have surj : ∀ L (t : K.obj L), ∃ i s, (a i).app L s = t := fun L t ↦ by
    obtain ⟨i, s, hs⟩ := hmem L t
    exact ⟨i, s, (mono_iff_injective (k.app L)).1 inferInstance
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (ha i) L) s).trans hs)⟩
  obtain ⟨v, hv⟩ := exists_sectionSpace_of_compatible sqa surj q fun i j L s s' z hs ↦ by
    have hs' : (α i).app L s = (α j).app L s' :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app (ha i) L) s).symm.trans
        ((congrArg (k.app L) hs).trans
          (ConcreteCategory.congr_hom (NatTrans.congr_app (ha j) L) s'))
    have e := hq i j L s s' z hs'
    rw [hval, hval] at e
    exact hinj L e
  obtain ⟨w, hw, -⟩ := hlim (fun i ↦ sectionSpaceRestrict (sqa i)) fun i j L s s' z hs ↦ by
    have hs' : (a i).app L s = (a j).app L s' := (mono_iff_injective (k.app L)).1 inferInstance
      ((ConcreteCategory.congr_hom (NatTrans.congr_app (ha i) L) s).trans
        (hs.trans (ConcreteCategory.congr_hom (NatTrans.congr_app (ha j) L) s').symm))
    rw [hval, hval]
    refine congrArg ((pullback.fst π k).app L) ?_
    rw [← Category.id_comp (sectionSpaceRestrict (sqa i)),
      ← Category.id_comp (sectionSpaceRestrict (sqa j)), uncurry_comp_sectionSpaceRestrict,
      uncurry_comp_sectionSpaceRestrict]
    exact congrArg (fun t ↦ (uncurry (𝟙 _ ≫ sectionSpaceι (pullback.snd π k))).app L
      (show (K ⊗ sectionSpace (pullback.snd π k)).obj L from (t, z))) hs'
  have hvw : v ≫ w = 𝟙 Q :=
    (hlim q hq).unique (fun i ↦ by rw [Category.assoc, hw, hv]) fun i ↦ Category.id_comp _
  have : IsIso w := ⟨v, sectionSpace_hom_ext sqa surj fun i ↦ by
    rw [Category.assoc, hv, hw, Category.id_comp], hvw⟩
  have e : g ≫ v = sectionSpaceRestrict sqk := sectionSpace_hom_ext sqa surj fun i ↦ by
    rw [Category.assoc, hv, hg, hR]
  rw [← Category.comp_id g, ← hvw, ← Category.assoc, e]
  exact ((HigherCat.Bridge.isWeakEquivalence_iff _).1
    (isWeakEquivalence_sectionSpaceRestrict sqk hk)).comp (HigherCat.isWeakEquivalence_of_isIso w)

end TangleGeneral.Glued
