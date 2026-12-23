import Canon.Lemmas.Links2.GradedExtension.GradedVect
import Canon.Lemmas.TensorCat.SelfInverseTwist
import Canon.Published2.GradedExtension.CocycleTwist
import Canon.TensorCat.CocycleTwist.Sanity

/-!
# Tests for the twist of a graded extension by a 3-cocycle

* On homogeneous objects the associativity isomorphism is multiplied by the value of the cocycle,
  and the unit isomorphisms, the degrees and the identification with `C` are the same.
* The twist by the trivial cocycle is equivalent to the extension.
* The rational vector spaces graded by `ℤ/2` extend those of degree zero. Their twist by the sign
  cocycle, which is `-1` at three generators only, is not tensor equivalent to them.
-/

namespace Published2.GradedExtension.CocycleTwistSanity

open CategoryTheory MonoidalCategory TensorCat groupCohomology

universe w t

section General

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  (E : TensorCat.GradedExtension C G) (ω : G → G → G → kˣ) (hω : IsNormalizedMulCocycle₃ ω)

/-- On objects of degrees `g`, `h`, `l` the associativity isomorphism is multiplied by
`ω g h l`. -/
theorem associator_of_mem : ∀ {k : Type} [Field k] {C : FinTensorCat.{0, 0, 1} k} {G : Type}
    [Group G] (E : TensorCat.GradedExtension C G) (ω : G → G → G → kˣ)
    (hω : IsNormalizedMulCocycle₃ ω) {g h l : G} {x y z : E.total.carrier},
    E.grading.component g x → E.grading.component h y → E.grading.component l z →
      (MonoidalCategory.associator (C := (cocycleTwist E ω hω).total.carrier) x y z).hom =
        (ω g h l : k) • (α_ x y z).hom := by
  classical
  intro k _ C G _ E ω hω g h l x y z hx hy hz
  exact Grading.twistAssociator_hom_of_mem E.grading ω hx hy hz

/-- The unit isomorphisms do not change. -/
theorem unitors (x : E.total.carrier) :
    (MonoidalCategory.leftUnitor (C := (cocycleTwist E ω hω).total.carrier) x).hom = (λ_ x).hom ∧
      (MonoidalCategory.rightUnitor (C := (cocycleTwist E ω hω).total.carrier) x).hom =
        (ρ_ x).hom := by
  classical
  exact Grading.Twist.unitors_ofBase_of_normalized E.grading ω hω.1 hω.2 x

/-- The degrees and the identification with `C` do not change. -/
theorem component_incl (g : G) (x : E.total.carrier) (c : C.carrier) :
    ((cocycleTwist E ω hω).grading.component g x ↔ E.grading.component g x) ∧
      (cocycleTwist E ω hω).incl.obj c = E.incl.obj c :=
  ⟨Iff.rfl, rfl⟩

private theorem associativity_id {D : Type*} [Category D] [MonoidalCategory D] (x y z : D)
    {f : (x ⊗ y) ⊗ z ⟶ x ⊗ y ⊗ z} (h : f = (α_ x y z).hom) :
    𝟙 (x ⊗ y) ▷ z ≫ 𝟙 ((x ⊗ y) ⊗ z) ≫ f =
      (α_ x y z).hom ≫ x ◁ 𝟙 (y ⊗ z) ≫ 𝟙 (x ⊗ y ⊗ z) := by
  subst h
  simp

private theorem left_unitality_id {D : Type*} [Category D] [MonoidalCategory D] (x : D)
    {f : 𝟙_ D ⊗ x ⟶ x} (h : f = (λ_ x).hom) :
    (λ_ x).hom = 𝟙 (𝟙_ D) ▷ x ≫ 𝟙 (𝟙_ D ⊗ x) ≫ f := by
  subst h
  simp

private theorem right_unitality_id {D : Type*} [Category D] [MonoidalCategory D] (x : D)
    {f : x ⊗ 𝟙_ D ⟶ x} (h : f = (ρ_ x).hom) :
    (ρ_ x).hom = x ◁ 𝟙 (𝟙_ D) ≫ 𝟙 (x ⊗ 𝟙_ D) ≫ f := by
  subst h
  simp

/-- The twist by the trivial cocycle is equivalent to the extension. -/
theorem isEquivalent_one (h1 : IsNormalizedMulCocycle₃ fun _ _ _ : G => (1 : kˣ)) :
    (cocycleTwist E (fun _ _ _ => 1) h1).IsEquivalent E := by
  classical
  let F : (cocycleTwist E (fun _ _ _ => 1) h1).total.carrier ⥤ E.total.carrier :=
    Grading.Twist.toBase E.grading _ h1.1
  let M : F.CoreMonoidal :=
    { εIso := Iso.refl _
      μIso := fun _ _ => Iso.refl _
      μIso_hom_natural_left := fun f x =>
        (Category.comp_id (f ▷ x : (_ : E.total.carrier) ⟶ _)).trans (Category.id_comp _).symm
      μIso_hom_natural_right := fun x f =>
        (Category.comp_id (x ◁ f : (_ : E.total.carrier) ⟶ _)).trans (Category.id_comp _).symm
      associativity := fun x y z => associativity_id (D := E.total.carrier) x y z
        (Grading.Twist.associator_ofBase_one E.grading h1.1 x y z)
      left_unitality := fun x => left_unitality_id (D := E.total.carrier) x (unitors E _ h1 x).1
      right_unitality := fun x =>
        right_unitality_id (D := E.total.carrier) x (unitors E _ h1 x).2 }
  refine ⟨F, M.toMonoidal, IsTensorFunctor.id k E.total.carrier,
    inferInstanceAs (𝟭 E.total.carrier).IsEquivalence, fun _ _ h => h, Iso.refl _, ?_⟩
  let _ := M.toMonoidal
  constructor
  · refine (Category.comp_id (_ : (_ : E.total.carrier) ⟶ _)).trans ?_
    exact Category.id_comp _
  · intro c c'
    refine (Category.comp_id (_ : (_ : E.total.carrier) ⟶ _)).trans
      (Eq.trans (Category.id_comp _) ?_)
    have h : (𝟙 (E.incl.obj c) ⊗ₘ 𝟙 (E.incl.obj c')) ≫ Functor.LaxMonoidal.μ E.incl c c' =
        Functor.LaxMonoidal.μ E.incl c c' := by simp
    exact h.symm

end General

section Sign

/-- The group with two elements. -/
abbrev Z2 : Type := Multiplicative (ZMod 2)

/-- `-1` at three generators and `1` elsewhere. -/
def sign (a b c : Z2) : ℚˣ :=
  Units.map (Int.castRingHom ℚ).toMonoidHom
    (if a.toAdd = 1 ∧ b.toAdd = 1 ∧ c.toAdd = 1 then -1 else 1)

theorem isNormalized_sign : IsNormalizedMulCocycle₃ sign := by
  refine ⟨fun a b c d => ?_, fun g h => by simp [sign]⟩
  simp only [sign, ← map_mul]
  refine congrArg _ ?_
  revert a b c d
  decide

private theorem inv_eq_neg {D : Type*} [Category D] [Preadditive D] {x y : D} {e e' : x ≅ y}
    (h : e.hom = -e'.hom) : e.inv = -e'.inv := by
  calc e.inv = e.inv ≫ e.hom ≫ (-e'.inv) := by rw [h]; simp
    _ = -e'.inv := by simp

/-- The twist by the sign changes the category: it is not tensor equivalent to the graded vector
spaces. -/
theorem not_isTensorEquivalent_sign :
    ¬ IsTensorEquivalent ℚ (cocycleTwist (gradedVect Z2) sign isNormalized_sign).total.carrier
      (gradedVect Z2).total.carrier := by
  rintro ⟨F, hF, hT, -⟩
  have := hT.additive
  let g : Z2 := Multiplicative.ofAdd 1
  let D := VecG ℚ (1 : mulCocycles₃ Z2 ℚˣ)
  let x : D := VecG.single ℚ 1 g
  let φ : x ⊗ x ≅ 𝟙_ D := VecG.monoIso (X := x ⊗ x) (Y := 𝟙_ D) (Equiv.prodPUnit PUnit)
    (fun _ => (by decide : g * g = 1).symm) fun _ => 1
  let D' := (cocycleTwist (gradedVect Z2) sign isNormalized_sign).total.carrier
  let φ' : MonoidalCategory.tensorObj (C := D') x x ≅ 𝟙_ D' := φ
  have h0 : selfInverseTwist x φ = 𝟙 x := by
    apply VecG.hom_ext
    rintro ⟨⟩ ⟨⟩
    rw [VecG.mat_selfInverseTwist, VecG.mat_id, Matrix.one_apply_eq]
    exact (by simp : (((1 : ℚˣ)⁻¹ * (1 : ℚˣ)⁻¹ * (1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = 1)
  have hx : (gradedVect Z2).grading.component g x := fun _ => rfl
  let T (r : x ⟶ x ⊗ 𝟙_ D) (a : x ⊗ (x ⊗ x) ⟶ (x ⊗ x) ⊗ x) (l : 𝟙_ D ⊗ x ⟶ x) : x ⟶ x :=
    r ≫ x ◁ φ.inv ≫ a ≫ φ.hom ▷ x ≫ l
  have h1 : selfInverseTwist (C := D') x φ' = -𝟙 x := by
    have hr : (MonoidalCategory.rightUnitor (C := D') x) = ρ_ x := Iso.ext
      (unitors (gradedVect Z2) sign isNormalized_sign x).2
    have hl : (MonoidalCategory.leftUnitor (C := D') x) = λ_ x := Iso.ext
      (unitors (gradedVect Z2) sign isNormalized_sign x).1
    have ha : (MonoidalCategory.associator (C := D') x x x).inv = -(α_ x x x).inv :=
      inv_eq_neg ((associator_of_mem (gradedVect Z2) sign isNormalized_sign hx hx hx).trans
        (by
          rw [show sign g g g = -1 by simp [sign, g], Units.val_neg, Units.val_one, neg_one_smul]
          rfl))
    have e : T (MonoidalCategory.rightUnitor (C := D') x).inv
        (MonoidalCategory.associator (C := D') x x x).inv
        (MonoidalCategory.leftUnitor (C := D') x).hom = -𝟙 x := by
      rw [hr, hl, ha, ← h0]
      simp [T, selfInverseTwist]
    exact e
  have h2 := map_selfInverseTwist F x φ'
  rw [h1] at h2
  have hc := VecG.card_ι_of_tensor_self_iso (F.obj x) (mapSelfInverseIso F x φ')
  obtain ⟨i⟩ : Nonempty (F.obj x).ι := Fintype.card_pos_iff.1 (by rw [hc]; exact one_pos)
  have h3 : F.map (-𝟙 x) = -𝟙 (F.obj x) :=
    (F.map_neg (f := 𝟙 (show D' from x))).trans (congrArg Neg.neg (F.map_id x))
  have h4 : VecG.mat (-𝟙 (F.obj x)) i i =
      VecG.mat (selfInverseTwist (F.obj x) (mapSelfInverseIso F x φ')) i i :=
    congrArg (fun f => VecG.mat f i i) (h3.symm.trans h2)
  have h5 : VecG.mat (selfInverseTwist (F.obj x) (mapSelfInverseIso F x φ')) i i = 1 :=
    (VecG.mat_selfInverseTwist (F.obj x) _ i).trans
      (by simp : (((1 : ℚˣ)⁻¹ * (1 : ℚˣ)⁻¹ * (1 : ℚˣ)⁻¹ : ℚˣ) : ℚ) = 1)
  have h6 : VecG.mat (-𝟙 (F.obj x)) i i = -1 :=
    congrArg Neg.neg (VecG.mat_id_apply_self (F.obj x) i)
  exact absurd (h6.symm.trans (h4.trans h5)) (by norm_num)

end Sign

end Published2.GradedExtension.CocycleTwistSanity
