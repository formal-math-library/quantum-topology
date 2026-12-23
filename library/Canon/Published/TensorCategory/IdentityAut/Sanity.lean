/-
Tests for tensor automorphisms of the identity functor, gradings and characters.
-/
import Canon.Lemmas.TensorCat.VecG.CharacterTwist
import Canon.Lemmas.TensorCat.VecG.Grading
import Canon.Published.TensorCategory.IdentityAut
import Canon.TensorCat.Graded.Sanity

/-!
# Tests for tensor automorphisms of the identity functor and gradings

* The automorphism of a grading and a character is the only one that is the scalar `χ a` in degree
  `a`; it is multiplicative in the character, and inverse to the isomorphism from the tensor
  automorphisms to the characters of a universal grading group.
* The grading of a tensor automorphism gives the automorphism back. In a fusion category over an
  algebraically closed field every simple object has exactly one degree. For the identity all
  objects have degree `1`.
* Examples: the tensor automorphisms of the identity functor of the graded vector spaces `Vec_G^ω`
  are the characters of `G`, and the grading of the automorphism of `χ` sorts the basis vectors by
  the values of `χ` at their degrees.
* Example: for the representations of the group with two elements, graded by parity, the
  automorphism of the non-trivial character is the action of the element of order two.
-/

namespace Published.TensorCategory.IdentityAutSanity

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w' w v u

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] {G : Type w'} [Group G]

/-- The automorphism of a character is the scalar `χ a` on the objects of degree `a`, and it is the
only tensor automorphism with this property. -/
theorem eq_characterAut_iff (γ : Grading G C) (χ : G →* kˣ)
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) :
    ψ = characterAut γ χ ↔ ∀ (a : G) (X : C), γ.component a X →
      (identityAutApp ψ X).hom = ((χ a : kˣ) : k) • 𝟙 X := by
  constructor
  · rintro rfl a X hX
    exact characterEnd_of_component γ χ hX
  · intro h
    refine identityAut_ext fun X => hom_ext_of_component γ fun a P p hP => ?_
    rw [identityAutApp_naturality, h a P hP, Linear.smul_comp, Category.id_comp]
    exact (comp_characterEnd γ χ p hP).symm

/-- The product of two characters gives the product of their automorphisms. -/
theorem characterAut_mul (γ : Grading G C) (χ χ' : G →* kˣ) :
    characterAut γ (χ * χ') = characterAut γ χ * characterAut γ χ' := by
  refine ((eq_characterAut_iff γ _ _).2 fun a X hX => ?_).symm
  have h := (eq_characterAut_iff γ χ _).1 rfl a X hX
  have h' := (eq_characterAut_iff γ χ' _).1 rfl a X hX
  have hmul : (identityAutApp (characterAut γ χ * characterAut γ χ') X).hom =
      (identityAutApp (characterAut γ χ') X).hom ≫ (identityAutApp (characterAut γ χ) X).hom := rfl
  rw [hmul, h, h', Linear.smul_comp, Category.id_comp, smul_smul, MonoidHom.mul_apply,
    Units.val_mul, mul_comm]

/-- For a faithful grading different characters give different automorphisms. -/
theorem characterAut_injective (γ : Grading G C) (hγ : γ.IsFaithful) :
    Function.Injective (characterAut (k := k) γ) := by
  intro χ χ' h
  ext a
  obtain ⟨X, hX, hX0⟩ := hγ a
  have h1 := (eq_characterAut_iff γ χ _).1 rfl a X hX
  rw [h, (eq_characterAut_iff γ χ' _).1 rfl a X hX] at h1
  exact (smul_left_injective k (fun h0 => hX0 ((IsZero.iff_id_eq_zero X).2 h0)) h1).symm

/-- The grading of a tensor automorphism, with the identity as character, gives the automorphism
back. -/
theorem characterAut_identityAutGrading [IsSemisimple C] (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C)))
    (hψ : ∀ X : C, Simple X → ∃ a : kˣ, (identityAutApp ψ X).hom = (a : k) • 𝟙 X) :
    characterAut (identityAutGrading ψ hψ) (MonoidHom.id kˣ) = ψ :=
  ((eq_characterAut_iff _ _ _).2 fun _ _ hX => hX).symm

/-- An isomorphism from the tensor automorphisms of the identity functor to the characters of a
grading group by which the automorphisms act on homogeneous objects has the automorphisms of
characters as its inverse. -/
theorem symm_eq_characterAut (γ : Grading G C)
    (e : Aut (LaxMonoidalFunctor.of (𝟭 C)) ≃* (G →* kˣ))
    (he : ∀ (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (a : G) (X : C), γ.component a X →
      ψ.hom.hom.app X = ((e ψ a : kˣ) : k) • 𝟙 X) (χ : G →* kˣ) :
    e.symm χ = characterAut γ χ :=
  (eq_characterAut_iff γ χ _).2 fun a X hX => by
    have h := he (e.symm χ) a X hX
    rwa [e.apply_symm_apply] at h

/-- For the identity automorphism the objects of degree `a ≠ 1` are the zero objects. -/
theorem identityAutGrading_one_component [IsSemisimple C]
    (h : ∀ X : C, Simple X → ∃ a : kˣ, (identityAutApp 1 X).hom = (a : k) • 𝟙 X) (a : kˣ) (X : C) :
    (identityAutGrading 1 h).component a X ↔ a = 1 ∨ IsZero X := by
  have h1 : (identityAutGrading 1 h).component 1 X := (one_smul k (𝟙 X)).symm.trans (by simp)
  constructor
  · intro hX
    by_contra hcon
    push Not at hcon
    exact hcon.1 ((identityAutGrading 1 h).eq_of_mem_of_mem hcon.2 hX h1)
  · rintro (rfl | h0)
    · exact h1
    · exact (identityAutGrading 1 h).of_isZero a h0

/-- In a fusion category over an algebraically closed field every simple object has exactly one
degree in the grading of a tensor automorphism of the identity functor. -/
theorem existsUnique_component_of_isFusion [IsAlgClosed k] [IsFusion k C]
    (ψ : Aut (LaxMonoidalFunctor.of (𝟭 C))) (X : C) [hX : Simple X] :
    ∃! a : kˣ, (identityAutGrading ψ (exists_identityAutApp_eq_smul ψ)).component a X := by
  obtain ⟨a, ha⟩ := exists_identityAutApp_eq_smul (k := k) ψ X hX
  exact ⟨a, ha, fun b hb => Grading.eq_of_mem_of_mem _ (Simple.not_isZero X) hb ha⟩

end General

section VecG

variable {k : Type u} [Field k] {G : Type v} [Group G] {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- For graded vector spaces the automorphism of a character `χ` multiplies the basis vectors of
degree `g` by `χ g`. -/
theorem characterAut_vecG (χ : G →* kˣ) (X : VecG k ω) :
    (identityAutApp (characterAut (VecG.gradingOfHom (MonoidHom.id G)) χ) X).hom =
      (VecG.characterAut χ X).hom := by
  refine hom_ext_of_component (VecG.gradingOfHom (MonoidHom.id G)) fun a P p hP => ?_
  rw [VecG.characterAut_hom_naturality]
  refine (comp_characterEnd _ χ p hP).trans ?_
  have h : (VecG.characterAut χ P).hom = ((χ a : kˣ) : k) • 𝟙 P := by
    refine VecG.hom_ext fun i j => ?_
    have hi : P.deg i = a := hP i
    rw [VecG.mat_characterAut_hom, VecG.mat_smul_apply, VecG.mat_id_apply, hi]
    split_ifs <;> simp
  rw [h, Linear.smul_comp, Category.id_comp]

/-- The tensor automorphisms of the identity functor of `Vec_G^ω` are those of the characters of
`G`, each of exactly one. -/
theorem bijective_characterAut_vecG :
    Function.Bijective (characterAut (k := k) (C := VecG k ω)
      (VecG.gradingOfHom (MonoidHom.id G))) := by
  refine ⟨characterAut_injective _ ((VecG.gradingOfHom_isFaithful_iff _).2 fun g => ⟨g, rfl⟩),
    fun ψ => ?_⟩
  have hs : ∀ g : G, ∃ a : kˣ, (identityAutApp ψ (VecG.single k ω g)).hom =
      (a : k) • 𝟙 (VecG.single k ω g) := fun g => by
    obtain ⟨a, ha⟩ : ∃ a : k, (identityAutApp ψ (VecG.single k ω g)).hom =
        a • 𝟙 (VecG.single k ω g) := ⟨_, VecG.single_hom_eq_smul_id _⟩
    refine ⟨Units.mk0 a fun h0 => VecG.id_single_ne_zero (k := k) (ω := ω) g ?_, ha⟩
    rw [← (identityAutApp ψ (VecG.single k ω g)).hom_inv_id, ha, h0, zero_smul, zero_comp]
  choose c hc using hs
  have hmul : ∀ g h : G, c (g * h) = c g * c h := fun g h => by
    let e := VecG.singleTensorIso (k := k) (ω := ω) g h
    have hn := identityAutApp_naturality ψ e.hom
    rw [hc, identityAutApp_tensor, hc, hc, tensorHom_def, MonoidalLinear.smul_whiskerRight,
      MonoidalLinear.whiskerLeft_smul, id_whiskerRight, whiskerLeft_id, Linear.smul_comp,
      Category.id_comp, smul_smul, Linear.comp_smul, Linear.smul_comp, Category.comp_id,
      Category.id_comp, ← Units.val_mul] at hn
    refine Units.ext (smul_left_injective k
      (fun h0 => VecG.id_single_ne_zero (k := k) (ω := ω) (g * h) ?_) hn)
    rw [← e.inv_hom_id, h0, comp_zero]
  refine ⟨MonoidHom.mk' c hmul, ((eq_characterAut_iff _ _ _).2 fun a X hX => ?_).symm⟩
  refine VecG.hom_ext fun i j => ?_
  have hi : X.deg i = a := hX i
  rw [VecG.mat_apply_of_naturality (fun X => (identityAutApp ψ X).hom)
    (fun f => (identityAutApp_naturality ψ f).symm) (fun g => c g) hc, VecG.mat_smul_apply,
    VecG.mat_id_apply, hi]
  split_ifs <;> simp

/-- For graded vector spaces and the automorphism of a character `χ`, the objects of degree `a` are
those whose basis vectors have degrees in the fibre of `χ` over `a`. -/
theorem identityAutGrading_vecG [Finite G] (χ : G →* kˣ)
    (h : ∀ X : VecG k ω, Simple X → ∃ a : kˣ, (identityAutApp (characterAut (VecG.gradingOfHom
      (MonoidHom.id G)) χ) X).hom = (a : k) • 𝟙 X) (a : kˣ) (X : VecG k ω) :
    (identityAutGrading (characterAut (VecG.gradingOfHom (MonoidHom.id G)) χ) h).component a X ↔
      ∀ i : X.ι, χ (X.deg i) = a := by
  have hX : (identityAutGrading (characterAut (VecG.gradingOfHom (MonoidHom.id G)) χ) h).component
      a X ↔ (VecG.characterAut χ X).hom = (a : k) • 𝟙 X := by
    rw [← characterAut_vecG]
    rfl
  rw [hX]
  constructor
  · intro h i
    have hi := congrArg (fun f => VecG.mat f i i) h
    simp only [VecG.mat_characterAut_hom, VecG.mat_smul_apply, VecG.mat_id_apply_self, if_true,
      mul_one] at hi
    exact Units.ext hi
  · intro h
    refine VecG.hom_ext fun i j => ?_
    rw [VecG.mat_characterAut_hom, VecG.mat_smul_apply, VecG.mat_id_apply, h i]
    split_ifs <;> simp

/-- The one-dimensional object of degree `g` does not have degree `1` in the grading of a character
that is not trivial at `g`. -/
theorem not_component_one_vecG [Finite G] (χ : G →* kˣ)
    (h : ∀ X : VecG k ω, Simple X → ∃ a : kˣ, (identityAutApp (characterAut (VecG.gradingOfHom
      (MonoidHom.id G)) χ) X).hom = (a : k) • 𝟙 X) (g : G) (hg : χ g ≠ 1) :
    ¬ (identityAutGrading (characterAut (VecG.gradingOfHom (MonoidHom.id G)) χ) h).component 1
      (VecG.single k ω g) := fun h1 =>
  hg ((identityAutGrading_vecG χ h 1 _).1 h1 PUnit.unit)

end VecG

/-- The representations of the group `{1, -1}` over a field in which `2` is not zero are graded by
their parity. The automorphism of the character that sends `-1` to `-1` is the action of the element
`-1` of the group. -/
theorem characterAut_parity (k : Type u) [Field k] (h2 : (2 : k) ≠ 0) (V : FDRep k ℤˣ) (v : V) :
    ((identityAutApp (characterAut (TensorCat.GradedSanity.parityGrading k h2)
      (Units.map (Int.castRingHom k).toMonoidHom)) V).hom.hom v : V) = V.ρ (-1) v := by
  have hθ : (identityAutApp (characterAut (TensorCat.GradedSanity.parityGrading k h2)
      (Units.map (Int.castRingHom k).toMonoidHom)) V).hom =
      RepParity.mkHom (V.ρ (-1)) fun g v => LinearMap.congr_fun
        (show V.ρ (-1) * V.ρ g = V.ρ g * V.ρ (-1) by rw [← map_mul, mul_comm, map_mul]) v :=
    hom_ext_of_component (TensorCat.GradedSanity.parityGrading k h2) fun u P p hP =>
      (comp_characterEnd _ _ p hP).trans (RepParity.hom_ext_lin (LinearMap.ext fun v =>
        (map_smul (RepParity.lin p) _ v).symm.trans ((congrArg _ (hP v).symm).trans
          (RepParity.lin_comm p (-1) v))))
  rw [hθ]
  rfl

end Published.TensorCategory.IdentityAutSanity
