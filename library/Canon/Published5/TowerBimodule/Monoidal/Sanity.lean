import Canon.Models.Published5.TowerFullyFaithful
import Mathlib.RepresentationTheory.Rep.Basic

/-!
# Tests for the monoidal structure of the realisation by bimodules
-/

namespace Published5.TowerMonoidalSanity

open CategoryTheory MonoidalCategory Limits Subfactor

open towerBimodule (of)

open Functor.Monoidal (μIso εIso)

universe w v u

section

variable {k : Type w} [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C] {X : ℕ → C}

/-- The isomorphism from the tensor product of two bimodules to the bimodule of the tensor
product. -/
theorem μIso_tmul (U V : (HasTowerFrame X).FullSubcategory) (n : ℕ)
    (f : towerObj X n ⟶ towerObj X n ⊗ U.1) (g : towerObj X n ⟶ towerObj X n ⊗ V.1) :
    (μIso ((HasTowerFrame X).ι ⋙ towerRealization k X) U V).hom.hom
      (bimodTensor.tmul (of k X U.1 n f) (of k X V.1 n g)) =
        of k X (U.1 ⊗ V.1) n (g ≫ f ▷ V.1 ≫ (α_ (towerObj X n) U.1 V.1).hom) := by
  have h : (μIso ((HasTowerFrame X).ι ⋙ towerRealization k X) U V).hom =
    towerBimodule.μ k X U.1 V.1 := (Functor.LaxMonoidal.comp_μ _ _ U V).trans <|
      (congrArg (_ ≫ ·) ((towerRealization k X).map_id _)).trans (Category.comp_id _)
  rw [h]
  exact towerBimodule.μ_tmul n f g

/-- The isomorphism from the tower algebra to the bimodule of the unit object. -/
theorem εIso_of (n : ℕ) (a : End (towerObj X n)) :
    (εIso ((HasTowerFrame X).ι ⋙ towerRealization k X)).hom.hom
      (regularBimod.equiv k (TowerAlgebra k X) (TowerAlgebra.of k X n a)) =
        of k X (𝟙_ C) n (a ≫ (ρ_ (towerObj X n)).inv) := by
  have h : (εIso ((HasTowerFrame X).ι ⋙ towerRealization k X)).hom = towerBimodule.ε k X :=
    (Functor.LaxMonoidal.comp_ε _ _).trans <|
      (congrArg (_ ≫ ·) ((towerRealization k X).map_id _)).trans (Category.comp_id _)
  rw [h]
  exact towerBimodule.ε_of n a

/-- If tensoring with the objects of the sequence is faithful, then the functor is faithful. -/
theorem faithful (h : ∀ n, (tensorLeft (X n)).Faithful) :
    ((HasTowerFrame X).ι ⋙ towerRealization k X).Faithful :=
  towerRealization.faithful h

/-- If the unit object is a direct summand of `Q`, then the functor for the constant sequence `Q` is
full. -/
theorem full (Q : C) (r : Retract (𝟙_ C) Q) :
    ((HasTowerFrame fun _ : ℕ => Q).ι ⋙ towerRealization k fun _ => Q).Full :=
  towerRealization.full r

end

theorem isFiniteSummand_biprod {C : Type u} [Category.{v} C] [Preadditive C]
    [HasBinaryBiproducts C] {Y A B : C} (h : IsFiniteSummand Y A) (h' : IsFiniteSummand Y B) :
    IsFiniteSummand Y (A ⊞ B) := by
  obtain ⟨ι, _, v, w, h⟩ := h
  obtain ⟨κ, _, v', w', h'⟩ := h'
  refine ⟨ι ⊕ κ, inferInstance, Sum.elim (fun i => v i ≫ biprod.inl) fun i => v' i ≫ biprod.inr,
    Sum.elim (fun i => biprod.fst ≫ w i) fun i => biprod.snd ≫ w' i, ?_⟩
  have h1 := congrArg (fun f => (biprod.fst : A ⊞ B ⟶ A) ≫ f ≫ (biprod.inl : A ⟶ A ⊞ B)) h
  have h2 := congrArg (fun f => (biprod.snd : A ⊞ B ⟶ B) ≫ f ≫ (biprod.inr : B ⟶ A ⊞ B)) h'
  simp only [Preadditive.comp_sum, Preadditive.sum_comp, Category.assoc, Category.id_comp] at h1 h2
  simp [h1, h2, biprod.total]

/-- The objects with a frame are closed under direct sums. -/
theorem hasTowerFrame_biprod {C : Type 1} [LargeCategory C] [MonoidalCategory C] [Preadditive C]
    [MonoidalPreadditive C] [HasBinaryBiproducts C] (X : ℕ → C) (U V : C) (hU : HasTowerFrame X U)
    (hV : HasTowerFrame X V) : HasTowerFrame X (U ⊞ V) := by
  obtain ⟨n, h, h'⟩ := (hU.eventually.and hV.eventually).exists
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorLeft (towerObj X n))
  exact ⟨n, (isFiniteSummand_biprod h h').trans (.of_iso ((tensorLeft _).mapBiprod U V).symm)⟩

/-- The sign representation of the group `{1, -1}`. -/
noncomputable abbrev sign : Rep ℚ ℤˣ :=
  Rep.ofDistribMulAction ℚ ℤˣ ℚ

theorem hom_sign (f : 𝟙_ (Rep ℚ ℤˣ) ⟶ sign) : f = 0 := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun x => ?_))
  have h : f.hom x = (-1 : ℤˣ) • f.hom x := Rep.hom_comm_apply f (-1) x
  rw [Units.neg_smul, one_smul] at h
  exact (self_eq_neg (G := ℚ)).1 h

/-- The tensor square of the sign representation is trivial. -/
noncomputable def signTensor : sign ⊗ sign ≅ 𝟙_ (Rep ℚ ℤˣ) :=
  Rep.mkIso (σ := Representation.trivial ℚ ℤˣ ℚ) (.mk (TensorProduct.lid ℚ ℚ) fun g => by
    ext
    change g • (1 : ℚ) * g • (1 : ℚ) = 1 * 1
    rcases Int.units_eq_one_or g with rfl | rfl <;> simp)

/-- The constant sequence of the sum of both simple representations. -/
noncomputable abbrev both : ℕ → Rep ℚ ℤˣ :=
  fun _ => 𝟙_ _ ⊞ sign

/-- For this sequence, the sign representation has a frame. -/
theorem hasTowerFrame_sign : HasTowerFrame both sign := by
  have h : IsFiniteSummand (𝟙_ (Rep ℚ ℤˣ) ⊞ sign) (𝟙_ (Rep ℚ ℤˣ)) :=
    ⟨Unit, inferInstance, fun _ => biprod.fst, fun _ => biprod.inl, by simp⟩
  have h' : IsFiniteSummand (𝟙_ (Rep ℚ ℤˣ) ⊞ sign) sign :=
    ⟨Unit, inferInstance, fun _ => biprod.snd, fun _ => biprod.inr, by simp⟩
  have := preservesBinaryBiproducts_of_preservesBiproducts (tensorRight sign)
  have e : (𝟙_ (Rep ℚ ℤˣ) ⊞ sign) ⊗ sign ≅ sign ⊞ 𝟙_ (Rep ℚ ℤˣ) :=
    (tensorRight sign).mapBiprod _ _ ≪≫ biprod.mapIso (λ_ _) signTensor
  have e' := ρ_ (𝟙_ (Rep ℚ ℤˣ) ⊞ sign)
  exact ⟨1, ((IsFiniteSummand.of_iso e').trans (isFiniteSummand_biprod h' h)).trans
    (.of_iso (e.symm ≪≫ whiskerRightIso e'.symm sign))⟩

/-- So the tensor square of its bimodule is the unit object. -/
theorem nonempty_iso_sign : Nonempty ((towerRealization ℚ both).obj sign ⊗
    (towerRealization ℚ both).obj sign ≅ 𝟙_ (BimodCatB ℚ (TowerAlgebra ℚ both))) :=
  let S : (HasTowerFrame both).FullSubcategory := ⟨sign, hasTowerFrame_sign⟩
  ⟨μIso ((HasTowerFrame both).ι ⋙ towerRealization ℚ both) S S ≪≫
    (towerRealization ℚ both).mapIso signTensor ≪≫
      (εIso ((HasTowerFrame both).ι ⋙ towerRealization ℚ both)).symm⟩

/-- But its bimodule is not the unit object. -/
theorem isEmpty_iso_sign : IsEmpty
    ((towerRealization ℚ both).obj sign ≅ 𝟙_ (BimodCatB ℚ (TowerAlgebra ℚ both))) := by
  refine ⟨fun e => ?_⟩
  let r : Retract (𝟙_ (Rep ℚ ℤˣ)) (𝟙_ _ ⊞ sign) := ⟨biprod.inl, biprod.fst, biprod.inl_fst⟩
  have := full (k := ℚ) _ r
  have := faithful (k := ℚ) (X := both) fun _ => Tower.faithful_tensorLeft r
  let F := (HasTowerFrame both).ι ⋙ towerRealization ℚ both
  let S : (HasTowerFrame both).FullSubcategory := ⟨sign, hasTowerFrame_sign⟩
  let e' : sign ≅ 𝟙_ _ := (HasTowerFrame both).ι.mapIso (F.preimageIso (X := S) (e ≪≫ εIso F))
  have h : 𝟙 (𝟙_ (Rep ℚ ℤˣ)) = 0 := by rw [← e'.inv_hom_id, hom_sign e'.inv, zero_comp]
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg (fun f => f.hom (1 : ℚ)) h)

/-- The constant sequence of the trivial representation. -/
noncomputable abbrev triv : ℕ → Rep ℚ ℤˣ :=
  fun _ => 𝟙_ _

theorem nonempty_iso_triv (n : ℕ) : Nonempty (towerObj triv n ≅ 𝟙_ _) := by
  induction n with
  | zero => exact ⟨Iso.refl _⟩
  | succ n ih => exact ih.map fun e => λ_ _ ≪≫ e

theorem hom_triv (n : ℕ) (f : towerObj triv n ⟶ towerObj triv n ⊗ sign) : f = 0 := by
  obtain ⟨e⟩ := nonempty_iso_triv n
  have h : f = e.hom ≫ (e.inv ≫ f ≫ e.hom ▷ sign ≫ (λ_ sign).hom) ≫ (λ_ sign).inv ≫
    e.inv ▷ sign := by simp
  rw [h, hom_sign (_ ≫ _), zero_comp, comp_zero]

/-- For this sequence, the sign representation has no frame. -/
theorem not_hasTowerFrame_sign : ¬HasTowerFrame triv sign := by
  rintro ⟨n, ι, _, v, w, h⟩
  obtain ⟨e⟩ := nonempty_iso_triv n
  have h1 : 𝟙 sign = 0 := by
    have : 𝟙 (towerObj triv n ⊗ sign) = 0 := by
      rw [← h]
      exact Finset.sum_eq_zero fun i _ => by rw [hom_triv n (v i), comp_zero]
    have h2 : 𝟙 sign = (λ_ sign).inv ≫ e.inv ▷ sign ≫ 𝟙 _ ≫ e.hom ▷ sign ≫ (λ_ sign).hom := by
      simp
    rw [h2, this, zero_comp, comp_zero, comp_zero]
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg (fun f => f.hom (1 : ℚ)) h1)

/-- Its bimodule is zero, but the bimodule of its tensor square is not. So the lax monoidal functor
on the whole category is not monoidal. -/
theorem not_isIso_μ :
    ¬IsIso (Functor.LaxMonoidal.μ (towerRealization ℚ triv) sign sign) := by
  intro h
  have h1 (t : bimodTensor (towerBimodule ℚ triv sign) (towerBimodule ℚ triv sign)) : t = 0 := by
    induction t using bimodTensor.induction with
    | h x y =>
      obtain ⟨n, y, rfl⟩ := (towerBimodule.eventually y).exists
      rw [hom_triv n y, map_zero, bimodTensor.tmul_zero]
    | hadd s t hs ht => rw [hs, ht, add_zero]
  replace h : IsIso (towerBimodule.μ ℚ triv sign sign) := h
  obtain ⟨t, ht⟩ := ((ConcreteCategory.isIso_iff_bijective _).1 h).2
    (of ℚ triv _ 0 (signTensor.inv ≫ (λ_ _).inv))
  have h2 : signTensor.inv ≫ (λ_ _).inv = 0 :=
    towerBimodule.injective_of 0 (fun _ _ => .of_iso (leftUnitorNatIso (Rep ℚ ℤˣ)).symm)
      (ht.symm.trans ((congrArg _ (h1 t)).trans ((map_zero _).trans (map_zero _).symm)))
  have h3 : 𝟙 (𝟙_ (Rep ℚ ℤˣ)) = (signTensor.inv ≫ (λ_ _).inv) ≫ (λ_ _).hom ≫ signTensor.hom := by
    simp
  rw [h2, zero_comp] at h3
  exact (one_ne_zero : (1 : ℚ) ≠ 0) (congrArg (fun f => f.hom (1 : ℚ)) h3)

end Published5.TowerMonoidalSanity
