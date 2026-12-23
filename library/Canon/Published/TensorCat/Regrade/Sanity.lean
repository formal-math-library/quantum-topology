import Canon.Published.TensorCat.Regrade
import Canon.Lemmas.TensorCat.VecG.Basic

/-!
# Tests for the functor along a group homomorphism

The functor along `f` sends the line of degree `g` to the line of degree `f g` and keeps matrices.
It is full exactly when `f` is injective and reaches every object exactly when `f` is surjective, so
it is an equivalence exactly when `f` is an isomorphism.
-/

namespace Published.TensorCat.RegradeSanity

universe u v w

open CategoryTheory groupCohomology

open _root_.TensorCat

variable {k : Type u} [CommRing k] {G₁ : Type v} {G₂ : Type w} [Group G₁] [Group G₂]
  {ω₁ : mulCocycles₃ G₁ kˣ} {ω₂ : mulCocycles₃ G₂ kˣ} {f : G₁ →* G₂}

/-- The line of degree `g` goes to the line of degree `f g`. -/
theorem regrade_obj_single (g : G₁) :
    (regrade ω₁ ω₂ f).obj (VecG.single k ω₁ g) = VecG.single k ω₂ (f g) :=
  rfl

/-- The functor keeps the matrix of a morphism. -/
theorem mat_regrade_map {X Y : VecG k ω₁} (φ : X ⟶ Y) (i : X.ι) (j : Y.ι) :
    VecG.mat ((regrade ω₁ ω₂ f).map φ) i j = VecG.mat φ i j :=
  rfl

/-- The functor is faithful. -/
theorem faithful_regrade : (regrade ω₁ ω₂ f).Faithful where
  map_injective {X Y} φ ψ h := VecG.hom_ext (X := X) (Y := Y) fun i j => by
    rw [← mat_regrade_map (ω₂ := ω₂) (f := f) φ, h, mat_regrade_map]

/-- The functor is full exactly when `f` is injective. -/
theorem full_regrade_iff [Nontrivial k] :
    (regrade ω₁ ω₂ f).Full ↔ Function.Injective f := by
  constructor
  · intro _ g h hgh
    by_contra hne
    let ψ : (regrade ω₁ ω₂ f).obj (VecG.single k ω₁ g) ⟶
        (regrade ω₁ ω₂ f).obj (VecG.single k ω₁ h) :=
      VecG.ofMat (X := VecG.single k ω₂ (f g)) (Y := VecG.single k ω₂ (f h)) 1
        fun _ _ h' => absurd hgh h'
    obtain ⟨φ, hφ⟩ := (regrade ω₁ ω₂ f).map_surjective ψ
    have h1 : VecG.mat φ PUnit.unit PUnit.unit = 0 :=
      VecG.mat_eq_zero φ (i := PUnit.unit) (j := PUnit.unit) hne
    have h2 : VecG.mat φ PUnit.unit PUnit.unit = 1 := by
      rw [← mat_regrade_map (ω₂ := ω₂) (f := f) φ, hφ]
      exact Matrix.one_apply_eq _
    exact zero_ne_one (h1.symm.trans h2)
  · intro hf
    refine ⟨fun {X Y} ψ => ⟨VecG.ofMat (X := X) (Y := Y)
      (VecG.mat (X := regradeObj ω₂ f X) (Y := regradeObj ω₂ f Y) ψ) fun i j h => ?_, rfl⟩⟩
    exact VecG.mat_eq_zero (X := regradeObj ω₂ f X) (Y := regradeObj ω₂ f Y) ψ fun h' => h (hf h')

/-- Every object is isomorphic to an image exactly when `f` is surjective. -/
theorem essSurj_regrade_iff [Nontrivial k] :
    (regrade ω₁ ω₂ f).EssSurj ↔ Function.Surjective f := by
  constructor
  · intro _ c
    obtain ⟨i, hi⟩ := VecG.exists_deg_eq_of_iso
      ((regrade ω₁ ω₂ f).objObjPreimageIso (VecG.single k ω₂ c)) PUnit.unit
    exact ⟨_, hi⟩
  · intro hf
    refine ⟨fun Y => ⟨VecG.Obj.of k ω₁ Y.ι fun i => Function.surjInv hf (Y.deg i), ⟨?_⟩⟩⟩
    exact VecG.monoIso (Equiv.refl Y.ι) (fun i => (Function.surjInv_eq hf (Y.deg i)).symm) 1

/-- The functor is an equivalence exactly when `f` is bijective. -/
theorem isEquivalence_regrade_iff [Nontrivial k] :
    (regrade ω₁ ω₂ f).IsEquivalence ↔ Function.Bijective f := by
  constructor
  · intro _
    exact ⟨(full_regrade_iff (ω₁ := ω₁) (ω₂ := ω₂)).1 inferInstance,
      (essSurj_regrade_iff (ω₁ := ω₁) (ω₂ := ω₂)).1 inferInstance⟩
  · intro hf
    exact { faithful := faithful_regrade
            full := full_regrade_iff.2 hf.1
            essSurj := essSurj_regrade_iff.2 hf.2 }

/-- The functor along the identity, between two twists of the same group, is an equivalence. -/
theorem isEquivalence_regrade_id [Nontrivial k] (ω ω' : mulCocycles₃ G₁ kˣ) :
    (regrade ω ω' (MonoidHom.id G₁)).IsEquivalence :=
  isEquivalence_regrade_iff.2 Function.bijective_id

/-- The functor along the homomorphism to the one-element group is no equivalence for the group
with two elements: it forgets the degrees. -/
theorem not_isEquivalence_regrade_one :
    ¬ (regrade (k := ℤ) (1 : mulCocycles₃ (Multiplicative (Fin 2)) ℤˣ)
      (1 : mulCocycles₃ Unit ℤˣ) 1).IsEquivalence := fun h => by
  have h1 := (isEquivalence_regrade_iff.1 h).1 (a₁ := Multiplicative.ofAdd 0)
    (a₂ := Multiplicative.ofAdd 1) rfl
  exact absurd h1 (by decide)

end Published.TensorCat.RegradeSanity
