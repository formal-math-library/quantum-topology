import Canon.RepresentationTheory.Soergel.Diagrammatic.Reduction
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Symmetric

open CategoryTheory MonoidalCategory

noncomputable section

namespace BirdcagecageWidening

open CoxeterMatrix.Realization.SoergelGenerators

abbrev mA1A1 : CoxeterMatrix (Fin 2) := CoxeterMatrix.I 0

abbrev csA1A1 := mA1A1.toCoxeterSystem

def realA1A1 : mA1A1.Realization ℚ (Fin 2 → ℚ) where
  coroot i := Pi.single i 1
  root i := 2 • LinearMap.proj (R := ℚ) (φ := fun _ ↦ ℚ) i
  root_coroot i := by simp
  isLiftable i i' := by
    refine LinearMap.ext fun v ↦ funext fun j ↦ ?_
    fin_cases i <;> fin_cases i' <;> fin_cases j <;>
      simp [mA1A1, CoxeterMatrix.I, pow_two, Module.preReflection_apply] <;> ring
  twoColorQuantum_eq_zero s t hst _ := by
    fin_cases s <;> fin_cases t <;> first | exact absurd rfl hst |
      simp [mA1A1, CoxeterMatrix.I, CoxeterMatrix.Realization.twoColorQuantum]

def gens : realA1A1.SoergelGenerators (ModuleCat.{0} ℚ) where
  obj _ := 𝟙_ (ModuleCat ℚ)
  box := (Algebra.ofId ℚ _).comp (SymmetricAlgebra.lift 0)
  startDot _ := 𝟙 _
  endDot _ := 𝟙 _
  merge _ := (λ_ _).hom
  split _ := (λ_ _).inv
  vertex _ _ _ _ := 0

theorem isIso_endDot (s : Fin 2) : IsIso (gens.endDot s) :=
  inferInstanceAs (IsIso (𝟙 (𝟙_ (ModuleCat.{0} ℚ))))

theorem isIso_merge (s : Fin 2) : IsIso (gens.merge s) :=
  inferInstanceAs (IsIso (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom)

theorem isIso_dotWord (s : Fin 2) : IsIso (gens.dotWord s) :=
  IsIso.comp_isIso' (Iso.isIso_hom _) (isIso_endDot s)

theorem isIso_mergeWord (s : Fin 2) : IsIso (gens.mergeWord s) :=
  IsIso.comp_isIso' (@MonoidalCategory.whiskerLeft_isIso _ _ _ _ _ _ _ (Iso.isIso_hom _))
    (IsIso.comp_isIso' (isIso_merge s) (Iso.isIso_inv _))

theorem isIso_hangingCage (s : Fin 2) :
    ∀ l : List (Σ w : List (Fin 2), gens.wordObj w ⟶ 𝟙_ (ModuleCat.{0} ℚ)),
      (∀ p ∈ l, IsIso p.2) → IsIso (gens.hangingCage s l)
  | [], _ => inferInstanceAs (IsIso (𝟙 _))
  | p :: l, h => by
    have h1 := isIso_hangingCage s l fun q hq ↦ h q (List.mem_cons_of_mem _ hq)
    have h2 := h p List.mem_cons_self
    have he : ∀ {X Y : ModuleCat.{0} ℚ} (e : X = Y), IsIso (eqToHom e) := fun _ ↦ inferInstance
    rw [hangingCage]
    exact IsIso.comp_isIso' (@MonoidalCategory.whiskerLeft_isIso _ _ _ _ _ _ _
      (IsIso.comp_isIso' (he _) (IsIso.comp_isIso' (Iso.isIso_hom _)
        (IsIso.comp_isIso' (@MonoidalCategory.whiskerRight_isIso _ _ _ _ _ _ _ h2)
          (IsIso.comp_isIso' (Iso.isIso_hom _) h1))))) (isIso_mergeWord s)

theorem isIso_fullBirdcage (s r : Fin 2) (k : ℕ) : IsIso (gens.fullBirdcage s r k) :=
  IsIso.comp_isIso' (isIso_hangingCage s _ fun p hp ↦ by
    obtain rfl := List.eq_of_mem_replicate hp
    exact isIso_dotWord r) (isIso_dotWord s)

theorem isBirdcagecage_dotWord (s r : Fin 2) : gens.IsBirdcagecage s r [s] (gens.dotWord s) := by
  have h := IsBirdcagecage.cage (G := gens) s r [] (fun p hp ↦ by simp at hp)
  rw [hangingCage] at h
  erw [Category.id_comp] at h
  exact h

theorem isBirdcagecage_fullBirdcage (s r : Fin 2) (k : ℕ) :
    gens.IsBirdcagecage s r _ (gens.fullBirdcage s r k) :=
  IsBirdcagecage.cage s r _ fun p hp ↦ by
    obtain rfl := List.eq_of_mem_replicate hp
    exact isBirdcagecage_dotWord r s

theorem id_unit_ne_zero : 𝟙 (𝟙_ (ModuleCat.{0} ℚ)) ≠ 0 := by
  intro h
  have := congrArg (fun f ↦ f.hom (1 : ℚ)) h
  simp at this
  exact one_ne_zero (α := ℚ) this

theorem ne_zero_of_isIso {X : ModuleCat.{0} ℚ} (f : X ⟶ 𝟙_ (ModuleCat ℚ)) [IsIso f] : f ≠ 0 := by
  intro h
  subst h
  apply id_unit_ne_zero
  rw [← IsIso.inv_hom_id (0 : X ⟶ 𝟙_ (ModuleCat ℚ)), Limits.comp_zero]

theorem needle_eq_zero (D : realA1A1.DiagrammaticHeckeModel csA1A1) (s : Fin 2) :
    D.gens.split s ≫ D.gens.merge s = 0 :=
  D.needle s

theorem isBirdcagecage_ne_zero_and_needle_ne_zero :
    (∀ k : ℕ, gens.IsBirdcagecage 0 1 _ (gens.fullBirdcage 0 1 k) ∧
        gens.fullBirdcage 0 1 k ≠ 0) ∧
      gens.IsBirdcagecage 0 1 _
        (gens.hangingCage 0 [⟨_, gens.fullBirdcage 1 0 1⟩] ≫ gens.dotWord 0) ∧
      gens.hangingCage 0 [⟨_, gens.fullBirdcage 1 0 1⟩] ≫ gens.dotWord 0 ≠ 0 ∧
      gens.split 0 ≫ gens.merge 0 ≠ 0 := by
  refine ⟨fun k ↦ ⟨isBirdcagecage_fullBirdcage 0 1 k,
      @ne_zero_of_isIso _ _ (isIso_fullBirdcage 0 1 k)⟩,
    IsBirdcagecage.cage 0 1 _ fun p hp ↦ ?_,
    @ne_zero_of_isIso _ _ (IsIso.comp_isIso' (isIso_hangingCage 0 _ fun p hp ↦ ?_)
      (isIso_dotWord 0)), ?_⟩
  · obtain rfl := List.mem_singleton.mp hp
    exact isBirdcagecage_fullBirdcage 1 0 1
  · obtain rfl := List.mem_singleton.mp hp
    exact isIso_fullBirdcage 1 0 1
  · change (λ_ (𝟙_ (ModuleCat.{0} ℚ))).inv ≫ (λ_ (𝟙_ (ModuleCat.{0} ℚ))).hom ≠ 0
    rw [Iso.inv_hom_id]
    exact id_unit_ne_zero

end BirdcagecageWidening
