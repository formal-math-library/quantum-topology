import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelCone
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelDifference
import Canon.Other.Proofs.Lemmas.StableHomotopy.BorelFractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.CofibreExact
import Canon.Other.Proofs.StableHomotopy.DiscreteTheory

/-!
# Exactness of cones in the Borel homotopy category

A class killed by a map factors through the cone of the map. For maps to loops the difference of
two classes then shows that composition with a map is one to one as soon as its cone has one class
of maps to the target.

## Main statements

* `Canon.StableHomotopy.exists_factor_borelCofibreInclusion`
* `Canon.StableHomotopy.injective_comp_of_subsingleton`
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory Spectrum
open StableSymmetryType.Splitting (trivialBorelMap)

variable {G : Type} [Group G] [Finite G] {A B S X Y T : BorelSpectrum G}

/-- The functor to the Borel homotopy category. -/
private abbrev Q : BorelSpectrum G ⥤ BorelHomotopyCategory G :=
  (borelEquivalences G).Q

/-- Two maps to loops agree in the homotopy category exactly when their difference is trivial
there. -/
theorem Q_borelDifference_eq_trivial_iff {f g : X ⟶ borelLoop Y} :
    (borelEquivalences G).Q.map (borelDifference f g) =
        (borelEquivalences G).Q.map (trivialBorelMap X (borelLoop Y)) ↔
      (borelEquivalences G).Q.map f = (borelEquivalences G).Q.map g := by
  constructor <;> intro h <;> obtain ⟨X', t, ht, K, h₀, h₁⟩ := exists_homotopic_of_Q_map_eq h <;>
    have : IsIso (Q.map t) := MorphismProperty.Q_inverts _ _ ht <;>
    refine (cancel_epi (Q.map t)).1 ?_ <;> rw [← Functor.map_comp, ← Functor.map_comp]
  · refine Q_eq_of_borelDifference_nullhomotopy K (h₀.trans ?_) (h₁.trans ?_)
    · exact congrArg Action.Hom.hom (comp_borelDifference t f g)
    · exact Spectrum.Hom.ext rfl
  · rw [comp_borelDifference, Q_borelDifference_of_homotopy K h₀ h₁]
    exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))

/-- Composing with the class of the constant map gives the class of the constant map. -/
theorem comp_Q_trivialBorelMap (u : BorelHomotopyClasses X Y) :
    u ≫ (borelEquivalences G).Q.map (trivialBorelMap Y T) =
      (borelEquivalences G).Q.map (trivialBorelMap X T) := by
  obtain ⟨X', s, f, hs, hu⟩ := exists_roof u
  have : IsIso (Q.map s) := MorphismProperty.Q_inverts _ _ hs
  refine (cancel_epi (Q.map s)).1 ?_
  rw [← Category.assoc, hu, ← Functor.map_comp, ← Functor.map_comp]
  exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext
    (funext fun n => ContinuousMap.ext fun _ => rfl)))

/-- Factoring through the cone does not change along a square of equivalences. -/
private theorem exists_factor_iff {X' Y' : BorelSpectrum G} {φ : X ⟶ Y} {φ' : X' ⟶ Y'} (a : X ⟶ X')
    (b : Y ⟶ Y') (w : φ ≫ b = a ≫ φ') (ha : borelEquivalences G a) (hb : borelEquivalences G b)
    (H : BorelHomotopyClasses Y' T) :
    (∃ v, Q.map (borelCofibreInclusion φ) ≫ v = Q.map b ≫ H) ↔
      ∃ v, Q.map (borelCofibreInclusion φ') ≫ v = H := by
  have hm : borelEquivalences G (borelCofibreMap a b w) :=
    cofibreMap_mem (congrArg Action.Hom.hom w) ha hb
  have : IsIso (Q.map b) := MorphismProperty.Q_inverts _ _ hb
  have : IsIso (Q.map (borelCofibreMap a b w)) := MorphismProperty.Q_inverts _ _ hm
  have e : ∀ v : BorelHomotopyClasses (borelCofibre φ') T,
      Q.map (borelCofibreInclusion φ) ≫ Q.map (borelCofibreMap a b w) ≫ v =
        Q.map b ≫ Q.map (borelCofibreInclusion φ') ≫ v := fun v => by
    rw [← Category.assoc, ← Functor.map_comp, borelCofibreInclusion_map, Functor.map_comp,
      Category.assoc]
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨inv (Q.map (borelCofibreMap a b w)) ≫ v, (cancel_epi (Q.map b)).1 ?_⟩
    rw [← e, IsIso.hom_inv_id_assoc, hv]
  · rintro ⟨v, rfl⟩
    exact ⟨_, e v⟩

/-- The value of the paths at a time, as an equivariant map. -/
private def borelPathsEval (X : BorelSpectrum G) (s : unitInterval) : borelPaths X ⟶ X where
  hom := X.V.pathsEval s
  comm _ := Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl)

private theorem borelPathsEval_mem (X : BorelSpectrum G) (s : unitInterval) :
    borelEquivalences G (borelPathsEval X s) := fun k => by
  have h := X.V.constPaths_mem k
  have e : stableHomotopyMap (X.V.pathsEval s) k ∘ stableHomotopyMap X.V.constPaths k = id := by
    rw [← stableHomotopyMap_comp, constPaths_comp_pathsEval, stableHomotopyMap_id]
  exact (Function.Bijective.of_comp_iff _ h).1 (e.symm ▸ Function.bijective_id)

/-- A class killed by a map factors through the cone of the map. -/
theorem exists_factor_borelCofibreInclusion (l : S ⟶ X) (H : BorelHomotopyClasses X T)
    (h : (borelEquivalences G).Q.map l ≫ H =
      (borelEquivalences G).Q.map (trivialBorelMap S T)) :
    ∃ v, (borelEquivalences G).Q.map (borelCofibreInclusion l) ≫ v = H := by
  obtain ⟨X', s, f, hs, hf⟩ := exists_roof H
  have : IsIso (Q.map s) := MorphismProperty.Q_inverts _ _ hs
  obtain ⟨S', t, l', ht, hl⟩ := exists_roof (Q.map l ≫ inv (Q.map s))
  have hc : Q.map (l' ≫ s) = Q.map (t ≫ l) := by
    rw [Functor.map_comp, ← hl, Functor.map_comp]
    simp
  obtain ⟨S'', t', ht', K, h₀, h₁⟩ := exists_homotopic_of_Q_map_eq hc
  have : IsIso (Q.map t) := MorphismProperty.Q_inverts _ _ ht
  have : IsIso (Q.map t') := MorphismProperty.Q_inverts _ _ ht'
  have hn : Q.map (t' ≫ l' ≫ f) = Q.map (trivialBorelMap S'' T) := by
    rw [Functor.map_comp, Functor.map_comp, ← hf, ← Category.assoc (Q.map l'), ← Functor.map_comp,
      hc, Functor.map_comp, Category.assoc, h, ← Functor.map_comp, ← Functor.map_comp]
    exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))
  obtain ⟨S₃, t'', ht'', L, g₀, g₁⟩ := exists_homotopic_of_Q_map_eq hn
  have hK : Q.map (borelPathsEval X 0) = Q.map (borelPathsEval X 1) :=
    borel_Q_map_eq_of_homotopy (𝟙 _) rfl rfl
  have k₀ : ∃ v, Q.map (borelCofibreInclusion (t'' ≫ t' ≫ l')) ≫ v = Q.map (𝟙 X') ≫ Q.map f := by
    refine ⟨Q.map (borelCofibreDesc (t'' ≫ t' ≫ l') f L (g₀.trans ?_) (g₁.trans ?_)), ?_⟩
    · exact congrArg Action.Hom.hom (show t'' ≫ t' ≫ l' ≫ f = (t'' ≫ t' ≫ l') ≫ f by simp)
    · exact Spectrum.Hom.ext rfl
    · rw [← Functor.map_comp, borelCofibreInclusion_desc, CategoryTheory.Functor.map_id,
        Category.id_comp]
  have k₁ := (exists_factor_iff t'' (𝟙 X') (by rw [Category.comp_id]) ht''
    (MorphismProperty.id_mem _ _) (Q.map f)).1 k₀
  rw [← hf] at k₁
  have k₂ := (exists_factor_iff (φ := t' ≫ l') (φ' := (t' ≫ l') ≫ s) (𝟙 S'') s
    (Category.id_comp _).symm
    (MorphismProperty.id_mem _ _) hs H).1 k₁
  have k₃ := (exists_factor_iff (φ := K) (φ' := (t' ≫ l') ≫ s) (𝟙 S'') (borelPathsEval X 0)
    (by rw [Category.id_comp, Category.assoc]; exact Action.Hom.ext h₀)
    (MorphismProperty.id_mem _ _)
    (borelPathsEval_mem X 0) H).2 k₂
  rw [hK] at k₃
  have k₄ := (exists_factor_iff (φ := K) (φ' := (t' ≫ t) ≫ l) (𝟙 S'') (borelPathsEval X 1)
    (by rw [Category.id_comp, Category.assoc]; exact Action.Hom.ext h₁)
    (MorphismProperty.id_mem _ _)
    (borelPathsEval_mem X 1) H).1 k₃
  have htt : borelEquivalences G (t' ≫ t) := MorphismProperty.comp_mem _ _ _ ht' ht
  refine (exists_factor_iff (t' ≫ t) (𝟙 X) (Category.comp_id _) htt
    (MorphismProperty.id_mem _ _) H).1 ?_
  rwa [CategoryTheory.Functor.map_id, Category.id_comp]

/-- The composite with the projection of the fibre is trivial in the homotopy category. -/
theorem Q_borelFibreProjection_comp (φ : A ⟶ B) :
    (borelEquivalences G).Q.map (borelFibreProjection φ ≫ φ) =
      (borelEquivalences G).Q.map (trivialBorelMap (borelFibre φ) B) := by
  let H : borelFibre φ ⟶ borelPaths B :=
    { hom :=
        { app := fun n => ⟨fun p : FibreSpace φ.hom n => p.1.2,
            continuous_snd.comp continuous_subtype_val⟩
          map_base := fun _ => rfl
          comm := fun _ _ _ => rfl }
      comm := fun g => Spectrum.Hom.ext (funext fun _ => ContinuousMap.ext fun _ => rfl) }
  refine (borel_Q_map_eq_of_homotopy H ?_ ?_).symm
  · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
      (show FibreSpace φ.hom n from p).2.1)
  · exact Spectrum.Hom.ext (funext fun n => ContinuousMap.ext fun p =>
      (show FibreSpace φ.hom n from p).2.2)

/-- Composition with a map is one to one into loops to which its cone has one class. -/
private theorem injective_comp_borelLoop (φ : A ⟶ B)
    (hφ : Subsingleton (BorelHomotopyClasses (borelCofibre φ) (borelLoop Y))) :
    Function.Injective fun u : BorelHomotopyClasses B (borelLoop Y) => Q.map φ ≫ u := by
  intro u v (h : Q.map φ ≫ u = Q.map φ ≫ v)
  obtain ⟨B₁, s₁, f₁, hs₁, hu⟩ := exists_roof u
  obtain ⟨B₂, s₂, g, hs₂, hv⟩ := exists_roof (Q.map s₁ ≫ v)
  have : IsIso (Q.map s₁) := MorphismProperty.Q_inverts _ _ hs₁
  have : IsIso (Q.map s₂) := MorphismProperty.Q_inverts _ _ hs₂
  obtain ⟨A', t, φ', ht, hφ'⟩ :=
    exists_roof (Q.map φ ≫ inv (Q.map s₁) ≫ inv (Q.map s₂))
  have : IsIso (Q.map t) := MorphismProperty.Q_inverts _ _ ht
  let d := borelDifference (s₂ ≫ f₁) g
  have hd : Q.map φ ≫ inv (Q.map s₁) ≫ inv (Q.map s₂) ≫ Q.map d =
      Q.map (trivialBorelMap A (borelLoop Y)) := by
    have e : Q.map (φ' ≫ d) = Q.map (trivialBorelMap A' (borelLoop Y)) := by
      rw [comp_borelDifference]
      refine Q_borelDifference_eq_trivial_iff.2 ?_
      rw [Functor.map_comp, Functor.map_comp, Functor.map_comp, ← hu, ← hv, ← hφ']
      simp [h]
    refine (cancel_epi (Q.map t)).1 ?_
    rw [← Category.assoc (Q.map φ), ← Category.assoc _ (inv (Q.map s₂)), ← Category.assoc (Q.map t)]
    rw [show Q.map t ≫ (Q.map φ ≫ inv (Q.map s₁)) ≫ inv (Q.map s₂) = Q.map φ' by
      rw [Category.assoc]; exact hφ', ← Functor.map_comp, ← Functor.map_comp, e]
    exact congrArg Q.map (Action.Hom.ext (Spectrum.Hom.ext rfl))
  obtain ⟨w, hw⟩ := exists_factor_borelCofibreInclusion φ _ hd
  have hd₀ : Q.map d = Q.map (trivialBorelMap B₂ (borelLoop Y)) := by
    refine (cancel_epi (inv (Q.map s₁) ≫ inv (Q.map s₂))).1 ?_
    rw [Category.assoc, ← hw, hφ.elim w (Q.map (trivialBorelMap _ _)), comp_Q_trivialBorelMap,
      comp_Q_trivialBorelMap]
  have he := Q_borelDifference_eq_trivial_iff.1 hd₀
  rw [Functor.map_comp, ← hu, ← hv] at he
  exact (cancel_epi (Q.map s₁)).1 ((cancel_epi (Q.map s₂)).1 he)

/-- Composition with a map is one to one into a target to which its cone has one class. -/
theorem injective_comp_of_subsingleton (φ : A ⟶ B)
    (hφ : Subsingleton (BorelHomotopyClasses (borelCofibre φ) T)) :
    Function.Injective fun u : BorelHomotopyClasses B T =>
      (borelEquivalences G).Q.map φ ≫ u := by
  intro u v (h : Q.map φ ≫ u = Q.map φ ≫ v)
  obtain ⟨Y, ⟨i⟩⟩ := exists_iso_borelLoop T
  have : Subsingleton (BorelHomotopyClasses (borelCofibre φ) (borelLoop Y)) :=
    ⟨fun a b => (cancel_mono i.inv).1 (hφ.elim _ _)⟩
  refine (cancel_mono i.hom).1 (injective_comp_borelLoop φ this ?_)
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ i.hom) h).trans (Category.assoc _ _ _))

end StableHomotopy

end Canon

end
