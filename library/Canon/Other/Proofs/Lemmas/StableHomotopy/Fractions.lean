import Canon.Other.Proofs.Lemmas.Category.HomotopyFractions
import Canon.Other.Proofs.Lemmas.StableHomotopy.MapHomotopy
import Canon.Other.Proofs.Lemmas.StableHomotopy.PullbackSquare

/-!
# Right fractions in the stable homotopy category

Homotopy pullbacks complete cospans with a stable equivalence to squares that commute up to
homotopy. So every morphism of the stable homotopy category is a right fraction of honest maps,
and honest maps with one class are homotopic after precomposition with a stable equivalence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

open CategoryTheory

instance : stableEquivalences.IsMultiplicative where
  id_mem E k := by
    rw [Spectrum.stableHomotopyMap_id]
    exact Function.bijective_id
  comp_mem f g hf hg k := by
    rw [Spectrum.stableHomotopyMap_comp]
    exact (hg k).comp (hf k)

namespace Spectrum

variable {X Y Z : Spectrum}

/-- Homotopic maps induce one map on stable homotopy. -/
theorem AreHomotopicMaps.stableHomotopyMap_eq {φ ψ : X ⟶ Y} (h : AreHomotopicMaps φ ψ) (k : ℤ) :
    stableHomotopyMap φ k = stableHomotopyMap ψ k := by
  obtain ⟨H, h₀, h₁⟩ := h
  funext c
  simpa only [inducedMap_Q] using congrArg (fun u => inducedMap u k c)
    (Q_map_eq_of_homotopy H h₀ h₁)

/-- A right inverse of a stable equivalence is one. -/
theorem mem_of_comp_eq_id {d : X ⟶ Y} {p : Y ⟶ X} (h : d ≫ p = 𝟙 X)
    (hp : stableEquivalences p) : stableEquivalences d := by
  intro k
  have e : stableHomotopyMap p k ∘ stableHomotopyMap d k = id := by
    rw [← stableHomotopyMap_comp, h, stableHomotopyMap_id]
  exact ⟨Function.Injective.of_comp (e ▸ Function.injective_id),
    fun c => ⟨stableHomotopyMap p k c, (hp k).1 (congrFun e _)⟩⟩

/-- Every cospan with a stable equivalence is completed to a square commuting up to homotopy with
a stable equivalence opposite to it. -/
theorem exists_homotopic_square (f : X ⟶ Z) (s : Y ⟶ Z) (hs : stableEquivalences s) :
    ∃ (X' : Spectrum) (s' : X' ⟶ X) (f' : X' ⟶ Y), stableEquivalences s' ∧
      AreHomotopicMaps (s' ≫ f) (f' ≫ s) :=
  ⟨_, pullbackFst f s, pullbackSnd f s, pullbackFst_mem f hs,
    ⟨pullbackHomotopy f s, pullbackHomotopy_zero f s, pullbackHomotopy_one f s⟩⟩

/-- Every morphism of the stable homotopy category is a right fraction of maps of spectra. -/
theorem exists_roof (u : HomotopyClasses X Y) :
    ∃ (X' : Spectrum) (s : X' ⟶ X) (f : X' ⟶ Y), stableEquivalences s ∧
      stableEquivalences.Q.map s ≫ u = stableEquivalences.Q.map f :=
  exists_rightFraction_of_squares stableEquivalences
    (fun ⦃E F⦄ => AreHomotopicMaps (E := E) (F := F))
    (fun ⟨H, h₀, h₁⟩ => Q_map_eq_of_homotopy H h₀ h₁) exists_homotopic_square u

/-- Maps of spectra with one class in the stable homotopy category are homotopic after
precomposition with a stable equivalence. -/
theorem exists_homotopic_of_Q_map_eq {f g : X ⟶ Y}
    (h : stableEquivalences.Q.map f = stableEquivalences.Q.map g) :
    ∃ (X' : Spectrum) (s : X' ⟶ X), stableEquivalences s ∧
      AreHomotopicMaps (s ≫ f) (s ≫ g) := by
  refine exists_rel_comp_of_Q_map_eq stableEquivalences
    (fun ⦃E F⦄ => AreHomotopicMaps (E := E) (F := F))
    (fun h hf k => (AreHomotopicMaps.stableHomotopyMap_eq h k) ▸ hf k) exists_homotopic_square
    ?_ h
  rintro A B D a b s hs ⟨H, h₀, h₁⟩
  let d : B ⟶ pullbackSquare s s := pullbackLift s s (𝟙 B) (𝟙 B) (s ≫ D.constPaths) rfl rfl
  have hd : stableEquivalences d := mem_of_comp_eq_id rfl (pullbackFst_mem s hs)
  obtain ⟨A', t, v, ht, hr⟩ := exists_homotopic_square (pullbackLift s s a b H h₀ h₁) d hd
  have h₁' : AreHomotopicMaps (t ≫ a) v := hr.comp_right (pullbackFst s s)
  have h₂' : AreHomotopicMaps (t ≫ b) v := hr.comp_right (pullbackSnd s s)
  exact ⟨A', t, ht, h₁'.trans h₂'.symm⟩

end Spectrum

end StableHomotopy

end Canon

end
