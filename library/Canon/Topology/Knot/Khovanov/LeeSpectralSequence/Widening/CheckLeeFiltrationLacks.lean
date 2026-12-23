import Canon.Topology.Knot.Khovanov.LeeSpectralSequence

open CategoryTheory

noncomputable section

universe u

namespace CochainComplex.FiniteFiltration

variable {R : Type u} [CommRing R] {K : CochainComplex (ModuleCat.{u} R) ℤ}

theorem eq_top_of_le (F : K.FiniteFiltration) {a i : ℤ} (ha : ∀ n, F.F a n = ⊤) (hi : i ≤ a) :
    ∀ n, F.F i n = ⊤ := fun n =>
  eq_top_iff.2 ((ha n).ge.trans (F.antitone n hi))

theorem eq_bot_of_le (F : K.FiniteFiltration) {b i : ℤ} (hb : ∀ n, F.F b n = ⊥) (hi : b ≤ i) :
    ∀ n, F.F i n = ⊥ := fun n =>
  eq_bot_iff.2 ((F.antitone n hi).trans (hb n).le)

theorem exists_eq_top_and_eq_bot (F : K.FiniteFiltration) :
    ∃ a b : ℤ, (∀ i n, i ≤ a → F.F i n = ⊤) ∧ (∀ i n, b ≤ i → F.F i n = ⊥) := by
  obtain ⟨a, ha⟩ := F.exists_eq_top
  obtain ⟨b, hb⟩ := F.exists_eq_bot
  exact ⟨a, b, fun i n hi => F.eq_top_of_le ha hi n, fun i n hi => F.eq_bot_of_le hb hi n⟩

theorem exists_eq_of_antitoneOn {a b : ℤ} (hab : a ≤ b) (C : ℤ → (n : ℤ) → Submodule R (K.X n))
    (hd : ∀ i n m, a ≤ i → i ≤ b → ∀ x ∈ C i n, (K.d n m).hom x ∈ C i m)
    (hC : ∀ n, AntitoneOn (fun i => C i n) (Set.Icc a b))
    (ha : ∀ n, C a n = ⊤) (hb : ∀ n, C b n = ⊥) :
    ∃ F : K.FiniteFiltration, (∀ i n, a ≤ i → i ≤ b → F.F i n = C i n) ∧
      (∀ i n, i ≤ a → F.F i n = ⊤) ∧ (∀ i n, b ≤ i → F.F i n = ⊥) := by
  have hmem : ∀ i, max a (min i b) ∈ Set.Icc a b := fun i =>
    ⟨le_max_left _ _, max_le hab (min_le_right _ _)⟩
  let F : K.FiniteFiltration :=
    { F := fun i n => C (max a (min i b)) n
      antitone := fun n i j hij =>
        hC n (hmem i) (hmem j) (max_le_max le_rfl (min_le_min_right b hij))
      d_mem := fun i n m x hx => hd _ n m (hmem i).1 (hmem i).2 x hx
      exists_eq_top := ⟨a, fun n => by
        show C (max a (min a b)) n = ⊤
        rw [min_eq_left hab, max_self, ha n]⟩
      exists_eq_bot := ⟨b, fun n => by
        show C (max a (min b b)) n = ⊥
        rw [min_self, max_eq_right hab, hb n]⟩ }
  refine ⟨F, fun i n hai hib => ?_, fun i n hi => ?_, fun i n hi => ?_⟩
  · show C (max a (min i b)) n = C i n
    rw [min_eq_left hib, max_eq_right hai]
  · show C (max a (min i b)) n = ⊤
    rw [max_eq_left (min_le_of_left_le hi), ha n]
  · show C (max a (min i b)) n = ⊥
    rw [min_eq_right hi, max_eq_right hab, hb n]

end CochainComplex.FiniteFiltration

namespace Khovanov.Lee.LeeCube

theorem qFiltration_crossingUnit {D : Khovanov.PlaneDiagram} (Q : D.KhovanovCube ℚ)
    (L : LeeCube Q.cubeComplex) (i n : ℤ) :
    L.qFiltration D.crossingUnit i n = ⨆ (j : ℤ) (_ : i ≤ j), qGrading ℚ Q.cube.res D.crossingUnit n j :=
  rfl

end Khovanov.Lee.LeeCube

end
