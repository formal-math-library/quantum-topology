import Canon.Other.Proofs.StableHomotopy.Spectrum

/-!
# Representatives of stable homotopy classes

Suspension respects homotopy and commutes with maps of spectra, and a class may be represented
arbitrarily far along the sequence.
-/

noncomputable section

namespace Canon

namespace StableHomotopy

namespace Spectrum

open scoped unitInterval Topology
open CategoryTheory Topology.Homotopy

variable {E F : Spectrum}

/-- Homotopic loops have homotopic suspensions. -/
theorem homotopic_suspendLoop {n m : ℕ} {f g : Ω^ (Fin m) (E.space n) (E.base n)}
    (h : GenLoop.Homotopic f g) : GenLoop.Homotopic (E.suspendLoop f) (E.suspendLoop g) := by
  obtain ⟨H⟩ := h
  refine ⟨⟨⟨⟨fun p => E.structureMap n (p.2 0, H (p.1, Fin.tail p.2)), ?_⟩,
    fun y => ?_, fun y => ?_⟩,
    fun t y hy => ?_⟩⟩
  · have : Continuous fun p : I × (Fin (m + 1) → I) => Fin.tail p.2 :=
      continuous_pi fun i => (continuous_apply i.succ).comp continuous_snd
    exact (map_continuous _).comp
      (((continuous_apply 0).comp continuous_snd).prodMk
        ((map_continuous H).comp (continuous_fst.prodMk this)))
  · change E.structureMap n (y 0, H (0, Fin.tail y)) = E.suspendLoop f y
    rw [H.apply_zero, suspendLoop_apply]; rfl
  · change E.structureMap n (y 0, H (1, Fin.tail y)) = E.suspendLoop g y
    rw [H.apply_one, suspendLoop_apply]; rfl
  · change E.structureMap n (y 0, H (t, Fin.tail y)) = E.suspendLoop f y
    obtain ⟨i, hi⟩ := hy
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [suspendLoop_apply]
      rw [E.structureMap_collapse n _ _ (hi.imp id Or.inl),
        E.structureMap_collapse n _ _ (hi.imp id Or.inl)]
    · exact congrArg (fun z => E.structureMap n (y 0, z)) (H.eq_fst t ⟨j, hi⟩)

/-- The representative obtained by suspending `j` times. -/
def Representative.suspendIter {k : ℤ} : ℕ → E.Representative k → E.Representative k
  | 0, a => a
  | j + 1, a => (suspendIter j a).suspend

/-- The index of an iterated suspension. -/
theorem Representative.index_suspendIter {k : ℤ} :
    ∀ (j : ℕ) (a : E.Representative k), (a.suspendIter j).index = a.index + j
  | 0, _ => rfl
  | j + 1, a => congrArg (· + 1) (index_suspendIter j a)

/-- Suspending first and then iterating is suspending last. -/
theorem Representative.suspendIter_suspend {k : ℤ} :
    ∀ (j : ℕ) (a : E.Representative k), a.suspend.suspendIter j = (a.suspendIter j).suspend
  | 0, _ => rfl
  | j + 1, a => congrArg Representative.suspend (suspendIter_suspend j a)

/-- A representative and its iterated suspensions give the same class. -/
theorem StableHomotopyGroup.mk_suspendIter {k : ℤ} :
    ∀ (j : ℕ) (a : E.Representative k), mk (a.suspendIter j) = mk a
  | 0, _ => rfl
  | j + 1, a => (Quot.sound (Step.suspend _)).symm.trans (mk_suspendIter j a)

/-- Homotopic loops at one stage stay so after suspending. -/
theorem exists_suspendIter_homotopic {k : ℤ} {n m : ℕ} (h : (m : ℤ) = n + k)
    {f g : Ω^ (Fin m) (E.space n) (E.base n)} (H : GenLoop.Homotopic f g) :
    ∀ j : ℕ, ∃ (n' m' : ℕ) (h' : (m' : ℤ) = n' + k)
      (f' g' : Ω^ (Fin m') (E.space n') (E.base n')), GenLoop.Homotopic f' g' ∧
        Representative.suspendIter j (⟨n, m, h, f⟩ : E.Representative k) = ⟨n', m', h', f'⟩ ∧
        Representative.suspendIter j (⟨n, m, h, g⟩ : E.Representative k) = ⟨n', m', h', g'⟩
  | 0 => ⟨n, m, h, f, g, H, rfl, rfl⟩
  | j + 1 => by
      obtain ⟨n', m', h', f', g', H', hf, hg⟩ := exists_suspendIter_homotopic h H j
      exact ⟨n' + 1, m' + 1, by push_cast; omega, _, _, homotopic_suspendLoop H',
        congrArg Representative.suspend hf, congrArg Representative.suspend hg⟩

/-- The image of a representative under a map of spectra. -/
def Representative.map {E F : Spectrum} (φ : E ⟶ F) {k : ℤ} (a : E.Representative k) :
    F.Representative k :=
  ⟨a.index, a.dim, a.dim_eq, mapLoop φ a.loop⟩

/-- Maps of spectra commute with the suspension of loops. -/
theorem mapLoop_suspendLoop {E F : Spectrum} (φ : E ⟶ F) {n m : ℕ}
    (f : Ω^ (Fin m) (E.space n) (E.base n)) :
    mapLoop φ (E.suspendLoop f) = F.suspendLoop (mapLoop φ f) := by
  ext y
  exact φ.comm _ _ _

/-- The image of a suspension is the suspension of the image. -/
theorem Representative.map_suspend {E F : Spectrum} (φ : E ⟶ F) {k : ℤ}
    (a : E.Representative k) : a.suspend.map φ = (a.map φ).suspend := by
  obtain ⟨n, m, h, f⟩ := a
  exact congrArg (fun g => (⟨n + 1, m + 1, by push_cast; omega, g⟩ : F.Representative k))
    (mapLoop_suspendLoop φ f)

/-- The image of an iterated suspension is the iterated suspension of the image. -/
theorem Representative.map_suspendIter {E F : Spectrum} (φ : E ⟶ F) {k : ℤ}
    (a : E.Representative k) : ∀ j, (a.suspendIter j).map φ = (a.map φ).suspendIter j
  | 0 => rfl
  | j + 1 => (map_suspend φ _).trans (congrArg suspend (map_suspendIter φ a j))

/-- The image under a composite is the image of the image. -/
theorem Representative.map_map {E F G : Spectrum} (φ : E ⟶ F) (ψ : F ⟶ G) {k : ℤ}
    (a : E.Representative k) : (a.map φ).map ψ = a.map (φ ≫ ψ) :=
  rfl

end Spectrum

end StableHomotopy

end Canon

end
