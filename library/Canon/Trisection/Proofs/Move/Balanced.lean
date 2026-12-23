/-
Balanced diagrams.
-/
import Canon.Lemmas.HandleCalculus.Proofs.AdaptedBall.Replace
import Canon.Lemmas.HandleCalculus.Proofs.Diagram.Assembly
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Existence
import Canon.Lemmas.HandleCalculus.Proofs.Trisection.Sum.Sum
import Canon.Lemmas.HandleCalculus.StabilisingTrisection.Trisection

/-!
# Balanced diagrams

A trisection has a stabilisation of each of the three types, which raises that parameter by one.
Raising the smaller parameters to the largest one makes the parameters equal, so every closed
connected oriented 4-manifold has a balanced diagram.

## Main results

* `HandleCalculus.IsTrisection.exists_isStabilisation`: stabilisations of each type.
* `HandleCalculus.exists_balanced_diagram`: balanced diagrams exist.
-/

open Set Function Manifold Module
open scoped Topology ContDiff Manifold

noncomputable section

namespace HandleCalculus

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M] {g : ℕ} {k : Fin 3 → ℕ} {T : Fin 3 → Set M}

/-- A trisection has a stabilisation of a given type. -/
theorem IsTrisection.exists_isStabilisationOfType
    (o : Manifold.Orientation (𝓡 4) M) (hT : IsTrisection g k T) (i : Fin 3) :
    ∃ T', IsStabilisationOfType o i T T' ∧ IsTrisection (g + 1) (k + Pi.single i 1) T' := by
  obtain ⟨T₀, ψ₁, h₀, hψ₁⟩ := Stabilising.exists_isTrisection_single i
  obtain ⟨ψ, hψ, -, -, hψo⟩ :=
    hψ₁.exists_positive (-Manifold.sphereOrientation 4) stdOrientation
  obtain ⟨K, hK, hKi, hKr, hKψ⟩ := exists_complementEmbedding hψ.2.1 hψ.1.injective hψo
  obtain ⟨x, hx⟩ := hT.isLocallyTrisected.isConnected.nonempty
  obtain ⟨φ, hφ, -, -, hφo⟩ :=
    hT.isLocallyTrisected.exists_chart_subset o stdOrientation hx (O := univ) Filter.univ_mem
  obtain ⟨j, j₀, hd, -⟩ := exists_sumData_localReplace hφ hψ hφo hψo hK hKi hKr hKψ
  exact ⟨_, ⟨T₀, φ, ψ, j, j₀, h₀, hd⟩, hd.isTrisection hT h₀⟩

/-- **A trisection has a stabilisation of each type.** -/
theorem IsTrisection.exists_isStabilisation
    (o : Manifold.Orientation (𝓡 4) M) (hT : IsTrisection g k T) (i : Fin 3) :
    ∃ T', IsStabilisation o T T' ∧ IsTrisection (g + 1) (k + Pi.single i 1) T' := by
  obtain ⟨T', h, hT'⟩ := hT.exists_isStabilisationOfType o i
  exact ⟨T', isStabilisation_iff_exists_type.2 ⟨i, h⟩, hT'⟩

/-- **A trisection stabilises to one with equal parameters.** -/
theorem IsTrisection.exists_balanced
    (o : Manifold.Orientation (𝓡 4) M) (hT : IsTrisection g k T) :
    ∃ (g' k₀ : ℕ) (T' : Fin 3 → Set M),
      Relation.ReflTransGen (IsStabilisation o) T T' ∧ IsTrisection g' (fun _ => k₀) T' := by
  suffices key : ∀ (m n g : ℕ) (k : Fin 3 → ℕ) (T : Fin 3 → Set M), (∀ c, k c ≤ m) →
      ∑ c, (m - k c) = n → IsTrisection g k T → ∃ (g' k₀ : ℕ) (T' : Fin 3 → Set M),
        Relation.ReflTransGen (IsStabilisation o) T T' ∧ IsTrisection g' (fun _ => k₀) T' from
    key ((Finset.univ : Finset (Fin 3)).sup k) _ g k T
      (fun c => Finset.le_sup (Finset.mem_univ c)) rfl hT
  intro m n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro g k T hle hn hT
    by_cases hall : ∀ c, k c = m
    · exact ⟨g, m, T, .refl, by simpa only [← funext hall] using hT⟩
    push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hlt : k i < m := lt_of_le_of_ne (hle i) hi
    obtain ⟨T', hs, hT'⟩ := hT.exists_isStabilisation o i
    set k' : Fin 3 → ℕ := k + Pi.single i 1 with hk'
    have hk : ∀ c, k' c = k c + if c = i then 1 else 0 := fun c => by
      simp [hk', Pi.single_apply]
    have hle' : ∀ c, k' c ≤ m := fun c => by
      have := hle c
      rw [hk]
      split_ifs with hc
      · subst hc; omega
      · omega
    obtain ⟨g', k₀, U, hU, hU'⟩ := ih (∑ c, (m - k' c))
      (hn ▸ Finset.sum_lt_sum (fun c _ => by rw [hk]; omega)
        ⟨i, Finset.mem_univ i, by rw [hk, if_pos rfl]; omega⟩) _ _ _ hle' rfl hT'
    exact ⟨g', k₀, U, hU.head hs, hU'⟩

end HandleCalculus

namespace Trisection

/-- **Every closed connected oriented 4-manifold has a balanced diagram.** -/
theorem _root_.HandleCalculus.exists_balanced_diagram (X : Manifold.OrientedManifold.{0} (𝓡 4))
    [CompactSpace X.carrier] [ConnectedSpace X.carrier] :
    ∃ T : Diagram, T.k 0 = T.k 1 ∧ T.k 1 = T.k 2 ∧ IsDiagramOf T X := by
  obtain ⟨g, k, T, hT⟩ := HandleCalculus.Trisect.exists_isTrisection_oriented X
  obtain ⟨g', k₀, T', -, hT'⟩ := hT.exists_balanced X.orientation
  obtain ⟨D, -, hk, hD⟩ := hT'.exists_diagram
  exact ⟨D, by rw [hk], by rw [hk], hD⟩

end Trisection
