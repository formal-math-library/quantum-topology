import Canon.TangleGeneral.Higher.Proofs.Birth.AcrossKeep
import Canon.TangleGeneral.Higher.Proofs.Birth.AlongMargins
import Canon.TangleGeneral.Higher.Proofs.Birth.FlattenChart

/-!
# The axes of flattened and contracted members are magnified

Where a flattening takes the axis over the span to points with values of a given profile, the
whole chart of a member gives one of the flattened member whose axis is that of the member
magnified across.  Contracting across the axis and cutting down keep this.  So a member contracted
after flattening has, over every point of its axis, the magnification that the margins of the
contraction along the axis ask for.

## Main results

* `TangleGeneral.Higher.IsBirthChart.exists_magnified_flattened`: the flattened member.
* `TangleGeneral.Higher.IsBirthChart.exists_magnified_across`: **the contracted member.**
-/

open Set Filter Function HigherBord HigherTangle
open CobordismGeneral (axisRestriction)
open CobordismGeneral.Generation (axisCross_eq_self)
open scoped ContDiff Topology

noncomputable section

-- The Hessians are valued in a space of linear maps, as in Mathlib's default.
set_option maxSynthPendingDepth 3

namespace TangleGeneral.Higher

variable {k n l : ℕ} {p : Fin (n + 1)} {K K' K₁ : Fin (k + (n + 1)) → ℕ}
  {σ : PBordSimplex 0 (n + 1) (k + (n + 1)) K l} {τ : PBordSimplex 0 (n + 1) (k + (n + 1)) K' l}
  {s : ExtSimplex l} {D : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}

/-- **The whole member after a flattening is magnified on its axis**, where the profile is
reached. -/
theorem IsBirthChart.exists_magnified_flattened
    (g : IsBirthChart (l := 0) p (memberOverPoint σ.M s) D ψ G sg) (hn : 1 ≤ n)
    {e : ℝ × (Fin (l + 1) → ℝ) → ℝ} {Λ : (Fin (l + 1) → ℝ) → ℝ} {b : ℝ → ℝ}
    (hΛ : 0 ≤ Λ s.1) (he : ContDiff ℝ ∞ fun X ↦ e (X, s.1)) (hb : ContDiff ℝ ∞ b)
    (h₃ : ∀ X, 0 < iteratedDeriv 3 b X)
    (hτ : ∀ y, ((0 : Fin 0 → ℝ), y, s) ∈ τ.M ↔ (y, s) ∈ boxFamily τ.I ∧
      ((0 : Fin 0 → ℝ), unflattenMove (axisDir k n) (Fin.last (k + n)) e Λ (y, s.1), s) ∈ σ.M)
    (haxis : ∀ X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      ∃ a ∈ foldPoints σ (X, s),
        b X = a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - e (X, s.1))) :
    ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint τ.M s) dom φ F sh ∧
      IsMagnifiedOn p {X | (Pi.single p X, pointParam) ∈ dom} (1 + Λ s.1) φ F ψ G ∧
      ∀ X, F (Pi.single p X, pointParam) = b X := by
  have hax : ∀ X ∈ Ioo ((τ.I (axisDir k n)).a 0 s) ((τ.I (axisDir k n)).b (Fin.last _) s),
      ∃ a ∈ foldPoints σ (X, s), (a, s) ∈ (univ : Set ((Fin (k + (n + 1)) → ℝ) × ExtSimplex l)) ∧
        b X = a (Fin.last (k + n)) + Λ s.1 * (a (Fin.last (k + n)) - e (X, s.1)) := fun X hX ↦
    (haxis X hX).imp fun a ha ↦ ⟨ha.1, mem_univ _, ha.2⟩
  obtain ⟨W₁, dom', φ', -, hc, hW, hhor⟩ :=
    IsBirthChart.exists_flattened hn hΛ he hb h₃ hτ hax isOpen_univ
      (by simpa using g) fun _ _ _ ↦ mem_univ _
  refine ⟨dom', φ', _, _,
    { hc with mem_iff := fun y o ↦ Iff.trans ⟨fun hy ↦ ?_, fun hy ↦ hy.1⟩ (hc.mem_iff y o) },
    isMagnifiedOn_of_height g hc (fun u _ ↦ hhor (u, pointParam))
      (b := fun X ↦ b X - (1 + Λ s.1) * G (Pi.single p X, pointParam))
      (fun u ↦ by simp [shiftedHeight, flatten, axisRestriction]; ring)
      fun X hX ↦ ⟨?_, hX⟩,
    fun X ↦ by simp [shiftedHeight, flatten, axisRestriction]⟩
  · exact ⟨hy, hW _ hy (mem_univ _)⟩
  · -- over the span the axis of the member is held
    have hy := (hc.mem_iff (φ' (Pi.single p X, pointParam)) (ExtSimplex.vertex 0)).2 ⟨_, hX, rfl⟩
    have hXb := mem_Ioo.2 (τ.subset_box _ hy.1 (axisDir k n))
    simp only [hc.part_axisDir hn hX, Pi.single_eq_same] at hXb
    obtain ⟨a, ha, -⟩ := haxis X hXb
    exact ((mem_foldPoints_iff hn g).1 ha).1

variable {ν : PBordSimplex 0 (n + 1) (k + (n + 1)) K₁ l}
  {J₀ : ∀ i, IntSimplex (K' i) l} {T : (Fin (l + 1) → ℝ) → ℝ} {c : ℝ} {b : ℝ → ℝ}
  {M' : Set (Total 0 (k + (n + 1)) 0)} {D₀ : Set ((Fin (n + 1) → ℝ) × (Fin 1 → ℝ))}
  {ψ₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → Fin (k + (n + 1)) → ℝ}
  {G₀ : (Fin (n + 1) → ℝ) × (Fin 1 → ℝ) → ℝ} {sg₀ : ℝ × (Fin 1 → ℝ) → Fin (n + 1) → ℝ}

/-- **A member contracted across the axis and cut down stays magnified on its axis**, and it
holds only points of the axis of the member, with the same values. -/
theorem IsBirthChart.exists_magnified_across
    (g₀ : IsBirthChart (l := 0) p (memberOverPoint τ.M s) D₀ ψ₀ G₀ sg₀) (hn : 1 ≤ n)
    (hmag : IsMagnifiedOn p {X | (Pi.single p X, pointParam) ∈ D₀} c ψ₀ G₀ ψ G)
    (hν : ν.M = acrossSet p τ.M T J₀ ∩ Prod.snd ⁻¹' boxFamily ν.I) :
    ∃ dom φ F sh, IsBirthChart (l := 0) p (memberOverPoint ν.M s) dom φ F sh ∧
      IsMagnifiedOn p {X | (Pi.single p X, pointParam) ∈ dom} c φ F ψ G ∧
      ∀ X, (Pi.single p X, pointParam) ∈ dom → (Pi.single p X, pointParam) ∈ D₀ ∧
        F (Pi.single p X, pointParam) = G₀ (Pi.single p X, pointParam) := by
  let V : Set ((Fin (k + (n + 1)) → ℝ) × (Fin 1 → ℝ)) :=
    (fun z ↦ euclid 0 (k + (n + 1)) ((0 : Fin 0 → ℝ), z.1)) ⁻¹'
      {v | (fun j ↦ v (Sum.inr j), s) ∈ boxFamily ν.I}
  have hV : IsOpen V := (isOpen_setOf_mem_boxFamily 0 ν.I s).preimage
    ((euclid 0 (k + (n + 1))).continuous.comp (continuous_const.prodMk continuous_fst))
  have h₁ := (g₀.acrossMember (J := J₀) (T := T) hn).inter_open hV
  have h₂ : IsBirthChart (l := 0) p (memberOverPoint ν.M s) _ _ _ sg₀ :=
    { h₁ with mem_iff := fun y o ↦ Iff.trans (by rw [hν]; rfl) (h₁.mem_iff y o) }
  have hdom : ∀ X, (Pi.single p X, pointParam) ∈
      acrossMemberDom p J₀ s (T s.1) D₀ ψ₀ G₀ ∩
        (fun q ↦ (acrossPath p ψ₀ G₀ (T s.1) q, q.2)) ⁻¹' V →
      (Pi.single p X, pointParam) ∈ D₀ := fun X hX ↦ by simpa using hX.1.1.1
  refine ⟨_, _, _, _, h₂, ?_, fun X hX ↦ ⟨hdom X hX,
    congrFun (axisRestriction_acrossHeight g₀.contDiff_height (T s.1) pointParam) X⟩⟩
  exact IsMagnifiedOn.across (fun X hX ↦ hmag X (hdom X hX)) g₀ hdom (T s.1)

end TangleGeneral.Higher
