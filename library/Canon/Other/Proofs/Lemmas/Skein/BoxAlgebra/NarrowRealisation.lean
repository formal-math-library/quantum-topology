import Canon.Other.Proofs.Lemmas.Skein.BoxAlgebra.Realisation

/-!
# Matchings that turn back are realised with a narrow level

A matching other than the identity ends in a cap over a cup. So at a flat row it is realised by a
link that on some level of the box runs straight at two strands fewer than the row.

## Main results

* `Canon.PlanarMatching.exists_eq_comp_capCup`
* `Canon.Skein.BoxAlgebra.IsFlatOver.unique`
* `Canon.Skein.BoxAlgebra.IsFlatRow.exists_realises_narrow`
-/

noncomputable section

open Set Filter Function Bundle Topology
open scoped Manifold ContDiff

namespace Canon

open TL in
/-- A matching other than the identity ends in a cap over a cup. -/
theorem PlanarMatching.exists_eq_comp_capCup {n : ℕ} {D : PlanarMatching n n}
    (hD : D ≠ PlanarMatching.id n) :
    ∃ (D' : PlanarMatching n n) (i : Fin (n - 1)), D = D'.comp (PlanarMatching.capCup i) := by
  suffices H : ∀ z ∈ Submonoid.closure (range (e (1 : ℤ) (n := n))), ∃ D₁ : PlanarMatching n n,
      z = diagram (1 : ℤ) D₁ ∧ (D₁ = PlanarMatching.id n ∨
        ∃ (D' : PlanarMatching n n) (i : Fin (n - 1)),
          D₁ = D'.comp (PlanarMatching.capCup i)) by
    obtain ⟨D₁, hD₁, h⟩ := H _ (diagram_mem_closure_range_e (1 : ℤ) D)
    obtain rfl : D = D₁ := (basis (1 : ℤ) n n).injective (by simpa using hD₁)
    exact h.resolve_left hD
  intro z hz
  induction hz using Submonoid.closure_induction_left with
  | one => exact ⟨_, (diagram_id (1 : ℤ) n).symm, .inl rfl⟩
  | mul_left a ha b _ hb =>
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨D₁, rfl, -⟩ := hb
    exact ⟨D₁.comp (PlanarMatching.capCup i), by rw [e, diagram_mul, one_pow, one_smul],
      .inr ⟨D₁, i, rfl⟩⟩

namespace Skein.BoxAlgebra

open LineKink (Space framed)
open Encircling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H' M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {p : M → F} {W : FibreWindow I o p}
  {C : Set (TangentBundle J M)} {N : ℕ} {x : Fin N → ℝ} {L : FramedLink J M}
  {S S' : Set (ℝ × ℝ)}

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] [T2Space M] in
/-- A link is flat over a window along one set only. -/
lemma IsFlatOver.unique (h : IsFlatOver W L S) (h' : IsFlatOver W L S') : S = S' := by
  have key : ∀ {A B : Set (ℝ × ℝ)}, IsFlatOver W L A → IsFlatOver W L B → A ⊆ B :=
    fun {A B} hA hB z hz => by
      obtain ⟨q, hq, e⟩ := hB.over.subset (hA.over.symm.subset
        (mem_image_of_mem _ (mem_planarLift_iff.2 ⟨z, hz, rfl⟩)))
      obtain ⟨w, hw, rfl⟩ := mem_planarLift_iff.1 hq
      have e' := congrArg planeProj (W.isPositiveEmbedding.1.injective
        (show W.space (flatPt w) = W.space (flatPt z) from congrArg TotalSpace.proj e))
      rw [planeProj_flatPt, planeProj_flatPt] at e'
      exact e' ▸ hw
  exact (key h h').antisymm (key h' h)

omit [FiniteDimensional ℝ E] [IsManifold I ∞ F] in
/-- **A narrow level.** A matching other than the identity is realised at a flat row by a link
that runs straight at two strands fewer on some level of the box. -/
theorem IsFlatRow.exists_realises_narrow (hp : IsLineFibred I J p) (h : IsFlatRow W C x)
    {D : PlanarMatching N N} (hD : D ≠ PlanarMatching.id N) :
    ∃ (c : ℕ) (L : FramedLink J M) (S : Set (ℝ × ℝ)) (l w : ℝ) (m : ℕ) (y : Fin m → ℝ),
      m + 2 = N ∧ Injective y ∧ (∀ j, |y j| < 1) ∧ 0 < w ∧ |l| + w < 1 ∧
        Realises W C x D c L ∧ IsFlatOver W L S ∧
        ∀ z : ℝ × ℝ, |z.2 - l| < w → (z ∈ S ↔ ∃ j, z.1 = y j) := by
  obtain ⟨D', i, rfl⟩ := PlanarMatching.exists_eq_comp_capCup hD
  obtain ⟨W₁, C₁, -, -, h₁, -, -, H⟩ := h.exists_stack_halves hp
  obtain ⟨c₁, L₁, hL₁⟩ := h₁.exists_realises hp D'
  obtain ⟨W₂, C₂, hW₂, h₂, -, H₂⟩ := H D' c₁ L₁ hL₁
  obtain ⟨c₂, L₂, S₂, l, w, m, y, hm, hyi, hy, hw, hlw, hL₂, hS₂, hlev⟩ :=
    h₂.exists_realises_capCup_narrow hp i
  have hreal := H₂ _ c₂ L₂ hL₂
  obtain ⟨T, -, -, hS, -⟩ := hreal.exists_isFlatOver hp h
  have hpre : Prod.map id upperLevel ⁻¹' (T ∪ rowTails x) = S₂ := (hS.sub hW₂).unique hS₂
  have hk : StrictMono upperLevel := strictMono_of_deriv_pos deriv_upperLevel_pos
  obtain ⟨hl1, hl2⟩ : -1 < l - w ∧ l + w < 1 :=
    ⟨by linarith [neg_abs_le l], by linarith [le_abs_self l]⟩
  set a := upperLevel (l - w)
  set b := upperLevel (l + w)
  have hab : a < b := hk (by linarith)
  have hb : b < 1 := by rw [← upperLevel_one]; exact hk hl2
  refine ⟨_, L₂, _, (a + b) / 2, (b - a) / 2, m, y, hm, hyi, hy, by linarith, ?_, hreal, hS,
    fun z hz => ?_⟩
  · rw [abs_of_pos (by linarith [upperLevel_pos (l - w)] : 0 < (a + b) / 2)]
    linarith
  obtain ⟨hz1, hz2⟩ := _root_.abs_lt.1 hz
  obtain ⟨u, hu, e⟩ := intermediate_value_Ioo (show l - w ≤ l + w by linarith)
    contDiff_upperLevel.continuous.continuousOn
    (show z.2 ∈ Ioo (upperLevel (l - w)) (upperLevel (l + w)) from
      ⟨by linarith, by linarith⟩)
  have hmap : Prod.map id upperLevel (z.1, u) = z := Prod.ext rfl e
  rw [← hmap, show Prod.map id upperLevel (z.1, u) ∈ T ∪ rowTails x ↔ (z.1, u) ∈ S₂ by
    rw [← hpre, mem_preimage]]
  exact hlev _ (_root_.abs_lt.2 ⟨by linarith [hu.1], by linarith [hu.2]⟩)

end Skein.BoxAlgebra

end Canon

end
