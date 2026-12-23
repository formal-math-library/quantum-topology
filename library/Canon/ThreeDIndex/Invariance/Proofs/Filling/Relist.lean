/-
A new list of flips on one orbit of two-dimensional cells.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.LayoutStep

/-!
# Layouts with a prescribed list of flips

An equivariant layout stays one when, on the orbit of one two-dimensional cell, its list of flips
is replaced by any other list with the same first and last triangulation.

## Main results

* `SpineCalculus.Filling.exists_relist`
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells

namespace SpineCalculus.Filling

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} {ρ : S.Action G}

/-- The translates of a translate form the orbit of the first set. -/
private theorem exists_image_eq_iff (g : G) (F₀ F : Finset ι) :
    (∃ g' : G, F₀.image (g' • ·) = F.image (g • ·)) ↔ ∃ g' : G, F₀.image (g' • ·) = F := by
  constructor <;> rintro ⟨g', hg'⟩
  · refine ⟨g⁻¹ * g', ?_⟩
    have := congrArg (Finset.image (g⁻¹ • ·)) hg'
    simpa [Finset.image_image, Function.comp_def, mul_smul] using this
  · exact ⟨g * g', by rw [← hg']; simp [Finset.image_image, Function.comp_def, mul_smul]⟩

/-- The group moves cone triangulations. -/
theorem isConeTriangulation_move (g : G) {F : Finset ι} {T : Finset (Finset ι)}
    (h : IsConeTriangulation S.site F T) (ρ : S.Action G) :
    IsConeTriangulation S.site (F.image (g • ·)) (T.image (Finset.image (g • ·))) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› fun a b => Classical.propDecidable (a = b)
  exact h.image (MulAction.toPerm g) (CellFlips.repEquiv ρ g) fun a => (ρ.rep_site g a).symm

/-- **Prescribed lists of flips.** A list of flips between the triangulations induced on a
two-dimensional cell from below and from above is the list of an equivariant layout on the
translates of the cell, the layout being the given one elsewhere. -/
theorem exists_relist {L : Layout ι} (hL : IsLayout S L) (hE : L.IsEquivariant ρ) {F₀ : Finset ι}
    (hF₀ : IsTwoCell S F₀) (n : ℕ) (q : ℕ → Fin 4 → ι) (T : ℕ → Finset (Finset ι))
    (h0 : T 0 = L.stage F₀ 0) (hn : T n = L.stage F₀ (L.len F₀))
    (hT : ∀ j ≤ n, IsConeTriangulation S.site F₀ (T j))
    (hq : ∀ j < n, IsFlip S.site (T j) (T (j + 1)) (q j)) :
    ∃ L' : Layout ι, IsLayout S L' ∧ L'.IsEquivariant ρ ∧
      L'.tri = L.tri ∧ L'.below = L.below ∧ L'.above = L.above ∧
      (∀ g : G, L'.len (F₀.image (g • ·)) = n ∧
        (∀ j i, L'.flip (F₀.image (g • ·)) j i = g • q j i) ∧
        ∀ j, L'.stage (F₀.image (g • ·)) j = (T j).image (Finset.image (g • ·))) ∧
      ∀ F, (∀ g : G, F₀.image (g • ·) ≠ F) →
        L'.len F = L.len F ∧ L'.flip F = L.flip F ∧ L'.stage F = L.stage F := by
  classical
  let L' : Layout ι :=
    { tri := L.tri, below := L.below, above := L.above
      len := fun F => if ∃ g : G, F₀.image (g • ·) = F then n else L.len F
      flip := fun F => if e : ∃ g : G, F₀.image (g • ·) = F then fun j i => e.choose • q j i
        else L.flip F
      stage := fun F => if e : ∃ g : G, F₀.image (g • ·) = F then
          fun j => (T j).image (Finset.image (e.choose • ·))
        else L.stage F }
  have on : ∀ g : G, L'.len (F₀.image (g • ·)) = n ∧
      (∀ j i, L'.flip (F₀.image (g • ·)) j i = g • q j i) ∧
      ∀ j, L'.stage (F₀.image (g • ·)) j = (T j).image (Finset.image (g • ·)) := fun g => by
    have e : ∃ g' : G, F₀.image (g' • ·) = F₀.image (g • ·) := ⟨g, rfl⟩
    have hg : e.choose = g := CellFlips.eq_of_image_eq ρ hF₀ e.choose_spec
    refine ⟨if_pos e, fun j i => ?_, fun j => ?_⟩
    · simp only [L', dif_pos e, hg]
    · simp only [L', dif_pos e, hg]
  have off : ∀ F, (∀ g : G, F₀.image (g • ·) ≠ F) →
      L'.len F = L.len F ∧ L'.flip F = L.flip F ∧ L'.stage F = L.stage F := fun F hF =>
    ⟨if_neg (not_exists.2 hF), dif_neg (not_exists.2 hF), dif_neg (not_exists.2 hF)⟩
  refine ⟨L', ⟨hL.null, hL.tri_isTriangulation, hL.cells, fun F hF => ?_, fun F hF => ?_,
    fun F hF => ?_, fun F hF => ?_⟩, ⟨hE.tri, fun g F hF => ?_, hE.det_pos⟩, rfl, rfl, rfl, on,
    off⟩
  all_goals by_cases e : ∃ g : G, F₀.image (g • ·) = F
  · obtain ⟨g, rfl⟩ := e
    intro j hj
    rw [(on g).2.2 j]
    exact isConeTriangulation_move g (hT j ((on g).1 ▸ hj)) ρ
  · rw [(off F (not_exists.1 e)).1, (off F (not_exists.1 e)).2.2]
    exact hL.isTriangulation F hF
  · obtain ⟨g, rfl⟩ := e
    intro j hj
    rw [(on g).2.2 j, (on g).2.2 (j + 1),
      show L'.flip (F₀.image (g • ·)) j = fun i => g • q j i from funext ((on g).2.1 j)]
    exact CellFlips.isFlip_move ρ g (hq j ((on g).1 ▸ hj))
  · rw [(off F (not_exists.1 e)).1, (off F (not_exists.1 e)).2.1, (off F (not_exists.1 e)).2.2]
    exact hL.isFlip F hF
  · obtain ⟨g, rfl⟩ := e
    rw [(on g).2.2 0, h0, ← (hE.twoCell g F₀ hF₀).2.2.2.2 0]
    exact hL.stage_zero _ hF
  · rw [(off F (not_exists.1 e)).2.2]
    exact hL.stage_zero F hF
  · obtain ⟨g, rfl⟩ := e
    rw [(on g).1, (on g).2.2 n, hn, ← (hE.twoCell g F₀ hF₀).2.2.2.2 (L.len F₀),
      ← (hE.twoCell g F₀ hF₀).2.2.1]
    exact hL.stage_len _ hF
  · rw [(off F (not_exists.1 e)).1, (off F (not_exists.1 e)).2.2]
    exact hL.stage_len F hF
  · obtain ⟨e₁, e₂, -⟩ := hE.twoCell g F hF
    obtain ⟨g', rfl⟩ := e
    have hcomp : (F₀.image (g' • ·)).image (g • ·) = F₀.image ((g * g') • ·) := by
      simp [Finset.image_image, Function.comp_def, mul_smul]
    refine ⟨e₁, e₂, ?_, fun j i => ?_, fun j => ?_⟩
    · rw [hcomp, (on _).1, (on _).1]
    · rw [hcomp, (on _).2.1, (on _).2.1, mul_smul]
    · rw [hcomp, (on _).2.2, (on _).2.2, Finset.image_image]
      simp [Finset.image_image, Function.comp_def, mul_smul]
  · obtain ⟨e₁, e₂, e₃, e₄, e₅⟩ := hE.twoCell g F hF
    have e' := off _ (not_exists.1 (mt (exists_image_eq_iff g F₀ F).1 e))
    obtain ⟨f₁, f₂, f₃⟩ := off F (not_exists.1 e)
    exact ⟨e₁, e₂, by rw [e'.1, f₁, e₃], fun j i => by rw [e'.2.1, f₂, e₄],
      fun j => by rw [e'.2.2, f₃, e₅]⟩

end SpineCalculus.Filling

end
