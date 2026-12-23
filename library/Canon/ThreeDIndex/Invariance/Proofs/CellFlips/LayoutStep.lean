/-
Layouts after a flip in one orbit of cells.
-/
import Canon.ThreeDIndex.Invariance.Proofs.CellFlips.Steps
import Canon.ThreeDIndex.Invariance.Proofs.Cells.Layouts
import Canon.ThreeDIndex.Invariance.Proofs.Filling.Moved

/-!
# Layouts after a flip of cells

When the triangulation of one orbit of cells changes and no trace on a two-dimensional cell does,
the flips of an equivariant layout still fit.  When the trace on one orbit of two-dimensional
cells changes by one flip, that flip is inserted at the end next to the changed cell.

## Main definitions

* `SpineCalculus.CellFlips.IsTriStep`: triangulations changed on one orbit of cells.
* `SpineCalculus.CellFlips.insertBottom`, `SpineCalculus.CellFlips.insertTop`: the layouts.

## Main results

* `SpineCalculus.CellFlips.IsTriStep.isLayout`, `isLayout_insertBottom`, `isLayout_insertTop`.
* `SpineCalculus.CellFlips.IsTwoTwo.symm`
-/

noncomputable section

open Hyperbolic Hyperbolic.SiteCells SpineCalculus.Filling SpineCalculus.EpsteinPenner
open scoped Classical Pointwise

namespace SpineCalculus.CellFlips

/-- The old triangles of the shifted quadrilateral are the new ones. -/
theorem oldPair_shift {ι : Type*} [DecidableEq ι] (q : Fin 4 → ι) :
    oldPair (fun i => q (i + 1)) = newPair q := by
  rw [newPair, Finset.pair_comm, Finset.insert_comm (q 0), Finset.pair_comm (q 0)]
  rfl

/-- The new triangles of the shifted quadrilateral are the old ones. -/
theorem newPair_shift {ι : Type*} [DecidableEq ι] (q : Fin 4 → ι) :
    newPair (fun i => q (i + 1)) = oldPair q := by
  have rot : ∀ a b c : ι, ({a, b, c} : Finset ι) = {b, c, a} := fun a b c => by
    ext
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  rw [oldPair, rot (q 0) (q 1) (q 2), rot (q 0) (q 2) (q 3)]
  rfl

/-- A flip of two diagonals can be undone. -/
theorem IsTwoTwo.symm {ι V : Type*} [DecidableEq ι] [AddCommGroup V] [Module ℝ V] {w : ι → V}
    {A Q : Finset ι} {q : Fin 4 → ι} {T T' : Finset (Finset ι)} (hf : IsTwoTwo w A q Q T T') :
    IsTwoTwo w A (fun i => q (i + 1)) Q T' T := by
  have e1 := oldPair_shift q
  have e2 := newPair_shift q
  refine ⟨hf.injective.comp (add_left_injective (1 : Fin 4)), ?_, ?_, ?_⟩
  · obtain ⟨α, β, γ, hα, hβ, hγ, h⟩ := hf.ratio
    refine ⟨β / α, γ / α, 1 / α, div_pos hβ hα, div_pos hγ hα, one_div_pos.2 hα, ?_⟩
    show w (q 0) = (β / α) • w (q 1) - (γ / α) • w (q 2) + (1 / α) • w (q 3)
    apply smul_right_injective V hα.ne'
    have h' : α • w (q 0) = w (q 3) + β • w (q 1) - γ • w (q 2) := by rw [h]; abel
    simp only [smul_add, smul_sub, smul_smul, mul_div_cancel₀ _ hα.ne', one_smul]
    rw [h']
    abel
  · obtain ⟨φ, hφ, h⟩ := hf.apexes
    exact ⟨φ, fun i => hφ _, h⟩
  · obtain ⟨s, h1, h2, h3, h4⟩ := hf.rest
    exact ⟨s, e1.symm ▸ h2, e2.symm ▸ h1, e1.symm ▸ h4, e2.symm ▸ h3⟩

variable {ι G : Type*} [DecidableEq ι] [Group G] [MulAction G ι] {S : Sites ι} (ρ : S.Action G)

/-- An element as a linear automorphism of the cone. -/
def repEquiv (g : G) : Space ≃ₗ[ℝ] Space :=
  LinearEquiv.ofLinearMap (ρ.rep g) (ρ.rep g⁻¹)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl)
    (by rw [← Module.End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]; rfl)

include ρ

/-- The group moves traces. -/
theorem faceTrace_move (g : G) (F : Finset ι) (T : Finset (Finset ι)) :
    faceTrace S.site (F.image (g • ·)) (T.image (Finset.image (g • ·))) =
      (faceTrace S.site F T).image (Finset.image (g • ·)) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› fun a b => Classical.propDecidable (a = b)
  exact Filling.faceTrace_image (w := S.site) (MulAction.toPerm g) (repEquiv ρ g)
    (fun a => (ρ.rep_site g a).symm) F T

/-- The group moves flips. -/
theorem isFlip_move (g : G) {T T' : Finset (Finset ι)} {q : Fin 4 → ι}
    (h : IsFlip S.site T T' q) :
    IsFlip S.site (T.image (Finset.image (g • ·))) (T'.image (Finset.image (g • ·)))
      (fun i => g • q i) := by
  obtain rfl := Subsingleton.elim ‹DecidableEq ι› fun a b => Classical.propDecidable (a = b)
  exact Filling.IsFlip.image (MulAction.toPerm g) (repEquiv ρ g) (fun a => (ρ.rep_site g a).symm) h

/-- Only one element carries a two-dimensional cell to another. -/
theorem eq_of_image_eq {F : Finset ι} (hF : IsTwoCell S F) {g g' : G}
    (h : F.image (g • ·) = F.image (g' • ·)) : g = g' := by
  obtain ⟨-, -, -, -, -, -, h3⟩ := hF
  refine (inv_mul_eq_one.1 (ρ.eq_one_of_smul_eq (A := F) (by omega) ?_))
  rw [mul_smul, Finset.smul_finset_def (a := g'), ← h, ← Finset.smul_finset_def, inv_smul_smul]

variable (L : Layout ι) (tri' : Finset ι → Finset (Finset ι))

/-- The triangulations `tri'` are those of the layout outside the orbit of the cell `A`. -/
structure IsTriStep (A : Finset ι) : Prop where
  cell : IsCellSet S A
  tri_isTriangulation : ∀ B, IsCellSet S B → IsConeTriangulation S.site B (tri' B)
  tri_eq : ∀ B, IsCellSet S B → (∀ g : G, A.image (g • ·) ≠ B) → tri' B = L.tri B
  tri_move : ∀ (g : G) B, IsCellSet S B →
    tri' (B.image (g • ·)) = (tri' B).image (Finset.image (g • ·))

omit ρ

/-- The layout with `q` as first flip on the orbit of `F₀`. -/
def insertBottom (F₀ : Finset ι) (q : Fin 4 → ι) : Layout ι where
  tri := tri'
  below := L.below
  above := L.above
  len F := if ∃ g : G, F₀.image (g • ·) = F then L.len F + 1 else L.len F
  flip F
    | 0 => if e : ∃ g : G, F₀.image (g • ·) = F then fun i => e.choose • q i else L.flip F 0
    | j + 1 => if ∃ g : G, F₀.image (g • ·) = F then L.flip F j else L.flip F (j + 1)
  stage F
    | 0 => if ∃ g : G, F₀.image (g • ·) = F then faceTrace S.site F (tri' (L.below F))
        else L.stage F 0
    | j + 1 => if ∃ g : G, F₀.image (g • ·) = F then L.stage F j else L.stage F (j + 1)

/-- The layout with `q` as last flip on the orbit of `F₀`. -/
def insertTop (F₀ : Finset ι) (q : Fin 4 → ι) : Layout ι where
  tri := tri'
  below := L.below
  above := L.above
  len F := if ∃ g : G, F₀.image (g • ·) = F then L.len F + 1 else L.len F
  flip F j := if e : (∃ g : G, F₀.image (g • ·) = F) ∧ j = L.len F then fun i => e.1.choose • q i
    else L.flip F j
  stage F j := if (∃ g : G, F₀.image (g • ·) = F) ∧ j = L.len F + 1 then
      faceTrace S.site F (tri' (L.above F))
    else L.stage F j

variable {ρ L tri'} {A F₀ F B : Finset ι} {q : Fin 4 → ι}

include ρ

/-- The new flip at a moved two-dimensional cell. -/
theorem flip_choose (hF₀ : IsTwoCell S F₀) {g : G} (e : ∃ g' : G, F₀.image (g' • ·) =
    F₀.image (g • ·)) : (fun i => e.choose • q i) = fun i => g • q i := by
  rw [eq_of_image_eq ρ hF₀ e.choose_spec]

/-- A cell keeps its trace unless its part in the changed orbit changes it. -/
theorem IsTriStep.faceTrace_eq (h : IsTriStep (S := S) (G := G) L tri' A) (hE : L.IsEquivariant ρ)
    (hB : IsCellSet S B)
    (hloc : ∀ g : G, A.image (g • ·) = B →
      faceTrace S.site (F.image (g⁻¹ • ·)) (tri' A) =
        faceTrace S.site (F.image (g⁻¹ • ·)) (L.tri A)) :
    faceTrace S.site F (tri' B) = faceTrace S.site F (L.tri B) := by
  by_cases e : ∃ g : G, A.image (g • ·) = B
  · obtain ⟨g, rfl⟩ := e
    have e' : F = (F.image (g⁻¹ • ·)).image (g • ·) := by
      simp [Finset.image_image, Function.comp_def]
    rw [e', h.tri_move g A h.cell, hE.tri g A h.cell, faceTrace_move ρ, faceTrace_move ρ,
      hloc g rfl]
  · rw [h.tri_eq B hB (not_exists.1 e)]

/-- The pulled back facet is a facet of the changed cell. -/
theorem isTwoCell_pull (hF : IsTwoCell S F) (hFB : F ⊆ B) {g : G} (hg : A.image (g • ·) = B) :
    IsTwoCell S (F.image (g⁻¹ • ·)) ∧ F.image (g⁻¹ • ·) ⊆ A := by
  refine ⟨Filling.isTwoCell_image ρ hF g⁻¹, fun x hx => ?_⟩
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.1 hx
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.1 (hg.symm ▸ hFB hy)
  rwa [inv_smul_smul]

variable (hL : IsLayout S L) (hE : L.IsEquivariant ρ) (hstep : IsTriStep (S := S) (G := G) L tri' A)
include hL hE hstep

/-- **Without a change of traces the flips still fit.** -/
theorem IsTriStep.isLayout (hloc : ∀ F, IsTwoCell S F → F ⊆ A →
    faceTrace S.site F (tri' A) = faceTrace S.site F (L.tri A)) :
    IsLayout S { L with tri := tri' } ∧ ({ L with tri := tri' } : Layout ι).IsEquivariant ρ := by
  have key : ∀ F B, IsTwoCell S F → IsCellSet S B → F ⊆ B →
      faceTrace S.site F (tri' B) = faceTrace S.site F (L.tri B) := fun F B hF hB hFB =>
    hstep.faceTrace_eq hE hB fun g hg =>
      hloc _ (isTwoCell_pull (ρ := ρ) hF hFB hg).1 (isTwoCell_pull (ρ := ρ) hF hFB hg).2
  refine ⟨⟨hL.null, hstep.tri_isTriangulation, hL.cells, hL.isTriangulation, hL.isFlip,
    fun F hF => ?_, fun F hF => ?_⟩, ⟨hstep.tri_move, hE.twoCell, hE.det_pos⟩⟩
  · exact (hL.stage_zero F hF).trans
      (key F _ hF (hL.cells F hF).1 (hL.twoCell_spec hF).1).symm
  · exact (hL.stage_len F hF).trans
      (key F _ hF (hL.cells F hF).2.1 (hL.twoCell_spec hF).2.1).symm

variable (hF₀ : IsTwoCell S F₀)
  (hloc : ∀ F, IsTwoCell S F → F ⊆ A → F ≠ F₀ →
    faceTrace S.site F (tri' A) = faceTrace S.site F (L.tri A))
include hF₀ hloc

omit hL hF₀ in
/-- Off the orbit of the changed facet traces stay. -/
theorem faceTrace_eq_of_forall_ne (hF : IsTwoCell S F) (hB : IsCellSet S B) (hFB : F ⊆ B)
    (hne : ∀ g : G, A.image (g • ·) = B → F₀.image (g • ·) ≠ F) :
    faceTrace S.site F (tri' B) = faceTrace S.site F (L.tri B) :=
  hstep.faceTrace_eq hE hB fun g hg => hloc _ (isTwoCell_pull (ρ := ρ) hF hFB hg).1
    (isTwoCell_pull (ρ := ρ) hF hFB hg).2 fun e => hne g hg (by
      rw [← e]; simp [Finset.image_image, Function.comp_def])

/-- **A changed trace below is bridged by a first flip.** -/
theorem isLayout_insertBottom (hA : L.below F₀ = A)
    (hq : IsFlip S.site (faceTrace S.site F₀ (tri' A)) (faceTrace S.site F₀ (L.tri A)) q) :
    IsLayout S (insertBottom (S := S) (G := G) L tri' F₀ q) ∧
      (insertBottom (S := S) (G := G) L tri' F₀ q).IsEquivariant ρ := by
  have hFA : F₀ ⊆ A := hA ▸ (hL.twoCell_spec hF₀).1
  have hbelow : ∀ g : G, L.below (F₀.image (g • ·)) = A.image (g • ·) := fun g =>
    (hE.twoCell g F₀ hF₀).1.trans (by rw [hA])
  have hkeep : ∀ F, IsTwoCell S F → ∀ B, IsCellSet S B → F ⊆ B →
      ((∃ g : G, F₀.image (g • ·) = F) → B ≠ L.below F) →
      faceTrace S.site F (tri' B) = faceTrace S.site F (L.tri B) :=
    fun F hF B hB hFB hne => faceTrace_eq_of_forall_ne hE hstep hloc hF hB hFB
      fun g hg e => hne ⟨g, e⟩ (by rw [← e, hbelow, hg])
  have htrace : ∀ g : G, faceTrace S.site (F₀.image (g • ·)) (tri' (A.image (g • ·))) =
      (faceTrace S.site F₀ (tri' A)).image (Finset.image (g • ·)) := fun g => by
    rw [hstep.tri_move g A hstep.cell, faceTrace_move ρ]
  refine ⟨⟨hL.null, hstep.tri_isTriangulation, hL.cells, fun F hF j hj => ?_, fun F hF j hj => ?_,
    fun F hF => ?_, fun F hF => ?_⟩, ⟨hstep.tri_move, fun g F hF => ?_, hE.det_pos⟩⟩
  · obtain ⟨h1, h2, hne, hi⟩ := hL.cells F hF
    rcases j with - | j
    · simp only [insertBottom]
      split
      · exact (hstep.tri_isTriangulation _ h1).trace (hL.twoCell_spec hF).1
          (fun a ha => (h1.facetForm_nonneg h2 ha).1) fun a ha =>
          ⟨fun h0 => hi ▸ Finset.mem_inter.2 ⟨ha, (h1.facetForm_nonneg h2 ha).2.1 h0⟩,
            fun hmem => (h1.facetForm_nonneg h2 ha).2.2 ((hL.twoCell_spec hF).2.1 hmem)⟩
      · exact hL.isTriangulation F hF 0 (Nat.zero_le _)
    · simp only [insertBottom] at hj ⊢
      split at hj <;> rename_i e <;> simp only [e, if_true, if_false]
      · exact hL.isTriangulation F hF j (by omega)
      · exact hL.isTriangulation F hF (j + 1) hj
  · simp only [insertBottom] at hj ⊢
    split at hj
    next e =>
      obtain ⟨g, rfl⟩ := e
      have e : ∃ g' : G, F₀.image (g' • ·) = F₀.image (g • ·) := ⟨g, rfl⟩
      rcases j with - | j
      · simp only [if_pos e, dif_pos e, flip_choose (ρ := ρ) hF₀ e]
        rw [hbelow, htrace, hL.stage_zero _ hF, hbelow, hE.tri g A hstep.cell, faceTrace_move ρ]
        exact isFlip_move ρ g hq
      · simp only [if_pos e]
        exact hL.isFlip _ hF j (by omega)
    next e =>
      rcases j with - | j <;> simp only [if_neg e, dif_neg e] <;>
        exact hL.isFlip F hF _ hj
  · simp only [insertBottom]
    split
    · rfl
    next e =>
      exact (hL.stage_zero F hF).trans
        (hkeep F hF _ (hL.cells F hF).1 (hL.twoCell_spec hF).1 fun h => absurd h e).symm
  · have key := (hL.stage_len F hF).trans (hkeep F hF _ (hL.cells F hF).2.1
      (hL.twoCell_spec hF).2.1 fun _ h => (hL.cells F hF).2.2.1 h.symm).symm
    by_cases e : ∃ g : G, F₀.image (g • ·) = F
    · simpa only [insertBottom, if_pos e] using key
    · rcases hn : L.len F with - | n <;> rw [hn] at key <;>
        simpa only [insertBottom, if_neg e, hn] using key
  · obtain ⟨e1, e2, e3, e4, e5⟩ := hE.twoCell g F hF
    have hiff : (∃ g' : G, F₀.image (g' • ·) = F.image (g • ·)) ↔
        ∃ g' : G, F₀.image (g' • ·) = F := by
      constructor <;> rintro ⟨g', hg'⟩
      · exact ⟨g⁻¹ * g', by
          have := congrArg (Finset.image (g⁻¹ • ·)) hg'
          simpa [Finset.image_image, Function.comp_def, mul_smul] using this⟩
      · exact ⟨g * g', by rw [← hg']; simp [Finset.image_image, Function.comp_def, mul_smul]⟩
    refine ⟨e1, e2, ?_, fun j i => ?_, fun j => ?_⟩
    · simp only [insertBottom, hiff, e3]
    · by_cases e : ∃ g' : G, F₀.image (g' • ·) = F
      · obtain ⟨g', rfl⟩ := e
        rcases j with - | j
        · have ea : ∃ a : G, F₀.image (a • ·) = F₀.image ((g * g') • ·) := ⟨_, rfl⟩
          have eb : ∃ a : G, F₀.image (a • ·) = F₀.image (g' • ·) := ⟨_, rfl⟩
          have ec : (F₀.image (g' • ·)).image (g • ·) = F₀.image ((g * g') • ·) := by
            simp [Finset.image_image, Function.comp_def, mul_smul]
          rw [ec]
          dsimp only [insertBottom]
          rw [dif_pos ea, dif_pos eb]
          exact (congrFun (flip_choose (ρ := ρ) hF₀ ea) i).trans ((mul_smul g g' (q i)).trans
            (congrArg (g • ·) (congrFun (flip_choose (ρ := ρ) hF₀ eb) i).symm))
        · simp only [insertBottom, if_pos (hiff.2 ⟨g', rfl⟩),
            if_pos (⟨g', rfl⟩ : ∃ a : G, F₀.image (a • ·) = F₀.image (g' • ·)), e4]
      · rcases j with - | j <;>
          simp only [insertBottom, if_neg e, dif_neg e, if_neg (mt hiff.1 e),
            dif_neg (mt hiff.1 e), e4]
    · rcases j with - | j <;> simp only [insertBottom, hiff, e1, e5]
      · split
        · rw [hstep.tri_move g _ (hL.cells F hF).1, faceTrace_move ρ]
        · rfl
      · split <;> rfl

/-- **A changed trace above is bridged by a last flip.** -/
theorem isLayout_insertTop (hA : L.above F₀ = A)
    (hq : IsFlip S.site (faceTrace S.site F₀ (L.tri A)) (faceTrace S.site F₀ (tri' A)) q) :
    IsLayout S (insertTop (S := S) (G := G) L tri' F₀ q) ∧
      (insertTop (S := S) (G := G) L tri' F₀ q).IsEquivariant ρ := by
  have habove : ∀ g : G, L.above (F₀.image (g • ·)) = A.image (g • ·) := fun g =>
    (hE.twoCell g F₀ hF₀).2.1.trans (by rw [hA])
  have hkeep : ∀ F, IsTwoCell S F → ∀ B, IsCellSet S B → F ⊆ B →
      ((∃ g : G, F₀.image (g • ·) = F) → B ≠ L.above F) →
      faceTrace S.site F (tri' B) = faceTrace S.site F (L.tri B) :=
    fun F hF B hB hFB hne => faceTrace_eq_of_forall_ne hE hstep hloc hF hB hFB
      fun g hg e => hne ⟨g, e⟩ (by rw [← e, habove, hg])
  refine ⟨⟨hL.null, hstep.tri_isTriangulation, hL.cells, fun F hF j hj => ?_, fun F hF j hj => ?_,
    fun F hF => ?_, fun F hF => ?_⟩, ⟨hstep.tri_move, fun g F hF => ?_, hE.det_pos⟩⟩
  · obtain ⟨h1, h2, hne, hi⟩ := hL.cells F hF
    simp only [insertTop] at hj ⊢
    by_cases ej : (∃ g : G, F₀.image (g • ·) = F) ∧ j = L.len F + 1
    · rw [if_pos ej]
      exact (hstep.tri_isTriangulation _ h2).trace (hL.twoCell_spec hF).2.1
        (fun a ha => (h2.facetForm_nonneg h1 ha).1) fun a ha =>
        ⟨fun h0 => hi ▸ Finset.mem_inter.2 ⟨(h2.facetForm_nonneg h1 ha).2.1 h0, ha⟩,
          fun hmem => (h2.facetForm_nonneg h1 ha).2.2 ((hL.twoCell_spec hF).1 hmem)⟩
    · rw [if_neg ej]
      refine hL.isTriangulation F hF j ?_
      split at hj
      next e =>
        rcases Nat.lt_or_ge (L.len F) j with h | h
        · exact absurd ⟨e, by omega⟩ ej
        · exact h
      next => exact hj
  · simp only [insertTop] at hj ⊢
    have hstage : ∀ i ≤ L.len F, ¬((∃ g : G, F₀.image (g • ·) = F) ∧ i = L.len F + 1) :=
      fun i hi h => by omega
    by_cases e : (∃ g : G, F₀.image (g • ·) = F) ∧ j = L.len F
    · obtain ⟨⟨g, rfl⟩, rfl⟩ := e
      have ee : ∃ a : G, F₀.image (a • ·) = F₀.image (g • ·) := ⟨g, rfl⟩
      rw [if_neg (hstage _ le_rfl), dif_pos ⟨ee, rfl⟩, if_pos ⟨ee, rfl⟩]
      rw [show (fun i => (⟨ee, rfl⟩ : _ ∧ L.len (F₀.image (g • ·)) = _).1.choose • q i) =
        fun i => g • q i from flip_choose (ρ := ρ) hF₀ ee]
      rw [hL.stage_len _ hF, habove, hE.tri g A hstep.cell, hstep.tri_move g A hstep.cell,
        faceTrace_move ρ, faceTrace_move ρ]
      exact isFlip_move ρ g hq
    · have hlt : j < L.len F := by
        split at hj
        next h =>
          rcases Nat.lt_or_ge j (L.len F) with h' | h'
          · exact h'
          · exact absurd ⟨h, by omega⟩ e
        next => exact hj
      rw [dif_neg e, if_neg (hstage j hlt.le), if_neg (hstage (j + 1) hlt)]
      exact hL.isFlip F hF j hlt
  · simp only [insertTop]
    rw [if_neg fun h => Nat.succ_ne_zero _ h.2.symm]
    exact (hL.stage_zero F hF).trans (hkeep F hF _ (hL.cells F hF).1 (hL.twoCell_spec hF).1
      fun _ => (hL.cells F hF).2.2.1).symm
  · simp only [insertTop]
    by_cases e : ∃ g : G, F₀.image (g • ·) = F
    · rw [if_pos e, if_pos ⟨e, rfl⟩]
    · rw [if_neg e, if_neg fun h => e h.1]
      exact (hL.stage_len F hF).trans (hkeep F hF _ (hL.cells F hF).2.1
        (hL.twoCell_spec hF).2.1 fun h => absurd h e).symm
  · obtain ⟨e1, e2, e3, e4, e5⟩ := hE.twoCell g F hF
    have hiff : (∃ g' : G, F₀.image (g' • ·) = F.image (g • ·)) ↔
        ∃ g' : G, F₀.image (g' • ·) = F := by
      constructor <;> rintro ⟨g', hg'⟩
      · exact ⟨g⁻¹ * g', by
          have := congrArg (Finset.image (g⁻¹ • ·)) hg'
          simpa [Finset.image_image, Function.comp_def, mul_smul] using this⟩
      · exact ⟨g * g', by rw [← hg']; simp [Finset.image_image, Function.comp_def, mul_smul]⟩
    refine ⟨e1, e2, ?_, fun j i => ?_, fun j => ?_⟩
    · simp only [insertTop, hiff, e3]
    · by_cases e : (∃ g' : G, F₀.image (g' • ·) = F) ∧ j = L.len F
      · obtain ⟨⟨g', rfl⟩, hj⟩ := e
        have ec : (F₀.image (g' • ·)).image (g • ·) = F₀.image ((g * g') • ·) := by
          simp [Finset.image_image, Function.comp_def, mul_smul]
        have ea : (∃ a : G, F₀.image (a • ·) = F₀.image ((g * g') • ·)) ∧
            j = L.len (F₀.image ((g * g') • ·)) := ⟨⟨_, rfl⟩, by rw [← ec, e3, hj]⟩
        have eb : (∃ a : G, F₀.image (a • ·) = F₀.image (g' • ·)) ∧
            j = L.len (F₀.image (g' • ·)) := ⟨⟨_, rfl⟩, hj⟩
        rw [ec]
        dsimp only [insertTop]
        rw [dif_pos ea, dif_pos eb]
        exact (congrFun (flip_choose (ρ := ρ) hF₀ ea.1) i).trans ((mul_smul g g' (q i)).trans
          (congrArg (g • ·) (congrFun (flip_choose (ρ := ρ) hF₀ eb.1) i).symm))
      · have e' : ¬((∃ g' : G, F₀.image (g' • ·) = F.image (g • ·)) ∧
            j = L.len (F.image (g • ·))) := by rwa [hiff, e3]
        simp only [insertTop, dif_neg e, dif_neg e', e4]
    · simp only [insertTop, hiff, e2, e3, e5]
      split
      · rw [hstep.tri_move g _ (hL.cells F hF).2.1, faceTrace_move ρ]
      · rfl

end SpineCalculus.CellFlips

end
