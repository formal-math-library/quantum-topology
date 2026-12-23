import Canon.TangleGeneral.Higher.Proofs.Birth.Squeeze
import Canon.TangleGeneral.Higher.Proofs.Morse.Centred

/-!
# Cutting down keeps the new points

The part of a tangle over smaller boxes which hold all its horizontal points has the same new
points.  The boxes of the squeeze onto a fold hold them: horizontal points lie on the fold and
their values avoid the intervals of the last time, so lie between the outermost of the moving ones.

## Main results

* `TangleGeneral.Higher.isPoint_cutDown_iff`: the new points are kept.
* `TangleGeneral.Higher.IsFoldFamily.mem_boxFamily_of_isPoint`: the boxes of the squeeze.
-/

open CategoryTheory Opposite Set HigherBord HigherTangle
open CobordismGeneral.Generation (StarProfile)
open TangleGeneral.Labels (LabelledSimplex pathStart)
open TangleGeneral.Continuous

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {V X : Type} [TopologicalSpace V] [TopologicalSpace X]
  {π : C(X, Plane k (n + 1))} {G₀ : MarkCondition k (n + 1) V}
  {d : (Fin (k + (n + 1)) → SimplexCategory)ᵒᵖ} {L : SimplexCategoryᵒᵖ}

section CutDown

variable (z : ((markedTangles π V).obj d).obj L)
  (J : ∀ i, IntSimplex (d.unop i).len L.unop.len)
  (hJ : boxFamily J ⊆ boxFamily (LabelledSimplex.toPBordSimplex z).I)
  (hcut : ∀ i j, ∀ x ∈ (LabelledSimplex.toPBordSimplex z).M, x.2 ∈ boxFamily J →
    (J i).a j x.2.2 ≤ x.2.1 i → x.2.1 i ≤ (J i).b j x.2.2 →
    IsSubmersiveOnAt (n + 1 + L.unop.len)
      (Total.toAmbient '' (LabelledSimplex.toPBordSimplex z).M)
      (cutProj 0 (k + (n + 1)) L.unop.len i) (Submodule.prod ⊤ (simplexDirection L.unop.len))
      x.toAmbient)
  (hkeep : ∀ y s, (horizontalMarking (pathStart (markProj π V))).IsPoint z y s →
    (y, s) ∈ boxFamily J)

include hkeep

/-- **Cutting down to boxes which hold the horizontal points keeps the new points.** -/
theorem isPoint_cutDown_iff (y : Fin (k + (n + 1)) → ℝ) (s : ExtSimplex L.unop.len) :
    (newMarking π G₀).IsPoint (K := d) (L := L)
        ((z : LabelledSimplex (r := 0) (pathStart (markProj π V)) (fun i ↦ (d.unop i).len)
          L.unop.len).cutDown J hJ hcut) y s ↔
      (newMarking π G₀).IsPoint z y s := by
  let σ : LabelledSimplex (r := 0) (pathStart (markProj π V))
    (fun i ↦ (d.unop i).len) L.unop.len := z
  let x : Total 0 (k + (n + 1)) L.unop.len := ((0 : Fin 0 → ℝ), y, s)
  have hvert : x ∈ (σ.cutDown J hJ hcut).M →
      verticalSpace (σ.cutDown J hJ hcut).M x = verticalSpace σ.M x := fun hx ↦
    verticalSpace_inter_box σ.M J hx.2
  have hbad : x ∈ (σ.cutDown J hJ hcut).M →
      (IsBadAt G₀ (simplexMembers (σ.cutDown J hJ hcut) s) (0, y) ↔
        IsBadAt G₀ (simplexMembers σ s) (0, y)) := fun hx ↦ by
    have he := mem_union_simplexMembers (σ.cutDown J hJ hcut) hx
    have he' := mem_union_simplexMembers σ hx.1
    have hU : ∀ᶠ e in nhds ((0 : ℕ → ℝ), y),
        e ∈ (simplexMembers (σ.cutDown J hJ hcut) s).base.union ↔
          e ∈ (simplexMembers σ s).base.union := by
      filter_upwards [((isOpen_setOf_mem_boxFamily 0 J s).preimage
        (TangleGeneral.Continuous.toEuclid (k + (n + 1))).continuous).mem_nhds hx.2] with e he
      exact ⟨fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
          (mem_union_stableTuple.1 h).2.1⟩,
        fun h ↦ mem_union_stableTuple.2 ⟨(mem_union_stableTuple.1 h).1,
          (mem_union_stableTuple.1 h).2, he⟩⟩
    refine forall_congr' fun lab ↦ ?_
    rw [label_simplexMembers_of_mem _ he, label_simplexMembers_of_mem _ he']
    exact imp_congr_right fun _ ↦ not_congr
      ⟨G₀.good_congr hU, G₀.good_congr (hU.mono fun _ ↦ Iff.symm)⟩
  refine ⟨fun ⟨⟨hx, hh⟩, hb⟩ ↦ ⟨⟨hx.1, fun v hv ↦ hh v ((hvert hx).ge hv)⟩, (hbad hx).1 hb⟩,
    fun ⟨hp, hb⟩ ↦ ?_⟩
  have hxm : x ∈ (σ.cutDown J hJ hcut).M := ⟨hp.1, hkeep y s hp⟩
  exact ⟨⟨hxm, fun v hv ↦ hp.2 v ((hvert hxm).le hv)⟩, (hbad hxm).2 hb⟩

end CutDown

/-- **The boxes of the squeeze hold the horizontal points.** -/
theorem IsFoldFamily.mem_boxFamily_of_isPoint {z : ((markedTangles π V).obj d).obj L}
    {C : StarProfile (lastTwoIntervals (LabelledSimplex.toPBordSimplex z).I)}
    (h : IsFoldFamily (LabelledSimplex.toPBordSimplex z) C) (hC : IsSmoothProfile C.profile)
    (hn : 0 < n) (w : Fin (L.unop.len + 1) → ℝ) {y : Fin (k + (n + 1)) → ℝ}
    {s : ExtSimplex L.unop.len}
    (hp : (horizontalMarking (pathStart (markProj π V))).IsPoint z y s) :
    (y, s) ∈ boxFamily (foldIntervals C hC w) := by
  let σ := LabelledSimplex.toPBordSimplex z
  obtain ⟨hx, hh⟩ := hp
  obtain ⟨hX, hμ⟩ := h ((0 : Fin 0 → ℝ), y, s) hx fun v hv u hu ↦ by simp [hh v hv, hh u hu]
  have hnot := not_mem_interval_of_horizontal σ hx (le_refl (Fin.last (k + n))) hh
  obtain ⟨hlo, hhi⟩ := σ.subset_box _ hx (Fin.last (k + n))
  obtain ⟨-, g₀⟩ := StarProfile.squeezeGrid_levels (C := C) (z := (s, squeezeInstant w s)) 0
  obtain ⟨g₁, -⟩ :=
    StarProfile.squeezeGrid_levels (C := C) (z := (s, squeezeInstant w s)) (Fin.last _)
  have hlast : y (Fin.last (k + n)) ∈ Ioo (C.squeezeGrid.lo 1 0 (s, squeezeInstant w s))
      (C.squeezeGrid.hi 1 (Fin.last _) (s, squeezeInstant w s)) :=
    ⟨(C.squeezeGrid.lo_lt_hi 1 0 _).trans_le
        (g₀.trans (not_lt.1 fun hlt ↦ hnot 0 ⟨hlo.le, hlt.le⟩)),
      lt_of_le_of_lt ((not_lt.1 fun hlt ↦ hnot (Fin.last _) ⟨hlt.le, hhi.le⟩).trans g₁)
        (C.squeezeGrid.lo_lt_hi 1 _ _)⟩
  have hspan := StarProfile.mem_span_squeezeGrid (C := C) (z := (s, squeezeInstant w s)) hX
    (hμ ▸ hlast)
  intro i
  by_cases e₁ : i = Fin.last (k + n)
  · subst e₁
    show y (Fin.last (k + n)) ∈ Ioo ((foldIntervals C hC w (lastTwoDir k n 1)).a 0 s)
      ((foldIntervals C hC w (lastTwoDir k n 1)).b (Fin.last _) s)
    rw [foldIntervals_lastTwoDir C hC w hn]
    exact hlast
  by_cases e₀ : i = axisDir k n
  · subst e₀
    show y (axisDir k n) ∈ Ioo ((foldIntervals C hC w (lastTwoDir k n 0)).a 0 s)
      ((foldIntervals C hC w (lastTwoDir k n 0)).b (Fin.last _) s)
    rw [foldIntervals_lastTwoDir C hC w hn]
    exact hspan 0
  show y i ∈ Ioo ((foldIntervals C hC w i).a 0 s) ((foldIntervals C hC w i).b (Fin.last _) s)
  rw [foldIntervals_of_ne C hC w e₀ e₁]
  exact σ.subset_box _ hx i

end TangleGeneral.Higher
