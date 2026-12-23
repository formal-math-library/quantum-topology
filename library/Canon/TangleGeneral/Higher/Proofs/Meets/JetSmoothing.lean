import Canon.TangleGeneral.Higher.Proofs.Cap.Turns.Smooth

/-!
# Paths of frames with further data, read smoothly

A family of paths of frames with further data in a finite dimensional space, whose starting frames
and data lie in an open set, deforms to one with smooth starting frames and data there: one margin
bounds the change of frame and data, and the change of frame extends along the paths. The jets of
the saddles in a meet are such data.

## Main definitions

* `TangleGeneral.Higher.startDirProd`: the starting frame and the data.

## Main results

* `TangleGeneral.Higher.hasSmoothing_startDirProd`: the deformation relative to hyperplanes.
-/

open HigherBord TangleGeneral.Generation
open scoped unitInterval

noncomputable section

namespace TangleGeneral.Higher

variable {k n : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The starting frame of a path of frames and further data**, lying together in a set. -/
def startDirProd (O : Set (((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × E)) :
    C({x : CapFrames k n × E // (startDir x.1, x.2) ∈ O},
      ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × E) :=
  ⟨fun x => (startDir x.1.1, x.1.2),
    (startDir.continuous.comp (continuous_fst.comp continuous_subtype_val)).prodMk
      (continuous_snd.comp continuous_subtype_val)⟩

/-- **Families of paths of frames with data in an open set deform to smooth starting frames and
data** there, relative to hyperplanes. -/
theorem hasSmoothing_startDirProd
    {O : Set (((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × E)} (hO : IsOpen O) :
    HasSmoothing (startDirProd (k := k) O) := by
  intro l F x' hx
  obtain ⟨δ, hδc, hδpos, hδ⟩ := exists_margin hO
  let x : C(ExtSimplex l, CapFrames k n) :=
    ⟨fun s => (x' s).1.1, continuous_fst.comp (continuous_subtype_val.comp x'.continuous)⟩
  let g : C(ExtSimplex l, ((Fin (n + 1) → ℝ) →L[ℝ] (Fin (k + n) → ℝ)) × E) :=
    (startDirProd O).comp x'
  obtain ⟨b, hbc, hb, hpush⟩ := exists_startDir_push x
  obtain ⟨G, hG, hnear, hGF⟩ := exists_isSmooth_near_of_pos (g := g) g.continuous hx
    (hbc.min (hδc.comp g.continuous)) fun s => lt_min (hb s) (hδpos _ (x' s).2)
  have hGc : Continuous G := by
    obtain ⟨G', hG', hG''⟩ := hG
    exact (hG'.continuous.comp continuous_subtype_val).congr hG''
  obtain ⟨H, hstart, hfix⟩ := hpush
    ⟨fun s => (G s - g s).1, continuous_fst.comp (hGc.sub g.continuous)⟩
    fun s => (norm_fst_le _).trans_lt ((hnear s).trans_le (min_le_left _ _))
  let K : C(I × ExtSimplex l, CapFrames k n × E) :=
    H.prodMk ⟨fun p => (g p.2).2 + (p.1 : ℝ) • (G p.2 - g p.2).2,
      ((continuous_snd.comp (g.continuous.comp continuous_snd)).add
        ((continuous_subtype_val.comp continuous_fst).smul
          (continuous_snd.comp ((hGc.sub g.continuous).comp continuous_snd))))⟩
  have hK : ∀ t s, (startDir (K (t, s)).1, (K (t, s)).2) = g s + (t : ℝ) • (G s - g s) :=
    fun t s => Prod.ext (hstart t s) rfl
  have hmem : ∀ p : I × ExtSimplex l, (startDir (K p).1, (K p).2) ∈ O := fun ⟨t, s⟩ => by
    refine hδ _ (x' s).2 _ (lt_of_le_of_lt ?_ ((hnear s).trans_le (min_le_right _ _)))
    show ‖(startDir (K (t, s)).1, (K (t, s)).2) - g s‖ ≤ _
    rw [hK, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg t.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) t.2.2
  refine ⟨⟨fun p => ⟨K p, hmem p⟩, K.continuous.subtype_mk _⟩,
    fun s => Subtype.ext (Prod.ext ?_ ?_),
    isSmooth_congr hG fun s => ?_, fun i hi t s hs => Subtype.ext (Prod.ext ?_ ?_)⟩
  · exact hfix 0 s (Or.inl rfl)
  · show (g s).2 + ((0 : I) : ℝ) • _ = _
    simp [g, startDirProd]
  · show G s = (startDir (K (1, s)).1, (K (1, s)).2)
    simp [hK]
  · refine hfix t s (Or.inr ?_)
    show (G s - g s).1 = 0
    rw [hGF i hi s hs, sub_self, Prod.fst_zero]
  · show (g s).2 + (t : ℝ) • (G s - g s).2 = _
    rw [hGF i hi s hs]
    simp [g, startDirProd]

end TangleGeneral.Higher
