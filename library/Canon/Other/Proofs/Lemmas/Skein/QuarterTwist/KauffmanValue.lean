import Canon.Other.Proofs.Lemmas.Skein.BandModel.SkeinStep
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Transfer

/-!
# The diagrams of a band graph as values of the Kauffman relation

Two chords of a disc whose ends alternate in the order of the places turn anticlockwise from the
first into the second, the first starting at the least place, so the relation at their crossing has
the coefficients `A` and `A⁻¹` exactly.
-/

noncomputable section

open Canon.ChordCalculus
open scoped ContDiff Manifold

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {G : BandData F}

/-- The skeins of the diagrams of a band graph are values of the Kauffman relation for `A⁻¹`. -/
theorem IsBandGraph.isKauffmanValue (R : Type*) [CommRing R] (A : Rˣ)
    (hE : Module.finrank ℝ E = 2) (hG : IsBandGraph o G) :
    IsKauffmanValue G.sidePos G.sideDisc A⁻¹ (diagramSkein o R A G) := by
  refine ⟨fun pre a b post hs => diagramSkein_flip o R A hG pre a b post hs,
    fun _ _ _ _ hs hxy => diagramSkein_swap o R A hG hs hxy,
    fun pre a b c d post hl hab hbc hcd => ?_, fun pre a b c d post hl' hab hbc hcd => ?_⟩
  · rw [inv_inv]
    have hx : Cross G.sidePos (a, c) (b, d) := by
      simp only [Cross, Crosses, Between, Prod.map_apply]
      grind
    obtain ⟨-, hsq, -, -⟩ := smoothing_setup hl hx
    obtain ⟨U, V, h, hUV⟩ := hG.exists_diagramSkein_crossing R A hE hl hx
    obtain ⟨hU, hV⟩ := hUV ((hG.isAdmissible_turnLayout hl).area_chords_pos hG
      (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        simp; tauto)
      (fun u hu => hsq u (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        tauto)) hab hbc hcd)
    subst U V
    rw [h, add_comm]
    congr 2
    obtain ⟨hsq₁, -⟩ := smoothing_setup (pre := pre) (a := a) (c := c) (b := d) (d := b)
      (post := post) (hl.of_ends_perm (ends_middle_perm (((List.Perm.swap d b []).cons c).cons a))
        fun e he => by
          simp only [List.mem_append, List.mem_cons] at he
          rcases he with he | rfl | rfl | he
          · exact hl.disc_eq e (by simp [he])
          · exact hl.disc_eq _ (by simp)
          · exact (hl.disc_eq (b, d) (by simp)).symm
          · exact hl.disc_eq e (by simp [he]))
      ((cross_flip_right _ _ _ _).2 hx)
    simpa using (diagramSkein_flip o R A hG (pre ++ [(a, d)]) c b post
      (by simpa using hsq₁)).symm
  · rw [inv_inv]
    have hl : IsState G.sideDisc (pre ++ (b, d) :: (c, a) :: post) :=
      hl'.of_ends_perm (ends_middle_perm (((List.Perm.swap c a []).cons d).cons b)) fun e he => by
        simp only [List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | rfl | he
        · exact hl'.disc_eq e (by simp [he])
        · exact hl'.disc_eq _ (by simp)
        · exact (hl'.disc_eq (a, c) (by simp)).symm
        · exact hl'.disc_eq e (by simp [he])
    have hx : Cross G.sidePos (b, d) (c, a) := by
      simp only [Cross, Crosses, Between, Prod.map_apply]
      grind
    obtain ⟨hsA, hsq, -, -⟩ := smoothing_setup hl hx
    obtain ⟨U, V, h, hUV⟩ := hG.exists_diagramSkein_crossing R A hE hl hx
    have harea := (hG.isAdmissible_turnLayout hl).area_chords_pos hG
      (a := a) (b := b) (c := c) (d := d) (fun u hu => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        simp; tauto)
      (fun u hu => (hsq u (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hu ⊢
        tauto)).trans (hsq a (by simp)).symm) hab hbc hcd
    obtain ⟨hU, hV⟩ := hUV (by
      simp only [area, PiLp.sub_apply] at harea ⊢
      linarith)
    subst U V
    have hflip := diagramSkein_flip o R A hG (pre ++ [(b, d)]) c a post (by simpa using hl)
    simp only [List.append_assoc, List.singleton_append] at hflip
    rw [hflip, h]
    -- the smoothings are those of the chords in the order of their places
    have hbd : G.sideDisc (side b) = G.sideDisc (side d) := hl'.disc_eq (b, d) (by simp)
    have hca : G.sideDisc (side a) = G.sideDisc (side c) := hl'.disc_eq (a, c) (by simp)
    have hba := disc_eq_of_cross (fun _ _ => G.sideDisc_mono) hbd hca
      ((cross_flip_right _ _ _ _).1 hx)
    have hst : ∀ x y : Port (Fin G.numEdges) × Port (Fin G.numEdges),
        [b, d, a, c].Perm [x.1, x.2, y.1, y.2] →
        G.sideDisc (side x.1) = G.sideDisc (side x.2) →
        G.sideDisc (side y.1) = G.sideDisc (side y.2) →
        IsState G.sideDisc (pre ++ x :: y :: post) := fun x y hp hx' hy' =>
      hl'.of_ends_perm (ends_middle_perm hp) fun e he => by
        simp only [List.mem_append, List.mem_cons] at he
        rcases he with he | rfl | rfl | he
        exacts [hl'.disc_eq e (by simp [he]), hx', hy', hl'.disc_eq e (by simp [he])]
    congr 2
    · exact diagramSkein_flip_both R A hG (hst (a, b) (c, d)
        (List.perm_iff_count.2 fun u => by simp only [List.count_cons, List.count_nil]; omega)
        hba.symm (hca.symm.trans (hba.symm.trans hbd)))
    · -- turn the chord at `a` round and exchange
      have h₁ := diagramSkein_flip o R A hG (pre ++ [(b, c)]) a d post (by
        simpa using hst (b, c) (a, d)
          (List.perm_iff_count.2 fun u => by simp only [List.count_cons, List.count_nil]; omega)
          (hba.trans hca) (hba.symm.trans hbd))
      simp only [List.append_assoc, List.singleton_append] at h₁
      refine h₁.trans (diagramSkein_swap o R A hG (hst (a, d) (b, c)
        (List.perm_iff_count.2 fun u => by simp only [List.count_cons, List.count_nil]; omega)
        (hba.symm.trans hbd) (hba.trans hca)) ?_)
      simp only [Cross, Crosses, Between, Prod.map_apply]
      grind

end Canon.Skein.BandModel

end
