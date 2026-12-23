import Canon.Lemmas.CobordismProgram.LongManifold.Extension
import Canon.Published2.LongManifold.CutBordism
import Canon.Published2.LongManifold.Cuts.Sanity

/-!
# Tests of cutting long manifolds into bordisms

* Each bordism is cut out of a long manifold, and its ends are the objects at the cuts.
* The bordism between two cuts is composed of the bordisms to and from a third one between them.
* Cutting commutes with the pullback to other extended simplices.
* The framed line is cut in points, whose products with the line are the framed line again.
-/

namespace Published2.LongManifold.CutBordismTests

open Bundle CobordismProgram HigherBord LongCuts CutsSanity
open CobordismProgram.LongManifold (graphTranslate_eq_setTime longGraph mem_iff_setTime_mem
  exists_collar_longGraph_left exists_collar_longGraph_right isStructuredFamily_longGraph
  mem_longGraph_bordism)

section General

variable {X : Type} {F : Type} {E : X → Type} {d p l m : ℕ} [∀ x, AddCommGroup (E x)]
  [∀ x, Module ℝ (E x)] [TopologicalSpace (TotalSpace F E)]

/-- A family that is at the times of an object the product with its manifolds is cut in them. -/
theorem cutObject_eq {W : LongCuts F E d p l} {hW : W.IsStraight} {i : Fin (p + 1)}
    {A : CobObj F E d l} (ht : W.cut i = A.time)
    (h : ∀ z, graphTime z = A.time (graphParam z) → (z ∈ W.graph ↔ z ∈ A.cylinder)) :
    W.cutObject hW i = A := by
  refine CobObj.ext ht (Set.ext fun z => ?_)
  change graphTranslate (W.cut i (graphParam z) - graphTime z) z ∈ W.graph ↔ _
  rw [ht, h _ (add_sub_cancel _ _), graphTranslate_eq_setTime,
    ← mem_iff_setTime_mem A.translate_mem]

/-- Each bordism is cut out of a long manifold with two cuts. -/
theorem exists_cutBordism_graph_eq {A B : CobObj F E d l} (V : Bordism A B) :
    ∃ (W : LongCuts F E d 1 l) (hW : W.IsStraight) (h : ∀ s, W.cut 0 s < W.cut 1 s),
      W.cutObject hW 0 = A ∧ W.cutObject hW 1 = B ∧ (W.cutBordism hW h).graph = V.graph := by
  let f : A ⟶ B := CobHom.bordism V
  obtain ⟨ε, hε, hpos, hA⟩ := exists_collar_longGraph_left f
  obtain ⟨δ, hδ, hpos', hB⟩ := exists_collar_longGraph_right f
  have hcA : IsCylindricalAt (longGraph f) A.time := isCylindricalAt_iff_exists_product.2
    ⟨A.cylinder, A.translate_mem, ε, hε, hpos, fun z hz => hA z (by linarith [(abs_lt.1 hz).2])⟩
  have hcB : IsCylindricalAt (longGraph f) B.time := isCylindricalAt_iff_exists_product.2
    ⟨B.cylinder, B.translate_mem, δ, hδ, hpos', fun z hz => hB z (by linarith [(abs_lt.1 hz).1])⟩
  let W : LongCuts F E d 1 l :=
    { graph := longGraph f
      isFamily := isStructuredFamily_longGraph f
      cut := ![A.time, B.time]
      isSmooth_cut := Fin.forall_fin_two.2 ⟨A.isSmooth_time, B.isSmooth_time⟩
      monotone_cut := Fin.monotone_iff_le_succ.2 fun i => by
        rw [Subsingleton.elim i 0]
        exact fun s => (V.time_lt s).le
      isOpen_cut_eq := Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨by simp,
        by simp [(V.time_lt _).ne]⟩, Fin.forall_fin_two.2 ⟨by simp [(V.time_lt _).ne'], by simp⟩⟩
      isTransverseAt := Fin.forall_fin_two.2 ⟨hcA.isTransverseAt (isStructuredFamily_longGraph f),
        hcB.isTransverseAt (isStructuredFamily_longGraph f)⟩ }
  refine ⟨W, Fin.forall_fin_two.2 ⟨hcA, hcB⟩, V.time_lt, cutObject_eq rfl fun z hz => hA z ?_,
    cutObject_eq rfl fun z hz => hB z ?_, Set.ext fun z => ?_⟩
  · rw [hz]
    exact lt_add_of_pos_right _ (hpos _)
  · rw [hz]
    exact sub_lt_self _ (hpos' _)
  · exact ⟨fun hz => (mem_longGraph_bordism V hz.2.1 hz.2.2).1 hz.1, fun hz =>
      have ha := V.time_le_graphTime z hz
      have hb := V.graphTime_le_time z hz
      ⟨(mem_longGraph_bordism V ha hb).2 hz, ha, hb⟩⟩

/-- The bordism between two cuts is composed of the bordisms to and from a third one. -/
theorem cutBordism_comp (W : LongCuts F E d p l) (hW : W.IsStraight) {i j k : Fin (p + 1)}
    (h : ∀ s, W.cut i s < W.cut j s) (h' : ∀ s, W.cut j s < W.cut k s) :
    (W.cutBordism hW h).comp (W.cutBordism hW h') =
      W.cutBordism hW fun s => (h s).trans (h' s) := by
  refine Bordism.ext (Set.ext fun z => ⟨?_, fun hz => ?_⟩)
  · rintro (hz | hz)
    · exact ⟨hz.1, hz.2.1, hz.2.2.trans (h' _).le⟩
    · exact ⟨hz.1, (h _).le.trans hz.2.1, hz.2.2⟩
  · exact (le_total (graphTime z) (W.cut j (graphParam z))).imp
      (fun hj => ⟨hz.1, hz.2.1, hj⟩) fun hj => ⟨hz.1, hj, hz.2.2⟩

/-- Cutting commutes with pullback. -/
theorem cutObject_spatial (W : LongCuts F E d p l) (hW : W.IsStraight) (i : Fin (p + 1))
    (f : Fin (m + 1) → Fin (l + 1)) :
    (W.spatial f).cutObject (hW.spatial f) i = (W.cutObject hW i).pullback f :=
  rfl

end General

/-- The framed line is cut in points, whose products with the line are the framed line again. -/
theorem cutObject_framedLine {p l : ℕ} (W : LongCuts ℝ (Trivial Unit ℝ) 1 p l) (hW : W.IsStraight)
    (h : W.graph = framedLine l (0 : Fin 0 → ℝ) fun _ => 1) (i : Fin (p + 1)) :
    (W.cutObject hW i).cylinder = framedLine l (0 : Fin 0 → ℝ) fun _ => 1 := by
  change {z | graphTranslate (W.cut i (graphParam z) - graphTime z) z ∈ W.graph} = _
  rw [h]
  rfl

end Published2.LongManifold.CutBordismTests
