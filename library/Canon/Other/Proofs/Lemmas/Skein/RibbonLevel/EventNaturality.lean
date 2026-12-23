import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.EventWord

/-!
# The words of events are natural

The word of a cluster slides along paths of valid clusters and does not depend on the names of
the other points, so an event in a moving slab gives a word that slides along the two edges of the
slab.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.wordIsotopic_word_natural`: clusters slide along paths.
* `Canon.Skein.RibbonLevel.wordIsotopic_event_square`: an event in a moving slab.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {ι' : Type w'} [Fintype ι] [Fintype ι'] {g : Event κ Coupon} {e : ι → TangleEnd κ}

namespace Cluster

variable {C : Cluster g ι}

/-- The word of a valid cluster is one of its words. -/
theorem IsValid.isWord_word (h : C.IsValid) : C.IsWord e (C.word e) :=
  Classical.epsilon_spec h.exists_isWord

/-- The word of a valid cluster leads from the ends below to those above. -/
theorem IsValid.isPath_word (h : C.IsValid) :
    IsPath (levelEnds (belowEnd e g) C.belowLevel) (C.word e)
      (levelEnds (aboveEnd e g) C.aboveLevel) :=
  h.isWord_word.isPath

/-- Renaming the other points keeps the word. -/
theorem IsValid.wordIsotopic_word_relabel (h : C.IsValid) (σ : ι' ≃ ι) :
    WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
      ((C.relabel σ).word fun i => e (σ i)) (C.word e) := by
  obtain ⟨w', hw', hiso⟩ := (h.isWord_word (e := e)).exists_relabel σ
  have hb : levelEnds (belowEnd (fun i => e (σ i)) g) (C.relabel σ).belowLevel =
      levelEnds (belowEnd e g) C.belowLevel := by
    rw [belowEnd_relabel, belowLevel_relabel, levelEnds_comp _ _ h.isLevel_belowLevel]
  have ha : levelEnds (aboveEnd (fun i => e (σ i)) g) (C.relabel σ).aboveLevel =
      levelEnds (aboveEnd e g) C.aboveLevel := by
    rw [aboveEnd_relabel, aboveLevel_relabel, levelEnds_comp _ _ h.isLevel_aboveLevel]
  exact (((h.relabel σ).isWord_word.wordIsotopic hw').cast hb ha).trans hiso

/-- The word slides along a path of valid clusters. -/
theorem wordIsotopic_word_natural {γ : ℝ → Cluster g ι} (hγ : ContinuousOn γ (Icc 0 1))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid) :
    WordIsotopic (levelEnds (belowEnd e g) (γ 0).belowLevel)
      (levelEnds (aboveEnd e g) (γ 1).aboveLevel)
      (levelWord (belowEnd e g) (fun s => (γ s).belowLevel) 0 1 ++ (γ 1).word e)
      ((γ 0).word e ++ levelWord (aboveEnd e g) (fun s => (γ s).aboveLevel) 0 1) := by
  have h0 := hv 0 (left_mem_Icc.2 zero_le_one)
  have h1 := hv 1 (right_mem_Icc.2 zero_le_one)
  obtain ⟨w', hw', hiso⟩ := (h1.isWord_word (e := e)).exists_of_path hγ hv
  have hc : ContinuousOn (fun s => (γ s).aboveLevel) (Icc 0 1) :=
    continuous_aboveLevel.comp_continuousOn hγ
  have hl : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (γ s).aboveLevel := fun s hs =>
      (hv s hs).isLevel_aboveLevel
  have hback := wordIsotopic_levelWord_reverse_append (Coupon := Coupon) (aboveEnd e g)
    zero_le_one hc hl
  simp only [zero_add] at hback
  have hb := isPath_levelWord (Coupon := Coupon) (e := belowEnd e g) zero_le_one
    (continuous_belowLevel.comp_continuousOn hγ) fun s hs => (hv s hs).isLevel_belowLevel
  have key := (((h0.isWord_word.wordIsotopic hw').trans hiso).appendRight
    (isPath_levelWord zero_le_one hc hl)).trans
    (.of_eq ((hiso.isPath_right).append (isPath_levelWord zero_le_one hc hl))
      (List.append_assoc _ _ _))
  have := key.trans (hback.appendLeft (hb.append h1.isPath_word))
  simpa [Function.comp_def] using this.symm

end Cluster

/-- An event in a moving slab: levels `B` up to the event and `A` from it. The words of the slab at
the first and at the last time differ by those of the two edges. -/
theorem wordIsotopic_event_square {B : ℝ × ℝ → Level (ι ⊕ Fin g.src.length)}
    {A : ℝ × ℝ → Level (ι ⊕ Fin g.tgt.length)} {C : ℝ → Cluster g ι}
    (hB : ContinuousOn B (Icc 0 1 ×ˢ Icc 0 1)) (hBl : ∀ x ∈ Icc 0 1 ×ˢ Icc 0 1, IsLevel (B x))
    (hA : ContinuousOn A (Icc 0 1 ×ˢ Icc 0 1)) (hAl : ∀ x ∈ Icc 0 1 ×ˢ Icc 0 1, IsLevel (A x))
    (hC : ContinuousOn C (Icc 0 1)) (hCv : ∀ t ∈ Icc (0 : ℝ) 1, (C t).IsValid)
    (hBC : ∀ t ∈ Icc (0 : ℝ) 1, B (t, 1) = (C t).belowLevel)
    (hAC : ∀ t ∈ Icc (0 : ℝ) 1, A (t, 0) = (C t).aboveLevel) :
    WordIsotopic (levelEnds (Cluster.belowEnd e g) (B (0, 0)))
      (levelEnds (Cluster.aboveEnd e g) (A (1, 1)))
      ((levelWord (Cluster.belowEnd e g) (fun u => B (0, u)) 0 1 ++ (C 0).word e ++
          levelWord (Cluster.aboveEnd e g) (fun u => A (0, u)) 0 1) ++
        levelWord (Cluster.aboveEnd e g) (fun t => A (t, 1)) 0 1)
      (levelWord (Cluster.belowEnd e g) (fun t => B (t, 0)) 0 1 ++
        (levelWord (Cluster.belowEnd e g) (fun u => B (1, u)) 0 1 ++ (C 1).word e ++
          levelWord (Cluster.aboveEnd e g) (fun u => A (1, u)) 0 1)) := by
  have hmk : ∀ {c : ℝ}, c ∈ Icc (0 : ℝ) 1 →
      MapsTo (fun t : ℝ => (t, c)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) ∧
      MapsTo (fun u : ℝ => (c, u)) (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) := fun hc =>
    ⟨fun t ht => ⟨ht, hc⟩, fun u hu => ⟨hc, hu⟩⟩
  have o : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have i : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have wordB : ∀ {φ : ℝ → ℝ × ℝ}, Continuous φ → MapsTo φ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) →
      IsLevelWord (Cluster.belowEnd e g) (fun s => B (φ s)) 0 1
        (levelWord (Coupon := Coupon) (Cluster.belowEnd e g) (fun s => B (φ s)) 0 1) :=
    fun hφ hm => isLevelWord_levelWord zero_le_one (hB.comp hφ.continuousOn hm)
      fun s hs => hBl _ (hm hs)
  have wordA : ∀ {φ : ℝ → ℝ × ℝ}, Continuous φ → MapsTo φ (Icc 0 1) (Icc 0 1 ×ˢ Icc 0 1) →
      IsLevelWord (Cluster.aboveEnd e g) (fun s => A (φ s)) 0 1
        (levelWord (Coupon := Coupon) (Cluster.aboveEnd e g) (fun s => A (φ s)) 0 1) :=
    fun hφ hm => isLevelWord_levelWord zero_le_one (hA.comp hφ.continuousOn hm)
      fun s hs => hAl _ (hm hs)
  have cl : ∀ c : ℝ, Continuous fun t : ℝ => (t, c) := fun c => by fun_prop
  have cr : ∀ c : ℝ, Continuous fun u : ℝ => (c, u) := fun c => by fun_prop
  have sB := wordIsotopic_square zero_le_one zero_le_one hB hBl (wordB (cl 0) (hmk o).1)
    (wordB (cr 1) (hmk i).2) (wordB (cr 0) (hmk o).2) (wordB (cl 1) (hmk i).1)
  have sA := wordIsotopic_square zero_le_one zero_le_one hA hAl (wordA (cl 0) (hmk o).1)
    (wordA (cr 1) (hmk i).2) (wordA (cr 0) (hmk o).2) (wordA (cl 1) (hmk i).1)
  have mid := Cluster.wordIsotopic_word_natural (e := e) hC hCv
  rw [← levelWord_congr (Coupon := Coupon) (γ := fun t => B (t, 1)) fun t ht => hBC t ht,
    ← levelWord_congr (Coupon := Coupon) (γ := fun t => A (t, 0)) fun t ht => hAC t ht] at mid
  have pb := (wordB (cr 0) (hmk o).2).isPath
  have pC0 := (hCv 0 o).isPath_word (e := e)
  have pC1 := (hCv 1 i).isPath_word (e := e)
  have pA1 := (wordA (cr 1) (hmk i).2).isPath
  rw [← hBC 0 o, ← hAC 0 o] at pC0
  rw [← hBC 1 i, ← hAC 1 i] at pC1
  rw [← hBC 0 o, ← hAC 1 i] at mid
  -- top edge, cluster and bottom edge in turn
  have s₁ := sA.symm.appendLeft (pb.append pC0)
  have s₂ := (mid.symm.appendLeft pb).appendRight pA1
  have s₃ := sB.symm.appendRight (pC1.append pA1)
  simp only [List.append_assoc] at s₁ s₂ s₃ ⊢
  exact s₁.trans (s₂.trans s₃)

end Canon.Skein.RibbonLevel

end
