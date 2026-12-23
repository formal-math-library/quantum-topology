import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.ClusterWord

/-!
# Words of clusters along paths and under renaming

A word of the cluster at the end of a path of clusters gives one of the cluster at its start, and
renaming the other points keeps the words of a cluster.

## Main results

* `Canon.Skein.RibbonLevel.Cluster.IsWord.exists_of_path`: a word of the end gives one of the
  start, conjugated by the path.
* `Canon.Skein.RibbonLevel.Cluster.IsWord.exists_relabel`: renaming keeps the words.
-/

noncomputable section

open Set

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {ι' : Type w'} [Fintype ι] [Fintype ι'] (e : ι → TangleEnd κ)

/-- Renaming the points keeps the chosen word of a path up to isotopy. -/
theorem wordIsotopic_levelWord_relabel (σ : ι' ≃ ι) {γ : ℝ → Level ι} {p q : ℝ} (hpq : p ≤ q)
    (hγ : ContinuousOn γ (Icc p q)) (h : ∀ s ∈ Icc p q, IsLevel (γ s)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ p)) (levelEnds e (γ q))
      (levelWord (fun i => e (σ i)) (fun s i => γ s (σ i)) p q) (levelWord e γ p q) := by
  have hw := isLevelWord_levelWord (Coupon := Coupon) (e := e) hpq hγ h
  exact ((hw.relabel σ).wordIsotopic_levelWord.symm).cast
    (levelEnds_comp e σ (h p (left_mem_Icc.2 hpq))) (levelEnds_comp e σ (h q (right_mem_Icc.2 hpq)))

/-- A path that runs on each half of the unit interval through a path has the two words in a
row. -/
theorem wordIsotopic_levelWord_halves {γ η ζ : ℝ → Level ι} (hγ : ContinuousOn γ (Icc 0 1))
    (hlγ : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (γ s)) (hη : ContinuousOn η (Icc 0 1))
    (hlη : ∀ s ∈ Icc (0 : ℝ) 1, IsLevel (η s))
    (h₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ζ s = γ (2 * s))
    (h₂ : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ζ s = η (2 * s - 1)) :
    WordIsotopic (Coupon := Coupon) (levelEnds e (γ 0)) (levelEnds e (η 1))
      (levelWord e ζ 0 1) (levelWord e γ 0 1 ++ levelWord e η 0 1) := by
  have hm₁ : MapsTo (fun s : ℝ => 2 * s) (Icc 0 (1 / 2)) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hm₂ : MapsTo (fun s : ℝ => 2 * s - 1) (Icc (1 / 2) 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have w₁ := isLevelWord_levelWord (Coupon := Coupon) (e := e) (by norm_num)
    (hγ.comp (by fun_prop) hm₁) fun s hs => hlγ _ (hm₁ hs)
  have w₂ := isLevelWord_levelWord (Coupon := Coupon) (e := e) (by norm_num)
    (hη.comp (by fun_prop) hm₂) fun s hs => hlη _ (hm₂ hs)
  have k₁ := (w₁.of_comp (φ := fun s : ℝ => 2 * s) (γ := γ) (by fun_prop)
    fun s _ u _ h => by dsimp only; linarith).wordIsotopic_levelWord
  have k₂ := (w₂.of_comp (φ := fun s : ℝ => 2 * s - 1) (γ := η) (by fun_prop)
    fun s _ u _ h => by dsimp only; linarith).wordIsotopic_levelWord
  norm_num at k₁ k₂
  have e₀ : ζ 0 = γ 0 := by simpa using h₁ 0 ⟨le_rfl, by norm_num⟩
  have e₁ : ζ 1 = η 1 := by rw [h₂ 1 ⟨by norm_num, le_rfl⟩]; norm_num
  have k := ((w₁.congr fun s hs => (h₁ s hs).symm).append
    (w₂.congr fun s hs => (h₂ s hs).symm)).wordIsotopic_levelWord
  rw [e₀, e₁] at k
  have hm : η 0 = γ 1 := by
    have a := h₁ (1 / 2) ⟨by norm_num, le_rfl⟩
    rw [h₂ (1 / 2) ⟨le_rfl, by norm_num⟩] at a
    norm_num at a
    exact a
  rw [hm] at k₂
  exact k.symm.trans (k₁.append k₂)

namespace Cluster

variable {g : Event κ Coupon}

/-- The cluster with the other points renamed. -/
def relabel (σ : ι' ≃ ι) (C : Cluster g ι) : Cluster g ι' := (fun i => C.others (σ i), C.2)

omit [Fintype ι] [Fintype ι'] in
theorem belowLevel_relabel (σ : ι' ≃ ι) (C : Cluster g ι) :
    (C.relabel σ).belowLevel = fun i => C.belowLevel (Equiv.sumCongr σ (Equiv.refl _) i) := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι] [Fintype ι'] in
theorem aboveLevel_relabel (σ : ι' ≃ ι) (C : Cluster g ι) :
    (C.relabel σ).aboveLevel = fun i => C.aboveLevel (Equiv.sumCongr σ (Equiv.refl _) i) := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι] [Fintype ι'] in
theorem belowEnd_relabel (σ : ι' ≃ ι) :
    belowEnd (fun i => e (σ i)) g = fun i => belowEnd e g (Equiv.sumCongr σ (Equiv.refl _) i) := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι] [Fintype ι'] in
theorem aboveEnd_relabel (σ : ι' ≃ ι) :
    aboveEnd (fun i => e (σ i)) g = fun i => aboveEnd e g (Equiv.sumCongr σ (Equiv.refl _) i) := by
  funext i
  rcases i with i | i <;> rfl

omit [Fintype ι] [Fintype ι'] in
/-- Renaming keeps validity. -/
theorem IsValid.relabel {C : Cluster g ι} (h : C.IsValid) (σ : ι' ≃ ι) : (C.relabel σ).IsValid :=
  ⟨⟨fun _ _ e' => σ.injective (h.isLevel_others.1 e'), fun _ => h.isLevel_others.2 _⟩,
    fun _ => h.ne_centre _, fun _ => h.near_below _, fun _ => h.near_above _, h.shaped⟩

omit [Fintype ι] [Fintype ι'] in
/-- Renaming keeps standard clusters standard. -/
theorem IsStandard.relabel {C : Cluster g ι} {e : ι → TangleEnd κ} (h : C.IsStandard e)
    (σ : ι' ≃ ι) : (C.relabel σ).IsStandard fun i => e (σ i) :=
  ⟨h.toIsValid.relabel σ, fun _ => h.others_axis _, h.centre_axis, h.below_axis, h.above_axis,
    h.strictMono_below, h.strictMono_above⟩

/-- Renaming keeps the padded word. -/
theorem paddedWord_relabel (σ : ι' ≃ ι) {C : Cluster g ι} (h : IsLevel C.others) :
    (C.relabel σ).paddedWord (fun i => e (σ i)) = C.paddedWord e := by
  have key : ∀ P : ι → Bool, ((listing (C.relabel σ).others).filter fun i => P (σ i)).map
      (fun i => e (σ i)) = ((listing C.others).filter P).map e := fun P => by
    rw [← map_listing_comp σ h, List.filter_map, List.map_map]
    rfl
  rw [paddedWord, paddedWord, leftEnds, leftEnds, rightEnds, rightEnds,
    ← key fun i => decide ((C.others i).1.1 < C.centre.1),
    ← key fun i => decide (C.centre.1 < (C.others i).1.1)]
  rfl

variable {e}

/-- A word of a cluster, read with the other points renamed. -/
theorem IsWord.exists_relabel {C : Cluster g ι} {w : List (Slice κ Coupon)} (h : C.IsWord e w)
    (σ : ι' ≃ ι) :
    ∃ w', (C.relabel σ).IsWord (fun i => e (σ i)) w' ∧
      WordIsotopic (levelEnds (belowEnd e g) C.belowLevel) (levelEnds (aboveEnd e g) C.aboveLevel)
        w' w := by
  obtain ⟨γ, hγ, hv, rfl, h₁, rfl⟩ := h
  have hc : Continuous (relabel σ : Cluster g ι → Cluster g ι') := by
    unfold relabel others
    fun_prop
  refine ⟨_, ⟨fun s => (γ s).relabel σ, hc.comp_continuousOn hγ, fun s hs => (hv s hs).relabel σ,
    rfl, h₁.relabel σ, rfl⟩, ?_⟩
  simp only [paddedWord_relabel e σ h₁.isLevel_others, belowLevel_relabel, aboveLevel_relabel,
    belowEnd_relabel, aboveEnd_relabel]
  have hm : MapsTo (fun s => (1 : ℝ) - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have kb := wordIsotopic_levelWord_relabel (Coupon := Coupon) (belowEnd e g)
    (Equiv.sumCongr σ (Equiv.refl _)) zero_le_one
    (continuous_belowLevel.comp_continuousOn hγ) fun s hs => (hv s hs).isLevel_belowLevel
  have ka := wordIsotopic_levelWord_relabel (Coupon := Coupon) (aboveEnd e g)
    (Equiv.sumCongr σ (Equiv.refl _)) zero_le_one
    (γ := fun s => (γ (1 - s)).aboveLevel)
    ((continuous_aboveLevel.comp_continuousOn hγ).comp (by fun_prop) hm)
    fun s hs => (hv _ (hm hs)).isLevel_aboveLevel
  simp only [sub_zero, sub_self] at ka
  exact (kb.appendRight h₁.isPath_paddedWord).append ka

/-- A word of the end of a path of clusters, conjugated by the path, is one of its start. -/
theorem IsWord.exists_of_path {γ : ℝ → Cluster g ι} (hγ : ContinuousOn γ (Icc 0 1))
    (hv : ∀ s ∈ Icc (0 : ℝ) 1, (γ s).IsValid) {w : List (Slice κ Coupon)}
    (h : (γ 1).IsWord e w) :
    ∃ w', (γ 0).IsWord e w' ∧ WordIsotopic (levelEnds (belowEnd e g) (γ 0).belowLevel)
      (levelEnds (aboveEnd e g) (γ 0).aboveLevel) w'
      (levelWord (belowEnd e g) (fun s => (γ s).belowLevel) 0 1 ++ w ++
        levelWord (aboveEnd e g) (fun s => (γ (1 - s)).aboveLevel) 0 1) := by
  obtain ⟨η, hη, hvη, hη0, hη1, rfl⟩ := h
  set ζ : ℝ → Cluster g ι := fun s => γ (min (2 * s) 1) + η (max (2 * s - 1) 0) - γ 1 with hζ
  have l₁ : ∀ s ∈ Icc (0 : ℝ) (1 / 2), ζ s = γ (2 * s) := fun s hs => by
    rw [hζ]
    simp [min_eq_left (by linarith [hs.2] : 2 * s ≤ 1),
      max_eq_right (by linarith [hs.2] : 2 * s - 1 ≤ 0), hη0]
  have l₂ : ∀ s ∈ Icc (1 / 2 : ℝ) 1, ζ s = η (2 * s - 1) := fun s hs => by
    rw [hζ]
    simp [min_eq_right (by linarith [hs.1] : (1 : ℝ) ≤ 2 * s),
      max_eq_left (by linarith [hs.1] : (0 : ℝ) ≤ 2 * s - 1)]
  have hz : ContinuousOn ζ (Icc 0 1) := by
    refine ((hγ.comp (by fun_prop) fun s hs => ?_).add (hη.comp (by fun_prop) fun s hs => ?_)).sub
      continuousOn_const
    · exact ⟨le_min (by linarith [hs.1]) zero_le_one, min_le_right _ _⟩
    · exact ⟨le_max_right _ _, max_le (by linarith [hs.2]) zero_le_one⟩
  have hvz : ∀ s ∈ Icc (0 : ℝ) 1, (ζ s).IsValid := fun s hs => by
    rcases le_total s (1 / 2) with h | h
    · rw [l₁ s ⟨hs.1, h⟩]
      exact hv _ ⟨by linarith [hs.1], by linarith⟩
    · rw [l₂ s ⟨h, hs.2⟩]
      exact hvη _ ⟨by linarith, by linarith [hs.2]⟩
  have e₀ : ζ 0 = γ 0 := by simpa using l₁ 0 ⟨le_rfl, by norm_num⟩
  have e₁ : ζ 1 = η 1 := by rw [l₂ 1 ⟨by norm_num, le_rfl⟩]; norm_num
  refine ⟨_, ⟨ζ, hz, hvz, e₀, e₁ ▸ hη1, rfl⟩, ?_⟩
  rw [e₁]
  have hm : MapsTo (fun s => (1 : ℝ) - s) (Icc 0 1) (Icc 0 1) := fun s hs =>
    ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have kb := wordIsotopic_levelWord_halves (Coupon := Coupon) (belowEnd e g)
    (ζ := fun s => (ζ s).belowLevel) (continuous_belowLevel.comp_continuousOn hγ)
    (fun s hs => (hv s hs).isLevel_belowLevel) (continuous_belowLevel.comp_continuousOn hη)
    (fun s hs => (hvη s hs).isLevel_belowLevel) (fun s hs => congrArg belowLevel (l₁ s hs))
    fun s hs => congrArg belowLevel (l₂ s hs)
  have ka := wordIsotopic_levelWord_halves (Coupon := Coupon) (aboveEnd e g)
    (ζ := fun s => (ζ (1 - s)).aboveLevel)
    ((continuous_aboveLevel.comp_continuousOn hη).comp (by fun_prop) hm)
    (fun s hs => (hvη _ (hm hs)).isLevel_aboveLevel)
    ((continuous_aboveLevel.comp_continuousOn hγ).comp (by fun_prop) hm)
    (fun s hs => (hv _ (hm hs)).isLevel_aboveLevel)
    (fun s hs => by
      rw [Function.comp_apply, l₂ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
      simp only [Function.comp_apply]
      ring_nf)
    fun s hs => by
      rw [Function.comp_apply, l₁ (1 - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩]
      simp only [Function.comp_apply]
      ring_nf
  simp only [Function.comp_apply, sub_zero, sub_self] at kb ka
  have := (kb.appendRight hη1.isPath_paddedWord).append ka
  simpa [List.append_assoc, e₀, e₁, Function.comp_def] using this

end Cluster

end Canon.Skein.RibbonLevel

end
