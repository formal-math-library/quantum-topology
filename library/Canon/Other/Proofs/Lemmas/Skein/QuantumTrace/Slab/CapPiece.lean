import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGapGraphs
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabPiece
import Canon.Other.Proofs.Lemmas.Skein.QuantumTrace.Slab.CapLayer

/-!
# The piece of a band with one turn

Between two levels, graphs over the levels and an arc in their gap, framed along the first
coordinate, with both ends on one of the levels, are the piece of a band with the weights of a cap
when this is the lower level and of a cup when it is the upper one, with the curl of the sign at the
level points of the arc.

## Main results

* `Canon.QuantumTrace.exists_capPiece`
* `Canon.QuantumTrace.exists_cupPiece`
-/

noncomputable section

open Set Function Canon.PlanarMatching

namespace Canon.QuantumTrace

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {n : ℕ} {i : Fin (n + 1)} {Q V : Fin n → ℝ → E} {u w p q ρ : ℝ} {g : ℝ → E} {k : ℤ}
  {R : Type*} [CommRing R] (ω : Rˣ)

/-- Stretched, the graphs and the arc are the piece between the two levels. -/
lemma slabPiece_gapGraphs (hpq : p < q) (hQ : ∀ j z, Q j z 2 = z)
    (hg : ∀ t ∈ Icc (0 : ℝ) 1, g t 2 ∈ Icc p q) :
    slabPiece p q ((⋃ j, (fun z => (Q j z, V j z)) '' Icc p q) ∪
        (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1) =
      (⋃ j, (fun z => (stretchGraph p q Q j z, stretchField p q V j z)) '' Icc 0 1) ∪
        (fun t => (stretchPath p q g t, !₂[ρ, 0, 0])) '' Icc 0 1 := by
  have hS : ((⋃ j, (fun z => (Q j z, V j z)) '' Icc p q) ∪
      (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1) ∩ {x | x.1 2 ∈ Icc p q} =
      (⋃ j, (fun z => (Q j z, V j z)) '' Icc p q) ∪
        (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1 := by
    refine inter_eq_left.2 (union_subset (iUnion_subset fun j => ?_) ?_)
    · rintro _ ⟨z, hz, rfl⟩; simpa [hQ] using hz
    · rintro _ ⟨t, ht, rfl⟩; exact hg t ht
  rw [slabPiece, hS, image_union, image_iUnion, image_image]
  refine congrArg₂ (· ∪ ·) (iUnion_congr fun j => ?_) (image_congr fun t _ => ?_)
  · conv_lhs => rw [← uIcc_of_le hpq.le, ← image_stretch hpq.ne, image_image, image_image]
    refine image_congr fun z _ => Prod.ext ?_ ?_
    · ext r; fin_cases r <;> simp [levelPoint, stretchGraph, stretchPath, levelStretch_eq]
    · ext r; fin_cases r <;> simp [levelPoint, stretchField, deriv_levelStretch, div_eq_inv_mul]
  · refine Prod.ext ?_ ?_
    · ext r; fin_cases r <;> simp [levelPoint, stretchPath, levelStretch_eq]
    · ext r; fin_cases r <;> simp [levelPoint]

/-- **A piece with a maximum.** The ends of the arc are on the lower level. -/
theorem exists_capPiece (hpq : p < q) (h : IsGapGraphs i Q V u w (Icc p q))
    (hVp : ∀ j, V j p 2 = 0) (hVq : ∀ j, V j q 2 = 0) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Icc 0 1))
    (hinj : InjOn (fun t => (g t 0, g t 2)) (Icc 0 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (derivWithin g (Icc 0 1) t) ≠ 0)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, g t 0 ∈ Icc u w)
    (hlev : ∀ t ∈ Ioo (0 : ℝ) 1, g t 2 ∈ Ioo p q) (hend : ∀ c : Fin 2, g ((c : ℕ) : ℝ) 2 = p)
    (htr : ∀ c : Fin 2, derivWithin g (Icc (0 : ℝ) 1) ((c : ℕ) : ℝ) 2 ≠ 0) (hρ : 0 < ρ)
    (hk : k = 0 ∨ k = 1) (hside : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t 2 = 0 →
      0 < (1 - 2 * (k : ℝ)) * (derivWithin g (Icc 0 1) t 0 * derivWithin g (Icc 0 1) t 1)) :
    ∃ (e : Fin (n + 1) × Fin 2 ≃ Fin (n + 2) ⊕ Fin n) (γ W : Fin (n + 1) ⊕ Fin 0 → ℝ → E),
      IsSlabPiece p q ((⋃ j, (fun z => (Q j z, V j z)) '' Icc p q) ∪
        (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1) e γ W ∧
      slabValue ω e (γ, W) = ((curlFactor ω ^ k : Rˣ) : R) •
        weightMatrix (cupWeight ω) (capWeight ω) (capAt i) := by
  have hd := sub_pos.2 hpq
  have h' : IsGapGraphs i Q V u w (uIcc p q) := by rwa [uIcc_of_le hpq.le]
  have hlev' : ∀ t ∈ Ioo (0 : ℝ) 1, (g t 2 - p) / (q - p) ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rw [mem_Ioo, lt_div_iff₀ hd, div_lt_iff₀ hd]
    constructor <;> linarith [(hlev t ht).1, (hlev t ht).2]
  obtain ⟨e, γ, W, hb, hpts, hval, -⟩ := exists_capLayer ω
    (h'.isCapLayer hpq.ne hg hinj himm hgap hlev' hend htr) h'.contDiff_stretchField
    (stretchField_end hVp hVq) (fun j z hz => h'.stretchField_half hpq.ne j hz) hρ hk
    fun t ht h2 => by
      rw [derivWithin_stretchPath hg ht] at h2 ⊢
      simpa using hside t ht (by simpa [hd.ne'] using h2)
  refine ⟨e, γ, W, ⟨hb, hpts.trans
    (slabPiece_gapGraphs hpq h.apply_two fun t ht => ?_).symm⟩, hval⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · have := hend 0; simp at this; simp [this, hpq.le]
  · have := hend 1; simp at this; simp [this, hpq.le]
  · exact Ioo_subset_Icc_self (hlev t ht')

/-- **A piece with a minimum.** The ends of the arc are on the upper level. -/
theorem exists_cupPiece (hpq : p < q) (h : IsGapGraphs i Q V u w (Icc p q))
    (hVp : ∀ j, V j p 2 = 0) (hVq : ∀ j, V j q 2 = 0) (hg : ContDiffOn ℝ (⊤ : ℕ∞) g (Icc 0 1))
    (hinj : InjOn (fun t => (g t 0, g t 2)) (Icc 0 1))
    (himm : ∀ t ∈ Icc (0 : ℝ) 1, frontProjection (derivWithin g (Icc 0 1) t) ≠ 0)
    (hgap : ∀ t ∈ Icc (0 : ℝ) 1, g t 0 ∈ Icc u w)
    (hlev : ∀ t ∈ Ioo (0 : ℝ) 1, g t 2 ∈ Ioo p q) (hend : ∀ c : Fin 2, g ((c : ℕ) : ℝ) 2 = q)
    (htr : ∀ c : Fin 2, derivWithin g (Icc (0 : ℝ) 1) ((c : ℕ) : ℝ) 2 ≠ 0) (hρ : 0 < ρ)
    (hk : k = 0 ∨ k = 1) (hside : ∀ t ∈ Icc (0 : ℝ) 1, derivWithin g (Icc 0 1) t 2 = 0 →
      0 < (1 - 2 * (k : ℝ)) * (derivWithin g (Icc 0 1) t 0 * derivWithin g (Icc 0 1) t 1)) :
    ∃ (e : Fin (n + 1) × Fin 2 ≃ Fin n ⊕ Fin (n + 2)) (γ W : Fin (n + 1) ⊕ Fin 0 → ℝ → E),
      IsSlabPiece p q ((⋃ j, (fun z => (Q j z, V j z)) '' Icc p q) ∪
        (fun t => (g t, !₂[ρ, 0, 0])) '' Icc 0 1) e γ W ∧
      slabValue ω e (γ, W) = ((curlFactor ω ^ (-k) : Rˣ) : R) •
        weightMatrix (cupWeight ω) (capWeight ω) (cupAt i) := by
  have hd := sub_pos.2 hpq
  have h' : IsGapGraphs i Q V u w (uIcc q p) := by rwa [uIcc_of_ge hpq.le]
  have h'' : IsGapGraphs i Q V u w (uIcc p q) := by rwa [uIcc_of_le hpq.le]
  have hlev' : ∀ t ∈ Ioo (0 : ℝ) 1, (g t 2 - q) / (p - q) ∈ Ioo (0 : ℝ) 1 := fun t ht => by
    rw [mem_Ioo, lt_div_iff_of_neg (sub_neg.2 hpq), div_lt_iff_of_neg (sub_neg.2 hpq)]
    constructor <;> linarith [(hlev t ht).1, (hlev t ht).2]
  have hflip : ∀ (x : E) (z : ℝ), z = x 2 →
      !₂[x 0, x 1, (z - q) / (p - q)] = slabFlip !₂[x 0, x 1, (z - p) / (q - p)] := fun x z hz => by
    ext r; fin_cases r <;> simp
    field_simp [hd.ne', (sub_neg.2 hpq).ne]
    ring
  have hlayer : IsCapLayer i (fun j z => slabFlip (stretchGraph p q Q j (1 - z)))
      (slabFlip ∘ stretchPath p q g) := by
    convert h'.isCapLayer hpq.ne' hg hinj himm hgap hlev' hend htr using 1
    · funext j z
      simp only [stretchGraph]
      rw [show q + (p - q) * z = p + (q - p) * (1 - z) by ring]
      exact (hflip _ _ rfl).symm
    · exact funext fun t => (hflip _ _ rfl).symm
  obtain ⟨e, γ, W, hb, hpts, hval⟩ := exists_cupLayer ω hlayer
    (contDiffOn_stretchPath hg) h''.contDiff_stretchGraph h''.contDiff_stretchField
    (stretchField_end hVp hVq) (fun j z hz => h''.stretchField_half hpq.ne j hz) hρ hk
    fun t ht h2 => by
      rw [derivWithin_stretchPath hg ht] at h2 ⊢
      simpa using hside t ht (by simpa [hd.ne'] using h2)
  refine ⟨e, γ, W, ⟨hb, hpts.trans
    (slabPiece_gapGraphs hpq h.apply_two fun t ht => ?_).symm⟩, hval⟩
  rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | ht'
  · have := hend 0; simp at this; simp [this, hpq.le]
  · have := hend 1; simp at this; simp [this, hpq.le]
  · exact Ioo_subset_Icc_self (hlev t ht')

end Canon.QuantumTrace
