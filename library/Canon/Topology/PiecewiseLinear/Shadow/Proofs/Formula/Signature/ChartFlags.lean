/-
The cells of the flags of a triangle in a product chart.
-/
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.BlockTurning
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.ChartOrientation
import Canon.Topology.PiecewiseLinear.Shadow.Proofs.Formula.Signature.JunctionCone

/-!
# Flags in product charts

In a product chart of the block of a triangle the cell it shares with the block of a face is the
arc of the face times the square around, and the cell of a flag is one point of the rim times
that square.  The rim of the square inside is made of segments from the centres of these points to
those of the arcs.

## Main results

* `ShadowSignature.IsTriangleChart.sheet_zero`: the square around in the chart.
* `ShadowSignature.IsTriangleChart.sheet_mem_junction`: the cells of the faces.
* `ShadowSignature.IsTriangleChart.exists_sheet_of_flag`: the cell of a flag.
* `ShadowSignature.segment_subset_arc`: the segments of the rim.
-/

noncomputable section

open Set Metric Geometry Geometry.SimplicialComplex Canon Canon.Ends
open Canon.GluingSpines (chainSet restrict fullSet isCompact_chainSet)
open Canon.MarkedSphere (toComplex)
open HandleCalculus HandleCalculus.LineField

namespace ShadowSignature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
  {K : SimplicialComplex ℝ E} {c c₁ : Finset E → E} {hc : IsCentreMap K c} {X : Set E}
  {σ : Finset E}

/-- A point of a block off the polyhedron is beyond the face. -/
theorem mem_beyondSet_of_block (hc₁ : IsCentreMap (derived K c hc) c₁) (hfull : fullSet K X = X)
    (hσ : σ ∈ K.faces) (hσX : ↑σ ⊆ X) {x : E} (hx : x ∈ dualCell (derived K c hc) c₁ {c σ})
    (hxX : x ∉ X) : x ∈ beyondSet K c σ :=
  mem_beyondSet_of_nearSet hc hfull hσX
    (mem_nearSet_of_cell hc₁ (τ := σ) hσ (by simpa using hx)) hxX

/-- **The segments of an arc.**  The segment from the centre of the pair of a face and a triangle
to that of a flag through them lies in the arc of the face. -/
theorem segment_subset_arc {v : E} {e τ : Finset E}
    (hv : {v} ∈ K.faces) (he : e ∈ K.faces) (hσ : σ ∈ K.faces) (hve : {v} ⊂ e) (heσ : e ⊂ σ)
    (hτ : τ = {v} ∨ τ = e) :
    segment ℝ (c₁ {c σ, c τ}) (c₁ {c {v}, c e, c σ}) ⊆
      chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r} := by
  have hτσ : τ ⊆ σ := by
    rcases hτ with rfl | rfl
    exacts [(hve.trans heσ).subset, heσ.subset]
  have hτK : τ ∈ K.faces := by
    rcases hτ with rfl | rfl <;> assumption
  have hτm : c τ ∈ ({c {v}, c e, c σ} : Finset E) := by rcases hτ with rfl | rfl <;> simp
  have h₃ : ({c {v}, c e, c σ} : Finset E) ∈ (derived K c hc).faces := mem_derived.2
    ⟨{{v}, e, σ}, ⟨by simp [hv, he, hσ], by
      simp [hve.subset (Finset.mem_singleton_self v), heσ.subset,
        heσ.subset (hve.subset (Finset.mem_singleton_self v))]⟩, by simp, by simp⟩
  have h₂ : ({c σ, c τ} : Finset E) ⊆ {c {v}, c e, c σ} :=
    Finset.insert_subset (by simp) (Finset.singleton_subset_iff.2 hτm)
  have hchain : IsFaceChain (derived K c hc)
      (Finset.univ.image ![({c σ, c τ} : Finset E), {c {v}, c e, c σ}]) := by
    refine ⟨fun r hr => ?_, fun r hr q hq => ?_⟩
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      fin_cases i
      exacts [(derived K c hc).down_closed h₃ h₂ (Finset.insert_nonempty _ _), h₃]
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hq
      fin_cases i <;> fin_cases j
      exacts [.inl subset_rfl, .inl h₂, .inr h₂, .inl subset_rfl]
  have hlow : ∀ i, ![({c σ, c τ} : Finset E), {c {v}, c e, c σ}] i ∈
      {r ∈ lowChains K c σ | c τ ∈ r} := by
    intro i
    fin_cases i <;> refine ⟨⟨by simp, fun r hr hm => ?_⟩, by first | exact hτm | simp⟩ <;>
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta, Fin.mk_one,
        Finset.mem_insert, Finset.mem_singleton] at hm
    · rcases hm with h | h
      exacts [(hc.injOn hr hσ h).le, hc.injOn hr hτK h ▸ hτσ]
    · rcases hm with h | h | h
      exacts [hc.injOn hr hv h ▸ (hve.trans heσ).subset, hc.injOn hr he h ▸ heσ.subset,
        (hc.injOn hr hσ h).le]
  intro y hy
  obtain ⟨a, b, ha, hb, hab, rfl⟩ := hy
  have hmem := sum_smul_mem_chainSet (c := c₁) (I := Finset.univ) hchain (fun i _ => hlow i)
    (l := ![a, b]) (fun i _ => by fin_cases i <;> assumption) (by simpa [Fin.sum_univ_two] using hab)
  simpa [Fin.sum_univ_two] using hmem

namespace IsTriangleChart

variable {hc₁ : IsCentreMap (derived K c hc) c₁} {g : (Fin 4 → ℝ) → E}
  {α β : (Fin 2 → ℝ) → E} (hg : IsTriangleChart hc₁ X σ g α β)
include hg

/-- The coordinate inside of a point of an arc is on the boundary of the square. -/
theorem squareCoord_arc {τ : Finset E} (hτ : τ ∈ K.faces) (hσ : σ ∈ K.faces) (hτσ : τ ⊂ σ) {y : E}
    (hy : y ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) :
    toComplex.symm (squareCoord α y) ∈ plSphere 1 ∧
      α (toComplex.symm (squareCoord α y)) = y := by
  have hne : c τ ≠ c σ := fun e => hτσ.ne (hc.injOn hτ hσ e)
  have hrim : y ∈ α '' plSphere 1 := hg.low_rim ▸ chainSet_mono
    (S' := lowChains K c σ \ {{c σ}})
    (fun r hr => ⟨hr.1, fun e => hne (Finset.mem_singleton.1 ((mem_singleton_iff.1 e) ▸ hr.2))⟩) hy
  obtain ⟨p, hp, rfl⟩ := hrim
  simp only [squareCoord, ContinuousLinearEquiv.symm_apply_apply,
    hg.bijOn_low.bijOn.injOn.leftInvOn_invFunOn hp.1]
  exact ⟨hp, trivial⟩

variable [FiniteDimensional ℝ E] (hσ : σ ∈ K.faces)
include hσ

/-- The square around is the part of the chart over the centre. -/
theorem sheet_zero {z : ℂ} (hz : toComplex.symm z ∈ plBall 2) :
    g (sheetCoord.symm (0, z)) = β (toComplex.symm z) := by
  have hq := sheetCoord_symm_mem (u := 0) (by simp [plBall]) hz
  have hup := hg.bijOn_up.bijOn.mapsTo hz
  have hB : β (toComplex.symm z) ∈ dualCell (derived K c hc) c₁ {c σ} := by
    rw [dualCell_eq_chainSet]
    exact chainSet_mono (fun r hr => Finset.singleton_subset_iff.2 hr.1) hup
  rw [← invFunOn_splitMap hc₁ hσ (hg.bijOn.bijOn.mapsTo hq), ← invFunOn_splitMap hc₁ hσ hB,
    hg.split _ hq, splitMap_of_upChains hσ hup, planeCoord_sheetCoord_symm,
    normalCoord_sheetCoord_symm, map_zero, hg.low_zero]

/-- **The cells of the faces.** -/
theorem sheet_mem_junction {τ : Finset E} (hτ : τ ∈ K.faces) (hτσ : τ ⊂ σ) {y : E}
    (hy : y ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c τ ∈ r}) {z : ℂ}
    (hz : toComplex.symm z ∈ plBall 2) :
    g (sheetCoord.symm (squareCoord α y, z)) ∈ dualCell (derived K c hc) c₁ {c τ, c σ} ∧
      (z ≠ 0 → g (sheetCoord.symm (squareCoord α y, z)) ∉ X) := by
  obtain ⟨hs, hαy⟩ := hg.squareCoord_arc hτ hσ hτσ hy
  have hq := sheetCoord_symm_mem hs.1 hz
  refine ⟨?_, fun hz0 h => hz0 ?_⟩
  · have hm := (invFunOn_mem_junction hc₁ hσ hτ hτσ.subset hy
      (hg.bijOn_up.bijOn.mapsTo hz)).1
    rw [show (y, β (toComplex.symm z)) = splitMap σ hc₁ (g (sheetCoord.symm (squareCoord α y, z)))
      by rw [hg.split _ hq, planeCoord_sheetCoord_symm, normalCoord_sheetCoord_symm, hαy],
      invFunOn_splitMap hc₁ hσ (hg.bijOn.bijOn.mapsTo hq)] at hm
    rwa [Finset.pair_comm]
  · simpa [normalCoord_sheetCoord_symm] using (hg.mem_iff _ hq).1 h

/-- **The cell of a flag.** -/
theorem exists_sheet_of_flag {v : E} {e : Finset E} (hv : {v} ∈ K.faces) (he : e ∈ K.faces)
    (hve : {v} ⊂ e) (heσ : e ⊂ σ) (hσ3 : σ.card = 3) {x : E}
    (hx : x ∈ dualCell (derived K c hc) c₁ {c {v}, c e, c σ}) (hxX : x ∉ X) :
    ∃ z : ℂ, toComplex.symm z ∈ plBall 2 ∧ z ≠ 0 ∧
      x = g (sheetCoord.symm (squareCoord α (c₁ {c {v}, c e, c σ}), z)) := by
  have hxB : x ∈ dualCell (derived K c hc) c₁ {c σ} := dualCell_anti (by simp) hx
  obtain ⟨q, hq, rfl⟩ := hg.bijOn.bijOn.surjOn hxB
  set a := c₁ {c {v}, c e, c σ}
  have harc : a ∈ chainSet (derived K c hc) c₁ {r ∈ lowChains K c σ | c e ∈ r} :=
    segment_subset_arc hv he hσ hve heσ (.inr rfl) (right_mem_segment ℝ _ _)
  have hfst : (splitMap σ hc₁ (g q)).1 = a := by
    rw [dualCell_eq_chainSet] at hx
    obtain ⟨C, l, hC, hCS, hl, -, hl1, hsum⟩ := exists_weights_of_mem_chainSet hc₁ hx
    rw [← hsum, splitMap_sum_smul hC (fun r _ => hl r) hl1]
    refine (Finset.sum_congr rfl (g := fun r => l r • a) fun r hr => ?_).trans (by rw [← Finset.sum_smul, hl1, one_smul])
    have hsub : ({c {v}, c e, c σ} : Finset E) ⊆ r := hCS hr
    have hσr : c σ ∈ r := hsub (by simp)
    congr 2
    refine Finset.Subset.antisymm (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨D, hD, -, hDr⟩ := mem_derived.1 (hC.1 r hr)
      obtain ⟨τ, hτD, rfl⟩ := Finset.mem_image.1 (hDr ▸ (Finset.mem_inter.1 hy).1 : y ∈ D.image c)
      have hτσ := ((mem_lowPart hc hσ (hD.1 τ hτD)).1 hy).2
      have hin : ∀ u ∈ K.faces, c u ∈ r → u ∈ D := fun u hu hur => by
        obtain ⟨u', hu', hue⟩ := Finset.mem_image.1 (hDr.symm ▸ hur : c u ∈ D.image c)
        exact hc.injOn (hD.1 u' hu') hu hue ▸ hu'
      have hcmp : ∀ u ∈ K.faces, c u ∈ r → τ.card = u.card → τ = u := fun u hu hur hcard =>
        (hD.2 τ hτD u (hin u hu hur)).elim (fun h => Finset.eq_of_subset_of_card_le h hcard.ge)
          fun h => (Finset.eq_of_subset_of_card_le h hcard.le).symm
      have h1 := (K.nonempty_of_mem_faces (hD.1 τ hτD)).card_pos
      have h3 := Finset.card_le_card hτσ
      have he2 : e.card = 2 := by
        have := Finset.card_lt_card hve; have := Finset.card_lt_card heσ; simp at *; omega
      rcases (show τ.card = ({v} : Finset E).card ∨ τ.card = e.card ∨ τ.card = σ.card by
        simp only [Finset.card_singleton]; omega) with h | h | h
      · rw [hcmp _ hv (hsub (by simp)) h]; simp
      · rw [hcmp _ he (hsub (by simp)) h]; simp
      · rw [hcmp _ hσ hσr h]; simp
    · have key : ∀ u ∈ K.faces, u ⊆ σ → c u ∈ r → c u ∈ lowPart c σ r := fun u hu huσ hur =>
        (mem_lowPart hc hσ hu).2 ⟨hur, huσ⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      exacts [key _ hv (hve.trans heσ).subset (hsub (by simp)), key _ he heσ.subset (hsub (by simp)),
        key _ hσ subset_rfl hσr]
  rw [hg.split q hq] at hfst
  obtain ⟨hs, hαy⟩ := hg.squareCoord_arc he hσ heσ harc
  have hpq : toComplex.symm (LineField.planeCoord q) ∈ plBall 2 := fun i => by
    fin_cases i
    · simpa [toComplex, LineField.planeCoord] using abs_le.2 ⟨hq.1 0, hq.2 0⟩
    · simpa [toComplex, LineField.planeCoord] using abs_le.2 ⟨hq.1 1, hq.2 1⟩
  have hp : LineField.planeCoord q = squareCoord α a :=
    toComplex.symm.injective (hg.bijOn_low.bijOn.injOn hpq hs.1 (hfst.trans hαy.symm))
  refine ⟨normalCoord q, fun i => ?_, fun h => hxX ((hg.mem_iff q hq).2 h), ?_⟩
  · fin_cases i
    · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 2, hq.2 2⟩
    · simpa [toComplex, normalCoord] using abs_le.2 ⟨hq.1 3, hq.2 3⟩
  · rw [← hp]
    congr 1
    rw [eq_comm, LinearEquiv.symm_apply_eq]
    rfl

end IsTriangleChart

end ShadowSignature
