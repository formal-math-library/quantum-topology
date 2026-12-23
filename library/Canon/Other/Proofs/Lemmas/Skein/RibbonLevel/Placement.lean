import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Beside
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Cluster
import Canon.Other.Proofs.Lemmas.Skein.RibbonLevel.Rotation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Bundles of strands among other strands

A cluster that turns between standing strands gives the full turn between them. A narrow bundle of
strands on a line along the `x`-axis, framed as in a drawing and carried along any path of the
other points, crosses them as one strand would, so every word inside the bundle slides along it.

## Main definitions

* `Canon.Skein.RibbonLevel.IsFlatBundle`: a narrow flat bundle among other points.

## Main results

* `Canon.Skein.RibbonLevel.wordIsotopic_levelWord_turned_beside`: a turn among standing strands.
* `Canon.Skein.RibbonLevel.wordIsotopic_levelWord_carried`: words slide along carried bundles.
-/

noncomputable section

open Set Filter Real
open scoped Topology

namespace Canon.Skein.RibbonLevel

open SlicedTangle

universe u v w w'

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v} {ι : Type w}
  {ι' : Type w'} [Fintype ι] [Fintype ι'] {e : ι → TangleEnd κ}

section Turn

variable {n : ℕ} {b : Level (Fin n)} (g : Fin n → TangleEnd κ)

/-- A cluster turned once between standing strands gives the full turn padded by them. -/
theorem wordIsotopic_levelWord_turned_beside (o : Bool) {a : Level ι}
    (hax : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (g j))
    (hmono : StrictMono fun j => (b j).1.1) (c : ℝ × ℝ) (ha : IsLevel a)
    (hne : ∀ i, (a i).1.1 ≠ c.1) (hnear : ∀ i j, |(b j).1.1| < |(a i).1.1 - c.1|) :
    WordIsotopic (Coupon := Coupon)
      ((leftPart a c.1).map e ++ ((List.finRange n).map g ++ (rightPart a c.1).map e))
      ((leftPart a c.1).map e ++ ((List.finRange n).map g ++ (rightPart a c.1).map e))
      (levelWord (Sum.elim e g)
        (fun u => Sum.elim a (turned (bif o then 2 * π * u else -(2 * π * u)) c b)) 0 1)
      ((fullTurnWord o ((List.finRange n).map g)).map
        (Slice.whisker · ((leftPart a c.1).map e) ((rightPart a c.1).map e))) := by
  set γ : ℝ → Level (Fin n) := fun u => turned (bif o then 2 * π * u else -(2 * π * u)) c b
  have hbeside : ∀ φ, IsBeside a c.1 (turned φ c b) := fun φ => isBeside_of_lt hne fun i j => by
    refine lt_of_le_of_lt ?_ (hnear i j)
    simpa [turned, rotate, (hax j).1, abs_mul] using
      mul_le_mul_of_nonneg_left (abs_cos_le_one φ) (abs_nonneg (b j).1.1)
  have hlev : ∀ u, IsLevel (Sum.elim a (γ u)) := fun u =>
    ha.sumElim_of_ne (isLevel_turned g hax hmono _ c) fun i j h => by
      rcases hbeside (bif o then 2 * π * u else -(2 * π * u)) i with ⟨-, h'⟩ | ⟨-, h'⟩
      exacts [(h' j).ne (congrArg Prod.fst h), (h' j).ne' (congrArg Prod.fst h)]
  have hγ : Continuous γ := continuous_pi fun j => by
    cases o <;> simp only [γ, turned, rotate, cond_true, cond_false] <;> fun_prop
  have hends : ∀ u, u = 0 ∨ u = 1 → levelEnds g (γ u) = (List.finRange n).map g := by
    intro u hu
    rw [levelEnds, listing_turned g hax hmono (.inl ?_) c]
    rcases hu with rfl | rfl <;> cases o <;> simp
  have h := wordIsotopic_levelWord_sumElim (Coupon := Coupon) (e := e) (e' := g) zero_le_one
    hγ.continuousOn (fun u _ => hlev u) fun u _ => hbeside _
  rw [hends 0 (.inl rfl), hends 1 (.inr rfl)] at h
  exact h.trans ((wordIsotopic_levelWord_turned g o hax hmono c
    (isLevelWord_levelWord zero_le_one hγ.continuousOn fun u _ =>
      isLevel_turned g hax hmono _ c)).whisker _ _)

end Turn

section Bundle

variable {n : ℕ}

/-- Legs with the ends `g` on a line along the `x`-axis, in their order and framed as in a drawing,
near their centre against the other points. -/
structure IsFlatBundle (o : Level ι) (c : ℝ × ℝ) (g : Fin n → TangleEnd κ) (b : Level (Fin n)) :
    Prop where
  isLevel : IsLevel o
  ne_centre : ∀ i, (o i).1 ≠ c
  near : ∀ i j, 4 * ‖(b j).1‖ < ‖(o i).1 - c‖
  axis : ∀ j, (b j).1.2 = 0 ∧ (b j).2 = drawnFrame (g j)
  strictMono : StrictMono fun j => (b j).1.1

/-- Offsets multiplied by a number. -/
private def scaled (r : ℝ) (b : Level (Fin n)) : Level (Fin n) :=
  fun j => (r • (b j).1, (b j).2)

omit [Fintype ι] in
/-- A shrunk bundle, shifted by less than half of its distance to the others, makes a level. -/
private theorem IsFlatBundle.isLevel_scaled {o : Level ι} {c : ℝ × ℝ} {g : Fin n → TangleEnd κ}
    {b : Level (Fin n)} (h : IsFlatBundle o c g b) {r : ℝ} (hr : 0 < r) (hr1 : r ≤ 1)
    {η : ℝ × ℝ} (hη : ∀ i, ‖η‖ < ‖(o i).1 - c‖ / 2) :
    IsLevel (Sum.elim o (placed (c + η) (scaled r b))) := by
  refine h.isLevel.sumElim_of_ne ⟨fun i j hij => ?_, fun j hj => ?_⟩ fun i j hij => ?_
  · refine h.strictMono.injective ?_
    simpa [placed, scaled, Prod.ext_iff, hr.ne', (h.axis i).1, (h.axis j).1] using hij
  · simp [placed, scaled, (h.axis j).2, drawnFrame, Prod.ext_iff] at hj
    split_ifs at hj <;> norm_num at hj
  · have h₁ : (o i).1 - c = η + r • (b j).1 := by
      simp only [placed, scaled] at hij
      rw [hij]
      abel
    have h₂ : ‖r • (b j).1‖ ≤ ‖(b j).1‖ := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_left (norm_nonneg _) hr1
    have h₃ := norm_add_le η (r • (b j).1)
    rw [← h₁] at h₃
    linarith [h.near i j, hη i, norm_nonneg ((b j).1)]

omit [Fintype ι] in
/-- Where the other points are beside the bundle they are beside the shrunk one. -/
private theorem IsBeside.scaled {o : Level ι} {c : ℝ × ℝ} {b : Level (Fin n)}
    (h : IsBeside o c.1 (placed c b)) {r : ℝ} (hr : 0 ≤ r) (hr1 : r ≤ 1) :
    IsBeside o c.1 (placed c (scaled r b)) := by
  intro i
  rcases h i with ⟨hi, h'⟩ | ⟨hi, h'⟩
  · refine .inl ⟨hi, fun j => ?_⟩
    have := h' j
    simp only [placed, RibbonLevel.scaled, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
    rcases le_total 0 (b j).1.1 with hb | hb
    · nlinarith [mul_nonneg hr hb]
    · nlinarith [mul_le_mul_of_nonpos_right hr1 hb]
  · refine .inr ⟨hi, fun j => ?_⟩
    have := h' j
    simp only [placed, RibbonLevel.scaled, Prod.fst_add, Prod.smul_fst, smul_eq_mul] at this ⊢
    rcases le_total 0 (b j).1.1 with hb | hb
    · nlinarith [mul_le_mul_of_nonneg_right hr1 hb]
    · nlinarith [mul_nonpos_of_nonneg_of_nonpos hr hb]

/-- Shrinking and shifting a bundle in the middle of its path keeps the word. -/
private theorem wordIsotopic_levelWord_shrink {g : Fin n → TangleEnd κ} {γ : ℝ → Level ι}
    {c η : ℝ → ℝ × ℝ} {b : ℝ → Level (Fin n)} {p q δ : ℝ} (hpq : p ≤ q)
    (hγ : ContinuousOn γ (Icc p q)) (hc : ContinuousOn c (Icc p q))
    (hη : ContinuousOn η (Icc p q)) (hb : ContinuousOn b (Icc p q))
    (hfl : ∀ u ∈ Icc p q, IsFlatBundle (γ u) (c u) g (b u))
    (hsmall : ∀ u ∈ Icc p q, ∀ i, ‖η u‖ < ‖(γ u i).1 - c u‖ / 2)
    (hηp : η p = 0) (hηq : η q = 0) (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hp : IsBeside (γ p) (c p).1 (placed (c p) (b p)))
    (hq : IsBeside (γ q) (c q).1 (placed (c q) (b q))) :
    WordIsotopic (Coupon := Coupon)
      ((leftPart (γ p) (c p).1).map e ++ ((List.finRange n).map g ++
        (rightPart (γ p) (c p).1).map e))
      ((leftPart (γ q) (c q).1).map e ++ ((List.finRange n).map g ++
        (rightPart (γ q) (c q).1).map e))
      (levelWord (Sum.elim e g) (fun u => Sum.elim (γ u) (placed (c u) (b u))) p q)
      (levelWord (Sum.elim e g)
        (fun u => Sum.elim (γ u) (placed (c u + η u) (scaled δ (b u)))) p q) := by
  set H : ℝ × ℝ → Level (ι ⊕ Fin n) := fun x => Sum.elim (γ x.1)
    (placed (c x.1 + x.2 • η x.1) (scaled (1 - x.2 + x.2 * δ) (b x.1)))
  have hμ : ∀ r ∈ Icc (0 : ℝ) 1, 0 < 1 - r + r * δ ∧ 1 - r + r * δ ≤ 1 := fun r hr =>
    ⟨by nlinarith [hr.1, hr.2, mul_nonneg hr.1 hδ.le], by nlinarith [hr.1]⟩
  have hH : ContinuousOn H (Icc p q ×ˢ Icc 0 1) := by
    have hfst : MapsTo Prod.fst (Icc p q ×ˢ Icc (0 : ℝ) 1) (Icc p q) := fun _ hx => hx.1
    have hb' := hb.comp continuousOn_fst hfst
    refine continuousOn_sumElim (hγ.comp continuousOn_fst hfst) (continuousOn_pi.2 fun j => ?_)
    have hj := continuousOn_pi.1 hb' j
    simp only [placed, scaled]
    exact (((hc.comp continuousOn_fst hfst).add
      (continuousOn_snd.smul (hη.comp continuousOn_fst hfst))).add
      (((continuousOn_const.sub continuousOn_snd).add
        (continuousOn_snd.mul continuousOn_const)).smul hj.fst)).prodMk hj.snd
  have hlev : ∀ x ∈ Icc p q ×ˢ Icc (0 : ℝ) 1, IsLevel (H x) := fun x hx => by
    refine (hfl _ hx.1).isLevel_scaled (hμ _ hx.2).1 (hμ _ hx.2).2 fun i => lt_of_le_of_lt ?_
      (hsmall _ hx.1 i)
    rw [norm_smul, Real.norm_of_nonneg hx.2.1]
    exact mul_le_of_le_one_left (norm_nonneg _) hx.2.2
  have hends : ∀ u ∈ Icc p q, η u = 0 → IsBeside (γ u) (c u).1 (placed (c u) (b u)) →
      ∀ r ∈ Icc (0 : ℝ) 1, levelEnds (Sum.elim e g) (H (u, r)) =
        (leftPart (γ u) (c u).1).map e ++
          ((List.finRange n).map g ++ (rightPart (γ u) (c u).1).map e) := by
    intro u hu hη0 hside r hr
    have hl := hlev (u, r) ⟨hu, hr⟩
    simp only [H, hη0, smul_zero, add_zero] at hl ⊢
    rw [levelEnds_sumElim e g hl (hside.scaled (hμ r hr).1.le (hμ r hr).2), levelEnds,
      listing_eq_finRange hl.inr fun i j hij => ?_]
    simpa [placed, scaled] using mul_lt_mul_of_pos_left ((hfl u hu).strictMono hij) (hμ r hr).1
  have side : ∀ u ∈ Icc p q, η u = 0 → IsBeside (γ u) (c u).1 (placed (c u) (b u)) →
      ∀ w : List (Slice κ Coupon), IsLevelWord (Sum.elim e g) (fun r => H (u, r)) 0 1 w →
        WordIsotopic
          ((leftPart (γ u) (c u).1).map e ++
            ((List.finRange n).map g ++ (rightPart (γ u) (c u).1).map e))
          ((leftPart (γ u) (c u).1).map e ++
            ((List.finRange n).map g ++ (rightPart (γ u) (c u).1).map e)) w [] := by
    intro u hu hη0 hside w hw
    set d : ℝ → Level (Fin n) := fun r => placed (c u) (scaled (1 - r + r * δ) (b u))
    have hd : (fun r => H (u, r)) = fun r => Sum.elim (γ u) (d r) := by
      funext r
      simp [H, d, hη0]
    rw [hd] at hw
    obtain ⟨w', hw', rfl⟩ := hw.exists_whisker fun r hr => hside.scaled (hμ r hr).1.le (hμ r hr).2
    have hmono : ∀ r ∈ Icc (0 : ℝ) 1, StrictMono fun j => (d r j).1.1 := fun r hr i j hij => by
      simpa [d, placed, scaled] using
        mul_lt_mul_of_pos_left ((hfl u hu).strictMono hij) (hμ r hr).1
    have hdlev : ∀ r ∈ Icc (0 : ℝ) 1, IsLevel (d r) := fun r hr => by
      simpa [H, d, hη0] using (hlev (u, r) ⟨hu, hr⟩).inr
    have hlist := fun r hr => listing_eq_finRange (hdlev r hr) (hmono r hr)
    have h0 := left_mem_Icc.2 (zero_le_one (α := ℝ))
    have h1 := right_mem_Icc.2 (zero_le_one (α := ℝ))
    have hnil := (hw'.wordIsotopic_nil (Continuous.continuousOn (continuous_pi fun j => by
      simp only [d, placed, scaled]; fun_prop)) (fun r hr => (hlist r hr).trans (hlist 0 h0).symm)
      fun j r _ => frameArg_ne_pi (by
        simp only [d, placed, scaled, ((hfl u hu).axis j).2, drawnFrame]
        cases (g j).2 <;> simp)).cast (s' := (List.finRange n).map g)
      (t' := (List.finRange n).map g) (by rw [levelEnds, hlist 0 h0])
      (by rw [levelEnds, hlist 1 h1])
    simpa using hnil.whisker ((leftPart (γ u) (c u).1).map e) ((rightPart (γ u) (c u).1).map e)
  have h01 : (0 : ℝ) ≤ 1 := zero_le_one
  have hslice : ∀ r ∈ Icc (0 : ℝ) 1, IsLevelWord (Coupon := Coupon) (Sum.elim e g)
      (fun u => H (u, r)) p q (levelWord (Sum.elim e g) (fun u => H (u, r)) p q) := fun r hr =>
    isLevelWord_levelWord hpq (hH.comp (Continuous.prodMk_left r).continuousOn
      fun _ hu => ⟨hu, hr⟩) fun u hu => hlev _ ⟨hu, hr⟩
  have hcol : ∀ u ∈ Icc p q, IsLevelWord (Coupon := Coupon) (Sum.elim e g)
      (fun r => H (u, r)) 0 1 (levelWord (Sum.elim e g) (fun r => H (u, r)) 0 1) := fun u hu =>
    isLevelWord_levelWord h01 (hH.comp (Continuous.prodMk_right u).continuousOn
      fun _ hr => ⟨hu, hr⟩) fun r hr => hlev _ ⟨hu, hr⟩
  have hb0 := hslice 0 (left_mem_Icc.2 h01)
  have ht1 := hslice 1 (right_mem_Icc.2 h01)
  have hpm := left_mem_Icc.2 hpq
  have hqm := right_mem_Icc.2 hpq
  have sq := wordIsotopic_square hpq h01 hH hlev hb0 (hcol q hqm) (hcol p hpm) ht1
  rw [hends p hpm hηp hp 0 (left_mem_Icc.2 h01),
    hends q hqm hηq hq 1 (right_mem_Icc.2 h01)] at sq
  have hpath0 := hb0.isPath
  have hpath1 := ht1.isPath
  rw [hends p hpm hηp hp 0 (left_mem_Icc.2 h01),
    hends q hqm hηq hq 0 (left_mem_Icc.2 h01)] at hpath0
  rw [hends p hpm hηp hp 1 (right_mem_Icc.2 h01),
    hends q hqm hηq hq 1 (right_mem_Icc.2 h01)] at hpath1
  have s₁ := ((side q hqm hηq hq _ (hcol q hqm)).symm).appendLeft hpath0
  have s₂ := (side p hpm hηp hp _ (hcol p hpm)).appendRight hpath1
  have h := s₁.trans (sq.trans s₂)
  simp only [List.append_nil, List.nil_append] at h
  have e₀ : (fun u => H (u, 0)) = fun u => Sum.elim (γ u) (placed (c u) (b u)) := by
    funext u
    have h : scaled 1 (b u) = b u := funext fun j => by simp [scaled]
    simp [H, h]
  have e₁ : (fun u => H (u, 1)) =
      fun u => Sum.elim (γ u) (placed (c u + η u) (scaled δ (b u))) := by
    funext u
    simp [H]
  rwa [e₀, e₁] at h

omit [Fintype ι] [Fintype ι'] in
private theorem pullBlock_map (E : ι' → TangleEnd κ) (f : ι → ι') (o : ι' → Bool)
    (S : List (TangleEnd κ)) (A : List ι) :
    pullBlock (Coupon := Coupon) E o S (A.map f) = pullBlock (E ∘ f) (o ∘ f) S A := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [pullBlock, ih]

omit [Fintype ι] [Fintype ι'] in
private theorem pushBlock_map (E : ι' → TangleEnd κ) (f : ι → ι') (o : ι' → Bool)
    (S : List (TangleEnd κ)) (A : List ι) :
    pushBlock (Coupon := Coupon) E o S (A.map f) = pushBlock (E ∘ f) (o ∘ f) S A := by
  induction A with
  | nil => rfl
  | cons x A ih => simp [pushBlock, ih]

variable (e) in
/-- The depth of a point in a level, ties broken by its number. -/
private def depth (o : Level (ι ⊕ Unit)) (i : ι) : ℝ ×ₗ ℕ :=
  toLex ((o (.inl i)).1.2, (Fintype.equivFin ι i : ℕ))

variable (e) in
/-- The word of a short move of a bundle with the ends `S`, seen as one point of the level `o`,
from among `a` with the centre over `x` to among `a'` with the centre over `x'`. -/
private def bundleStep (o : Level (ι ⊕ Unit)) (a a' : Level ι) (x x' : ℝ)
    (S : List (TangleEnd κ)) : List (Slice κ Coupon) :=
  letI := Classical.decEq ι
  blockWord e (fun i j => decide (depth o j < depth o i))
      (fun i => decide ((o (.inr ())).1.2 < (o (.inl i)).1.2))
      (leftPart a x) (rightPart a x) (leftPart a' x') (rightPart a' x') S ++
    ((curlsWord e (turns e a a') (leftPart a' x')).map
        (Slice.whisker · [] (S ++ (rightPart a' x').map e)) ++
      (curlsWord e (turns e a a') (rightPart a' x')).map
        (Slice.whisker · ((leftPart a' x').map e ++ S) []))

/-- Words slide along a short move of a bundle. -/
private theorem wordIsotopic_bundleStep_natural (o : Level (ι ⊕ Unit)) {a a' : Level ι} {x x' : ℝ}
    (ha : ∀ i, (a i).1.1 ≠ x) (ha' : ∀ i, (a' i).1.1 ≠ x') {s t : List (TangleEnd κ)}
    {v : List (Slice κ Coupon)} (hv : IsPath s v t) :
    WordIsotopic ((leftPart a x).map e ++ (s ++ (rightPart a x).map e))
      ((leftPart a' x').map e ++ (t ++ (rightPart a' x').map e))
      (v.map (Slice.whisker · ((leftPart a x).map e) ((rightPart a x).map e)) ++
        bundleStep e o a a' x x' t)
      (bundleStep e o a a' x x' s ++
        v.map (Slice.whisker · ((leftPart a' x').map e) ((rightPart a' x').map e))) := by
  let := Classical.decEq ι
  have hp := perm_leftPart_rightPart ha ha'
  set A' := leftPart a' x'
  set C' := rightPart a' x'
  have hA := isPath_curlsWord (Coupon := Coupon) e (turns e a a') A'
  have hC := isPath_curlsWord (Coupon := Coupon) e (turns e a a') C'
  have hAw : ∀ S, IsPath (Coupon := Coupon) (A'.map e ++ (S ++ C'.map e))
      ((curlsWord e (turns e a a') A').map (Slice.whisker · [] (S ++ C'.map e)))
      (A'.map e ++ (S ++ C'.map e)) := fun S => by
    simpa using hA.whisker [] (S ++ C'.map e)
  have hCw : ∀ S, IsPath (Coupon := Coupon) (A'.map e ++ (S ++ C'.map e))
      ((curlsWord e (turns e a a') C').map (Slice.whisker · (A'.map e ++ S) []))
      (A'.map e ++ (S ++ C'.map e)) := fun S => by
    simpa using hC.whisker (A'.map e ++ S) []
  have hblock := isPath_blockWord (Coupon := Coupon) e
    (fun i j => decide (depth o j < depth o i))
    (fun i => decide ((o (.inr ())).1.2 < (o (.inl i)).1.2)) hp s
  have h₁ := (wordIsotopic_blockWord_natural (Coupon := Coupon) e
    (fun i j => decide (depth o j < depth o i))
    (fun i => decide ((o (.inr ())).1.2 < (o (.inl i)).1.2)) hp hv).appendRight
    ((hAw t).append (hCw t))
  have h₂ := ((((wordIsotopic_comm hA hv []).symm.whisker [] (C'.map e)).cast
    (s' := A'.map e ++ (s ++ C'.map e)) (t' := A'.map e ++ (t ++ C'.map e))
    (by simp) (by simp)).appendRight (hCw t)).appendLeft hblock
  have h₃ := ((((wordIsotopic_comm hv hC []).whisker (A'.map e) []).cast
    (s' := A'.map e ++ (s ++ C'.map e)) (t' := A'.map e ++ (t ++ C'.map e))
    (by simp) (by simp)).appendLeft (hblock.append (hAw s)))
  simp only [bundleStep, List.map_append, map_whisker_map_whisker, List.append_assoc,
    List.nil_append, List.append_nil] at h₁ h₂ h₃ ⊢
  exact h₁.trans (h₂.trans h₃)

/-- Where all points are close to one level with the bundle in the place of a point, the word of
the bundle is that of the short move. -/
private theorem wordIsotopic_levelWord_bundleStep {o : Level (ι ⊕ Unit)} {γ : ℝ → Level ι}
    {g : Fin n → TangleEnd κ} {d : ℝ → Level (Fin n)} {p q x x' : ℝ} (hpq : p ≤ q)
    (hγ : ContinuousOn γ (Icc p q)) (hd : ContinuousOn d (Icc p q))
    (hγo : ∀ u ∈ Icc p q, IsClose (fun i => o (.inl i)) (γ u))
    {f : ℝ × ℝ} (hleg : ∀ u ∈ Icc p q, ∀ j,
      IsClose o (Sum.elim (γ u) fun _ => ((d u j).1, f)))
    (hframe : ∀ u ∈ Icc p q, ∀ j, (d u j).2 = drawnFrame (g j))
    (hmono : ∀ u ∈ Icc p q, StrictMono fun j => (d u j).1.1)
    (hp : IsBeside (γ p) x (d p)) (hq : IsBeside (γ q) x' (d q)) :
    WordIsotopic (Coupon := Coupon)
      ((leftPart (γ p) x).map e ++ ((List.finRange n).map g ++ (rightPart (γ p) x).map e))
      ((leftPart (γ q) x').map e ++ ((List.finRange n).map g ++ (rightPart (γ q) x').map e))
      (levelWord (Sum.elim e g) (fun u => Sum.elim (γ u) (d u)) p q)
      (bundleStep e o (γ p) (γ q) x x' ((List.finRange n).map g)) := by
  classical
  set E := Sum.elim e g
  set Γ : ℝ → Level (ι ⊕ Fin n) := fun u => Sum.elim (γ u) (d u) with hΓdef
  set k : ι ⊕ Fin n → ℝ ×ₗ ℕ := Sum.elim (depth o)
    fun j => toLex ((o (.inr ())).1.2, Fintype.card ι + j.1) with hkdef
  have hk : Function.Injective k := by
    rintro (i | i) (j | j) h <;>
      simp [k, depth, Fin.val_inj] at h
    · simp [h.2]
    · have := (Fintype.equivFin ι i).2
      omega
    · have := (Fintype.equivFin ι j).2
      omega
    · simp [h]
  have hlev : ∀ u ∈ Icc p q, IsLevel (Γ u) := fun u hu => by
    refine (hγo u hu).isLevel.sumElim_of_ne
      ⟨fun i j h => (hmono u hu).injective (congrArg Prod.fst h), fun j h => ?_⟩ fun i j h => ?_
    · simp [hframe u hu j, drawnFrame, Prod.ext_iff] at h
      split_ifs at h <;> norm_num at h
    · simpa using (hleg u hu j).isLevel.1 (a₁ := .inl i) (a₂ := .inr ()) h
  have hS : ∀ s ∈ Icc p q, ∀ u ∈ Icc p q, ∀ i j, i ≠ j →
      leftOf (Γ s) i j → leftOf (Γ u) j i → ((Γ s j).1.2 < (Γ s i).1.2 ↔ k j < k i) := by
    rintro s hs u hu (i | i) (j | j) hne hl hr
    · obtain ⟨hz, hiff⟩ := (hγo s hs).lt_iff_lt (hγo u hu) (hγo s hs) (i := i) (j := j)
        (by simpa using hne) hl hr
      simp [Γ, k, depth, Prod.Lex.toLex_lt_toLex, hiff, hz.symm]
    · obtain ⟨hz, hiff⟩ := (hleg s hs j).lt_iff_lt (hleg u hu j) (hleg s hs j)
        (i := (Sum.inl i : ι ⊕ Unit)) (j := Sum.inr ()) Sum.inl_ne_inr hl hr
      simp [Γ, k, depth, Prod.Lex.toLex_lt_toLex, hz.symm] at hiff ⊢
      exact hiff
    · obtain ⟨hz, hiff⟩ := (hleg s hs i).lt_iff_lt (hleg u hu i) (hleg s hs i)
        (i := (Sum.inr () : ι ⊕ Unit)) (j := Sum.inl j) Sum.inr_ne_inl hl hr
      simp [Γ, k, depth, Prod.Lex.toLex_lt_toLex, hz.symm] at hiff ⊢
      exact hiff
    · have h₁ : i ≤ j := (hmono s hs).le_iff_le.1 <| by
        rcases of_decide_eq_true hl with h | ⟨h, -⟩
        exacts [h.le, h.le]
      have h₂ : j ≤ i := (hmono u hu).le_iff_le.1 <| by
        rcases of_decide_eq_true hr with h | ⟨h, -⟩
        exacts [h.le, h.le]
      exact absurd (congrArg Sum.inr (le_antisymm h₁ h₂)) hne
  have hF : ∀ s ∈ Icc p q, ∀ i, ‖(Γ s i).2 - (Sum.elim (fun i => o (.inl i))
      (fun j => ((0, 0), drawnFrame (g j))) i).2‖ <
      ‖(Sum.elim (fun i => o (.inl i)) (fun j => ((0, 0), drawnFrame (g j))) i).2‖ / 4 := by
    rintro s hs (i | j)
    · exact (hγo s hs i).1
    · simp [Γ, hframe s hs j, drawnFrame, Prod.norm_def]
      split_ifs <;> norm_num
  have hw := (isLevelWord_levelWord (Coupon := Coupon) (e := E) hpq
    (continuousOn_sumElim hγ hd) hlev).wordIsotopic_stepWord_of_key hk
    (o := Sum.elim (fun i => o (.inl i)) fun j => ((0, 0), drawnFrame (g j))) hS hF
  have hpm := left_mem_Icc.2 hpq
  have hqm := right_mem_Icc.2 hpq
  have lp : listing (Γ p) = (leftPart (γ p) x).map .inl ++
      ((List.finRange n).map .inr ++ (rightPart (γ p) x).map .inl) := by
    rw [listing_sumElim (hlev p hpm) hp, listing_eq_finRange (hlev p hpm).inr (hmono p hpm)]
  have lq : listing (Γ q) = (leftPart (γ q) x').map .inl ++
      ((List.finRange n).map .inr ++ (rightPart (γ q) x').map .inl) := by
    rw [listing_sumElim (hlev q hqm) hq, listing_eq_finRange (hlev q hqm).inr (hmono q hqm)]
  have hperm := perm_leftPart_rightPart hp.ne hq.ne
  have hblock := wordIsotopic_layeredWord_block (Coupon := Coupon) E k
    (Sum.elim (fun i => decide ((o (.inr ())).1.2 < (o (.inl i)).1.2)) fun _ => false)
    (A := (leftPart (γ p) x).map .inl) (B := (List.finRange n).map .inr)
    (C := (rightPart (γ p) x).map .inl) (A' := (leftPart (γ q) x').map .inl)
    (C' := (rightPart (γ q) x').map .inl) (by simpa using hperm.map Sum.inl)
    (lp ▸ nodup_listing _) hk.injOn ?_
  · have hcongr : layeredWord (Coupon := Coupon) E
        (fun i j => decide ((Γ p j).1.2 < (Γ p i).1.2)) (listing (Γ p)) (listing (Γ q)) =
        layeredWord E (fun i j => decide (k j < k i)) (listing (Γ p)) (listing (Γ q)) := by
      refine layeredWord_congr E _ ((listing_perm _).trans (listing_perm _).symm)
        fun i j hl hm => decide_eq_decide.2 (hS p hpm q hqm i j ?_
          (List.pairwise_iff_forall_sublist.1 (pairwise_listing _) hl)
          (List.pairwise_iff_forall_sublist.1 (pairwise_listing _) hm))
      rintro rfl
      simpa using hl.nodup (nodup_listing _)
    have hlegs : curlsWord (Coupon := Coupon) E (turns E (Γ p) (Γ q))
        ((List.finRange n).map .inr) = [] :=
      curlsWord_eq_nil _ (by simp [Γ, turns, hframe p hpm, hframe q hqm])
    have h := hblock.appendRight (isPath_curlsWord (Coupon := Coupon) E (turns E (Γ p) (Γ q))
      ((leftPart (γ q) x').map .inl ++
        ((List.finRange n).map .inr ++ (rightPart (γ q) x').map .inl)))
    rw [← lp, ← lq] at h
    have hsw : stepWord (Coupon := Coupon) E (Γ p) (Γ q) =
        layeredWord E (fun i j => decide (k j < k i)) (listing (Γ p)) (listing (Γ q)) ++
          curlsWord E (turns E (Γ p) (Γ q)) (listing (Γ q)) := by
      rw [← hcongr, stepWord]
      congr!
    rw [← hsw] at h
    refine (hw.trans h).cast ?_ ?_ |>.trans (.of_eq ?_ ?_)
    · rw [levelEnds, lp]
      simp [E, Function.comp_def]
    · rw [levelEnds, lq]
      simp [E, Function.comp_def]
    · have := (hw.trans h).isPath_right
      rw [levelEnds, lp, levelEnds, lq] at this
      simpa [E, lq, Function.comp_def] using this
    · have hcurl : ∀ l : List ι, curlsWord (Coupon := Coupon) E (turns E (Γ p) (Γ q))
          (l.map .inl) = curlsWord e (turns e (γ p) (γ q)) l := fun l => curlsWord_map _ _ _ _
      rw [lq]
      simp [bundleStep, blockWord, curlsWord_append, hlegs, hcurl, pullBlock_map, pushBlock_map,
        ← List.map_append, layeredWord_map _ _ Sum.inl_injective, E, k, Function.comp_def,
        Slice.whisker_whisker]
      simp only [List.map_append, List.map_map, Function.comp_def, Sum.elim_inl, Sum.elim_inr]
      rfl
  · simp only [List.forall_mem_append, List.forall_mem_map]
    refine ⟨fun i _ j _ => ?_, fun i _ j _ => ?_⟩ <;>
    · simp only [k, depth, Sum.elim_inl, Sum.elim_inr, Prod.Lex.toLex_lt_toLex, decide_eq_decide]
      exact ⟨fun h => h.elim id fun h => absurd h.2 (by
        have := (Fintype.equivFin ι i).2
        omega), Or.inl⟩

/-- An offset of second order is at last shorter than the distance to a line moved to first order,
if the line moves or starts apart. -/
private theorem eventually_sq_mul_lt (β : ℝ) {Δ ω : ℝ} (h : 0 < ω ∨ Δ ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ^ 2 * β < |Δ - δ * ω| := by
  by_cases hΔ : Δ = 0
  · have hω := h.resolve_right (not_not.2 hΔ)
    have h₁ : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ * β < ω :=
      (((continuous_id.mul continuous_const).tendsto' 0 0 (by simp)).eventually_lt_const
        hω).filter_mono nhdsWithin_le_nhds
    filter_upwards [h₁, self_mem_nhdsWithin] with δ hδ (hpos : 0 < δ)
    rw [hΔ, zero_sub, abs_neg, abs_of_pos (mul_pos hpos hω), pow_two, mul_assoc]
    exact mul_lt_mul_of_pos_left hδ hpos
  · refine Filter.Eventually.filter_mono nhdsWithin_le_nhds ?_
    exact Tendsto.eventually_lt (y := 0) (z := |Δ|)
      ((by fun_prop : Continuous fun δ : ℝ => δ ^ 2 * β).tendsto' _ _ (by simp))
      ((by fun_prop : Continuous fun δ : ℝ => |Δ - δ * ω|).tendsto' _ _ (by simp))
      (abs_pos.2 hΔ)

/-- A word inside a narrow flat bundle slides along the bundle while this is carried along any
path of the other points. -/
theorem wordIsotopic_levelWord_carried {s t : List (TangleEnd κ)} {v : List (Slice κ Coupon)}
    (hv : IsPath s v t) {γ : ℝ → Level ι} {c : ℝ → ℝ × ℝ} {b : ℝ → Level (Fin s.length)}
    {b' : ℝ → Level (Fin t.length)} {p q : ℝ} (hpq : p ≤ q) (hγ : ContinuousOn γ (Icc p q))
    (hc : ContinuousOn c (Icc p q)) (hb : ContinuousOn b (Icc p q))
    (hb' : ContinuousOn b' (Icc p q))
    (hs : ∀ u ∈ Icc p q, IsFlatBundle (γ u) (c u) s.get (b u))
    (ht : ∀ u ∈ Icc p q, IsFlatBundle (γ u) (c u) t.get (b' u))
    (hp : IsBeside (γ p) (c p).1 (placed (c p) (b p)))
    (hq : IsBeside (γ q) (c q).1 (placed (c q) (b q)))
    (hp' : IsBeside (γ p) (c p).1 (placed (c p) (b' p)))
    (hq' : IsBeside (γ q) (c q).1 (placed (c q) (b' q))) :
    WordIsotopic ((leftPart (γ p) (c p).1).map e ++ (s ++ (rightPart (γ p) (c p).1).map e))
      ((leftPart (γ q) (c q).1).map e ++ (t ++ (rightPart (γ q) (c q).1).map e))
      (levelWord (Sum.elim e s.get) (fun u => Sum.elim (γ u) (placed (c u) (b u))) p q ++
        v.map (Slice.whisker · ((leftPart (γ q) (c q).1).map e) ((rightPart (γ q) (c q).1).map e)))
      (v.map (Slice.whisker · ((leftPart (γ p) (c p).1).map e) ((rightPart (γ p) (c p).1).map e)) ++
        levelWord (Sum.elim e t.get) (fun u => Sum.elim (γ u) (placed (c u) (b' u))) p q) := by
  set C : ℝ → Level (ι ⊕ Unit) := fun u => Sum.elim (γ u) fun _ => (c u, (1, 0))
  have hC : ContinuousOn C (Icc p q) := continuousOn_sumElim hγ
    (continuousOn_pi.2 fun _ => hc.prodMk continuousOn_const)
  obtain ⟨_, n, T, h0, hn, hT, -⟩ := exists_isLevelWord (Coupon := fun _ _ => PEmpty.{1})
    (e := fun _ : ι ⊕ Unit => (((), true) : TangleEnd Unit)) hpq hC fun u hu =>
      ((hs u hu).isLevel.sumElim_of_ne ⟨fun _ _ _ => rfl, by simp⟩ fun i _ => (hs u hu).ne_centre i)
  have hmem := mem_Icc_of_monotone_below h0 hn fun k hk => (hT k hk).1
  have hsub : ∀ k < n, Icc (T k) (T (k + 1)) ⊆ Icc p q := fun k hk =>
    Icc_subset_Icc (hmem k hk.le).1 (hmem (k + 1) hk).2
  -- the room on each piece
  have hroom : ∀ k < n, ∃ o r, 0 < r ∧
      ∀ u ∈ Icc (T k) (T (k + 1)), ∀ y, dist y (C u) < r → IsClose o y := by
    intro k hk
    obtain ⟨-, o, -, ho⟩ := hT k hk
    obtain ⟨r, hr, hrsub⟩ := (isCompact_Icc.image_of_continuousOn
      (hC.mono (hsub k hk))).exists_thickening_subset_open (isOpen_setOf_isClose o)
      (image_subset_iff.2 ho)
    exact ⟨o, r, hr, fun u hu y hy =>
      hrsub (Metric.mem_thickening_iff.2 ⟨C u, mem_image_of_mem C hu, hy⟩)⟩
  choose o r hr hclose using hroom
  set ω : ℝ → ℝ := fun u => (u - p) * (q - u)
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := fun u => (ω u, b u, b' u)) ((Continuous.continuousOn (by fun_prop)).prodMk
      (hb.prodMk hb'))
  have hKω : ∀ u ∈ Icc p q, |ω u| ≤ K := fun u hu => (norm_fst_le _).trans (hK u hu)
  -- the legs at a small parameter
  set η : ℝ → ℝ → ℝ × ℝ := fun δ u => (δ * ω u, 0)
  have hev : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧ (∀ k, ∀ hk : k < n, 2 * δ * K < r k hk) ∧
      ∀ k < n + 1, ∀ i, (δ ^ 2 * 0 < |((γ (T k) i).1.1 - (c (T k)).1) - δ * ω (T k)|) ∧
        (∀ j, δ ^ 2 * |(b (T k) j).1.1| < |((γ (T k) i).1.1 - (c (T k)).1) - δ * ω (T k)|) ∧
        ∀ j, δ ^ 2 * |(b' (T k) j).1.1| < |((γ (T k) i).1.1 - (c (T k)).1) - δ * ω (T k)| := by
    refine eventually_mem_nhdsWithin.and (((eventually_le_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds).and (Eventually.and ?_ ((Finset.range (n + 1)).eventually_all.2 ?_ |>.mono
        fun δ h k hk => h k (Finset.mem_range.2 hk))))
    · have : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ k ∈ (Finset.univ : Finset (Fin n)),
          2 * δ * K < r k k.2 := by
        refine (Finset.eventually_all _).2 fun k _ => Eventually.filter_mono nhdsWithin_le_nhds ?_
        exact ((by fun_prop : Continuous fun δ : ℝ => 2 * δ * K).tendsto' 0 0
          (by simp)).eventually_lt_const (hr k k.2)
      exact this.mono fun δ h k hk => h ⟨k, hk⟩ (Finset.mem_univ _)
    · intro k hk
      have hk' : k ≤ n := Finset.mem_range_succ_iff.1 hk
      rw [eventually_all]
      intro i
      have hor : 0 < ω (T k) ∨ (γ (T k) i).1.1 - (c (T k)).1 ≠ 0 := by
        rcases eq_or_lt_of_le (hmem k hk').1 with h | h
        · exact .inr (sub_ne_zero.2 (h ▸ hp.ne i))
        rcases eq_or_lt_of_le (hmem k hk').2 with h' | h'
        · exact .inr (sub_ne_zero.2 (h'.symm ▸ hq.ne i))
        · exact .inl (mul_pos (sub_pos.2 h) (sub_pos.2 h'))
      exact (eventually_sq_mul_lt 0 hor).and ((eventually_all.2 fun j =>
        eventually_sq_mul_lt _ hor).and (eventually_all.2 fun j => eventually_sq_mul_lt _ hor))
  obtain ⟨δ, hδ, hδ1, hδr, hnode⟩ := hev.exists
  have hδ2 : δ ^ 2 ≤ δ := by nlinarith
  set d : ℝ → Level (Fin s.length) := fun u => placed (c u + η δ u) (scaled (δ ^ 2) (b u))
  set d' : ℝ → Level (Fin t.length) := fun u => placed (c u + η δ u) (scaled (δ ^ 2) (b' u))
  set x : ℕ → ℝ := fun k => (c (T k)).1 + δ * ω (T k)
  have hηc : ∀ δ, ContinuousOn (η δ) (Icc p q) := fun δ => Continuous.continuousOn (by fun_prop)
  have hdc : ∀ {m} {b : ℝ → Level (Fin m)}, ContinuousOn b (Icc p q) →
      ContinuousOn (fun u => placed (c u + η δ u) (scaled (δ ^ 2) (b u))) (Icc p q) := fun hb =>
    continuousOn_pi.2 fun j => ((hc.add (hηc δ)).add
      ((continuousOn_pi.1 hb j).fst.const_smul (δ ^ 2))).prodMk (continuousOn_pi.1 hb j).snd
  -- the legs stay in the room
  have hleg : ∀ {m} {b : ℝ → Level (Fin m)}, (∀ u ∈ Icc p q, ‖b u‖ ≤ K) → ∀ k, ∀ hk : k < n,
      ∀ u ∈ Icc (T k) (T (k + 1)), ∀ j, IsClose (o k hk) (Sum.elim (γ u) fun _ =>
        ((placed (c u + η δ u) (scaled (δ ^ 2) (b u)) j).1, ((1, 0) : ℝ × ℝ))) := by
    intro m b hbK k hk u hu j
    have h₁ : IsClose (o k hk) (Sum.elim (γ u) fun _ =>
        ((placed (c u + η δ u) (scaled (δ ^ 2) (b u)) j).1, ((1, 0) : ℝ × ℝ))) := by
      refine hclose k hk u hu _ ((dist_pi_lt_iff (hr k hk)).2 ?_)
      rintro (i | u')
      · simpa [C] using hr k hk
      · have hu' := hsub k hk hu
        have hω := hKω u hu'
        have hbj : ‖(b u j).1‖ ≤ K :=
          (norm_fst_le _).trans ((norm_le_pi_norm (b u) j).trans (hbK u hu'))
        simp only [C, Sum.elim_inr]
        rw [Prod.dist_eq, dist_self, max_lt_iff, dist_eq_norm]
        simp only [placed, scaled, η]
        refine ⟨lt_of_le_of_lt ?_ (hδr k hk), hr k hk⟩
        rw [show c u + (δ * ω u, (0 : ℝ)) + δ ^ 2 • (b u j).1 - c u =
          (δ * ω u, (0 : ℝ)) + δ ^ 2 • (b u j).1 by abel]
        refine (norm_add_le _ _).trans ?_
        have e₁ : ‖((δ * ω u, 0) : ℝ × ℝ)‖ ≤ δ * K := by
          simpa [Prod.norm_def, abs_mul, abs_of_pos hδ] using
            ⟨mul_le_mul_of_nonneg_left hω hδ.le, mul_nonneg hδ.le ((abs_nonneg _).trans hω)⟩
        have e₂ : ‖δ ^ 2 • (b u j).1‖ ≤ δ * K := by
          rw [norm_smul, norm_pow, Real.norm_of_nonneg hδ.le]
          exact mul_le_mul hδ2 hbj (norm_nonneg _) hδ.le
        linarith
    exact h₁
  have hγo : ∀ k, ∀ hk : k < n, ∀ u ∈ Icc (T k) (T (k + 1)),
      IsClose (fun i => o k hk (.inl i)) (γ u) := fun k hk u hu i =>
    have h := hclose k hk u hu (C u) (by simpa using hr k hk) (.inl i)
    ⟨h.1, fun j hj => h.2 (.inl j) (by simpa using hj)⟩
  -- the shift is short against the distance to the others
  have hpiece : ∀ u ∈ Icc p q, u = p ∨ ∃ k, ∃ _ : k < n, u ∈ Icc (T k) (T (k + 1)) := by
    intro u hu
    suffices ∀ k ≤ n, u ≤ T k → u = p ∨ ∃ j, ∃ _ : j < n, u ∈ Icc (T j) (T (j + 1)) from
      this n le_rfl (hn.symm ▸ hu.2)
    intro k hk huk
    induction k with
    | zero => exact .inl (le_antisymm (h0 ▸ huk) hu.1)
    | succ k ih =>
      rcases le_total u (T k) with h | h
      exacts [ih (by omega) h, .inr ⟨k, hk, h, huk⟩]
  have hsmall : ∀ u ∈ Icc p q, ∀ i, ‖η δ u‖ < ‖(γ u i).1 - c u‖ / 2 := by
    intro u hu i
    have hpos : 0 < ‖(γ u i).1 - c u‖ := norm_pos_iff.2 (sub_ne_zero.2 ((hs u hu).ne_centre i))
    rcases hpiece u hu with rfl | ⟨k, hk, huk⟩
    · simpa [η, ω] using half_pos hpos
    by_contra! hle
    have hcl := hclose k hk u huk (Sum.elim (γ u) fun _ => ((γ u i).1, (1, 0)))
      ((dist_pi_lt_iff (hr k hk)).2 (Sum.forall.2 ⟨fun _ => by simpa [C] using hr k hk, fun _ => by
        have hn : ‖η δ u‖ ≤ δ * K := by
          simpa [η, Prod.norm_def, abs_mul, abs_of_pos hδ] using
            ⟨mul_le_mul_of_nonneg_left (hKω u hu) hδ.le,
              mul_nonneg hδ.le ((abs_nonneg _).trans (hKω u hu))⟩
        simp only [C, Sum.elim_inr]
        rw [Prod.dist_eq, dist_self, max_lt_iff, dist_eq_norm]
        exact ⟨by linarith [hδr k hk], hr k hk⟩⟩))
    exact absurd (hcl.isLevel.1 (a₁ := .inl i) (a₂ := .inr ()) rfl) Sum.inl_ne_inr
  -- the levels with the legs
  have hlev : ∀ {m} {g : Fin m → TangleEnd κ} {b : ℝ → Level (Fin m)},
      (∀ u ∈ Icc p q, IsFlatBundle (γ u) (c u) g (b u)) → ∀ u ∈ Icc p q,
        IsLevel (Sum.elim (γ u) (placed (c u + η δ u) (scaled (δ ^ 2) (b u)))) :=
    fun hfl u hu => (hfl u hu).isLevel_scaled (by positivity) (by nlinarith) (hsmall u hu)
  have hside : ∀ {m} {b : ℝ → Level (Fin m)} (k : ℕ),
      (∀ i, δ ^ 2 * 0 < |((γ (T k) i).1.1 - (c (T k)).1) - δ * ω (T k)|) →
      (∀ i j, δ ^ 2 * |(b (T k) j).1.1| <
        |((γ (T k) i).1.1 - (c (T k)).1) - δ * ω (T k)|) →
      IsBeside (γ (T k)) (x k) (placed (c (T k) + η δ (T k)) (scaled (δ ^ 2) (b (T k)))) := by
    intro m b k h h'
    refine isBeside_of_lt (fun i => ?_) fun i j => ?_
    · simpa [x, sub_sub, sub_eq_zero] using h i
    · simpa [x, placed, scaled, η, abs_mul, sub_sub] using h' i j
  have hsideS : ∀ k ≤ n, IsBeside (γ (T k)) (x k) (d (T k)) := fun k hk =>
    hside k (fun i => (hnode k (by omega) i).1) fun i => (hnode k (by omega) i).2.1
  have hsideT : ∀ k ≤ n, IsBeside (γ (T k)) (x k) (d' (T k)) := fun k hk =>
    hside k (fun i => (hnode k (by omega) i).1) fun i => (hnode k (by omega) i).2.2
  set L : ℕ → List (TangleEnd κ) := fun k => (leftPart (γ (T k)) (x k)).map e
  set R : ℕ → List (TangleEnd κ) := fun k => (rightPart (γ (T k)) (x k)).map e
  -- along the cutting
  suffices hmain : ∀ k ≤ n, ∃ w w' : List (Slice κ Coupon),
      IsLevelWord (Sum.elim e s.get) (fun u => Sum.elim (γ u) (d u)) p (T k) w ∧
      IsLevelWord (Sum.elim e t.get) (fun u => Sum.elim (γ u) (d' u)) p (T k) w' ∧
      IsPath (L 0 ++ (s ++ R 0)) w (L k ++ (s ++ R k)) ∧
      WordIsotopic (L 0 ++ (s ++ R 0)) (L k ++ (t ++ R k))
        (w ++ v.map (Slice.whisker · (L k) (R k)))
        (v.map (Slice.whisker · (L 0) (R 0)) ++ w') by
    obtain ⟨w, w', hw, hw', -, hiso⟩ := hmain n le_rfl
    have hx0 : x 0 = (c p).1 := by simp [x, ω, h0]
    have hxn : x n = (c q).1 := by simp [x, ω, hn]
    rw [hn] at hw hw'
    simp only [L, R, hx0, hxn] at hiso
    rw [h0, hn] at hiso
    have hηp : η δ p = 0 := by simp [η, ω]
    have hηq : η δ q = 0 := by simp [η, ω]
    have shs := wordIsotopic_levelWord_shrink (Coupon := Coupon) (e := e) hpq hγ hc (hηc δ) hb hs
      hsmall hηp hηq (by positivity) (hδ2.trans hδ1) hp hq
    have sht := wordIsotopic_levelWord_shrink (Coupon := Coupon) (e := e) hpq hγ hc (hηc δ) hb' ht
      hsmall hηp hηq (by positivity) (hδ2.trans hδ1) hp' hq'
    rw [List.map_get_finRange] at shs sht
    have ends : ∀ {m} {g : Fin m → TangleEnd κ} {b : ℝ → Level (Fin m)}, ∀ u ∈ Icc p q,
        (∀ u ∈ Icc p q, IsFlatBundle (γ u) (c u) g (b u)) →
        IsBeside (γ u) (c u + η δ u).1 (placed (c u + η δ u) (scaled (δ ^ 2) (b u))) →
        levelEnds (Sum.elim e g) (Sum.elim (γ u) (placed (c u + η δ u) (scaled (δ ^ 2) (b u)))) =
          (leftPart (γ u) (c u + η δ u).1).map e ++
            ((List.finRange m).map g ++ (rightPart (γ u) (c u + η δ u).1).map e) := by
      intro m g b u hu hfl hbe
      rw [levelEnds_sumElim e g (hlev hfl u hu) hbe, levelEnds,
        listing_eq_finRange (hlev hfl u hu).inr fun i j hij => ?_]
      simpa [placed, scaled] using mul_lt_mul_of_pos_left ((hfl u hu).strictMono hij) (pow_pos hδ 2)
    have hpm := left_mem_Icc.2 hpq
    have hqm := right_mem_Icc.2 hpq
    have e₁ := hw.wordIsotopic_levelWord
    have e₂ := hw'.wordIsotopic_levelWord
    rw [ends p hpm hs (by simpa [hηp] using hp.scaled (sq_nonneg δ) (hδ2.trans hδ1)),
      ends q hqm hs (by simpa [hηq] using hq.scaled (sq_nonneg δ) (hδ2.trans hδ1)),
      List.map_get_finRange, hηp, hηq, add_zero, add_zero] at e₁
    rw [ends p hpm ht (by simpa [hηp] using hp'.scaled (sq_nonneg δ) (hδ2.trans hδ1)),
      ends q hqm ht (by simpa [hηq] using hq'.scaled (sq_nonneg δ) (hδ2.trans hδ1)),
      List.map_get_finRange, hηp, hηq, add_zero, add_zero] at e₂
    exact ((shs.trans e₁.symm).appendRight (hv.whisker _ _)).trans
      (hiso.trans ((e₂.trans sht.symm).appendLeft (hv.whisker _ _)))
  intro k hk
  induction k with
  | zero =>
    refine ⟨[], [], ?_, ?_, rfl, ?_⟩
    · rw [h0]
      exact isLevelWord_nil _ _
    · rw [h0]
      exact isLevelWord_nil _ _
    · simpa using WordIsotopic.refl (hv.whisker (L 0) (R 0))
  | succ k ih =>
    obtain ⟨w, w', hw, hw', hpw, hiso⟩ := ih (by omega)
    have hle := (hT k hk).1
    have hkk := hsub k hk
    have hKb : ∀ u ∈ Icc p q, ‖b u‖ ≤ K := fun u hu =>
      ((norm_fst_le _).trans (norm_snd_le _)).trans (hK u hu)
    have hKb' : ∀ u ∈ Icc p q, ‖b' u‖ ≤ K := fun u hu =>
      ((norm_snd_le _).trans (norm_snd_le _)).trans (hK u hu)
    have frame : ∀ {m} {g : Fin m → TangleEnd κ} {b : ℝ → Level (Fin m)},
        (∀ u ∈ Icc p q, IsFlatBundle (γ u) (c u) g (b u)) → ∀ u ∈ Icc (T k) (T (k + 1)),
          (∀ j, (placed (c u + η δ u) (scaled (δ ^ 2) (b u)) j).2 = drawnFrame (g j)) ∧
          StrictMono fun j => (placed (c u + η δ u) (scaled (δ ^ 2) (b u)) j).1.1 :=
      fun hfl u hu => ⟨fun j => ((hfl u (hkk hu)).axis j).2, fun i j hij => by
        simpa [placed, scaled] using
          mul_lt_mul_of_pos_left ((hfl u (hkk hu)).strictMono hij) (pow_pos hδ 2)⟩
    have P := wordIsotopic_levelWord_bundleStep (Coupon := Coupon) (e := e) (f := (1, 0))
      (g := s.get) hle (hγ.mono hkk) ((hdc hb).mono hkk) (hγo k hk) (hleg hKb k hk)
      (fun u hu => (frame hs u hu).1) (fun u hu => (frame hs u hu).2)
      (hsideS k (by omega)) (hsideS (k + 1) hk)
    have P' := wordIsotopic_levelWord_bundleStep (Coupon := Coupon) (e := e) (f := (1, 0))
      (g := t.get) hle (hγ.mono hkk) ((hdc hb').mono hkk) (hγo k hk) (hleg hKb' k hk)
      (fun u hu => (frame ht u hu).1) (fun u hu => (frame ht u hu).2)
      (hsideT k (by omega)) (hsideT (k + 1) hk)
    rw [List.map_get_finRange] at P P'
    have N := wordIsotopic_bundleStep_natural (Coupon := Coupon) (e := e) (o k hk)
      (hsideS k (by omega)).ne (hsideS (k + 1) hk).ne hv
    refine ⟨_, _, hw.append (isLevelWord_levelWord hle
      ((continuousOn_sumElim hγ (hdc hb)).mono hkk) fun u hu => hlev hs u (hkk hu)),
      hw'.append (isLevelWord_levelWord hle
        ((continuousOn_sumElim hγ (hdc hb')).mono hkk) fun u hu => hlev ht u (hkk hu)),
      hpw.append P.isPath_left, ?_⟩
    have s₁ := ((P.appendRight (hv.whisker (L (k + 1)) (R (k + 1)))).trans
      (N.symm.trans (P'.symm.appendLeft (hv.whisker (L k) (R k))))).appendLeft hpw
    have s₂ := hiso.appendRight P'.isPath_left
    simp only [List.append_assoc] at s₁ s₂ ⊢
    exact s₁.trans s₂

end Bundle

end Canon.Skein.RibbonLevel

end
