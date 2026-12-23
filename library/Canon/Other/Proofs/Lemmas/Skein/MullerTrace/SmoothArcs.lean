import Canon.Other.Proofs.Lemmas.Manifold.ArcHomotopy
import Canon.Other.Proofs.Lemmas.Manifold.EndStraightening
import Canon.Other.Proofs.Skein.Marked.Diagram

/-!
# Arcs made smooth at their ends

Finitely many arcs between marked points of the boundary, smooth and interior away from their
ends and meeting only at middle parameters, are changed near their ends to arcs that are smooth up
to the ends, transversal to the boundary there and with different directions, with the same common
points and in the same homotopy classes.

## Main result

* `Canon.MarkedSurface.exists_smoothedArcs`.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {ι : Type*}

/-- The half of an arc towards the end `b`, run towards that end. -/
def halfTowards (γ : ℝ → S.carrier) (b : Bool) (t : ℝ) : S.carrier :=
  γ (bif b then t else 1 - t)

/-- The paths `g` and `h` are homotopic on `[3/4, 1]`, with ends fixed, through paths which avoid
the marked points before the time one. -/
def IsEndHomotopic (g h : ℝ → S.carrier) : Prop :=
  ∃ H : ℝ × ℝ → S.carrier, ContinuousOn H (Icc 0 1 ×ˢ Icc (3 / 4 : ℝ) 1) ∧
    (∀ t ∈ Icc (3 / 4 : ℝ) 1, H (0, t) = g t ∧ H (1, t) = h t) ∧
    (∀ s ∈ Icc (0 : ℝ) 1, H (s, 3 / 4) = g (3 / 4) ∧ H (s, 1) = g 1) ∧
    ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Ico (3 / 4 : ℝ) 1, H (s, t) ∉ S.marked

/-- An end homotopy reads the same for paths that agree on `[3/4, 1]`. -/
lemma IsEndHomotopic.congr {g g' h h' : ℝ → S.carrier} (H : IsEndHomotopic g h)
    (hg : EqOn g' g (Icc (3 / 4) 1)) (hh : EqOn h' h (Icc (3 / 4) 1)) : IsEndHomotopic g' h' := by
  obtain ⟨F, hc, he, hf, hm⟩ := H
  refine ⟨F, hc, fun t ht => ?_, fun s hs => ?_, hm⟩
  · exact ⟨(he t ht).1.trans (hg ht).symm, (he t ht).2.trans (hh ht).symm⟩
  · rw [hg (left_mem_Icc.2 (by norm_num)), hg (right_mem_Icc.2 (by norm_num))]
    exact hf s hs

/-- Paths that agree on the middle half and are homotopic on the two ends are arc homotopic. -/
lemma isArcHomotopic_of_isEndHomotopic {δ δ' : ℝ → S.carrier} (hc : ContinuousOn δ (Icc 0 1))
    (hmid : EqOn δ' δ (Icc (1 / 4) (3 / 4)))
    (hm : ∀ t ∈ Icc (1 / 4 : ℝ) (3 / 4), δ t ∉ S.marked)
    (hend : ∀ b, IsEndHomotopic (halfTowards δ b) (halfTowards δ' b)) : IsArcHomotopic δ δ' := by
  obtain ⟨H₀, hc₀, he₀, hf₀, hi₀⟩ := hend false
  obtain ⟨H₁, hc₁, he₁, hf₁, hi₁⟩ := hend true
  refine ⟨fun q => if q.2 ≤ 1 / 4 then H₀ (q.1, 1 - q.2) else
    if q.2 < 3 / 4 then δ q.2 else H₁ q, ?_, fun t ht => ?_, fun t ht => ?_, fun s hs' => ?_,
    fun s hs' t ht hmk => ?_⟩
  · have hL : EqOn (fun q : ℝ × ℝ => if q.2 ≤ 1 / 4 then H₀ (q.1, 1 - q.2) else
        if q.2 < 3 / 4 then δ q.2 else H₁ q) (fun q => δ q.2)
        (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 4 : ℝ) (3 / 4)) := fun q hq => by
      simp only
      split_ifs with h1 h2
      · rw [show q.2 = 1 / 4 from le_antisymm h1 hq.2.1,
          show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num, (hf₀ _ hq.1).1]
        norm_num [halfTowards]
      · rfl
      · rw [show q = (q.1, (3 / 4 : ℝ)) from Prod.ext rfl (le_antisymm hq.2.2 (not_lt.1 h2)),
          (hf₁ _ hq.1).1]
        norm_num [halfTowards]
    rw [show Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) (1 / 4) ∪
      (Icc (0 : ℝ) 1 ×ˢ Icc (1 / 4 : ℝ) (3 / 4) ∪ Icc (0 : ℝ) 1 ×ˢ Icc (3 / 4 : ℝ) 1) by
        rw [← prod_union, ← prod_union, Icc_union_Icc_eq_Icc (by norm_num) (by norm_num),
          Icc_union_Icc_eq_Icc (by norm_num) (by norm_num)]]
    refine ContinuousOn.union_of_isClosed ?_ (ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_Icc.prod isClosed_Icc) (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc)
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
    · exact (hc₀.comp (by fun_prop) fun q hq =>
        ⟨hq.1, by linarith [hq.2.2], by linarith [hq.2.1]⟩).congr fun q hq => if_pos hq.2.2
    · exact (hc.comp continuous_snd.continuousOn fun q hq =>
        Icc_subset_Icc (by norm_num) (by norm_num) hq.2).congr hL
    · refine hc₁.congr fun q hq => ?_
      rw [if_neg (by linarith [hq.2.1]), if_neg (by linarith [hq.2.1])]
  · simp only
    split_ifs with h1 h2
    · rw [(he₀ _ ⟨by linarith, by linarith [ht.1]⟩).1]
      simp [halfTowards]
    · rfl
    · rw [(he₁ _ ⟨not_lt.1 h2, ht.2⟩).1]
      simp [halfTowards]
  · simp only
    split_ifs with h1 h2
    · rw [(he₀ _ ⟨by linarith, by linarith [ht.1]⟩).2]
      simp [halfTowards]
    · exact (hmid ⟨(not_le.1 h1).le, h2.le⟩).symm
    · rw [(he₁ _ ⟨not_lt.1 h2, ht.2⟩).2]
      simp [halfTowards]
  · norm_num
    exact ⟨by simpa [halfTowards] using (hf₀ s hs').2, by simpa [halfTowards] using (hf₁ s hs').2⟩
  · revert hmk
    simp only
    split_ifs with h1 h2
    · exact hi₀ s hs' _ ⟨by linarith, by linarith [ht.1]⟩
    · exact hm t ⟨(not_le.1 h1).le, h2.le⟩
    · exact hi₁ s hs' t ⟨not_lt.1 h2, ht.2⟩

/-- The arcs `γ'` are the arcs `γ` with ends made smooth: they agree on a neighbourhood of the
middle half and can serve as the curves of a diagram. -/
structure SmoothedArcs (γ γ' : ι → ℝ → S.carrier) : Prop where
  eqOn : ∀ i, ∃ c < (1 / 4 : ℝ), ∃ d > (3 / 4 : ℝ), EqOn (γ' i) (γ i) (Icc c d)
  contMDiffOn : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (γ' i) (Icc 0 1)
  velocity_ne_zero : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, curveVelocityWithin S true (γ' i) t ≠ 0
  apply_end : ∀ i b, γ' i (endParam b) = γ i (endParam b)
  isInteriorPoint : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ' i t)
  transversal : ∀ i b, endVelocity S (γ' i) b 0 ≠ 0
  distinct : ∀ i j a b, γ i (endParam a) = γ j (endParam b) → ¬(i = j ∧ a = b) →
    ∀ r : ℝ, 0 < r → endVelocity S (γ' i) a ≠ r • endVelocity S (γ' j) b
  eq_or_middle : ∀ i j, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, γ' i t = γ' j s →
    i = j ∧ t = s ∨
      t ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ s ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ γ i t = γ j s
  isEndHomotopic : ∀ i b, IsEndHomotopic (halfTowards (γ' i) b) (halfTowards (γ i) b)

/-- The arc with given halves. -/
def joinHalves (g : Bool → ℝ → S.carrier) (t : ℝ) : S.carrier :=
  if t ≤ 1 / 2 then g false (1 - t) else g true t

/-- The start velocity of a joined arc comes from the half run towards the start, and the end
velocity from the other. -/
lemma endVelocity_joinHalves {g : Bool → ℝ → S.carrier}
    (hg : ∀ b, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (g b) (Ioc (3 / 4 : ℝ) 1)) (b : Bool) :
    endVelocity S (joinHalves g) b =
      -(show EuclideanSpace ℝ (Fin 2) from
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g b) (Ioc (3 / 4 : ℝ) 1) 1 (1 : ℝ)) := by
  have hm : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) (g b) (Ioc (3 / 4 : ℝ) 1) 1 :=
    (hg b 1 ⟨by norm_num, le_rfl⟩).mdifferentiableWithinAt (by simp)
  cases b
  · have hev : joinHalves g =ᶠ[𝓝[Ico (0 : ℝ) (1 / 4)] 0] fun t => g false (1 - t) :=
      eventuallyEq_nhdsWithin_of_eqOn fun t ht => if_pos (by linarith [ht.2])
    have hset : (Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 0] Ico (0 : ℝ) (1 / 4) := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num)] with t ht
      exact propext ⟨fun h => ⟨h.1, ht⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩
    show (1 : ℝ) • mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (joinHalves g) (Icc 0 1) 0 (1 : ℝ) = _
    rw [one_smul, mfderivWithin_congr_set hset, hev.mfderivWithin_eq (if_pos (by norm_num))]
    have hmaps : MapsTo (fun t : ℝ => 1 - t) (Ico (0 : ℝ) (1 / 4)) (Ioc (3 / 4 : ℝ) 1) :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hu : UniqueMDiffWithinAt 𝓘(ℝ) (Ico (0 : ℝ) (1 / 4)) 0 :=
      (uniqueDiffOn_Ico _ _ 0 ⟨le_rfl, by norm_num⟩).uniqueMDiffWithinAt
    have hσ : MDifferentiableWithinAt 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 - t) (Ico (0 : ℝ) (1 / 4)) 0 :=
      (differentiable_id.const_sub (1 : ℝ) 0).mdifferentiableAt.mdifferentiableWithinAt
    rw [show (fun t => g false (1 - t)) = g false ∘ fun t : ℝ => 1 - t from rfl,
      mfderivWithin_comp (u := Ioc (3 / 4 : ℝ) 1) 0 (by simpa using hm) hσ hmaps hu]
    have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 - t) (Ico (0 : ℝ) (1 / 4)) 0 (1 : ℝ) =
        (-1 : ℝ) := by
      rw [mfderivWithin_eq_fderivWithin]
      show fderivWithin ℝ (fun t : ℝ => 1 - t) _ 0 1 = _
      rw [fderivWithin_derivWithin]
      exact ((hasDerivAt_id (0 : ℝ)).const_sub 1).hasDerivWithinAt.derivWithin
        (uniqueDiffOn_Ico _ _ 0 ⟨le_rfl, by norm_num⟩)
    have key : ∀ a : ℝ, a = 1 →
        (show EuclideanSpace ℝ (Fin 2) from
          mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g false) (Ioc (3 / 4 : ℝ) 1) a (-1 : ℝ)) =
        -(show EuclideanSpace ℝ (Fin 2) from
          mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g false) (Ioc (3 / 4 : ℝ) 1) 1 (1 : ℝ)) := by
      rintro _ rfl
      exact map_neg _ (1 : ℝ)
    exact (congrArg _ hd).trans (key _ (sub_zero 1))
  · have hset : (Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 1] Ioc (3 / 4 : ℝ) 1 := by
      filter_upwards [Ioi_mem_nhds (show (3 / 4 : ℝ) < 1 by norm_num)] with t ht
      exact propext ⟨fun h => ⟨ht, h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩
    have hev : joinHalves g =ᶠ[𝓝[Ioc (3 / 4 : ℝ) 1] 1] g true :=
      eventuallyEq_nhdsWithin_of_eqOn fun t ht => if_neg (by linarith [ht.1])
    show (-1 : ℝ) • mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (joinHalves g) (Icc 0 1) 1 (1 : ℝ) = _
    rw [mfderivWithin_congr_set hset, hev.mfderivWithin_eq (if_neg (by norm_num)), neg_smul,
      one_smul]
    rfl

variable (hb : S.BoundaryMarked) {γ : ι → ℝ → S.carrier}
include hb

/-- Arcs that meet only at middle parameters can be given smooth ends. -/
theorem exists_smoothedArcs [Finite ι] (hc : ∀ i, ContinuousOn (γ i) (Icc 0 1))
    (hs : ∀ i, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (γ i) (Ioo 0 1))
    (hv : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) (γ i) t (1 : ℝ) ≠ 0)
    (hi : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (γ i t))
    (hm : ∀ i b, γ i (endParam b) ∈ S.marked)
    (hcross : ∀ i j, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ s ∈ Ioo (0 : ℝ) 1, γ i t = γ j s → i = j ∧ t = s ∨
      t ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ s ∈ Ioo (1 / 4 : ℝ) (3 / 4)) :
    ∃ γ', SmoothedArcs γ γ' := by
  set h : ι × Bool → ℝ → S.carrier := fun k => halfTowards (γ k.1) k.2 with hh
  have hsig : ∀ {b : Bool} {t : ℝ}, t ∈ Ico (3 / 4 : ℝ) 1 →
      (bif b then t else 1 - t) ∈ Ioo (0 : ℝ) 1 ∧
        (bif b then t else 1 - t) ∉ Ioo (1 / 4 : ℝ) (3 / 4) := fun {b t} ht => by
    cases b <;> simp only [cond_false, cond_true] <;>
      exact ⟨⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩,
        fun h' => by linarith [ht.1, h'.1, h'.2]⟩
  have hcont : ∀ k, ContinuousOn (h k) (Icc (3 / 4) 1) := fun k => by
    obtain ⟨i, b⟩ := k
    cases b
    · exact (hc i).comp (f := fun t : ℝ => 1 - t) (by fun_prop)
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact (hc i).mono (Icc_subset_Icc_left (by norm_num))
  have hsm : ∀ k, ContMDiffOn 𝓘(ℝ) (𝓡∂ 2) ∞ (h k) (Ioo (3 / 4) 1) := fun k => by
    obtain ⟨i, b⟩ := k
    cases b
    · exact (hs i).comp (f := fun t : ℝ => 1 - t) (ContDiff.contMDiff (by fun_prop)).contMDiffOn
        fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    · exact (hs i).mono (Ioo_subset_Ioo_left (by norm_num))
  have hvel : ∀ k, ∀ t ∈ Ioo (3 / 4 : ℝ) 1, mfderiv 𝓘(ℝ) (𝓡∂ 2) (h k) t (1 : ℝ) ≠ 0 := by
    rintro ⟨i, b⟩ t ht
    cases b
    · have ht' : 1 - t ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      have hd : MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (γ i) (1 - t) :=
        ((hs i).contMDiffAt (isOpen_Ioo.mem_nhds ht')).mdifferentiableAt (by simp)
      show mfderiv 𝓘(ℝ) (𝓡∂ 2) (γ i ∘ fun t : ℝ => 1 - t) t (1 : ℝ) ≠ 0
      rw [mfderiv_comp t hd (differentiable_id.const_sub (1 : ℝ) t).mdifferentiableAt]
      have hd1 : mfderiv 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 - t) t (1 : ℝ) = (-1 : ℝ) := by
        rw [mfderiv_eq_fderiv]
        show fderiv ℝ (fun t : ℝ => 1 - t) t 1 = _
        rw [fderiv_apply_one_eq_deriv]
        exact ((hasDerivAt_id t).const_sub 1).deriv
      intro h0
      refine hv i _ ht' ?_
      have h1 := (congrArg (fun v => mfderiv 𝓘(ℝ) (𝓡∂ 2) (γ i) (1 - t) v) hd1).symm.trans h0
      exact neg_eq_zero.1 ((map_neg _ (1 : ℝ)).symm.trans h1)
    · exact hv i t ⟨by linarith [ht.1], ht.2⟩
  have hint : ∀ k, ∀ t ∈ Ico (3 / 4 : ℝ) 1, (𝓡∂ 2).IsInteriorPoint (h k t) :=
    fun k t ht => hi k.1 _ (hsig ht).1
  have hend : ∀ k, h k 1 = γ k.1 (endParam k.2) := fun k => by
    obtain ⟨i, b⟩ := k
    cases b <;> simp [hh, halfTowards, endParam]
  have hbp : ∀ k, (𝓡∂ 2).IsBoundaryPoint (h k 1) := fun k => hend k ▸ hb (hm _ _)
  have hinj : ∀ k j, ∀ t ∈ Ico (3 / 4 : ℝ) 1, ∀ s ∈ Ico (3 / 4 : ℝ) 1,
      h k t = h j s → k = j ∧ t = s := by
    rintro ⟨i, a⟩ ⟨j, b⟩ t ht s hs' e
    obtain ⟨h1, h2⟩ := hsig (b := a) ht
    obtain ⟨h3, -⟩ := hsig (b := b) hs'
    obtain ⟨rfl, he⟩ := (hcross i j _ h1 _ h3 e).resolve_right fun h' => h2 h'.1
    cases a <;> cases b <;> simp only [cond_false, cond_true] at he
    · exact ⟨rfl, by linarith⟩
    · linarith [ht.1, hs'.1]
    · linarith [ht.1, hs'.1]
    · exact ⟨rfl, he⟩
  set C : Set S.carrier := ⋃ i, γ i '' Icc (1 / 4 : ℝ) (3 / 4) with hC
  have hmid : Icc (1 / 4 : ℝ) (3 / 4) ⊆ Ioo 0 1 := fun t ht =>
    ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hCc : IsCompact C := isCompact_iUnion fun i =>
    isCompact_Icc.image_of_continuousOn ((hc i).mono (hmid.trans Ioo_subset_Icc_self))
  have hCi : ∀ x ∈ C, (𝓡∂ 2).IsInteriorPoint x := fun x hx => by
    obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
    exact hi i t (hmid ht)
  obtain ⟨g, hg⟩ := exists_straightenedEnds hCc hCi (by norm_num) hcont hsm hvel hint hbp hinj
  choose T hT hTeq using hg.eqOn
  set γ' : ι → ℝ → S.carrier := fun i => joinHalves fun b => g (i, b) with hγ'
  have hleft : ∀ i, ∀ t, t ≤ (1 / 2 : ℝ) → γ' i t = g (i, false) (1 - t) := fun i t ht => if_pos ht
  have hright : ∀ i, ∀ t, (1 / 2 : ℝ) < t → γ' i t = g (i, true) t :=
    fun i t ht => if_neg ht.not_ge
  have heq : ∀ i, EqOn (γ' i) (γ i) (Icc (1 - T (i, false)) (T (i, true))) := fun i t ht => by
    rcases le_or_gt t (1 / 2) with h' | h'
    · rw [hleft i t h', hTeq _ (show 1 - t ≤ T (i, false) by linarith [ht.1])]
      simp [hh, halfTowards]
    · rw [hright i t h', hTeq _ (show t ≤ T (i, true) from ht.2)]
      simp [hh, halfTowards]
  refine ⟨γ', fun i => ⟨_, by linarith [(hT (i, false)).1], _, (hT (i, true)).1, heq i⟩,
    fun i t ht => ?_, fun i t ht => ?_, fun i b => ?_, fun i t ht => ?_, fun i b => ?_,
    fun i j a b e hne r hr => ?_, fun i j t ht s hs' e => ?_, fun i => ?_⟩
  · rcases lt_or_ge t (1 / 4) with h1 | h1
    · refine ContMDiffWithinAt.congr_of_eventuallyEq (f := fun t => g (i, false) (1 - t)) ?_ ?_
        (hleft i t (by linarith))
      · refine ((hg.contMDiffOn (i, false)).comp (s := Ico (0 : ℝ) (1 / 4))
          (f := fun t : ℝ => 1 - t) (ContDiff.contMDiff (by fun_prop)).contMDiffOn
          (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩) t
          ⟨ht.1, h1⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds h1)] with s hs hs'
        exact ⟨hs.1, hs'⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Iio_mem_nhds (show t < 1 / 2 by linarith))] with s hs
        exact hleft i s (le_of_lt hs)
    rcases le_or_gt t (3 / 4) with h2 | h2
    · refine ((hs i).contMDiffAt (isOpen_Ioo.mem_nhds (hmid ⟨h1, h2⟩))
        ).contMDiffWithinAt.congr_of_eventuallyEq ?_
        (heq i ⟨by linarith [(hT (i, false)).1], by linarith [(hT (i, true)).1]⟩)
      filter_upwards [mem_nhdsWithin_of_mem_nhds (Icc_mem_nhds
        (show 1 - T (i, false) < t by linarith [(hT (i, false)).1])
        (show t < T (i, true) by linarith [(hT (i, true)).1]))] with s hs
      exact heq i hs
    · refine ContMDiffWithinAt.congr_of_eventuallyEq (f := g (i, true)) ?_ ?_
        (hright i t (by linarith))
      · refine (hg.contMDiffOn (i, true) t ⟨h2, ht.2⟩).mono_of_mem_nhdsWithin ?_
        filter_upwards [self_mem_nhdsWithin,
          mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds h2)] with s hs hs'
        exact ⟨hs', hs.2⟩
      · filter_upwards [mem_nhdsWithin_of_mem_nhds
          (Ioi_mem_nhds (show 1 / 2 < t by linarith))] with s hs
        exact hright i s hs
  · show mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (γ' i) (Icc 0 1) t (1 : ℝ) ≠ 0
    rcases lt_or_ge t (1 / 4) with h1 | h1
    · have hset : (Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 t] Ico (0 : ℝ) (1 / 4) := by
        filter_upwards [Iio_mem_nhds h1] with s hs
        exact propext ⟨fun h => ⟨h.1, hs⟩, fun h => ⟨h.1, by linarith [h.2]⟩⟩
      have hev : γ' i =ᶠ[𝓝[Ico (0 : ℝ) (1 / 4)] t] fun t => g (i, false) (1 - t) :=
        eventuallyEq_nhdsWithin_of_eqOn fun s hs => hleft i s (by linarith [hs.2])
      have htm : 1 - t ∈ Ioc (3 / 4 : ℝ) 1 := ⟨by linarith, by linarith [ht.1]⟩
      have hu : UniqueDiffWithinAt ℝ (Ico (0 : ℝ) (1 / 4)) t := uniqueDiffOn_Ico _ _ t ⟨ht.1, h1⟩
      rw [mfderivWithin_congr_set hset, hev.mfderivWithin_eq (hleft i t (by linarith)),
        show (fun t => g (i, false) (1 - t)) = g (i, false) ∘ fun t : ℝ => 1 - t from rfl,
        mfderivWithin_comp (u := Ioc (3 / 4 : ℝ) 1) t
          ((hg.contMDiffOn _ _ htm).mdifferentiableWithinAt (by simp))
          (differentiable_id.const_sub (1 : ℝ) t).mdifferentiableAt.mdifferentiableWithinAt
          (fun s hs => ⟨by linarith [hs.2], by linarith [hs.1]⟩) hu.uniqueMDiffWithinAt]
      have hd : mfderivWithin 𝓘(ℝ) 𝓘(ℝ) (fun t : ℝ => 1 - t) (Ico (0 : ℝ) (1 / 4)) t (1 : ℝ) =
          (-1 : ℝ) := by
        rw [mfderivWithin_eq_fderivWithin]
        show fderivWithin ℝ (fun t : ℝ => 1 - t) _ t 1 = _
        rw [fderivWithin_derivWithin]
        exact ((hasDerivAt_id t).const_sub 1).hasDerivWithinAt.derivWithin hu
      intro h0
      refine hg.velocity_ne_zero (i, false) _ htm ?_
      have h2 := (congrArg (fun v =>
        mfderivWithin 𝓘(ℝ) (𝓡∂ 2) (g (i, false)) (Ioc (3 / 4 : ℝ) 1) (1 - t) v) hd).symm.trans h0
      exact neg_eq_zero.1 ((map_neg _ (1 : ℝ)).symm.trans h2)
    rcases le_or_gt t (3 / 4) with h2 | h2
    · have hev : γ' i =ᶠ[𝓝 t] γ i := eventuallyEq_of_mem (Icc_mem_nhds
        (show 1 - T (i, false) < t by linarith [(hT (i, false)).1])
        (show t < T (i, true) by linarith [(hT (i, true)).1])) (heq i)
      rw [mfderivWithin_of_mem_nhds (Icc_mem_nhds (by linarith) (by linarith)), hev.mfderiv_eq]
      exact hv i t (hmid ⟨h1, h2⟩)
    · have hset : (Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 t] Ioc (3 / 4 : ℝ) 1 := by
        filter_upwards [Ioi_mem_nhds h2] with s hs
        exact propext ⟨fun h => ⟨hs, h.2⟩, fun h => ⟨by linarith [h.1], h.2⟩⟩
      have hev : γ' i =ᶠ[𝓝[Ioc (3 / 4 : ℝ) 1] t] g (i, true) :=
        eventuallyEq_nhdsWithin_of_eqOn fun s hs => hright i s (by linarith [hs.1])
      rw [mfderivWithin_congr_set hset, hev.mfderivWithin_eq (hright i t (by linarith))]
      exact hg.velocity_ne_zero (i, true) t ⟨h2, ht.2⟩
  · cases b
    · rw [show endParam false = (0 : ℝ) from rfl, hleft i 0 (by norm_num), sub_zero,
        hg.apply_one, hend]
      rfl
    · rw [show endParam true = (1 : ℝ) from rfl, hright i 1 (by norm_num), hg.apply_one, hend]
      rfl
  · rcases le_or_gt t (1 / 2) with h' | h'
    · rw [hleft i t h']
      rcases le_or_gt (3 / 4 : ℝ) (1 - t) with h2 | h2
      · exact hg.isInteriorPoint _ _ ⟨h2, by linarith [ht.1]⟩
      · rw [hTeq _ (show 1 - t ≤ T (i, false) by linarith [(hT (i, false)).1])]
        simpa [hh, halfTowards] using hi i t ht
    · rw [hright i t h']
      rcases le_or_gt (3 / 4 : ℝ) t with h2 | h2
      · exact hg.isInteriorPoint _ _ ⟨h2, ht.2⟩
      · rw [hTeq _ (show t ≤ T (i, true) by linarith [(hT (i, true)).1])]
        simpa [hh, halfTowards] using hi i t ht
  · rw [hγ', endVelocity_joinHalves (fun b => hg.contMDiffOn (i, b)) b, PiLp.neg_apply]
    exact neg_ne_zero.2 (hg.velocity_transversal (i, b))
  · rw [hγ', endVelocity_joinHalves (fun b => hg.contMDiffOn (i, b)) a,
      endVelocity_joinHalves (fun b => hg.contMDiffOn (j, b)) b, smul_neg]
    exact fun h' => hg.velocity_distinct (i, a) (j, b) (by rw [hend, hend]; exact e)
      (fun h'' => hne ⟨congrArg Prod.fst h'', congrArg Prod.snd h''⟩) r hr (neg_inj.1 h')
  · have key : ∀ i, ∀ t ∈ Ioo (0 : ℝ) 1, (∃ b, ∃ u ∈ Ico (3 / 4 : ℝ) 1,
        t = (bif b then u else 1 - u) ∧ γ' i t = g (i, b) u) ∨
        t ∈ Ioo (1 / 4 : ℝ) (3 / 4) ∧ γ' i t = γ i t := fun i t ht => by
      rcases le_or_gt t (1 / 4) with h1 | h1
      · exact .inl ⟨false, 1 - t, ⟨by linarith, by linarith [ht.1]⟩, by simp,
          hleft i t (by linarith)⟩
      rcases le_or_gt (3 / 4 : ℝ) t with h2 | h2
      · exact .inl ⟨true, t, ⟨h2, ht.2⟩, rfl, hright i t (by linarith)⟩
      · exact .inr ⟨⟨h1, h2⟩,
          heq i ⟨by linarith [(hT (i, false)).1], by linarith [(hT (i, true)).1]⟩⟩
    have mixed : ∀ i j b, ∀ u ∈ Ico (3 / 4 : ℝ) 1, ∀ s ∈ Ioo (1 / 4 : ℝ) (3 / 4),
        g (i, b) u ≠ γ j s := fun i j b u hu s hs' e => by
      have hmem : g (i, b) u ∈ C := e ▸ mem_iUnion.2 ⟨j, s, Ioo_subset_Icc_self hs', rfl⟩
      rw [hg.apply_eq_of_mem _ u hu hmem] at e
      obtain ⟨h1, h2⟩ := hsig (b := b) hu
      rcases hcross i j _ h1 s (hmid (Ioo_subset_Icc_self hs')) e with ⟨-, h3⟩ | ⟨h3, -⟩
      · exact h2 (h3 ▸ hs')
      · exact h2 h3
    rcases key i t ht with ⟨a, u, hu, rfl, hu'⟩ | ⟨ht2, ht'⟩ <;>
      rcases key j s hs' with ⟨b, w, hw, rfl, hw'⟩ | ⟨hs2, hs''⟩
    · rw [hu', hw'] at e
      obtain ⟨hk, rfl⟩ := hg.injective _ _ u hu w hw e
      rw [Prod.mk.injEq] at hk
      exact .inl ⟨hk.1, by rw [hk.2]⟩
    · exact absurd (hu'.symm.trans (e.trans hs'')) (mixed i j a u hu s hs2)
    · exact absurd (hw'.symm.trans (e.symm.trans ht')) (mixed j i b w hw t ht2)
    · exact .inr ⟨ht2, hs2, ht'.symm.trans (e.trans hs'')⟩
  · intro b
    have hγg : EqOn (halfTowards (γ' i) b) (g (i, b)) (Icc (3 / 4) 1) := fun t ht => by
      cases b
      · show γ' i (1 - t) = _
        rw [hleft i (1 - t) (by linarith [ht.1]), sub_sub_cancel]
      · exact hright i t (by linarith [ht.1])
    obtain ⟨H, hHc, hHe, hHf, hHi⟩ := hg.homotopic (i, b)
    refine IsEndHomotopic.congr ⟨fun q => H (1 - q.1, q.2),
      hHc.comp (by fun_prop) fun q hq => ⟨⟨by linarith [hq.1.2], by linarith [hq.1.1]⟩, hq.2⟩,
      fun t ht => ?_, fun s hs' => ?_, fun s hs' t ht h' => ?_⟩ hγg fun _ _ => rfl
    · simp only [sub_zero, sub_self]
      exact ⟨(hHe t ht).2, (hHe t ht).1⟩
    · obtain ⟨h1, h2⟩ := hHf _ (show 1 - s ∈ Icc (0 : ℝ) 1 from
        ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
      refine ⟨h1.trans ?_, h2.trans (hg.apply_one _).symm⟩
      rw [← (hHe _ (left_mem_Icc.2 (by norm_num))).2, (hHf 1 (right_mem_Icc.2 zero_le_one)).1]
    · exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hb h')
        (hHi _ ⟨by linarith [hs'.2], by linarith [hs'.1]⟩ t ht)

omit hb in
/-- The smoothed arcs are arc homotopic to the given ones. -/
lemma SmoothedArcs.isArcHomotopic {γ' : ι → ℝ → S.carrier} (h : SmoothedArcs γ γ')
    (hb : S.BoundaryMarked) (i : ι) : IsArcHomotopic (γ' i) (γ i) := by
  obtain ⟨c, hc, d, hd, he⟩ := h.eqOn i
  refine isArcHomotopic_of_isEndHomotopic (h.contMDiffOn i).continuousOn
    (fun t ht => (he ⟨by linarith [ht.1], by linarith [ht.2]⟩).symm) (fun t ht hm => ?_)
    (h.isEndHomotopic i)
  exact (ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint _).1 (hb hm)
    (h.isInteriorPoint i t ⟨by linarith [ht.1], by linarith [ht.2]⟩)

end Canon.MarkedSurface
