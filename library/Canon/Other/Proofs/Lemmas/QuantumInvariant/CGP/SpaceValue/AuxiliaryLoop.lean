import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.AnalyticColour
import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.KirbyDeletion
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.KirbyChoice
import Canon.Other.Proofs.Lemmas.QuantumInvariant.CGP.SpaceValue.Loops

/-!
# An auxiliary loop beside Kirby coloured loops

A loop whose colour varies may be added beside loops with Kirby colours whose parameters follow
it continuously: the value is then continuous where these parameters are not integers. A loop
coloured by the difference of the modules of weights `r - 1` and `r + 1` has the composition
factors of the difference of two lines, so it multiplies the value by one minus a phase.

## Main results

* `Canon.SpaceRibbonGraph.continuousAt_valueWithLoops_kirbyColour`
* `Canon.SpaceRibbonGraph.value_withLoops_sub_eq`
* `Canon.SpaceRibbonGraph.valueWithLoops_sub_eq`
-/

noncomputable section

open Finset Canon.UnrolledQuantumGroup
open scoped Manifold ContDiff

namespace Canon

namespace UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo]

/-- The Kirby colour as a sum over `Fin r`. -/
lemma kirbyColour_eq_sum_fin (γ : ℂ) :
    kirbyColour r γ = ∑ k : Fin r, Finsupp.single (highestWeightModule r (γ + r - 1 - 2 * (k : ℕ)))
      (modifiedDim r (γ + r - 1 - 2 * (k : ℕ))) :=
  (Fin.sum_univ_eq_sum_range (fun k => Finsupp.single (highestWeightModule r (γ + r - 1 - 2 * k))
    (modifiedDim r (γ + r - 1 - 2 * k))) r).symm

/-- `V_(r-1)` and the line of weight `2 r` have the weights of `V_(r+1)` and the trivial line. -/
lemma weightDim_highestWeightModule_sub_one (μ : ℂ) :
    (weightDim (highestWeightModule r ((r : ℂ) - 1)) μ : ℂ) + weightDim (lineModule r 2) μ =
      weightDim (highestWeightModule r ((r : ℂ) + 1)) μ + weightDim (lineModule r 0) μ := by
  let f : ℕ → ℂ := fun i => if 2 * (r : ℂ) - 2 * i = μ then 1 else 0
  have e : ∑ i ∈ range r, f i + f r = ∑ i ∈ range r, f (i + 1) + f 0 :=
    (sum_range_succ f r).symm.trans (sum_range_succ' f r)
  have h0 : ∀ i : ℕ, hwWeight r ((r : ℂ) + 1) i = 2 * r - 2 * i := fun i => by
    rw [hwWeight]; ring
  have h1 : ∀ i : ℕ, hwWeight r ((r : ℂ) - 1) i = 2 * r - 2 * (i + 1 : ℕ) := fun i => by
    rw [hwWeight]; push_cast; ring
  simp only [f, Nat.cast_zero, mul_zero, sub_zero, sub_self] at e
  simp only [weightDim_highestWeightModule, cast_weightDim_lineModule, h0, h1, Int.cast_ofNat,
    Int.cast_zero, zero_mul]
  linear_combination -e

end UnrolledWeightModule

namespace SpaceRibbonGraph

open UnrolledWeightModule

variable {r : ℕ} [r.AtLeastTwo] {G : SpaceRibbonGraph r}
  {L U : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))}

/-- Two links that do not meet form one. -/
lemma exists_joined_link (h : Disjoint L.image U.image) :
    ∃ (W : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)))
      (e : Fin W.numComponents ≃ Fin L.numComponents ⊕ Fin U.numComponents),
      ∀ i, W.band i = Sum.elim L.band U.band (e i) :=
  ⟨⟨L.numComponents + U.numComponents, Fin.append L.band U.band,
      L.isFramedLinkBand.append U.isFramedLinkBand fun i j s t =>
        h.ne_of_mem ⟨_, Set.mem_iUnion.2 ⟨i, s, rfl⟩, rfl⟩ ⟨_, Set.mem_iUnion.2 ⟨j, t, rfl⟩, rfl⟩⟩,
    finSumFinEquiv.symm, fun i => (EmbeddedRibbonGraph.sumElim_symm_eq_append _ _ i).symm⟩

/-- Two sets of loops may be added in either order. -/
theorem value_withLoops_withLoops_comm (h : Disjoint L.image U.image)
    (c : Fin L.numComponents → UnrolledWeightModule r)
    (v : Fin U.numComponents → UnrolledWeightModule r) (hL : Disjoint L.image G.1.image)
    (hU : Disjoint U.image G.1.image) (hLU : Disjoint L.image (G.withLoops U v hU).1.image)
    (hUL : Disjoint U.image (G.withLoops L c hL).1.image) :
    ((G.withLoops U v hU).withLoops L c hLU).value =
      ((G.withLoops L c hL).withLoops U v hUL).value := by
  obtain ⟨W, e, hb⟩ := exists_joined_link h
  have hb' : ∀ i, W.band i = Sum.elim U.band L.band ((e.trans (Equiv.sumComm _ _)) i) := fun i => by
    rw [hb i, Equiv.trans_apply]
    rcases e i with j | j <;> rfl
  have hW : Disjoint W.image G.1.image := by
    rw [FramedLink.image_eq_union e hb]; exact hL.union_left hU
  have hc : (fun i => Sum.elim v c ((e.trans (Equiv.sumComm _ _)) i)) =
      fun i => Sum.elim c v (e i) := funext fun i => by
    rw [Equiv.trans_apply]
    rcases e i with j | j <;> rfl
  rw [← value_eq_value_of_isIsotopic (withLoops_withLoops_isIsotopic _ hb' v c hW hU hLU), hc,
    value_eq_value_of_isIsotopic (withLoops_withLoops_isIsotopic e hb c v hW hL hUL)]

/-- Beside a loop with the highest weight module of a varying parameter, loops with Kirby colours
of parameters that follow it continuously and are no integers at `u₀` have a value continuous
there, if graphs with loops of typical colours have. -/
theorem continuousAt_valueWithLoops_kirbyColour (hLU : Disjoint L.image U.image)
    (hL : Disjoint L.image G.1.image) (hU : Disjoint U.image G.1.image)
    (α : ℂ → Fin L.numComponents → ℂ) {u₀ : ℂ} (hα : ∀ i, ContinuousAt (fun u => α u i) u₀)
    (hint : ∀ i (n : ℤ), α u₀ i ≠ n) (h : 0 < L.numComponents ∨ G.HasProjectiveStrand)
    (hcont : ∀ (W : FramedLink (𝓡 3) (EuclideanSpace ℝ (Fin 3))) (hW : Disjoint W.image G.1.image)
      (a₀ : Fin W.numComponents → ℂ), (G.HasProjectiveStrand ∨ ∃ i, ∀ m : ℤ, a₀ i ≠ m) →
      ContinuousAt (fun a : Fin W.numComponents → ℂ =>
        (G.withLoops W (fun i => highestWeightModule r (a i)) hW).value) a₀) :
    ContinuousAt (fun u => (G.withLoops U (fun _ => highestWeightModule r u) hU).valueWithLoops L
      fun i => kirbyColour r (α u i)) u₀ := by
  classical
  obtain ⟨W, e, hb⟩ := exists_joined_link hLU.symm
  have hW : Disjoint W.image G.1.image := by
    rw [FramedLink.image_eq_union e hb]; exact hU.union_left hL
  have hLU' : ∀ u, Disjoint L.image
      (G.withLoops U (fun _ => highestWeightModule r u) hU).1.image := fun u => by
    rw [image_withLoops]; exact hLU.union_right hL
  let a : (Fin L.numComponents → Fin r) → ℂ → Fin L.numComponents → ℂ :=
    fun k u i => α u i + r - 1 - 2 * (k i : ℕ)
  have heq : (fun u => (G.withLoops U (fun _ => highestWeightModule r u) hU).valueWithLoops L
      fun i => kirbyColour r (α u i)) = fun u => ∑ k : Fin L.numComponents → Fin r,
        (∏ i, modifiedDim r (a k u i)) * (G.withLoops W
          (fun i => highestWeightModule r (Sum.elim (fun _ => u) (a k u) (e i))) hW).value := by
    funext u
    simp only [valueWithLoops, dif_pos (hLU' u)]
    refine (sum_piFinset_support_mul_eq (fun i => kirbyColour r (α u i)) _ _
      (fun i => kirbyColour_eq_sum_fin (α u i))
      fun c => ((G.withLoops U _ hU).withLoops L c (hLU' u)).value).trans ?_
    refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
    rw [← value_eq_value_of_isIsotopic (withLoops_withLoops_isIsotopic e hb _ _ hW hU (hLU' u))]
    refine congrArg (fun c => (G.withLoops W c hW).value) (funext fun i => ?_)
    rcases e i with j | j <;> rfl
  rw [heq]
  have ha : ∀ k i (n : ℤ), a k u₀ i ≠ n := fun k i n hn =>
    hint i (n - r + 1 + 2 * (k i : ℕ)) (by simp only [a] at hn; push_cast; linear_combination hn)
  refine tendsto_finsetSum _ fun k _ => Filter.Tendsto.mul ?_ ?_
  · refine tendsto_finsetProd _ fun i _ => ?_
    exact ContinuousAt.comp (g := modifiedDim r) (f := fun u => a k u i)
      (analyticAt_modifiedDim (a := fun x : ℂ => x) analyticAt_id (ha k i)).continuousAt
      (((hα i).add continuousAt_const).sub continuousAt_const |>.sub continuousAt_const)
  · refine ContinuousAt.comp' (g := fun b : Fin W.numComponents → ℂ =>
      (G.withLoops W (fun i => highestWeightModule r (b i)) hW).value) (hcont W hW _ ?_)
      (continuousAt_pi.2 fun i => ?_)
    · rcases h with hn | hp
      · exact .inr ⟨e.symm (.inr ⟨0, hn⟩), fun m => by simpa using ha k ⟨0, hn⟩ m⟩
      · exact .inl hp
    · rcases e i with j | j
      · exact continuousAt_id
      · exact (((hα j).add continuousAt_const).sub continuousAt_const).sub continuousAt_const

/-- A loop coloured by `V_(r-1)` minus `V_(r+1)` multiplies the value by one minus the phase `t`
of the line of weight `2 r`, where values of loops are additive in the composition factors. -/
theorem value_withLoops_sub_eq (hU : Disjoint U.image G.1.image)
    (hadd : ∀ (V : Fin 4 → UnrolledWeightModule r) (a : Fin 4 → ℂ),
      (∀ μ : ℂ, ∑ j, a j * (weightDim (V j) μ : ℂ) = 0) →
        ∑ j, a j * (G.withLoops U (fun _ => V j) hU).value = 0)
    {t : ℂ} (h₀ : (G.withLoops U (fun _ => lineModule r 0) hU).value = G.value)
    (h₂ : (G.withLoops U (fun _ => lineModule r 2) hU).value = t * G.value) :
    (G.withLoops U (fun _ => highestWeightModule r ((r : ℂ) - 1)) hU).value -
        (G.withLoops U (fun _ => highestWeightModule r ((r : ℂ) + 1)) hU).value =
      (1 - t) * G.value := by
  have h := hadd ![highestWeightModule r ((r : ℂ) - 1), lineModule r 2,
    highestWeightModule r ((r : ℂ) + 1), lineModule r 0] ![1, 1, -1, -1] fun μ => by
    simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
    linear_combination weightDim_highestWeightModule_sub_one (r := r) μ
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, h₀, h₂] at h
  linear_combination h

/-- A relation between two colours of an auxiliary loop that holds beside the loops of `L` in
each of their colours holds beside them expanded linearly. -/
theorem valueWithLoops_sub_eq (hLU : Disjoint L.image U.image) (hL : Disjoint L.image G.1.image)
    (hU : Disjoint U.image G.1.image) (Ω : Fin L.numComponents → UnrolledWeightModule r →₀ ℂ)
    (V V' : UnrolledWeightModule r) (κ : ℂ)
    (h : ∀ (c : Fin L.numComponents → UnrolledWeightModule r), (∀ i, c i ∈ (Ω i).support) →
      ∀ hUL : Disjoint U.image (G.withLoops L c hL).1.image,
      ((G.withLoops L c hL).withLoops U (fun _ => V) hUL).value -
          ((G.withLoops L c hL).withLoops U (fun _ => V') hUL).value =
        κ * (G.withLoops L c hL).value) :
    (G.withLoops U (fun _ => V) hU).valueWithLoops L Ω -
        (G.withLoops U (fun _ => V') hU).valueWithLoops L Ω =
      κ * G.valueWithLoops L Ω := by
  classical
  have hd : ∀ X : UnrolledWeightModule r,
      Disjoint L.image (G.withLoops U (fun _ => X) hU).1.image := fun X => by
    rw [image_withLoops]; exact hLU.union_right hL
  have hUL : ∀ c, Disjoint U.image (G.withLoops L c hL).1.image := fun c => by
    rw [image_withLoops]; exact hLU.symm.union_right hU
  simp only [valueWithLoops, dif_pos hL, dif_pos (hd V), dif_pos (hd V'), mul_sum,
    ← sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  rw [value_withLoops_withLoops_comm hLU c _ hL hU (hd V) (hUL c),
    value_withLoops_withLoops_comm hLU c _ hL hU (hd V') (hUL c), ← mul_sub,
    h c (Fintype.mem_piFinset.1 hc) (hUL c)]
  ring

end SpaceRibbonGraph

end Canon

end
