import Canon.Other.Proofs.Skein.Stated.Stack
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The monoid of isotopy classes of stated tangles

Stacking is well defined on isotopy classes, where it makes a monoid with the empty tangle as
unit.
-/

noncomputable section

open Set Bundle
open scoped Manifold ContDiff Topology

namespace Canon.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

lemma append_comp {n m : ℕ} {X Y : Type*} (f : Fin n → X → Y) (g : Fin m → X → Y) {T : Type*}
    (φ : T → X) :
    (fun i t => Fin.append f g i (φ t)) =
      Fin.append (fun i t => f i (φ t)) fun i t => g i (φ t) := by
  funext i t
  induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]

namespace StatedTangle

lemma iUnion_fin_append {n m : ℕ} {X : Type*} (f : Fin n → Set X) (g : Fin m → Set X) :
    ⋃ i, Fin.append f g i = (⋃ i, f i) ∪ ⋃ i, g i := by
  refine Set.Subset.antisymm (Set.iUnion_subset fun i => ?_) ?_
  · induction i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact (subset_iUnion f i).trans subset_union_left
    | right i => rw [Fin.append_right]; exact (subset_iUnion g i).trans subset_union_right
  · refine union_subset (iUnion_subset fun i => ?_) (iUnion_subset fun i => ?_)
    · exact (Fin.append_left f g i).symm.subset.trans (subset_iUnion _ _)
    · exact (Fin.append_right f g i).symm.subset.trans (subset_iUnion _ _)

lemma support_stack (α β : StatedTangle F) :
    (α.stack β).support =
      heightMap (1/2) (1/2) '' α.support ∪ heightMap (1/2) 0 '' β.support := by
  simp only [Tangle.support, image_union, image_iUnion, ← range_comp, image_image]
  have hl : ∀ i, range (Fin.append (fun i t => heightMap (1/2) (1/2) (α.loop i t))
      (fun i t => heightMap (1/2) 0 (β.loop i t)) i) =
      Fin.append (fun i => range fun t => heightMap (1/2) (1/2) (α.loop i t))
        (fun i => range fun t => heightMap (1/2) 0 (β.loop i t)) i := by
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  have ha : ∀ i, Fin.append (fun i t => heightMap (1/2) (1/2) (α.arc i t))
      (fun i t => heightMap (1/2) 0 (β.arc i t)) i '' Icc 0 1 =
      Fin.append (fun i => (fun t => heightMap (1/2) (1/2) (α.arc i t)) '' Icc 0 1)
        (fun i => (fun t => heightMap (1/2) 0 (β.arc i t)) '' Icc 0 1) i := by
    intro i
    induction i using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
  simp only [hl, ha, iUnion_fin_append, Function.comp_def]
  rw [union_union_union_comm]

/-- The change of height of a signed point of `F × ℝ`. -/
def heightEnd (a b : ℝ) (q : (F × ℝ) × ℤˣ) : (F × ℝ) × ℤˣ :=
  ((q.1.1, a * q.1.2 + b), q.2)

lemma statedEnds_stack (α β : StatedTangle F) :
    (α.stack β).statedEnds =
      heightEnd (1/2) (1/2) '' α.statedEnds ∪ heightEnd (1/2) 0 '' β.statedEnds := by
  ext q
  simp only [statedEnds, ← range_comp, mem_union, mem_range]
  constructor
  · rintro ⟨⟨i, b⟩, rfl⟩
    induction i using Fin.addCases with
    | left i => exact .inl ⟨(i, b), by simp only [Tangle.endPoint, Fin.append_left]; rfl⟩
    | right i => exact .inr ⟨(i, b), by simp only [Tangle.endPoint, Fin.append_right]; rfl⟩
  · rintro (⟨⟨i, b⟩, rfl⟩ | ⟨⟨i, b⟩, rfl⟩)
    · exact ⟨(Fin.castAdd _ i, b), by simp only [Tangle.endPoint, Fin.append_left]; rfl⟩
    · exact ⟨(Fin.natAdd _ i, b), by simp only [Tangle.endPoint, Fin.append_right]; rfl⟩

/-- The constant family shows that a tangle is one step from itself, also after renumbering. -/
lemma isotopyStep_refl (α : StatedTangle F) : α.IsotopyStep α :=
  ⟨Equiv.refl _, fun _ => false,
    ⟨Equiv.refl _, fun _ => false, fun i p => α.loop i p.2, fun i p => α.arc i p.2,
      fun i => (α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff,
      fun i => (α.isTangleBand.smooth i).comp contDiff_snd.contMDiff.contMDiffOn
        (fun p hp => hp.2),
      fun _ => α.isTangleBand, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩,
    fun i b => by simp⟩

/-- Interpolating between two changes of height is a family of tangles: a tangle whose components
are those of `α` rescaled by `(a, b)` is one step from `α`. -/
lemma isotopyStep_of_heightMap {α β : StatedTangle F} {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hab : a + b ≤ 1) (e' : Fin α.numLoops ≃ Fin β.numLoops) (e : Fin α.numArcs ≃ Fin β.numArcs)
    (hl : ∀ i t, β.loop (e' i) t = heightMap a b (α.loop i t))
    (harc : ∀ i t, β.arc (e i) t = heightMap a b (α.arc i t))
    (hs : ∀ i c, β.state (e i, c) = α.state (i, c)) : α.IsotopyStep β := by
  let w : ℝ → ℝ := fun s => Real.smoothTransition s
  have hw : ContDiff ℝ ∞ w := Real.smoothTransition.contDiff
  have hw' : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 := hw.comp contDiff_fst
  have hA : ContDiff ℝ ∞ fun p : ℝ × ℝ => (1 - w p.1) + w p.1 * a :=
    (contDiff_const.sub hw').add (hw'.mul contDiff_const)
  have hB : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 * b := hw'.mul contDiff_const
  refine ⟨e, fun _ => false, ⟨e', fun _ => false,
    fun i p => heightMap ((1 - w p.1) + w p.1 * a) (w p.1 * b) (α.loop i p.2),
    fun i p => heightMap ((1 - w p.1) + w p.1 * a) (w p.1 * b) (α.arc i p.2),
    fun i => contMDiffOn_univ.1 (contMDiffOn_heightMap
      ((α.isTangleBand.loops.smooth i).comp contDiff_snd.contMDiff).contMDiffOn
      hA.contMDiff.contMDiffOn hB.contMDiff.contMDiffOn),
    fun i => contMDiffOn_heightMap ((α.isTangleBand.smooth i).comp
      contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2)) hA.contMDiff.contMDiffOn
      hB.contMDiff.contMDiffOn,
    fun s => ?_, fun i t => ?_, fun i t _ => ?_, fun i t => ?_, fun i t _ => ?_⟩,
    fun i c => by simpa using hs i c⟩
  · have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    refine α.isTangleBand.heightMap (a := (1 - w s) + w s * a) (b := w s * b) ?_
      (mul_nonneg h0 hb) ?_
    · simp only [w]
      rcases eq_or_lt_of_le h1 with h | h
      · rw [h]
        linarith
      · nlinarith [mul_nonneg h0 ha.le]
    · simp only [w]
      nlinarith
  · simp [w, heightMap_one_zero]
  · simp [w, heightMap_one_zero]
  · simp [w, hl]
  · simp [w, harc]

lemma isotopyStep_stack {α α' β β' : StatedTangle F} (h : α.IsotopyStep α')
    (h' : β.IsotopyStep β') : (α.stack β).IsotopyStep (α'.stack β') := by
  obtain ⟨e₁, r₁, ⟨l₁, q₁, Φ₁, Ψ₁, sΦ₁, sΨ₁, hb₁, zΦ₁, zΨ₁, oΦ₁, oΨ₁⟩, st₁⟩ := h
  obtain ⟨e₂, r₂, ⟨l₂, q₂, Φ₂, Ψ₂, sΦ₂, sΨ₂, hb₂, zΦ₂, zΨ₂, oΦ₂, oΨ₂⟩, st₂⟩ := h'
  refine ⟨finSumFinEquiv.symm.trans ((e₁.sumCongr e₂).trans finSumFinEquiv), Fin.append r₁ r₂,
    ⟨finSumFinEquiv.symm.trans ((l₁.sumCongr l₂).trans finSumFinEquiv), Fin.append q₁ q₂,
      Fin.append (fun i p => heightMap (1/2) (1/2) (Φ₁ i p))
        (fun i p => heightMap (1/2) 0 (Φ₂ i p)),
      Fin.append (fun i p => heightMap (1/2) (1/2) (Ψ₁ i p))
        (fun i p => heightMap (1/2) 0 (Ψ₂ i p)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact contMDiffOn_univ.1
        (contMDiffOn_heightMap (sΦ₁ i).contMDiffOn contMDiffOn_const contMDiffOn_const)
    · exact contMDiffOn_univ.1
        (contMDiffOn_heightMap (sΦ₂ i).contMDiffOn contMDiffOn_const contMDiffOn_const)
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) <;>
      simp only [Fin.append_left, Fin.append_right]
    · exact contMDiffOn_heightMap (sΨ₁ i) contMDiffOn_const contMDiffOn_const
    · exact contMDiffOn_heightMap (sΨ₂ i) contMDiffOn_const contMDiffOn_const
  · intro s
    have h₁ := hb₁ s
    have h₂ := hb₂ s
    rw [append_comp _ _ (fun t : ℝ => (s, t)), append_comp _ _ (fun t : ℝ => (s, t))]
    refine IsTangleBand.append (h₁.heightMap (a := 1/2) (b := 1/2) one_half_pos (by norm_num)
      (by norm_num)) (h₂.heightMap (a := 1/2) (b := 0) one_half_pos le_rfl (by norm_num)) (1/2)
      (fun i t => ?_) (fun i t ht => ?_) (fun i t => ?_) (fun i t ht => ?_)
    · have : 0 < (Φ₁ i (s, t)).proj.2 := (h₁.loop_height i t).1
      show _ < 1/2 * _ + 1/2
      linarith
    · have : 0 < (Ψ₁ i (s, t)).proj.2 := (h₁.arc_height i t ht).1
      show _ < 1/2 * _ + 1/2
      linarith
    · have : (Φ₂ i (s, t)).proj.2 < 1 := (h₂.loop_height i t).2
      show 1/2 * _ + 0 < _
      linarith
    · have : (Ψ₂ i (s, t)).proj.2 < 1 := (h₂.arc_height i t ht).2
      show 1/2 * _ + 0 < _
      linarith
  all_goals
    intro i
    induction i using Fin.addCases <;>
      simp +contextual [stack, Fin.append_left, Fin.append_right, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_natAdd, zΦ₁, zΨ₁, oΦ₁, oΨ₁, zΦ₂, zΨ₂, oΦ₂, oΨ₂, st₁, st₂]

lemma isIsotopic_stack {α α' β β' : StatedTangle F} (h : α.IsIsotopic α')
    (h' : β.IsIsotopic β') : (α.stack β).IsIsotopic (α'.stack β') := by
  refine Relation.EqvGen.trans _ (α'.stack β) _ ?_ ?_
  · induction h with
    | rel x y hxy => exact .rel _ _ (isotopyStep_stack hxy (isotopyStep_refl β))
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  · induction h' with
    | rel x y hxy => exact .rel _ _ (isotopyStep_stack (isotopyStep_refl α') hxy)
    | refl x => exact .refl _
    | symm x y _ ih => exact .symm _ _ ih
    | trans x y z _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂

lemma isotopyStep_empty_stack (α : StatedTangle F) :
    α.IsotopyStep ((StatedTangle.empty F).stack α) :=
  isotopyStep_of_heightMap one_half_pos le_rfl (by norm_num)
    ⟨Fin.natAdd 0, fun i => ⟨i, by simpa [stack, StatedTangle.empty, Tangle.empty] using i.isLt⟩,
      fun i => Fin.ext (by simp), fun i => Fin.ext (by simp)⟩
    ⟨Fin.natAdd 0, fun i => ⟨i, by simpa [stack, StatedTangle.empty, Tangle.empty] using i.isLt⟩,
      fun i => Fin.ext (by simp), fun i => Fin.ext (by simp)⟩
    (fun i t => congrFun (Fin.append_right
      (fun i t => heightMap (1/2) (1/2) ((StatedTangle.empty F).loop i t))
      (fun i t => heightMap (1/2) 0 (α.loop i t)) i) t)
    (fun i t => congrFun (Fin.append_right
      (fun i t => heightMap (1/2) (1/2) ((StatedTangle.empty F).arc i t))
      (fun i t => heightMap (1/2) 0 (α.arc i t)) i) t)
    (fun i c => congrFun (Fin.append_right (fun i b => (StatedTangle.empty F).state (i, b))
      (fun i b => α.state (i, b)) i) c)

lemma isotopyStep_stack_empty (α : StatedTangle F) :
    α.IsotopyStep (α.stack (StatedTangle.empty F)) :=
  isotopyStep_of_heightMap one_half_pos one_half_pos.le (by norm_num)
    (finCongr (Nat.add_zero _).symm) (finCongr (Nat.add_zero _).symm)
    (fun i t => congrFun (Fin.append_left (fun i t => heightMap (1/2) (1/2) (α.loop i t))
      (fun i t => heightMap (1/2) 0 ((StatedTangle.empty F).loop i t)) i) t)
    (fun i t => congrFun (Fin.append_left (fun i t => heightMap (1/2) (1/2) (α.arc i t))
      (fun i t => heightMap (1/2) 0 ((StatedTangle.empty F).arc i t)) i) t)
    (fun i c => congrFun (Fin.append_left (fun i b => α.state (i, b))
      (fun i b => (StatedTangle.empty F).state (i, b)) i) c)

lemma isotopyStep_stack_assoc (α β γ : StatedTangle F) :
    ((α.stack β).stack γ).IsotopyStep (α.stack (β.stack γ)) := by
  let w : ℝ → ℝ := fun s => Real.smoothTransition s
  have hw : ContDiff ℝ ∞ fun p : ℝ × ℝ => w p.1 := Real.smoothTransition.contDiff.comp contDiff_fst
  let a₁ : ℝ → ℝ := fun s => 1/4 + w s * (1/4)
  let b₁ : ℝ → ℝ := fun s => 3/4 - w s * (1/4)
  let b₂ : ℝ → ℝ := fun s => 1/2 - w s * (1/4)
  let a₃ : ℝ → ℝ := fun s => 1/2 - w s * (1/4)
  have hp : ContDiff ℝ ∞ fun p : ℝ × ℝ => a₁ p.1 := contDiff_const.add (hw.mul contDiff_const)
  have hq : ContDiff ℝ ∞ fun p : ℝ × ℝ => b₁ p.1 := contDiff_const.sub (hw.mul contDiff_const)
  have hr : ContDiff ℝ ∞ fun p : ℝ × ℝ => b₂ p.1 := contDiff_const.sub (hw.mul contDiff_const)
  refine ⟨finCongr (Nat.add_assoc _ _ _), fun _ => false,
    ⟨finCongr (Nat.add_assoc _ _ _), fun _ => false,
      Fin.append (Fin.append (fun i p => heightMap (a₁ p.1) (b₁ p.1) (α.loop i p.2))
          (fun i p => heightMap (1/4) (b₂ p.1) (β.loop i p.2)))
        (fun i p => heightMap (a₃ p.1) 0 (γ.loop i p.2)),
      Fin.append (Fin.append (fun i p => heightMap (a₁ p.1) (b₁ p.1) (α.arc i p.2))
          (fun i p => heightMap (1/4) (b₂ p.1) (β.arc i p.2)))
        (fun i p => heightMap (a₃ p.1) 0 (γ.arc i p.2)),
      ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · refine Fin.addCases (fun k => ?_) (fun i => ?_)
    · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      · exact contMDiffOn_univ.1 (contMDiffOn_heightMap
          ((α.isTangleBand.loops.smooth _).comp contDiff_snd.contMDiff).contMDiffOn
          hp.contMDiff.contMDiffOn hq.contMDiff.contMDiffOn)
      · exact contMDiffOn_univ.1 (contMDiffOn_heightMap
          ((β.isTangleBand.loops.smooth _).comp contDiff_snd.contMDiff).contMDiffOn
          contMDiffOn_const hr.contMDiff.contMDiffOn)
    · simp only [Fin.append_right]
      exact contMDiffOn_univ.1 (contMDiffOn_heightMap
          ((γ.isTangleBand.loops.smooth _).comp contDiff_snd.contMDiff).contMDiffOn
          hr.contMDiff.contMDiffOn contMDiffOn_const)
  · refine Fin.addCases (fun k => ?_) (fun i => ?_)
    · induction k using Fin.addCases <;> simp only [Fin.append_left, Fin.append_right]
      · exact contMDiffOn_heightMap ((α.isTangleBand.smooth _).comp
          contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2))
          hp.contMDiff.contMDiffOn hq.contMDiff.contMDiffOn
      · exact contMDiffOn_heightMap ((β.isTangleBand.smooth _).comp
          contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2))
          contMDiffOn_const hr.contMDiff.contMDiffOn
    · simp only [Fin.append_right]
      exact contMDiffOn_heightMap ((γ.isTangleBand.smooth _).comp
          contDiff_snd.contMDiff.contMDiffOn (fun p hp => hp.2))
          hr.contMDiff.contMDiffOn contMDiffOn_const
  · intro s
    have h0 := Real.smoothTransition.nonneg s
    have h1 := Real.smoothTransition.le_one s
    have p₁ : 0 < a₁ s := by simp only [a₁, w]; linarith
    have p₃ : 0 < a₃ s := by simp only [a₃, w]; linarith
    have t₁ : a₁ s + b₁ s ≤ 1 := by simp only [a₁, b₁, w]; linarith
    have q₁ : 0 ≤ b₁ s := by simp only [b₁, w]; linarith
    have q₂ : 0 ≤ b₂ s := by simp only [b₂, w]; linarith
    have t₂ : 1/4 + b₂ s ≤ 1 := by simp only [b₂, w]; linarith
    have t₃ : a₃ s + 0 ≤ 1 := by simp only [a₃, w]; linarith
    have f₁ : ∀ z : ℝ, 0 < z → b₁ s < a₁ s * z + b₁ s := fun z hz => by
      have := mul_pos p₁ hz
      linarith
    have f₂ : ∀ z : ℝ, 0 < z → z < 1 →
        b₂ s < 1/4 * z + b₂ s ∧ 1/4 * z + b₂ s < b₁ s := fun z hz hz' => by
      refine ⟨by linarith, ?_⟩
      simp only [b₁, b₂, w]
      linarith
    have f₃ : ∀ z : ℝ, z < 1 → a₃ s * z + 0 < b₂ s := fun z hz => by
      have := mul_pos p₃ (sub_pos.2 hz)
      have : a₃ s = b₂ s := rfl
      nlinarith
    have hle : b₂ s ≤ b₁ s := by simp only [b₁, b₂, w]; linarith
    rw [append_comp _ _ (fun t : ℝ => (s, t)), append_comp _ _ (fun t : ℝ => (s, t)),
      append_comp _ _ (fun t : ℝ => (s, t)), append_comp _ _ (fun t : ℝ => (s, t))]
    refine IsTangleBand.append (IsTangleBand.append (α.isTangleBand.heightMap p₁ q₁ t₁)
        (β.isTangleBand.heightMap (by norm_num : (0:ℝ) < 1/4) q₂ t₂) (b₁ s)
        (fun i t => f₁ _ (α.isTangleBand.loop_height i t).1)
        (fun i t ht => f₁ _ (α.isTangleBand.arc_height i t ht).1)
        (fun i t => (f₂ _ (β.isTangleBand.loop_height i t).1 (β.isTangleBand.loop_height i t).2).2)
        (fun i t ht => (f₂ _ (β.isTangleBand.arc_height i t ht).1
          (β.isTangleBand.arc_height i t ht).2).2))
      (γ.isTangleBand.heightMap p₃ le_rfl t₃) (b₂ s) ?_ ?_
      (fun i t => f₃ _ (γ.isTangleBand.loop_height i t).2)
      (fun i t ht => f₃ _ (γ.isTangleBand.arc_height i t ht).2)
    · refine Fin.addCases (fun i t => ?_) (fun i t => ?_) <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact hle.trans_lt (f₁ _ (α.isTangleBand.loop_height i t).1)
      · exact (f₂ _ (β.isTangleBand.loop_height i t).1 (β.isTangleBand.loop_height i t).2).1
    · refine Fin.addCases (fun i t ht => ?_) (fun i t ht => ?_) <;>
        simp only [Fin.append_left, Fin.append_right]
      · exact hle.trans_lt (f₁ _ (α.isTangleBand.arc_height i t ht).1)
      · exact (f₂ _ (β.isTangleBand.arc_height i t ht).1
          (β.isTangleBand.arc_height i t ht).2).1
  all_goals
    intro i
    have c₁ : ∀ {l m n : ℕ} (h : l + m + n = l + (m + n)) (k : Fin l),
        Fin.cast h (Fin.castAdd n (Fin.castAdd m k)) = Fin.castAdd (m + n) k :=
      fun _ _ => Fin.ext (by simp)
    have c₂ : ∀ {l m n : ℕ} (h : l + m + n = l + (m + n)) (k : Fin m),
        Fin.cast h (Fin.castAdd n (Fin.natAdd l k)) = Fin.natAdd l (Fin.castAdd n k) :=
      fun _ _ => Fin.ext (by simp)
    have c₃ : ∀ {l m n : ℕ} (h : l + m + n = l + (m + n)) (k : Fin n),
        Fin.cast h (Fin.natAdd (l + m) k) = Fin.natAdd l (Fin.natAdd m k) :=
      fun _ _ => Fin.ext (by simp [Nat.add_assoc])
    induction i using Fin.addCases with
    | left k =>
      induction k using Fin.addCases <;>
        simp [stack, Fin.append_left, Fin.append_right, heightMap_heightMap, a₁, b₁, b₂, a₃, w,
          c₁, c₂] <;> norm_num
    | right k =>
      simp [stack, Fin.append_right, heightMap_heightMap, a₁, b₁, b₂, a₃, w,
        c₃] <;> norm_num

end StatedTangle

namespace TangleClass

/-- Stacking makes the isotopy classes of stated tangles a monoid. -/
instance : Monoid (TangleClass F) where
  mul := Quotient.map₂ StatedTangle.stack fun _ _ h _ _ h' => StatedTangle.isIsotopic_stack h h'
  one := TangleClass.mk (StatedTangle.empty F)
  mul_assoc x y z := by
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    induction z using Quotient.inductionOn
    exact Quotient.sound (.rel _ _ (StatedTangle.isotopyStep_stack_assoc _ _ _))
  one_mul x := by
    induction x using Quotient.inductionOn
    exact Quotient.sound (.symm _ _ (.rel _ _ (StatedTangle.isotopyStep_empty_stack _)))
  mul_one x := by
    induction x using Quotient.inductionOn
    exact Quotient.sound (.symm _ _ (.rel _ _ (StatedTangle.isotopyStep_stack_empty _)))

lemma mk_mul_mk (α β : StatedTangle F) :
    TangleClass.mk α * TangleClass.mk β = TangleClass.mk (α.stack β) := rfl

lemma one_eq : (1 : TangleClass F) = TangleClass.mk (StatedTangle.empty F) := rfl

end TangleClass

end Canon.Skein
