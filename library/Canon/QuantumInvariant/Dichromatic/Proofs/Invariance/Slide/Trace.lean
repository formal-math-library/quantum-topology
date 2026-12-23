import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.SlideColouring
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Slide.Absorb

/-!
# The slide over a weighted colour in closed words

In a closed word the component slid over carries weights that absorb the colour of the component
that is slid. Then the sum over the colours of the doubled word is that of the plain crossing with
the inverse twist on the sliding component, as for the dimensions.

## Main results

* `HandleCalculus.sum_weight_mul_trace_slideRight`,
  `HandleCalculus.sum_weight_mul_trace_slideLeft`
* `HandleCalculus.sum_weight_mul_closedTrace_slide`
-/

open CategoryTheory MonoidalCategory
open Canon Canon.StateSum Canon.BraidLine
open RibbonCategory (twist)

namespace HandleCalculus

universe w v u w' w'' i

variable {k : Type w} [Field k] {D : Type u} [Category.{v} D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D] [RibbonCategory D]
  [Preadditive D] [Linear k D] [MonoidalPreadditive D] [MonoidalLinear k D]
  [IsFiniteSemisimpleSpherical k D]
  {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → D}
  {β : Type w'} {f : β → D} {a : β} {l r : List (Option β)} {v : List (ℕ × Bool)}
  (hv : ∀ y ∈ v, y.1 + 1 < (l ++ none :: some a :: r).length)
  (htop : top (l ++ none :: some a :: r) v = l ++ some a :: none :: r)
  (hcyc : ∀ i, (l ++ some a :: none :: r)[i]? = some none →
    ∃ n : ℕ, ((posPerm v * Equiv.swap l.length (l.length + 1))⁻¹ ^ n) (l.length + 1) = i)

include hv hcyc in
/-- The slide over a weighted component whose copy lies last. -/
theorem sum_weight_mul_trace_slideRight (hJ : IsCompleteSimpleFamily k J) {U : ι → k}
    (hU : Absorbs J U (f a)) :
    ∑ s, U s * slideTrace k f htop (J s ⊗ f a) (skipLast (f a) (J s)) =
      ∑ c, U c * slideTrace k f htop (J c)
        ((β_ (f a) (J c)).hom ≫ J c ◁ (twist (f a)).inv) := by
  rw [Finset.sum_congr rfl fun s _ => congrArg (U s * ·)
    (slideTrace_eq_sum hv htop hcyc hJ (f := f) (J s ⊗ f a) (skipLast (f a) (J s)))]
  simp only [whiskerLeft_comp_skipLast, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  have h := congrArg (fun m => slideTrace k f htop (J c) ((β_ (f a) (J c)).hom ≫ m))
    (hU.sum_splitCrossing c fun s => Module.finBasis k (J c ⟶ J s ⊗ f a))
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

include hv hcyc in
/-- The slide over a weighted component whose copy lies first. -/
theorem sum_weight_mul_trace_slideLeft (hJ : IsCompleteSimpleFamily k J) {U : ι → k}
    (hU : Absorbs J U (f a)) :
    ∑ s, U s * slideTrace k f htop (f a ⊗ J s) (skipFirst (f a) (J s)) =
      ∑ c, U c * slideTrace k f htop (J c)
        ((β_ (f a) (J c)).hom ≫ J c ◁ (twist (f a)).inv) := by
  rw [Finset.sum_congr rfl fun s _ => congrArg (U s * ·)
    (slideTrace_eq_sum hv htop hcyc hJ (f := f) (f a ⊗ J s) (skipFirst (f a) (J s)))]
  simp only [whiskerLeft_comp_skipFirst, smul_eq_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  let B := fun s => (Module.finBasis k (J c ⟶ f a ⊗ J s)).map
    (Linear.homCongr k (Iso.refl (J c)) (β_ (f a) (J s)))
  have hB : ∀ s j, traceDual (B s) j =
      (β_ (f a) (J s)).inv ≫ traceDual (Module.finBasis k (J c ⟶ f a ⊗ J s)) j := by
    intro s j
    refine (eq_pairingDualBasis _ _ _ _ _ fun l => ?_).symm
    rw [← pairing_pairingDualBasis (homTracePairing k _ _) (homTracePairing_flip_bijective k _ _)
      (Module.finBasis k (J c ⟶ f a ⊗ J s)) l j]
    simp [B, homTracePairing_apply, Linear.homCongr_apply, traceScalar_apply]
  have h := congrArg (fun m => slideTrace k f htop (J c) ((β_ (f a) (J c)).hom ≫ m))
    (hU.sum_splitCrossing c B)
  simp only [Preadditive.comp_sum, Linear.comp_smul, map_sum, map_smul, smul_eq_mul,
    Finset.mul_sum, hB] at h
  simp only [B, Module.Basis.map_apply, Linear.homCongr_apply, Iso.refl_inv,
    Category.id_comp] at h
  rw [← h]
  exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

omit hv htop hcyc

variable {κ : Type w''}

/-- **The weighted slide identity over colourings, at the first letter of a word.** The component
slid over is weighted by `U`, the others by any function `W`, and `U` absorbs the colour of the
sliding component wherever `W` is not zero. -/
theorem sum_weight_mul_closedTrace_slide [Fintype β] [Fintype κ] [DecidableEq β] [DecidableEq κ]
    (hJ : IsCompleteSimpleFamily k J) {θ : ι → k}
    (hθ : ∀ s, (twist (J s)).hom = θ s • 𝟙 (J s)) (U : ι → k) (W : (β → ι) → k)
    (e : Option β ≃ κ) (a : β) (hU : ∀ ψ, W ψ ≠ 0 → Absorbs J U (J (ψ a)))
    (d : Bool) {l r : List (Option β)} {v : List (ℕ × Bool)}
    (hv : ∀ y ∈ v, y.1 + 1 < (l ++ none :: some a :: r).length)
    (htop : top (l ++ none :: some a :: r) v = l ++ some a :: none :: r)
    (hcyc : ∀ i, (l ++ some a :: none :: r)[i]? = some none →
      ∃ n : ℕ, ((posPerm v * Equiv.swap l.length (l.length + 1))⁻¹ ^ n) (l.length + 1) = i)
    (h₁ : top ((l ++ some a :: none :: r).map e) ((l.length, true) :: v) =
      (l ++ some a :: none :: r).map e)
    (h₂ : top ((l ++ some a :: none :: r).flatMap (slideEnds e a d))
      (shift (l.flatMap (slideEnds e a d)).length [slideLetter d] ++
        blockWord (slideEnds e a d) (l ++ none :: some a :: r) v) =
      (l ++ some a :: none :: r).flatMap (slideEnds e a d)) :
    ∑ ψ : κ → ι, U (ψ (e none)) * W (fun b => ψ (e (some b))) *
        closedTrace k (fun x => J (ψ x)) h₁ =
      ∑ ψ : κ → ι, U (ψ (e none)) * W (fun b => ψ (e (some b))) * θ (ψ (e (some a))) *
        closedTrace k (endObject fun x => J (ψ x)) h₂ := by
  let E : ι × (β → ι) ≃ (κ → ι) :=
    (Equiv.piOptionEquivProd (β := fun _ : Option β => ι)).symm.trans
      (e.arrowCongr (Equiv.refl ι))
  have hE : ∀ x y, E x (e y) = y.elim x.1 x.2 := by
    intro x y
    cases y <;> simp [E, Equiv.piOptionEquivProd]
  have hsrc : top (l ++ some a :: none :: r) ((l.length, true) :: v) = l ++ some a :: none :: r :=
    by rw [top, swapAt_split, htop]
  rw [← E.sum_comp, ← E.sum_comp, Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun ψ _ => ?_
  have hprod : ∀ s, U (E (s, ψ) (e none)) * W (fun b => E (s, ψ) (e (some b))) = W ψ * U s := by
    intro s
    simp [hE, mul_comm]
  simp only [hprod]
  by_cases hW : W ψ = 0
  · simp [hW]
  have ht : θ (ψ a) ≠ 0 := by
    intro h0
    have h := (twist (J (ψ a))).hom_inv_id
    rw [hθ, h0, zero_smul, Limits.zero_comp] at h
    exact hJ.id_ne_zero _ h.symm
  have hinv : (twist (J (ψ a))).inv = (θ (ψ a))⁻¹ • 𝟙 (J (ψ a)) := by
    rw [← cancel_epi (twist (J (ψ a))).hom, Iso.hom_inv_id, hθ, Linear.smul_comp, Category.id_comp,
      smul_smul, mul_inv_cancel₀ ht, one_smul]
  have horig : ∀ s, closedTrace k (fun x => J (E (s, ψ) x)) h₁ =
      slideTrace k (fun b => J (ψ b)) htop (J s) ((β_ (J (ψ a)) (J s)).hom) := by
    intro s
    rw [closedTrace_map (fun x => J (E (s, ψ) x)) e hsrc h₁,
      closedTrace_congr (f' := withColour (fun b => J (ψ b)) (J s))
        (funext fun y => by cases y <;> simp [hE]) rfl rfl hsrc hsrc,
      closedTrace_cons _ hsrc htop]
    rfl
  have hcable : ∀ s, closedTrace k (endObject fun x => J (E (s, ψ) x)) h₂ =
      (bif d then slideTrace k (fun b => J (ψ b)) htop (J s ⊗ J (ψ a)) (skipLast (J (ψ a)) (J s))
        else slideTrace k (fun b => J (ψ b)) htop (J (ψ a) ⊗ J s)
          (skipFirst (J (ψ a)) (J s))) := by
    intro s
    have hf : (fun x => J (E (s, ψ) (e (some x)))) = fun b => J (ψ b) :=
      funext fun x => by simp [hE]
    have hJs : J (E (s, ψ) (e none)) = J s := by simp [hE]
    cases d
    · refine (closedTrace_slideEnds_false (fun x => J (E (s, ψ) x)) e a hv htop h₂).trans ?_
      have key : ∀ (f : β → D) (X : D), f = (fun b => J (ψ b)) → X = J s →
          slideTrace k f htop (f a ⊗ X) (skipFirst (f a) X) =
            slideTrace k (fun b => J (ψ b)) htop (J (ψ a) ⊗ J s)
              (skipFirst (J (ψ a)) (J s)) := by
        intro f X hf hX
        subst hf hX
        rfl
      exact key _ _ hf hJs
    · refine (closedTrace_slideEnds_true (fun x => J (E (s, ψ) x)) e a hv htop h₂).trans ?_
      have key : ∀ (f : β → D) (X : D), f = (fun b => J (ψ b)) → X = J s →
          slideTrace k f htop (X ⊗ f a) (skipLast (f a) X) =
            slideTrace k (fun b => J (ψ b)) htop (J s ⊗ J (ψ a))
              (skipLast (J (ψ a)) (J s)) := by
        intro f X hf hX
        subst hf hX
        rfl
      exact key _ _ hf hJs
  simp only [horig, hcable, hE, Option.elim_some, mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  refine congrArg _ ?_
  have hT : ∀ c, slideTrace k (fun b => J (ψ b)) htop (J c)
      ((β_ (J (ψ a)) (J c)).hom ≫ J c ◁ (twist (J (ψ a))).inv) =
      (θ (ψ a))⁻¹ * slideTrace k (fun b => J (ψ b)) htop (J c) ((β_ (J (ψ a)) (J c)).hom) := by
    intro c
    rw [hinv]
    simp
  cases d
  · simp only [cond_false, ← mul_left_comm (θ (ψ a)), ← Finset.mul_sum,
      sum_weight_mul_trace_slideLeft hv htop hcyc hJ (f := fun b => J (ψ b)) (hU ψ hW), hT]
    simp [Finset.mul_sum, mul_left_comm (θ (ψ a)), ht]
  · simp only [cond_true, ← mul_left_comm (θ (ψ a)), ← Finset.mul_sum,
      sum_weight_mul_trace_slideRight hv htop hcyc hJ (f := fun b => J (ψ b)) (hU ψ hW), hT]
    simp [Finset.mul_sum, mul_left_comm (θ (ψ a)), ht]

end HandleCalculus
