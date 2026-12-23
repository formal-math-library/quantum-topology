import Canon.Other.Proofs.Lemmas.QuantumInvariant.Modular.ClosedTrace

/-!
# The slide identity for weighted sums over colourings

At a positive crossing of two components `i` and `j` of a closed braid word the component `j` is
doubled, the copy labelled `i`, and one letter of the grid of the crossing is left out. Summed over
the colourings with the dimensions as weights, the word is the cable times the twist of `i`.

## Main results

* `Canon.BraidLine.sum_qdim_mul_closedTrace_slide`
-/

open CategoryTheory MonoidalCategory

namespace Canon.BraidLine

open SlicedTangle (swapAt revGrid)
open RibbonCategory (twist)

universe w v u w' w'' i

variable {β : Type w'} {κ : Type w''}

/-- The blocks of a slide: the component `none` doubled, the copy labelled like `some a`, and
lying first unless `d` holds. -/
def slideEnds (e : Option β → κ) (a : β) : Bool → Option β → List (TangleEnd κ)
  | false, none => [(e (some a), true), (e none, true)]
  | true, none => [(e none, true), (e (some a), true)]
  | _, some x => [(e (some x), true)]

/-- The letter that is left of the grid of the crossing. -/
def slideLetter (d : Bool) : ℕ × Bool := (bif d then 0 else 1, true)

theorem top_slideLetter (e : Option β → κ) (a : β) (d : Bool) :
    top (slideEnds e a d (some a) ++ slideEnds e a d none) [slideLetter d] =
      slideEnds e a d none ++ slideEnds e a d (some a) := by
  cases d <;> rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

private theorem comp_conj {P Q P' Q' : C} (p : P ≅ P') (q : Q ≅ Q') (n : P' ⊗ Q' ⟶ Q' ⊗ P') :
    ((p.hom ⊗ₘ q.hom) ≫ n ≫ (q.inv ⊗ₘ p.inv)) ≫ (q.hom ⊗ₘ p.hom) = (p.hom ⊗ₘ q.hom) ≫ n := by
  simp [tensorHom_comp_tensorHom]

variable [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C] (F : κ → C) (e : Option β → κ) (a : β)

/-- The objects of the blocks of a slide are the colours of the slide identity. -/
def slideEndsIso : ∀ (d : Bool) (x : Option β), blockObj (endObject F) (slideEnds e a d) x ≅
    withColour (fun x => F (e (some x)))
      (bif d then F (e none) ⊗ F (e (some a)) else F (e (some a)) ⊗ F (e none)) x
  | false, none => whiskerLeftIso (F (e (some a))) (ρ_ (F (e none)))
  | true, none => whiskerLeftIso (F (e none)) (ρ_ (F (e (some a))))
  | false, some x => ρ_ (F (e (some x)))
  | true, some x => ρ_ (F (e (some x)))

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [IsFiniteSemisimpleSpherical k C] {l r : List (Option β)}
  {v : List (ℕ × Bool)} (hv : ∀ y ∈ v, y.1 + 1 < (l ++ none :: some a :: r).length)
  (htop : top (l ++ none :: some a :: r) v = l ++ some a :: none :: r)

include hv in
/-- The cable whose copy lies first is the slide with the first crossing left out. -/
theorem closedTrace_slideEnds_false
    (h : top ((l ++ some a :: none :: r).flatMap (slideEnds e a false))
      (shift (l.flatMap (slideEnds e a false)).length [slideLetter false] ++
        blockWord (slideEnds e a false) (l ++ none :: some a :: r) v) =
      (l ++ some a :: none :: r).flatMap (slideEnds e a false)) :
    closedTrace k (endObject F) h =
      slideTrace k (fun x => F (e (some x))) htop (F (e (some a)) ⊗ F (e none))
        (skipFirst (F (e (some a))) (F (e none))) := by
  let φ := slideEndsIso F e a false
  let m := ((φ (some a)).hom ⊗ₘ (φ none).hom) ≫ skipFirst (F (e (some a))) (F (e none)) ≫
    ((φ none).inv ⊗ₘ (φ (some a)).inv)
  refine (closedTrace_cable F (slideEnds e a false) hv htop (m := m) (by simp [slideEnds,
    slideLetter]) (top_slideLetter e a false) ?_ h).trans
    (insertedTrace_of_iso φ hv htop ?_)
  rotate_left
  · exact comp_conj (φ (some a)) (φ none) _
  have key : ∀ A U : C, ((A ◁ ((α_ A U (𝟙_ C)).inv ≫ (β_ A U).hom ▷ 𝟙_ C ≫
      (α_ U A (𝟙_ C)).hom)) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (whiskerLeftIso A (whiskerLeftIso U (λ_ (A ⊗ 𝟙_ C)).symm ≪≫ (α_ U (𝟙_ C) _).symm) ≪≫
          (α_ A (U ⊗ 𝟙_ C) _).symm).hom =
      (whiskerLeftIso A (λ_ (A ⊗ U ⊗ 𝟙_ C)).symm ≪≫ (α_ A (𝟙_ C) _).symm).hom ≫
        (((ρ_ A).hom ⊗ₘ A ◁ (ρ_ U).hom) ≫ skipFirst A U ≫
          (A ◁ (ρ_ U).inv ⊗ₘ (ρ_ A).inv)) := by
    intro A U
    simp only [skipFirst, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, tensorHom_def]
    monoidal
  exact key _ _

include hv in
/-- The cable whose copy lies last is the slide with the last crossing left out. -/
theorem closedTrace_slideEnds_true
    (h : top ((l ++ some a :: none :: r).flatMap (slideEnds e a true))
      (shift (l.flatMap (slideEnds e a true)).length [slideLetter true] ++
        blockWord (slideEnds e a true) (l ++ none :: some a :: r) v) =
      (l ++ some a :: none :: r).flatMap (slideEnds e a true)) :
    closedTrace k (endObject F) h =
      slideTrace k (fun x => F (e (some x))) htop (F (e none) ⊗ F (e (some a)))
        (skipLast (F (e (some a))) (F (e none))) := by
  let φ := slideEndsIso F e a true
  let m := ((φ (some a)).hom ⊗ₘ (φ none).hom) ≫ skipLast (F (e (some a))) (F (e none)) ≫
    ((φ none).inv ⊗ₘ (φ (some a)).inv)
  refine (closedTrace_cable F (slideEnds e a true) hv htop (m := m) (by simp [slideEnds,
    slideLetter]) (top_slideLetter e a true) ?_ h).trans
    (insertedTrace_of_iso φ hv htop ?_)
  rotate_left
  · exact comp_conj (φ (some a)) (φ none) _
  have key : ∀ A U : C, (((α_ A U (A ⊗ 𝟙_ C)).inv ≫ (β_ A U).hom ▷ (A ⊗ 𝟙_ C) ≫
      (α_ U A (A ⊗ 𝟙_ C)).hom) ≫ 𝟙 _) ≫ 𝟙 _ ≫
        (whiskerLeftIso U (whiskerLeftIso A (λ_ (A ⊗ 𝟙_ C)).symm ≪≫ (α_ A (𝟙_ C) _).symm) ≪≫
          (α_ U (A ⊗ 𝟙_ C) _).symm).hom =
      (whiskerLeftIso A (λ_ (U ⊗ A ⊗ 𝟙_ C)).symm ≪≫ (α_ A (𝟙_ C) _).symm).hom ≫
        (((ρ_ A).hom ⊗ₘ U ◁ (ρ_ A).hom) ≫ skipLast A U ≫
          (U ◁ (ρ_ A).inv ⊗ₘ (ρ_ A).inv)) := by
    intro A U
    simp only [skipLast, Iso.trans_hom, Iso.symm_hom, whiskerLeftIso_hom, tensorHom_def]
    monoidal
  exact key _ _

variable {ι : Type i} [Fintype ι] [DecidableEq ι] {J : ι → C}

open StateSum

/-- **The slide identity over colourings, at the first letter of a word.** The colour of the
component slid over is weighted by its dimension, the others by any function `W`. -/
theorem sum_qdim_mul_closedTrace_slide [Fintype β] [Fintype κ] [DecidableEq β] [DecidableEq κ]
    (hJ : IsCompleteSimpleFamily k J) {θ : ι → k}
    (hθ : ∀ s, (twist (J s)).hom = θ s • 𝟙 (J s)) (W : (β → ι) → k) (e : Option β ≃ κ) (a : β)
    (d : Bool)
    {l r : List (Option β)} {v : List (ℕ × Bool)}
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
    ∑ ψ : κ → ι, qdim k (J (ψ (e none))) * W (fun b => ψ (e (some b))) *
        closedTrace k (fun x => J (ψ x)) h₁ =
      ∑ ψ : κ → ι, qdim k (J (ψ (e none))) * W (fun b => ψ (e (some b))) * θ (ψ (e (some a))) *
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
  have hprod : ∀ s, qdim k (J (E (s, ψ) (e none))) * W (fun b => E (s, ψ) (e (some b))) =
      W ψ * qdim k (J s) := by
    intro s
    simp [hE, mul_comm]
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
        else slideTrace k (fun b => J (ψ b)) htop (J (ψ a) ⊗ J s) (skipFirst (J (ψ a)) (J s))) := by
    intro s
    have hf : (fun x => J (E (s, ψ) (e (some x)))) = fun b => J (ψ b) :=
      funext fun x => by simp [hE]
    have hU : J (E (s, ψ) (e none)) = J s := by simp [hE]
    cases d
    · refine (closedTrace_slideEnds_false (fun x => J (E (s, ψ) x)) e a hv htop h₂).trans ?_
      have key : ∀ (f : β → C) (U : C), f = (fun b => J (ψ b)) → U = J s →
          slideTrace k f htop (f a ⊗ U) (skipFirst (f a) U) =
            slideTrace k (fun b => J (ψ b)) htop (J (ψ a) ⊗ J s)
              (skipFirst (J (ψ a)) (J s)) := by
        intro f U hf hU
        subst hf hU
        rfl
      exact key _ _ hf hU
    · refine (closedTrace_slideEnds_true (fun x => J (E (s, ψ) x)) e a hv htop h₂).trans ?_
      have key : ∀ (f : β → C) (U : C), f = (fun b => J (ψ b)) → U = J s →
          slideTrace k f htop (U ⊗ f a) (skipLast (f a) U) =
            slideTrace k (fun b => J (ψ b)) htop (J s ⊗ J (ψ a))
              (skipLast (J (ψ a)) (J s)) := by
        intro f U hf hU
        subst hf hU
        rfl
      exact key _ _ hf hU
  simp only [hprod]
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
      sum_qdim_mul_trace_slideLeft hv htop hcyc hJ (f := fun b => J (ψ b)), hT]
    simp [Finset.mul_sum, mul_left_comm (θ (ψ a)), ht]
  · simp only [cond_true, ← mul_left_comm (θ (ψ a)), ← Finset.mul_sum,
      sum_qdim_mul_trace_slideRight hv htop hcyc hJ (f := fun b => J (ψ b)), hT]
    simp [Finset.mul_sum, mul_left_comm (θ (ψ a)), ht]

end Canon.BraidLine
