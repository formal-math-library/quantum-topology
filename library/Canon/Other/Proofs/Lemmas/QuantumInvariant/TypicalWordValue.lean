import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.Trace
import Canon.Other.Proofs.Lemmas.QuantumInvariant.MeridianInsertion

/-!
# The value of a closed word with a typical first strand

The modified trace of the action of a word whose first strand is typical is the renormalised value
of its closure. Meridians inserted to the left of such a strand are brought behind it by a word
that the deletion of the meridians erases, so every closed word on typical strands with final sums
of parameters outside the integers has, with suitable further strands, a value that is not zero.

## Main definitions

* `Canon.SlicedTangle.padTail`: further strands of one colour after the first.

## Main results

* `Canon.UnrolledWeightModule.isLevelValue_closeUp_of_wordActs`
* `Canon.UnrolledWeightModule.exists_closeUp_value_ne_zero`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon

namespace SlicedTangle

open BraidWord

universe v u

/-- `k` further strands of one colour before those given. -/
def padTail {α : Type*} (x : α) {n : ℕ} : ∀ k, (Fin n → α) → Fin (n + k) → α
  | 0, c => c
  | k + 1, c => Fin.cons x (padTail x k c)

theorem comp_padColours {α β : Type*} (g : α → β) (x : α) {n : ℕ} (c : Fin (n + 1) → α) :
    ∀ k, g ∘ padColours x k c = padColours (g x) k (g ∘ c)
  | 0 => rfl
  | k + 1 => by
    show g ∘ Fin.cons x (padColours x k c) = Fin.cons (g x) (padColours (g x) k (g ∘ c))
    rw [Fin.comp_cons, comp_padColours g x c k]

theorem comp_padTail {α β : Type*} (g : α → β) (x : α) {n : ℕ} (c : Fin n → α) :
    ∀ k, g ∘ padTail x k c = padTail (g x) k (g ∘ c)
  | 0 => rfl
  | k + 1 => by
    show g ∘ Fin.cons x (padTail x k c) = Fin.cons (g x) (padTail (g x) k (g ∘ c))
    rw [Fin.comp_cons, comp_padTail g x c k]

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [RibbonCategory C]

/-- The first original strand passes in front of the further ones and back. -/
theorem exists_rotation (x a : C) {n : ℕ} (c : Fin n → C) : ∀ k : ℕ,
    ∃ (u u' : BraidWord (n + k + 1))
      (g : lineObj (padColours x k (Fin.cons a c)) ⟶
        lineObj (Fin.cons a (padTail x k c) : Fin (n + k + 1) → C))
      (g' : lineObj (Fin.cons a (padTail x k c) : Fin (n + k + 1) → C) ⟶
        lineObj (padColours x k (Fin.cons a c))),
      WordActs (padColours x k (Fin.cons a c)) (Fin.cons a (padTail x k c)) u g ∧
      WordActs (Fin.cons a (padTail x k c)) (padColours x k (Fin.cons a c)) u' g' ∧
      g ≫ g' = 𝟙 _ ∧
      (∀ {α : Type} (y b : α) (d : Fin n → α),
        topColours (padColours y k (Fin.cons b d)) u = Fin.cons b (padTail y k d) ∧
          topColours (Fin.cons b (padTail y k d)) u' = padColours y k (Fin.cons b d)) ∧
      topColours (padColours x k (Fin.cons a c)) u = Fin.cons a (padTail x k c) ∧
      topColours (Fin.cons a (padTail x k c)) u' = padColours x k (Fin.cons a c) ∧
      ∀ (s₀ : ℕ) (s : Fin n → ℕ), blockLetters u (padColours 0 k (Fin.cons s₀ s)) = [] ∧
        blockLetters u' (Fin.cons s₀ (padTail 0 k s)) = []
  | 0 => ⟨[], [], 𝟙 _, 𝟙 _, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, Category.comp_id _,
      fun _ _ _ => ⟨rfl, rfl⟩, rfl, rfl, fun _ _ => ⟨rfl, rfl⟩⟩
  | k + 1 => by
    obtain ⟨u, u', g, g', hu, hu', hgg, htop, htc, htc', hb⟩ := exists_rotation x a c k
    let P := padTail x k c
    have h₁ := wordActs_crossing x a P true
    have h₂ := wordActs_crossing a x P false
    refine ⟨(BraidWord.shiftUp u ++ [firstLetter (n + k) true] : BraidWord (n + k + 1 + 1)),
      (firstLetter (n + k) false :: BraidWord.shiftUp u' : BraidWord (n + k + 1 + 1)),
      x ◁ g ≫ _, _ ≫ x ◁ g', WordActs.comp ?_ (hu.shiftUp x) h₁,
      WordActs.comp (u := [firstLetter (n + k) false]) (coloursAbove_cons_zero a x P) h₂
        (hu'.shiftUp x), ?_, fun y b d => ⟨?_, ?_⟩, ?_, ?_, fun s₀ s => ⟨?_, ?_⟩⟩
    · rw [topColours_shiftUp, htc]
    · have hβ : ∀ {W : C} (h : x ⊗ (a ⊗ lineObj P) ⟶ W), ((α_ x a (lineObj P)).inv ≫
          overUnder x a true ▷ lineObj P ≫ (α_ a x (lineObj P)).hom) ≫
            (((α_ a x (lineObj P)).inv ≫ overUnder a x false ▷ lineObj P ≫
              (α_ x a (lineObj P)).hom) ≫ h) = h := fun h => by simp [overUnder]
      calc (x ◁ g ≫ _) ≫ (_ ≫ x ◁ g') = x ◁ (g ≫ g') := by
            rw [whiskerLeft_comp]
            exact (Category.assoc _ _ _).trans (congrArg (x ◁ g ≫ ·) (hβ _))
        _ = 𝟙 _ := by rw [hgg]; exact whiskerLeft_id x _
    · show topColours (Fin.cons y (padColours y k (Fin.cons b d))) _ = _
      rw [topColours_append', topColours_shiftUp, (htop y b d).1]
      exact coloursAbove_cons_zero y b (padTail y k d)
    · show topColours (coloursAbove (Fin.cons b (Fin.cons y (padTail y k d)) :
        Fin (n + k + 2) → _) 0) _ = Fin.cons y (padColours y k (Fin.cons b d))
      rw [coloursAbove_cons_zero, topColours_shiftUp, (htop y b d).2]
    · show topColours (Fin.cons x (padColours x k (Fin.cons a c))) _ = _
      rw [topColours_append', topColours_shiftUp, htc]
      exact coloursAbove_cons_zero x a P
    · show topColours (coloursAbove (Fin.cons a (Fin.cons x P) : Fin (n + k + 2) → _) 0) _ =
        Fin.cons x (padColours x k (Fin.cons a c))
      rw [coloursAbove_cons_zero, topColours_shiftUp, htc']
    · show blockLetters _ (Fin.cons 0 (padColours 0 k (Fin.cons s₀ s))) = []
      rw [blockLetters_append_topColours, blockLetters_shiftUp, (hb s₀ s).1, topColours_shiftUp,
        (htop 0 s₀ s).1, blockLetters_cons, blockGrid_eq_nil _ _ (Or.inl rfl)]
      rfl
    · show blockLetters _ (Fin.cons s₀ (Fin.cons 0 (padTail 0 k s))) = []
      have e : ((Fin.cons s₀ (Fin.cons 0 (padTail 0 k s)) : Fin (n + k + 2) → ℕ) ∘
          Equiv.swap (BraidGroup.left (0 : Fin (n + k + 1)))
            (BraidGroup.right (0 : Fin (n + k + 1)))) = Fin.cons 0 (Fin.cons s₀ (padTail 0 k s)) :=
        coloursAbove_cons_zero s₀ 0 _
      rw [firstLetter, blockLetters_cons, blockGrid_eq_nil _ _ (Or.inr rfl), e,
        blockLetters_shiftUp, (hb s₀ s).2]
      rfl

end SlicedTangle

namespace UnrolledWeightModule

open SlicedTangle BraidWord UnrolledQuantumGroup ModifiedTraceConstruction RenormalizedInvariant

variable {r : ℕ} [r.AtLeastTwo]

/-- The trace of closing up a factor on the right. -/
theorem trace_rightPartialTrace {X R : UnrolledWeightModule r} (f : X ⊗ R ⟶ X ⊗ R) :
    LinearMap.trace ℂ X.obj (linearMap (rightPartialTrace R f)) =
      LinearMap.trace ℂ (X.obj ⊗[ℂ] R.obj)
        ((linearMap f : X.obj ⊗[ℂ] R.obj →ₗ[ℂ] X.obj ⊗[ℂ] R.obj) ∘ₗ
          TensorProduct.map LinearMap.id (pivotMap R)) := by
  let b := Module.Basis.ofVectorSpace ℂ R.obj
  let F : X.obj ⊗[ℂ] R.obj →ₗ[ℂ] X.obj ⊗[ℂ] R.obj := linearMap f
  let S := fun j => (TensorProduct.rid ℂ X.obj).toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id (b.coord j ∘ₗ pivotMap R) ∘ₗ F ∘ₗ
      (TensorProduct.mk ℂ X.obj R.obj).flip (b j)
  have h : linearMap (rightPartialTrace R f) = ∑ j, S j := by
    refine LinearMap.ext fun x => ?_
    rw [LinearMap.sum_apply]
    refine Eq.trans ?_ (closure_apply (V := X.obj) (W := R.obj) F
      (R.obj.action (Kinv ^ (r - 1))) (linearMap (pivotalEvaluation R))
      (pivotalEvaluation_tmul R) x b b.coord)
    exact congrArg (fun u => TensorProduct.rid ℂ X.obj (LinearMap.lTensor X.obj
      (linearMap (pivotalEvaluation R)) (TensorProduct.assoc ℂ X.obj R.obj (Module.Dual ℂ R.obj)
        (LinearMap.rTensor (Module.Dual ℂ R.obj) F
          ((TensorProduct.assoc ℂ X.obj R.obj (Module.Dual ℂ R.obj)).symm (x ⊗ₜ[ℂ] u))))))
      (coevaluation_eq_sum b)
  rw [h, map_sum]
  refine (Finset.sum_congr rfl fun j _ =>
    trace_rid_comp F (b j) (b.coord j ∘ₗ pivotMap R)).trans ?_
  rw [← map_sum]
  refine congrArg _ (TensorProduct.ext' fun u y => ?_)
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearMap.smulRight_apply]
  rw [← map_sum, ← TensorProduct.tmul_sum]
  exact congrArg (fun z => F (u ⊗ₜ[ℂ] z)) (b.sum_repr (pivotMap R y))

/-- **The modified trace of a word with a typical first strand is the value of its closure.** -/
theorem isLevelValue_closeUp_of_wordActs {κ : Type} (V : κ → UnrolledWeightModule r) {n : ℕ}
    (d : Fin (n + 1) → κ) {α : ℂ} (hα : α ∈ typicalParameters r)
    (hd : V (d 0) = highestWeightModule r α) {w : BraidWord (n + 1)} (hw : topColours d w = d)
    (hw' : topColours (V ∘ d) w = V ∘ d) {F : lineObj (V ∘ d) ⟶ lineObj (V ∘ d)}
    (hF : WordActs (V ∘ d) (V ∘ d) w F)
    (hk : rightIdealGeneratedBy (idealGenerator r) (lineObj (V ∘ d))) :
    IsLevelValue (typicalTrace r)
      (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ d) w hw').closeUp
      (typicalTrace r _ hk F) := by
  have hI : IsObjectIdeal (rightIdealGeneratedBy (idealGenerator r)) :=
    isObjectIdeal_rightIdealGeneratedBy _
  have ht := isModifiedTrace_typicalTrace (r := r)
  have hV : rightIdealGeneratedBy (idealGenerator r) (V (d 0)) :=
    hd ▸ generated_highestWeightModule hα
  have hs : HasScalarEnd_o ℂ (V (d 0)) := hd ▸ hasScalarEnd_highestWeightModule α
  have hr : LinearMap.trace ℂ (V (d 0)).obj LinearMap.id = (r : ℂ) := by
    rw [LinearMap.trace_id, hd]
    show ((Module.finrank ℂ (Fin r → ℂ) : ℕ) : ℂ) = r
    simp
  let R := lineObj (V ∘ Fin.tail d)
  let e₀ : V (d 0) ⟶ V (d 0) :=
    cutEndomorphism (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ d) w hw')
  let e₁ : V (d 0) ⟶ V (d 0) := rightPartialTrace R F
  have key : e₀ = e₁ := by
    obtain ⟨z, hz⟩ := hs.bijective_smul_id.2 e₀
    obtain ⟨z', hz'⟩ := hs.bijective_smul_id.2 e₁
    have e : LinearMap.trace ℂ (V (d 0)).obj (linearMap e₀) =
        LinearMap.trace ℂ (V (d 0)).obj (linearMap e₁) := by
      refine Eq.trans ?_ (trace_rightPartialTrace (X := V (d 0)) (R := R) F).symm
      refine (trace_cutEndomorphism V d w hw hw').trans ?_
      obtain ⟨p, rfl⟩ := hF
      refine congrArg _ (congrArg₂ (· ∘ₗ ·) (linearMap_evalPath_wordSlices V w d
        (congrArg upEnds (congrArg (V ∘ ·) hw)) p).symm ?_)
      exact congrArg (TensorProduct.map LinearMap.id) (lineMap_pivotMap V (Fin.tail d))
    rw [← hz, ← hz'] at e
    change LinearMap.trace ℂ (V (d 0)).obj (z • LinearMap.id) =
      LinearMap.trace ℂ (V (d 0)).obj (z' • LinearMap.id) at e
    rw [map_smul, map_smul, hr, smul_eq_mul, smul_eq_mul] at e
    rw [← hz, ← hz', mul_right_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r)) e]
  have h := isLevelValue_closeUp hI ht hV
    (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ d) w hw')
  have e : typicalTrace r _ hk F = typicalTrace r _ hV e₀ :=
    (ht.right_partial (U := V (d 0)) (W := R) hV hk F).trans (congrArg _ key.symm)
  exact (Eq.subst (motive := fun y => IsLevelValue _ _ y) e.symm h :)

/-- The value of the closure of a word with a typical first strand as the weighted trace of the
word. -/
theorem isLevelValue_closeUp_closedTrace {κ : Type} (V : κ → UnrolledWeightModule r) {n : ℕ}
    (d : Fin (n + 1) → κ) {α : ℂ} (hα : α ∈ typicalParameters r)
    (hd : V (d 0) = highestWeightModule r α) {w : BraidWord (n + 1)} (hw : topColours d w = d)
    (hw' : topColours (V ∘ d) w = V ∘ d) :
    IsLevelValue (typicalTrace r)
      (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ d) w hw').closeUp
      (modifiedDim r α / r * closedTrace V w d hw) := by
  have hI : IsObjectIdeal (rightIdealGeneratedBy (idealGenerator r)) :=
    isObjectIdeal_rightIdealGeneratedBy _
  have hV : rightIdealGeneratedBy (idealGenerator r) (V (d 0)) :=
    hd ▸ generated_highestWeightModule hα
  have hs : HasScalarEnd_o ℂ (V (d 0)) := hd ▸ hasScalarEnd_highestWeightModule α
  have h := isLevelValue_closeUp hI (isModifiedTrace_typicalTrace (r := r)) hV
    (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ d) w hw')
  let e₀ : V (d 0) ⟶ V (d 0) :=
    cutEndomorphism (cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ d) w hw')
  obtain ⟨z, hz⟩ := hs.bijective_smul_id.2 e₀
  have hid : typicalTrace r _ hV (𝟙 _) = modifiedDim r α :=
    typicalTrace_of_iso hα (eqToIso hd) hV
  have htr : z * r = closedTrace V w d hw := by
    refine Eq.trans ?_ (trace_cutEndomorphism V d w hw hw')
    show z * r = LinearMap.trace ℂ (V (d 0)).obj (linearMap e₀)
    rw [← hz]
    show z * r = LinearMap.trace ℂ (V (d 0)).obj (z • LinearMap.id)
    rw [map_smul, LinearMap.trace_id, smul_eq_mul, hd]
    show z * r = z * ((Module.finrank ℂ (Fin r → ℂ) : ℕ) : ℂ)
    simp
  have he : typicalTrace r _ hV e₀ = modifiedDim r α / r * closedTrace V w d hw := by
    rw [← hz, map_smul, hid, smul_eq_mul, ← htr]
    have hr : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne r)
    field_simp
  exact (Eq.subst (motive := fun y => IsLevelValue _ _ y) he h :)

/-- **With suitable further strands, the value of a closed word on typical strands is not
zero.** The further strands lie after the first one and their deletion gives back the word. -/
theorem exists_closeUp_value_ne_zero {κ : Type} (V : κ → UnrolledWeightModule r) {x : κ}
    (hx : V x = doublet r) {n : ℕ} (f : Fin (n + 1) → κ) (a : Fin (n + 1) → ℂ)
    (hf : V ∘ f = highestWeightModule r ∘ a) (ha : ∀ i, ∀ z : ℤ, ∑ j ∈ Finset.Ici i, a j ≠ z)
    (ha₀ : a 0 ∈ typicalParameters r) {w : BraidWord (n + 1)} (hw : topColours f w = f) :
    ∃ (k : ℕ) (v : BraidWord (n + k + 1))
      (hv : topColours (V ∘ (Fin.cons (f 0) (padTail x k (Fin.tail f)) : Fin (n + k + 1) → κ)) v =
        V ∘ (Fin.cons (f 0) (padTail x k (Fin.tail f)) : Fin (n + k + 1) → κ)) (y : ℂ),
      y ≠ 0 ∧
      IsLevelValue (typicalTrace r) (cutClosure (Coupon := CouponColour (UnrolledWeightModule r))
        (V ∘ (Fin.cons (f 0) (padTail x k (Fin.tail f)) : Fin (n + k + 1) → κ)) v hv).closeUp y ∧
      (∀ {α : Type} (u : α) (d : Fin (n + 1) → α), topColours d w = d →
        topColours (Fin.cons (d 0) (padTail u k (Fin.tail d))) v =
          Fin.cons (d 0) (padTail u k (Fin.tail d))) ∧
      ∀ s : Fin (n + 1) → ℕ, topColours s w = s →
        blockLetters v (Fin.cons (s 0) (padTail 0 k (Fin.tail s))) = blockLetters w s := by
  obtain ⟨f₀, f', rfl⟩ : ∃ f₀, ∃ f' : Fin n → κ, f = Fin.cons f₀ f' :=
    ⟨_, _, (Fin.cons_self_tail f).symm⟩
  have hwV : topColours (Fin.cons (V f₀) (V ∘ f') : Fin (n + 1) → UnrolledWeightModule r) w =
      Fin.cons (V f₀) (V ∘ f') := by
    rw [← Fin.comp_cons, topColours_comp, hw]
  obtain ⟨g₀, hg₀⟩ : ∃ g, WordActs (Fin.cons (V f₀) (V ∘ f') : Fin (n + 1) → _)
      (Fin.cons (V f₀) (V ∘ f')) w g := by
    have h := isPath_wordSlices (Coupon := CouponColour (UnrolledWeightModule r))
      (Fin.cons (V f₀) (V ∘ f') : Fin (n + 1) → UnrolledWeightModule r) w
    rw [hwV] at h
    exact ⟨_, h, rfl⟩
  have hins := @exists_insertion_ne_zero r _ n a ha w
  rw [← hf, ← hx, Fin.comp_cons] at hins
  obtain ⟨k, v, F, hk, hF, htop, hblock, hne⟩ := hins hg₀
  obtain ⟨u, u', g, g', hu, hu', hgg, hutop, huC, huC', hub⟩ :=
    exists_rotation (V x) (V f₀) (V ∘ f') k
  have hvC : topColours (padColours (V x) k (Fin.cons (V f₀) (V ∘ f'))) v =
      padColours (V x) k (Fin.cons (V f₀) (V ∘ f')) := by
    have h := htop x (Fin.cons f₀ f')
    rw [hw] at h
    have h' := congrArg (V ∘ ·) h
    simp only [← topColours_comp, comp_padColours, Fin.comp_cons] at h'
    exact h'
  have htop' : ∀ {α : Type} (u₀ : α) (d : Fin (n + 1) → α), topColours d w = d →
      topColours (Fin.cons (d 0) (padTail u₀ k (Fin.tail d)))
        (u' ++ (v ++ u : BraidWord (n + k + 1)) : BraidWord (n + k + 1)) =
          Fin.cons (d 0) (padTail u₀ k (Fin.tail d)) := fun u₀ d hd => by
    rw [topColours_append', (hutop u₀ (d 0) (Fin.tail d)).2, Fin.cons_self_tail, topColours_append',
      htop u₀ d, hd]
    exact ((congrArg (fun e => topColours (padColours u₀ k e) u)
      (Fin.cons_self_tail d).symm).trans (hutop u₀ (d 0) (Fin.tail d)).1)
  have hd := htop' x (Fin.cons f₀ f') hw
  simp only [Fin.cons_zero, Fin.tail_cons] at hd ⊢
  have hv : topColours (V ∘ (Fin.cons f₀ (padTail x k f') : Fin (n + k + 1) → κ))
      (u' ++ (v ++ u : BraidWord (n + k + 1)) : BraidWord (n + k + 1)) =
        V ∘ (Fin.cons f₀ (padTail x k f') : Fin (n + k + 1) → κ) := by
    rw [topColours_comp, hd]
  have hcols : V ∘ (Fin.cons f₀ (padTail x k f') : Fin (n + k + 1) → κ) =
      Fin.cons (V f₀) (padTail (V x) k (V ∘ f')) := by
    rw [Fin.comp_cons, comp_padTail]
  have hG := WordActs.comp huC' hu' (WordActs.comp hvC hF hu)
  have hI : IsObjectIdeal (rightIdealGeneratedBy (idealGenerator r)) :=
    isObjectIdeal_rightIdealGeneratedBy _
  have hV₀ : V f₀ = highestWeightModule r (a 0) := by simpa using congrFun hf 0
  have hk' : rightIdealGeneratedBy (idealGenerator r)
      (lineObj (Fin.cons (V f₀) (padTail (V x) k (V ∘ f')) : Fin (n + k + 1) → _)) :=
    hI.tensor_right _ (hV₀ ▸ generated_highestWeightModule ha₀)
  have htr : typicalTrace r _ hk' (g' ≫ F ≫ g) = typicalTrace r _ hk F := by
    rw [(isModifiedTrace_typicalTrace (r := r)).cyclic hk' hk g' (F ≫ g), Category.assoc, hgg,
      Category.comp_id]
  refine ⟨k, _, hv, _, hne, ?_, htop', fun s hs => ?_⟩
  · have gen : ∀ (e : Fin (n + k + 1) → UnrolledWeightModule r)
        (he : V ∘ (Fin.cons f₀ (padTail x k f') : Fin (n + k + 1) → κ) = e)
        (G : lineObj e ⟶ lineObj e) (he' : rightIdealGeneratedBy (idealGenerator r) (lineObj e)),
        WordActs e e (u' ++ (v ++ u : BraidWord (n + k + 1)) : BraidWord (n + k + 1)) G →
        IsLevelValue (typicalTrace r) (cutClosure (Coupon := CouponColour (UnrolledWeightModule r))
          (V ∘ (Fin.cons f₀ (padTail x k f') : Fin (n + k + 1) → κ)) _ hv).closeUp
          (typicalTrace r _ he' G) := by
      rintro _ rfl G he' hG'
      exact isLevelValue_closeUp_of_wordActs V _ ha₀ hV₀ hd hv hG' he'
    exact htr ▸ gen _ hcols _ hk' hG
  · rw [blockLetters_append_topColours, (hub (s 0) (Fin.tail s)).2, (hutop 0 (s 0) (Fin.tail s)).2,
      Fin.cons_self_tail, blockLetters_append_topColours, hblock, htop 0 s, hs, List.nil_append]
    have h := (hub (s 0) (Fin.tail s)).1
    rw [Fin.cons_self_tail] at h
    rw [h, List.append_nil]

end UnrolledWeightModule

end Canon

end
