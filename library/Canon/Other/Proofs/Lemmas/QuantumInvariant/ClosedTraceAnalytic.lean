import Canon.Other.Proofs.Lemmas.QuantumGroup.Unrolled.AnalyticColour
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourAdditivity

/-!
# The weighted trace of a closed word is analytic in the colours

For analytic families of weight modules as colours the action of a braid word is analytic, and so
is the weighted trace of a closed word.

## Main results

* `Canon.UnrolledWeightModule.isAnalyticFamily_wordMap`
* `Canon.UnrolledWeightModule.analyticAt_closedTrace`
* `Canon.UnrolledWeightModule.analyticAt_closedTrace_highestWeight`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord

variable {r : ℕ} [r.AtLeastTwo] {κ : Type} {U : κ → UnrolledWeightModule r}
  {V : ℂ → κ → UnrolledWeightModule r} (e : ∀ s k, (U k).obj ≃ₗ[ℂ] (V s k).obj) {z : ℂ}

/-- A map between lines of the colours of the parameter `s`, read between fixed lines. -/
def pullLine (s : ℂ) {m : ℕ} (c d : Fin m → κ)
    (T : EndsVec (upEnds (V s ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V s ∘ d))) :
    EndsVec (upEnds (U ∘ c)) →ₗ[ℂ] EndsVec (upEnds (U ∘ d)) :=
  lineMap (fun k => (e s k).symm.toLinearMap) d ∘ₗ T ∘ₗ
    lineMap (fun k => (e s k).toLinearMap) c

/-- The identification of lines has an inverse. -/
theorem lineMap_toLinearMap_comp_symm (s : ℂ) {m : ℕ} (c : Fin m → κ) :
    lineMap (fun k => (e s k).toLinearMap) c ∘ₗ lineMap (fun k => (e s k).symm.toLinearMap) c =
      LinearMap.id := by
  rw [lineMap_comp]
  simp only [LinearEquiv.comp_symm]
  exact lineMap_id c

/-- The identification of lines is the inverse of its inverse. -/
theorem lineMap_symm_comp_toLinearMap (s : ℂ) {m : ℕ} (c : Fin m → κ) :
    lineMap (fun k => (e s k).symm.toLinearMap) c ∘ₗ lineMap (fun k => (e s k).toLinearMap) c =
      LinearMap.id := by
  rw [lineMap_comp]
  simp only [LinearEquiv.symm_comp]
  exact lineMap_id c

/-- Pulling back commutes with composition. -/
theorem pullLine_comp (s : ℂ) {m : ℕ} (c d g : Fin m → κ)
    (S : EndsVec (upEnds (V s ∘ d)) →ₗ[ℂ] EndsVec (upEnds (V s ∘ g)))
    (T : EndsVec (upEnds (V s ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V s ∘ d))) :
    pullLine e s c g (S ∘ₗ T) = pullLine e s d g S ∘ₗ pullLine e s c d T := by
  refine LinearMap.ext fun x => ?_
  simp only [pullLine, LinearMap.comp_apply]
  exact congrArg (fun v => lineMap _ g (S v))
    (LinearMap.congr_fun (lineMap_toLinearMap_comp_symm e s d) _).symm

/-- Pulling back the identity gives the identity. -/
theorem pullLine_id (s : ℂ) {m : ℕ} (c : Fin m → κ) :
    pullLine e s c c LinearMap.id = LinearMap.id := by
  rw [pullLine, LinearMap.id_comp, lineMap_symm_comp_toLinearMap]

/-- An operator on each label, analytic in the parameter, acts analytically on lines. -/
theorem isAnalyticFamily_lineMap [∀ k, FiniteDimensional ℂ (U k).obj]
    {T : ∀ s k, (V s k).obj →ₗ[ℂ] (V s k).obj}
    (hT : ∀ k, IsAnalyticFamily z fun s =>
      (e s k).symm.toLinearMap ∘ₗ T s k ∘ₗ (e s k).toLinearMap) :
    ∀ {m : ℕ} (c : Fin m → κ), IsAnalyticFamily z fun s => pullLine e s c c (lineMap (T s) c)
  | 0, _ => (isAnalyticFamily_const z LinearMap.id).congr fun _ => rfl
  | m + 1, c => fun x ψ => by
    induction x using endsVec_cons_induction generalizing ψ with
    | h0 => exact analyticAt_apply_zero _ ψ
    | hadd x y hx hy => exact analyticAt_apply_add (hx ψ) (hy ψ)
    | hcons v x =>
      exact analyticAt_apply_tmul (fun φ => hT (c 0) v φ)
        (fun φ => isAnalyticFamily_lineMap hT (Fin.tail c) x φ) ψ

variable {e}
  (he : ∀ k, IsAnalyticColour z (fun s => V s k) fun s => e s k)

include he in
/-- The pivot on the uncut strands is analytic. -/
theorem isAnalyticFamily_cutWeight {n : ℕ} (c : Fin (n + 1) → κ) :
    IsAnalyticFamily z fun s => pullLine e s c c (cutWeight (V s) c) := fun x ψ => by
  have : ∀ k, FiniteDimensional ℂ (U k).obj := fun k => (he k).finiteDimensional
  induction x using endsVec_cons_induction generalizing ψ with
  | h0 => exact analyticAt_apply_zero _ ψ
  | hadd x y hx hy => exact analyticAt_apply_add (hx ψ) (hy ψ)
  | hcons v x =>
    have hv : ∀ s, (e s (c 0)).symm (e s (c 0) v) = v := fun s => LinearEquiv.symm_apply_apply _ _
    exact analyticAt_apply_tmul (A := (U (c 0)).obj)
      (fun φ => analyticAt_const.congr (Filter.Eventually.of_forall fun s =>
        (congrArg φ (hv s)).symm))
      (fun φ => isAnalyticFamily_lineMap e (T := fun s k => pivotMap (V s k))
        (fun k => (he k).action_Kinv_pow (r - 1)) (Fin.tail c) x φ) ψ

include he in
/-- A positive crossing is analytic. -/
theorem isAnalyticFamily_positive :
    ∀ {n : ℕ} (c : Fin (n + 1) → κ) (p : Fin n) (d : Fin (n + 1) → κ)
      (_ : coloursAbove c p = d)
      (hs : ∀ s, (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (V s ∘ c) (p, true)).src = upEnds (V s ∘ c))
      (ht : ∀ s, (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (V s ∘ c) (p, true)).tgt = upEnds (V s ∘ d)),
      IsAnalyticFamily z fun s =>
        pullLine e s c d (linearMap (sliceMap id couponMap _ (hs s) (ht s)))
  | 0, _, p, _, _, _, _ => p.elim0
  | n + 1, c, p, d, hd, hs, ht => fun x ψ => by
    have : ∀ k, FiniteDimensional ℂ (U k).obj := fun k => (he k).finiteDimensional
    induction p using Fin.cases with
    | zero =>
      obtain rfl : d = Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))) := by
        subst hd
        exact BraidWord.coloursAbove_zero c
      induction x using endsVec_cons_induction generalizing ψ with
      | h0 => exact analyticAt_apply_zero _ ψ
      | hadd x y hx hy => exact analyticAt_apply_add (hx ψ) (hy ψ)
      | hcons v x =>
        -- the crossing on the vectors with `v` in front
        let T : ℂ → EndsVec (upEnds (U ∘ Fin.tail c)) →ₗ[ℂ]
            EndsVec (upEnds (U ∘ Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))))) :=
          fun s => pullLine e s c _ (linearMap (sliceMap id couponMap _ (hs s) (ht s))) ∘ₗ
            consVec (a := (U (c 0), true)) v
        show AnalyticAt ℂ (fun s => ψ (T s x)) z
        induction x using endsVec_cons_induction generalizing ψ with
        | h0 => exact analyticAt_apply_zero T ψ
        | hadd x y hx hy => exact analyticAt_apply_add (hx ψ) (hy ψ)
        | hcons w u =>
          let R : ℂ → (U (c 0)).obj ⊗[ℂ] (U (c 1)).obj →ₗ[ℂ] (U (c 1)).obj ⊗[ℂ] (U (c 0)).obj :=
            fun s => TensorProduct.map (e s (c 1)).symm.toLinearMap (e s (c 0)).symm.toLinearMap ∘ₗ
              rMatrixBraiding (V s (c 0)).obj (V s (c 1)).obj ∘ₗ
                TensorProduct.map (e s (c 0)).toLinearMap (e s (c 1)).toLinearMap
          have hR : IsAnalyticFamily z R := (he (c 0)).rMatrixBraiding (he (c 1))
          let b := (Module.finBasis ℂ (U (c 1)).obj).tensorProduct (Module.finBasis ℂ (U (c 0)).obj)
          let vec : Fin (Module.finrank ℂ (U (c 1)).obj) × Fin (Module.finrank ℂ (U (c 0)).obj) →
              EndsVec
              (upEnds (U ∘ Fin.cons (c 1) (Fin.cons (c 0) (Fin.tail (Fin.tail c))))) := fun i =>
            consVec (a := (U (c 1), true)) (Module.finBasis ℂ (U (c 1)).obj i.1)
              (consVec (a := (U (c 0), true)) (Module.finBasis ℂ (U (c 0)).obj i.2) u)
          have hval : ∀ s, pullLine e s c _ (linearMap (sliceMap id couponMap _ (hs s) (ht s)))
              (consVec (a := (U (c 0), true)) v (consVec (a := (U (c 1), true)) w u)) =
              ∑ i, b.coord i (R s (v ⊗ₜ w)) • vec i := fun s => by
            have hβ : rMatrixBraiding (V s (c 0)).obj (V s (c 1)).obj
                (e s (c 0) v ⊗ₜ[ℂ] e s (c 1) w) = ∑ i, b.coord i (R s (v ⊗ₜ w)) •
                  (e s (c 1) (Module.finBasis ℂ (U (c 1)).obj i.1) ⊗ₜ[ℂ]
                    e s (c 0) (Module.finBasis ℂ (U (c 0)).obj i.2)) := by
              refine Eq.trans ?_ ((congrArg (TensorProduct.map (e s (c 1)).toLinearMap
                (e s (c 0)).toLinearMap) (b.sum_repr (R s (v ⊗ₜ w))).symm).trans ?_)
              · simp only [R, LinearMap.comp_apply, TensorProduct.map_map, LinearEquiv.comp_symm,
                  TensorProduct.map_id, LinearMap.id_apply]
                exact congrArg _ (TensorProduct.map_tmul _ _ v w).symm
              · simp only [map_sum, map_smul, b, Module.Basis.coord_apply]
                exact Finset.sum_congr rfl fun i _ => congrArg (_ • ·)
                  ((congrArg _ (Module.Basis.tensorProduct_apply _ _ i.1 i.2)).trans
                    (TensorProduct.map_tmul _ _ _ _))
            have es : letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (V s ∘ c) (0, true) = ⟨[], .crossing (V s (c 0), true) (V s (c 1), true) true,
                  upEnds (V s ∘ Fin.tail (Fin.tail c))⟩ := rfl
            refine (congrArg (lineMap (fun k => (e s k).symm.toLinearMap) _)
              ((congrArg (fun k => linearMap k (lineMap (fun k => (e s k).toLinearMap) c
                (consVec (a := (U (c 0), true)) v (consVec (a := (U (c 1), true)) w u))))
                (sliceMap_of_eq id couponMap es (hs s) (ht s))).trans
                (sliceMap_zero couponMap (V s (c 0)) (V s (c 1)) _ rfl rfl _ _ _ _ _ hβ
                  (lineMap (fun k => (e s k).toLinearMap) (Fin.tail (Fin.tail c)) u)))).trans ?_
            refine (map_sum (lineMap (fun k => (e s k).symm.toLinearMap) _) _ _).trans
              (Finset.sum_congr rfl fun i _ => ?_)
            refine (map_smul (lineMap (fun k => (e s k).symm.toLinearMap) _) _ _).trans
              (congrArg (_ • ·) ?_)
            exact congrArg₂ (fun a b => consVec (a := (U (c 1), true)) a b)
              ((e s (c 1)).symm_apply_apply _) (congrArg₂
                (fun a b => consVec (a := (U (c 0), true)) a b)
                ((e s (c 0)).symm_apply_apply _)
                (LinearMap.congr_fun (lineMap_symm_comp_toLinearMap e s _) u))
          show AnalyticAt ℂ (fun s => ψ (pullLine e s c _ (linearMap
            (sliceMap id couponMap _ (hs s) (ht s)))
            (consVec (a := (U (c 0), true)) v (consVec (a := (U (c 1), true)) w u)))) z
          simp only [hval, map_sum, map_smul, smul_eq_mul]
          exact Finset.univ.analyticAt_fun_sum fun i _ =>
            (hR (v ⊗ₜ w) (b.coord i)).mul analyticAt_const
    | succ i =>
      obtain rfl : d = Fin.cons (c 0) (BraidWord.coloursAbove (Fin.tail c) i) := by
        subst hd
        exact BraidWord.coloursAbove_succ c i
      induction x using endsVec_cons_induction generalizing ψ with
      | h0 => exact analyticAt_apply_zero _ ψ
      | hadd x y hx hy => exact analyticAt_apply_add (hx ψ) (hy ψ)
      | hcons v x =>
        have ih := isAnalyticFamily_positive (Fin.tail c) i _ rfl
          (fun s => src_letterSlice (V s ∘ Fin.tail c) (i, true))
          (fun s => tgt_letterSlice (V s ∘ Fin.tail c) (i, true)) x
          (ψ ∘ₗ consVec (a := (U (c 0), true)) v)
        refine ih.congr (Filter.Eventually.of_forall fun s => congrArg ψ ?_)
        have es : letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
            (V s ∘ c) (i.succ, true) =
            ⟨(V s (c 0), true) :: (upEnds (V s ∘ Fin.tail c)).take i,
              (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (V s ∘ Fin.tail c) (i, true)).gen,
              (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
                (V s ∘ Fin.tail c) (i, true)).right⟩ := rfl
        refine Eq.symm ((congrArg (lineMap (fun k => (e s k).symm.toLinearMap) _)
          (congrArg (fun k => linearMap k (lineMap (fun k => (e s k).toLinearMap) c
              (consVec (a := (U (c 0), true)) v x)))
            ((sliceMap_of_eq id couponMap es (hs s) (ht s)).trans (sliceMap_cons id couponMap
              (V s (c 0), true) ((upEnds (V s ∘ Fin.tail c)).take i) _ _ _ _)))).trans ?_)
        exact congrArg (fun a => consVec (a := (U (c 0), true)) a _)
          ((e s (c 0)).symm_apply_apply v)

include he in
/-- A letter is analytic. -/
theorem isAnalyticFamily_letterMap {n : ℕ} (c : Fin (n + 1) → κ) (l : Fin n × Bool) :
    IsAnalyticFamily z fun s => pullLine e s c (coloursAbove c l.1) (letterMap (V s) c l) := by
  have : ∀ k, FiniteDimensional ℂ (U k).obj := fun k => (he k).finiteDimensional
  obtain ⟨p, _ | _⟩ := l
  swap
  · exact isAnalyticFamily_positive he c p _ rfl (fun s => src_letterSlice _ _)
      (fun s => tgt_letterSlice _ _)
  have hc : coloursAbove (coloursAbove c p) p = c := coloursAbove_coloursAbove c p
  have ht : ∀ W : κ → UnrolledWeightModule r,
      (letterSlice (Coupon := CouponColour (UnrolledWeightModule r))
        (W ∘ coloursAbove c p) (p, true)).tgt = upEnds (W ∘ c) := fun W => by
    rw [tgt_letterSlice]
    exact congrArg upEnds (congrArg (W ∘ ·) hc)
  have := FiniteDimensional.of_injective (K := ℂ)
    (LinearMap.id : EndsVec (upEnds (U ∘ c)) →ₗ[ℂ] _) Function.injective_id
  refine IsAnalyticFamily.inverse (isAnalyticFamily_positive he (coloursAbove c p) p c hc
    (fun s => src_letterSlice _ _) (fun s => ht (V s))) (fun s => ?_) fun s => ?_
  · rw [← pullLine_comp]
    refine Eq.trans ?_ (pullLine_id e s c)
    exact congrArg (pullLine e s c c) (LinearMap.ext (letterMap_false_cancel c p (ht (V s))).1)
  · rw [← pullLine_comp]
    refine Eq.trans ?_ (pullLine_id e s (coloursAbove c p))
    exact congrArg (pullLine e s _ _) (LinearMap.ext (letterMap_false_cancel c p (ht (V s))).2)

include he in
/-- A word acts analytically. -/
theorem isAnalyticFamily_wordMap {n : ℕ} : ∀ (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ),
    IsAnalyticFamily z fun s => pullLine e s c (topColours c w) (wordMap (V s) w c)
  | [], c => (isAnalyticFamily_const z LinearMap.id).congr fun s => (pullLine_id e s c).symm
  | l :: w, c =>
    ((isAnalyticFamily_wordMap w (coloursAbove c l.1)).comp
      (isAnalyticFamily_letterMap he c l)).congr fun s => (pullLine_comp e s _ _ _ _ _).symm

include he in
/-- **The weighted trace of a closed word is analytic in analytic colours.** -/
theorem analyticAt_closedTrace {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    (hw : topColours c w = c) : AnalyticAt ℂ (fun s => closedTrace (V s) w c hw) z := by
  have : ∀ k, FiniteDimensional ℂ (U k).obj := fun k => (he k).finiteDimensional
  have h := (((isAnalyticFamily_const z (castVec (congrArg upEnds (congrArg (U ∘ ·) hw)))).comp
    (isAnalyticFamily_wordMap he w c)).comp (isAnalyticFamily_cutWeight he c)).analyticAt_trace
  refine h.congr (Filter.Eventually.of_forall fun s => ?_)
  show LinearMap.trace ℂ _ ((_ ∘ₗ _) ∘ₗ pullLine e s c c (cutWeight (V s) c)) = _
  rw [show castVec (congrArg upEnds (congrArg (U ∘ ·) hw)) ∘ₗ
      pullLine e s c (topColours c w) (wordMap (V s) w c) =
      pullLine e s c c (closedMap (V s) w c hw)
    by rw [pullLine, pullLine, closedMap, ← LinearMap.comp_assoc,
      castVec_comp_lineMap (fun k => (e s k).symm.toLinearMap) hw, LinearMap.comp_assoc,
      LinearMap.comp_assoc], ← pullLine_comp, pullLine, LinearMap.trace_comp_comm',
    LinearMap.comp_assoc, lineMap_toLinearMap_comp_symm, LinearMap.comp_id]
  rfl

/-- The weighted trace of a closed word with strands of modules of highest weight and of
two-dimensional modules is analytic along analytic parameters. -/
theorem analyticAt_closedTrace_highestWeight {κ₀ : Type} {a : κ₀ → ℂ → ℂ}
    (ha : ∀ i, AnalyticAt ℂ (a i) z) {n : ℕ} (w : BraidWord (n + 1))
    (c : Fin (n + 1) → κ₀ ⊕ Unit) (hw : topColours c w = c) :
    AnalyticAt ℂ (fun s => closedTrace
      (Sum.elim (fun i => highestWeightModule r (a i s)) fun _ : Unit => doublet r) w c hw) z :=
  analyticAt_closedTrace
    (U := Sum.elim (fun i => highestWeightModule r (a i z)) fun _ : Unit => doublet r)
    (V := fun s => Sum.elim (fun i => highestWeightModule r (a i s)) fun _ : Unit => doublet r)
    (e := fun _ k => match k with
      | .inl _ => LinearEquiv.refl ℂ (Fin r → ℂ)
      | .inr _ => LinearEquiv.refl ℂ (Fin 2 → ℂ))
    (fun k => match k with
      | .inl i => isAnalyticColour_highestWeightModule (ha i)
      | .inr _ => isAnalyticColour_doublet) w c hw

end Canon.UnrolledWeightModule
