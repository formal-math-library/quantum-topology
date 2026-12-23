import Canon.Other.Proofs.Lemmas.QuantumInvariant.Block.WordMap

/-!
# The weighted trace of a word of blocks

The pivot is multiplicative, so the weighted trace of a closed word whose strands are replaced by
blocks of parallel strands, the block of the cut strand being that strand alone, is the weighted
trace of the word with the tensor products of the blocks as modules.

## Main results

* `Canon.UnrolledWeightModule.pivotMap_tmul`
* `Canon.UnrolledWeightModule.closedTrace_blockWordLetters`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {κ κ' : Type}

/-- The pivot of a tensor product is that of the two factors. -/
theorem pivotMap_tmul {X Y : UnrolledWeightModule r} (x : X.obj) (y : Y.obj) :
    pivotMap (X ⊗ Y) (x ⊗ₜ[ℂ] y) = pivotMap X x ⊗ₜ[ℂ] pivotMap Y y := by
  show FinDimModule.tensorAction _ _ (Kinv ^ (r - 1)) (x ⊗ₜ[ℂ] y) = _
  have h : Coalgebra.comul (R := ℂ) ((Kinv : UnrolledQuantumGroup.Carrier r) ^ (r - 1)) =
      (Kinv ^ (r - 1)) ⊗ₜ[ℂ] (Kinv ^ (r - 1)) := by
    rw [← Bialgebra.comulAlgHom_apply, map_pow, Bialgebra.comulAlgHom_apply, comul_Kinv,
      Algebra.TensorProduct.tmul_pow]
  simp [FinDimModule.tensorAction, h, Module.endTensorEndAlgHom_apply, pivotMap]

/-- The pivot on every strand of a line is the pivot of the line. -/
theorem lineMap_pivotMap (V : κ → UnrolledWeightModule r) : ∀ {m : ℕ} (c : Fin m → κ),
    lineMap (fun k => pivotMap (V k)) c = pivotMap (endsObject id (upEnds (V ∘ c)))
  | 0, c => by
    refine LinearMap.ext fun x => ?_
    show x = algebraMap ℂ (Module.End ℂ ℂ)
      (Coalgebra.counit ((Kinv : UnrolledQuantumGroup.Carrier r) ^ (r - 1))) x
    rw [← Bialgebra.counitAlgHom_apply, map_pow, Bialgebra.counitAlgHom_apply, counit_Kinv,
      one_pow, map_one]
    rfl
  | m + 1, c => by
    refine TensorProduct.ext' fun x y => ?_
    refine Eq.trans ?_ (pivotMap_tmul (X := V (c 0))
      (Y := endsObject id (upEnds (V ∘ Fin.tail c))) x y).symm
    exact congrArg (pivotMap (V (c 0)) x ⊗ₜ[ℂ] ·)
      (LinearMap.congr_fun (lineMap_pivotMap V (Fin.tail c)) y)

variable (B : κ → List κ') (W : κ' → UnrolledWeightModule r)

/-- The block of a label, as upward ends of the modules of its strands. -/
abbrev blockUp (k : κ) : List (TangleEnd (UnrolledWeightModule r)) :=
  (B k).map fun x => (W x, true)

theorem blockLine_upEnds {m n : ℕ} (c : Fin n → κ) (c₂ : Fin m → κ')
    (hflat : List.ofFn c₂ = (List.ofFn c).flatMap B) :
    blockLine (blockUp B W) (upEnds c) = upEnds (W ∘ c₂) := by
  have h : upEnds (W ∘ c₂) = (List.ofFn c₂).map fun x => (W x, true) := by
    simp [upEnds_eq_ofFn, List.map_ofFn, Function.comp_def]
  rw [h, hflat, List.map_flatMap, upEnds_eq_ofFn, blockLine,
    ← show (List.ofFn c).map (fun k => (k, true)) = List.ofFn fun i => (c i, true) by
      simp [List.map_ofFn, Function.comp_def], List.flatMap_map]

/-- **The weighted trace of a word of blocks is that of the word with the tensor products.** -/
theorem closedTrace_blockWordLetters {m n : ℕ} (v : BraidWord (m + 1)) (w : BraidWord (n + 1))
    (c : Fin (n + 1) → κ) (c₂ : Fin (m + 1) → κ') (hw : topColours c w = c)
    (hv : topColours c₂ v = c₂) (hflat : List.ofFn c₂ = (List.ofFn c).flatMap B)
    (hword : (v.map fun a => ((a.1 : ℕ), a.2)) = blockWordLetters (blockUp B W) c w)
    (hhead : B (c 0) = [c₂ 0]) :
    closedTrace W v c₂ hv = closedTrace (blockColour (blockUp B W)) w c hw := by
  let V : κ → UnrolledWeightModule r := blockColour (blockUp B W)
  have hline := blockLine_upEnds B W c c₂ hflat
  have hends : blockEnds (blockUp B W) (upEnds c) = upEnds (V ∘ c) := blockEnds_upEnds _ c
  let i : endsObject id (upEnds (W ∘ c₂)) ≅ endsObject id (upEnds (V ∘ c)) :=
    eqToIso (congrArg (endsObject id) hline.symm) ≪≫ blockIso (blockUp B W) (upEnds c) ≪≫
      eqToIso (congrArg (endsObject id) hends)
  have hsv : wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c₂) v =
      natSlices (blockLine (blockUp B W) (upEnds c)) (blockWordLetters (blockUp B W) c w) := by
    rw [(wordSlices_eq_natSlices v (W ∘ c₂)).1, hline, hword]
  obtain ⟨hp, hq, hsq⟩ :
      ∃ (hp : IsPath (blockLine (blockUp B W) (upEnds c))
          (natSlices (Coupon := CouponColour (UnrolledWeightModule r))
            (blockLine (blockUp B W) (upEnds c)) (blockWordLetters (blockUp B W) c w))
          (blockLine (blockUp B W) (upEnds c)))
        (hq : IsPath (blockEnds (blockUp B W) (upEnds c))
          (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w)
          (blockEnds (blockUp B W) (upEnds c))),
        evalPath id couponMap _ hp ≫ (blockIso (blockUp B W) (upEnds c)).hom =
          (blockIso (blockUp B W) (upEnds c)).hom ≫ evalPath id couponMap _ hq := by
    have h := (evalPath_blockWordLetters (blockUp B W) w c).2
    rw [hw] at h
    exact h
  have key : ∀ (s s' : List (TangleEnd (UnrolledWeightModule r)))
      (es : blockLine (blockUp B W) (upEnds c) = s) (es' : blockEnds (blockUp B W) (upEnds c) = s')
      {ws : List (Slice _ (CouponColour (UnrolledWeightModule r)))}
      (_ : ws = natSlices (blockLine (blockUp B W) (upEnds c))
        (blockWordLetters (blockUp B W) c w))
      (hp' : IsPath s ws s) (hq' : IsPath s' (wordSlices (V ∘ c) w) s'),
      evalPath id couponMap ws hp' ≫ (eqToHom (congrArg (endsObject id) es.symm) ≫
          (blockIso (blockUp B W) (upEnds c)).hom ≫ eqToHom (congrArg (endsObject id) es')) =
        (eqToHom (congrArg (endsObject id) es.symm) ≫ (blockIso (blockUp B W) (upEnds c)).hom ≫
          eqToHom (congrArg (endsObject id) es')) ≫ evalPath id couponMap _ hq' := by
    intro s s' es es' ws hws hp' hq'
    subst es; subst es'; subst hws
    simpa using hsq
  have hpv : IsPath (upEnds (W ∘ c₂))
      (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c₂) v)
      (upEnds (W ∘ c₂)) := by
    have h := isPath_wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (W ∘ c₂) v
    rwa [topColours_comp, hv] at h
  have hpw : IsPath (upEnds (V ∘ c))
      (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w)
      (upEnds (V ∘ c)) := by
    have h := isPath_wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w
    rwa [topColours_comp, hw] at h
  have hmor := key _ _ hline hends hsv hpv hpw
  have hclosed : linearMap i.hom ∘ₗ closedMap W v c₂ hv =
      closedMap V w c hw ∘ₗ linearMap i.hom := by
    rw [closedMap, closedMap,
      ← linearMap_evalPath_wordSlices W v c₂ (congrArg upEnds (congrArg (W ∘ ·) hv)) hpv,
      ← linearMap_evalPath_wordSlices V w c (congrArg upEnds (congrArg (V ∘ ·) hw)) hpw]
    exact congrArg linearMap hmor
  have hhead' : blockUp B W (c 0) = [(W (c₂ 0), true)] := by simp [blockUp, hhead]
  have hrest : blockLine (blockUp B W) (upEnds (Fin.tail c)) = upEnds (W ∘ Fin.tail c₂) := by
    have h : blockUp B W (c 0) ++ blockLine (blockUp B W) (upEnds (Fin.tail c)) =
        (W (c₂ 0), true) :: upEnds (W ∘ Fin.tail c₂) := hline
    rw [hhead'] at h
    exact List.cons.inj h |>.2
  let j : endsObject id (upEnds (W ∘ Fin.tail c₂)) ≅ endsObject id (upEnds (V ∘ Fin.tail c)) :=
    eqToIso (congrArg (endsObject id) hrest.symm) ≪≫
      blockIso (blockUp B W) (upEnds (Fin.tail c)) ≪≫
      eqToIso (congrArg (endsObject id) (blockEnds_upEnds _ (Fin.tail c)))
  let h₀ : W (c₂ 0) ≅ V (c 0) :=
    (ρ_ _).symm ≪≫ eqToIso (congrArg (endsObject id) hhead'.symm)
  have hi : ∀ u y, linearMap i.hom (consVec (a := (W (c₂ 0), true)) u y) =
      consVec (a := (V (c 0), true)) (linearMap h₀.hom u) (linearMap j.hom y) := by
    have gen : ∀ (Bh : List (TangleEnd (UnrolledWeightModule r))) (eh : Bh = [(W (c₂ 0), true)])
        (R : List (TangleEnd (UnrolledWeightModule r))) (eR : R = upEnds (W ∘ Fin.tail c₂))
        (X : List (TangleEnd (UnrolledWeightModule r))) (T : endsObject id R ≅ endsObject id X)
        (X' : List (TangleEnd (UnrolledWeightModule r))) (eX : X = X')
        (e : Bh ++ R = (W (c₂ 0), true) :: upEnds (W ∘ Fin.tail c₂))
        (e' : (endsObject id Bh, true) :: X = (endsObject id Bh, true) :: X') (u : (W (c₂ 0)).obj)
        (y : EndsVec (upEnds (W ∘ Fin.tail c₂))),
        linearMap (eqToHom (congrArg (endsObject id) e.symm) ≫
          (tensorListAppendIso (endObject id) Bh R ≪≫ whiskerLeftIso (endsObject id Bh) T).hom ≫
            eqToHom (congrArg (endsObject id) e'))
          (consVec (a := (W (c₂ 0), true)) u y) =
        consVec (a := (endsObject id Bh, true))
          (linearMap ((ρ_ _).symm ≪≫ eqToIso (congrArg (endsObject id) eh.symm)).hom u)
          (linearMap (eqToIso (congrArg (endsObject id) eR.symm) ≪≫ T ≪≫
            eqToIso (congrArg (endsObject id) eX)).hom y) := by
      intro Bh eh R eR X T X' eX e e' u y
      subst eh; subst eR; subst eX
      rfl
    intro u y
    exact gen (blockUp B W (c 0)) hhead' (blockLine (blockUp B W) (upEnds (Fin.tail c))) hrest
      (blockEnds (blockUp B W) (upEnds (Fin.tail c))) (blockIso _ _) _ (blockEnds_upEnds _ _)
      hline hends u y
  have hcut : linearMap i.hom ∘ₗ cutWeight W c₂ = cutWeight V c ∘ₗ linearMap i.hom := by
    refine LinearMap.ext fun z => ?_
    induction z using endsVec_cons_induction with
    | h0 => exact (map_zero _).trans (map_zero _).symm
    | hadd x y hx hy =>
      exact (map_add _ x y).trans ((congrArg₂ (· + ·) hx hy).trans (map_add _ x y).symm)
    | hcons u y =>
      refine (hi u _).trans (Eq.trans ?_ (congrArg (cutWeight V c) (hi u y)).symm)
      refine congrArg (consVec (a := (V (c 0), true)) (linearMap h₀.hom u)) ?_
      rw [lineMap_pivotMap, lineMap_pivotMap]
      exact LinearMap.congr_fun (pivotMap_natural j.hom) y
  have hinv : linearMap i.inv ∘ₗ linearMap i.hom = LinearMap.id :=
    congrArg linearMap i.hom_inv_id
  have hinv' : linearMap i.hom ∘ₗ linearMap i.inv = LinearMap.id :=
    congrArg linearMap i.inv_hom_id
  show LinearMap.trace ℂ _ (closedMap W v c₂ hv ∘ₗ cutWeight W c₂) =
    LinearMap.trace ℂ _ (closedMap V w c hw ∘ₗ cutWeight V c)
  rw [← LinearMap.id_comp (closedMap W v c₂ hv), ← hinv,
    LinearMap.comp_assoc _ (linearMap i.hom), hclosed, LinearMap.comp_assoc, LinearMap.comp_assoc,
    hcut, LinearMap.trace_comp_comm', LinearMap.comp_assoc, LinearMap.comp_assoc, hinv',
    LinearMap.comp_id]

end Canon.UnrolledWeightModule
