import Canon.Other.Proofs.Lemmas.Knot.Tangle.ClosureColours
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColouredWordMap
import Mathlib.LinearAlgebra.Trace

/-!
# The cut closure of a braid coloured by weight modules

The trace of the endomorphism given by the cut closure of a braid whose strands carry arbitrary
weight modules is the trace of the action of the braid composed with the pivot on all strands but
the cut one.

## Main definitions

* `Canon.UnrolledWeightModule.pivotMap`, `Canon.UnrolledWeightModule.cutWeight`,
  `Canon.UnrolledWeightModule.closedMap`

## Main results

* `Canon.UnrolledWeightModule.trace_cutEndomorphism`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped TensorProduct

namespace Canon.UnrolledWeightModule

open ADO UnrolledQuantumGroup BraidWord RibbonCategory SlicedTangle

variable {r : ℕ} [r.AtLeastTwo] {κ : Type}

/-- The pivot `K ^ (1 - r)` of a module. -/
def pivotMap (W : UnrolledWeightModule r) : W.obj →ₗ[ℂ] W.obj :=
  W.obj.action (UnrolledQuantumGroup.Kinv ^ (r - 1))

/-- The maximum closing a strand round applies the functional to the pivoted vector. -/
theorem linearMap_leftEvaluation (W : UnrolledWeightModule r) (v : W.obj)
    (f : Module.Dual ℂ W.obj) :
    (linearMap (leftEvaluation W) (v ⊗ₜ[ℂ] f) : ℂ) = f (pivotMap W v) := by
  show contractLeft ℂ W.obj (rMatrixBraiding W.obj (FinDimModule.dualModule W.obj)
    (linearMap (twistIso W).hom v ⊗ₜ[ℂ] f)) = _
  refine (contractLeft_rMatrixBraiding W.property _ _).trans ?_
  have hθ : twistOperator W.obj (linearMap (twistIso W).hom v) = v :=
    (LinearEquiv.ofBijective (twistOperator W.obj) (bijective_twistOperator W)).apply_symm_apply _
  rw [hθ]
  rfl

variable (V : κ → UnrolledWeightModule r)

/-- The pivot on all strands of a line but the first. -/
def cutWeight {n : ℕ} (c : Fin (n + 1) → κ) :
    EndsVec (upEnds (V ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V ∘ c)) :=
  TensorProduct.map LinearMap.id (lineMap (fun k => pivotMap (V k)) (Fin.tail c))

/-- The action of a word whose labels on top are those at the bottom. -/
def closedMap {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ) (hw : topColours c w = c) :
    EndsVec (upEnds (V ∘ c)) →ₗ[ℂ] EndsVec (upEnds (V ∘ c)) :=
  castVec (congrArg upEnds (congrArg (V ∘ ·) hw)) ∘ₗ wordMap V w c

/-- A path of the slices of a word acts by the word. -/
theorem linearMap_evalPath_wordSlices {n : ℕ} (w : BraidWord (n + 1)) (c : Fin (n + 1) → κ)
    {t : List (TangleEnd (UnrolledWeightModule r))} (e : upEnds (V ∘ topColours c w) = t)
    (hp : IsPath (upEnds (V ∘ c))
      (wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w) t) :
    linearMap (SlicedTangle.evalPath id couponMap _ hp) = castVec e ∘ₗ wordMap V w c := by
  subst e
  exact evalPath_wordSlices_eq_wordMap w c hp

/-- Nested minima create a family of vectors that nested maxima pair with the pivot. -/
theorem exists_cupFamily : ∀ {m : ℕ} (c : Fin m → κ),
    ∃ (ι : Type) (_ : Fintype ι) (x : ι → EndsVec (upEnds (V ∘ c)))
      (D : ι → EndsVec (dualEnds (upEnds (V ∘ c))))
      (ψ : ι → EndsVec (upEnds (V ∘ c)) →ₗ[ℂ] ℂ),
      (∀ hp : IsPath [] (cupsWord (Coupon := CouponColour (UnrolledWeightModule r))
          (upEnds (V ∘ c))) (upEnds (V ∘ c) ++ dualEnds (upEnds (V ∘ c))),
        linearMap (SlicedTangle.evalPath id couponMap _ hp) unitVec = ∑ j, joinVec (x j) (D j)) ∧
      (∀ (hp : IsPath (upEnds (V ∘ c) ++ dualEnds (upEnds (V ∘ c)))
          (capsWord (Coupon := CouponColour (UnrolledWeightModule r)) (upEnds (V ∘ c))) []) y j,
        linearMap (SlicedTangle.evalPath id couponMap _ hp) (joinVec y (D j)) =
          ψ j y • unitVec) ∧
      ∀ y, ∑ j, ψ j y • x j = lineMap (fun k => pivotMap (V k)) c y
  | 0, c => by
    refine ⟨Unit, inferInstance, fun _ => unitVec, fun _ => unitVec, fun _ => LinearMap.id,
      fun hp => ?_, fun hp y _ => ?_, fun y => ?_⟩
    · rw [Fintype.sum_unique]
      exact (joinVec_unitVec unitVec).symm
    · obtain ⟨k, rfl⟩ := endsVec_nil_eq y
      refine (congrArg (linearMap (SlicedTangle.evalPath id couponMap _ hp))
        ((LinearMap.congr_fun (map_smul joinVec k unitVec) unitVec).trans
          (congrArg (k • ·) (joinVec_unitVec unitVec)))).trans ?_
      exact (map_smul _ k unitVec).trans (congrArg (· • unitVec) (mul_one k).symm)
    · rw [Fintype.sum_unique]
      exact mul_one (show ℂ from y)
  | m + 1, c => by
    obtain ⟨ι, _, x, D, ψ, hcup, hcap, hsum⟩ := exists_cupFamily (Fin.tail c)
    let W : UnrolledWeightModule r := V (c 0)
    let b := Module.Basis.ofVectorSpace ℂ W.obj
    let a : TangleEnd (UnrolledWeightModule r) := (W, true)
    let l := upEnds (V ∘ Fin.tail c)
    let f : _ → (endObject id (W, false)).obj := fun i => (b.coord i : Module.Dual ℂ W.obj)
    have ed : dualEnds l ++ [(W, false)] = dualEnds (upEnds (V ∘ c)) := by
      show _ = dualEnds (a :: l)
      simp [dualEnds, a, TangleEnd.flip]
    have el : a :: (l ++ dualEnds l ++ [(W, false)]) =
        upEnds (V ∘ c) ++ dualEnds (upEnds (V ∘ c)) := by
      show _ = a :: (l ++ _)
      rw [← ed, List.append_assoc]
    refine ⟨Module.Basis.ofVectorSpaceIndex ℂ W.obj × ι, inferInstance,
      fun p => consVec (a := a) (b p.1) (x p.2),
      fun p => castVec ed (joinVec (D p.2) (consVec (a := (W, false)) (f p.1) unitVec)),
      fun p => TensorProduct.lift ((LinearMap.lsmul ℂ ℂ).compl₁₂
        (b.coord p.1 ∘ₗ pivotMap W) (ψ p.2)), fun hp => ?_, fun hp y p => ?_, fun y => ?_⟩
    · let T₀ : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) [] (l ++ dualEnds l) :=
        ⟨cupsWord l, isPath_cupsWord l⟩
      let T : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) []
          (a :: (l ++ dualEnds l ++ [(W, false)])) :=
        (ofGenerator (Generator.cup a)).comp ((T₀.whiskerRight [(W, false)]).whiskerLeft [a])
      have hT : T.slices = cupsWord (upEnds (V ∘ c)) := by
        show _ = cupsWord (a :: l)
        simp [T, T₀, a, SlicedTangle.comp, ofGenerator, SlicedTangle.whiskerLeft,
          SlicedTangle.whiskerRight, cupsWord, Slice.whisker, Function.comp_def, TangleEnd.flip]
      have eT : T.eval id couponMap = Generator.eval id couponMap (.cup a) ≫
          padLeft id [a] (padRight id (T₀.eval id couponMap) [(W, false)]) := by
        refine (SlicedTangle.eval_comp _ _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
        all_goals first
          | exact SlicedTangle.eval_ofGenerator _ _ _
          | exact (SlicedTangle.eval_whiskerLeft _ _ _ _).trans
              (congrArg (padLeft id [a]) (SlicedTangle.eval_whiskerRight _ _ _ _))
      refine (congrArg (fun k => linearMap k unitVec)
        (evalPath_eq_eval id couponMap T hT rfl el hp)).trans ?_
      show castVec el (linearMap (T.eval id couponMap) unitVec) = _
      refine (congrArg (fun k => castVec el (linearMap k unitVec)) eT).trans ?_
      show castVec el (linearMap (padLeft id [a] (padRight id (T₀.eval id couponMap) [(W, false)]))
        (linearMap (Generator.eval id couponMap (.cup a)) unitVec)) = _
      have hη : linearMap (Generator.eval id couponMap
          (.cup a : Generator _ (CouponColour (UnrolledWeightModule r)))) unitVec =
          ∑ i, consVec (a := a) (b i) (consVec (a := (W, false)) (f i) unitVec) := by
        show linearMap (W ◁ (ρ_ Wᘁ).inv) (coevaluation ℂ W.obj (1 : ℂ)) = _
        rw [coevaluation_apply_one]
        exact (map_sum (linearMap (W ◁ (ρ_ Wᘁ).inv)) _ _).trans rfl
      rw [hη, map_sum, map_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : linearMap (padRight id (T₀.eval id couponMap) [(W, false)])
          (consVec (a := (W, false)) (f i) unitVec) =
          ∑ j, joinVec (joinVec (x j) (D j)) (consVec (a := (W, false)) (f i) unitVec) := by
        have h2 := padRight_joinVec (T₀.eval id couponMap) unitVec
          (consVec (a := (W, false)) (f i) unitVec)
        rw [joinVec_unitVec] at h2
        refine h2.trans ?_
        show joinVec (linearMap (SlicedTangle.evalPath id couponMap _ T₀.isPath) unitVec) _ = _
        rw [hcup, map_sum, LinearMap.sum_apply]
      refine (congrArg (castVec el) ((padLeft_consVec _ _ _).trans
        ((congrArg (consVec _) h1).trans (map_sum _ _ _)))).trans ((map_sum _ _ _).trans ?_)
      refine Finset.sum_congr rfl fun j _ => ?_
      refine (castVec_consVec el _ _).trans ?_
      exact congrArg (consVec _) (castVec_joinVec_assoc l ed _ _ _ _)
    · let T₀ : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) (l ++ dualEnds l) [] :=
        ⟨capsWord l, isPath_capsWord l⟩
      let T : SlicedTangle _ (CouponColour (UnrolledWeightModule r))
          (a :: (l ++ dualEnds l ++ [(W, false)])) [] :=
        ((T₀.whiskerRight [(W, false)]).whiskerLeft [a]).comp (ofGenerator (Generator.cap a))
      have hT : T.slices = capsWord (upEnds (V ∘ c)) := by
        show _ = capsWord (a :: l)
        simp [T, T₀, a, SlicedTangle.comp, ofGenerator, SlicedTangle.whiskerLeft,
          SlicedTangle.whiskerRight, capsWord, Slice.whisker, Function.comp_def, TangleEnd.flip]
      have eT : T.eval id couponMap = padLeft id [a]
          (padRight id (T₀.eval id couponMap) [(W, false)]) ≫
            Generator.eval id couponMap (.cap a) := by
        refine (SlicedTangle.eval_comp _ _ _ _).trans (congrArg₂ (· ≫ ·) ?_ ?_)
        all_goals first
          | exact SlicedTangle.eval_ofGenerator _ _ _
          | exact (SlicedTangle.eval_whiskerLeft _ _ _ _).trans
              (congrArg (padLeft id [a]) (SlicedTangle.eval_whiskerRight _ _ _ _))
      induction y using endsVec_cons_induction with
      | h0 =>
        exact (congrArg _ (LinearMap.map_zero₂ joinVec _)).trans ((map_zero _).trans
          ((zero_smul ℂ _).symm.trans (congrArg (· • unitVec) (map_zero _).symm)))
      | hadd y z hy hz =>
        exact (congrArg _ (LinearMap.map_add₂ joinVec y z _)).trans ((map_add _ _ _).trans
          ((congrArg₂ (· + ·) hy hz).trans
            ((add_smul _ _ _).symm.trans (congrArg (· • unitVec) (map_add _ _ _).symm))))
      | hcons u y =>
        refine (congrArg (fun k => linearMap k (joinVec (consVec (a := a) u y) _))
          (evalPath_eq_eval id couponMap T hT el.symm rfl hp)).trans ?_
        show linearMap (T.eval id couponMap) (castVec el.symm _) = _
        refine (congrArg (fun k => linearMap k (castVec el.symm _)) eT).trans ?_
        show linearMap (Generator.eval id couponMap (.cap a))
          (linearMap (padLeft id [a] (padRight id (T₀.eval id couponMap) [(W, false)]))
            (castVec el.symm (consVec (a := a) u (joinVec y (castVec ed _))))) = _
        refine (congrArg (fun z => linearMap (Generator.eval id couponMap (.cap a))
          (linearMap (padLeft id [a] _) z)) ((castVec_consVec el.symm _ _).trans
            (congrArg (consVec _) ((congrArg (castVec _)
              (castVec_joinVec_assoc l ed (D p.2) _ (List.cons.inj el).2 y).symm).trans
                (castVec_symm_castVec _ _ _))))).trans ?_
        have h1 : linearMap (padRight id (T₀.eval id couponMap) [(W, false)])
            (joinVec (joinVec y (D p.2)) (consVec (a := (W, false)) (f p.1) unitVec)) =
            ψ p.2 y • consVec (a := (W, false)) (f p.1) unitVec := by
          refine (padRight_joinVec (T₀.eval id couponMap) _ _).trans ?_
          show joinVec (linearMap (SlicedTangle.evalPath id couponMap _ T₀.isPath) _) _ = _
          exact (congrArg (fun z => joinVec z _) (hcap T₀.isPath y p.2)).trans
            ((LinearMap.map_smul₂ joinVec _ _ _).trans
              (congrArg (ψ p.2 y • ·) (joinVec_unitVec _)))
        refine (congrArg (linearMap (Generator.eval id couponMap (.cap a)))
          ((padLeft_consVec _ _ _).trans
            ((congrArg (consVec _) h1).trans (map_smul _ _ _)))).trans ((map_smul _ _ _).trans ?_)
        show ψ p.2 y * (linearMap (leftEvaluation W) (u ⊗ₜ[ℂ] ((1 : ℂ) • f p.1)) : ℂ) =
          (b.coord p.1 (pivotMap W u) * ψ p.2 y) * 1
        rw [one_smul, mul_one, mul_comm]
        exact congrArg (· * ψ p.2 y) (linearMap_leftEvaluation W u _)
    · induction y using endsVec_cons_induction with
      | h0 =>
        exact (Finset.sum_eq_zero fun p _ =>
          (congrArg (· • _) (map_zero _)).trans (zero_smul _ _)).trans (map_zero _).symm
      | hadd y z hy hz =>
        exact ((Finset.sum_congr rfl fun p _ =>
          (congrArg (· • _) (map_add _ y z)).trans (add_smul _ _ _)).trans
            Finset.sum_add_distrib).trans ((congrArg₂ (· + ·) hy hz).trans (map_add _ y z).symm)
      | hcons u y =>
        let F : W.obj →ₗ[ℂ] EndsVec (a :: l) :=
          (consVec (a := a)).flip (lineMap (fun k => pivotMap (V k)) (Fin.tail c) y)
        show ∑ p : _ × ι, (b.coord p.1 (pivotMap W u) * ψ p.2 y) •
          consVec (a := a) (b p.1) (x p.2) = F (pivotMap W u)
        refine Fintype.sum_prod_type _ |>.trans ((Finset.sum_congr rfl fun i _ => ?_).trans
          ((map_sum F _ _).symm.trans (congrArg F (b.sum_repr (pivotMap W u)))))
        show ∑ j, (b.coord i (pivotMap W u) * ψ j y) • consVec (a := a) (b i) (x j) =
          F (b.repr (pivotMap W u) i • b i)
        rw [map_smul]
        refine (Finset.sum_congr rfl fun j _ => mul_smul _ _ _).trans
          ((Finset.smul_sum (r := b.coord i (pivotMap W u))).symm.trans
            (congrArg (b.coord i (pivotMap W u) • ·) ?_))
        exact ((Finset.sum_congr rfl fun j _ => (map_smul (consVec (a := a) (b i)) _ _).symm).trans
          (map_sum _ _ _).symm).trans (congrArg (consVec (a := a) (b i)) (hsum y))

/-- The trace of a map on the first factor fed and read on the second through a vector and a
functional. -/
theorem trace_rid_comp {A B : Type*} [AddCommGroup A] [Module ℂ A] [Module.Finite ℂ A]
    [AddCommGroup B] [Module ℂ B] [Module.Finite ℂ B] (T : A ⊗[ℂ] B →ₗ[ℂ] A ⊗[ℂ] B) (x : B)
    (ψ : B →ₗ[ℂ] ℂ) :
    LinearMap.trace ℂ A ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ TensorProduct.map LinearMap.id ψ ∘ₗ
        T ∘ₗ (TensorProduct.mk ℂ A B).flip x) =
      LinearMap.trace ℂ (A ⊗[ℂ] B) (T ∘ₗ TensorProduct.map LinearMap.id (ψ.smulRight x)) := by
  rw [← LinearMap.comp_assoc, LinearMap.trace_comp_comm', LinearMap.comp_assoc]
  congr 2
  refine TensorProduct.ext' fun a b => ?_
  simp

/-- A first strand beside maxima that pair the others through a functional. -/
theorem rightUnitor_padLeft_joinVec (W : UnrolledWeightModule r)
    {l m : List (TangleEnd (UnrolledWeightModule r))}
    (g : endsObject id (l ++ m) ⟶ endsObject id []) (d : EndsVec m) (ψ : EndsVec l →ₗ[ℂ] ℂ)
    (hg : ∀ y, linearMap g (joinVec y d) = ψ y • unitVec) (z : EndsVec ((W, true) :: l)) :
    linearMap (ρ_ W).hom (linearMap (padLeft id [(W, true)] g) (joinVec z d)) =
      TensorProduct.rid ℂ W.obj (TensorProduct.map LinearMap.id ψ z) := by
  induction z using endsVec_cons_induction with
  | h0 =>
    exact (congrArg (fun q => linearMap (ρ_ W).hom (linearMap (padLeft id [(W, true)] g) q))
      (LinearMap.map_zero₂ joinVec d)).trans (((congrArg _ (map_zero _)).trans (map_zero _)).trans
        (((congrArg _ (map_zero (TensorProduct.map LinearMap.id ψ))).trans (map_zero _)).symm))
  | hadd y z hy hz =>
    exact (congrArg (fun q => linearMap (ρ_ W).hom (linearMap (padLeft id [(W, true)] g) q))
      (LinearMap.map_add₂ joinVec y z d)).trans
      (((congrArg _ (map_add _ _ _)).trans (map_add _ _ _)).trans ((congrArg₂ (· + ·) hy hz).trans
        (((congrArg _ (map_add (TensorProduct.map LinearMap.id ψ) y z)).trans
          (map_add _ _ _)).symm)))
  | hcons u y =>
    refine (congrArg (linearMap (ρ_ W).hom)
      ((padLeft_consVec g u (joinVec y d)).trans
        (congrArg (consVec (a := (W, true)) u) (hg y)))).trans ?_
    refine ((congrArg _ (map_smul _ _ _)).trans (map_smul _ _ _)).trans ?_
    show ψ y • ((1 : ℂ) • u) = ψ y • u
    rw [one_smul]

/-- **The trace of a cut closure is the trace of the word with the pivot on the uncut strands.** -/
theorem trace_cutEndomorphism {n : ℕ} (c : Fin (n + 1) → κ) (w : BraidWord (n + 1))
    (hw : topColours c w = c) (h : topColours (V ∘ c) w = V ∘ c) :
    LinearMap.trace ℂ (V (c 0)).obj (linearMap (cutEndomorphism (cutClosure (V ∘ c) w h))) =
      LinearMap.trace ℂ (EndsVec (upEnds (V ∘ c))) (closedMap V w c hw ∘ₗ cutWeight V c) := by
  obtain ⟨ι, _, x, D, ψ, hcup, hcap, hsum⟩ := exists_cupFamily V (Fin.tail c)
  let W : UnrolledWeightModule r := V (c 0)
  let a : TangleEnd (UnrolledWeightModule r) := (W, true)
  let l := upEnds (V ∘ Fin.tail c)
  let T₁ : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) [] (l ++ dualEnds l) :=
    ⟨cupsWord l, isPath_cupsWord l⟩
  let T₃ : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) (l ++ dualEnds l) [] :=
    ⟨capsWord l, isPath_capsWord l⟩
  let T₂ : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) (upEnds (V ∘ c))
      (upEnds (V ∘ c)) :=
    ⟨wordSlices (V ∘ c) w, by
      have := isPath_wordSlices (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w
      rwa [h] at this⟩
  let T : SlicedTangle _ (CouponColour (UnrolledWeightModule r)) [a] [a] :=
    (T₁.whiskerLeft [a]).comp ((T₂.whiskerRight (dualEnds l)).comp (T₃.whiskerLeft [a]))
  have hT : cutClosure (Coupon := CouponColour (UnrolledWeightModule r)) (V ∘ c) w h = T :=
    SlicedTangle.ext rfl
  have eT : T.eval id couponMap = padLeft id [a] (T₁.eval id couponMap) ≫
      padRight id (T₂.eval id couponMap) (dualEnds l) ≫
        padLeft id [a] (T₃.eval id couponMap) := by
    refine (SlicedTangle.eval_comp _ _ _ _).trans ?_
    refine congrArg₂ (· ≫ ·) (SlicedTangle.eval_whiskerLeft _ _ _ _) ?_
    refine (SlicedTangle.eval_comp _ _ _ _).trans ?_
    exact congrArg₂ (· ≫ ·) (SlicedTangle.eval_whiskerRight _ _ _ _)
      (SlicedTangle.eval_whiskerLeft _ _ _ _)
  let P : EndsVec (a :: l) →ₗ[ℂ] EndsVec (a :: l) := closedMap V w c hw
  let S : ι → W.obj →ₗ[ℂ] W.obj := fun j =>
    (TensorProduct.rid ℂ W.obj).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (ψ j) ∘ₗ P ∘ₗ
      (TensorProduct.mk ℂ W.obj (EndsVec l)).flip (x j)
  have hS : linearMap (cutEndomorphism (cutClosure (V ∘ c) w h)) = ∑ j, S j := by
    refine LinearMap.ext fun v => ?_
    rw [hT, LinearMap.sum_apply]
    show linearMap (ρ_ W).hom
      (linearMap (T.eval id couponMap) (consVec (a := a) v unitVec)) = _
    refine (congrArg (fun k => linearMap (ρ_ W).hom (linearMap k _)) eT).trans ?_
    show linearMap (ρ_ W).hom (linearMap (padLeft id [a] (T₃.eval id couponMap))
      (linearMap (padRight id (T₂.eval id couponMap) (dualEnds l))
        (linearMap (padLeft id [a] (T₁.eval id couponMap)) (consVec (a := a) v unitVec)))) = _
    refine (congrArg (fun y => linearMap (ρ_ W).hom
      (linearMap (padLeft id [a] (T₃.eval id couponMap))
        (linearMap (padRight id (T₂.eval id couponMap) (dualEnds l)) y)))
      (((padLeft_consVec (T₁.eval id couponMap) _ _).trans
        (congrArg (consVec (a := a) v) (hcup T₁.isPath))).trans (map_sum _ _ _))).trans ?_
    refine ((congrArg _ ((congrArg _ (map_sum _ _ _)).trans (map_sum _ _ _))).trans
      (map_sum _ _ _)).trans (Finset.sum_congr rfl fun j _ => ?_)
    refine (congrArg (fun y => linearMap (ρ_ W).hom
      (linearMap (padLeft id [a] (T₃.eval id couponMap)) y))
        ((padRight_joinVec (T₂.eval id couponMap) (consVec (a := a) v (x j)) (D j)).trans
          (congrArg (fun k => joinVec (k (consVec (a := a) v (x j))) (D j))
            (linearMap_evalPath_wordSlices V w c (congrArg upEnds (congrArg (V ∘ ·) hw))
              T₂.isPath)))).trans ?_
    exact rightUnitor_padLeft_joinVec W (T₃.eval id couponMap) (D j) (ψ j)
      (fun y => hcap T₃.isPath y j) (P (consVec (a := a) v (x j)))
  rw [hS, map_sum]
  refine (Finset.sum_congr rfl fun j _ => trace_rid_comp P (x j) (ψ j)).trans ?_
  rw [← map_sum]
  refine congrArg _ (LinearMap.ext fun z => ?_)
  show (∑ j, P ∘ₗ TensorProduct.map LinearMap.id ((ψ j).smulRight (x j))) z =
    P (TensorProduct.map LinearMap.id (lineMap (fun k => pivotMap (V k)) (Fin.tail c)) z)
  rw [LinearMap.sum_apply]
  refine (map_sum P _ _).symm.trans (congrArg P ?_)
  have e : (∑ j, (ψ j).smulRight (x j)) = lineMap (fun k => pivotMap (V k)) (Fin.tail c) :=
    LinearMap.ext fun y => (LinearMap.sum_apply _ _ y).trans (hsum y)
  rw [← e]
  refine (LinearMap.sum_apply _ _ z).symm.trans (LinearMap.congr_fun ?_ z)
  refine TensorProduct.ext' fun u y => ?_
  exact (LinearMap.sum_apply (Finset.univ : Finset ι)
    (fun j => TensorProduct.map (LinearMap.id : W.obj →ₗ[ℂ] W.obj) ((ψ j).smulRight (x j)))
      (u ⊗ₜ[ℂ] y)).trans
    ((TensorProduct.tmul_sum u _ _).symm.trans
      (congrArg (u ⊗ₜ[ℂ] ·) (LinearMap.sum_apply _ _ y).symm))

end Canon.UnrolledWeightModule
