import Canon.Other.Proofs.Lemmas.Category.Unitary.Functor
import Canon.Other.Proofs.Lemmas.Knot.Tangle.UpsideDown
import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationCalculus
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality

/-!
# Evaluation of sliced diagrams and adjoints

In a unitary ribbon category let the adjoint of each coevaluation of a colour be a real multiple
of the evaluation of the other orientation, and that of the evaluation the inverse multiple of
the other coevaluation. Then the adjoint of the morphism of a diagram is a multiple of that of
the diagram upside down, and for closed diagrams the multiple is `1`.
-/

open CategoryTheory MonoidalCategory ExactPairing ComplexConjugate

namespace Canon

universe v u w

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [BraidedCategory C]

namespace UnitaryStructure

variable (U : UnitaryStructure C) {α : Type w} (f : α → C)

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The rebracketing of a concatenation is unitary. -/
theorem dagger_tensorListAppendIso : ∀ l m : List α,
    U.dagger (tensorListAppendIso f l m).hom = (tensorListAppendIso f l m).inv
  | [], m => by
    exact (congrArg U.dagger (U.dagger_leftUnitor _).symm).trans (U.dagger_dagger _)
  | a :: l, m => by
    simp only [tensorListAppendIso_cons, Iso.trans_hom, Iso.trans_inv, whiskerLeftIso_hom,
      whiskerLeftIso_inv, Iso.symm_hom, Iso.symm_inv]
    erw [U.dagger_comp]
    rw [← U.dagger_associator]
    erw [U.dagger_dagger, U.toMonoidalUnitaryStructure.dagger_whiskerLeft,
      dagger_tensorListAppendIso l m]
    rfl

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The inverse of a rebracketing is unitary. -/
theorem dagger_tensorListAppendIso_inv (l m : List α) :
    U.dagger (tensorListAppendIso f l m).inv = (tensorListAppendIso f l m).hom := by
  rw [← dagger_tensorListAppendIso U, U.dagger_dagger]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- An equality of objects is unitary. -/
theorem dagger_eqToHom {X Y : C} (h : X = Y) : U.dagger (eqToHom h) = eqToHom h.symm := by
  subst h
  exact U.toMonoidalUnitaryStructure.dagger_id' X

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The right unitor's inverse is unitary. -/
theorem dagger_rightUnitor_inv (X : C) : U.dagger (ρ_ X).inv = (ρ_ X).hom := by
  rw [← U.dagger_rightUnitor, U.dagger_dagger]

end UnitaryStructure

variable [RightRigidCategory C] [RibbonCategory C] {κ : Type w} (F : κ → C)
  (U : UnitaryStructure C)

namespace SlicedTangle

open RibbonCategory

/-- The adjoints of the two dualities of the colours are the real multiples `a` and `a⁻¹` of
those of the other orientation. -/
structure DaggerDuality (a : κ → ℂ) : Prop where
  /-- The multiples are not zero. -/
  ne_zero : ∀ c, a c ≠ 0
  /-- The multiples are real. -/
  conj_eq : ∀ c, conj (a c) = a c
  /-- The adjoint of the coevaluation. -/
  coevaluation : ∀ c, U.dagger (η_ (F c) (F c)ᘁ) = a c • leftEvaluation (F c)
  /-- The adjoint of the evaluation. -/
  evaluation : ∀ c, U.dagger (ε_ (F c) (F c)ᘁ) = (a c)⁻¹ • leftCoevaluation (F c)

/-- The product of the multiples over the ends that point upwards. -/
def upwardWeight (a : κ → ℂ) (s : List (TangleEnd κ)) : ℂ :=
  (s.map fun e => if e.2 then a e.1 else 1).prod

variable {F U} {a : κ → ℂ}

/-- The weight of a line of ends is not zero. -/
theorem upwardWeight_ne_zero (ha : ∀ c, a c ≠ 0) (s : List (TangleEnd κ)) :
    upwardWeight a s ≠ 0 := by
  refine List.prod_ne_zero ?_
  simp only [List.mem_map, not_exists, not_and]
  intro e _
  split <;> simp [ha]

variable (h : DaggerDuality F U a)
include h

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of a minimum. -/
theorem dagger_cupMap : ∀ e : TangleEnd κ, U.dagger (cupMap F e) = a e.1 • capMap F e
  | (c, true) => h.coevaluation c
  | (c, false) => by
    have he := congrArg U.dagger (h.evaluation c)
    rw [U.dagger_dagger, U.dagger_smul, map_inv₀, h.conj_eq] at he
    show U.dagger (leftCoevaluation (F c)) = a c • ε_ (F c) (F c)ᘁ
    rw [he, smul_smul, mul_inv_cancel₀ (h.ne_zero c), one_smul]

omit [MonoidalPreadditive C] [MonoidalLinear ℂ C] in
/-- The adjoint of a maximum. -/
theorem dagger_capMap : ∀ e : TangleEnd κ, U.dagger (capMap F e) = (a e.1)⁻¹ • cupMap F e
  | (c, false) => h.evaluation c
  | (c, true) => by
    have he := congrArg U.dagger (h.coevaluation c)
    rw [U.dagger_dagger, U.dagger_smul, h.conj_eq] at he
    show U.dagger (leftEvaluation (F c)) = (a c)⁻¹ • η_ (F c) (F c)ᘁ
    rw [he, smul_smul, inv_mul_cancel₀ (h.ne_zero c), one_smul]

omit h [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RibbonCategory C] in
/-- The adjoint of a crossing. -/
theorem dagger_crossingMap (e e' : TangleEnd κ) (o : Bool) :
    U.dagger (crossingMap F e e' o) = crossingMap F e' e (!o) := by
  cases o
  · show U.dagger (β_ _ _).inv = (β_ _ _).hom
    rw [← U.dagger_braiding, U.dagger_dagger]
  · exact U.dagger_braiding _ _

omit h [RibbonCategory C] in
/-- The adjoint of a morphism padded with identities. -/
theorem dagger_padEnds (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)}
    (f : endsObject F s ⟶ endsObject F t) :
    U.dagger (padEnds F l r f) = padEnds F l r (U.dagger f) := by
  simp only [padEnds, U.dagger_comp, U.toMonoidalUnitaryStructure.dagger_whiskerLeft,
    U.toMonoidalUnitaryStructure.dagger_whiskerRight, U.dagger_tensorListAppendIso,
    U.dagger_tensorListAppendIso_inv, Category.assoc]

omit h [BraidedCategory C] [RibbonCategory C] in
/-- Padding commutes with multiples. -/
theorem padEnds_smul (l r : List (TangleEnd κ)) {s t : List (TangleEnd κ)} (z : ℂ)
    (f : endsObject F s ⟶ endsObject F t) :
    padEnds F l r (z • f) = z • padEnds F l r f := by
  simp [padEnds]

/-- The adjoint of a slice is a multiple of that of the slice upside down. -/
theorem dagger_sliceEval (x : Slice κ (NoCoupon κ)) :
    U.dagger (x.eval F (noCouponMap F)) = (upwardWeight a x.tgt / upwardWeight a x.src) •
      (eqToHom (congrArg (endsObject F) x.src_upsideDown.symm) ≫
        x.upsideDown.eval F (noCouponMap F) ≫
          eqToHom (congrArg (endsObject F) x.tgt_upsideDown)) := by
  obtain ⟨l, g, r⟩ := x
  have hw := upwardWeight_ne_zero h.ne_zero
  have hl := hw l
  have hr := hw r
  cases g with
  | coupon box => exact box.elim
  | crossing e e' o =>
    have hee := hw [e, e']
    have key : upwardWeight a (Slice.tgt (⟨l, .crossing e e' o, r⟩ : Slice κ (NoCoupon κ))) /
        upwardWeight a (Slice.src (⟨l, .crossing e e' o, r⟩ : Slice κ (NoCoupon κ))) = 1 := by
      rw [div_eq_one_iff_eq (hw _)]
      simp only [Slice.src, Slice.tgt, Generator.src, Generator.tgt, upwardWeight,
        List.map_append, List.prod_append, List.map_cons, List.prod_cons, List.cons_append,
        List.nil_append]
      ring
    rw [key, one_smul]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (dagger_padEnds l r _).trans (congrArg (padEnds F l r) ?_)
    simp only [Generator.eval]
    erw [U.dagger_comp, U.dagger_comp, U.toMonoidalUnitaryStructure.dagger_whiskerLeft,
      U.toMonoidalUnitaryStructure.dagger_whiskerLeft, U.dagger_rightUnitor,
      U.dagger_rightUnitor_inv, dagger_crossingMap, Category.assoc]
    rfl
  | cup e =>
    have key : upwardWeight a (Slice.tgt (⟨l, .cup e, r⟩ : Slice κ (NoCoupon κ))) /
        upwardWeight a (Slice.src (⟨l, .cup e, r⟩ : Slice κ (NoCoupon κ))) = a e.1 := by
      rw [div_eq_iff (hw _)]
      obtain ⟨c, _ | _⟩ := e <;>
        simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, upwardWeight, TangleEnd.flip] <;>
        ring
    rw [key]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (dagger_padEnds l r _).trans (Eq.trans ?_ (padEnds_smul l r _ _))
    refine congrArg (padEnds F l r) ?_
    simp only [Generator.eval]
    erw [U.dagger_comp, U.toMonoidalUnitaryStructure.dagger_whiskerLeft, U.dagger_rightUnitor_inv,
        dagger_cupMap h,
      Linear.comp_smul]
    rfl
  | cap e =>
    have key : upwardWeight a (Slice.tgt (⟨l, .cap e, r⟩ : Slice κ (NoCoupon κ))) /
        upwardWeight a (Slice.src (⟨l, .cap e, r⟩ : Slice κ (NoCoupon κ))) = (a e.1)⁻¹ := by
      rw [div_eq_iff (hw _)]
      have := h.ne_zero e.1
      obtain ⟨c, _ | _⟩ := e <;>
        simp [Slice.src, Slice.tgt, Generator.src, Generator.tgt, upwardWeight, TangleEnd.flip] <;>
        field_simp
    rw [key]
    erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
    refine (dagger_padEnds l r _).trans (Eq.trans ?_ (padEnds_smul l r _ _))
    refine congrArg (padEnds F l r) ?_
    simp only [Generator.eval]
    erw [U.dagger_comp, U.toMonoidalUnitaryStructure.dagger_whiskerLeft, U.dagger_rightUnitor,
        dagger_capMap h,
      Linear.smul_comp]
    rfl

/-- The adjoint of the morphism of a path is a multiple of that of the path upside down. -/
theorem dagger_evalPath : ∀ {s t : List (TangleEnd κ)} (w : List (Slice κ (NoCoupon κ)))
    (hp : IsPath s w t), U.dagger (evalPath F (noCouponMap F) w hp) =
      (upwardWeight a t / upwardWeight a s) •
        evalPath F (noCouponMap F) (w.reverse.map Slice.upsideDown) hp.upsideDown
  | s, t, [], hp => by
    obtain rfl : s = t := hp
    rw [div_self (upwardWeight_ne_zero h.ne_zero s), one_smul]
    exact U.toMonoidalUnitaryStructure.dagger_id' _
  | s, t, x :: w, hp => by
    obtain ⟨rfl, hp'⟩ := hp
    have hx : IsPath x.tgt [x.upsideDown] x.src := ⟨x.src_upsideDown, x.tgt_upsideDown⟩
    have hsplit : evalPath F (noCouponMap F) ((x :: w).reverse.map Slice.upsideDown)
          (IsPath.upsideDown (w := x :: w) ⟨rfl, hp'⟩) =
        evalPath F (noCouponMap F) (w.reverse.map Slice.upsideDown) hp'.upsideDown ≫
          evalPath F (noCouponMap F) [x.upsideDown] hx := by
      rw [← evalPath_append F (noCouponMap F) hp'.upsideDown hx (hp'.upsideDown.append hx)]
      exact eq_of_heq (evalPath_heq F _ rfl rfl (by simp) _ _)
    rw [hsplit]
    show U.dagger (eqToHom _ ≫ x.eval F _ ≫ evalPath F _ w hp') = _
    rw [eqToHom_refl, Category.id_comp, U.dagger_comp, dagger_evalPath w hp', dagger_sliceEval h,
      Linear.smul_comp, Linear.comp_smul, smul_smul,
      div_mul_div_cancel₀ (upwardWeight_ne_zero h.ne_zero _)]
    rfl

/-- In a closed diagram the multiples cancel: the adjoint of its morphism is that of the diagram
upside down. -/
theorem dagger_eval_closed (d : SlicedTangle κ (NoCoupon κ) [] []) :
    U.dagger (d.eval F (noCouponMap F)) = d.upsideDown.eval F (noCouponMap F) := by
  have := dagger_evalPath h d.slices d.isPath
  rw [div_self (upwardWeight_ne_zero h.ne_zero []), one_smul] at this
  exact this

/-- In a closed diagram the scalar of the diagram upside down is the conjugate. -/
theorem endScalar_eval_upsideDown [HasScalarEnd_o ℂ (𝟙_ C)]
    (d : SlicedTangle κ (NoCoupon κ) [] []) :
    endScalar ℂ (X := 𝟙_ C) (d.upsideDown.eval F (noCouponMap F)) =
      conj (endScalar ℂ (X := 𝟙_ C) (d.eval F (noCouponMap F))) := by
  refine endScalar_eq_iff.2 ?_
  rw [← dagger_eval_closed h d]
  refine (congrArg U.dagger (endScalar_smul_id (k := ℂ) (X := 𝟙_ C)
    (d.eval F (noCouponMap F))).symm).trans ?_
  exact (U.dagger_smul _ _).trans (congrArg _ (U.toMonoidalUnitaryStructure.dagger_id' _))

end SlicedTangle

end Canon
