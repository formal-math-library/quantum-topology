import Canon.Lemmas.FurtherTheory.CellModuleDimension
import Canon.PlanarAlgebra.AnnularTL.Affine.Sanity
import Canon.PlanarAlgebra.AnnularTL.CellModule
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Tests of the cell modules

The cell module has dimension `(t + 2 k).choose k` on `t + 2 k` points. With as many curves as
points it is a line on which the rotation is `z` and a returning curve is zero, so the module
determines `z`; with no curve joining the circles it is free on the diagrams without closed curves,
a closed curve around the hole being `z + z⁻¹` and one bounding a disc `δ`, and `z⁻¹` gives an
isomorphic module.
-/

namespace AnnularTL.CellModuleSanity

open Sum CellModule AffineTLSanity

variable {δ : ℂ} {z : ℂˣ} {t n : ℕ}

/-- The radial diagram as a spanning diagram. -/
def radial (t : ℕ) : CellDiagram t t :=
  ⟨Diagram.id t, by simp [Diagram.throughCount, Diagram.id], rfl⟩

/-- Turning the inner circle by `c` points multiplies by `z ^ c`. -/
theorem value_shiftInner_zpow (ht : 0 < t) (D : Diagram t n) (c : ℤ) :
    value z (D.shiftInner c) = ((z ^ c : ℂˣ) : ℂ) • value z D := by
  induction c using Int.induction_on with
  | zero => simp [(DiagramSanity.shiftInner_add D 0 0).2]
  | succ c ih =>
    rw [← (DiagramSanity.shiftInner_add D c 1).1, value_shiftInner ht, ih, smul_smul, zpow_add_one,
      Units.val_mul, mul_comm]
  | pred c ih =>
    have h := value_shiftInner (z := z) ht (D.shiftInner (-c - 1))
    rw [(DiagramSanity.shiftInner_add D (-c - 1) 1).1, sub_add_cancel, ih] at h
    refine smul_right_injective _ z.ne_zero (h.symm.trans ?_)
    show _ = (z : ℂ) • ((z ^ (-(c : ℤ) - 1) : ℂˣ) : ℂ) • value z D
    rw [smul_smul, ← Units.val_mul, ← zpow_one_add, add_sub_cancel]

/-- Where the curve at the inner point `0` ends, as a number. -/
def turn (t : ℕ) [NeZero t] (D : CellDiagram t t) : ℤ :=
  Sum.elim (fun _ => 0) Point.pos (D.diagram.arc (inl (0, 0)))

/-- The functional `D ↦ z ^ turn D` on the cell module with as many curves as points. -/
noncomputable def turnPower (z : ℂˣ) (t : ℕ) [NeZero t] : CellModule t z t →ₗ[ℂ] ℂ :=
  (cellRelations t z t).liftQ
    (Finsupp.linearCombination ℂ fun D => ((z ^ turn t D : ℂˣ) : ℂ)) (by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨-, D, D', hD, rfl⟩
      obtain ⟨c, hc⟩ := D.diagram.exists_eq_rotation (NeZero.pos t) D.throughCount_eq
      have h1 : turn t D = c := by
        rw [turn, hc, Diagram.rotation_arc_inl, Sum.elim_inr, Point.pos_shift]
        simp [Point.pos]
      have h2 : turn t D' = c + 1 := by
        rw [turn, hD, hc, (Diagram.rotation_comp_rotation 1 c).1, Diagram.rotation_arc_inl,
          Sum.elim_inr, Point.pos_shift]
        simp [Point.pos]
      simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_smul,
        Finsupp.linearCombination_single, smul_eq_mul, h1, h2, zpow_add_one, Units.val_mul]
      ring)

/-- The class of the radial diagram is not zero. -/
theorem classOf_radial_ne_zero (z : ℂˣ) (t : ℕ) [NeZero t] : classOf z (radial t) ≠ 0 := by
  intro h
  have h' := congrArg (turnPower z t) h
  simp [turnPower, classOf, turn, radial, Diagram.id, Point.pos] at h'

/-- The rotation multiplies the generator by `z`, and its inverse by `z⁻¹`. -/
theorem rotation_radial (ht : 0 < t) :
    rep δ t z t (AffineTL.basisDiagram δ (Diagram.rotation t 1)) (classOf z (radial t)) =
        (z : ℂ) • classOf z (radial t) ∧
      rep δ t z t (AffineTL.basisDiagram δ (Diagram.rotation t (-1))) (classOf z (radial t)) =
        ((z⁻¹ : ℂˣ) : ℂ) • classOf z (radial t) := by
  have key : ∀ c, rep δ t z t (AffineTL.basisDiagram δ (Diagram.rotation t c))
      (classOf z (radial t)) = ((z ^ c : ℂˣ) : ℂ) • classOf z (radial t) := fun c => by
    show repMap δ t z t (AffineTL.basisDiagram δ _) _ = _
    rw [repMap_basisDiagram, act_classOf,
      show (radial t).diagram = Diagram.id t from rfl, Diagram.circles_id_right, pow_zero, one_smul,
      Diagram.comp_id, Diagram.rotation, value_shiftInner_zpow ht]
    exact congrArg (_ • ·) (value_coe (radial t))
  exact ⟨by simpa using key 1, by simpa using key (-1)⟩

/-- With as many curves as points the cell module is a line. -/
theorem finrank_cellModule_self (z : ℂˣ) (t : ℕ) [NeZero t] :
    Module.finrank ℂ (CellModule t z t) = 1 := by
  refine finrank_eq_one (classOf z (radial t)) (classOf_radial_ne_zero z t) fun w => ?_
  suffices h : w ∈ Submodule.span ℂ {classOf z (radial t)} from Submodule.mem_span_singleton.1 h
  obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ w
  induction f using Finsupp.induction_linear with
  | zero => exact Submodule.zero_mem _
  | add f g hf hg => exact Submodule.add_mem _ hf hg
  | single D r =>
    obtain ⟨c, hc⟩ := D.diagram.exists_eq_rotation (NeZero.pos t) D.throughCount_eq
    have h : classOf z D = ((z ^ c : ℂˣ) : ℂ) • classOf z (radial t) := by
      rw [← value_coe, hc, Diagram.rotation, value_shiftInner_zpow (NeZero.pos t)]
      exact congrArg (_ • ·) (value_coe (radial t))
    have e : (Submodule.Quotient.mk (Finsupp.single D r) : CellModule t z t) = r • classOf z D :=
      (congrArg Submodule.Quotient.mk (Finsupp.smul_single_one D r).symm).trans rfl
    exact e ▸ Submodule.smul_mem _ r
      (h ▸ Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))

/-- The rotation as a spanning diagram. -/
def turned (t : ℕ) [NeZero t] : CellDiagram t t :=
  ⟨Diagram.rotation t 1, (throughCount_shiftInner_iff 1 _).2 (radial t).throughCount_eq, rfl⟩

/-- The rotation minus `z` times the radial diagram is a relation; the radial diagram is none, and
neither is the rotation minus a multiple other than `z` of the radial diagram. -/
theorem mem_cellRelations_iff (z : ℂˣ) (t : ℕ) [NeZero t] (r : ℂ) :
    Finsupp.single (turned t) 1 - r • Finsupp.single (radial t) 1 ∈ cellRelations t z t ↔
      r = z := by
  constructor
  · intro h
    have h' : turnPower z t (Submodule.Quotient.mk (Finsupp.single (turned t) 1 -
        r • Finsupp.single (radial t) 1)) = 0 := by
      rw [(Submodule.Quotient.mk_eq_zero _).2 h, map_zero]
    have h1 : turn t (turned t) = 1 := by
      rw [turn, turned, Diagram.rotation_arc_inl, Sum.elim_inr, Point.pos_shift]
      simp [Point.pos]
    have h2 : turn t (radial t) = 0 := by simp [turn, radial, Diagram.id, Point.pos]
    simp [turnPower, h1, h2, sub_eq_zero] at h'
    exact h'.symm
  · rintro rfl
    refine Submodule.subset_span ⟨NeZero.pos t, radial t, turned t, ?_, rfl⟩
    exact (Diagram.comp_rotation (Diagram.id t) 1).1.symm

/-- At `z = 1` the rotation and the radial diagram have the same class. -/
theorem classOf_turned_one (t : ℕ) [NeZero t] : classOf 1 (turned t) = classOf 1 (radial t) :=
  (Submodule.Quotient.eq _).2 <| by simpa using (mem_cellRelations_iff 1 t 1).2 rfl

/-- A curve returning to the inner circle is zero: the cap and cup kills `W_{2,z}(2)`. -/
theorem capCup_radial :
    rep δ 2 z 2 (AffineTL.basisDiagram δ capCup) (classOf z (radial 2)) = 0 := by
  show repMap δ 2 z 2 (AffineTL.basisDiagram δ capCup) _ = 0
  rw [repMap_basisDiagram, act_classOf, value, dif_neg, smul_zero]
  rw [show (radial 2).diagram = Diagram.id 2 from rfl, Diagram.comp_id]
  decide

/-- Without curves joining the circles there are no relations. -/
theorem cellRelations_zero : cellRelations 0 z n = ⊥ := by
  rw [cellRelations, Submodule.span_eq_bot]
  rintro v ⟨h, -⟩
  omega

/-- The cup, and the cup turned by one point. -/
def cupA : CellDiagram 0 2 :=
  ⟨DiagramSanity.cup, by decide, rfl⟩

/-- The cup from the point `1` to the point `2`. -/
def cupB : CellDiagram 0 2 :=
  ⟨(DiagramSanity.cup.adjoint.shiftInner 1).adjoint, by decide, rfl⟩

/-- The two cups are independent in `W_{0,z}(2)`. -/
theorem cups_independent (r s : ℂ) (h : r • classOf z cupA + s • classOf z cupB = 0) :
    r = 0 ∧ s = 0 := by
  have hne : cupA ≠ cupB := fun e => by
    have := congrArg (fun D : CellDiagram 0 2 => D.diagram.arc (inr (0, 0))) e
    revert this; decide
  simp only [classOf, ← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero, cellRelations_zero, Submodule.mem_bot] at h
  have h1 := congrArg (fun f => f cupA) h
  have h2 := congrArg (fun f => f cupB) h
  simp [hne, Ne.symm hne] at h1 h2
  exact ⟨h1, h2⟩

/-- Composing the cup and cap with a cup: the same cup gives `δ`, the turned one `z + z⁻¹`. -/
theorem capCup_cups :
    rep δ 0 z 2 (AffineTL.basisDiagram δ capCup) (classOf z cupA) = δ • classOf z cupA ∧
      rep δ 0 z 2 (AffineTL.basisDiagram δ capCup) (classOf z cupB) =
        ((z : ℂ) + (z⁻¹ : ℂˣ)) • classOf z cupA := by
  have hA : DiagramSanity.cup.adjoint.comp cupA.diagram = Diagram.concentric 0 :=
    Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) (by decide)
  have hB : DiagramSanity.cup.adjoint.comp cupB.diagram = Diagram.concentric 1 :=
    Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) (by decide)
  constructor
  all_goals
    show repMap δ 0 z 2 (AffineTL.basisDiagram δ capCup) _ = _
    rw [repMap_basisDiagram, act_classOf]
  · rw [show capCup.circles cupA.diagram = 1 by decide, pow_one,
      show capCup.comp cupA.diagram = cupA.diagram by
        rw [capCup, Diagram.comp_assoc, hA]
        exact Diagram.comp_concentric_eq rfl rfl,
      value_coe]
  · rw [show capCup.circles cupB.diagram = 0 by decide, pow_zero, one_smul, value,
      dif_pos (show (capCup.comp cupB.diagram).throughCount = 0 by decide),
      show (capCup.comp cupB.diagram).loops = 1 by decide, pow_one]
    refine congrArg (_ • classOf z ·) (CellDiagram.ext (Diagram.ext ?_ rfl))
    show (capCup.comp cupB.diagram).arc = cupA.diagram.arc
    rw [capCup, Diagram.comp_assoc, hB]
    exact (Diagram.comp_concentric _ 1).1

/-- A closed curve around the hole acts on `W_{0,z}(0)` as `z + z⁻¹`. -/
theorem concentric_act (e : ℕ) :
    rep δ 0 z 0 (AffineTL.basisDiagram δ (Diagram.concentric e)) (classOf z (radial 0)) =
      ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ e • classOf z (radial 0) := by
  show repMap δ 0 z 0 (AffineTL.basisDiagram δ _) _ = _
  rw [repMap_basisDiagram, act_classOf, show (radial 0).diagram = Diagram.id 0 from rfl,
    Diagram.circles_id_right, Diagram.comp_id, pow_zero, one_smul, value,
    dif_pos (show (Diagram.concentric e).throughCount = 0 from rfl)]
  exact congrArg (_ • classOf z ·)
    (CellDiagram.ext (Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl))

/-- A diagram with closed curves is not among the spanning diagrams. -/
theorem no_concentric_cellDiagram (D : CellDiagram 0 0) : D.diagram ≠ Diagram.concentric 1 :=
  fun h => Nat.zero_ne_one (D.loops_eq.symm.trans (congrArg Diagram.loops h))

/-- The operators between cell modules of different sizes: the cup takes the generator to itself
as a diagram, the cap takes the two cups to `δ` and to `z + z⁻¹` times the generator, and
composites carry their `δ`. -/
theorem act_cups :
    act δ z DiagramSanity.cup (classOf z (radial 0)) = classOf z cupA ∧
      act δ z DiagramSanity.cup.adjoint (classOf z cupA) = δ • classOf z (radial 0) ∧
      act δ z DiagramSanity.cup.adjoint (classOf z cupB) =
        ((z : ℂ) + (z⁻¹ : ℂˣ)) • classOf z (radial 0) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [act_classOf]
  · rw [show (radial 0).diagram = Diagram.id 0 from rfl, Diagram.circles_id_right, Diagram.comp_id,
      pow_zero, one_smul]
    exact value_coe cupA
  all_goals
    rw [value, dif_pos (by decide)]
  · rw [show DiagramSanity.cup.adjoint.circles cupA.diagram = 1 by decide,
      show (DiagramSanity.cup.adjoint.comp cupA.diagram).loops = 0 by decide, pow_zero, one_smul, pow_one]
    exact congrArg (δ • classOf z ·)
      (CellDiagram.ext (Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl))
  · rw [show DiagramSanity.cup.adjoint.circles cupB.diagram = 0 by decide,
      show (DiagramSanity.cup.adjoint.comp cupB.diagram).loops = 1 by decide, pow_zero, one_smul, pow_one]
    exact congrArg (_ • classOf z ·)
      (CellDiagram.ext (Diagram.ext (funext fun x => by rcases x with x | x <;> exact x.2.elim0) rfl))

/-- The cell module has dimension `(t + 2 k).choose k` on `t + 2 k` points. -/
theorem finrank_cellModule (z : ℂˣ) (t k : ℕ) :
    Module.finrank ℂ (CellModule t z (t + 2 * k)) = (t + 2 * k).choose k :=
  FurtherTheory.finrank_cellModule z t k

/-- A spanning diagram leaves an even number of outer points to the returning curves. -/
theorem exists_eq_add_two_mul (D : CellDiagram t n) : ∃ k, n = t + 2 * k := by
  have hw := Winding.isPartial_wind D.diagram
  have hr : ∀ j, ∃ i q, Winding.wind D.diagram (inl j) = (inr i, q) := fun j => by
    obtain ⟨y, hy⟩ := Sum.isRight_iff.1
      ((Diagram.throughCount_eq_iff D.diagram).1 D.throughCount_eq (0, j))
    exact ⟨y.2, y.1, by rw [Winding.wind]; exact congrArg Winding.split hy⟩
  choose i q h using hr
  have hi : Function.Injective i := fun a b e => by
    have ha := congrArg Prod.fst (hw.symm (inl a))
    have hb := congrArg Prod.fst (hw.symm (inl b))
    rw [h] at ha hb
    dsimp only at ha hb
    rw [e] at ha
    exact Sum.inl_injective (ha.symm.trans hb)
  have h1 := Fintype.card_le_of_injective i hi
  have h2 : ∑ _x : Fin t ⊕ Fin n, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun x _ => (Winding.wind D.diagram x).1) (fun _ _ => by decide)
      (fun x _ _ h => (hw.fixed x).1 h) (fun _ _ => Finset.mem_univ _)
      (fun x _ => congrArg Prod.fst (hw.symm x))
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, nsmul_eq_mul,
    mul_one, ZMod.natCast_eq_zero_iff_even] at h1 h2
  obtain ⟨m, hm⟩ := h2
  exact ⟨m - t, by omega⟩

/-- There is no room for two curves to a circle without points. -/
theorem subsingleton_two_zero : Subsingleton (CellModule 2 z 0) := by
  have : IsEmpty (CellDiagram 2 0) := ⟨fun D => by
    obtain ⟨y, -⟩ := Sum.isRight_iff.1 ((Diagram.throughCount_eq_iff D.diagram).1 D.throughCount_eq (0, 0))
    exact y.2.elim0⟩
  refine ⟨fun a b => ?_⟩
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Subsingleton.elim a b]

/-- The scalar `z` is determined by the module: a linear bijection from `W_{t,z}(t)` to
`W_{t,w}(t)` that commutes with the algebra forces `z = w` when `t ≥ 1`. -/
theorem eq_of_equiv {w : ℂˣ} [NeZero t] (f : CellModule t z t ≃ₗ[ℂ] CellModule t w t)
    (hf : ∀ a x, f (rep δ t z t a x) = rep δ t w t a (f x)) : z = w := by
  have hw : ∀ x : CellModule t w t,
      rep δ t w t (AffineTL.basisDiagram δ (Diagram.rotation t 1)) x = (w : ℂ) • x := fun x => by
    obtain ⟨c, rfl⟩ := exists_smul_eq_of_finrank_eq_one (finrank_cellModule_self w t)
      (classOf_radial_ne_zero w t) x
    rw [map_smul, (rotation_radial (NeZero.pos t)).1, smul_comm]
  have h := hf (AffineTL.basisDiagram δ (Diagram.rotation t 1)) (classOf z (radial t))
  rw [(rotation_radial (NeZero.pos t)).1, map_smul, hw] at h
  refine Units.ext (smul_left_injective ℂ (fun h0 => classOf_radial_ne_zero z t ?_) h)
  exact f.injective (h0.trans (map_zero f).symm)

/-- Without curves joining the circles `z` and `z⁻¹` give isomorphic modules, the diagrams going
to themselves. -/
theorem exists_equiv_inv (δ : ℂ) (z : ℂˣ) (n : ℕ) :
    ∃ f : CellModule 0 z n ≃ₗ[ℂ] CellModule 0 z⁻¹ n,
      (∀ D, f (classOf z D) = classOf z⁻¹ D) ∧
        ∀ a x, f (rep δ 0 z n a x) = rep δ 0 z⁻¹ n a (f x) := by
  let f : CellModule 0 z n ≃ₗ[ℂ] CellModule 0 z⁻¹ n :=
    Submodule.quotEquivOfEq _ _ (cellRelations_zero.trans cellRelations_zero.symm)
  have hf : ∀ D, f (classOf z D) = classOf z⁻¹ D := fun D => rfl
  have hv : ∀ D : Diagram 0 n, f (value z D) = value z⁻¹ D := fun D => by
    have h : D.throughCount = 0 :=
      Nat.le_zero.1 ((Finset.card_filter_le _ _).trans (by simp))
    rw [value, value, dif_pos h, dif_pos h, map_smul, hf, inv_inv, add_comm]
  refine ⟨f, hf, fun a x => ?_⟩
  induction a using AffineTL.induction with
  | h0 => simp
  | hadd a b ha hb => rw [map_add, map_add, LinearMap.add_apply, map_add, ha, hb]; rfl
  | hbasis r a =>
    have h : (f : CellModule 0 z n →ₗ[ℂ] CellModule 0 z⁻¹ n) ∘ₗ act δ z a =
        act δ z⁻¹ a ∘ₗ f := hom_ext fun D => by
      rw [LinearMap.comp_apply, LinearMap.comp_apply, act_classOf]
      show f _ = act δ z⁻¹ a (f (classOf z D))
      rw [map_smul, hv, hf, act_classOf]
    rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, map_smul]
    show r • f (repMap δ 0 z n (AffineTL.basisDiagram δ a) x) =
      r • repMap δ 0 z⁻¹ n (AffineTL.basisDiagram δ a) (f x)
    rw [repMap_basisDiagram, repMap_basisDiagram]
    exact congrArg (r • ·) (LinearMap.congr_fun h x)

end AnnularTL.CellModuleSanity
