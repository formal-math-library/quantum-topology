import Canon.PlanarAlgebra.AnnularTL.Affine
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Elementary
import Mathlib.Algebra.Module.Submodule.RestrictScalars
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Cell modules of the affine Temperley–Lieb algebras

For a number `t` of curves joining the two circles and a nonzero scalar `z`, the cell module
`W_{t,z}(n)` is spanned by the diagrams from `t` to `n` points in which all `t` inner points are
joined to the outer circle and which have no closed curve. For `t ≥ 1` turning the inner circle by
one point multiplies by `z`; for `t = 0` a closed curve around the hole is worth `z + z⁻¹`.

## Main definitions

* `AnnularTL.CellDiagram t n`: the diagrams that span the cell module.
* `AnnularTL.CellModule t z n`: the space `W_{t,z}(n)`, with `AnnularTL.CellModule.classOf`.
* `AnnularTL.CellModule.act`: the operator of a diagram between cell modules.
* `AnnularTL.CellModule.rep`: the action of the affine Temperley–Lieb algebra.
-/

namespace AnnularTL

namespace Diagram

variable {n p : ℕ}

/-- The diagram without its closed curves around the hole. -/
def deleteLoops (D : Diagram n p) : Diagram n p :=
  { D with loops := 0, loops_eq_zero := fun _ _ => rfl }

end Diagram

/-- The diagrams from `t` to `n` points with all `t` inner points joined to the outer circle and
without closed curves.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2) -/
@[ext]
structure CellDiagram (t n : ℕ) : Type where
  /-- The underlying diagram. -/
  diagram : Diagram t n
  throughCount_eq : diagram.throughCount = t
  loops_eq : diagram.loops = 0

/-- The relations of the cell module: for `t ≥ 1`, the span of `D ∘ ρ - z • D`, where `ρ` joins
the inner point `j` to the outer point `j + 1`; for `t = 0` there are none.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2) -/
noncomputable def cellRelations (t : ℕ) (z : ℂˣ) (n : ℕ) : Submodule ℂ (CellDiagram t n →₀ ℂ) :=
  Submodule.span ℂ {v | 0 < t ∧ ∃ D D' : CellDiagram t n,
    D'.diagram = D.diagram.comp (Diagram.rotation t 1) ∧
      v = Finsupp.single D' 1 - (z : ℂ) • Finsupp.single D 1}

/-- The Graham–Lehrer cell module `W_{t,z}(n)`: combinations of the diagrams from `t` to `n`
points with `t` curves joining the circles and no closed curve, modulo `D ∘ ρ = z • D` when
`t ≥ 1`, the rotation `ρ` joining the inner point `j` to the outer point `j + 1`. This is the
space; the algebra acts on it by `CellModule.act` and `CellModule.rep`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2)
Convention: unless `t ≤ n` have the same parity there is no such diagram and the module is zero. -/
abbrev CellModule (t : ℕ) (z : ℂˣ) (n : ℕ) : Type :=
  (CellDiagram t n →₀ ℂ) ⧸ cellRelations t z n

namespace CellModule

variable {t n p : ℕ} {z : ℂˣ}

/-- The class of a diagram in the cell module.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2) -/
noncomputable def classOf (z : ℂˣ) (D : CellDiagram t n) : CellModule t z n :=
  Submodule.Quotient.mk (Finsupp.single D 1)

/-- All inner points stay joined to the outer circle when the inner circle is turned. -/
theorem throughCount_shiftInner_iff (c : ℤ) (D : Diagram t n) :
    (D.shiftInner c).throughCount = t ↔ D.throughCount = t := by
  rw [Diagram.throughCount_eq_iff, Diagram.throughCount_eq_iff]
  have e : ∀ x, ((D.shiftInner c).arc (Sum.inl x)).isRight =
      (D.arc (Sum.inl (x.shift c))).isRight := fun x => by
    show ((D.arc (Sum.inl (x.shift c))).shiftInner (-c)).isRight = _
    rcases D.arc (Sum.inl (x.shift c)) with y | y <;> rfl
  refine ⟨fun h x => ?_, fun h x => (e x).trans (h _)⟩
  have := h (x.shift (-c))
  rwa [e, Point.shift_shift, neg_add_cancel, Point.shift_zero] at this

/-- An inner point that returns to the inner circle still does so after gluing outside. -/
theorem throughCount_of_comp (a : Diagram n p) (D : Diagram t n)
    (h : (a.comp D).throughCount = t) : D.throughCount = t := by
  rw [Diagram.throughCount_eq_iff] at h ⊢
  intro x
  rcases hx : D.arc (Sum.inl x) with y | y
  · have := h x
    rw [show (a.comp D).arc (Sum.inl x) = Gluing.arc a D (Sum.inl x) from rfl, Gluing.arc,
      show Gluing.start a D (Sum.inl x) = Sum.inl (Sum.inl y) by simp [Gluing.start, hx],
      Gluing.walk_inl] at this
    simp at this
  · rfl

open scoped Classical in
/-- The value in the cell module of any diagram from `t` to `n` points: each closed curve is
worth `z + z⁻¹`, and a diagram with fewer than `t` curves joining the circles is zero. -/
noncomputable def value (z : ℂˣ) (D : Diagram t n) : CellModule t z n :=
  if h : D.throughCount = t then
    ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.loops • classOf z ⟨D.deleteLoops, h, rfl⟩
  else 0

theorem value_coe (D : CellDiagram t n) : value z D.diagram = classOf z D := by
  obtain ⟨D, h, h0⟩ := D
  have h1 : ((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.loops = 1 := by simp [h0]
  rw [value, dif_pos h]
  exact (congrArg (· • classOf z _) h1).trans ((one_smul ℂ _).trans
    (congrArg (classOf z) (CellDiagram.ext (Diagram.ext rfl h0.symm))))

/-- Turning the inner circle by one point multiplies by `z`. -/
theorem value_shiftInner (ht : 0 < t) (D : Diagram t n) :
    value z (D.shiftInner 1) = (z : ℂ) • value z D := by
  by_cases h : D.throughCount = t
  · have h' := (throughCount_shiftInner_iff 1 D).2 h
    rw [value, dif_pos h', value, dif_pos h, smul_comm]
    refine congrArg (((z : ℂ) + (z⁻¹ : ℂˣ)) ^ D.loops • ·)
      ((Submodule.Quotient.eq _).2 (Submodule.subset_span ⟨ht, _, _, ?_, rfl⟩))
    exact (Diagram.ext rfl rfl :
      (D.shiftInner 1).deleteLoops = D.deleteLoops.shiftInner 1).trans
        (Diagram.comp_rotation _ 1).1.symm
  · rw [value, dif_neg fun h' => h ((throughCount_shiftInner_iff 1 D).1 h'), value, dif_neg h,
      smul_zero]

/-- The image of a diagram under an outer diagram, before passing to the quotient. -/
noncomputable def actFree (δ : ℂ) (z : ℂˣ) (a : Diagram n p) :
    (CellDiagram t n →₀ ℂ) →ₗ[ℂ] CellModule t z p :=
  Finsupp.linearCombination ℂ fun D => δ ^ a.circles D.diagram • value z (a.comp D.diagram)

theorem cellRelations_le_ker (δ : ℂ) (z : ℂˣ) (a : Diagram n p) :
    cellRelations t z n ≤ (actFree δ z a).ker := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨ht, D, D', hD, rfl⟩
  have hc := Diagram.circles_assoc a D.diagram (Diagram.rotation t 1)
  rw [(Diagram.comp_rotation D.diagram 1).2, (Diagram.comp_rotation (a.comp D.diagram) 1).2, zero_add,
    add_zero] at hc
  simp only [SetLike.mem_coe, LinearMap.mem_ker, actFree, map_sub, map_smul,
    Finsupp.linearCombination_single, one_smul]
  rw [hD, hc, ← Diagram.comp_assoc, (Diagram.comp_rotation (a.comp D.diagram) 1).1,
    value_shiftInner ht, smul_comm, sub_self]

/-- The operator of a diagram `a` from `n` to `p` points: it sends the class of `D` to `δ` to the
number of erased circles times the class of `a ∘ D`, to zero if fewer than `t` curves of `a ∘ D`
join the circles, and with each closed curve replaced by the factor `z + z⁻¹`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2) -/
noncomputable def act (δ : ℂ) (z : ℂˣ) (a : Diagram n p) :
    CellModule t z n →ₗ[ℂ] CellModule t z p :=
  (cellRelations t z n).liftQ (actFree δ z a) (cellRelations_le_ker δ z a)

theorem act_classOf (δ : ℂ) (z : ℂˣ) (a : Diagram n p) (D : CellDiagram t n) :
    act δ z a (classOf z D) = δ ^ a.circles D.diagram • value z (a.comp D.diagram) :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) D).trans (one_smul ℂ _)

theorem act_value (δ : ℂ) (z : ℂˣ) (a : Diagram n p) (D : Diagram t n) :
    act δ z a (value z D) = δ ^ a.circles D • value z (a.comp D) := by
  by_cases h : D.throughCount = t
  · rw [value, dif_pos h, map_smul, act_classOf, smul_comm]
    refine congrArg (δ ^ a.circles D • ·) ?_
    by_cases h' : (a.comp D).throughCount = t
    · rw [value, dif_pos (show (a.comp D.deleteLoops).throughCount = t from h'), value,
        dif_pos h', smul_smul, ← pow_add]
      refine congrArg₂ (· • ·) (congrArg (_ ^ ·) ?_) rfl
      show D.loops + (0 + a.loops + Gluing.essentialCircles a D) =
        D.loops + a.loops + Gluing.essentialCircles a D
      omega
    · rw [value, dif_neg (show ¬ (a.comp D.deleteLoops).throughCount = t from h'), value,
        dif_neg h', smul_zero]
  · rw [value, dif_neg h, map_zero, value, dif_neg fun h' => h (throughCount_of_comp a D h'),
      smul_zero]

/-- Two classes of maps on the cell module agree when they agree on the diagrams. -/
theorem hom_ext {M : Type*} [AddCommGroup M] [Module ℂ M] {f g : CellModule t z n →ₗ[ℂ] M}
    (h : ∀ D, f (classOf z D) = g (classOf z D)) : f = g :=
  Submodule.linearMap_qext _ (Finsupp.lhom_ext' fun D => LinearMap.ext_ring (h D))

theorem act_id (δ : ℂ) : (act δ z (Diagram.id n) : Module.End ℂ (CellModule t z n)) = 1 :=
  hom_ext fun D => by
    rw [act_classOf, Diagram.circles_id_left, Diagram.id_comp, pow_zero, one_smul, value_coe]
    rfl

theorem act_comp {s : ℕ} (δ : ℂ) (b : Diagram p s) (a : Diagram n p) :
    (act δ z b).comp (act (t := t) δ z a) = δ ^ b.circles a • act δ z (b.comp a) :=
  hom_ext fun D => by
    rw [LinearMap.comp_apply, act_classOf, map_smul, act_value, LinearMap.smul_apply, act_classOf,
      smul_smul, smul_smul, ← pow_add, ← pow_add, Diagram.circles_assoc, Diagram.comp_assoc]

/-- The operators of the combinations of diagrams from `n` to `n` points. -/
noncomputable def repMap (δ : ℂ) (t : ℕ) (z : ℂˣ) (n : ℕ) :
    AffineTL δ n →ₗ[ℂ] Module.End ℂ (CellModule t z n) :=
  Finsupp.linearCombination ℂ fun a : Diagram n n => act δ z a

theorem repMap_basisDiagram (δ : ℂ) (t : ℕ) (z : ℂˣ) (a : Diagram n n) :
    repMap δ t z n (AffineTL.basisDiagram δ a) = act δ z a :=
  (Finsupp.linearCombination_single ℂ (1 : ℂ) a).trans (one_smul ℂ _)

theorem repMap_one (δ : ℂ) (t : ℕ) (z : ℂˣ) (n : ℕ) : repMap δ t z n 1 = 1 := by
  rw [AffineTL.one_eq, repMap_basisDiagram, act_id]

theorem repMap_mul (δ : ℂ) (t : ℕ) (z : ℂˣ) (n : ℕ) (x y : AffineTL δ n) :
    repMap δ t z n (x * y) = repMap δ t z n x * repMap δ t z n y := by
  induction x using AffineTL.induction with
  | h0 => simp
  | hadd x x' hx hx' => rw [add_mul, map_add, map_add, hx, hx', add_mul]
  | hbasis r a =>
    induction y using AffineTL.induction with
    | h0 => simp
    | hadd y y' hy hy' => rw [mul_add, map_add, map_add, hy, hy', mul_add]
    | hbasis s b =>
      rw [smul_mul_smul_comm, AffineTL.basisDiagram_mul, map_smul, map_smul, map_smul, map_smul,
        smul_mul_smul_comm, repMap_basisDiagram, repMap_basisDiagram, repMap_basisDiagram]
      exact congrArg ((r * s) • ·) (act_comp δ a b).symm

/-- The cell module `W_{t,z}(n)` as a module of the affine Temperley–Lieb algebra `T^a_n`: a
diagram acts by `CellModule.act`.

See more: standard notion (Graham–Lehrer, The representation theory of affine Temperley–Lieb algebras, §2) -/
noncomputable def rep (δ : ℂ) (t : ℕ) (z : ℂˣ) (n : ℕ) :
    AffineTL δ n →ₐ[ℂ] Module.End ℂ (CellModule t z n) :=
  AlgHom.ofLinearMap (repMap δ t z n) (repMap_one δ t z n) (repMap_mul δ t z n)

end CellModule

end AnnularTL
