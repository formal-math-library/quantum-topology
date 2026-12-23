import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpotentSingularity
import Canon.RepresentationTheory.GeometricLanglands.Oper.NilpUniversal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Substitution


noncomputable section

universe u

open scoped PowerSeries LaurentSeries

namespace AlgebraicGeometry

variable {k A : Type u} [CommRing k] [CommRing A] [Algebra k A]

structure SlTwoMiuraOper (c : CurveCoordinate k A) where
  oper : SlTwoOperForm A
  line : Submodule A (Fin 2 → A)
  exists_generator : ∃ v : Fin 2 → A, IsCoprime (v 0) (v 1) ∧ line = Submodule.span A {v}
  horizontal (w : Fin 2 → A) :
    w ∈ line → (fun i => c.deriv (w i)) + Matrix.mulVec oper.form w ∈ line

namespace SlTwoMiuraOper

variable {c : CurveCoordinate k A}

def IsGeneric (m : SlTwoMiuraOper c) : Prop :=
  IsCompl m.line (Submodule.span A {(Pi.single 0 1 : Fin 2 → A)})

def toCartanConnection [Invertible (2 : A)] (m : SlTwoMiuraOper c) (hm : m.IsGeneric) : A :=
  m.oper.form 0 0 - m.oper.form 1 0 *
      (Submodule.projectionOnto _ _ hm (Pi.single 1 1) : Fin 2 → A) 0 -
    ⅟2 * c.deriv (m.oper.form 1 0) * ↑m.oper.isUnit_form.unit⁻¹

variable (c) in
def ofCartan (u : A) : SlTwoMiuraOper c where
  oper :=
    ⟨!![u, 0; 1, -u], by
      simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_neg_cancel], by
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, isUnit_one]⟩
  line := Submodule.span A {(Pi.single 1 1 : Fin 2 → A)}
  exists_generator := ⟨Pi.single 1 1, by
    simpa only [Fin.isValue, ne_eq, zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne,
      Pi.single_eq_same] using isCoprime_one_right, rfl⟩
  horizontal w hw := by
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hw
    have key (z : Fin 2 → A) (hz : z 0 = 0) : z ∈ Submodule.span A {(Pi.single 1 1 : Fin 2 → A)} :=
      Submodule.mem_span_singleton.2 ⟨z 1, funext fun i => by
        fin_cases i <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Pi.smul_apply, ne_eq,
          zero_ne_one, not_false_eq_true, Pi.single_eq_of_ne, Pi.single_eq_same, smul_eq_mul,
          mul_zero, mul_one, hz]⟩
    exact key _ (by
      simp only [Fin.isValue, Pi.smul_apply, smul_eq_mul, Derivation.leibniz, Matrix.cons_mulVec,
        dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, ne_eq, zero_ne_one, not_false_eq_true,
        Pi.single_eq_of_ne, mul_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Pi.single_eq_same, mul_one, zero_mul, add_zero, neg_mul, zero_add, Matrix.empty_mulVec,
        Pi.add_apply, map_zero])

structure Gauge (m m' : SlTwoMiuraOper c) where
  toAdGauge : SlTwoOperForm.AdGauge c m.oper m'.oper
  map_line : m'.line = m.line.map (Matrix.mulVecLin toAdGauge.mat)

variable (c) in
def gaugeSetoid : Setoid (SlTwoMiuraOper c) where
  r m m' := Nonempty (Gauge m m')
  iseqv :=
    ⟨fun m => ⟨⟨SlTwoOperForm.AdGauge.id c m.oper, by
        rw [show (SlTwoOperForm.AdGauge.id c m.oper).mat = 1 from rfl, Matrix.mulVecLin_one,
          Submodule.map_id]⟩⟩,
      fun {m m'} ⟨g⟩ => ⟨⟨g.toAdGauge.symm, by
        rw [show g.toAdGauge.symm.mat = g.toAdGauge.mat⁻¹ from rfl, g.map_line,
          ← Submodule.map_comp, ← Matrix.mulVecLin_mul,
          Matrix.nonsing_inv_mul _ g.toAdGauge.isUnit_det, Matrix.mulVecLin_one,
          Submodule.map_id]⟩⟩,
      fun {m m' m''} ⟨g⟩ ⟨g'⟩ => ⟨⟨g.toAdGauge.comp g'.toAdGauge, by
        rw [show (g.toAdGauge.comp g'.toAdGauge).mat = g'.toAdGauge.mat * g.toAdGauge.mat from rfl,
          g'.map_line, g.map_line, ← Submodule.map_comp, ← Matrix.mulVecLin_mul]⟩⟩⟩

end SlTwoMiuraOper

def PGLTwoMiuraOpers (c : CurveCoordinate k A) : Type u :=
  Quotient (SlTwoMiuraOper.gaugeSetoid c)

def miuraTransformation (u : k⟦X⟧) : PoleOrderOpers k 0 :=
  PoleOrderOpers.mk
    { form := (SlTwoMiuraOper.ofCartan (discCoordinate k) u).oper.form
      trace_form := (SlTwoMiuraOper.ofCartan (discCoordinate k) u).oper.trace_form
      form_one_zero := by
        simp only [SlTwoMiuraOper.ofCartan, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one] }

def miuraTransformationLaurent (u : k⸨X⸩) : Quotient (SlTwoOperForm.laurentGaugeSetoid k) :=
  Quotient.mk _
    ⟨!![u, 0; 1, -u], by
      simp only [Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
        Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, add_neg_cancel], by
      simp only [Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
        Matrix.cons_val_fin_one, Matrix.cons_val_one, isUnit_one]⟩

def miuraTransformationRegSing [Invertible (2 : k)] (u : regSingCartanConnections k k) :
    PoleOrderOpers k 1 :=
  let w : k⟦X⟧ := PowerSeries.mk fun n => (u : k⸨X⸩).coeff ((n : ℤ) - 1)
  PoleOrderOpers.mk
    { form := !![w - PowerSeries.C ⅟2, 0; 1, -(w - PowerSeries.C ⅟2)]
      trace_form := by
        simp only [neg_sub, Matrix.trace_fin_two, Fin.isValue, Matrix.of_apply, Matrix.cons_val',
          Matrix.cons_val_zero, Matrix.cons_val_fin_one, Matrix.cons_val_one, sub_add_sub_cancel,
          sub_self]
      form_one_zero := by
        simp only [neg_sub, Fin.isValue, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
          Matrix.cons_val_fin_one, Matrix.cons_val_one] }

def cartanConnectionCoordChange {k : Type u} [Field k] [Invertible (2 : k)]
    (φ : {φ : k⟦X⟧ // PowerSeries.constantCoeff φ = 0 ∧ PowerSeries.coeff 1 φ ≠ 0})
    (u : k⟦X⟧) : k⟦X⟧ :=
  -⅟(2 : k) • (PowerSeries.derivative k (PowerSeries.derivative k φ.1) *
      (PowerSeries.derivative k φ.1)⁻¹) +
    PowerSeries.derivative k φ.1 * PowerSeries.subst φ.1 u

def cartanConnectionDerOAction [Invertible (2 : k)] (v u : k⟦X⟧) : k⟦X⟧ :=
  PowerSeries.derivative k (v * u) -
    ⅟(2 : k) • PowerSeries.derivative k (PowerSeries.derivative k v)

def operDiscriminant (c : CurveCoordinate k A) (M : Matrix (Fin 2) (Fin 2) A) (v : Fin 2 → A) :
    A :=
  v 0 * (c.deriv (v 1) + M.mulVec v 1) - v 1 * (c.deriv (v 0) + M.mulVec v 0)

def IsGenericOperReduction (c : CurveCoordinate k A) (M : Matrix (Fin 2) (Fin 2) A)
    (L : Submodule A (Fin 2 → A)) : Prop :=
  ∃ v : Fin 2 → A, IsCoprime (v 0) (v 1) ∧ L = Submodule.span A {v} ∧
    operDiscriminant c M v ∈ nonZeroDivisors A

end AlgebraicGeometry
