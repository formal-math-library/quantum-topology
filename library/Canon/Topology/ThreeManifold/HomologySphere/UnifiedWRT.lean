import Canon.Topology.ThreeManifold.HomologySphere.BottomTangle
import Canon.NumberTheory.HabiroRing.PAdic
import Canon.Topology.ThreeManifold.ReshetikhinTuraev.Basic
import Canon.Topology.Knot.ColoredJones.KauffmanBracket
import Mathlib.LinearAlgebra.Matrix.Rank

noncomputable section

open Polynomial Filter Topology Set
open scoped Manifold

def FramedLink.sl2WRT (L : FramedLink (ℝ × ℝ × ℝ))
    (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ))
    (Λ : {Λ // (L.sublink univ).IsLinkingMatrix Λ}) (ζ : CommGroup.torsion ℂˣ)
    (A : {A : ℂˣ // A ^ 4 = (ζ : ℂˣ) ∧ IsPrimitiveRoot (A : ℂ) (4 * orderOf (ζ : ℂˣ))}) : ℂ :=
  if orderOf (ζ : ℂˣ) = 1 then 1 else
    L.reshetikhinTuraev o univ Λ (orderOf (ζ : ℂˣ)) (-A) /
      TuraevViro.eta (orderOf (ζ : ℂˣ)) (A ^ 2) ^
        (1 + (Nat.card L.ι - Matrix.rank (Λ.1.map (Int.cast : ℤ → ℚ))))

structure UnifiedWRTInvariant (o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)) where
  toFun : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible} → HabiroRing
  eval_eq (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) Λ ζ A :
    (HabiroRing.evalRootOfUnity ζ (toFun L) : ℂ) = L.1.sl2WRT o Λ ζ A

namespace HabiroRing

def taylorCoeff (ζ : CommGroup.torsion ℂˣ) (k : ℕ) (f : HabiroRing) :
    Algebra.adjoin ℤ {((ζ : ℂˣ) : ℂ)} :=
  evalRootOfUnity ζ (hasseDeriv k f)

def evalOne : HabiroRing →+* ℤ :=
  (Ideal.Quotient.lift (Ideal.span {qPochhammer ℤ 1}) (evalRingHom 1) fun a ha => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      simp only [qPochhammer, Finset.range_one, Finset.prod_singleton, zero_add, pow_one,
        coe_evalRingHom, eval_mul, eval_sub, eval_one, eval_X, sub_self, mul_zero]).comp
    ((Pi.evalRingHom _ 1).comp (cyclotomicCompletionSubring ℤ).subtype)

def qUnit : HabiroRingˣ :=
  have hu (n : ℕ) : IsUnit (Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n}) X) := by
    obtain ⟨h, hh⟩ := X_dvd_iff.2 (show (qPochhammer ℤ n - 1).coeff 0 = 0 by
      simp only [qPochhammer, coeff_zero_eq_eval_zero, eval_sub, eval_prod, eval_one, eval_pow,
        eval_X, ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
        sub_zero, Finset.prod_const_one, sub_self])
    refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ (-h)) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
    exact Ideal.mem_span_singleton.2 ⟨-1, by linear_combination hh⟩
  (IsUnit.of_mul_eq_one (a := toCyclotomicCompletion ℤ X)
    ⟨fun n => ((hu n).unit⁻¹ : _), fun m n hmn => by
      obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective
        (((hu n).unit⁻¹ : _) : ℤ[X] ⧸ Ideal.span {qPochhammer ℤ n})
      refine Units.eq_inv_of_mul_eq_one_left ?_
      beta_reduce
      rw [← hg, Ideal.Quotient.factor_mk, IsUnit.unit_spec, ← map_mul,
        ← map_one (Ideal.Quotient.mk _), Ideal.Quotient.eq]
      refine Ideal.span_singleton_le_span_singleton.2 (Finset.prod_dvd_prod_of_subset _ _ _
        (Finset.range_subset_range.2 hmn)) (Ideal.Quotient.eq.1 ?_)
      have e : Ideal.Quotient.mk (Ideal.span {qPochhammer ℤ n}) (X * g) =
          Ideal.Quotient.mk _ 1 := by
        rw [map_mul, hg, map_one]; exact (hu n).mul_val_inv
      exact e⟩
    (Subtype.ext (funext fun n => (hu n).mul_val_inv))).unit

def ohtsukiNormalize (f : HabiroRing) : HabiroRing :=
  ((qUnit ^ (-evalOne (hasseDeriv 1 f)) : HabiroRingˣ) : HabiroRing) * f

end HabiroRing

namespace UnifiedWRTInvariant

variable {o : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ × ℝ) (ℝ × ℝ × ℝ)} (J : UnifiedWRTInvariant o) (p : ℕ)
    [Fact p.Prime]

def modP (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) :
    galoisEquivariantFun (ZMod p) (AlgebraicClosure (ZMod p)) :=
  evalAlgClosureUnits p ℤ (J.toFun L)

def modPAt (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (x : (AlgebraicClosure (ZMod p))ˣ) : AlgebraicClosure (ZMod p) :=
  (J.modP p L : (AlgebraicClosure (ZMod p))ˣ → AlgebraicClosure (ZMod p)) x

def padic (hU : ∀ x : (𝓞_ℂ_[p])ˣ, Tendsto (fun n => (Ideal.span
      {aeval (x : 𝓞_ℂ_[p]) (qPochhammer ℤ n)} : Set 𝓞_ℂ_[p])) atTop (𝓝 0).smallSets)
    (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) : (𝓞_ℂ_[p])ˣ → 𝓞_ℂ_[p] :=
  HabiroRing.evalUnitCircle p hU (J.toFun L)

def padicRat (hU : ∀ x : ℚ, p.Coprime (x.num.natAbs * x.den) → Tendsto (fun n => (Ideal.span
      {aeval ((x.num : ℤ_[p]) * (x.den : ℤ_[p]).inv) (qPochhammer ℤ n)} : Set ℤ_[p])) atTop
      (𝓝 0).smallSets)
    (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible})
    (x : {x : ℚ // p.Coprime (x.num.natAbs * x.den)}) : ℤ_[p] :=
  HabiroRing.continuousEval _ (hU x.1 x.2) (J.toFun L)

end UnifiedWRTInvariant

structure UnifiedLieWRTInvariant
    (τ : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible} → CommGroup.torsion ℂˣ → Option ℂ) where
  toFun : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible} → HabiroRing
  eval_eq (L : {L : FramedLink (ℝ × ℝ × ℝ) // L.IsAdmissible}) (ζ : CommGroup.torsion ℂˣ) (z : ℂ) :
    τ L ζ = some z → (HabiroRing.evalRootOfUnity ζ (toFun L) : ℂ) = z
