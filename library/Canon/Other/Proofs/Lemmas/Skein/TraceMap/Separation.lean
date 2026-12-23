import Canon.Other.Proofs.Lemmas.Algebra.AffinePoints
import Canon.Other.Proofs.Lemmas.Skein.ClosedSurfaceBase.Commutative
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.AlgebraPoints
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.GroupTheory.Finiteness
import Mathlib.RingTheory.Localization.FractionRing

/-!
# Representations separate a reduced skein algebra at `A = -1`

Over an algebraically closed field `k` a non-zero element of a reduced skein algebra at `A = -1`
of a surface with finitely generated fundamental group has a non-zero trace for some
representation in `SL(2, k)`.

Outside a prime ideal the element has a non-zero value at a point over a larger field, which is
the trace of a representation over a finitely generated subalgebra, and that algebra has a point
over `k` at which the value stays non-zero.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon

open Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F] [PathConnectedSpace F] {x : F}

namespace Skein

/-- A map of coefficient rings commutes with the trace homomorphisms. -/
theorem traceHom_map {S R R' : Type*} [CommRing S] [CommRing R] [CommRing R'] [Algebra S R]
    [Algebra S R'] (φ : R →ₐ[S] R') (ρ : FundamentalGroup F x →* SL(2, R))
    (o : ManifoldOrientation I F) :
    φ.comp (traceHom ρ o) =
      traceHom ((Matrix.SpecialLinearGroup.map φ.toRingHom).comp ρ) o := by
  refine AlgHom.ext fun u => ?_
  induction u using SkeinAlgebra.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmk c L =>
    have hg : ∀ i, ∃ g : FundamentalGroup F x, LoopRepresents (fun t => (L.curve i t).1) g :=
      fun i => exists_loopRepresents ((thickeningProjection F).comp (curveMap L i))
        ((isCircuit_curveMap L i).periodic.comp Prod.fst) x
    choose g hg using hg
    rw [map_smul, map_smul, AlgHom.comp_apply, traceHom_mk ρ o L g hg, traceHom_mk _ o L g hg,
      map_prod]
    refine congrArg (c • ·) (Finset.prod_congr rfl fun i _ => ?_)
    simp [slTrace, Matrix.trace_fin_two]

end Skein

namespace SkeinAlgebra

/-- A non-zero element of a reduced skein algebra at `A = -1` of a surface with finitely generated
fundamental group has a non-zero trace for some representation. -/
theorem exists_traceHom_ne_zero_of_isReduced {k : Type*} [Field k] [IsAlgClosed k]
    (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F) (x : F)
    [Group.FG (FundamentalGroup F x)] [IsReduced (SkeinAlgebra o k (-1))]
    {u : SkeinAlgebra o k (-1)} (hu : u ≠ 0) :
    ∃ ρ : FundamentalGroup F x →* SL(2, k), traceHom ρ o u ≠ 0 := by
  let _ : CommRing (SkeinAlgebra o k (-1)) :=
    { (inferInstance : Ring (SkeinAlgebra o k (-1))) with
      mul_comm := mul_comm_of_eq_one_or_neg_one hE (.inr rfl) }
  obtain ⟨P, hP, huP⟩ : ∃ P : Ideal (SkeinAlgebra o k (-1)), P.IsPrime ∧ u ∉ P := by
    by_contra! h
    exact hu (IsReduced.eq_zero u (mem_nilradical.1 (by
      rw [nilradical_eq_sInf]; exact (Submodule.mem_sInf).2 fun P hP => h P hP)))
  let K := AlgebraicClosure (FractionRing (SkeinAlgebra o k (-1) ⧸ P))
  let χ : SkeinAlgebra o k (-1) →ₐ[k] K :=
    (IsScalarTower.toAlgHom k (SkeinAlgebra o k (-1) ⧸ P) K).comp (Ideal.Quotient.mkₐ k P)
  have hinj : Function.Injective (algebraMap (SkeinAlgebra o k (-1) ⧸ P) K) := by
    rw [IsScalarTower.algebraMap_eq _ (FractionRing (SkeinAlgebra o k (-1) ⧸ P)) K]
    exact (algebraMap (FractionRing (SkeinAlgebra o k (-1) ⧸ P)) K).injective.comp
      (IsFractionRing.injective _ _)
  have hχu : χ u ≠ 0 := fun h =>
    huP (Ideal.Quotient.eq_zero_iff_mem.1 (hinj (h.trans (map_zero _).symm)))
  obtain ⟨ρ, hρ⟩ := exists_eq_traceHom (x := x) hE χ
  -- the representation lives over a finitely generated algebra
  obtain ⟨s, hs⟩ := Group.FG.out (G := FundamentalGroup F x)
  let D : Subalgebra k K :=
    Algebra.adjoin k (Set.range fun p : s × Fin 2 × Fin 2 => (ρ p.1.1).1 p.2.1 p.2.2)
  have hD : ∀ g a b, (ρ g).1 a b ∈ D := by
    intro g
    have hg : g ∈ Subgroup.closure (s : Set (FundamentalGroup F x)) := hs ▸ Subgroup.mem_top g
    induction hg using Subgroup.closure_induction with
    | mem g hg => exact fun a b => Algebra.subset_adjoin ⟨(⟨g, hg⟩, a, b), rfl⟩
    | one =>
      intro a b
      rw [map_one, Matrix.SpecialLinearGroup.coe_one, Matrix.one_apply]
      split_ifs
      exacts [one_mem D, zero_mem D]
    | mul g h _ _ hg hh =>
      intro a b
      rw [map_mul, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply]
      exact sum_mem fun c _ => mul_mem (hg a c) (hh c b)
    | inv g _ hg =>
      intro a b
      rw [map_inv, Matrix.SpecialLinearGroup.coe_inv, Matrix.adjugate_fin_two]
      fin_cases a <;> fin_cases b <;> simp
      exacts [hg 1 1, neg_mem (hg 0 1), neg_mem (hg 1 0), hg 0 0]
  have : Algebra.FiniteType k D := ⟨(Subalgebra.fg_top _).2
    (Subalgebra.fg_def.2 ⟨_, Set.finite_range _, rfl⟩)⟩
  let lift : FundamentalGroup F x → SL(2, D) := fun g =>
    ⟨Matrix.of fun a b => ⟨(ρ g).1 a b, hD g a b⟩,
      Subtype.ext (by
        refine (D.val.toRingHom.map_det
          (Matrix.of fun a b => (⟨(ρ g).1 a b, hD g a b⟩ : D))).trans
            (.trans ?_ (map_one D.val).symm)
        exact (congrArg Matrix.det
          (show D.val.toRingHom.mapMatrix _ = (ρ g).1 from Matrix.ext fun a b => rfl)).trans
            (ρ g).2)⟩
  have hlift : ∀ g, Matrix.SpecialLinearGroup.map D.val.toRingHom (lift g) = ρ g :=
    fun g => Subtype.ext (Matrix.ext fun a b => rfl)
  have hinj' : Function.Injective (Matrix.SpecialLinearGroup.map (n := Fin 2) D.val.toRingHom) :=
    fun A B h => Subtype.ext (Matrix.ext fun a b =>
      Subtype.ext (congrArg (fun M : SL(2, K) => M.1 a b) h))
  let ρD : FundamentalGroup F x →* SL(2, D) :=
    { toFun := lift
      map_one' := hinj' (by rw [hlift, map_one, map_one])
      map_mul' := fun g h => hinj' (by rw [hlift, map_mul, map_mul, hlift, hlift]) }
  have hcomp : (Matrix.SpecialLinearGroup.map D.val.toRingHom).comp ρD = ρ :=
    MonoidHom.ext hlift
  have hd : traceHom ρD o (S := k) u ≠ 0 := fun h => by
    rw [hρ, ← hcomp, ← traceHom_map, AlgHom.comp_apply, h, map_zero] at hχu
    exact hχu rfl
  obtain ⟨τ, hτ⟩ := exists_algHom_ne_zero (k := k) hd
  exact ⟨(Matrix.SpecialLinearGroup.map τ.toRingHom).comp ρD,
    by rwa [← traceHom_map, AlgHom.comp_apply]⟩

end SkeinAlgebra

end Canon

end
