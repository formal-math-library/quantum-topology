import Canon.Other.Proofs.Lemmas.CharacterVariety.AbelianTrace
import Canon.Other.Proofs.Lemmas.CharacterVariety.RepresentationFunctions
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.Functions
import Canon.Other.Proofs.Lemmas.CharacterVariety.SurfaceRelator.SmallGroups
import Canon.Other.Proofs.Lemmas.Manifold.CompactDomain.FreeGroup
import Canon.Other.Proofs.Lemmas.Manifold.FinitePuncturesGroup
import Canon.Other.Proofs.Lemmas.Skein.TraceMap.Separation
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# A reduced skein algebra at `A = -1` is a domain

Over an algebraically closed field of any characteristic the traces of representations map a
reduced skein algebra at `A = -1` injectively to the polynomial functions on the representations
of the fundamental group, which have no zero divisors for free groups and for the groups of closed
surfaces of genus at least two. For the torus they map it injectively to the group algebra.
-/

noncomputable section

open scoped Manifold ContDiff MatrixGroups
open Module

namespace Canon

open Skein CharacterVariety
open Canon.SurfaceWord (orientableWord)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F]

namespace Skein

variable [T2Space F] [PathConnectedSpace F] {x : F}

/-- Representations with equal traces have equal trace homomorphisms. -/
theorem traceHom_congr {R S : Type*} [CommRing R] [CommRing S] [Algebra S R]
    {ρ ρ' : FundamentalGroup F x →* SL(2, R)} (h : ∀ g, slTrace (ρ g) = slTrace (ρ' g))
    (o : ManifoldOrientation I F) :
    traceHom (S := S) ρ o = traceHom ρ' o := by
  refine AlgHom.ext fun u => ?_
  induction u using SkeinAlgebra.induction_on with
  | h0 => rw [map_zero, map_zero]
  | hadd a b ha hb => rw [map_add, map_add, ha, hb]
  | hmk c L =>
    have hg : ∀ i, ∃ g : FundamentalGroup F x, LoopRepresents (fun t => (L.curve i t).1) g :=
      fun i => exists_loopRepresents ((thickeningProjection F).comp (curveMap L i))
        ((isCircuit_curveMap L i).periodic.comp Prod.fst) x
    choose g hg using hg
    rw [map_smul, map_smul, traceHom_mk ρ o L g hg, traceHom_mk ρ' o L g hg]
    simp only [h]

end Skein

namespace SkeinAlgebra

variable [T2Space F] [PathConnectedSpace F] {k : Type*} [Field k] [IsAlgClosed k]

/-- A reduced skein algebra at `A = -1` is a domain if the polynomial functions on the
representations of the fundamental group have no zero divisors. -/
theorem isDomain_of_isReduced (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F) (x : F)
    [Group.FG (FundamentalGroup F x)]
    [NoZeroDivisors (representationFunctions k (FundamentalGroup F x))]
    [IsReduced (SkeinAlgebra o k (-1))] : IsDomain (SkeinAlgebra o k (-1)) := by
  let Φ : SkeinAlgebra o k (-1) →ₐ[k] (FundamentalGroup F x →* SL(2, k)) → k :=
    AlgHom.pi fun ρ => traceHom ρ o
  have hmem : ∀ u, Φ u ∈ representationFunctions k (FundamentalGroup F x) := by
    intro u
    induction u using induction_on with
    | h0 => rw [map_zero]; exact zero_mem _
    | hadd a b ha hb => rw [map_add]; exact add_mem ha hb
    | hmk c L =>
      have hg : ∀ i, ∃ g : FundamentalGroup F x, LoopRepresents (fun t => (L.curve i t).1) g :=
        fun i => exists_loopRepresents ((thickeningProjection F).comp (curveMap L i))
          ((isCircuit_curveMap L i).periodic.comp Prod.fst) x
      choose g hg using hg
      have hprod : Φ (mk o k (-1) L) =
          ∏ i, -fun ρ : FundamentalGroup F x →* SL(2, k) => (ρ (g i)).1.trace :=
        funext fun ρ => by
          refine (traceHom_mk ρ o L g hg).trans ?_
          rw [Finset.prod_apply]
          rfl
      rw [map_smul, hprod]
      exact Subalgebra.smul_mem _
        (prod_mem fun i _ => neg_mem (trace_mem_representationFunctions (k := k) (g i))) c
  have hinj : Function.Injective (Φ.codRestrict _ hmem) :=
    (injective_iff_map_eq_zero _).2 fun u h => by_contra fun hu => by
      obtain ⟨ρ, hρ⟩ := exists_traceHom_ne_zero_of_isReduced hE o x hu
      exact hρ (congrFun (congrArg Subtype.val h) ρ)
  have : Nontrivial (representationFunctions k (FundamentalGroup F x)) :=
    ⟨⟨1, 0, fun h => one_ne_zero (α := k) (congrFun (congrArg Subtype.val h) 1)⟩⟩
  have : IsDomain (representationFunctions k (FundamentalGroup F x)) :=
    NoZeroDivisors.to_isDomain _
  exact hinj.isDomain _

/-- A reduced skein algebra at `A = -1` is a domain if the fundamental group is commutative and
its group algebra has no zero divisors. -/
theorem isDomain_of_isReduced_of_mulEquiv (hE : finrank ℝ E = 2) (o : ManifoldOrientation I F)
    (x : F) {A : Type*} [CommGroup A] [NoZeroDivisors (MonoidAlgebra k A)]
    (e : FundamentalGroup F x ≃* A) [Group.FG (FundamentalGroup F x)]
    [IsReduced (SkeinAlgebra o k (-1))] : IsDomain (SkeinAlgebra o k (-1)) := by
  let of : FundamentalGroup F x →* MonoidAlgebra k A := (MonoidAlgebra.of k A).comp e.toMonoidHom
  have hof : ∀ g, of g * of g⁻¹ = 1 := fun g => by rw [← map_mul, mul_inv_cancel, map_one]
  let diag : FundamentalGroup F x →* SL(2, MonoidAlgebra k A) :=
    { toFun := fun g => ⟨!![of g, 0; 0, of g⁻¹], by simp [Matrix.det_fin_two_of, hof]⟩
      map_one' := Subtype.ext (by
        show !![of 1, 0; 0, of 1⁻¹] = 1
        rw [inv_one, map_one, Matrix.one_fin_two])
      map_mul' := fun g h => Subtype.ext (by
        show !![of (g * h), 0; 0, of (g * h)⁻¹] =
          !![of g, 0; 0, of g⁻¹] * !![of h, 0; 0, of h⁻¹]
        rw [mul_inv_rev, map_mul, map_mul, mul_comm (of h⁻¹), Matrix.mul_fin_two]
        simp) }
  let T := traceHom (S := k) diag o
  have hinj : Function.Injective T := (injective_iff_map_eq_zero _).2 fun u h => by_contra fun hu =>
    by
      obtain ⟨ρ, hρ⟩ := exists_traceHom_ne_zero_of_isReduced hE o x hu
      obtain ⟨c, hc⟩ := exists_units_trace_eq (fun g h => e.injective (by
        rw [map_mul, map_mul, mul_comm])) ρ
      let τ : MonoidAlgebra k A →ₐ[k] k := MonoidAlgebra.lift k k A
        ((Units.coeHom k).comp (c.comp e.symm.toMonoidHom))
      have hτ : ∀ g, τ (of g) = c g := fun g => by simp [τ, of]
      refine hρ ?_
      rw [traceHom_congr (ρ' := (Matrix.SpecialLinearGroup.map τ.toRingHom).comp diag) (fun g => ?_)
        o, ← traceHom_map, AlgHom.comp_apply, show traceHom diag o u = 0 from h, map_zero]
      refine (hc g).trans (Eq.trans ?_ (Matrix.trace_fin_two _).symm)
      show _ = τ (of g) + τ (of g⁻¹)
      rw [hτ, hτ, map_inv]
  have : IsDomain (MonoidAlgebra k A) := NoZeroDivisors.to_isDomain _
  exact hinj.isDomain _

end SkeinAlgebra

variable [ConnectedSpace F]

/-- Over an algebraically closed field of any characteristic the skein algebra at `A = -1` of a
connected surface of finite type is a domain as soon as it is reduced. -/
theorem IsFiniteTypeSurface.isDomain_skeinAlgebra_neg_one_of_isReduced
    (hF : IsFiniteTypeSurface I F) (o : ManifoldOrientation I F) {k : Type*} [Field k]
    [IsAlgClosed k] [IsReduced (SkeinAlgebra o k (-1))] :
    IsDomain (SkeinAlgebra o k (-1)) := by
  have := hF.t2Space
  have : LocallyPathConnectedSpace F := locallyPathConnectedSpace_of_modelWithCorners I
  have : PathConnectedSpace F := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x⟩ := ‹ConnectedSpace F›.toNonempty
  have : Group.FG (FundamentalGroup F x) := hF.fundamentalGroup_fg x
  rcases hF.isFreeGroup_or_orientableWord o x with h | ⟨g, ⟨e⟩⟩
  · have := noZeroDivisors_representationFunctions_of_isFreeGroup (k := k)
      (G := FundamentalGroup F x)
    exact SkeinAlgebra.isDomain_of_isReduced hF.1 o x
  · rcases lt_trichotomy g 1 with hg | rfl | hg
    · obtain rfl : g = 0 := by omega
      have := subsingleton_orientableWord_zero
      let _ : Unique (PresentedGroup {orientableWord 0}) := uniqueOfSubsingleton 1
      have : IsFreeGroup (FundamentalGroup F x) := IsFreeGroup.ofMulEquiv
        (((MulEquiv.ofUnique : FreeGroup Empty ≃* PresentedGroup {orientableWord 0})).trans e.symm)
      have := noZeroDivisors_representationFunctions_of_isFreeGroup (k := k)
        (G := FundamentalGroup F x)
      exact SkeinAlgebra.isDomain_of_isReduced hF.1 o x
    · obtain ⟨e'⟩ := nonempty_mulEquiv_orientableWord_one
      exact SkeinAlgebra.isDomain_of_isReduced_of_mulEquiv hF.1 o x (e.trans e')
    · have := Relator.noZeroDivisors_representationFunctions_orientableWord (k := k) hg
      have := noZeroDivisors_representationFunctions_of_mulEquiv (k := k) e.symm
      exact SkeinAlgebra.isDomain_of_isReduced hF.1 o x

end Canon

end
