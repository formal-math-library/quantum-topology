import Canon.Skein.Cluster.FockGoncharov.FiniteType
import Canon.Skein.Cluster.FockGoncharov.TwistedLocalSystem
import Canon.Skein.Teichmuller.FockGoncharov.Positive
import Canon.Skein.Teichmuller.Higher.Positive
import Mathlib.Algebra.Order.Positive.Field


noncomputable section
open MulAction Matrix CategoryTheory MulOpposite
open scoped MatrixGroups

namespace Farey

abbrev Ray : Type := {v : Fin 2 → ℤ // Int.gcd (v 0) (v 1) = 1}

namespace Ray

instance : Neg Ray := ⟨fun r => ⟨-r.1, by simpa only [Pi.neg_apply, Int.gcd_neg,
  Int.neg_gcd] using r.2⟩⟩

instance : MulAction SL(2, ℤ) Ray where
  smul γ r := ⟨γ.1 *ᵥ r.1, by
    obtain ⟨u, w, huw⟩ := Int.isCoprime_iff_gcd_eq_one.2 r.2
    have hd := γ.2
    rw [det_fin_two] at hd
    refine Int.isCoprime_iff_gcd_eq_one.1 ⟨u * γ.1 1 1 - w * γ.1 1 0, w * γ.1 0 0 - u * γ.1 0 1, ?_⟩
    simp only [mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination (γ.1 0 0 * γ.1 1 1 - γ.1 0 1 * γ.1 1 0) * huw + hd⟩
  one_smul r := Subtype.ext (one_mulVec r.1)
  mul_smul γ δ r := Subtype.ext (mulVec_mulVec r.1 γ.1 δ.1).symm

def det (r r' : Ray) : ℤ := r.1 0 * r'.1 1 - r.1 1 * r'.1 0

def toRationalRay (r : Ray) : HigherTeichmuller.RationalRay :=
  rayOfNeZero ℚ (fun i => (r.1 i : ℚ)) fun h => by
    have h0 : r.1 0 = 0 := Int.cast_eq_zero.1 (congrFun h 0 : ((r.1 0 : ℤ) : ℚ) = 0)
    have h1 : r.1 1 = 0 := Int.cast_eq_zero.1 (congrFun h 1 : ((r.1 1 : ℤ) : ℚ) = 0)
    have := r.2
    rw [h0, h1] at this
    norm_num at this

def fareyMark (r : Ray) : Fin 3 :=
  if r.1 1 % 2 = 0 then 2 else if r.1 0 % 2 = 0 then 0 else 1

end Ray

def Edge : Type :=
  Quot fun e e' : {e : Ray × Ray // e.1.det e.2 = 1} => e'.1 = (e.1.2, -e.1.1)

def Edge.mark : Edge → Fin 3 :=
  Quot.lift (fun e => -(e.1.1.fareyMark + e.1.2.fareyMark)) fun e e' h => by
    have key : ∀ r : Ray, (-r).fareyMark = r.fareyMark := fun r => by
      change (if (-r.1 1) % 2 = 0 then (2 : Fin 3) else if (-r.1 0) % 2 = 0 then 0 else 1) = _
      simp only [Int.neg_emod_two, Ray.fareyMark]
    simp only [h, key]
    rw [add_comm]

def IsDecoratedMap (α : Ray → Fin 2 → ℝ) : Prop :=
  (∀ r, α (-r) = -α r) ∧ ∀ r r', 0 < r.det r' → 0 < α r 0 * α r' 1 - α r 1 * α r' 0

def areaCoordinate (α : {α // IsDecoratedMap α}) : Edge → ℝ :=
  Quot.lift (fun e => |α.1 e.1.1 0 * α.1 e.1.2 1 - α.1 e.1.1 1 * α.1 e.1.2 0|) fun e e' h => by
    simp only [h, α.2.1 e.1.1, Pi.neg_apply]
    ring_nf

end Farey

namespace HigherTeichmuller

open HopfAlgebra HopfAlgebra.SplitReductiveGroup in
def decoratedHigherTeichmullerSpace {H : Type*} [CommRing H] [HopfAlgebra ℝ H] {ι X Y : Type*}
    [Finite ι] [AddCommGroup X] [AddCommGroup Y] [Module.Finite ℤ X] [Module.Finite ℤ Y]
    {G : SplitReductiveGroup ℝ H ι X Y} (p : G.Pinning) [G.rootDatum.IsReduced]
    (y : p.base.support → (H →ₐ[ℝ] Polynomial ℝ)) (hy : p.IsOpposite y)
    (Γ : Subgroup SL(2, ℤ)) :
    Set (configurationSpace (Points ℝ H ℝ) (AffineFlag p) Farey.Ray) :=
  configurationSpace.comap Farey.Ray.toRationalRay '' universalDecoratedTeichmuller p y hy ∩
    fixedConfigurations (Points ℝ H ℝ) (AffineFlag p) Farey.Ray Γ

end HigherTeichmuller

namespace HigherTeichmuller
variable {G : Type*} [Group G] {U T : Subgroup G} {C : Type*}

def decorationRescale (hT : T ≤ Subgroup.normalizer (U : Set G)) (h : C → T) (α : C → G ⧸ U) :
    C → G ⧸ U :=
  fun c => (⟨op (h c : G), Subgroup.mem_op.2 (hT (h c).2)⟩ :
    (Subgroup.normalizer (U : Set G)).op) • α c

end HigherTeichmuller

namespace AlgebraicGeometry.PositiveSpace

instance instCoefficientSemifieldPosReal : ClusterAlgebra.CoefficientSemifield {x : ℝ // 0 < x} :=
  { (inferInstance : CommGroup {x : ℝ // 0 < x}),
    (inferInstance : AddCommSemigroup {x : ℝ // 0 < x}) with
    add_mul := fun a b c => Subtype.ext (add_mul (a : ℝ) b c) }

abbrev positiveModuli (X : PositiveSpace.{0}) (α₀ : X.G) : Type :=
  orbitRel.Quotient (Aut α₀) (X.points α₀ {x : ℝ // 0 < x})

end AlgebraicGeometry.PositiveSpace
