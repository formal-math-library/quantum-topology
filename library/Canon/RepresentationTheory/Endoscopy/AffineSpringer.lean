import Canon.AlgebraicGeometry.AffineGrassmannian.Basic
import Canon.RepresentationTheory.GeometricLanglands.AffineFlag
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.PowerSeries.Order
import Mathlib.RingTheory.Smooth.Basic
import Mathlib.RingTheory.Spectrum.Prime.Topology


noncomputable section

open WithConv Coalgebra
open scoped TensorProduct

universe u

namespace HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

abbrev LinearForms := H →ₗ[k] R

/-- A point `g ∈ G(R)` of the affine group scheme `G = Spec H` over `k`, which is a homomorphism
of `k`-algebras `H → R`, as a linear form on `H` with values in `R`. The product of `G(R)` becomes
the convolution of linear forms, so that `ad(g) X = g X g⁻¹` makes sense for every linear form `X`,
in particular for an element `X` of the Lie algebra. -/
def Points.toConvLinear : Points k H R →* WithConv (LinearForms k H R) where
  toFun g := toConv (g : WithConv (H →ₐ[k] R)).ofConv.toLinearMap
  map_one' := rfl
  map_mul' _ _ := rfl

def lieAlgebra : Submodule R (LinearForms k H R) where
  carrier := {X | ∀ a b, X (a * b) =
    algebraMap k R (Coalgebra.counit a) * X b + algebraMap k R (Coalgebra.counit b) * X a}
  add_mem' := by intro X Y hX hY a b; simp only [LinearMap.add_apply, hX a b, hY a b]; ring
  zero_mem' := by intro a b; simp only [LinearMap.zero_apply, mul_zero, add_zero]
  smul_mem' := by intro c X hX a b; simp only [LinearMap.smul_apply, hX a b, smul_eq_mul]; ring

instance pointsAdjointAction : MulAction (Points k H R) (WithConv (LinearForms k H R)) where
  smul g X := Points.toConvLinear k H R g * X * Points.toConvLinear k H R g⁻¹
  one_smul X := show _ * X * _ = X by simp only [inv_one, map_one, one_mul, mul_one]
  mul_smul g h X := show _ * X * _ = _ * (_ * X * _) * _ by
    simp only [mul_inv_rev, map_mul, mul_assoc]

def Points.ofBaseChange (S T : Type*) [CommRing S] [Algebra k S] [CommRing T] [Algebra k T]
    [Algebra S T] (h : ∀ r : k, algebraMap S T (algebraMap k S r) = algebraMap k T r) :
    Points S (S ⊗[k] H) T →* Points k H T :=
  Units.map
    { toFun := fun f => toConv
        { (f.ofConv : S ⊗[k] H →+* T).comp
            (Algebra.TensorProduct.includeRight : H →ₐ[k] S ⊗[k] H).toRingHom with
          commutes' := fun r => by
            change f.ofConv (1 ⊗ₜ algebraMap k H r) = _
            rw [← h, ← AlgHom.commutes f.ofConv, Algebra.TensorProduct.algebraMap_apply,
              Algebra.algebraMap_self, RingHom.id_apply,
              Algebra.TensorProduct.tmul_one_eq_one_tmul] }
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun x => by
        simp only [AlgHom.coe_mk, RingHom.coe_comp, RingHom.coe_coe, Function.comp_apply,
          AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply, AlgHom.convOne_apply,
          TensorProduct.counit_tmul, Bialgebra.counit_one, Algebra.smul_def, mul_one, h])
      map_mul' := fun f g => WithConv.ofConv_injective (AlgHom.ext fun x => by
        simp only [AlgHom.convMul_apply, AlgHom.coe_mk, RingHom.coe_comp, RingHom.coe_coe,
          Function.comp_apply, AlgHom.toRingHom_eq_coe, Algebra.TensorProduct.includeRight_apply,
          TensorProduct.comul_tmul, Bialgebra.comul_one]
        rw [← (ℛ k x).eq]
        simp only [TensorProduct.tmul_sum, map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Algebra.TensorProduct.one_def,
          TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
          Algebra.TensorProduct.lift_tmul, Algebra.TensorProduct.lift_tmul]
        rfl) }

end HopfAlgebra

def LaurentSeries.ofPowerSeriesOverAlgHom (k R : Type*) [CommRing k] [CommRing R] [Algebra k R] :
    PowerSeries R →ₐ[PowerSeries k] LaurentSeries R :=
  { HahnSeries.ofPowerSeries ℤ R with commutes' := fun _ => rfl }


namespace AlgebraicGeometry

open HopfAlgebra

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]
  (R : Type*) [CommRing R] [Algebra k R]

def lieArcToLoop (Y : LinearForms k H (PowerSeries R)) : LinearForms k H (LaurentSeries R) :=
  (LaurentSeries.ofPowerSeriesAlgHom k R).toLinearMap ∘ₗ Y

def arcLieLattice : Set (LinearForms k H (LaurentSeries R)) := Set.range (lieArcToLoop k H R)

/-- The points over `R` of the affine Springer fibre of an element `γ ∈ 𝔤(R((t)))`, for an affine
group scheme `G = Spec H` over `k` with Lie algebra `𝔤`: the points `g G(R[[t]])` of the affine
Grassmannian with `ad(g)⁻¹ γ ∈ 𝔤(R[[t]])`. The affine Springer fibre `M_v(a)` of a polynomial `a`
with regular semisimple generic fibre is that of the Kostant section `γ = ε(a)`.

See more: ngo-lemme-fondamental p.143
See more: ngo-lemme-fondamental p.40
See more: ngo-lemme-fondamental p.143
Convention: this is the set of the points only, without the scheme whose points they are; `γ` is arbitrary and need be neither regular semisimple nor in the Kostant section; the local field is `k((t))`, and the points over its algebraic closure are those for `R` an algebraic closure of `k`. -/
def affineSpringerFiber (γ : lieAlgebra k H (LaurentSeries R)) : Set (AffineGrassmannian k H R) :=
  {x | ∃ g : LoopGroup k H R, (QuotientGroup.mk g : AffineGrassmannian k H R) = x ∧
    (g⁻¹ • toConv γ.1).ofConv ∈ arcLieLattice k H R}

def loopCentralizer (γ : lieAlgebra k H (LaurentSeries R)) : Subgroup (LoopGroup k H R) :=
  MulAction.stabilizer (LoopGroup k H R) (toConv γ.1)

def arcCentralizer (γ : lieAlgebra k H (LaurentSeries R)) : Subgroup (ArcGroup k H R) :=
  (loopCentralizer k H R γ).comap (ArcGroup.toLoopGroup k H R)

structure RootDecomposition (γ : lieAlgebra k H (LaurentSeries R)) where
  Root : Type u
  [fintype : Fintype Root]
  character : Root → loopCentralizer k H R γ →* (LaurentSeries R)ˣ
  rootVector : Root → lieAlgebra k H (LaurentSeries R)
  rootVector_ne_zero : ∀ α, rootVector α ≠ 0
  character_injective : Function.Injective character
  adjoint_rootVector : ∀ α (t : loopCentralizer k H R γ),
    (t : LoopGroup k H R) • toConv (rootVector α).1 =
      toConv (((character α t : (LaurentSeries R)ˣ) : LaurentSeries R) • (rootVector α).1)
  eigenvalue : Root → PowerSeries R
  eigenvalue_ne_zero : ∀ α, eigenvalue α ≠ 0
  bracket_rootVector : ∀ α, toConv γ.1 * toConv (rootVector α).1 -
      toConv (rootVector α).1 * toConv γ.1 =
      toConv (HahnSeries.ofPowerSeries ℤ R (eigenvalue α) • (rootVector α).1)
  span : ∀ X : lieAlgebra k H (LaurentSeries R),
    ∃! p : lieAlgebra k H (LaurentSeries R) × (Root → LaurentSeries R),
      toConv γ.1 * toConv p.1.1 = toConv p.1.1 * toConv γ.1 ∧
      X.1 = p.1.1 + ∑ α, p.2 α • (rootVector α).1

attribute [instance] RootDecomposition.fintype

variable {k H R} in
def RootDecomposition.rootValuation {γ : lieAlgebra k H (LaurentSeries R)}
    (Φ : RootDecomposition.{u} k H R γ) (α : Φ.Root) : ℕ :=
  (Φ.eigenvalue α).order.toNat

def loopPointsMap {A : Type*} [CommRing A] [HopfAlgebra (PowerSeries k) A]
    (φ : PowerSeries k ⊗[k] H →ₐc[PowerSeries k] A) :
    Points (PowerSeries k) A (LaurentSeries R) →* LoopGroup k H R :=
  (Points.ofBaseChange k H (PowerSeries k) (LaurentSeries R) fun r =>
    congrArg (HahnSeries.ofPowerSeries ℤ R) (by
      rw [PowerSeries.algebraMap_apply'', PowerSeries.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, PowerSeries.map_C, ← PowerSeries.algebraMap_apply])).comp
    (Points.comap (PowerSeries k) φ (LaurentSeries R))

structure CentralizerModel (γ : lieAlgebra k H (LaurentSeries R)) where
  A : Type u
  [commRing : CommRing A]
  [hopfAlgebra : HopfAlgebra (PowerSeries k) A]
  [isCocomm : Coalgebra.IsCocomm (PowerSeries k) A]
  smooth : Algebra.Smooth (PowerSeries k) A
  connected_special : ConnectedSpace (PrimeSpectrum
    (A ⧸ (Ideal.span {(PowerSeries.X : PowerSeries k)}).map (algebraMap (PowerSeries k) A)))
  connected_generic : ConnectedSpace (PrimeSpectrum
    (Localization.Away (algebraMap (PowerSeries k) A PowerSeries.X)))
  hom : PowerSeries k ⊗[k] H →ₐc[PowerSeries k] A
  mem_loopCentralizer : ∀ j, loopPointsMap k H R hom j ∈ loopCentralizer k H R γ
  bijective_toCentralizer :
    Function.Bijective ((loopPointsMap k H R hom).codRestrict _ mem_loopCentralizer)
  toCentralizer_arc : ∀ j, loopPointsMap k H R hom (pointsMap (PowerSeries k) A
    (LaurentSeries.ofPowerSeriesOverAlgHom k R) j) ∈ (ArcGroup.toLoopGroup k H R).range

namespace CentralizerModel

attribute [instance] commRing hopfAlgebra isCocomm

variable {k H R} {γ : lieAlgebra k H (LaurentSeries R)} (J : CentralizerModel.{u} k H R γ)

def toCentralizer : Points (PowerSeries k) J.A (LaurentSeries R) →* loopCentralizer k H R γ :=
  (loopPointsMap k H R J.hom).codRestrict _ J.mem_loopCentralizer

abbrev LoopPoints := Points (PowerSeries k) J.A (LaurentSeries R)

def arcToLoop : Points (PowerSeries k) J.A (PowerSeries R) →* J.LoopPoints :=
  pointsMap (PowerSeries k) J.A (LaurentSeries.ofPowerSeriesOverAlgHom k R)

abbrev SymmetryGroup := J.LoopPoints ⧸ J.arcToLoop.range

instance mulAction : MulAction J.LoopPoints (affineSpringerFiber k H R γ) where
  smul j x := ⟨(J.toCentralizer j : LoopGroup k H R) • x.1, by
    obtain ⟨g, hg, hγ⟩ := x.2
    refine ⟨(J.toCentralizer j : LoopGroup k H R) * g, by rw [← hg]; rfl, ?_⟩
    have hs : (J.toCentralizer j : LoopGroup k H R)⁻¹ • toConv γ.1 =
      toConv γ.1 := (J.toCentralizer j)⁻¹.2
    rwa [mul_inv_rev, mul_smul, hs]⟩
  one_smul x := Subtype.ext <| show (J.toCentralizer 1 : LoopGroup k H R) • x.1 = x.1 by
    rw [map_one, OneMemClass.coe_one, one_smul]
  mul_smul j j' x := Subtype.ext <| show (J.toCentralizer (j * j') : LoopGroup k H R) • x.1 =
      (J.toCentralizer j : LoopGroup k H R) • (J.toCentralizer j' : LoopGroup k H R) • x.1 by
    rw [map_mul, Subgroup.coe_mul, mul_smul]

end CentralizerModel

section Haar

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {γ : lieAlgebra k H (LaurentSeries k)} (J : CentralizerModel.{u} k H k γ)

instance CentralizerModel.loopTopology : TopologicalSpace J.LoopPoints :=
  .induced (fun g : J.LoopPoints => (⇑g.val.ofConv : J.A → LaurentSeries k)) inferInstance

instance CentralizerModel.loopMeasurableSpace : MeasurableSpace J.LoopPoints := borel _

instance CentralizerModel.loopBorelSpace : BorelSpace J.LoopPoints := ⟨rfl⟩

structure LocalHaarDatum where
  isTopologicalGroup : IsTopologicalGroup J.LoopPoints
  isCompact_arc : IsCompact (J.arcToLoop.range : Set J.LoopPoints)
  isOpen_arc : IsOpen (J.arcToLoop.range : Set J.LoopPoints)
  measure : MeasureTheory.Measure J.LoopPoints
  [isHaarMeasure : measure.IsHaarMeasure]

attribute [instance] LocalHaarDatum.isHaarMeasure

def LocalHaarDatum.volume {J : CentralizerModel.{u} k H k γ} (D : LocalHaarDatum J) :
    ENNReal :=
  D.measure (J.arcToLoop.range : Set J.LoopPoints)

end Haar

end AlgebraicGeometry

namespace CommGroup

variable (P : Type*) [CommGroup P]

abbrev SigmaCoinvariants (σ : P →* P) := P ⧸ (MonoidHom.id P / σ).range

def frobeniusClass {M : Type*} [MulAction P M] (σ : P →* P) (σM : M → M)
    (x : {x : M × P // x.2 • σM x.1 = x.1}) : SigmaCoinvariants P σ :=
  QuotientGroup.mk x.1.2

end CommGroup
