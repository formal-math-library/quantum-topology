/-
Harmonic spinors on families of super Euclidean manifolds of dimension 0|1.
-/
import Canon.Supergeometry.EuclideanFieldTheory.Bordism
import Mathlib.Algebra.Algebra.Subalgebra.Basic

/-!
# Harmonic spinors in dimension `0|1`

## Main definitions

* `RefinedNotions.evenElements`: the commutative ring of the even elements of a superalgebra.
* `RefinedNotions.HarmonicSpinor`: the harmonic spinors on a family of super Euclidean manifolds of
  dimension `0|1`, with their module structure over the even functions on the parameters.
-/

open TopologicalSpace

noncomputable section

universe u

namespace RefinedNotions

open Supermanifold OddFamily

variable {A B : SuperCommAlgebra.{u}}

/-- The even elements of a superalgebra. -/
def evenElements (A : SuperCommAlgebra.{u}) : Subalgebra ℝ A where
  carrier := {a | A.parity a = a}
  mul_mem' ha hb := (map_mul A.parity _ _).trans (congrArg₂ (· * ·) ha hb)
  add_mem' ha hb := (map_add A.parity _ _).trans (congrArg₂ (· + ·) ha hb)
  algebraMap_mem' r := A.parity.commutes r

/-- Even elements commute. -/
instance (A : SuperCommAlgebra.{u}) : CommRing (evenElements A) :=
  { (inferInstance : Ring (evenElements A)) with
    mul_comm := fun a b => Subtype.ext (A.even_comm a b a.2) }

instance (A : SuperCommAlgebra.{u}) : SMulCommClass (evenElements A) A A :=
  ⟨fun r a b => Commute.left_comm (A.even_comm r.1 a r.2) b⟩

/-- A homomorphism of superalgebras on the even elements. -/
def onEven (f : SuperCommAlgebra.Hom A B) : evenElements A →+* evenElements B where
  toFun a := ⟨f a, (f.map_parity a).symm.trans (congrArg f.toAlgHom a.2)⟩
  map_one' := Subtype.ext (map_one f.toAlgHom)
  map_mul' _ _ := Subtype.ext (map_mul f.toAlgHom _ _)
  map_zero' := Subtype.ext (map_zero f.toAlgHom)
  map_add' _ _ := Subtype.ext (map_add f.toAlgHom _ _)

variable {S T T' : Supermanifold.{u}} {Y : OddFamily S} {U V : Opens S.space}

/-- A harmonic spinor over the open set `U` on the family `Y` of super Euclidean manifolds of
dimension `0|1`.  The isometries from odd lines to `Y` are the points of the bundle of spin frames,
on which the group `Spin(0) = {±1}` acts by `θ ↦ ±θ`, and a section of the spinor bundle
`Spin ×_{±1} Δ` is an equivariant function on this bundle.  The translations of `θ` by odd
parameters do not change it.  In dimension zero the Dirac operator is an empty sum, so every spinor
is harmonic.

See more: stolz-teichner-supersymmetric-field-theories p.57
See more: stolz-teichner-supersymmetric-field-theories p.48
Convention: dimension zero, with real spinors, as p.48 allows; for families over any supermanifold, of which the source's manifolds are the case of a point. -/
structure HarmonicSpinor (Y : OddFamily S) (U : Opens S.space) where
  /-- The value in a spin frame. -/
  coeff : ∀ {T : Supermanifold.{u}} {f : Hom T S} (_ : Isometry f (line T) Y)
    (_ : ⊤ ≤ Opens.comap f.toContinuousMap U), evenElements (T.functions ⊤)
  coeff_comp : ∀ {T T' : Supermanifold.{u}} {f : Hom T S} {r : Hom T' T}
    (φ : Isometry f (line T) Y) (e : Isometry r (line T') (line T))
    (h : ⊤ ≤ Opens.comap f.toContinuousMap U),
      (coeff (φ.comp e) fun t _ => h (x := r.toContinuousMap t) trivial : T'.functions ⊤) =
        e.sign * r.onGlobal (coeff φ h)

namespace HarmonicSpinor

@[ext]
theorem ext {ψ ψ' : HarmonicSpinor Y U} (h : ∀ {T : Supermanifold.{u}} {f : Hom T S}
    (φ : Isometry f (line T) Y) (h : ⊤ ≤ Opens.comap f.toContinuousMap U),
      ψ.coeff φ h = ψ'.coeff φ h) : ψ = ψ' := by
  obtain ⟨c, _⟩ := ψ
  obtain ⟨c', _⟩ := ψ'
  obtain rfl : @c = @c' := funext fun T => funext fun f => funext fun φ => funext fun h' => h φ h'
  rfl

instance : Zero (HarmonicSpinor Y U) :=
  ⟨fun _ _ => 0, fun {_ _ _ r} _ _ _ =>
    ((congrArg _ (map_zero r.onGlobal.toAlgHom)).trans (mul_zero _)).symm⟩

instance : Add (HarmonicSpinor Y U) :=
  ⟨fun ψ ψ' => ⟨fun φ h => ψ.coeff φ h + ψ'.coeff φ h, fun {_ _ _ r} φ e h =>
    (congrArg₂ (· + ·) (ψ.coeff_comp φ e h) (ψ'.coeff_comp φ e h)).trans
      ((mul_add _ _ _).symm.trans (congrArg _ (map_add r.onGlobal.toAlgHom _ _).symm))⟩⟩

instance : Neg (HarmonicSpinor Y U) :=
  ⟨fun ψ => ⟨fun φ h => -ψ.coeff φ h, fun {_ _ _ r} φ e h =>
    (congrArg Neg.neg (ψ.coeff_comp φ e h)).trans
      ((mul_neg _ _).symm.trans (congrArg _ (map_neg r.onGlobal.toAlgHom _).symm))⟩⟩

instance : AddCommGroup (HarmonicSpinor Y U) where
  add_assoc _ _ _ := ext fun _ _ => add_assoc _ _ _
  zero_add _ := ext fun _ _ => zero_add _
  add_zero _ := ext fun _ _ => add_zero _
  neg_add_cancel _ := ext fun _ _ => neg_add_cancel _
  add_comm _ _ := ext fun _ _ => add_comm _ _
  nsmul := nsmulRec
  zsmul := zsmulRec

/-- The harmonic spinors over `U` form a module over the even functions on `U`. -/
instance : Module (evenElements (S.functions U)) (HarmonicSpinor Y U) where
  smul a ψ := ⟨fun {T f} φ h => onEven (f.pullTo h) a * ψ.coeff φ h, fun {T T' f r} φ e h => by
    have ha : (f.comp r).pullTo (fun t _ => h (x := r.toContinuousMap t) trivial) a.1 =
        r.onGlobal (f.pullTo h a.1) :=
      congrArg (fun g : SuperCommAlgebra.Hom _ _ => g a.1)
        (Hom.pullTo_comp_pullTo f r h (map_top _).ge).symm
    refine (congrArg₂ (· * ·) ha (ψ.coeff_comp φ e h)).trans ?_
    rw [(e.commute_sign _).symm.left_comm]
    exact congrArg _ (map_mul r.onGlobal.toAlgHom _ _).symm⟩
  one_smul _ := ext fun φ h => (congrArg (· * _) (map_one (onEven _))).trans (one_mul _)
  mul_smul a b _ := ext fun φ h =>
    (congrArg (· * _) (map_mul (onEven _) a b)).trans (mul_assoc _ _ _)
  smul_zero _ := ext fun _ _ => mul_zero _
  smul_add _ _ _ := ext fun _ _ => mul_add _ _ _
  add_smul a b _ := ext fun φ h =>
    (congrArg (· * _) (map_add (onEven _) a b)).trans (add_mul _ _ _)
  zero_smul _ := ext fun φ h => (congrArg (· * _) (map_zero (onEven _))).trans (zero_mul _)

end HarmonicSpinor

end RefinedNotions

end
