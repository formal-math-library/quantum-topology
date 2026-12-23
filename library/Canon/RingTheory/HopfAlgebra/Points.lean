import Mathlib.RingTheory.HopfAlgebra.Convolution


noncomputable section

open WithConv

namespace HopfAlgebra
variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

abbrev Points (R : Type*) [CommRing R] [Algebra k R] := (WithConv (H →ₐ[k] R))ˣ

def pointsMap {R S : Type*} [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]
    (φ : R →ₐ[k] S) : Points k H R →* Points k H S :=
  Units.map
    { toFun := fun f => toConv (φ.comp f.ofConv)
      map_one' := WithConv.ofConv_injective (AlgHom.ext fun _ => φ.commutes _)
      map_mul' := fun f g => by rw [AlgHom.comp_convMul_distrib] }

def universalPoint : Points k H H := toUnits (toConv (AlgHom.id k H))

def Points.ofAlgHom {R : Type*} [CommRing R] [Algebra k R] (f : H →ₐ[k] R) : Points k H R :=
  pointsMap k H f (universalPoint k H)

end HopfAlgebra
