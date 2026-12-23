import Canon.RingTheory.ClusterAlgebra.QuantumSeed.Transvection.Monomial
import Canon.RingTheory.OreLocalization.Extension
import Canon.RingTheory.QuantumTorus.Ore

/-!
# Transvections on the skew field of a quantum torus

Suppose a division algebra `D` is generated, as a division ring, by an embedded copy of a quantum
torus. Then any transvection of the torus extends to `D`, and the extending automorphism is unique.
-/

namespace LinearMap.BilinForm
namespace QuantumTorus

universe u v w

variable {A : Type u} [CommRing A]
  {M : Type v} [AddCommGroup M]
  {q : Aˣ} {B : LinearMap.BilinForm ℤ M}
  {D : Type w} [DivisionRing D] [Algebra A D]

variable (f : QuantumTorus A q B →ₐ[A] D)
  (hf : Function.Injective f)
  (htop : Subfield.closure (Set.range f) = ⊤)
  (hB : ∀ m n, B n m = -B m n)
  (p : M)

include hf htop hB

/-- A transvection of a quantum torus extends in exactly one way to an automorphism of the
division ring that the torus generates. -/
theorem transvection_existsUnique (s : ℤˣ) :
    ∃! T : D ≃ₐ[A] D, ∀ z, T (f z) = f (transvectionAlgEquiv q B hB p s z) := by
  -- The Ore condition, inherited from the embedding in `D`, provides an extension.
  refine existsUnique_of_exists_of_unique
    (OreExtension.extensionExists A _ D f
      (oreOfNoZeroDivisors A M q B <|
        OreExtension.noZeroDivisors_of_injective f hf)
      hf htop (transvectionAlgEquiv q B hB p s))
    fun S T hS hT => ?_
  -- Any two extensions coincide on the image of the torus, which generates `D`.
  refine OreExtension.extensionUnique A _ D f htop S T fun z => ?_
  calc
    S (f z) = f (transvectionAlgEquiv q B hB p s z) := hS z
    _ = T (f z) := (hT z).symm

/-- The same statement with the transvection given as a linear map. -/
theorem transvectionMap_existsUnique (hp : B p ≠ 0) (s : ℤˣ) :
    ∃! T : D ≃ₐ[A] D,
      ∀ z, T (f z) = f (transvectionMap q B p hp s z) := by
  have hmap := transvectionAlgEquiv_toLinearMap q B hB p hp s
  rw [← hmap]
  exact transvection_existsUnique f hf htop hB p s

end QuantumTorus
end LinearMap.BilinForm
