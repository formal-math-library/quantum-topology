import Canon.RingTheory.NoncommutativeTorus.Basic.Sanity

open QuantumTorus

namespace QuantumTorusSide

variable {k : Type*} [CommRing k] (t : kˣ)

theorem theta_rieffelGen_all (p q : ℤ) :
    theta t (rieffelGen t p q) = rieffelGen t (-p) (-q) := by
  have hl : Units.map ((theta t : QuantumTorus k t →ₐ[k] QuantumTorus k t) :
      QuantumTorus k t →* QuantumTorus k t) (l t) = (l t)⁻¹ :=
    Units.ext (QuantumTorus.Sanity.lift_l t _ _ _)
  have hm : Units.map ((theta t : QuantumTorus k t →ₐ[k] QuantumTorus k t) :
      QuantumTorus k t →* QuantumTorus k t) (m t) = (m t)⁻¹ :=
    Units.ext (QuantumTorus.Sanity.lift_m t _ _ _)
  have hu : theta t ((l t ^ p * m t ^ q : (QuantumTorus k t)ˣ) : QuantumTorus k t) =
      ((l t ^ (-p) * m t ^ (-q) : (QuantumTorus k t)ˣ) : QuantumTorus k t) := by
    rw [← inv_zpow', ← inv_zpow', ← hl, ← hm, ← map_zpow, ← map_zpow, ← map_mul]
    rfl
  simp only [rieffelGen]
  rw [map_smul, hu, neg_mul_neg]

end QuantumTorusSide
