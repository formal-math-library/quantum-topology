import Canon.AlgebraicGeometry.Variety.Zariski
import Canon.AlgebraicGeometry.Variety.Zariski.Sanity

open AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.Variety.Zariski

/-- The affine line `𝔸¹_k = Spec k[X] ⟶ Spec k` over any field `k` is a variety: `k[X]` is a
finitely generated `k`-algebra. -/
theorem affineLine (k : Type*) [Field k] :
    IsVariety (Spec.map (CommRingCat.ofHom (algebraMap k (Polynomial k)))) :=
  (IsVariety.spec_iff k (Polynomial k)).mpr inferInstance

/-- The complex affine line `𝔸¹_ℂ = Spec ℂ[X] ⟶ Spec ℂ` is a variety over `ℂ`. -/
theorem complexLine :
    IsVariety (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ)))) :=
  affineLine ℂ

end RT.Witnesses.AlgebraicGeometry.Variety.Zariski

