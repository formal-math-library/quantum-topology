import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert
import Canon.AlgebraicGeometry.AffineGrassmannian.Schubert.Sanity

noncomputable section

open AlgebraicGeometry

namespace RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Schubert

/-- The algebraically closed base field `K = AlgebraicClosure ℚ`. -/
abbrev K : Type := AlgebraicClosure ℚ

/-- The trivial `𝔾_m`-torsor `E⁰` on the disc `D = Spec K[[t]]`, `K = AlgebraicClosure ℚ`: its
trivialisations over `D` are `G(O) = K[[t]]ˣ` and over `D*` are `G(F) = K((t))ˣ`, each a torsor
over itself, with restriction the inclusion `G(O) ⊆ G(F)`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered. -/
def gmTrivialDiscTorsor : DiscTorsor.{0} K (LaurentPolynomial K) K where
  Triv := ArcGroup K (LaurentPolynomial K) K
  GenTriv := LoopGroup K (LaurentPolynomial K) K
  restrict := ArcGroup.toLoopGroup K (LaurentPolynomial K) K
  restrict_smul g φ := map_mul _ g φ

/-- Non-degeneracy: the restriction of trivialisations of `gmTrivialDiscTorsor` from `D` to `D*`
is not onto; the generic trivialisation `t` does not extend over `D`. -/
theorem gmTrivialDiscTorsor_restrict_not_surjective :
    ¬ Function.Surjective gmTrivialDiscTorsor.restrict := by
  intro h
  obtain ⟨a, ha⟩ :=
    h (_root_.AlgebraicGeometry.AffineGrassmannian.tPow K (LaurentPolynomial K) (BialgHom.id K _))
  exact AffineGrassmannianSchubertSanity.tPow_gm_not_mem_range K ⟨a, ha⟩

/-- The base change `Q̄ ⊗ -` of arcs `G(ℚ[[t]]) → G(Q̄[[t]])` for `G = 𝔾_m`. -/
abbrev arcBaseChange :
    ArcGroup ℚ (LaurentPolynomial ℚ) ℚ →* ArcGroup ℚ (LaurentPolynomial ℚ) K :=
  ArcGroup.map ℚ (LaurentPolynomial ℚ) (Algebra.ofId ℚ K)

/-- The trivialisation `[1, 1]` of the base change to `D_K`, `K = AlgebraicClosure ℚ`, of the
trivial `𝔾_m`-torsor on `D_ℚ`: a point of the torsor induced from `G(ℚ[[t]])` (acting on itself)
along `G(ℚ[[t]]) → G(K[[t]])`, the map `q ↦ (q⁻¹)_K`.
See more: zhu-intro-affine-grassmannians, §2.1, unnumbered. -/
def gmBaseChangeTriv :
    DiscTorsor.Induced arcBaseChange (ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :=
  DiscTorsor.Induced.of 1

/-- `gmBaseChangeTriv` is the map `q ↦ (q⁻¹)_K`, the trivialisation `[1, 1]` of the base change. -/
theorem gmBaseChangeTriv_toFun (q : ArcGroup ℚ (LaurentPolynomial ℚ) ℚ) :
    gmBaseChangeTriv.toFun q = arcBaseChange q⁻¹ := by
  change (arcBaseChange (q /ₛ 1))⁻¹ = _
  rw [← map_inv, sdiv_eq_div, div_one]

end RT.Witnesses.AlgebraicGeometry.AffineGrassmannian.Schubert

