import Canon.RepresentationTheory.GeometricLanglands.Satake.Standard
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra

noncomputable section

open WithConv HopfAlgebra AlgebraicGeometry AlgebraicGeometry.AffineGrassmannian

namespace SatakeStandardSanity

section TPow

variable (k : Type*) [CommRing k] (H : Type*) [CommRing H] [HopfAlgebra k H]

/-- The uniformiser `t` as a unit of `k((t))`. -/
def tUnit : (LaurentSeries k)ˣ where
  val := HahnSeries.single 1 1
  inv := HahnSeries.single (-1) 1
  val_inv := by rw [HahnSeries.single_mul_single]; simp
  inv_val := by rw [HahnSeries.single_mul_single]; simp

/-- Agreement: at the uniformiser `ϖ = t`, `t^μ = μ(t)` is the loop-group point `tPow`.
Catalogue: rt-not-t-uniformiser-raised-coweight. -/
theorem tPowAt_tUnit (lam : H →ₐc[k] LaurentPolynomial k) :
    tPowAt k H (tUnit k) lam = tPow k H lam := by
  have h : AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
      ((Units.coeHom (LaurentSeries k)).comp (zpowersHom _ (tUnit k))) =
      LaurentPolynomial.toLaurentSeriesAlgHom k := by
    rw [LaurentPolynomial.toLaurentSeriesAlgHom]
    congr 1
    refine MonoidHom.ext_mint ?_
    simp [tUnit]
  rw [tPowAt, tPow, h]

/-- For `G = 𝔾_m` and `μ` the identity cocharacter, `t^μ ∈ 𝔾_m(k((t)))` is `ϖ` itself
(its value on the coordinate `T`).
Catalogue: rt-not-t-uniformiser-raised-coweight. -/
theorem tPowAt_gm_T (ϖ : (LaurentSeries k)ˣ) :
    (tPowAt k (LaurentPolynomial k) ϖ (BialgHom.id k _) :
      WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1) = ϖ := by
  change AddMonoidAlgebra.lift k (LaurentSeries k) ℤ
    ((Units.coeHom (LaurentSeries k)).comp (zpowersHom _ ϖ)) (LaurentPolynomial.T 1) = ϖ
  rw [LaurentPolynomial.T, AddMonoidAlgebra.lift_single, Algebra.smul_def, map_one, one_mul]
  simp

/-- The point `t^μ ∈ Gr_G` lies in its Cartan orbit `G(O) t^μ G(O)/G(O)`.
Catalogue: rt-not-t-uniformiser-raised-coweight. -/
theorem tPowGr_tUnit_mem_cartanOrbit (lam : H →ₐc[k] LaurentPolynomial k) :
    tPowGr k H (tUnit k) lam ∈ cartanOrbit k H lam :=
  ⟨1, by simp [tPowGr, tPowAt_tUnit]⟩

/-- Non-instance: for `G = 𝔾_m` over a nontrivial ring, `t^μ` (`μ = id`) is not the base point
of `Gr`: `t ∉ k[[t]]^×`.
Catalogue: rt-not-t-uniformiser-raised-coweight. -/
theorem tPowGr_gm_ne_one [Nontrivial k] :
    tPowGr k (LaurentPolynomial k) (tUnit k) (BialgHom.id k _) ≠
      (QuotientGroup.mk 1 : AffineGrassmannian k (LaurentPolynomial k) k) := by
  intro hmem
  rw [tPowGr, tPowAt_tUnit] at hmem
  obtain ⟨g, hg⟩ := QuotientGroup.eq.mp hmem.symm
  rw [inv_one, one_mul] at hg
  have hT := congrArg (fun u : LoopGroup k (LaurentPolynomial k) k =>
    (u : WithConv (LaurentPolynomial k →ₐ[k] LaurentSeries k)).ofConv (LaurentPolynomial.T 1)) hg
  let φ : LaurentPolynomial k →ₐ[k] PowerSeries k :=
    (g : WithConv (LaurentPolynomial k →ₐ[k] PowerSeries k)).ofConv
  change HahnSeries.ofPowerSeries ℤ k (φ (LaurentPolynomial.T 1)) =
    LaurentPolynomial.toLaurentSeriesAlgHom k (LaurentPolynomial.T 1) at hT
  have hc : PowerSeries.constantCoeff (φ (LaurentPolynomial.T 1)) = 0 := by
    have h1 := HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (φ (LaurentPolynomial.T 1)) 0
    rw [Nat.cast_zero, hT, PowerSeries.coeff_zero_eq_constantCoeff_apply] at h1
    rw [← h1, LaurentPolynomial.toLaurentSeriesAlgHom, LaurentPolynomial.T,
      AddMonoidAlgebra.lift_single]
    rw [Algebra.smul_def, map_one, one_mul]
    exact HahnSeries.coeff_single_of_ne (by decide)
  have hu : φ (LaurentPolynomial.T 1) * φ (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add]; simp
  have := congrArg PowerSeries.constantCoeff hu
  simp [hc] at this

end TPow

section OrbitDim

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- The parabolic subgroup of a single simple reflection is `{1, s}`. -/
theorem closure_simple_singleton (i : B) :
    (Subgroup.closure (cs.simple '' {i}) : Set W) = {1, cs.simple i} := by
  ext u
  rw [Set.image_singleton, SetLike.mem_coe, Subgroup.mem_closure_singleton]
  constructor
  · rintro ⟨n, rfl⟩
    refine Int.induction_on n (by simp) (fun m ih => ?_) (fun m ih => ?_)
    · rw [zpow_add_one]
      rcases ih with h | h <;> rw [h] <;> simp [cs.simple_mul_simple_self]
    · rw [zpow_sub_one, cs.inv_simple]
      rcases ih with h | h <;> rw [h] <;> simp [cs.simple_mul_simple_self]
  · rintro (rfl | rfl)
    · exact ⟨0, zpow_zero _⟩
    · exact ⟨1, zpow_one _⟩

/-- Degenerate case `J = ∅`: `W_∅` is trivial, the orbits are the `U`-orbits, `d_w = ℓ(w)`.
Catalogue: rt-con-standard-costandard-objects-wh-w-j-wh-w-j-via-recollement-fo. -/
theorem whittakerOrbitDim_empty (w : W) : cs.whittakerOrbitDim ∅ w = cs.length w := by
  simp [CoxeterSystem.whittakerOrbitDim, CoxeterSystem.parabolicSubgroup, Subgroup.closure_empty]

/-- For `J = {s}`, `w₀^J = s` has length one, so `d^J_w = ℓ(w) + 1`.
Catalogue: rt-con-standard-costandard-objects-wh-w-j-wh-w-j-via-recollement-fo. -/
theorem whittakerOrbitDim_singleton (w : W) (i : B) :
    cs.whittakerOrbitDim {i} w = cs.length w + 1 := by
  rw [CoxeterSystem.whittakerOrbitDim, CoxeterSystem.parabolicSubgroup, closure_simple_singleton,
    Set.image_insert_eq, Set.image_singleton, cs.length_one, cs.length_simple, csSup_pair]
  simp

/-- Agreement: for `J` of finite type, `d^J_w = ℓ(w) + ℓ(w₀^J)` with `w₀^J` Canon's
`parabolicLongestElement J hJ`.
Catalogue: rt-con-standard-costandard-objects-wh-w-j-wh-w-j-via-recollement-fo. -/
theorem whittakerOrbitDim_eq_parabolicLongestElement (J : Set B)
    (hJ : Finite (cs.parabolicSubgroup J)) (w : W) :
    cs.whittakerOrbitDim J w = cs.length w + cs.length (cs.parabolicLongestElement J hJ) := by
  have hs := (Set.exists_max_image (cs.parabolicSubgroup J : Set W) cs.length
    (Set.toFinite (cs.parabolicSubgroup J : Set W))
    ⟨1, (cs.parabolicSubgroup J).one_mem⟩).choose_spec
  rw [CoxeterSystem.whittakerOrbitDim]
  congr 1
  apply le_antisymm
  · apply csSup_le ⟨_, Set.mem_image_of_mem _ (cs.parabolicSubgroup J).one_mem⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hs.2 x hx
  · exact le_csSup (((Set.toFinite (cs.parabolicSubgroup J : Set W)).image _).bddAbove)
      ⟨_, hs.1, rfl⟩

end OrbitDim

end SatakeStandardSanity
