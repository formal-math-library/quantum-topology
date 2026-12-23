import Canon.RepresentationTheory.GeometricLanglands.LocSys.Lisse
import Mathlib.Algebra.Homology.DerivedCategory.TStructure
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Analysis.Complex.Basic

noncomputable section

open CategoryTheory CategoryTheory.Triangulated

namespace RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys.Lisse

attribute [local instance] HasDerivedCategory.standard

/-- The canonical t-structure on the derived category `D(ℤ-Mod)`. -/
abbrev tZ : TStructure (DerivedCategory (ModuleCat.{0} ℤ)) :=
  DerivedCategory.TStructure.t

/-- The complex `F = ℤ ⊕ ℤ[2]` (`ℤ` in degrees `0` and `-2`) of `D(ℤ-Mod)`. -/
abbrev complexZ : DerivedCategory (ModuleCat.{0} ℤ) :=
  (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ) ⊞
    (DerivedCategory.singleFunctor (ModuleCat.{0} ℤ) (-2)).obj (ModuleCat.of ℤ ℤ)

/-- The Postnikov tower `(τ^{≥-n} F)_n` of `F = ℤ ⊕ ℤ[2]`, a point of the left completion
`lim_n D(ℤ)^{≥-n}` of `D(ℤ-Mod)` for its canonical t-structure (the functor `D → lim_n D^{≥-n}`
of AGKRRV §0.5.4, applied to `F`).
See more: agkrrv-restricted-variation, §0.5.4, unnumbered. -/
def postnikovTowerZ : tZ.LeftCompletionTower ⊤ where
  obj n := (tZ.truncGE (-(n : ℤ))).obj complexZ
  mem _ := trivial
  iso n :=
    haveI := tZ.isIso_truncGE_map_truncGEπ_app (-(n : ℤ)) (-((n + 1 : ℕ) : ℤ))
      (by push_cast; omega) complexZ
    (asIso ((tZ.truncGE (-(n : ℤ))).map ((tZ.truncGEπ (-((n + 1 : ℕ) : ℤ))).app complexZ))).symm

/-- The map `(i, z) ↦ z + 3i` on two copies of the closed unit disc. -/
def twoDiscsFun (p : Fin 2 × Metric.closedBall (0 : ℂ) 1) : ℂ :=
  (p.2 : ℂ) + 3 * ((p.1 : ℕ) : ℂ)

/-- `(i, z) ↦ z + 3i` is injective (the discs of radius `1` at `0` and `3` are
disjoint). -/
theorem twoDiscsFun_injective : Function.Injective twoDiscsFun := by
  rintro ⟨i, z, hz⟩ ⟨j, w, hw⟩ h
  simp only [twoDiscsFun] at h
  rw [Metric.mem_closedBall, dist_zero_right] at hz hw
  have hij : i = j := by
    by_contra hne
    have hd : ‖z - w‖ = 3 := by
      have : z - w = 3 * (((j : ℕ) : ℂ) - ((i : ℕ) : ℂ)) := by linear_combination h
      rw [this]
      fin_cases i <;> fin_cases j <;> simp_all
    have := norm_sub_le z w
    linarith
  subst hij
  have : z = w := by linear_combination h
  subst this
  rfl

/-- Two disjoint closed unit discs in `ℂ`, centred at `0` and `3`: `ι_I` for `I = {0, 1}`.
See more: ben-zvi-sakellaridis-venkatesh-relative, proof of Proposition 18.3.2, unnumbered, prose.
-/
def twoDiscs : AlgebraicGeometry.EmbeddedDiscs (Fin 2) ℂ where
  toFun := twoDiscsFun
  isEmbedding := by
    have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    exact (Continuous.isClosedEmbedding (by unfold twoDiscsFun; fun_prop)
      twoDiscsFun_injective).isEmbedding

end RT.Witnesses.RepresentationTheory.GeometricLanglands.LocSys.Lisse
