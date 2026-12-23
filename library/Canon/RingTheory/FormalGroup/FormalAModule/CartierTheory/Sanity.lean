import Canon.Lemmas.ComplementaryLemmas.FormalGroup.CurveLifting
import Canon.RingTheory.FormalGroup.FormalAModule.CartierTheory

namespace ComplementaryLemmas.CurveLifting

universe u v

open IsLocalRing CategoryTheory MvFormalAModule

variable {A : Type u} [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
  [Finite (ResidueField A)] {K : Type*} [Field K] [Algebra A K] [IsFractionRing A K] {π : A}
  (hπ : Irreducible π) {q : ℕ} (hq : 2 ≤ q) (W : RamifiedWittVectorFunctor.{u, v} A π q)
  (l : Type v) [Field l] [PerfectField l] [Algebra A l] [Algebra (ResidueField A) l]
  [IsScalarTower A (ResidueField A) l]

omit [Finite (ResidueField A)] [PerfectField l] in
include hπ in
/-- `l` is an extension of `k = A/π`: `π` is `0` in `l`. -/
theorem algebraMap_uniformizer : algebraMap A l π = 0 := by
  have h : algebraMap A (ResidueField A) π = 0 :=
    (residue_eq_zero_iff π).2 ((mem_maximalIdeal π).2 hπ.not_isUnit)
  rw [IsScalarTower.algebraMap_apply A (ResidueField A) l, h, map_zero]

/-- Degenerate case: a formal `A`-module of dimension `0` has `A`-height `0` and its only curve is
`0`; with `M = 0` it is an instance of the set-up. -/
theorem nonempty_of_dim_zero (h : Nat.card (ResidueField A) = q) (Γ : MvFormalAModule A l 0) :
    Nonempty (CurveLiftingSetup K hπ hq W l Γ PUnit.{1}) := by
  have hs : Subsingleton Γ.law.Curve :=
    ⟨fun γ δ ↦ by cases γ; cases δ; congr; exact funext fun i ↦ i.elim0⟩
  exact ⟨{
    card_residueField := h
    finiteHeight := by
      have h0 : Γ.aHeight K hπ ≤ 0 := sInf_le ⟨0, ⟨Fin.elim0, fun _ ↦ ⟨Fin.elim0, 0,
        InfiniteDimFormalAModule.Curve.ext (funext fun i ↦ i.elim0)⟩,
        fun _ _ ↦ funext fun i ↦ i.elim0⟩, Nat.cast_zero⟩
      exact fun ht ↦ by simp [ht] at h0
    toCurve := fun _ ↦ 0
    injective := fun _ _ _ ↦ rfl
    range_eq := Set.ext fun γ ↦ ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦
      ⟨PUnit.unit, Subsingleton.elim _ _⟩⟩
    map_add := fun _ _ ↦ Subsingleton.elim _ _
    η := 0
    toCurve_η := fun _ ↦ Subsingleton.elim _ _
    ζ := 0
    toCurve_ζ := fun _ ↦ Subsingleton.elim _ _
    toCurve_teichmuller := fun _ _ ↦ Subsingleton.elim _ _
    verschiebung_smul := fun _ _ ↦ rfl }⟩

/-- Example, in equal and in mixed characteristic: the Lubin–Tate formal `A`-module over a perfect
extension `l` of `k`, of dimension and `A`-height `1`, with `W_∞(l)` for its q-typical curves. -/
theorem exists_curveLiftingSetup (A : Type u) [CommRing A] [IsDomain A] [IsDiscreteValuationRing A]
    [Finite (ResidueField A)] (K : Type u) [Field K] [Algebra A K] [IsFractionRing A K] {π : A}
    (hπ : Irreducible π) {q : ℕ} (hq : 2 ≤ q) (hcard : Nat.card (ResidueField A) = q)
    (W : RamifiedWittVectorFunctor.{u, u} A π q) (l : Type u) [Field l] [PerfectField l]
    [Algebra A l] [Algebra (ResidueField A) l] [IsScalarTower A (ResidueField A) l] :
    ∃ Γ : MvFormalAModule A l 1, Γ.aHeight K hπ = 1 ∧
      Nonempty (CurveLiftingSetup K hπ hq W l Γ (W.toFunctor.obj (CommAlgCat.of A l))) :=
  ⟨_, FunctionalEquation.aHeight_lubinTateModule K hπ hcard hq l,
    ⟨FunctionalEquation.curveLiftingSetup K hπ hcard hq W l⟩⟩

end ComplementaryLemmas.CurveLifting
