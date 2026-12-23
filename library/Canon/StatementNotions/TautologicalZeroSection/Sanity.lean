/-
Tests for the zero section of a sum of tautological lines.
-/
import Canon.Lemmas.FurtherNotions.ConifoldContraction
import Canon.StatementNotions.TautologicalSpace.Sanity

/-!
# Tests for the zero section

It is the only section of the projection, it consists of the zero vectors, the map to the conifold
contracts it, and every other compact curve is a point.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry GromovWitten FurtherNotions
open ClassicalLanglands (restrictFun)

namespace StatementNotions.GromovWitten.TautologicalZeroSectionSanity

variable (k : Type) [Field k] (n : Type)

/-- The zero section is a section of the projection to the line. -/
theorem zeroSection_comp_hom : zeroSection k n ≫ (tautologicalSpace k n).hom = 𝟙 _ :=
  zeroSection_hom

/-- It is the only one: `O(-1)^n` has no other section. -/
theorem eq_zeroSection {s : (projectiveLine k).left ⟶ (tautologicalSpace k n).left}
    (hs : s ≫ (tautologicalSpace k n).hom = 𝟙 _) : s = zeroSection k n :=
  (TautologicalSpaceSanity.existsUnique_section k n).unique hs zeroSection_hom

variable {k n}

/-- **The zero section is the locus of the zero vectors**: a family of vectors over a chart of the
line factors through it exactly when all its fibre coordinates vanish. -/
theorem exists_comp_zeroSection_iff {S : Scheme.{0}} {i : Fin 2}
    (f : S ⟶ (standardChart k i).toScheme) (v : n → Γ(S, ⊤)) :
    (∃ φ : S ⟶ (projectiveLine k).left, φ ≫ zeroSection k n =
      AffineSpace.homOfVector f v ≫ tautologicalSpace.chart k n i) ↔ v = 0 := by
  have h0 : f ≫ AffineSpace.homOfVector (𝟙 _) 0 = AffineSpace.homOfVector f (0 : n → Γ(S, ⊤)) := by
    apply AffineSpace.hom_ext
    · simp
    · intro l
      rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
        AffineSpace.homOfVector_appTop_coord, Pi.zero_apply, Pi.zero_apply, map_zero]
  constructor
  · rintro ⟨φ, hφ⟩
    have h1 : φ = f ≫ (standardChart k i).ι := by
      have := congrArg (· ≫ (tautologicalSpace k n).hom) hφ
      simpa using this
    rw [h1, Category.assoc, ι_zeroSection, ← Category.assoc, cancel_mono, h0] at hφ
    funext l
    have := congrArg (fun m : S ⟶ 𝔸(n; standardChart k i) => m.appTop (AffineSpace.coord _ l)) hφ
    rw [AffineSpace.homOfVector_appTop_coord, AffineSpace.homOfVector_appTop_coord] at this
    exact this.symm
  · rintro rfl
    exact ⟨f ≫ (standardChart k i).ι, by rw [Category.assoc, ι_zeroSection, ← Category.assoc, h0]⟩

/-- **The resolution contracts the zero section**: the coordinates `u j l` of the vectors in the
copies of the tautological line are functions on the total space that satisfy the equations of the
conifold.  A map to the total space factors through the zero section exactly when it goes to the
singular point, where all of them vanish. -/
theorem exists_conifold_contraction : ∃ u : Fin 2 → n → Γ((tautologicalSpace k n).left, ⊤),
    (∀ i j l, restrictFun (le_top : (tautologicalSpace k n).hom ⁻¹ᵁ standardChart k i ≤ ⊤) (u j l) =
      (tautologicalSpace k n).hom.app _ (coordinateRatio k i j) *
        tautologicalSpace.fibreCoordinate k n i l) ∧
    (∀ l m, u 0 l * u 1 m = u 1 l * u 0 m) ∧
    ∀ {S : Scheme.{0}} (ψ : S ⟶ (tautologicalSpace k n).left),
      (∃ φ : S ⟶ (projectiveLine k).left, φ ≫ zeroSection k n = ψ) ↔
        ∀ j l, ψ.appTop (u j l) = 0 := by
  obtain ⟨u, hu, hmul⟩ := TautologicalSpaceSanity.exists_conifold_functions k n
  obtain rfl : u = ConifoldContraction.vectorCoordinate k := funext fun j => funext fun l =>
    TautologicalSpaceSanity.eq_of_restrictFun_eq k n fun i =>
      (hu i j l).trans (ConifoldContraction.restrictFun_vectorCoordinate k i j l).symm
  exact ⟨_, hu, hmul, ConifoldContraction.exists_comp_zeroSection_iff⟩

/-- **The zero section is the only compact curve**: over an algebraically closed field, a map to the
total space from a connected reduced proper scheme is constant or factors through the zero
section. -/
theorem exists_comp_or_exists_comp_zeroSection [IsAlgClosed k] {C : Scheme.{0}}
    (ψ : C ⟶ (tautologicalSpace k n).left)
    [IsProper (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom)] [IsReduced C]
    [ConnectedSpace C] :
    (∃ x : Spec (CommRingCat.of k) ⟶ (tautologicalSpace k n).left,
      (ψ ≫ (tautologicalSpace k n).hom ≫ (projectiveLine k).hom) ≫ x = ψ) ∨
      ∃ φ : C ⟶ (projectiveLine k).left, φ ≫ zeroSection k n = ψ :=
  ConifoldContraction.exists_comp_or_exists_comp_zeroSection ψ

end StatementNotions.GromovWitten.TautologicalZeroSectionSanity

end
