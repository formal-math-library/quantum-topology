import Canon.AlgebraicTopology.Spectrum.Symmetric.SuspensionSpectrum
import Canon.Published2.Spectrum.Product

/-!
# Tests of the product of spectra

* The second projections of the levels are a map of spectra too, and with it `E × W` is the
  categorical product.
* The inclusion of a factor is a section of the projection, and zero in the other factor.
* For the suspension spectrum of the interval, the structure map of the square leaves the base
  point in both factors.
-/

namespace Published2.SpectrumProductTests

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SpectrumProduct

/-- The second projections of the levels are a map of spectra. -/
theorem exists_snd : ∀ E W : SSet.Spectrum.{0}, ∃ g : product E W ⟶ W,
    ∀ n, g.app n = CartesianMonoidalCategory.snd (E.X n) (W.X n) := fun E W =>
  ⟨{ app := fun n => CartesianMonoidalCategory.snd (E.X n) (W.X n)
     base := fun _ => lift_snd _ _
     σ := fun _ => lift_snd _ _ }, fun _ => rfl⟩

/-- Two maps of spectra with the same source give a map to the product. -/
def pair {F E W : SSet.Spectrum.{0}} (a : F ⟶ E) (b : F ⟶ W) : F ⟶ product E W where
  app n := lift (a.app n) (b.app n)
  base n := (comp_lift _ _ _).trans (by rw [a.base, b.base]; rfl)
  σ n := by
    simp only [product, comp_lift, a.σ, b.σ, ← comp_whiskerRight_assoc, lift_fst, lift_snd]

/-- The two projections make `E × W` the product of `E` and `W` in the category of spectra. -/
theorem nonempty_isLimit : ∀ (E W : SSet.Spectrum.{0}) (g : product E W ⟶ W),
    (∀ n, g.app n = CartesianMonoidalCategory.snd (E.X n) (W.X n)) →
      Nonempty (IsLimit (BinaryFan.mk (SpectrumProduct.fst E W) g)) := by
  intro E W g hg
  refine ⟨BinaryFan.IsLimit.mk _ pair
    (fun a b => SSet.Spectrum.Hom.ext (funext fun n => lift_fst _ _))
    (fun a b => SSet.Spectrum.Hom.ext (funext fun n => ?_)) fun a b m h₁ h₂ =>
      SSet.Spectrum.Hom.ext (funext fun n => CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)⟩
  · exact (congrArg (lift (a.app n) (b.app n) ≫ ·) (hg n)).trans (lift_snd _ _)
  · exact (congrArg (SSet.Spectrum.Hom.app · n) h₁).trans (lift_fst _ _).symm
  · exact ((congrArg (m.app n ≫ ·) (hg n)).symm.trans
      (congrArg (SSet.Spectrum.Hom.app · n) h₂)).trans (lift_snd _ _).symm

/-- The inclusion of a factor is a section of the projection. -/
theorem inl_fst : ∀ E W : SSet.Spectrum.{0}, inl E W ≫ SpectrumProduct.fst E W = 𝟙 E :=
  fun _ _ => SSet.Spectrum.Hom.ext (funext fun _ => lift_fst _ _)

/-- The inclusion of a factor is constant in the other factor. -/
theorem inl_snd : ∀ (E W : SSet.Spectrum.{0}) (n : ℕ), (inl E W).app n ≫
    CartesianMonoidalCategory.snd (E.X n) (W.X n) = toUnit _ ≫ W.base n :=
  fun _ _ _ => lift_snd _ _

/-- The suspension spectrum of the interval, pointed at `0`. -/
abbrev suspension : SSet.Spectrum.{0} := SSet.SymmetricSpectrum.underlying.obj
  (SSet.SymmetricSpectrum.suspensionSpectrum Δ[1] (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)))

/-- The structure map of its square sends `((1, 1), t)` to `(1 ∧ t, 1 ∧ t)`, and `1 ∧ t` is not
the base point. -/
theorem σ_product_suspension :
    ∃ (x : (suspension.X 0).obj (op ⦋1⦌)) (t : (Δ[1] : SSet.{0}).obj (op ⦋1⦌))
      (y : (suspension.X 1).obj (op ⦋1⦌)), y ≠ (suspension.base 1).app (op ⦋1⦌) PUnit.unit ∧
        ((product suspension suspension).σ 0).app (op ⦋1⦌) ((x, x), t) = (y, y) := by
  refine ⟨Quotient.mk _ (SSet.stdSimplex.const 1 1 _, Fin.elim0),
    SSet.stdSimplex.objEquiv.symm (𝟙 _), _, fun h => ?_, rfl⟩
  obtain h' | ⟨h' | ⟨i, hi⟩, -⟩ := Quotient.exact h
  · exact absurd (congrArg (fun p => p.1.down.toOrderHom 0) h') (by decide)
  · exact absurd (congrArg (fun p => p.down.toOrderHom 0) h') (by decide)
  · obtain rfl : i = Fin.last 0 := Subsingleton.elim (α := Fin 1) _ _
    exact hi Function.surjective_id

end Published2.SpectrumProductTests
