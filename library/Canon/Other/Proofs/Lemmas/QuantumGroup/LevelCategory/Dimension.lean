import Canon.Other.Proofs.Lemmas.QuantumGroup.LevelCategory.SimpleClasses
import Canon.Other.Proofs.Lemmas.Category.Modular.PositiveDimensions
import Canon.Other.Proofs.Lemmas.QuantumInvariant.SphereValue

/-!
# The dimension of a level category and the invariant of the sphere

In a category of `G_k` the classes of simple objects are indexed by the alcove and have positive
real dimensions, so the dimension of the category is a positive real `w`, and at the root `√w` the
three-sphere has the invariant `1 / √w`.

## Main results

* `Canon.LusztigSpecialisation.hasPositiveDimensions_of_isLevelCategory`
* `Canon.LusztigSpecialisation.nonempty_simpleClass_equiv_of_isLevelCategory`
* `Canon.LusztigSpecialisation.exists_sphericalDim_sphereValue_of_isLevelCategory`
-/

noncomputable section

open CategoryTheory MonoidalCategory
open scoped Manifold

namespace Canon

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}
  {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [RigidCategory C] [BraidedCategory C] [RibbonCategory C]
  (hD : D.IsNormalisedSimple) (hdvd : D.lacingNumber ∣ ℓ)
  (hle : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ) (h : IsLevelCategory D ℓ Set.univ C)

include hD hdvd hle h

/-- The simple objects of a level category have positive dimensions. -/
theorem hasPositiveDimensions_of_isLevelCategory : HasPositiveDimensions C := by
  obtain ⟨s, hs, hd⟩ := exists_pos_dim_splittingFamily_of_isLevelCategory hD hdvd hle h
  intro X hX
  obtain ⟨a, ⟨e⟩⟩ := hs.exists_iso_of_simple X
  obtain ⟨r, hr, hr'⟩ := hd a
  exact ⟨r, hr, (catDim_congr e).trans hr'⟩

/-- The classes of simple objects of a level category are indexed by the alcove. -/
theorem nonempty_simpleClass_equiv_of_isLevelCategory :
    Nonempty (SimpleClass C ≃ ↥(D.fundamentalAlcove ℓ)) := by
  obtain ⟨s, hs, -⟩ := exists_pos_dim_splittingFamily_of_isLevelCategory hD hdvd hle h
  have := fun a => hs.simple a
  refine ⟨(Equiv.ofBijective _ hs.bijective_simpleClass_mk).symm.trans
    (Equiv.ofBijective (fun n => ⟨fun i => (n.1 i : ℤ), n.2⟩) ⟨fun a b e => ?_, fun μ => ?_⟩)⟩
  · exact Subtype.ext (funext fun i => Int.natCast_inj.1 (congrFun (congrArg Subtype.val e) i))
  · have hμ : ∀ i, ((μ.1 i).toNat : ℤ) = μ.1 i := fun i => Int.toNat_of_nonneg (by
      have := μ.2.1 i
      simp [CartanDatum.weylVector] at this
      omega)
    exact ⟨⟨fun i => (μ.1 i).toNat, by simpa only [hμ] using μ.2⟩, Subtype.ext (funext hμ)⟩

end LusztigSpecialisation

namespace LusztigSpecialisation

variable {I : Type} [Fintype I] {D : CartanDatum I} {ℓ : ℕ}
  {C : Type 1} [Category.{0} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [BraidedCategory C]
  [RibbonCategory C] [IsModularCategory ℂ C] [Finite (SimpleClass C)]

/-- In a category of `G_k` the dimensions are real, the dimension of the category is a positive
real `w`, and with `√w` as root the value on the sphere is `1 / √w`. -/
theorem exists_sphericalDim_sphereValue_of_isLevelCategory (hD : D.IsNormalisedSimple)
    (hdvd : D.lacingNumber ∣ ℓ) (hle : D.lacingNumber * D.dualCoxeterNumber ≤ ℓ)
    (h : IsLevelCategory D ℓ Set.univ C) :
    (∀ i : SimpleClass C, (qdim ℂ i.rep).im = 0) ∧
      ∃ w : ℝ, 0 < w ∧ sphericalDim ℂ C = (w : ℂ) ∧
        IsReshetikhinTuraevValue ℂ C (Real.sqrt w : ℂ) (ManifoldOrientation.sphere 3)
          ((Real.sqrt w : ℂ))⁻¹ := by
  have := Fintype.ofFinite (SimpleClass C)
  choose r hr e using fun c : SimpleClass C =>
    (hasPositiveDimensions_of_isLevelCategory hD hdvd hle h).exists_qdim_eq c.rep
  obtain ⟨f⟩ := nonempty_simpleClass_equiv_of_isLevelCategory hD hdvd hle h
  have : Nonempty (SimpleClass C) :=
    ⟨f.symm ⟨0, hD.1.zero_mem_fundamentalAlcove hdvd hle⟩⟩
  have hw : 0 < ∑ c, r c ^ 2 :=
    Finset.sum_pos (fun c _ => pow_pos (hr c) 2) Finset.univ_nonempty
  have hdim : sphericalDim ℂ C = ((∑ c, r c ^ 2 : ℝ) : ℂ) := by
    rw [sphericalDim, Complex.ofReal_sum]
    convert Finset.sum_congr rfl fun c _ => ?_
    rw [e c, Complex.ofReal_pow]
  refine ⟨fun c => by rw [e c, Complex.ofReal_im], _, hw, hdim,
    isReshetikhinTuraevValue_sphere ℂ C _ ?_⟩
  rw [hdim, ← Complex.ofReal_pow, Real.sq_sqrt hw.le]

end LusztigSpecialisation

end Canon

end
