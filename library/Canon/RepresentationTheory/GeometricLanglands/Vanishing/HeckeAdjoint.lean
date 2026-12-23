import Canon.RepresentationTheory.GeometricLanglands.Vanishing.Averaging

noncomputable section

universe t w v u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

namespace AlgebraicGeometry.Laumon

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C]
  {F : ShriekSheafFormalism.{w} C} {κ : Type t} [Field κ] {ι : (FGAlgCat.{t} κ)ᵒᵖ ⥤ C} [ι.Full]
  [ι.Faithful] (τ : F.HalfTateTwist ι)

/-- The functor `H^{-d}_{k,E} : D(Bun_k) → D(Bun_k)`,
`K ↦ h^→_!(h^{←*}K ⊗ π^* L^d_E) ⊗ ℚ_ℓ(dk/2)[dk]` with `h^←`, `h^→` those of `Mod^{-d}_k`. It is
given by the data of `Mod^d_k` (`β : M ↪ M''`, `M''/M` torsion of length `d`, `hl = M`,
`hr = M''`, `π = M''/M : Mod^d_k → Coh^d_0`, `L = L^d_E`). Because `Mod^{-d}_k` is `Mod^d_k`
with `h^←`, `h^→` reversed, this is `K ↦ hl_!(hr^*K ⊗ π^*L) ⊗ ℚ_ℓ(dk/2)[dk]`: pull back from
the larger bundle and push forward to the smaller one. The source's `ℚ_ℓ(d·n/2)[d·n]` has `n = k`,
the rank of the bundles.
See more: fgv-whittaker-patterns, Remark 9.7.
Catalogue: rt-con-functor-h-d-k-e. -/
def negAveragingFunctor {Mod Coh Bun : C} (hl hr : Mod ⟶ Bun) (π : Mod ⟶ Coh) (L : F.D Coh)
    (d k : ℕ) : F.D Bun ⥤ F.D Bun :=
  F.pull hr ⋙ tensorRight ((F.pull π).obj L) ⋙ F.pushShriek hl ⋙ τ.normalize Bun ↑(d * k)

/-- `H^{-d}_{k,E}` unfolded on objects: `K ↦ (hl_!(hr^*K ⊗ π^*L)) ⊗ ℚ_ℓ(dk/2)[dk]`.
See more: fgv-whittaker-patterns, Remark 9.7.
Catalogue: rt-con-functor-h-d-k-e. -/
@[simp]
lemma negAveragingFunctor_obj {Mod Coh Bun : C} (hl hr : Mod ⟶ Bun) (π : Mod ⟶ Coh)
    (L : F.D Coh) (d k : ℕ) (K : F.D Bun) :
    (negAveragingFunctor τ hl hr π L d k).obj K = (τ.normalize Bun ↑(d * k)).obj
      ((F.pushShriek hl).obj ((F.pull hr).obj K ⊗ (F.pull π).obj L)) := rfl

end AlgebraicGeometry.Laumon
