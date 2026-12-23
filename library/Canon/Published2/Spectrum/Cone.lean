import Canon.AlgebraicTopology.Spectrum.Symmetric.LevelEquivalence
import Canon.AlgebraicTopology.Spectrum.Symmetric.Linearization

/-!
# The cone on a spectrum

The reduced cone on a spectrum `E` of simplicial sets has the levels `Eₙ ∧ Δ[1]`. A map from `E`
extends over the cone exactly when it is null-homotopic.

## Main definitions

* `Published2.SpectrumCone.interval`: the simplicial set `Δ[1]`, pointed at its vertex `0`.
* `Published2.SpectrumCone.cone E`: the cone on `E`.
* `Published2.SpectrumCone.incl E`: the inclusion of `E` in its cone.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace Published2.SpectrumCone

/-- The interval `Δ[1]`, pointed at its vertex `0`. -/
abbrev interval : PointedSSet.{u} :=
  Under.mk (SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0) : 𝟙_ SSet.{u} ⟶ Δ[1])

private theorem σ_app_of_eq_base (E : SSet.Spectrum.{u}) (n : ℕ) {k : SimplexCategoryᵒᵖ}
    (t : (Δ[1] : SSet.{u}).obj k) {x : (E.X n).obj k} (hx : x = (E.base n).app k PUnit.unit) :
    (E.σ n).app k (x, t) = (E.base (n + 1)).app k PUnit.unit := by
  subst hx
  exact congrArg (fun f => f.app k (PUnit.unit, t)) (E.σ_base n)

/-- The cone on a spectrum `E` of simplicial sets: level `n` is the reduced cone `Eₙ ∧ Δ[1]`, and
the structure map is `(x ∧ s, t) ↦ σₙ(x, t) ∧ s`.

See more: standard textbooks
Convention: the interval is pointed at `0`, the vertex of the cone. -/
def cone (E : SSet.Spectrum.{u}) : SSet.Spectrum.{u} where
  X n := (PointedSSet.smashQuot (Under.mk (E.base n)) interval).right
  base n := (PointedSSet.smashQuot (Under.mk (E.base n)) interval).hom
  σ n :=
    { app k := TypeCat.ofHom fun p => Quot.map
        (fun q : (E.X n).obj k × Δ[1].obj k => ((E.σ n).app k (q.1, p.2), q.2))
        (fun _ _ h => h.imp (fun h => by rw [h]) fun h =>
          ⟨h.1.imp_left (σ_app_of_eq_base E n p.2), h.2.imp_left (σ_app_of_eq_base E n p.2)⟩) p.1
      naturality k k' θ := by
        ext ⟨⟨q⟩, t⟩
        exact congrArg (fun y => Quot.mk _ (y, (Δ[1] : SSet.{u}).map θ q.2))
          (NatTrans.naturality_apply (E.σ n) θ ((q.1, t) : (E.X n ⊗ Δ[1]).obj k)) }
  σ_base n := by
    ext k ⟨_, t⟩
    exact Quot.sound (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)
  σ_boundary n := by
    ext k ⟨⟨q⟩, t⟩
    refine Quot.sound (Or.inr ⟨Or.inl ?_, Or.inr rfl⟩)
    exact congrArg (fun f => f.app k (q.1, t)) (E.σ_boundary n)

/-- The inclusion of a spectrum in its cone at time `1`, `x ↦ x ∧ 1` in every level.

See more: standard textbooks -/
def incl (E : SSet.Spectrum.{u}) : E ⟶ cone E where
  app n :=
    { app k := TypeCat.ofHom fun x => Quot.mk _ (x, SSet.stdSimplex.const 1 1 k)
      naturality _ _ _ := rfl }
  base n := by
    ext k _
    exact Quot.sound (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)
  σ _ := rfl

end Published2.SpectrumCone
