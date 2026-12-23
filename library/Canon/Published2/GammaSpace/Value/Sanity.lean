import Canon.CobordismProgram.DeloopingSpectrum.Sanity
import Canon.Lemmas.HigherCat.GammaSmashLeftUnit
import Canon.Published2.GammaSpace.Bar
import Canon.Published2.GammaSpace.Shift
import Canon.Published2.GammaSpace.Value

/-!
# Tests for the values of Γ-spaces at simplicial finite pointed sets

* `nonempty_value_const`: the value at the constant simplicial set `⟨m⟩` is `A⟨m⟩`, naturally.
* `value_labels`, `value_const`: the Γ-space of the sets `⟨m⟩` has the value `K` at `K`, and a
  constant Γ-space has the same value everywhere.
* `value_ofSimplex`, `sphere_one`: the value at the circle `S^1` is the classifying space.
* `value_smash`: the values at the smash products `K ∧ ⟨m⟩` are those of the shifted Γ-space.
* `card_sphere`, `sphere_succ`: `S^n` has `k^n` simplices other than the base point in degree `k`,
  and `S^(n+1)` is the suspension of `S^n`.
-/

namespace Published2.GammaSpace.ValueSanity

universe u

open CategoryTheory Simplicial Opposite HigherCat
open CobordismProgram (sliceMap)
open CobordismProgram.DeloopingSpectrumSanity (labels)

/-- At a constant simplicial set the value is that of the Γ-space. -/
theorem nonempty_value_const (m : SegalGamma) :
    Nonempty (value.{u} ⋙ (evaluation _ _).obj ((Functor.const _).obj m) ≅
      (evaluation _ _).obj m) :=
  ⟨NatIso.ofComponents (fun A => NatIso.ofComponents (fun k => Iso.refl _) fun {k l} θ => by
    ext x
    exact congrArg (fun f : A.obj m ⟶ A.obj m => (A.obj m).map θ (f.app k x)) (A.map_id m))
      fun _ => rfl⟩

/-- The Γ-space of the finite pointed sets themselves has the value `K` at `K`. -/
theorem value_labels (K : SimplexCategoryᵒᵖ ⥤ SegalGamma) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (x : Fin ((show ℕ from K.obj k) + 1)) :
    ((value.obj labels).obj K).map θ x = (K.map θ).hom.toFun x :=
  rfl

/-- A constant Γ-space has the same value everywhere. -/
theorem value_const (X : SSet.{u}) (K : SimplexCategoryᵒᵖ ⥤ SegalGamma) :
    (value.obj ((Functor.const _).obj X)).obj K = X :=
  rfl

/-- The value at the simplicial circle is the classifying space. -/
theorem value_ofSimplex (A : SegalGamma ⥤ SSet.{u}) :
    (value.obj A).obj SegalGamma.ofSimplex = classifyingSpace A :=
  rfl

/-- The shift of a Γ-space by `K` consists of its values at the smash products with `K`. -/
theorem value_smash (A : SegalGamma ⥤ SSet.{u}) (K : SimplexCategoryᵒᵖ ⥤ SegalGamma)
    (m : SegalGamma) :
    (value.obj A).obj (K ⋙ Prod.sectL _ m ⋙ Published2.SegalGamma.smash) = (shift K A).obj m :=
  rfl

/-- The sphere `S^1` is the simplicial circle. -/
theorem sphere_one : sphere 1 = SegalGamma.ofSimplex :=
  congrArg (SegalGamma.ofSimplex ⋙ ·) SegalGamma.smashRight_flip_obj_one

/-- In degree `k` the sphere `S^n` has `k^n` simplices other than the base point. -/
theorem card_sphere (n k : ℕ) : (sphere n).obj (op ⦋k⦌) = (k ^ n : ℕ) := by
  induction n with
  | zero => rfl
  | succ n ih => exact (congrArg (fun m : ℕ => m * k) ih).trans (pow_succ k n).symm

/-- The sphere `S^(n+1)` is the suspension of `S^n`: the slices collapse exactly
`∗ × Δ[1] ∪ S^n × ∂Δ[1]`, and every other simplex of `S^n × Δ[1]` gives a different one of
`S^(n+1)`. -/
theorem sphere_succ (n : ℕ) (k : SimplexCategoryᵒᵖ) :
    let slice : Fin ((show ℕ from (sphere n).obj k) + 1) × (Δ[1] : SSet.{0}).obj k →
      Fin ((show ℕ from (sphere n).obj k) * k.unop.len + 1) :=
        fun p => (sliceMap n p.2).hom.toFun p.1
    (∀ p, slice p = 0 ↔ p.1 = 0 ∨ p.2 ∈ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).obj k) ∧
      ∀ j ≠ 0, ∃! p, slice p = j :=
  ⟨fun p => CobordismProgram.sliceMap_eq_zero_iff p.2 p.1,
    CobordismProgram.existsUnique_sliceMap_eq⟩

end Published2.GammaSpace.ValueSanity
