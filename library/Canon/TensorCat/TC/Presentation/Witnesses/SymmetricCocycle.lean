/-
Graded vector spaces in the matrix model: when the monoidal structure that a 2-cocycle puts on
the identity functor is isomorphic to the trivial one.
-/
import Canon.Lemmas.TensorCat.VecG.Cohomologous
import Canon.Lemmas.TensorCat.VecG.TensoratorCochain
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation

/-!
# Monoidal structures on the identity functor of the graded vector spaces

A 2-cocycle `ψ` on a group `G` gives the identity functor of the `G`-graded vector spaces a
monoidal structure, with the scalar `ψ g h` on `δ_g ⊗ δ_h`. If it is isomorphic to the trivial
one, then `ψ` is symmetric on commuting elements.

* `TensorCat.VecG.relabelSelfIso`: the functor is isomorphic to the identity functor.
* `TensorCat.VecG.eq_of_isMonoidal_relabel`: the symmetry of the cocycle.
-/

namespace TensorCat.VecG

universe u v

open CategoryTheory MonoidalCategory

variable {k : Type u} [CommRing k] {G : Type v} [Group G]
  {ω : groupCohomology.mulCocycles₃ G kˣ}

/-- Reading every basis and every matrix in the same category is isomorphic to the identity
functor. -/
def relabelSelfIso (ω : groupCohomology.mulCocycles₃ G kˣ) :
    relabel (ω := ω) ω ≅ 𝟭 (VecG k ω) :=
  NatIso.ofComponents (fun X => Iso.refl X) fun f =>
    (Category.comp_id f).trans (Category.id_comp f).symm

/-- If the monoidal structure with the scalars `ψ g h` on the identity functor of the graded
vector spaces is isomorphic to the trivial one, then `ψ` is symmetric on commuting elements. -/
theorem eq_of_isMonoidal_relabel [IsDomain k] (ψ : G → G → kˣ)
    (h : ∀ a b c, ω.1 a b c * ψ b c * ψ a (b * c) = ω.1 a b c * ψ a b * ψ (a * b) c)
    (e : relabel (ω := ω) ω ≅ 𝟭 (VecG k ω))
    (he : letI := relabelMonoidal ψ h; NatTrans.IsMonoidal e.hom) {g g' : G}
    (hg : g * g' = g' * g) : ψ g g' = ψ g' g := by
  let _ := relabelMonoidal ψ h
  let p : PUnit × PUnit := (PUnit.unit, PUnit.unit)
  let E : ∀ X : VecG k ω, relabelObj ω X ⟶ X := fun X => e.hom.app X
  let E' : ∀ X : VecG k ω, X ⟶ relabelObj ω X := fun X => e.inv.app X
  -- the scalars of `e` on the objects `δ_a ⊗ δ_b` and `δ_a`
  let m : G → G → k := fun a b => mat (E (single k ω a ⊗ single k ω b)) p p
  let n : G → k := fun a => mat (E (single k ω a)) PUnit.unit PUnit.unit
  have key : ∀ a b : G, (ψ a b : k) * m a b = n a * n b := by
    intro a b
    have h1 : (tensorator ψ (single k ω a) (single k ω b)).hom ≫
        E (single k ω a ⊗ single k ω b) = (E (single k ω a) ⊗ₘ E (single k ω b)) ≫ 𝟙 _ :=
      he.tensor (single k ω a) (single k ω b)
    rw [Category.comp_id, tensorator_hom] at h1
    have h2 := congrFun (congrFun (congrArg mat h1) p) p
    rw [mat_mono_comp] at h2
    exact h2
  have hd : Obj.DegPreserving (single k ω g ⊗ single k ω g') (single k ω g' ⊗ single k ω g)
      (Equiv.prodComm PUnit PUnit) := fun _ => hg.symm
  have h3 : m g' g = m g g' := by
    have h4 : relabelMap ω (mono (Equiv.prodComm PUnit PUnit) hd fun _ => 1) ≫
        E (single k ω g' ⊗ single k ω g) =
      E (single k ω g ⊗ single k ω g') ≫ mono (Equiv.prodComm PUnit PUnit) hd fun _ => 1 :=
      e.hom.naturality _
    have h5 := congrFun (congrFun (congrArg mat h4) p) p
    rw [relabelMap_mono, mat_mono_comp, mat_comp_mono, one_mul, mul_one] at h5
    exact h5
  have h6 : m g g' ≠ 0 := by
    have h4 : E (single k ω g ⊗ single k ω g') ≫ E' (single k ω g ⊗ single k ω g') = 𝟙 _ :=
      e.hom_inv_id_app _
    have h5 := congrFun (congrFun (congrArg mat h4) p) p
    rw [mat_comp_of_forall_eq _ _ _ _ p (fun _ => rfl), mat_id, Matrix.one_apply_eq] at h5
    exact left_ne_zero_of_mul_eq_one h5
  have h7 : (ψ g g' : k) * m g g' = (ψ g' g : k) * m g g' := by
    rw [key, ← h3, key, mul_comm]
  exact Units.ext (mul_right_cancel₀ h6 h7)

end TensorCat.VecG
