import Canon.Algebra.PDG.Triangle
import Canon.Published3.PDG.TensorCone

/-!
# Tests for tensor products of shifts and cones

The isomorphisms are computed on pure tensors, which determine them.  They are natural, and that of
the cone is compatible with the inclusion of the target of the morphism.
-/

namespace Published3.PDG.TensorConeSanity

open CategoryTheory TensorProduct

universe u

variable {k : Type u} [Field k] {p : ℕ} {δ : ℤ} {A B : PDG.Alg k p δ} [Fact p.Prime] [CharP k p]

/-- Law. A morphism out of a tensor product is determined by its values at pure tensors. -/
theorem hom_ext_tmul {M N : PDG.Mod A} {V : PDG.Mod B} {f g : tensor M V ⟶ N}
    (h : ∀ (m : M.carrier) (v : V.carrier),
      f.toLinearMap (m ⊗ₜ[k] v) = g.toLinearMap (m ⊗ₜ[k] v)) : f = g := by
  refine PDG.Mod.hom_ext fun x => ?_
  change M.carrier ⊗[k] V.carrier at x
  induction x using TensorProduct.induction_on with
  | zero => exact (map_zero f.toLinearMap).trans (map_zero g.toLinearMap).symm
  | tmul m v => exact h m v
  | add x y hx hy =>
    exact (map_add f.toLinearMap x y).trans
      ((congrArg₂ (· + ·) hx hy).trans (map_add g.toLinearMap x y).symm)

/-- Value. The isomorphism of `M ⊗ V{t}` with `(M ⊗ V){t}` fixes the pure tensors. -/
theorem tensorShiftIso_hom_tmul (M : PDG.Mod A) (V : PDG.Mod B) (t : ℤ) (m : M.carrier)
    (v : V.carrier) : (tensorShiftIso M V t).hom.toLinearMap (m ⊗ₜ[k] v) = m ⊗ₜ[k] v :=
  rfl

/-- Value. The isomorphism of `M{t} ⊗ V` with `(M ⊗ V){t}` fixes the pure tensors. -/
theorem shiftTensorIso_hom_tmul (M : PDG.Mod A) (V : PDG.Mod B) (t : ℤ) (m : M.carrier)
    (v : V.carrier) : (shiftTensorIso M V t).hom.toLinearMap (m ⊗ₜ[k] v) = m ⊗ₜ[k] v :=
  rfl

/-- Value. The isomorphism of `M ⊗ cone f` with the cone of `id ⊗ f` on a pure tensor of an element
of `M` and one of the cone of `f`, which has a component in the target of `f` and `p - 1` components
in its source. -/
theorem tensorConeIso_hom_tmul (M : PDG.Mod A) {V W : PDG.Mod B} (f : V ⟶ W) (m : M.carrier)
    (w : W.carrier) (v : Fin (p - 1) → V.carrier) :
    (tensorConeIso M f).hom.toLinearMap (m ⊗ₜ[k] (w, v)) = (m ⊗ₜ[k] w, fun i => m ⊗ₜ[k] v i) :=
  rfl

/-- Law. The isomorphism of `M ⊗ V{t}` with `(M ⊗ V){t}` is natural in `V`. -/
theorem tensorShiftIso_naturality (M : PDG.Mod A) {V W : PDG.Mod B} (g : V ⟶ W) (t : ℤ) :
    (tensorFunctor.obj M).map ((PDG.Mod.shiftFunctor B t).map g) ≫ (tensorShiftIso M W t).hom =
      (tensorShiftIso M V t).hom ≫ (PDG.Mod.shiftFunctor A t).map ((tensorFunctor.obj M).map g) :=
  hom_ext_tmul fun _ _ => rfl

/-- Law. The inclusion of `M ⊗ W` in `M ⊗ cone f` goes to the inclusion in the cone of `id ⊗ f`. -/
theorem map_coneIncl_tensorConeIso (M : PDG.Mod A) {V W : PDG.Mod B} (f : V ⟶ W) :
    (tensorFunctor.obj M).map (PDG.Mod.coneIncl f) ≫ (tensorConeIso M f).hom =
      PDG.Mod.coneIncl ((tensorFunctor.obj M).map f) :=
  hom_ext_tmul fun m w => by
    refine (tensorConeIso_hom_tmul M f m w 0).trans (Prod.ext rfl (funext fun i => ?_))
    exact TensorProduct.tmul_zero _ m

end Published3.PDG.TensorConeSanity
