import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Topology.Category.TopCat.Basic

/-!
# Planes with a tangential structure

A space `P` with an action of `GL(d, ℝ)`, such as the frame bundle of a vector bundle of rank `d`,
is a type of structure on real vector spaces of dimension `d`: a structure of type `P` on `V` is a
class of pairs of a frame of `V` and a point of `P`, where an invertible matrix acts on both.  The
`d`-planes of a real vector space `W` with such a structure form a space over the Grassmannian of
`W`, and a submanifold of dimension `d` of `W` gets a tangential structure by lifting its Gauss map
to this space.

## Main definitions

* `Published.Bordism.PlaneFrame d W`: the frames of the `d`-planes of `W`.
* `Published.Bordism.structuredPlanes d P W`: the space of the `d`-planes of `W` with a structure
  of type `P`.
* `Published.Bordism.structuredPlanes.plane`: the plane of a structured plane.
* `Published.Bordism.structuredPlanes.map`: the structured planes are carried along injective
  linear maps.
-/

noncomputable section

open Matrix

namespace Published.Bordism

variable {d : ℕ} {P : Type*} {W W' : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup W']
  [Module ℝ W']

variable (d W) in
/-- The frames of the `d`-planes of a real vector space `W`: the linearly independent families of
`d` vectors of `W`.  Each is a frame of the plane that it spans. -/
def PlaneFrame : Type _ :=
  {b : Fin d → W // LinearIndependent ℝ b}

namespace PlaneFrame

instance instTopologicalSpace [TopologicalSpace W] : TopologicalSpace (PlaneFrame d W) :=
  instTopologicalSpaceSubtype

/-- An invertible matrix `g` sends the frame `b` to the frame with `j`-th vector
`∑ i, (g⁻¹) i j • b i`: a frame is an isomorphism from `ℝ^d` to the plane, and it is composed
with the inverse of `g`. -/
instance instMulAction : MulAction (GL (Fin d) ℝ) (PlaneFrame d W) where
  smul g b := ⟨fun j => ∑ i, (g⁻¹).1 i j • b.1 i,
    (Matrix.linearIndependent_cols_of_isUnit (g⁻¹).isUnit).map' (Fintype.linearCombination ℝ b.1)
      (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 b.2))⟩
  one_smul b := Subtype.ext (funext fun j => by
    change ∑ i, ((1 : GL (Fin d) ℝ)⁻¹).1 i j • b.1 i = b.1 j
    simp [Matrix.one_apply])
  mul_smul g h b := Subtype.ext (funext fun j => by
    change ∑ i, ((g * h)⁻¹).1 i j • b.1 i = ∑ k, (g⁻¹).1 k j • ∑ i, (h⁻¹).1 i k • b.1 i
    simp only [_root_.mul_inv_rev, Units.val_mul, Matrix.mul_apply, Finset.sum_smul,
      Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp only [mul_comm])

/-- An injective linear map carries a frame of a plane to the frame of the image. -/
def map (f : W →ₗ[ℝ] W') (hf : Function.Injective f) (b : PlaneFrame d W) : PlaneFrame d W' :=
  ⟨f ∘ b.1, b.2.map' f (LinearMap.ker_eq_bot.2 hf)⟩

/-- Carrying frames along a linear map commutes with the action of the invertible matrices. -/
theorem map_smul (f : W →ₗ[ℝ] W') (hf : Function.Injective f) (g : GL (Fin d) ℝ)
    (b : PlaneFrame d W) : map f hf (g • b) = g • map f hf b :=
  Subtype.ext (funext fun j => by
    change f (∑ i, (g⁻¹).1 i j • b.1 i) = ∑ i, (g⁻¹).1 i j • f (b.1 i)
    simp only [_root_.map_sum, _root_.map_smul])

/-- The plane spanned by a frame does not change when an invertible matrix acts on the frame. -/
theorem span_smul (g : GL (Fin d) ℝ) (b : PlaneFrame d W) :
    Submodule.span ℝ (Set.range (g • b).1) = Submodule.span ℝ (Set.range b.1) := by
  have h (g : GL (Fin d) ℝ) (b : PlaneFrame d W) :
      Submodule.span ℝ (Set.range (g • b).1) ≤ Submodule.span ℝ (Set.range b.1) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    change ∑ i, (g⁻¹).1 i j • b.1 i ∈ Submodule.span ℝ (Set.range b.1)
    exact Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine le_antisymm (h g b) ?_
  simpa using h g⁻¹ (g • b)

end PlaneFrame

variable [MulAction (GL (Fin d) ℝ) P] [TopologicalSpace P] [TopologicalSpace W]
  [TopologicalSpace W']

variable (d P W) in
/-- The space of the `d`-planes of a real topological vector space `W` with a tangential structure
of type `P`, for a space `P` with an action of `GL(d, ℝ)`.  Its points are the classes `[b, p]` of
a frame `b` of a plane and a point `p` of `P`, where `[b g⁻¹, g p] = [b, p]` for every invertible
matrix `g`, and it has the quotient topology.  If `P` is the frame bundle of a vector bundle `E` of
rank `d`, a class is a plane with a linear isomorphism onto a fibre of `E`.

See more: schommer-pries-invertible-tft p.21
Convention: `P` is any space with an action of `GL(d, ℝ)`, the frame bundle of `E` in the source; `GL(d, ℝ)` acts on frames from the left, by composing them with the inverse; the ambient space `W` is `ℝ^m` in the source. -/
def structuredPlanes : TopCat :=
  TopCat.of (MulAction.orbitRel.Quotient (GL (Fin d) ℝ) (PlaneFrame d W × P))

namespace structuredPlanes

/-- The class of a frame and a point of `P`. -/
def mk (b : PlaneFrame d W) (p : P) : structuredPlanes d P W :=
  Quotient.mk'' (b, p)

/-- The plane of a structured plane, spanned by each of its frames: the map from the space of
structured planes to the Grassmannian. -/
def plane : structuredPlanes d P W → Submodule ℝ W :=
  Quotient.lift (fun x => Submodule.span ℝ (Set.range x.1.1)) (by
    rintro _ x ⟨g, rfl⟩
    exact x.1.span_smul g)

/-- An injective linear map carries the structured planes of its source to those of its target, by
carrying the frames. -/
def map (f : W →ₗ[ℝ] W') (hf : Function.Injective f) :
    structuredPlanes d P W → structuredPlanes d P W' :=
  Quotient.map (Prod.map (PlaneFrame.map f hf) id) (by
    rintro _ x ⟨g, rfl⟩
    exact ⟨g, Prod.ext (PlaneFrame.map_smul f hf g x.1).symm rfl⟩)

end structuredPlanes

end Published.Bordism
