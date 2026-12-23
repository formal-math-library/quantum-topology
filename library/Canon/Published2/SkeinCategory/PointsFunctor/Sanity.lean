import Canon.Published2.SkeinCategory.InducedUnion.Sanity
import Canon.Published2.SkeinCategory.PointsFunctor
import Canon.Published2.SkeinPoint.Sanity

/-!
# Tests of coloured points in disjoint planes

The points of an object, and objects and morphisms for one plane.
-/

namespace Published2.SkeinCategory.PointsFunctorSanity

open CategoryTheory InducedUnionSanity TopologicalSpace RibbonGraphB
open scoped ContDiff Manifold

universe w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (r : TensorCat.RibbonStructure C) {n : ℕ}
  {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] [T2Space N] {f : Fin n → ℝ × ℝ → N} {V : Opens N} {W : Fin n → Opens N}
  {hW : ∀ i, W i ≤ V} {hdisj : Pairwise fun i j => Disjoint (W i : Set N) (W j)}
  {hf : ∀ i p, f i p ∈ W i} (hsm : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (f i))
  (hinj : ∀ i, Function.Injective (f i))
  (hdet : ∀ i p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i) p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det)

include hsm in
/-- A family of objects goes to one point in each plane. -/
theorem pts_obj_pointsFunctor (X : Fin n → C) :
    (SkeinCat.boundary k r.twist ((pointsFunctor k r f hW hdisj hf hinj hdet).obj X)).pts =
      Set.range fun i => (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (f i)
        ⟨(1 / 2, 1 / 2), ((1, 0) : ℝ × ℝ)⟩, X i, true) := by
  refine (pts_obj k r.twist hsm hinj hdet fun i => SkeinCat.boundary k r.twist
    ((SkeinPoint.functor k r (U := ⊤) fun _ _ => trivial).obj (X i))).trans ?_
  ext a
  simp only [Set.mem_iUnion, Set.mem_range]
  refine exists_congr fun i => ?_
  have h := congrArg (fun P => (SkeinCat.boundary k r.twist P).pts)
    (SkeinPointTests.functor_obj k r (U := ⊤) (fun _ _ => trivial) (X i))
  have h' : (SkeinCat.boundary k r.twist ((SkeinPoint.functor k r (U := ⊤)
      fun _ _ => trivial).obj (X i))).pts = {(⟨(1 / 2, 1 / 2), ((1, 0) : ℝ × ℝ)⟩, X i, true)} := h
  rw [h', Set.image_singleton, Set.mem_singleton_iff, eq_comm]

/-- For one plane the functor is the functor of points and coupons of the plane, followed by the
functor that the embedding of the plane induces. -/
theorem pointsFunctor_one {g : ℝ × ℝ → N} (hg : ∀ p, g p ∈ V)
    (hsm : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ g) (hinj : Function.Injective g)
    (hdet : ∀ p, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    pointsFunctor k r (fun _ : Fin 1 => g) (W := fun _ => V) (fun _ => le_rfl)
        (fun i j h => absurd (Subsingleton.elim i j) h) (fun _ => hg) (fun _ => hinj)
        (fun _ => hdet) =
      Pi.eval (fun _ : Fin 1 => C) 0 ⋙ SkeinPoint.functor k r (U := ⊤) (fun _ _ => trivial) ⋙
        SkeinCat.induced k r.twist g (fun p _ => hg p) hinj.injOn fun p _ => hdet p :=
  congrArg (Functor.pi (fun _ : Fin 1 => SkeinPoint.functor k r (U := ⊤) fun _ _ => trivial) ⋙ ·)
    (inducedUnion_one k r.twist (fun p _ => hg p) hsm hinj hdet)

end Published2.SkeinCategory.PointsFunctorSanity
