import Canon.Lemmas.ComplementaryLemmas.GeodesicSimplex
import Canon.RepresentationTheory.Homological.GroupCohomology.SurfaceGroup
import Mathlib.RepresentationTheory.Homological.GroupHomology.Basic

namespace ComplementaryLemmas.SurfaceGroupSanity

open groupHomology UpperHalfPlane
open scoped MatrixGroups

noncomputable section

variable {G X Y : Type} [Group G] [MulAction G X] [TopologicalSpace X] [TopologicalSpace Y]

/-- The `i`-th face of a singular simplex. -/
def singularFace {n : ℕ} (i : Fin (n + 2)) (s : C(stdSimplex ℝ (Fin (n + 2)), Y)) :
    C(stdSimplex ℝ (Fin (n + 1)), Y) :=
  s.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map _⟩

/-- The boundary of singular chains of a space `Y`. -/
def singularBoundary (n : ℕ) :
    (C(stdSimplex ℝ (Fin (n + 2)), Y) →₀ ℤ) →+ (C(stdSimplex ℝ (Fin (n + 1)), Y) →₀ ℤ) :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.mapDomain.addMonoidHom (singularFace i)

theorem singularBoundary_single {n : ℕ} (s : C(stdSimplex ℝ (Fin (n + 2)), Y)) (a : ℤ) :
    singularBoundary n (Finsupp.single s a) =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • Finsupp.single (singularFace i s) a := by
  simp [singularBoundary]

/-- The image of a singular chain under a continuous map. -/
def push (p : C(X, Y)) (n : ℕ) :
    (C(stdSimplex ℝ (Fin (n + 1)), X) →₀ ℤ) →+ (C(stdSimplex ℝ (Fin (n + 1)), Y) →₀ ℤ) :=
  Finsupp.mapDomain.addMonoidHom p.comp

/-- **The chain of a bar cycle is a cycle in the orbit space.** For a map `p` from `X` that is
constant on the orbits of `G`, the boundary of the image of the singular chain of a bar chain is the
image of the singular chain of its boundary, the boundary in Mathlib's complex for the homology of
`G` with trivial coefficients `ℤ`.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
theorem singularBoundary_push_barToSingular (σ : Straightening G X) (z₀ : X) (p : C(X, Y))
    (hp : ∀ (g : G) x, p (g • x) = p x) (n : ℕ) (c : (Fin (n + 1) → G) →₀ ℤ) :
    singularBoundary n (push p (n + 1) (barToSingular σ z₀ (n + 1) c)) =
      push p n (barToSingular σ z₀ n (inhomogeneousChains.d (Rep.trivial ℤ G ℤ) n c)) := by
  have hb (m : ℕ) (g : Fin m → G) (a : ℤ) : push p m (barToSingular σ z₀ m (Finsupp.single g a)) =
      Finsupp.single (p.comp (σ.toFun m (barVertices z₀ g))) a := by
    simp [push, barToSingular]
  have hf (g : Fin (n + 1) → G) (i : Fin (n + 2)) (w : Fin n → G) (b : G)
      (hw : Fin.partialProd g ∘ i.succAbove = b • Fin.partialProd w) :
      singularFace i (p.comp (σ.toFun (n + 1) (barVertices z₀ g))) =
        p.comp (σ.toFun n (barVertices z₀ w)) := ContinuousMap.ext fun t => by
    have hv : barVertices z₀ g ∘ i.succAbove = b • barVertices z₀ w := funext fun j =>
      (congrArg (· • z₀) (congrFun hw j)).trans (mul_smul _ _ _)
    refine (congrArg p (σ.face n _ i t)).trans ?_
    rw [hv, σ.smul, hp]
    rfl
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c c' h h' => simp only [map_add, h, h']
  | single g a =>
    rw [hb, singularBoundary_single, inhomogeneousChains.d_single, map_add, map_add, hb, map_sum,
      map_sum, Fin.sum_univ_succ,
      hf g 0 (Fin.tail g) (g 0) (funext fun i => Fin.partialProd_succ' g i), Fin.val_zero, pow_zero,
      one_smul]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => ?_)
    rw [hf g j.succ _ 1 ((Fin.partialProd_contractNth g j).symm.trans (one_smul G _).symm),
      map_zsmul, map_zsmul, hb, Fin.val_succ]

/-- The edge of the bar simplex `(g)` runs from `z₀` to `g z₀`: its boundary is the point `g z₀`
minus the point `z₀`.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
theorem singularBoundary_barToSingular_one (σ : Straightening G X) (z₀ : X) (g : G) :
    singularBoundary 0 (barToSingular σ z₀ 1 (Finsupp.single (fun _ => g) 1)) =
      Finsupp.single (.const _ (g • z₀)) 1 - Finsupp.single (.const _ z₀) 1 := by
  have hf (i : Fin 2) : singularFace i (σ.toFun 1 (barVertices z₀ fun _ => g)) =
      .const _ (barVertices z₀ (fun _ => g) (i.succAbove 0)) := ContinuousMap.ext fun t => by
    have ht : t = stdSimplex.vertex 0 := Subsingleton.elim (α := stdSimplex ℝ (Fin 1)) t _
    refine (σ.face 0 _ i t).trans ?_
    rw [ht, σ.vertex]
    rfl
  have hb : barToSingular σ z₀ 1 (Finsupp.single (fun _ => g) 1) =
      Finsupp.single (σ.toFun 1 (barVertices z₀ fun _ => g)) 1 := by simp [barToSingular]
  have h₁ : Fin.partialProd (fun _ : Fin 1 => g) 1 = g := by simp [Fin.partialProd]
  rw [hb, singularBoundary_single, Fin.sum_univ_two, hf, hf]
  simp [barVertices, sub_eq_add_neg, h₁]

/-- The geodesic simplices of the hyperbolic plane are a straightening, for the action of
`SL(2, ℝ)` by Möbius transformations.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
def geodesic : Straightening SL(2, ℝ) ℍ where
  toFun := GeodesicSimplex.filling
  vertex _ v i := GeodesicSimplex.point_single v i
  face _ v i t := GeodesicSimplex.point_map i.succAbove v t
  smul g _ v t := GeodesicSimplex.point_smul g v t

/-- The edges of the geodesic straightening are geodesic segments.
Catalogue: qt-con-fundamental-cycle-of-m-represented-in-group-bar-homology. -/
theorem dist_geodesic_edge (z : Fin 2 → ℍ) (t : stdSimplex ℝ (Fin 2)) :
    dist (z 0) (geodesic.toFun 1 z t) + dist (geodesic.toFun 1 z t) (z 1) = dist (z 0) (z 1) :=
  GeodesicSimplex.dist_add_dist_edge z t

end

end ComplementaryLemmas.SurfaceGroupSanity
