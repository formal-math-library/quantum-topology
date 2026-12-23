import Canon.Lemmas.RibbonGraph.Surface.FamilyTangent
import Canon.Lemmas.RibbonGraph.Surface.Verticals
import Canon.RibbonGraph.Skein

/-!
# Framed braids in a surface and their ribbon tangles

Finitely many framed points of a surface that move without meeting form a framed braid. Drawn in
the thickened surface, each point at the height that is the time, they are the ribbons of a ribbon
tangle, which is a morphism of the skein category of the surface.

## Main definitions

* `Published2.SkeinCategory.FramedMotion`: framed braids in a surface.
* `Published2.SkeinCategory.FramedMotion.object`: the object formed by the moving points at a time.
* `Published2.SkeinCategory.FramedMotion.diagram`: the ribbon diagram of a framed braid.
* `Published2.SkeinCategory.FramedMotion.tangle`: its morphism of the skein category.
-/

open Bundle CategoryTheory MonoidalCategory RibbonGraphB Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Published2.SkeinCategory

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]

/-- A **framed braid** with `n` strands in the surface `V`, an open subset of the surface `N`: the
motion of `n` framed points in `V` during the time from `0` to `1`.

At the time `t` the point `i` is at the base point of the tangent vector `point i t` of `N`, and
this vector, which is not zero, is its framing. The vectors depend smoothly on the time, and two
points are never at the same place. Near the times `0` and `1` the points and their framings stand
still.

See more: standard textbooks
Convention: Ko and Smolinsky, The framed braid group and 3-manifolds; a strand is framed by a vector field of the surface along it, the strands are smooth and vertical near their ends, and the set of the end points need not be that of the initial points. -/
structure FramedMotion (V : Opens N) (n : ℕ) where
  /-- The framed points at each time. -/
  point (i : Fin n) (t : ℝ) : TangentBundle 𝓘(ℝ, ℝ × ℝ) N
  contMDiff_point (i : Fin n) : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ (point i)
  proj_mem (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (point i t).proj ∈ V
  proj_injective (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : Function.Injective fun i => (point i t).proj
  framing_ne_zero (i : Fin n) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (point i t).snd ≠ 0
  eventually_eq_start (i : Fin n) : ∀ᶠ t in 𝓝[Icc 0 1] (0 : ℝ), point i t = point i 0
  eventually_eq_end (i : Fin n) : ∀ᶠ t in 𝓝[Icc 0 1] (1 : ℝ), point i t = point i 1

namespace FramedMotion

variable {V : Opens N} {n : ℕ} (β : FramedMotion V n) {C : Type u} (X : Fin n → C)
  (d : Fin n → Bool)

/-- The framed points of the framed braid `β` at the time `t`, the point `i` with the colour `X i`
and the direction `d i`: an object of the skein category of the surface.

See more: cooke-excision-skein-categories p.5 -/
def object (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C where
  pts := range fun i => (β.point i t, X i, d i)
  finite := finite_range _
  mem_surface := by
    rintro _ ⟨i, rfl⟩
    exact β.proj_mem i t ht
  framing_ne_zero := by
    rintro _ ⟨i, rfl⟩
    exact β.framing_ne_zero i t ht
  position_injective := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    rw [β.proj_injective t ht h]

variable [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [IsOrientedAtlas N]

/-- The **ribbon diagram of a framed braid** `β` in the surface `V`, whose strand `i` has the
colour `X i` and the direction `d i`: there is no coupon, and the ribbon `i` passes at the height
`s` over the place of the point `i` at the time `s` and has the framing of the point there. It goes
from the points at the time `0` to the points at the time `1`.

See more: cooke-excision-skein-categories p.5
See more: cooke-excision-skein-categories p.9 -/
def diagram : SurfaceDiagram V (β.object X d 0 (left_mem_Icc.2 zero_le_one))
    (β.object X d 1 (right_mem_Icc.2 zero_le_one)) where
  graph := strandsGraph n d
  colouring := ⟨X, fun c => c.elim0⟩
  strand i s := ((β.point i s).proj, s)
  framing i s := (((β.point i s).snd : ℝ × ℝ).1, ((β.point i s).snd : ℝ × ℝ).2, 0)
  plaque c := c.elim0
  boundary_covered := by
    rintro (_ | _) _ ⟨i, rfl⟩
    · exact ⟨(i, false), strandsGraph_isFree _ _ _, rfl⟩
    · exact ⟨(i, true), strandsGraph_isFree _ _ _, rfl⟩
  plaque_upward c := c.elim0
  strand_contMDiff i := ⟨(contMDiff_proj (TangentSpace 𝓘(ℝ, ℝ × ℝ))).comp (β.contMDiff_point i),
    contDiff_id⟩
  framing_contMDiff i := ⟨β.contMDiff_point i, contDiff_const⟩
  plaque_contMDiff c := c.elim0
  framing_independent i s hs := by
    refine SkeinCat.linearIndependent_of_snd_ne_zero ?_ (β.framing_ne_zero i s hs)
    simp [spaceDeriv]
  plaque_immersion c := c.elim0
  annular_periodic i hi := absurd hi (by simp)
  strand_injective i j s s' hs _ h := by
    obtain rfl : s = s' := congrArg Prod.snd h
    exact ⟨β.proj_injective s hs (congrArg Prod.fst h), Or.inl rfl⟩
  plaque_injective c := c.elim0
  strand_plaque _ c := c.elim0
  legs_attached c := c.elim0
  strand_mem i s hs h := ⟨β.proj_mem i s hs,
    lt_of_le_of_ne hs.1 (h false (strandsGraph_isFree _ _ _)).symm,
    lt_of_le_of_ne hs.2 (h true (strandsGraph_isFree _ _ _))⟩
  plaque_mem c := c.elim0
  free_end := by
    rintro ⟨i, e⟩ -
    have hd : d i = ((e == d i) == e) := by
      generalize d i = b
      cases e <;> cases b <;> rfl
    let ν (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) N) : ℝ × ℝ × ℝ :=
      ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0)
    cases e
    · refine ⟨false, _, ⟨i, rfl⟩, rfl, hd, rfl, rfl, ?_⟩
      filter_upwards [β.eventually_eq_start i] with s hs
      exact ⟨congrArg (·.proj) hs, congrArg ν hs⟩
    · refine ⟨true, _, ⟨i, rfl⟩, rfl, hd, rfl, rfl, ?_⟩
      filter_upwards [β.eventually_eq_end i] with s hs
      exact ⟨congrArg (·.proj) hs, congrArg ν hs⟩

variable [BraidedCategory C] [Preadditive C] (k : Type w) [CommRing k] [Linear k C]
  [MonoidalPreadditive C] [MonoidalLinear k C] (θ : 𝟭 C ≅ 𝟭 C)

/-- The **ribbon tangle of a framed braid** `β` in the surface `V`, as a morphism of the skein
category of `V`: its strand `i` has the colour `X i` and the direction `d i`, and it goes from the
framed points of `β` at the time `0` to the framed points at the time `1`.

See more: cooke-excision-skein-categories p.9
See more: cooke-excision-skein-categories p.9 -/
def tangle : SkeinCat.obj k θ (β.object X d 0 (left_mem_Icc.2 zero_le_one)) ⟶
    SkeinCat.obj k θ (β.object X d 1 (right_mem_Icc.2 zero_le_one)) :=
  SkeinCat.homMk k θ (β.diagram X d)

end FramedMotion

end Published2.SkeinCategory
