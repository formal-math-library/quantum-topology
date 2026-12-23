/-
The mapping class group of an oriented smooth manifold with boundary and marked points, in
particular of a surface.
-/
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
import Mathlib.Algebra.Category.Grp.Basic
import Canon.Manifold.Orientation
import Canon.Lemmas.Manifold.OrientationPreserves
import Canon.Topology.IsotopyClasses

/-!
# Mapping class groups of surfaces

Let `S` be a smooth manifold modelled on `I : ModelWithCorners ℝ E H` (a surface when `E` has
dimension two), with an orientation `o`, and let `P` be a set of marked points of `S`.

## Main definitions

* `Surface.diffeoGroup o P`: the group `Diff⁺(S, ∂S; P)` of orientation-preserving
  diffeomorphisms of `S` that fix the boundary pointwise and map `P` onto itself, as a subgroup
  of the group `S ≃ₜ S` of self-homeomorphisms.
* `Surface.SmoothIsotopicThrough I G f g`: the self-homeomorphisms `f` and `g` are joined by a
  smooth isotopy, a family of members of the group `G` that is smooth in time and point
  together.
* `Surface.smoothIsotopicToOne o P`: the normal subgroup of `Surface.diffeoGroup o P` of members
  smoothly isotopic to the identity through `Surface.diffeoGroup o P`.
* `Surface.Mod o P`: the mapping class group, the quotient group of `Surface.diffeoGroup o P` by
  `Surface.smoothIsotopicToOne o P`, bundled as a group.

A closed surface without marked points is the case `P = ∅`.  Punctures can be given either as
marked points of a compact surface or by removing them from the surface; mapping classes may
permute them.

## Main statements

* `Surface.Mod.mk_eq_mk_iff`: two diffeomorphisms have the same mapping class exactly when they
  are smoothly isotopic through `Surface.diffeoGroup o P`.
* `Surface.SmoothIsotopicThrough.isotopicThrough`: a smooth isotopy through `G` is an isotopy
  through `G` in the sense of `Homeomorph.IsotopicThrough`, a path for the compact-open
  topology.
-/

open scoped Manifold ContDiff

namespace Homeomorph

variable {X : Type*} [TopologicalSpace X] (A : Set X)

/-- The self-homeomorphisms of `X` that fix every point of the set `A`. -/
def fixing : Subgroup (X ≃ₜ X) where
  carrier := {f | ∀ x ∈ A, f x = x}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {f g} hf hg x hx => by
    change f (g x) = x
    rw [hg x hx, hf x hx]
  inv_mem' := fun {f} hf x hx => by
    change f.symm x = x
    rw [Homeomorph.symm_apply_eq, hf x hx]

/-- The self-homeomorphisms of `X` that map the set `A` onto itself. -/
def preserving : Subgroup (X ≃ₜ X) where
  carrier := {f | f '' A = A}
  one_mem' := Set.image_id A
  mul_mem' := fun {f g} hf hg => by
    change (f ∘ g) '' A = A
    change f '' A = A at hf
    change g '' A = A at hg
    rw [Set.image_comp, hg, hf]
  inv_mem' := fun {f} hf => by
    change f.symm '' A = A
    change f '' A = A at hf
    conv_lhs => rw [← hf]
    rw [← Set.image_comp, f.symm_comp_self, Set.image_id]

end Homeomorph

namespace Surface

section Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  (G : Subgroup (S ≃ₜ S)) (f g : S ≃ₜ S)

/-- The self-homeomorphisms `f` and `g` of the manifold `S` are *smoothly isotopic through* the
group `G`: there is a family `F t` of members of `G`, one for each real time `t`, such that
`(t, x) ↦ F t x` is a smooth map from `ℝ × S` to `S`, with `F 0 = f` and `F 1 = g`. -/
def SmoothIsotopicThrough : Prop :=
  ∃ F : ℝ → S ≃ₜ S, (∀ t, F t ∈ G) ∧
    ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun p : ℝ × S => F p.1 p.2) ∧ F 0 = f ∧ F 1 = g

variable {I G f g}

/-- The first of two maps smoothly isotopic through `G` belongs to `G`. -/
theorem SmoothIsotopicThrough.mem_left (h : SmoothIsotopicThrough I G f g) : f ∈ G := by
  obtain ⟨F, hF, -, rfl, -⟩ := h
  exact hF 0

/-- The second of two maps smoothly isotopic through `G` belongs to `G`. -/
theorem SmoothIsotopicThrough.mem_right (h : SmoothIsotopicThrough I G f g) : g ∈ G := by
  obtain ⟨F, hF, -, -, rfl⟩ := h
  exact hF 1

/-- A smooth member of `G` is smoothly isotopic to itself, by the constant family. -/
theorem SmoothIsotopicThrough.refl (hf : f ∈ G) (hs : ContMDiff I I ∞ f) :
    SmoothIsotopicThrough I G f f :=
  ⟨fun _ => f, fun _ => hf, hs.comp contMDiff_snd, rfl, rfl⟩

/-- Smooth isotopy is symmetric: run the family backwards. -/
theorem SmoothIsotopicThrough.symm (h : SmoothIsotopicThrough I G f g) :
    SmoothIsotopicThrough I G g f := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  refine ⟨fun t => F (1 - t), fun t => hF _, ?_, by simp, by simp⟩
  have h1 : ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × S => 1 - p.1) :=
    ((contDiff_const.sub contDiff_id).contMDiff).comp contMDiff_fst
  exact hs.comp (h1.prodMk contMDiff_snd)

/-- Smooth isotopies through a group can be multiplied stage by stage. -/
theorem SmoothIsotopicThrough.mul {f' g' : S ≃ₜ S} (h : SmoothIsotopicThrough I G f g)
    (h' : SmoothIsotopicThrough I G f' g') : SmoothIsotopicThrough I G (f * f') (g * g') := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  obtain ⟨F', hF', hs', rfl, rfl⟩ := h'
  exact ⟨fun t => F t * F' t, fun t => mul_mem (hF t) (hF' t),
    hs.comp (contMDiff_fst.prodMk hs'), rfl, rfl⟩

/-- Smooth isotopy through a group is transitive, when the middle map has a smooth inverse. -/
theorem SmoothIsotopicThrough.trans {k : S ≃ₜ S} (h : SmoothIsotopicThrough I G f g)
    (h' : SmoothIsotopicThrough I G g k) (hg : ContMDiff I I ∞ g.symm) :
    SmoothIsotopicThrough I G f k := by
  have h1 : SmoothIsotopicThrough I G g⁻¹ g⁻¹ :=
    SmoothIsotopicThrough.refl (inv_mem h.mem_right) hg
  have h2 := (h'.mul h1).mul h
  simpa using h2

/-- A smooth isotopy through `G` is in particular an isotopy through `G`: restricted to times
between 0 and 1 it is a path from `f` to `g` for the compact-open topology, with every stage in
`G`. -/
theorem SmoothIsotopicThrough.isotopicThrough (h : SmoothIsotopicThrough I G f g) :
    Homeomorph.IsotopicThrough G f g := by
  obtain ⟨F, hF, hs, rfl, rfl⟩ := h
  have hc : Continuous (fun p : ℝ × S => F p.1 p.2) := hs.continuous
  refine ⟨⟨⟨⟨fun p => F p.1 p.2, ?_⟩, ?_, ?_⟩, ?_⟩⟩
  · exact hc.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  · intro x
    simp
  · intro x
    simp
  · intro t
    exact ⟨F t, hF t, rfl⟩

end Isotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The self-homeomorphisms of the oriented smooth manifold `S` that are smooth with smooth
inverse and preserve the orientation `o`. -/
def orientationPreserving : Subgroup (S ≃ₜ S) where
  carrier := {f | ContMDiff I I ∞ f ∧ ContMDiff I I ∞ f.symm ∧ o.Preserves o f}
  one_mem' := ⟨contMDiff_id, contMDiff_id, Manifold.Orientation.Preserves.id o⟩
  mul_mem' := fun {f g} hf hg =>
    ⟨hf.1.comp hg.1, hg.2.1.comp hf.2.1,
      hf.2.2.comp hg.2.2 (hf.1.mdifferentiable (by simp)) (hg.1.mdifferentiable (by simp))⟩
  inv_mem' := fun {f} hf =>
    ⟨hf.2.1, hf.1, hf.2.2.of_inverse f.apply_symm_apply (hf.1.mdifferentiable (by simp))
      (hf.2.1.mdifferentiable (by simp))⟩

/-- The group `Diff⁺(S, ∂S; P)` of an oriented smooth manifold `S` with a set `P` of marked
points: the self-homeomorphisms of `S` that are smooth with smooth inverse, preserve the
orientation, fix every boundary point of `S`, and map `P` onto itself (they may permute the
marked points).

See more: birman-brendle-braids-survey p.6
Convention: stated for an oriented manifold of any dimension (a surface is the two-dimensional case); a diffeomorphism is a homeomorphism that is smooth with smooth inverse; punctures are marked points, preserved as a set (they may be permuted); boundary points are fixed pointwise. -/
def diffeoGroup : Subgroup (S ≃ₜ S) :=
  orientationPreserving o ⊓ Homeomorph.fixing (I.boundary S) ⊓ Homeomorph.preserving P

variable {o P}

/-- A member of `Surface.diffeoGroup o P` is a smooth map. -/
theorem contMDiff_of_mem_diffeoGroup {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) :
    ContMDiff I I ∞ f :=
  hf.1.1.1

/-- The inverse of a member of `Surface.diffeoGroup o P` is a smooth map. -/
theorem contMDiff_symm_of_mem_diffeoGroup {f : S ≃ₜ S} (hf : f ∈ diffeoGroup o P) :
    ContMDiff I I ∞ f.symm :=
  hf.1.1.2.1

variable (o P)

/-- The subgroup of `Surface.diffeoGroup o P` of diffeomorphisms isotopic to the identity: those
joined to the identity by a smooth isotopy every stage of which is an orientation-preserving
diffeomorphism that fixes the boundary pointwise and maps `P` onto itself. On a surface of finite
type these are the diffeomorphisms joined to the identity by a path in `Diff⁺(S, ∂S; P)` for the
compact-open topology (`Surface.mem_smoothIsotopicToOne_iff_exists_path`).

See more: birman-brendle-braids-survey p.6
Convention: an isotopy is a family of diffeomorphisms indexed by all real times, smooth in time and point together, with only its stages at times 0 and 1 prescribed; every stage lies in the group, so it fixes the boundary pointwise (isotopy rel boundary) and preserves the set of marked points. -/
def smoothIsotopicToOne : Subgroup (diffeoGroup o P) where
  carrier := {g | SmoothIsotopicThrough I (diffeoGroup o P) (g : S ≃ₜ S) 1}
  one_mem' := SmoothIsotopicThrough.refl (one_mem _) contMDiff_id
  mul_mem' := fun {f g} hf hg => by
    have h := SmoothIsotopicThrough.mul hf hg
    rwa [mul_one] at h
  inv_mem' := fun {g} hg => by
    have h1 : SmoothIsotopicThrough I (diffeoGroup o P) ((g : S ≃ₜ S))⁻¹ ((g : S ≃ₜ S))⁻¹ :=
      SmoothIsotopicThrough.refl (inv_mem g.2) (contMDiff_symm_of_mem_diffeoGroup g.2)
    have h2 := (SmoothIsotopicThrough.symm hg).mul h1
    simpa using h2

instance smoothIsotopicToOne_normal : (smoothIsotopicToOne o P).Normal where
  conj_mem := fun g hg k => by
    have h1 : SmoothIsotopicThrough I (diffeoGroup o P) (k : S ≃ₜ S) k :=
      SmoothIsotopicThrough.refl k.2 (contMDiff_of_mem_diffeoGroup k.2)
    have h2 : SmoothIsotopicThrough I (diffeoGroup o P) ((k : S ≃ₜ S))⁻¹ ((k : S ≃ₜ S))⁻¹ :=
      SmoothIsotopicThrough.refl (inv_mem k.2) (contMDiff_symm_of_mem_diffeoGroup k.2)
    have h3 := (h1.mul hg).mul h2
    change SmoothIsotopicThrough I (diffeoGroup o P) ((k : S ≃ₜ S) * g * (k : S ≃ₜ S)⁻¹) 1
    simpa using h3

/-- The mapping class group `Mod(S, P)` of an oriented smooth manifold `S` with a set `P` of
marked points: the quotient group of the group of orientation-preserving diffeomorphisms fixing
the boundary pointwise and preserving `P` by its normal subgroup of the diffeomorphisms isotopic
to the identity through such diffeomorphisms.  On a surface of finite type it is
`π₀(Diff⁺(S, ∂S; P))`, the set of path components for the compact-open topology
(`Surface.mk_eq_mk_iff_exists_path`).  Mapping classes multiply by composing representatives.  The
group is bundled, so that the definition carries its multiplication; it is used as a type through
the coercion of `GrpCat` to types.

See more: birman-brendle-braids-survey p.6
See more: koberda-santharoubane-quotients-surface-groups-homology p.4
See more: bcgp-non-semisimple-tqft p.56
Convention: isotopies are smooth in time and point together, the isotopies of differential topology; every stage is an orientation-preserving diffeomorphism that fixes the boundary pointwise and preserves the set of marked points (marked points stand for punctures and may be permuted). -/
abbrev Mod : GrpCat :=
  GrpCat.of (diffeoGroup o P ⧸ smoothIsotopicToOne o P)

variable {o P}

/-- Membership in `Surface.smoothIsotopicToOne o P`, unfolded. -/
theorem mem_smoothIsotopicToOne {g : diffeoGroup o P} :
    g ∈ smoothIsotopicToOne o P ↔ SmoothIsotopicThrough I (diffeoGroup o P) (g : S ≃ₜ S) 1 :=
  Iff.rfl

/-- Two members of `Surface.diffeoGroup o P` have the same mapping class exactly when they are
smoothly isotopic through `Surface.diffeoGroup o P`. -/
theorem Mod.mk_eq_mk_iff {f g : diffeoGroup o P} :
    (QuotientGroup.mk f : Mod o P) = QuotientGroup.mk g ↔
      SmoothIsotopicThrough I (diffeoGroup o P) (f : S ≃ₜ S) g := by
  rw [QuotientGroup.eq, mem_smoothIsotopicToOne]
  have hf : SmoothIsotopicThrough I (diffeoGroup o P) (f : S ≃ₜ S) f :=
    SmoothIsotopicThrough.refl f.2 (contMDiff_of_mem_diffeoGroup f.2)
  have hf' : SmoothIsotopicThrough I (diffeoGroup o P) ((f : S ≃ₜ S))⁻¹ ((f : S ≃ₜ S))⁻¹ :=
    SmoothIsotopicThrough.refl (inv_mem f.2) (contMDiff_symm_of_mem_diffeoGroup f.2)
  constructor
  · intro h
    have h1 := (hf.mul h).symm
    simpa using h1
  · intro h
    have h1 := (hf'.mul h).symm
    simpa using h1

end Surface
