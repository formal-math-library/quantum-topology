/-
Cut systems of extended surfaces, after Bakalov and Kirillov.
-/
import Canon.Lemmas.Surface.Annulus
import Canon.Surface.CutSystem.Action
import Canon.Surface.ESurface
import Mathlib.Geometry.Manifold.Instances.Sphere

/-!
# Cut systems of extended surfaces

A cut system of an e-surface is a finite family of disjoint cuts that leaves pieces of genus
zero.  The surface may have boundary and be disconnected, cuts may be parallel to one another or
to the boundary, and cuts may be removable.  The minimal cut systems are those without a
removable cut; on a closed connected surface they are the cut systems of Hatcher and Thurston,
`Surface.CutSystem`, and `Canon/Surface/CutSystem/Sanity.lean` compares the two.

Genus zero is used in the form: the piece embeds in the two-sphere.  A compact connected surface
with boundary has genus zero exactly when it does, and the same holds for a piece of the surface
off the cuts, the interior of such a surface with some of its boundary circles.

## Main definitions

* `Surface.ESurface.IsCutSystem X C`: the family `C` cuts `X` into pieces of genus zero.
* `Surface.ESurface.CutSystem X`: these families up to isotopy.
* `Surface.ESurface.IsRemovableCut`, `Surface.ESurface.CutSystem.IsMinimal`.
* the action of mapping classes on `Surface.ESurface.CutSystem X`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface.ESurface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

/-- A finite family `C` of simple closed curves of the e-surface `X`, the *cuts*, is a *cut
system* if the cuts lie in the interior, are pairwise disjoint, and each connected component of
their complement has genus zero, that is, embeds in the two-sphere.  Nothing forbids a cut that
could be left out, parallel cuts, or cuts parallel to the boundary.

See more: bakalov-kirillov-lego-teichmuller-game p.5
Convention: cuts are topological simple closed curves, which up to isotopy are the smooth ones; genus zero is planarity, the piece embedding in the sphere, an equivalent condition. -/
structure IsCutSystem (X : ESurface I S) (C : Set (Set S)) : Prop where
  /-- There are finitely many cuts. -/
  finite : C.Finite
  /-- The cuts are simple closed curves. -/
  isSimpleClosedCurve : ∀ c ∈ C, IsSimpleClosedCurve c
  /-- The cuts lie in the interior. -/
  disjoint_boundary : ∀ c ∈ C, Disjoint c (I.boundary S)
  /-- The cuts do not meet. -/
  pairwise_disjoint : C.Pairwise Disjoint
  /-- Each piece has genus zero. -/
  planar : ∀ x ∈ (⋃₀ C)ᶜ, ∃ f : connectedComponentIn (⋃₀ C)ᶜ x →
    Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, Topology.IsEmbedding f

/-- A cut of a cut system is *removable* if the other cuts still form a cut system.

See more: bakalov-kirillov-lego-teichmuller-game p.5 -/
def IsRemovableCut (X : ESurface I S) (C : Set (Set S)) (c : Set S) : Prop :=
  c ∈ C ∧ X.IsCutSystem (C \ {c})

/-- Isotopy of cut systems: an isotopy of the surface carries the union of the one family of
cuts onto that of the other. -/
@[instance_reducible]
def cutSystemSetoid (X : ESurface I S) : Setoid {C : Set (Set S) // X.IsCutSystem C} where
  r C D := IsotopicWithCompactSupport (⋃₀ C.1) (⋃₀ D.1)
  iseqv := ⟨fun _ => .refl _, fun h => h.symm, fun h h' => h.trans h'⟩

/-- The set `C(Σ)` of all cut systems of an e-surface up to isotopy, minimal or not.

See more: bakalov-kirillov-lego-teichmuller-game p.5
Convention: two systems agree when an ambient isotopy carries the union of the cuts of the one onto that of the other; the cuts are the components of the union, and carry no order or orientation. -/
def CutSystem (X : ESurface I S) : Type _ :=
  Quotient X.cutSystemSetoid

namespace CutSystem

variable {X : ESurface I S}

/-- The class of a family of cuts. -/
def mk (C : Set (Set S)) (hC : X.IsCutSystem C) : X.CutSystem :=
  Quotient.mk X.cutSystemSetoid ⟨C, hC⟩

/-- A cut system up to isotopy is *minimal* if a family of cuts representing it has no removable
cut.

See more: bakalov-kirillov-lego-teichmuller-game p.5
Convention: asked of some representing family, which is the same as asking it of every one, isotopies carrying removable cuts to removable cuts. -/
def IsMinimal (s : X.CutSystem) : Prop :=
  ∃ (C : Set (Set S)) (hC : X.IsCutSystem C), mk C hC = s ∧ ∀ c, ¬ X.IsRemovableCut C c

end CutSystem

/-- A homeomorphism that maps the boundary onto itself carries cut systems to cut systems. -/
theorem IsCutSystem.image {X : ESurface I S} {C : Set (Set S)} (hC : X.IsCutSystem C)
    (h : S ≃ₜ S) (hb : h '' I.boundary S = I.boundary S) :
    X.IsCutSystem ((fun c => h '' c) '' C) where
  finite := hC.finite.image _
  isSimpleClosedCurve := by
    rintro _ ⟨c, hc, rfl⟩
    exact (hC.isSimpleClosedCurve c hc).image h.isEmbedding
  disjoint_boundary := by
    rintro _ ⟨c, hc, rfl⟩
    rw [← hb]
    exact (disjoint_image_iff h.injective).2 (hC.disjoint_boundary c hc)
  pairwise_disjoint := by
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne
    exact (disjoint_image_iff h.injective).2
      (hC.pairwise_disjoint hc hd fun e => hne (e ▸ rfl))
  planar := by
    intro y hy
    rw [← image_sUnion, ← h.image_compl] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    obtain ⟨f, hf⟩ := hC.planar x hx
    have he : h '' connectedComponentIn (⋃₀ C)ᶜ x =
        connectedComponentIn (⋃₀ ((fun c => h '' c) '' C))ᶜ (h x) := by
      rw [h.image_connectedComponentIn hx, ← image_sUnion, h.image_compl]
    exact ⟨fun p => f ((h.image _).symm (Homeomorph.setCongr he.symm p)),
      hf.comp ((h.image _).symm.isEmbedding.comp (Homeomorph.setCongr he.symm).isEmbedding)⟩

section Action

variable [FiniteDimensional ℝ E] {X : ESurface I S} {P : Set S}

/-- A member of the homeomorphism group of the surface maps the boundary onto itself. -/
theorem image_boundary_of_mem_homeoGroup (f : homeoGroup X.orientation P) :
    (f : S ≃ₜ S) '' I.boundary S = I.boundary S :=
  ((image_congr fun x hx => f.2.2.1 x hx).trans (image_id' _))

/-- A homeomorphism of the surface carries isotopic cut systems to isotopic ones. -/
theorem cutSystemSetoid_image (f : homeoGroup X.orientation P)
    {C D : {C : Set (Set S) // X.IsCutSystem C}} (h : X.cutSystemSetoid C D) :
    X.cutSystemSetoid
      ⟨(fun c => (f : S ≃ₜ S) '' c) '' C.1, C.2.image _ (image_boundary_of_mem_homeoGroup f)⟩
      ⟨(fun c => (f : S ≃ₜ S) '' c) '' D.1, D.2.image _ (image_boundary_of_mem_homeoGroup f)⟩ :=
  show IsotopicWithCompactSupport _ _ by
    simpa only [← image_sUnion] using IsotopicWithCompactSupport.image h (f : S ≃ₜ S)

/-- The image of a cut system under a homeomorphism of the surface. -/
def CutSystem.map (f : homeoGroup X.orientation P) : X.CutSystem → X.CutSystem :=
  Quotient.map
    (fun C => ⟨(fun c => (f : S ≃ₜ S) '' c) '' C.1,
      C.2.image _ (image_boundary_of_mem_homeoGroup f)⟩)
    fun _ _ h => cutSystemSetoid_image f h

/-- Homeomorphisms act on cut systems by images. -/
instance : MulAction (homeoGroup X.orientation P) X.CutSystem where
  smul := CutSystem.map
  one_smul s := by
    induction s using Quotient.inductionOn with
    | h C => exact congrArg (Quotient.mk _) (Subtype.ext (by simp [Homeomorph.one_def]))
  mul_smul f g s := by
    induction s using Quotient.inductionOn with
    | h C =>
      exact congrArg (Quotient.mk _)
        (Subtype.ext (by simp [image_image, Subgroup.coe_mul]; rfl))

/-- The action of mapping classes on all cut systems of an e-surface: a class sends a cut system
to the images of its cuts under any of its homeomorphisms.

See more: bakalov-kirillov-lego-teichmuller-game p.5
Convention: a left action by images; mapping classes fix the boundary pointwise and map `P` onto itself, those permuting boundary circles being left out; `P = ∅` and `P` the marked points give the same group. -/
instance CutSystem.instMulActionHomeoMod : MulAction (HomeoMod X.orientation P) X.CutSystem :=
  MulAction.compHom X.CutSystem
    (QuotientGroup.lift (Homeomorph.isotopicToOne (homeoGroup X.orientation P))
      (MulAction.toPermHom (homeoGroup X.orientation P) X.CutSystem) fun f hf =>
      Equiv.ext fun s => by
        induction s using Quotient.inductionOn with
        | h C =>
          have := X.compactSpace
          refine Quotient.sound (show IsotopicWithCompactSupport _ _ from ?_)
          rw [← image_sUnion]
          exact (isotopicWithCompactSupport_image_of_isotopicThrough
            (Homeomorph.mem_isotopicToOne.1 hf) _).symm)

/-- A mapping class acts as each of its representatives. -/
theorem CutSystem.mk_smul_mk (f : homeoGroup X.orientation P) (C : Set (Set S))
    (hC : X.IsCutSystem C) :
    (QuotientGroup.mk f : HomeoMod X.orientation P) • CutSystem.mk C hC =
      CutSystem.mk ((fun c => (f : S ≃ₜ S) '' c) '' C)
        (hC.image _ (image_boundary_of_mem_homeoGroup f)) :=
  rfl

end Action

end Surface.ESurface
