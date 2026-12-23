/-
The mapping class group of an oriented smooth manifold with marked points whose boundary is
free, after Fock and Goncharov, Moduli spaces of local systems and higher Teichmüller theory.
-/
import Canon.Surface.MappingClassGroup

/-!
# Mapping class groups with marked points and free boundary

Let `S` be a smooth manifold with an orientation `o` (a surface in the source) and let `P` be a
set of marked points of `S`, for instance finitely many points on some of the boundary circles
of a surface.  Here nothing is asked of a diffeomorphism at the boundary: it may rotate a
boundary circle, and a boundary circle without marked points behaves like a puncture.  This is
the difference with `Surface.Mod`, whose diffeomorphisms and isotopies fix the boundary
pointwise; without boundary the two groups agree.

## Main definitions

* `Surface.markedDiffeoGroup o P`: the group `Diff⁺(S, P)` of the orientation-preserving
  diffeomorphisms of `S` that map `P` onto itself.
* `Surface.markedIsotopicToOne o P`: its normal subgroup `Diff⁺₀(S, P)` of the members joined to
  the identity by a smooth isotopy through `Surface.markedDiffeoGroup o P`.
* `Surface.MarkedMod o P`: the mapping class group `Diff⁺(S, P) / Diff⁺₀(S, P)`, bundled as a
  group.

## Main statements

* `Surface.MarkedMod.mk_eq_mk_iff`: two members of `Surface.markedDiffeoGroup o P` have the
  same mapping class exactly when they are smoothly isotopic through the group.
-/

open scoped Manifold ContDiff

namespace Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]
  (o : Manifold.Orientation I S) (P : Set S)

/-- The group `Diff⁺(S, P)` of an oriented smooth manifold `S` with a set `P` of marked points:
the self-homeomorphisms of `S` that are smooth with smooth inverse, preserve the orientation and
map `P` onto itself.  They may permute the marked points, and nothing is asked of them at the
boundary of `S`. -/
def markedDiffeoGroup : Subgroup (S ≃ₜ S) :=
  orientationPreserving o ⊓ Homeomorph.preserving P

variable {o P}

/-- A member of `Surface.markedDiffeoGroup o P` is a smooth map. -/
theorem contMDiff_of_mem_markedDiffeoGroup {f : S ≃ₜ S} (hf : f ∈ markedDiffeoGroup o P) :
    ContMDiff I I ∞ f :=
  hf.1.1

/-- The inverse of a member of `Surface.markedDiffeoGroup o P` is a smooth map. -/
theorem contMDiff_symm_of_mem_markedDiffeoGroup {f : S ≃ₜ S}
    (hf : f ∈ markedDiffeoGroup o P) : ContMDiff I I ∞ f.symm :=
  hf.1.2.1

variable (o P)

/-- The subgroup `Diff⁺₀(S, P)` of `Surface.markedDiffeoGroup o P`: its members joined to the
identity by a smooth isotopy every stage of which is an orientation-preserving diffeomorphism
that maps `P` onto itself. -/
def markedIsotopicToOne : Subgroup (markedDiffeoGroup o P) where
  carrier := {g | SmoothIsotopicThrough I (markedDiffeoGroup o P) (g : S ≃ₜ S) 1}
  one_mem' := SmoothIsotopicThrough.refl (one_mem _) contMDiff_id
  mul_mem' := fun {f g} hf hg => by
    have h := SmoothIsotopicThrough.mul hf hg
    rwa [mul_one] at h
  inv_mem' := fun {g} hg => by
    have h1 : SmoothIsotopicThrough I (markedDiffeoGroup o P) ((g : S ≃ₜ S))⁻¹
        ((g : S ≃ₜ S))⁻¹ :=
      SmoothIsotopicThrough.refl (inv_mem g.2) (contMDiff_symm_of_mem_markedDiffeoGroup g.2)
    have h2 := (SmoothIsotopicThrough.symm hg).mul h1
    simpa using h2

instance markedIsotopicToOne_normal : (markedIsotopicToOne o P).Normal where
  conj_mem := fun g hg k => by
    have h1 : SmoothIsotopicThrough I (markedDiffeoGroup o P) (k : S ≃ₜ S) k :=
      SmoothIsotopicThrough.refl k.2 (contMDiff_of_mem_markedDiffeoGroup k.2)
    have h2 : SmoothIsotopicThrough I (markedDiffeoGroup o P) ((k : S ≃ₜ S))⁻¹
        ((k : S ≃ₜ S))⁻¹ :=
      SmoothIsotopicThrough.refl (inv_mem k.2) (contMDiff_symm_of_mem_markedDiffeoGroup k.2)
    have h3 := (h1.mul hg).mul h2
    change SmoothIsotopicThrough I (markedDiffeoGroup o P)
      ((k : S ≃ₜ S) * g * (k : S ≃ₜ S)⁻¹) 1
    simpa using h3

/-- The mapping class group `Γ = Diff⁺(S, P) / Diff⁺₀(S, P)` of an oriented smooth manifold `S`
with a set `P` of marked points: the group of the orientation-preserving diffeomorphisms of `S`
that map `P` onto itself, modulo its normal subgroup of the diffeomorphisms joined to the
identity by an isotopy through such diffeomorphisms.  Mapping classes multiply by composing
representatives.  The group is bundled, so that the definition carries its multiplication; it
is used as a type through the coercion of `GrpCat` to types.

See more: fock-goncharov-moduli-local-systems p.47
See more: fock-goncharov-moduli-local-systems p.16
See more: fock-goncharov-moduli-local-systems p.47
Convention: stated for an oriented smooth manifold of any dimension and any set of marked points (the source: a surface of finite type, finitely many marked points on boundary circles); a diffeomorphism is a homeomorphism that is smooth with smooth inverse; nothing is asked at the boundary, so boundary circles may be rotated and one without marked points counts as a puncture; isotopies are smooth in time and point together, over all real times with the stages at times 0 and 1 prescribed. -/
abbrev MarkedMod : GrpCat :=
  GrpCat.of (markedDiffeoGroup o P ⧸ markedIsotopicToOne o P)

variable {o P}

/-- Membership in `Surface.markedIsotopicToOne o P`, unfolded. -/
theorem mem_markedIsotopicToOne {g : markedDiffeoGroup o P} :
    g ∈ markedIsotopicToOne o P ↔
      SmoothIsotopicThrough I (markedDiffeoGroup o P) (g : S ≃ₜ S) 1 :=
  Iff.rfl

/-- Two members of `Surface.markedDiffeoGroup o P` have the same mapping class exactly when
they are smoothly isotopic through `Surface.markedDiffeoGroup o P`. -/
theorem MarkedMod.mk_eq_mk_iff {f g : markedDiffeoGroup o P} :
    (QuotientGroup.mk f : MarkedMod o P) = QuotientGroup.mk g ↔
      SmoothIsotopicThrough I (markedDiffeoGroup o P) (f : S ≃ₜ S) g := by
  rw [QuotientGroup.eq, mem_markedIsotopicToOne]
  have hf : SmoothIsotopicThrough I (markedDiffeoGroup o P) (f : S ≃ₜ S) f :=
    SmoothIsotopicThrough.refl f.2 (contMDiff_of_mem_markedDiffeoGroup f.2)
  have hf' : SmoothIsotopicThrough I (markedDiffeoGroup o P) ((f : S ≃ₜ S))⁻¹
      ((f : S ≃ₜ S))⁻¹ :=
    SmoothIsotopicThrough.refl (inv_mem f.2) (contMDiff_symm_of_mem_markedDiffeoGroup f.2)
  constructor
  · intro h
    have h1 := (hf.mul h).symm
    simpa using h1
  · intro h
    have h1 := (hf'.mul h).symm
    simpa using h1

end Surface
