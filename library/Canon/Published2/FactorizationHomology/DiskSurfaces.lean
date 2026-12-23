/-
The ∞-category of discs as a full subcategory of the ∞-category of surfaces.
-/
import Canon.FactorizationHomology.SurfaceDisks

/-!
# Discs among surfaces

Surfaces and their embeddings form an ∞-category, and the disjoint unions of discs form a full
subcategory of it.  Factorization homology is a left Kan extension from the discs to all surfaces.

## Main definition

* `Published2.FactorizationHomology.diskSurfaces s b`: the full subcategory of discs.
-/

namespace Published2.FactorizationHomology

universe u

open _root_.FactorizationHomology InfinityCat

/-- The ∞-category `Disk₂` as a *full subcategory of the ∞-category `Mfld₂` of surfaces*: it is
spanned by the surfaces that are disjoint unions of finitely many discs.  The surfaces are framed
when `s` is `true` and oriented when `s` is `false`.

See more: bzbj-quantum-character-varieties p.11 ; bzbj-integrating-quantum-groups p.16
Convention: `Mfld₂` without its symmetric monoidal structure, the part of `Mfld2Op s` over `⟨1⟩`; when `b` is `true` the half-plane and the quadrant are allowed beside the plane, as in the second source; the empty surface is a union of no discs. -/
noncomputable def diskSurfaces (s b : Bool) :
    (underlying (Mfld2Op.{u} s).2 : SSet.{u + 1}).Subcomplex :=
  fullSubcomplex _ {M | ∀ i, Surface.IsDiskUnion b ((OperadicNerve.family M.1).2 i)}

end Published2.FactorizationHomology
