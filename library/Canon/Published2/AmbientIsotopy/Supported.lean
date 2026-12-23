/-
Ambient isotopies with compact support.
-/
import Canon.Published2.AmbientIsotopy.Basic

/-!
# Ambient isotopies with compact support

An ambient isotopy is supported in a set `U` when it fixes, at every time, all points outside some
compact subset of `U`.  Such isotopies give the relations of being isotopic to the identity and of
being isotopic as subsets.

## Main definitions

All names are in the namespace `Published2.AmbientIsotopy`.

* `IsCompactlySupportedIn F U`: `F` is supported in a compact subset of `U`.
* `FixesNear F Z`: `F` fixes all points near the set `Z`.
* `IsIsotopicToId I g`: `g` is the end of an ambient isotopy.
* `IsIsotopicToIdIn I U g`: `g` is the end of an ambient isotopy supported in `U`.
* `SetIsotopicIn I U S T`: an ambient isotopy supported in `U` carries `S` onto `T`.
-/

open scoped Manifold Topology

namespace Published2.AmbientIsotopy

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- An ambient isotopy of `M` is *compactly supported in* `U` if some compact subset of `U`
contains every point that moves at some time.  For `U` the whole of `M` it is a compactly supported
ambient isotopy.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1, Definition 7.1
and Theorem 2.14 -/
def IsCompactlySupportedIn (F : AmbientIsotopy I M) (U : Set M) : Prop :=
  ∃ K ⊆ U, IsCompact K ∧ ∀ t, ∀ x ∉ K, F.stage t x = x

/-- An ambient isotopy of `M` is *fixed near* the subset `Z` if some neighbourhood of `Z` consists of
points that never move.  For `Z` the boundary of `M` it is an ambient isotopy relative to a
neighbourhood of the boundary.

See more: standard textbooks -/
def FixesNear (F : AmbientIsotopy I M) (Z : Set M) : Prop :=
  ∀ᶠ x in 𝓝ˢ Z, ∀ t, F.stage t x = x

variable (I)

/-- The map `g : M → M` is *isotopic to the identity*: it is the stage at time `1` of an ambient
isotopy of `M`, whose support need not be compact.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1, Definition 7.1
and Theorem 2.14 -/
def IsIsotopicToId (g : M → M) : Prop :=
  ∃ F : AmbientIsotopy I M, F.stage 1 = g

/-- The map `g : M → M` is *isotopic to the identity with compact support in* `U`: it is the stage at
time `1` of an ambient isotopy of `M` that is compactly supported in `U`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1, Definition 7.1
and Theorem 2.14 -/
def IsIsotopicToIdIn (U : Set M) (g : M → M) : Prop :=
  ∃ F : AmbientIsotopy I M, F.IsCompactlySupportedIn U ∧ F.stage 1 = g

/-- The subsets `S` and `T` of `M` are *ambient isotopic in* `U`: an ambient isotopy of `M` that is
compactly supported in `U` carries `S` onto `T` at time `1`.

See more: Benedetti, Lectures on Differential Topology, arXiv:1907.10297, Section 7.1, Definition 7.1
and Theorem 2.14 -/
def SetIsotopicIn (U S T : Set M) : Prop :=
  ∃ F : AmbientIsotopy I M, F.IsCompactlySupportedIn U ∧ F.stage 1 '' S = T

end Published2.AmbientIsotopy
