import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.RepresentationTheory.Homological.GroupHomology.LowDegree
import Canon.Surface.ClosedOriented
import Canon.Surface.Homeotopy

/-!
# Low homology of the mapping class group of a closed surface

Powell's theorem that the mapping class group of a closed surface of genus at least three is
perfect, and Harer's theorem that in genus at least four its second homology is infinite cyclic.
-/

open scoped Manifold ContDiff

namespace Surface

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] [T2Space S] {g : ℕ}

/-- **Powell's theorem.** For a closed oriented surface `S` of genus `g ≥ 3` the group
`Mod(S)` of orientation-preserving diffeomorphisms modulo isotopy is perfect: it is its own
commutator subgroup.  So its abelianisation is trivial and `H₁(Mod(S); ℤ) = 0`.  The group of
orientation-preserving homeomorphisms modulo isotopy is isomorphic to it.

Convention: the surface is a type of the lowest universe, as integral group homology asks; a closed surface carries its smooth structure, as `Surface.ClosedOriented` does.
Catalogue: qt-thm-w-powell-s-theorem-the-genus-g-mapping-class-group
First proved or stated (we believe): Powell (1978), Two theorems on the mapping class group of a surface. -/
theorem mod_isPerfect (Sg : ClosedOriented S g) (hg : 3 ≤ g) :
    Nonempty (Mod Sg.orientation (∅ : Set S) ≃* HomeoMod Sg.orientation (∅ : Set S)) ∧
    commutator (Mod Sg.orientation (∅ : Set S)) = ⊤ ∧
    Subsingleton (Abelianization (Mod Sg.orientation (∅ : Set S))) ∧
    Subsingleton (groupHomology (Rep.trivial ℤ (Mod Sg.orientation (∅ : Set S)) ℤ) 1) :=
  sorry

/-- **Harer's theorem.** For a closed oriented surface `S` of genus `g ≥ 4` the second homology,
with coefficients in the trivial module `ℤ`, of the group of orientation-preserving
homeomorphisms modulo isotopy is isomorphic to `ℤ`.  The group of orientation-preserving
diffeomorphisms modulo isotopy is isomorphic to this group.

Convention: the surface is a type of the lowest universe, as integral group homology asks; a closed surface carries its smooth structure, as `Surface.ClosedOriented` does.
Catalogue: qt-thm-w-harer-s-theorem-the-second-homology-of-the-genus
First proved or stated (we believe): Harer (1983), The second homology group of the mapping class group of an orientable surface [g ≥ 5]; Harer (1985), Stability of the homology of the mapping class groups of orientable surfaces [closed case]; Korkmaz, Stipsicz (2003), The second homology groups of mapping class groups of oriented surfaces [g = 4]. -/
theorem groupHomology_two_equiv_int (Sg : ClosedOriented S g) (hg : 4 ≤ g) :
    Nonempty (Mod Sg.orientation (∅ : Set S) ≃* HomeoMod Sg.orientation (∅ : Set S)) ∧
    Nonempty (groupHomology (Rep.trivial ℤ (HomeoMod Sg.orientation (∅ : Set S)) ℤ) 2 ≃+ ℤ) :=
  sorry

end Surface
