/-
The genus of a closed surface is a topological invariant: standard surfaces of different genus
are not homeomorphic.
-/
import Canon.Surface.Basic.Witnesses.TorusNotSphere
import Canon.Lemmas.Surface.StandardCup

/-!
# The genus of a closed surface is well defined

The standard surface `Surface.standard g` is the double of the unit disc with `g` round holes
centred on the real axis.  On such a double the nowhere vanishing continuous complex functions
modulo exponentials of continuous functions form a free abelian group of rank `2 g`
(`ContinuousLog.isLogBasis_double`), and this group is a topological invariant.  Hence:

* `Surface.eq_of_homeomorph_standard`: if `Surface.standard g` and `Surface.standard g'` are
  homeomorphic then `g = g'`;
* `Surface.IsOfType.genus_eq`: a topological space is a closed surface of at most one genus.
-/

namespace Surface

/-- The standard surface of genus `g` is the double of the unit disc with the `g` standard
holes. -/
theorem standard_eq_doubleSet (g : ℕ) :
    standard g = ContinuousLog.doubleSet (fun i : Fin g => -1 + (2 * (i : ℝ) + 1) / g)
      (fun _ : Fin g => 1 / (3 * (g : ℝ))) :=
  rfl

/-- **The genus is a topological invariant.** If the standard closed surfaces of genus `g` and
`g'` are homeomorphic, then `g = g'`. -/
theorem eq_of_homeomorph_standard {g g' : ℕ} (e : standard g ≃ₜ standard g') : g = g' :=
  ContinuousLog.eq_of_homeomorph_doubleSet (isHoleData_standard g) (isHoleData_standard g') e

/-- **The genus of a closed surface is well defined.** A topological space that is a closed
surface of genus `g` and also a closed surface of genus `g'` has `g = g'`. -/
theorem IsOfType.genus_eq {S : Type*} [TopologicalSpace S] {g g' : ℕ} (h : IsOfType S g 0 0)
    (h' : IsOfType S g' 0 0) : g = g' := by
  obtain ⟨e⟩ := h.nonempty_homeomorph_standard
  obtain ⟨e'⟩ := h'.nonempty_homeomorph_standard
  exact eq_of_homeomorph_standard (e.symm.trans e')

/-- The standard closed surface of genus `g` is a closed surface of genus `g'` only for
`g' = g`. -/
theorem isOfType_standard_iff {g g' : ℕ} : IsOfType (standard g) g' 0 0 ↔ g' = g := by
  constructor
  · intro h
    obtain ⟨e⟩ := h.nonempty_homeomorph_standard
    exact (eq_of_homeomorph_standard e).symm
  · rintro rfl
    exact isOfType_of_homeomorph_standard (Homeomorph.refl _)

end Surface
