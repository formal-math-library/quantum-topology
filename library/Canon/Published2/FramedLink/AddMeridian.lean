/-
A framed link with a meridian of one of its components added.
-/
import Canon.Knot.Tube

/-!
# Adding a meridian to a framed link

In the calculus of framed links one often enlarges a link `L` by a meridian of one of its
components, a small circle that bounds a disc meeting `L` in a single point of that component: in
the slam-dunk move the meridian is what disappears together with the component.  A framing of a
link in a 3-manifold is given here by a tubular neighbourhood `T : Knot.Tube L`, and the meridian
is the boundary circle of the disc of `T` over the base point of the component.

## Main definitions

* `Published2.FramedLink.addMeridian`: the link with a meridian added as its last component.
-/

open scoped Manifold ContDiff

namespace Published2.FramedLink

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n}

/-- A link is disjoint from the meridians of its tubes. -/
theorem meridian_ne (T : Knot.Tube L) (i j : Fin n) (s t : ℝ) : L i s ≠ T.meridian j 0 t := by
  rw [← T.core]
  exact fun h => Complex.exp_ne_zero _ (T.injective h).2.1.symm

/-- The link obtained from a framed link `L` with `n` components in a 3-manifold by adding a
meridian of its component `j`: its first `n` components are those of `L`, in their order, and its
last one is the meridian of the component `j` on the boundary of the tubular neighbourhood `T` that
frames `L`.

See more: standard textbooks
Convention: the framing of `L` is given by a tube; the result is a link without a framing; the meridian runs counterclockwise in the discs of the tube, so that it links the component `j` once positively when the tube preserves orientation. -/
noncomputable def addMeridian (T : Knot.Tube L) (j : Fin n) : Knot.Link (𝓡 3) M (n + 1) where
  isManifold := L.isManifold
  t2Space := L.t2Space
  toFun := Fin.snoc (α := fun _ => ℝ → M) (fun i => L i) (T.meridian j 0)
  contMDiff' := Fin.lastCases (by simpa using (T.meridian j).contMDiff 0)
    fun i => by simpa using L.contMDiff i
  periodic' := Fin.lastCases (by simpa using (T.meridian j).periodic 0)
    fun i => by simpa using L.periodic i
  mfderiv_ne_zero' := Fin.lastCases (by rw [Fin.snoc_last]; exact (T.meridian j).mfderiv_ne_zero 0)
    fun i => by rw [Fin.snoc_castSucc]; exact L.mfderiv_ne_zero i
  injective' i i' s t := by
    induction i using Fin.lastCases with
    | last =>
      induction i' using Fin.lastCases with
      | last => simpa using fun h => ((T.meridian j).injective h).2
      | cast i' => simpa using fun h => absurd h.symm (meridian_ne T i' j t s)
    | cast i =>
      induction i' using Fin.lastCases with
      | last => simpa using fun h => absurd h (meridian_ne T i j s t)
      | cast i' => simpa using fun h => L.injective h

end Published2.FramedLink
