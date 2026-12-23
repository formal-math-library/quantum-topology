/-
Seifert fibrations from their fibres, and their restriction to complements.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Published3.Seifert.VerticalTorus

/-!
# Constructions with Seifert fibrations

## Main definitions

* `Published3.Seifert.HasLocalModels`: every class of a partition has a neighbourhood that is a
  fibred solid torus.
* `Published3.Seifert.ofLocalModels`: the Seifert fibration of an orientable 3-manifold by the
  classes of such a partition.
* `Published3.Seifert.restrictCompl`: the Seifert fibration that is left when a closed union of
  fibres is removed.
-/

open scoped Topology

noncomputable section

namespace Published3.Seifert

open Manifold3 Metric

variable {M : Type*} [TopologicalSpace M]

/-- A partition `r` of a space **has local models** if every class has a neighbourhood `N`, a union
of classes, with a homeomorphism onto the solid torus `D² × S¹` that carries the classes in `N` to
the fibres of a fibred solid torus.

Convention: topological category (homeomorphisms for the source's diffeomorphisms); the neighbourhood is a union of fibres and need not be open.
See more: purcell-hyperbolic-knot-theory p.167 -/
def HasLocalModels (r : Setoid M) : Prop :=
  ∀ c ∈ r.classes, ∃ (N : Set M) (p q : ℤ) (e : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
    N ∈ 𝓝ˢ c ∧ (∀ d ∈ r.classes, (d ∩ N).Nonempty → d ⊆ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
      Setoid.comap Subtype.val r = Setoid.comap e (fibredSolidTorus p q)

/-- The **Seifert fibration with given local models**: an orientable 3-manifold is Seifert fibred by
the classes of every partition `r` that has local models.  That the classes are circles is a
consequence.

See more: purcell-hyperbolic-knot-theory p.167 -/
def ofLocalModels (hM : IsOrientableManifold M) (r : Setoid M) (h : HasLocalModels r) :
    SeifertFibration M where
  isOrientableManifold := hM
  fibres := r
  isCircle := by
    rintro c ⟨x, rfl⟩
    obtain ⟨N, p, q, e, hN, -, hpq, hq, he⟩ := h _ (r.mem_classes x)
    exact nonempty_homeomorph_circle_of_nhds (e := e) hN hpq hq fun a b => by
      simpa only [Setoid.comap_rel] using Setoid.ext_iff.mp he a b
  exists_fibredSolidTorus := h

/-- The **restriction of a Seifert fibration to the complement** of a closed union `K` of fibres:
the fibres of the complement are the fibres of `M` outside `K`.  The set `K` may consist of none, one
or more fibres.

See more: standard textbooks -/
def restrictCompl (S : SeifertFibration M) (K : Set M) (hK : IsClosed K)
    (hS : IsVertical S K) : SeifertFibration ↥Kᶜ where
  isOrientableManifold := S.isOrientableManifold.of_isOpen hK.isOpen_compl
  fibres := Setoid.comap Subtype.val S.fibres
  isCircle := (S.restrictCompl K hK hS).isCircle
  exists_fibredSolidTorus := (S.restrictCompl K hK hS).exists_fibredSolidTorus

end Published3.Seifert
