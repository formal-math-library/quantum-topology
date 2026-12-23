import Canon.TangleGeneral.Higher.Proofs.Box.Framed
import Canon.TangleGeneral.Labels.Proofs.Labelled

/-!
# Graphs with labels

A placed graph with a continuous choice of labels over the normal planes of its members is a
family of tangles with labels, naturally in the simplex.

## Main definitions

* `TangleGeneral.Higher.Graph.labelled`: the family with labels.

## Main results

* `TangleGeneral.Higher.Graph.labelled_spatial_of_carrier`, `Graph.labelled_eq`: naturality,
  and when it is a given family.
-/

open Set Function HigherBord HigherTangle
open TangleGeneral.Continuous (Plane)
open TangleGeneral.Labels (LabelledSimplex)

attribute [local instance] RealGrassmannian.topology

noncomputable section

namespace TangleGeneral.Higher.Graph

variable {k n l m : ℕ} (g : Graph k n l) {q : Fin (k + n) → ℕ} {I : ∀ i, IntSimplex (q i) l}
  {P : Type} [TopologicalSpace P] {a : C(P, Plane k n)}

/-- **The family of a placed graph with labels over the normal planes.** -/
def labelled (hI : g.IsPlacedIn I) (L : C(g.Points I, P))
    (hL : ∀ p, (a (L p)).toSubmodule = ((euclidVectorL (k + n)).comp (g.tangentAt p)).rangeᗮ) :
    LabelledSimplex (r := 0) (e := k) (n := n) a q l where
  toPBordSimplex := g.bordism hI
  isSubmanifold s x hx := by
    obtain ⟨F, hF⟩ := (g.fibreEquation (I := I) ⟨(x, s), hx⟩).1
    exact ⟨F, isLocalEquationAt_self_iff.2 hF⟩
  label := L
  toSubmodule_label p := (hL p).trans ((congrArg Submodule.orthogonal
    (g.fibreEquation (I := I) p).2.symm).trans (StableFraming.gaussPlane_self _ _).symm)

/-- **A family with labels over a map of vertices** is that of any graph with the same points,
with the same labels. -/
theorem labelled_spatial_of_carrier (hI : g.IsPlacedIn I) (L : C(g.Points I, P))
    (hL : ∀ p, (a (L p)).toSubmodule = ((euclidVectorL (k + n)).comp (g.tangentAt p)).rangeᗮ)
    (f : Fin (m + 1) → Fin (l + 1)) (g' : Graph k n m)
    (hI' : g'.IsPlacedIn fun i => (I i).spatial f)
    (L' : C(g'.Points fun i => (I i).spatial f, P))
    (hL' : ∀ p, (a (L' p)).toSubmodule = ((euclidVectorL (k + n)).comp (g'.tangentAt p)).rangeᗮ)
    (hc : ∀ w (s : ExtSimplex m),
      (w, (ExtSimplex.map f s).1) ∈ g.carrier ↔ (w, s.1) ∈ g'.carrier)
    (h : ∀ v s hv hv', L ⟨(v, ExtSimplex.map f s), hv⟩ = L' ⟨(v, s), hv'⟩) :
    (g.labelled hI L hL).spatial f = g'.labelled hI' L' hL' :=
  LabelledSimplex.ext_label
    (PBordSimplex.ext rfl (Set.ext fun _ => and_congr Iff.rfl (hc _ _)))
    fun p _ hp' => h p.1 p.2 _ hp'

/-- A family with the same boxes, points and labels is the family of the graph. -/
theorem labelled_eq (hI : g.IsPlacedIn I) (L : C(g.Points I, P))
    (hL : ∀ p, (a (L p)).toSubmodule = ((euclidVectorL (k + n)).comp (g.tangentAt p)).rangeᗮ)
    (σ : LabelledSimplex (r := 0) (e := k) (n := n) a q l) (hII : I = σ.I)
    (hM : g.carrierIn I = σ.M) (h : ∀ (p : g.Points I) hp, L p = σ.label ⟨p.1, hp⟩) :
    g.labelled hI L hL = σ :=
  LabelledSimplex.ext_label (PBordSimplex.ext hII hM) fun p hp hp' => h ⟨p, hp⟩ hp'

end TangleGeneral.Higher.Graph

end
