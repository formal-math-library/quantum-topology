/-
Coloured framed links in the 3-sphere and in closed oriented 3-manifolds.
-/
import Canon.ReshetikhinTuraev.Refined
import Canon.WRT.LinkTrace

/-!
# Values of coloured framed links

A ribbon category with finitely many classes of simple objects gives a scalar to every framed link
in the 3-sphere whose components are labelled by formal combinations of simple objects.  With the
Kirby colour on the components of a surgery link this extends to the framed links in a closed
oriented 3-manifold.

## Main definitions

* `Published3.ReshetikhinTuraev.IsColourEvaluation k θ L x F`: the scalar `F` is the evaluation of
  the framed link `L` in the 3-sphere with the colours `x`.
* `Published3.ReshetikhinTuraev.IsColouredLinkValue k θ o TK x z`: the scalar `z` is the invariant
  of a closed oriented 3-manifold with a framed link with the colours `x` in it.
-/

universe w v u

open CategoryTheory MonoidalCategory Limits Metric ReshetikhinTuraev
open scoped Manifold ContDiff

namespace Published3.ReshetikhinTuraev

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [Preadditive C] [Linear k C]

/-- The scalar `F` is a value of the evaluation `⟨L(X₀, …)⟩` of the framed link `L` in the
3-sphere whose `i`-th component is labelled by the colour `X_i = ∑ x i a • a`, a formal combination
of the isomorphism classes `a` of simple objects of the ribbon category `C` with twist `θ`.  The
evaluation is linear in the colours: it is the sum, over all maps `c` from the components to the
classes, of `∏ x i (c i)` times the invariant of `L` with the component `i` labelled by `c i`.

See more: barenz-barrett-dichromatic-state-sum p.15
See more: barenz-barrett-dichromatic-state-sum p.13
Convention: a relation, as independence of the diagram is a theorem; the diagram is the closure of a braid word with its blackboard framing, a positive crossing being the braiding; every component is a set of the partition of its own; an endomorphism of the unit that is no scalar counts as zero. -/
def IsColourEvaluation (θ : 𝟭 C ≅ 𝟭 C) {m : ℕ}
    (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m)
    (x : Fin m → TensorCat.SimpleClass C → k) (F : k) : Prop :=
  ∃ (n : ℕ) (w : List (Fin (n - 1) × Bool)) (e : Fin m ≃ Component w)
    (_ : Fintype (TensorCat.SimpleClass C))
    (_ : HasBiproduct fun a : TensorCat.SimpleClass C => a.out),
    Braid.IsFramedClosure w L e ∧
      F = ∑ c : Fin m → TensorCat.SimpleClass C, (∏ i, x i (c i)) *
        TensorCat.endScalar k (braidClosureValue.colouredTrace θ
          (fun a : TensorCat.SimpleClass C => a.out) w (c ∘ e.symm))

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) 1 M]

/-- The scalar `z` is a value of the invariant of the oriented 3-manifold `(M, o)` with a coloured
framed link in it: the framed link is given by the tube `TK` of a link in `M`, and its `j`-th
component is labelled by the colour `∑ x j a • a`, a formal combination of the classes of simple
objects of the ribbon category with twist `θ`.

This means: surgery on the first `m` components of a framed link `L` in the 3-sphere gives `(M, o)`,
and the inclusion `g` of their exterior carries the solid tori around the other components to those
of `TK`.  With the Kirby colour `ω = ∑ (dim a) a` on the first `m` components and the given colours
on the others, `L` has the evaluation `F`, and `z = F / (Δ₊ ^ b₊ * Δ₋ ^ b₋)`.  Here `b₊` and `b₋`
count the positive and the negative eigenvalues of the linking matrix of the first `m` components,
and `Δ₊`, `Δ₋` are the invariants of the unknots with the framings `1` and `-1` and the colour `ω`.

See more: blanchet-hecke-algebras-modular p.15
See more: bbc-spin-modular-categories p.19
Convention: a relation, as independence of the presentation is a theorem; normalised by the two unknots as on the second page, so the 3-sphere without a link has the value `1`; the category need not be modular; a framed link is a link with a tube, whose radius `1` sweeps the parallels. -/
def IsColouredLinkValue (θ : 𝟭 C ≅ 𝟭 C) (o : Manifold.Orientation (𝓡 3) M) {l : ℕ}
    {K : Knot.Link (𝓡 3) M l} (TK : Knot.Tube K) (x : Fin l → TensorCat.SimpleClass C → k)
    (z : k) : Prop :=
  ∃ (m : ℕ) (L : Knot.IntFramedLink (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) (m + l))
    (T : Knot.Tube L.toLink) (g : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 → M) (F : k),
    Kirby.IsSurgeryExterior ⟨L.toLink.sublink (Fin.castAddEmb l), fun i => L.framing (i.castAdd l)⟩
        (T.sublink (Fin.castAddEmb l)) M o g ∧
      (∀ j : Fin l, (T.corePair (j.natAdd m)).sphereLinkingNumber 0 1 = L.framing (j.natAdd m)) ∧
      (∀ (j : Fin l) (s : ℝ), ∀ w ∈ closedBall (0 : ℂ) 1, g (T (j.natAdd m) (s, w)) = TK j (s, w)) ∧
      IsColourEvaluation k θ L
        (Fin.addCases (fun _ a => TensorCat.ribbonScalarDim k θ a.out) x) F ∧
      z = stabilisedEvaluation k θ
        ⟨L.toLink.sublink (Fin.castAddEmb l), fun i => L.framing (i.castAdd l)⟩ F

end Published3.ReshetikhinTuraev
