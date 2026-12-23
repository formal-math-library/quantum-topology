/-
Ideal arcs up to isotopy, the triangulations they form, and Ptolemy moves.
-/
import Canon.Surface.IdealTriangulation.Moves
import Mathlib.Analysis.Complex.Norm
import Mathlib.Data.Real.Basic
import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Ideal arcs and Ptolemy moves

An ideal arc of a punctured surface is an essential simple arc between punctures, taken up to
isotopy.  The edges of an ideal triangulation give a finite set of classes of arcs, and a flip
changes one of them.  A Ptolemy move carries positive numbers on the arcs along a flip by
`x e' = (x a * x c + x b * x d) / x e`.

## Main definitions

* `Teichmuller.IsIdealArc ι A`: the set `A` is an essential simple arc between punctures.
* `Teichmuller.IsotopyClass S`: subsets of a space up to isotopy.
* `Teichmuller.IsotopyClass.IsIdealTriangulation τ`: the classes of the edges of a triangulation.
* `Teichmuller.IsotopyClass.IsPtolemyMove a b`: the move along one flip.
-/

open Topology Filter

noncomputable section

universe u

namespace Teichmuller

variable {S : Type u} {Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- The subset `A` of the surface, included by `ι` in the closed surface, is an ideal arc: a
simple arc whose two ends run to punctures, possibly to one, and which is essential: together with
its puncture it does not bound a disc free of punctures.  With its ends it is a simple path between
punctures (`Checks.isIdealArc_iff_exists_path`), and two of these arcs are isotopic exactly when
they are homotopic as such paths (`Checks.isotopyClass_mk_eq_iff_homotopic`).

See more: penner-cell-decomposition-compactification p.7
See more: kashaev-quantization-teichmuller p.3
Convention: essential as in Penner: an arc at one puncture bounds with it no disc free of punctures; an arc is the image of an embedded line, arcs and isotopies topological, as for homeomorphisms' mapping classes; `ι` is the inclusion in the closed surface, and for other maps the same words define it. -/
def IsIdealArc (ι : S → Sbar) (A : Set S) : Prop :=
  ∃ a : C(ℝ, S), IsEmbedding a ∧ Set.range a = A ∧
    (∃ q, q ∉ Set.range ι ∧ Tendsto (fun t => ι (a t)) atBot (𝓝 q)) ∧
    (∃ q, q ∉ Set.range ι ∧ Tendsto (fun t => ι (a t)) atTop (𝓝 q)) ∧
    ¬ ∃ d : C(Metric.closedBall (0 : ℂ) 1, Sbar), IsEmbedding d ∧
      d '' {z | ‖(z : ℂ)‖ = 1} = closure (ι '' A) ∧
      d '' {z | ‖(z : ℂ)‖ < 1} ⊆ Set.range ι

/-- Two subsets of the surface are isotopic: a homeomorphism isotopic to the identity carries one
onto the other. -/
def IsotopicArcs (A B : Set S) : Prop :=
  ∃ h : S ≃ₜ S, h.IsotopicB (Homeomorph.refl S) ∧ h '' A = B

variable (S) in
/-- Isotopy classes of subsets of a space: subsets up to ambient isotopy.  The classes of the
sets with `Teichmuller.IsIdealArc` are the ideal arcs of the sources, homotopy classes of paths
between punctures (`Checks.isotopyClass_mk_eq_iff_homotopic`).

See more: standard textbooks
Convention: two subsets are isotopic when a homeomorphism of the space isotopic to the identity carries one onto the other. -/
def IsotopyClass : Type u :=
  Quot (IsotopicArcs (S := S))

namespace IsotopyClass

/-- The isotopy class of a subset: for an arc, the ideal arc that it represents.

See more: standard textbooks -/
def mk (A : Set S) : IsotopyClass S :=
  Quot.mk _ A

/-- The action of a homeomorphism on isotopy classes of subsets, `c ↦ h (c)`.

See more: standard textbooks
Convention: defined for every homeomorphism of the surface; isotopic ones act in the same way. -/
def map (h : S ≃ₜ S) : IsotopyClass S → IsotopyClass S :=
  Quot.map (Set.image h) fun A B ⟨k, hk, hAB⟩ => by
    refine ⟨(h.symm.trans k).trans h, ?_, ?_⟩
    · obtain ⟨F⟩ := hk
      refine ⟨⟨⟨⟨fun tx => h (F (tx.1, h.symm tx.2)), by fun_prop⟩, fun x => ?_, fun x => ?_⟩,
        fun t => ?_⟩⟩
      · exact congrArg h (F.apply_zero (h.symm x))
      · exact (congrArg h (F.apply_one (h.symm x))).trans (h.apply_symm_apply x)
      · exact h.isHomeomorph.comp ((F.prop' t).comp h.symm.isHomeomorph)
    · rw [← hAB, ← Set.image_comp, ← Set.image_comp]
      exact congrFun (congrArg Set.image (funext fun x => congrArg (fun y => h (k y))
        (h.symm_apply_apply x))) A

/-- An ideal triangulation up to isotopy, as a set of ideal arcs: the classes of the edges of a
division of the surface into finitely many ideal triangles.  The edges are disjoint simple arcs
between punctures that cut the surface into triangles, as in Kashaev's definition
(`Checks.CutIntoTriangles.isIdealTriangulation_iff_cutIntoTriangles`), and the sets of their
classes are Penner's maximal arc families (`Checks.ArcFamily.isIdealTriangulation_iff_maximal`).

See more: kashaev-quantization-teichmuller p.4
Convention: an ideal triangulation is given by ideal triangles glued to the surface, which is the same as a maximal family of disjoint, pairwise non-isotopic essential arcs, the sources' definition. -/
def IsIdealTriangulation (τ : Set (IsotopyClass S)) : Prop :=
  ∃ (F E : Type) (T : Surface.IdealTriangulation S F E),
    τ = Set.range fun e => mk (T.edgeSet e)

open Classical in
/-- The number on a class: the one given on the members, and `0` on the other classes. -/
def weightValue (a : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) (c : IsotopyClass S) : ℝ :=
  if h : c ∈ a.1 then (a.2 ⟨c, h⟩ : ℝ) else 0

open Classical in
/-- A Ptolemy move: positive numbers `x` on an ideal triangulation `τ` are sent to positive
numbers on the triangulation flipped at an arc `e` between two different triangles with sides
`a, b, e` and `c, d, e`, keeping the values of the other arcs and giving the new arc `e'` the
value `(x a * x c + x b * x d) / x e`.

See more: kashaev-quantization-teichmuller p.4
Convention: the sides `a, b, c, d` follow each other around the quadrilateral and need not be distinct arcs; the move is a relation between weighted triangulations, triangulations being up to isotopy. -/
def IsPtolemyMove (a b : Σ τ : Set (IsotopyClass S), τ → {x : ℝ // 0 < x}) : Prop :=
  ∃ (F E : Type) (T T' : Surface.IdealTriangulation S F E) (f₁ f₂ : F) (k₁ k₂ : Fin 3)
    (x y : E → ℝ),
    f₁ ≠ f₂ ∧ T.IsDiagonalExchange T' f₁ k₁ f₂ k₂ ∧
    a.1 = Set.range (fun e => mk (T.edgeSet e)) ∧ b.1 = Set.range (fun e => mk (T'.edgeSet e)) ∧
    (∀ e, weightValue a (mk (T.edgeSet e)) = x e) ∧
    (∀ e, weightValue b (mk (T'.edgeSet e)) = y e) ∧
    (∀ e, e ≠ T.side f₁ k₁ → y e = x e) ∧
    y (T.side f₁ k₁) = (x (T.side f₁ (k₁ + 1)) * x (T.side f₂ (k₂ + 1)) +
      x (T.side f₁ (k₁ + 2)) * x (T.side f₂ (k₂ + 2))) / x (T.side f₁ k₁)

end IsotopyClass

end Teichmuller
