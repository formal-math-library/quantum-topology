import Canon.FiniteTypeFoundations.JacobiCategory.Series
import Mathlib.Data.Fintype.BigOperators

/-!
# Linear changes of the variables on the legs of Jacobi diagrams

The colours on the legs of open Jacobi diagrams play the role of the variables of a polynomial,
and the disjoint union that of the product of polynomials. A linear change of variables writes a
linear combination of new colours on every leg in place of its old colour, and expands the result
multilinearly over the legs.

## Main definitions

* `Published2.LegLabels.reparametrize M`: the linear change of variables `c ↦ M c` on coloured
  diagrams, a map of algebras.
* `Published2.LegLabels.reparametrizeSeries M`: the same for series of coloured diagrams.
-/

noncomputable section

namespace Published2.LegLabels

open Jacobi FiniteTypeFoundations FiniteTypeFoundations.DiagramSpace

universe u

variable {k : Type u} [CommRing k] {C C' : Type}

/-- The element denoted by a graph whose leg `l` carries the linear combination `a l` of colours:
the sum over all ways `f` of choosing one colour on every leg. -/
private def expand {L : Type} [Fintype L] [DecidableEq L] (a : L → C' →₀ k) :
    Space k L →ₗ[k] DiagramSpace k C' :=
  ∑ f ∈ Fintype.piFinset fun l => (a l).support, (∏ l, a l (f l)) • ofSpace k f

private theorem expand_relabelLegs {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L']
    [DecidableEq L'] (e : L ≃ L') (a : L' → C' →₀ k) (x : Space k L) :
    expand a (Space.relabelLegs k e x) = expand (fun l => a (e l)) x := by
  simp only [expand, LinearMap.sum_apply, LinearMap.smul_apply, ofSpace_relabelLegs]
  refine Finset.sum_nbij' (fun f => f ∘ e) (fun f => f ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro f hf
    exact Fintype.mem_piFinset.mpr fun l => Fintype.mem_piFinset.mp hf (e l)
  · intro f hf
    refine Fintype.mem_piFinset.mpr fun l => ?_
    simpa using Fintype.mem_piFinset.mp hf (e.symm l)
  · intro f _
    funext l; simp
  · intro f _
    funext l; simp
  · intro f _
    rw [← Equiv.prod_comp e]
    rfl

/-- The linear change of variables as a linear map: every leg gets the combination of its
colour. -/
private def hom (M : C → C' →₀ k) : DiagramSpace k C →ₗ[k] DiagramSpace k C' :=
  lift (fun _ _ _ col => expand fun l => M (col l))
    (fun _ _ _ _ _ _ e col x => expand_relabelLegs e (fun l => M (col l)) x)

private theorem hom_of (M : C → C' →₀ k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) :
    hom M (of k G col) = ∑ f ∈ Fintype.piFinset fun l => (M (col l)).support,
      (∏ l, M (col l) (f l)) • of k G f := by
  rw [hom, lift_of, expand, LinearMap.sum_apply]
  exact Finset.sum_congr rfl fun f _ => by rw [LinearMap.smul_apply, ofSpace_cls]

private theorem hom_one (M : C → C' →₀ k) : hom M 1 = 1 := by
  rw [one_def, hom_of, Fintype.piFinset_of_isEmpty, Fintype.sum_unique, Finset.univ_eq_empty,
    Finset.prod_empty, one_smul]
  exact congrArg (of k _) (funext fun l => l.elim0)

private theorem hom_mul (M : C → C' →₀ k) (x y : DiagramSpace k C) :
    hom M (x * y) = hom M x * hom M y := by
  have h : (mulHom k C).compr₂ (hom M) = (mulHom k C').compl₁₂ (hom M) (hom M) := by
    refine hom_ext fun n L _ _ G col => hom_ext fun m N _ _ H col' => ?_
    rw [LinearMap.compr₂_apply, LinearMap.compl₁₂_apply, mulHom_of_of, hom_of]
    refine Eq.trans ?_ (congrArg₂ (· * ·) (hom_of M G col) (hom_of M H col')).symm
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    refine Finset.sum_nbij' (fun f => (f ∘ Sum.inl, f ∘ Sum.inr)) (fun p => Sum.elim p.1 p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro f hf
      rw [Fintype.mem_piFinset] at hf
      exact Finset.mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun l => hf (Sum.inl l),
        Fintype.mem_piFinset.mpr fun l => hf (Sum.inr l)⟩
    · intro p hp
      rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      exact Fintype.mem_piFinset.mpr (Sum.rec hp.1 hp.2)
    · intro f _
      exact Sum.elim_comp_inl_inr f
    · intro p _
      rfl
    · intro f _
      rw [smul_mul_smul_comm, of_mul_of, Sum.elim_comp_inl_inr, Fintype.prod_sum_type]
      rfl
  exact LinearMap.congr_fun (LinearMap.congr_fun h x) y

/-- The **linear change of variables** `D ↦ D / (c → M c)` on the legs of Jacobi diagrams, for a
family of linear combinations `M c` of new colours, one for each old colour `c`. In a diagram
every leg of colour `c` gets the label `M c`, and a diagram whose legs carry combinations of
colours is expanded multilinearly: it is the sum, over all ways `f` of choosing one colour `f l`
from the combination on each leg `l` separately, of the product of the coefficients of the chosen
colours times the diagram with the colours `f l`. So after `x → α + β` a diagram with two legs of
colour `x` becomes a sum of four diagrams. The map respects disjoint unions and the empty diagram:
it is a map of algebras, like a linear change of variables for polynomials.

See more: bgrt-aarhus-integral-rational p.12
Convention: on the space of diagrams before completion; any commutative ring of coefficients and any sets of colours; the change of variables need not be invertible, and a colour may be replaced by zero. -/
def reparametrize (M : C → C' →₀ k) : DiagramSpace k C →ₐ[k] DiagramSpace k C' :=
  AlgHom.ofLinearMap (hom M) (hom_one M) (hom_mul M)

/-- The value on the diagram given by the graph `G` and the colours `col l` of its legs. -/
theorem reparametrize_of (M : C → C' →₀ k) {V L : Type} [Fintype V] [Fintype L] [DecidableEq L]
    (G : Diagram V L) (col : L → C) :
    reparametrize M (of k G col) = ∑ f ∈ Fintype.piFinset fun l => (M (col l)).support,
      (∏ l, M (col l) (f l)) • of k G f :=
  hom_of M G col

/-- A linear change of variables keeps the degree. -/
theorem reparametrize_mem_degreePart (M : C → C' →₀ k) (d : ℕ) (x : DiagramSpace k C)
    (hx : x ∈ degreePart k C d) : reparametrize M x ∈ degreePart k C' d :=
  degreePart_induction (P := fun x => reparametrize M x ∈ degreePart k C' d) hx (by simp)
    (fun n L _ _ G col hn => by
      rw [reparametrize_of]
      exact Submodule.sum_mem _ fun f _ => Submodule.smul_mem _ _
        (of_mem_degreePart G f (by rwa [Fintype.card_fin])))
    (fun a b ha hb => by rw [map_add]; exact add_mem ha hb)
    (fun r a ha => by rw [map_smul]; exact Submodule.smul_mem _ r ha)

/-- The linear change of variables `c → M c` on series of Jacobi diagrams with coloured legs: it
replaces, in every term of the series, each colour `c` on a leg by the combination `M c`, expanded
multilinearly over the legs as in `Published2.LegLabels.reparametrize`. It keeps the degree, so
that it is applied term by term, and it is a map of algebras.

See more: bgrt-aarhus-integral-rational p.12
Convention: the series are those of the completion for the degree, half the number of all vertices; any commutative ring of coefficients, any sets of colours and any linear change of variables. -/
def reparametrizeSeries (M : C → C' →₀ k) : JacobiSeries k C →ₐ[k] JacobiSeries k C' :=
  GradedCompletion.map (reparametrize M) (reparametrize_mem_degreePart M)

end Published2.LegLabels

end
