/-
Linear changes of the variables at the legs of open Jacobi diagrams.
-/
import Canon.Jacobi.TreeDiagram
import Canon.Lemmas.Jacobi.TangleIso
import Canon.Lemmas.Jacobi.TangleSpace
import Canon.Lemmas.Jacobi.TreeIso

/-!
# Linear changes of variables

The colours of the legs of an open Jacobi diagram play the part of variables.

## Main definition

* `Published3.Jacobi.substitute k A`: the linear map that replaces every leg of colour `s` by the
  linear combination `∑ t, A s t • t` of new colours.
-/

noncomputable section

namespace Published3.Jacobi

open _root_.Jacobi TangleSpace TangleDiagram

variable {S T : Type}

open Classical in
/-- The graph of the diagram `D` with the colour `i l` at its leg `l`, all legs being free. -/
def recolour (D : TangleDiagram S) (i : D.L → T) : TangleDiagram T where
  V := D.V
  L := D.L
  graph := D.graph
  legs t := (Finset.univ.filter fun l => i l = t).toList
  legs_nodup _ := Finset.nodup_toList _
  legs_disjoint s t hst l hs ht := hst <| by
    rw [Finset.mem_toList, Finset.mem_filter] at hs ht
    exact hs.2.symm.trans ht.2
  legs_cover l := ⟨i l, by simp⟩
  linked_leg := D.linked_leg

/-- An identification of two diagrams identifies them with new colours if the colours correspond. -/
theorem iso_recolour {D E : TangleDiagram S} (f : D.V ≃ E.V) (g : D.L ≃ E.L)
    (h : E.graph = D.graph.map (Equiv.sumCongr (Equiv.prodCongr f (Equiv.refl (Fin 3))) g))
    (i : E.L → T) :
    Iso (fun _ => SiteKind.asterisk) (recolour D (i ∘ g)) (recolour E i) :=
  ⟨f, g, h, fun t => by
    refine (List.perm_ext_iff_of_nodup (Finset.nodup_toList _)
      ((Finset.nodup_toList _).map g.injective)).2 fun l => ?_
    obtain ⟨l, rfl⟩ := g.surjective l
    simp⟩

variable (k : Type*) [CommRing k] [Fintype T]

/-- The **linear change of variables** `D(x) ↦ D(A x)` of open Jacobi diagrams.  The legs of a
diagram are labelled by the variables in `S`; each leg labelled `s` is labelled by the linear
combination `∑ t, A s t • t` of the variables in `T` instead, which means the sum over all ways of
picking one variable for every leg, each with the product of the coefficients of the picked
variables.  If `x` goes to `x₁ + ⋯ + xₙ`, for instance, every leg labelled `x` gets a label among
`x₁, …, xₙ`, in all possible ways.

See more: bgrt-aarhus-integral-rational p.12
See more: garoufalidis-kricker-rational-noncommutative-invariant p.48
Convention: all legs of the diagrams are free, with no link relations on their labels; a label that stays goes to itself by a row of the unit matrix; each component of a diagram has a leg, as in `Jacobi.TangleSpace`. -/
def substitute (A : S → T → k) :
    TangleSpace k (fun _ : S => SiteKind.asterisk) →ₗ[k]
      TangleSpace k (fun _ : T => SiteKind.asterisk) :=
  lift (fun D => ∑ i : D.L → T, (∏ l, A (D.site l) (i l)) • of k _ (recolour D i))
    (fun D E h => by
      obtain ⟨f, g, hg, hl⟩ := h
      refine Fintype.sum_equiv (g.arrowCongr (Equiv.refl T)).symm _ _ fun i => ?_
      congr 1
      · exact (Fintype.prod_equiv g _ _ fun l => by rw [site_of_iso g hl l]; rfl).symm
      · exact of_iso (iso_recolour f g hg i))
    (fun D v i j hij => by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by
        rw [← smul_neg, ← of_swapSlots (recolour D c) v hij]
        rfl)
    (fun D v w hD hvw => by
      refine (Finset.sum_congr rfl fun c _ => ?_).trans Finset.sum_add_distrib
      rw [of_ihx (recolour D c) hD hvw, smul_add]
      rfl)
    (fun _ _ _ _ _ _ _ hs _ => by simp at hs)
    (fun _ _ _ hs _ => by simp at hs)

end Published3.Jacobi

end
