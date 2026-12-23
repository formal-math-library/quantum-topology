import Canon.Other.Proofs.Lemmas.Skein.LocalizedSkein
import Canon.Other.Proofs.Lemmas.Skein.MarkedEndDegree
import Canon.Other.Proofs.Skein.Marked.Lamination
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# The endpoint grading of the localised skein algebra

The endpoint grading of the Muller algebra extends to the localised algebra, with degrees in the
integer combinations of points, and the products attached to a lamination are homogeneous.
-/

noncomputable section

open Polynomial AddMonoidAlgebra

namespace Canon.MarkedSurface

variable {S : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ}

/-- The endpoint degree of a link as an integer combination of points. -/
def CurveDiagram.intDegree (D : CurveDiagram S) : S.carrier →₀ ℤ :=
  D.endDegree.mapRange Nat.cast Nat.cast_zero

/-- The endpoint degree of a lamination, each curve counted with its integer. -/
def IntegerLamination.intDegree (μ : IntegerLamination S) : S.carrier →₀ ℤ :=
  ∑ i, μ.weight i • (μ.single i).intDegree

lemma CurveDiagram.intDegree_eq_zero (D : CurveDiagram S) (h : ∀ i, D.isArc i = false) :
    D.intDegree = 0 := by
  have he : D.endDegree = 0 := Finset.sum_eq_zero fun a _ => by
    have := CurveDiagram.isArc_of_mem_ends a
    simp [h] at this
  rw [intDegree, he, Finsupp.mapRange_zero]

variable (δ : LocalizedSkeinAlgebra S R v →ₐ[R]
    AddMonoidAlgebra (LocalizedSkeinAlgebra S R v) (S.carrier →₀ ℤ))
  (hδ : ∀ L, δ (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) =
    single L.toCurveDiagram.intDegree (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)))

variable (S R v) in
/-- The endpoint grading of the localised skein algebra. -/
theorem exists_localizedGrading :
    ∃ δ : LocalizedSkeinAlgebra S R v →ₐ[R]
        AddMonoidAlgebra (LocalizedSkeinAlgebra S R v) (S.carrier →₀ ℤ),
      ∀ L, δ (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) =
        single L.toCurveDiagram.intDegree
          (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) := by
  obtain ⟨δ, hδ⟩ := MullerAlgebra.exists_endGrading S v
  let f : MullerAlgebra S R v →ₐ[R]
      AddMonoidAlgebra (LocalizedSkeinAlgebra S R v) (S.carrier →₀ ℤ) :=
    ((mapDomainAlgHom R _ (Finsupp.mapRange.addMonoidHom (Nat.castAddMonoidHom ℤ))).comp
      (mapAlgHom (S.carrier →₀ ℕ) (MullerAlgebra.toLocalized R v))).comp δ
  have hf : ∀ L, f (MullerAlgebra.mk R v L) = single L.toCurveDiagram.intDegree
      (MullerAlgebra.toLocalized R v (MullerAlgebra.mk R v L)) := fun L => by
    simp [f, hδ, CurveDiagram.intDegree]
  refine ⟨liftLocalized f fun L hB => ?_, fun L => (liftLocalized_toLocalized _ _ _).trans (hf L)⟩
  obtain ⟨u, hu⟩ := isUnit_toLocalized_boundaryCurve (R := R) (v := v) L hB
  rw [hf, ← hu]
  exact ⟨⟨single L.toCurveDiagram.intDegree ↑u, single (-L.toCurveDiagram.intDegree) ↑u⁻¹,
    by simp [single_mul_single, one_def], by simp [single_mul_single, one_def]⟩, rfl⟩

include hδ in
/-- The products attached to a lamination are homogeneous of the degree of the lamination. -/
theorem IntegerLamination.quantumProduct_homogeneous (p : ℕ → R[X]) (μ : IntegerLamination S) :
    δ (MullerAlgebra.toLocalized R v (μ.quantumProduct R v p)) =
      single μ.intDegree (MullerAlgebra.toLocalized R v (μ.quantumProduct R v p)) := by
  have hfac : ∀ i, δ
      (MullerAlgebra.toLocalized R v (aeval (MullerAlgebra.mk R v (μ.componentLink i))
      (bif μ.isArc i then X ^ μ.weight i else p (μ.weight i)))) =
      single (μ.weight i • (μ.single i).intDegree)
        (MullerAlgebra.toLocalized R v (aeval (MullerAlgebra.mk R v (μ.componentLink i))
          (bif μ.isArc i then X ^ μ.weight i else p (μ.weight i)))) := by
    intro i
    have h := hδ (μ.componentLink i)
    cases hi : μ.isArc i
    · have h0 : (μ.single i).intDegree = 0 := CurveDiagram.intDegree_eq_zero _ fun _ => hi
      rw [show (μ.componentLink i).toCurveDiagram = μ.single i from rfl, h0] at h
      rw [h0, smul_zero, cond_false, ← aeval_algHom_apply, ← aeval_algHom_apply, h,
        ← singleZeroAlgHom_apply (R := R), aeval_algHom_apply, singleZeroAlgHom_apply]
    · simp only [cond_true, map_pow, aeval_X, h, single_pow]
      rfl
  rw [quantumProduct, map_smul, map_smul, map_list_prod, map_list_prod, List.map_map,
    List.map_ofFn, List.map_ofFn]
  suffices key : ∀ (n : ℕ) (d : Fin n → S.carrier →₀ ℤ) (x : Fin n → LocalizedSkeinAlgebra S R v),
      (List.ofFn fun i => single (d i) (x i)).prod = single (∑ i, d i) (List.ofFn x).prod by
    rw [show (δ ∘ MullerAlgebra.toLocalized R v) ∘ _ = fun i => single _ _ from funext hfac, key,
      smul_single]
    rfl
  intro n d x
  induction n with
  | zero => simp [one_def]
  | succ n ih =>
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, Fin.sum_univ_succ,
      ih (fun i => d i.succ) (fun i => x i.succ), single_mul_single]

end Canon.MarkedSurface

end
