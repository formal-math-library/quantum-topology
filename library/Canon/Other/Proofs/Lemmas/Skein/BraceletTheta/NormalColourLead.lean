import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColour
import Canon.Other.Proofs.Lemmas.Skein.MullerTrace.Spanning
import Canon.Other.Proofs.Skein.Marked.QuantumAlgebra

/-!
# The colouring is additive

With marked points on the boundary the colouring of a crossingless diagram is determined by its
class in the Muller algebra, as the unit lead of the trace. So isotopic diagrams have one
colouring, a diagram with a colouring is irreducible, as a trivial curve would split off a number
that is no unit, and its colouring is the sum of those of its curves.

## Main results

* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.eq_of_isIsotopic`
* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.isIrreducible`
* `Canon.MarkedSurface.ShiftBoxes.HasNormalColour.eq_sum`
-/

noncomputable section

open MulOpposite
open scoped LaurentPolynomial Manifold

namespace Canon.MarkedSurface

open Skein TriangleGluing BasedQuantumTorus

variable {S : MarkedSurface}

/-- The unit `v = q^(1/2)` gives no unit sum `-v⁴ - v⁻⁴`. -/
private lemma not_isUnit_circleValue :
    ¬IsUnit (-((halfVariable ^ (4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) -
      ((halfVariable ^ (-4 : ℤ) : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹])) := fun h => by
  let f : ℤ[T;T⁻¹] →+* ℤ := LaurentPolynomial.eval₂ (RingHom.id ℤ) (1 : ℤˣ)
  have hv : Units.map f.toMonoidHom halfVariable = 1 :=
    Units.ext (by simp [f, halfVariable])
  have hpow : ∀ z : ℤ, f ((halfVariable ^ z : ℤ[T;T⁻¹]ˣ) : ℤ[T;T⁻¹]) = 1 := fun z => by
    have h1 : Units.map f.toMonoidHom (halfVariable ^ z) = 1 := by rw [map_zpow, hv, one_zpow]
    exact congrArg Units.val h1
  have := h.map f
  rw [map_sub, map_neg, hpow, hpow] at this
  norm_num [Int.isUnit_iff] at this

namespace CurveDiagram.IsCrossingless

variable {G : CurveDiagram S}

/-- One curve of a crossingless diagram is crossingless. -/
lemma single (hG : G.IsCrossingless) (i : Fin G.numCurves) : (G.single i).IsCrossingless :=
  fun a b s hs t ht h => ⟨Subsingleton.elim (α := Fin 1) a b, (hG _ _ s hs t ht h).2⟩

/-- Some curves of a crossingless diagram have, up to a power of `v`, the product of their
classes. -/
lemma exists_mk_select_eq_smul_prod (hS : S.BoundaryMarked) (hG : G.IsCrossingless) (R : Type*)
    [CommRing R] (v : Rˣ) : ∀ {n : ℕ} (e : Fin n → Fin G.numCurves) (he : Function.Injective e),
      ∃ z : ℤ, MullerAlgebra.mk R v (hG.select he).flatLink =
        ((v ^ z : Rˣ) : R) •
          (List.ofFn fun a => MullerAlgebra.mk R v (hG.single (e a)).flatLink).prod
  | 0, e, he => by
    refine ⟨0, ?_⟩
    rw [zpow_zero, Units.val_one, one_smul, List.ofFn_zero, List.prod_nil,
      ← MullerAlgebra.mk_empty_eq_one (S := S)]
    refine MullerAlgebra.mk_eq_of_isHomotopic (.of_eq ?_ ?_)
    · exact Set.ext fun x => ⟨fun hx => (Set.mem_iUnion.1 hx).choose.elim0,
        fun hx => (Set.mem_iUnion.1 hx).choose.elim0⟩
    · rw [(hG.select he).flatLink_isOver]
      exact funext fun _ => funext₂ fun _ _ => (eq_false fun ⟨j, _⟩ => j.elim0).symm
  | n + 1, e, he => by
    obtain ⟨z, hz⟩ := exists_mk_select_eq_smul_prod hS hG R v (e ∘ Fin.succ)
      (he.comp (Fin.succ_injective n))
    obtain ⟨c, hc⟩ := hG.exists_mk_eq_smul_mul hS he (hG.single (e 0)) (hG.select _) R v
    refine ⟨c + z, ?_⟩
    rw [hc, hz, List.ofFn_succ, List.prod_cons, mul_smul_comm, smul_smul, ← Units.val_mul,
      ← zpow_add]

/-- A crossingless diagram has, up to a power of `v`, the product of the classes of its
curves. -/
lemma exists_mk_eq_smul_prod (hS : S.BoundaryMarked) (hG : G.IsCrossingless) (R : Type*)
    [CommRing R] (v : Rˣ) :
    ∃ z : ℤ, MullerAlgebra.mk R v hG.flatLink =
      ((v ^ z : Rˣ) : R) •
        (List.ofFn fun a => MullerAlgebra.mk R v (hG.single a).flatLink).prod := by
  obtain ⟨z, hz⟩ := hG.exists_mk_select_eq_smul_prod hS R v id Function.injective_id
  refine ⟨z, (MullerAlgebra.mk_eq_of_isHomotopic
    (hG.flatLink_isHomotopic_of_image_eq (hG.select _) ?_)).trans hz⟩
  rfl

end CurveDiagram.IsCrossingless

namespace ShiftBoxes.HasNormalColour

variable {B : ShiftBoxes S} {T : IdealTriangulation S} {D D' : CurveDiagram S}
  {c c' : Fin T.numFaces × Fin 3 → ℕ}

/-- A colouring is the corner datum of its crossing numbers. -/
private lemma eq_of_edgeSum_eq (h : B.HasNormalColour T D c) (h' : B.HasNormalColour T D' c')
    (he : (T.gluing.edgeSum fun a => (c a : ℤ)) = T.gluing.edgeSum fun a => (c' a : ℤ)) :
    c = c' := funext fun a => by
  have h₁ := corner_edgeSum h.isCornerData a
  rw [he, corner_edgeSum h'.isCornerData a] at h₁
  exact_mod_cast h₁.symm

/-- Isotopic diagrams have one colouring. -/
theorem eq_of_isIsotopic (h : B.HasNormalColour T D c) (h' : B.HasNormalColour T D' c')
    (hi : D.IsIsotopic D') : c = c' := by
  obtain ⟨μ, -, -, hlead, -⟩ := exists_colourTrace B T halfVariable
  have hD := h.1
  have hD' := h'.1
  have e := hlead D hD c h
  rw [MullerAlgebra.mk_eq_of_isHomotopic
    (CurveDiagram.IsCrossingless.flatLink_isHomotopic_of_isIsotopic hi hD hD')] at e
  exact eq_of_edgeSum_eq h h' (e.eq (hlead D' hD' c' h'))

/-- A diagram with a colouring is irreducible: a trivial curve would split off a number that is no
unit. -/
theorem isIrreducible (hS : S.BoundaryMarked) (h : B.HasNormalColour T D c) : D.IsIrreducible := by
  obtain ⟨μ, -, -, hlead, -⟩ := exists_colourTrace B T halfVariable
  have hD := h.1
  refine ⟨hD, fun i ⟨f, hf, hcomp, _⟩ => ?_⟩
  obtain ⟨d, hd⟩ := hD.exists_mk_eq_smul_prod hS ℤ[T;T⁻¹] halfVariable
  obtain ⟨z, hz, hzi⟩ := hD.exists_mk_single_eq_smul_one hS hf hcomp (hD.single i)
    ℤ[T;T⁻¹] halfVariable
  have hdiv : ∀ l : List (MullerAlgebra S ℤ[T;T⁻¹] halfVariable),
      MullerAlgebra.mk _ _ (hD.single i).flatLink ∈ l → ∃ y, l.prod = z • y := fun l hl => by
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hl
    refine ⟨l₁.prod * l₂.prod, ?_⟩
    rw [List.prod_append, List.prod_cons, hzi, smul_mul_assoc, one_mul, mul_smul_comm]
  obtain ⟨y, hy⟩ := hdiv
    (List.ofFn fun a => MullerAlgebra.mk _ halfVariable (hD.single a).flatLink)
    (List.mem_ofFn.2 ⟨i, rfl⟩)
  have hu := (hlead D hD c h).1
  rw [hd, hy, smul_smul, map_smul, unop_smul, map_smul, Finsupp.smul_apply, smul_eq_mul] at hu
  have hzu := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hu)
  rcases hz with rfl | rfl
  · exact not_isUnit_zero hzu
  · exact not_isUnit_circleValue hzu

/-- The colouring of a diagram is the sum of the colourings of its curves. -/
theorem eq_sum (hS : S.BoundaryMarked) (h : B.HasNormalColour T D c)
    {cs : Fin D.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, B.HasNormalColour T (D.single i) (cs i)) : c = ∑ i, cs i := by
  obtain ⟨μ, -, -, hlead, -⟩ := exists_colourTrace B T halfVariable
  have hD := h.1
  let x : Fin D.numCurves → Fin T.numEdges → ℤ := fun i =>
    T.gluing.edgeSum fun a => (cs i a : ℤ)
  -- the product of the classes of the curves has the sum as unit lead
  have hprod : ∀ {n : ℕ} (e : Fin n → Fin D.numCurves), HasUnitLead
      (unop (μ (List.ofFn fun a => MullerAlgebra.mk _ _ (hD.single (e a)).flatLink).prod))
      (∑ a, x (e a)) := fun {n} e => by
    induction n with
    | zero =>
      rw [List.ofFn_zero, List.prod_nil, map_one, unop_one, Fin.sum_univ_zero]
      have h1 : (1 : T.gluing.ChekhovFockAlgebra halfVariable⁻¹) = basis _ _ 0 := by
        rw [basis_apply, monomial_zero]
      refine ⟨by rw [h1, Module.Basis.repr_self, Finsupp.single_eq_same]; exact isUnit_one,
        fun a ha => le_of_eq ?_⟩
      rw [h1, Module.Basis.repr_self] at ha
      exact (Finsupp.single_apply_ne_zero.1 ha).1
    | succ n ih =>
      rw [List.ofFn_succ, List.prod_cons, map_mul, unop_mul, Fin.sum_univ_succ,
        add_comm (x (e 0))]
      exact (ih fun a => e a.succ).mul (hlead _ _ _ (hcs (e 0)))
  obtain ⟨d, hd⟩ := hD.exists_mk_eq_smul_prod hS ℤ[T;T⁻¹] halfVariable
  have hL := hlead D hD c h
  rw [hd, map_smul, unop_smul] at hL
  have hsum : (∑ i, x i) = T.gluing.edgeSum fun a => (c a : ℤ) :=
    ((hprod id).smul (Units.isUnit _)).eq hL
  funext a
  have h₁ := corner_edgeSum h.isCornerData a
  have h₂ := corner_edgeSum
    (t := fun b => ((∑ i, cs i) b : ℤ)) (G := T.gluing) (fun p q e => ?_) a
  · have hx : (T.gluing.edgeSum fun b => ((∑ i, cs i) b : ℤ)) = ∑ i, x i := by
      funext e
      simp only [Finset.sum_apply, x, TriangleGluing.edgeSum, Nat.cast_sum, Finset.sum_add_distrib]
    rw [hx, hsum, h₁] at h₂
    exact_mod_cast h₂
  · simp only [Finset.sum_apply, Nat.cast_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => (hcs i).isCornerData p q e

end ShiftBoxes.HasNormalColour

end Canon.MarkedSurface

end
