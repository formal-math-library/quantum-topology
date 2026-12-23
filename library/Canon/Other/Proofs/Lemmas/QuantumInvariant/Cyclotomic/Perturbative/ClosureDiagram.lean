import Canon.Other.Proofs.Lemmas.Braid.BlockCable.Successor
import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Labels
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.ClosureClass
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidLinkForm
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.BraidValue
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.SplitDiagram
import Canon.Other.Proofs.Lemmas.Skein.Slide.ProjectionBridge

/-!
# The coloured values of a presentation by a closed braid with framing numbers

An ascending word that touches every position and numbers at the positions present a homology
sphere by a framed link whose coloured values are the state sum of the word, times the twists of
the colours to the numbers less the writhes of the components with themselves.

## Main results

* `Canon.BraidWord.exists_representsFramed_braidValue`
-/

noncomputable section

open Finset LaurentPolynomial
open scoped Manifold

namespace Canon.BraidWord

open BraidGroup RankOneBridge Skein.SpaceBracket

variable {m : ℕ} {C C' : Type*}

/-- The quadratic form in renamed components. -/
theorem linkForm_equiv_comp (e : C ≃ C') (X : C' → ℤ) :
    ∀ (w : BraidWord m) (c : Fin m → C), linkForm w (e ∘ c) X = linkForm w c (X ∘ e)
  | [], _ => rfl
  | l :: w, c => by
    rw [linkForm, linkForm, Function.comp_assoc, linkForm_equiv_comp e X w]
    rfl

/-- The state sum in renamed components. -/
theorem braidValue_equiv_comp [Fintype C] [Fintype C'] {R : Type*} [CommRing R] (A : Rˣ)
    (w : BraidWord m) (e : C ≃ C') (c : Fin m → C) (n : C' → ℕ) :
    braidValue A w (e ∘ c) n = braidValue A w c (n ∘ e) := by
  have hsup : univ.sup n = univ.sup (n ∘ e) := by
    rw [← map_univ_equiv e, sup_map]
    rfl
  simp only [braidValue, closedSum, colourBox, hsup, Function.comp_apply]

/-- An ascending word that touches every position, with numbers at the positions that present a
class, has a diagram of a presentation whose linking form and coloured values are those of the
word corrected by the numbers less the writhes of the components with themselves. -/
theorem exists_representsFramed_braidValue {n k : ℕ} (hn : 0 < n) {w : BraidWord n}
    (hasc : IsAscending w) (ht : ∀ p, IsTouched w p) {c : Fin n → Fin k} {rep : Fin k → Fin n}
    (hc : c ∘ toPerm (ofWord w) = c) (hrep : ∀ i, c (rep i) = i)
    (hcycle : ∀ p, (toPerm (ofWord w)).SameCycle (rep (c p)) p)
    {φ : Fin n → ℤ} {cls : HomologySphereClass} (h : IsClosureClass (ofWord w) φ cls) :
    ∃ (M : OrientedHomologySphere) (L : SpatialFramedLink) (D : LinkDiagram)
      (κ : D.Component ≃ Fin k),
      M.toClass = cls ∧ L.IsSurgeryPresentation M.orientation ∧ D.RepresentsFramed L ∧
      (∀ X : Fin k → ℤ, ∑ x, ∑ y, D.doubledLinkingMatrix x y * (X (κ x) * X (κ y)) =
        2 * (linkForm w c X +
          ∑ i, (φ (rep i) - linkForm w c (Pi.single i 1)) * X i ^ 2)) ∧
      ∀ d : Fin k → ℕ, D.framedColoredJones (d ∘ κ) =
        T (∑ i, (φ (rep i) - linkForm w c (Pi.single i 1)) * ((d i : ℤ) ^ 2 - 1)) *
          braidValue (isUnit_T (R := ℤ) 1).unit w c d := by
  classical
  obtain ⟨v, hv, M, hφ, hM, hMc⟩ := h.exists_closedLink rfl
  set L : SpatialFramedLink := ⟨w.closedLink, v, hv⟩
  obtain ⟨D, hD⟩ := L.exists_representsFramed
  obtain ⟨κD, hlkD, hD'⟩ := hD.exists_evalAt_coloredBracket_eq (isUnit_T (R := ℤ) 1).unit
  obtain ⟨hg, place, hs, hl⟩ := w.exists_labelsPositions_closedLink
  set B := w.closedLink.blackboard hg.immersed
  obtain ⟨e, he⟩ := (LinkDiagram.IsProjectionVia.visits hg hs).exists_componentEquiv
  replace he : ∀ u, e (w.closureDiagram.componentAt u) = (place u).1 := he
  -- the edge round the axis in a position lies on the component through it
  have haxis : ∀ p, e (axisComponent ht p) = w.componentAt p := fun p => by
    refine (he _).trans ?_
    set u := MelvinMorton.edgeAt ht 0 p with hu
    have hup : w.slotPos (u.1, w.closureDiagram.inSlot u.1 u.2) = p :=
      (slotPos_inSlot_eq_ite w u.1 u.2).trans (MelvinMorton.visitPos_edgeAt ht 0 p)
    show (place (u.1, u.2)).1 = _
    rw [← component_inSlot u.1 u.2, hl.component_eq_slotTop hs, slotTop_inSlot, hup]
    refine (w.componentAt_eq_iff _ _).2 ?_
    have := sameCycle_visitTop_edgeAt ht (Nat.zero_le w.length) p
    rw [visitTop, MelvinMorton.visitPos_edgeAt, topOf_zero] at this
    exact this
  -- the components numbered by the labels
  have hlabel : ∀ p q, axisComponent ht p = axisComponent ht q ↔ c p = c q := fun p q => by
    rw [axisComponent_eq_iff]
    refine ⟨fun hpq => ?_, fun hpq => (hcycle p).symm.trans (hpq ▸ hcycle q)⟩
    obtain ⟨i, -, rfl⟩ := hpq.exists_pow_eq'
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact (ih (Equiv.Perm.sameCycle_pow_right.2 (.refl _ _))).trans (congrFun hc _).symm
  let g : Fin k ≃ w.closureDiagram.Component :=
    Equiv.ofBijective (fun i => axisComponent ht (rep i))
      ⟨fun i j hij => by simpa [hrep] using (hlabel _ _).1 hij, fun y => by
        obtain ⟨p, hp⟩ := w.componentAt_surjective (e y)
        exact ⟨c p, ((hlabel _ _).2 (hrep _)).trans (e.injective ((haxis p).trans hp))⟩⟩
  have hgc : axisComponent ht = g ∘ c := funext fun p => ((hlabel _ _).2 (hrep _)).symm
  set t : Fin k ≃ Fin w.closedLink.numComponents := g.trans e
  have hdiag : ∀ i, L.framingNumber (t i) = φ (rep i) := fun i => by
    rw [show t i = w.componentAt (rep i) from haxis (rep i), hφ]
  have hform : ∀ X : Fin k → ℤ, 2 * linkForm w c X =
      ∑ i, ∑ j, w.closureDiagram.doubledLinkingMatrix (g i) (g j) * (X i * X j) := fun X => by
    have := two_mul_linkForm ht (X ∘ g.symm)
    rw [hgc, linkForm_equiv_comp, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] at this
    rw [this, ← g.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [← g.sum_comp]
    simp
  have hself : ∀ i, w.closureDiagram.selfWrithe (g i) = linkForm w c (Pi.single i 1) :=
      fun i => by
    have := hform (Pi.single i 1)
    simp [Pi.single_apply, w.closureDiagram.doubledLinkingMatrix_self] at this
    omega
  have hB : ∀ i, B.framingNumber (t i) = linkForm w c (Pi.single i 1) := fun i => by
    have := (w.closureDiagram.doubledLinkingMatrix_self (g i)).symm.trans
      (hs.doubledLinkingMatrix_eq hg e he (g i) (g i))
    rw [hself] at this
    exact ((mul_left_cancel₀ two_ne_zero this).trans (dif_pos rfl)).symm
  have hmat : ∀ i j, L.linkingMatrix (t i) (t j) * 2 =
      w.closureDiagram.doubledLinkingMatrix (g i) (g j) +
        if i = j then 2 * (φ (rep i) - linkForm w c (Pi.single i 1)) else 0 := fun i j => by
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl, w.closureDiagram.doubledLinkingMatrix_self, hself,
        SpatialFramedLink.linkingMatrix, dif_pos rfl, hdiag]
      ring
    · rw [if_neg hij, hs.doubledLinkingMatrix_eq hg e he, add_zero, mul_comm]
      refine congrArg (2 * ·) ?_
      exact (dif_neg (t.injective.ne hij)).trans (dif_neg (t.injective.ne hij)).symm
  set κ : D.Component ≃ Fin k := κD.trans t.symm
  have hκ : ∀ i, κD (κ.symm i) = t i := fun i => by simp [κ]
  refine ⟨M, L, D, κ, hMc, hM, hD, fun X => ?_, fun d => ?_⟩
  · rw [mul_add, hform, mul_sum, ← sum_add_distrib, ← κ.symm.sum_comp]
    refine sum_congr rfl fun i _ => ?_
    rw [← κ.symm.sum_comp]
    simp only [hlkD, hκ, Equiv.apply_symm_apply, mul_comm (2 : ℤ) (L.linkingMatrix _ _), hmat,
      add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, mem_univ, if_true]
    ring
  · have hsD : ∀ x, D.selfWrithe x = φ (rep (κ x)) := fun x => by
      have := (D.doubledLinkingMatrix_self x).symm.trans (hlkD x x)
      rw [SpatialFramedLink.linkingMatrix, dif_pos rfl,
        show κD x = t (κ x) by simp [κ], hdiag] at this
      exact mul_left_cancel₀ two_ne_zero this
    have eD : D.coloredBracket (fun x => ((d ∘ κ) x : ℤ) - 1) = threadValue
        (isUnit_T (R := ℤ) 1).unit L.toFramedLink
        (fun j : Fin L.numComponents =>
          Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((d (t.symm j) : ℤ) - 1)) :=
      (evalAt_variable _).symm.trans (hD' fun j => (d (t.symm j) : ℤ) - 1)
    have eE : w.closureDiagram.coloredBracket (fun y => ((d ∘ g.symm) y : ℤ) - 1) = threadValue
        (isUnit_T (R := ℤ) 1).unit B.toFramedLink
        (fun j : Fin L.numComponents =>
          Polynomial.Chebyshev.S ℤ[T;T⁻¹] ((d (t.symm j) : ℤ) - 1)) := by
      refine ((evalAt_variable _).symm.trans (congrArg (evalAt _)
        (congrArg w.closureDiagram.coloredBracket (funext fun y => ?_)))).trans
          (hs.evalAt_coloredBracket_eq _ hg e he fun j => (d (t.symm j) : ℤ) - 1)
      simp [t]
    have hE := framedColoredJones_eq_braidValue ht hn hasc (d ∘ g.symm)
    rw [hgc, braidValue_equiv_comp, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] at hE
    change w.closureDiagram.framedColoredJones _ =
      braidValue (isUnit_T (R := ℤ) 1).unit w c d at hE
    rw [← hE, LinkDiagram.framedColoredJones, LinkDiagram.framedColoredJones, eD, eE,
      threadValue_colour_of_framing w.closedLink B.isFraming hv
        (fun j => (d (t.symm j) : ℤ) - 1)]
    have hT : ∀ (f : Fin k → ℤ) (s : Finset (Fin k)),
        (T (∑ x ∈ s, f x) : ℤ[T;T⁻¹]) = ∏ x ∈ s, T (f x) := fun f s => by
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [sum_cons, prod_cons, T_add, ih]
    simp only [← mul_assoc]
    refine congrArg (· * _) ?_
    rw [hT, map_prod, map_prod, ← κ.symm.prod_comp, ← g.prod_comp, ← t.prod_comp,
      ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [show (⟨w.closedLink, v, hv⟩ : SpatialFramedLink).framingNumber (t i) -
        (⟨w.closedLink, B.framing, B.isFraming⟩ : SpatialFramedLink).framingNumber (t i) =
          φ (rep i) - linkForm w c (Pi.single i 1) from congrArg₂ (· - ·) (hdiag i) (hB i)]
    simp only [Function.comp_apply, Equiv.symm_apply_apply, Equiv.apply_symm_apply, hsD,
      hself, mul_zpow, ← zpow_mul, Units.val_mul, T_unit_zpow]
    set s := linkForm w c (Pi.single i 1)
    rw [show (((-1 : ℤ[T;T⁻¹]ˣ) ^ (((d i : ℤ) - 1) * (φ (rep i) - s)) : ℤ[T;T⁻¹]ˣ) :
          ℤ[T;T⁻¹]) = C ((((((d i : ℤ) - 1) * (φ (rep i) - s))).negOnePow : ℤ)) by
      rw [Int.negOnePow_def]
      have h2 : Units.map ((C : ℤ →+* ℤ[T;T⁻¹]) : ℤ →* ℤ[T;T⁻¹]) (-1) = -1 :=
        Units.ext (by simp)
      rw [← h2, ← map_zpow, Units.coe_map]
      rfl, ← mul_assoc, ← map_mul, ← Units.val_mul, ← Int.negOnePow_add, mul_comm (T _)]
    congr 2
    · congr 1
      rw [Int.negOnePow_eq_iff]
      exact ⟨((d i : ℤ) - 1) * (φ (rep i) - s), by ring⟩
    · ring

end Canon.BraidWord

end
