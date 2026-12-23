/-
The classes on the double of a page and their change under the monodromy.
-/
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.BoundarySides
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SlotDegree
import Canon.ReshetikhinTuraev.ExtendedTQFT.Proofs.BookValue.SlotTurning

/-!
# The classes on the double of a page

Let the closed-up surface of a composite between empty ends be the double of the page of an open
book: the second surface is the page, and the first one is folded onto it.  The directions from the
slots give maps to the circle, dual to maps over the bounding 3-manifold.  When the monodromy of a
framed pure braid is put between the two sheets, the classes change by the linking matrix of the
closure.

## Main definitions

* `FurtherProofs.BookValue.strandMatrix w κ`: the linking matrix, indexed by the strands.

## Main results

* `FurtherProofs.BookValue.exists_page_classes`.
-/

open Set Function Manifold AlgebraicTopology BordismB BordismB.CSig
open scoped Manifold ContDiff Topology
open BordismPresentation.Signature BordismPresentation.SignatureLayer
open BordismPresentation.Model (unitDir continuousOn_unitDir)
open DefectTQFT.SurgeryHQFT.OpenBook ReshetikhinTuraev ReshetikhinTuraev.BookValue

noncomputable section

namespace FurtherProofs.BookValue

variable {n : ℕ}

/-- Strands cross each other symmetrically. -/
theorem crossing_comm (w : List (Fin (n - 1) × Bool)) (a b : Fin n) :
    crossing w a b = crossing w b a := by
  have h : ∀ (w : List (Fin (n - 1) × Bool)) (p : Equiv.Perm (Fin n)),
      crossingAux w p a b = crossingAux w p b a := fun w => by
    induction w with
    | nil => exact fun _ => rfl
    | cons l w ih =>
      intro p
      rw [crossingAux, crossingAux, ih]
      congr 1
      exact if_congr (by tauto) rfl rfl
  exact h w 1

/-- The linking matrix of the closure of a framed pure braid, indexed by its strands. -/
def strandMatrix (w : List (Fin (n - 1) × Bool)) (κ : Fin n → ℤ) : Matrix (Fin n) (Fin n) ℤ :=
  fun k j => if k = j then κ k else crossing w k j / 2

/-- **The turning of the monodromy about a slot**, on the coordinate of the direction. -/
theorem exists_slotAngle_turning {w : List (Fin (n - 1) × Bool)} (hw : Braid.strandPerm w = 1)
    (κ : Fin n → ℤ) (k : Fin n) :
    ∃ ℓ : C({p : ℂ // p ≠ k.val}, ℝ),
      (∀ p : {p : ℂ // p ≠ k.val}, slotAngle (monodromy w (holeTurn κ 1 p.1) - k.val) =
        slotAngle (p.1 - k.val) + (ℓ p : UnitAddCircle)) ∧
      (∀ p, n + 9 ≤ ‖p.1 + 9‖ → ℓ p = 0) ∧
      ∀ (j : Fin n) (p : {p : ℂ // p ≠ k.val}), ‖p.1 - j.val‖ ≤ 1 / 15 →
        ℓ p = strandMatrix w κ k j := by
  obtain ⟨ℓ, h₁, h₂, h₃, h₄⟩ := exists_turning hw κ k
  refine ⟨ℓ, fun p => ?_, h₂, fun j p hp => ?_⟩
  · rw [slotAngle, h₁, ← mul_neg, circleCoord_exp_mul, neg_add, AddCircle.coe_neg, neg_neg,
      add_comm]
    rfl
  · rcases eq_or_ne j k with rfl | hj
    · rw [h₃ p hp, strandMatrix, if_pos rfl]
    · obtain ⟨m, hm, h⟩ := h₄ j hj
      rw [h p hp, strandMatrix, if_neg hj.symm, crossing_comm, ← hm,
        Int.mul_ediv_cancel_left _ two_ne_zero]

/-- The direction from a point off a map is continuous. -/
theorem continuous_slotAngle_sub {X : Type*} [TopologicalSpace X] {e : X → ℂ} (he : Continuous e)
    {c : ℂ} (hc : ∀ p, e p ≠ c) : Continuous fun p => slotAngle (e p - c) :=
  (circleCoord.continuous.comp (continuousOn_unitDir.comp_continuous (he.sub continuous_const)
    fun p => sub_ne_zero.2 (hc p))).neg

variable {A A₂ : Obj} {R : Hom A A₂} {P : Hom A₂ A} {S : Hom A A}
  {a₁ : R.bordism.carrier → S.bordism.carrier} {a₂ : P.bordism.carrier → S.bordism.carrier}
  {k₁ : R.bounding.carrier → S.bounding.carrier} {k₂ : P.bounding.carrier → S.bounding.carrier}
  [IsEmpty A.bounding.carrier]

/-- **The classes on the double of a page.** -/
theorem exists_page_classes (hS : R.IsGluing P S a₁ a₂ k₁ k₂) {e : P.bordism.carrier → ℂ}
    (he : Continuous e) (hinj : Injective e) (hpage : ∀ p, e p ∈ page n)
    (hend : ∀ y, e (P.bordism.inEnd y) ∉ pageInterior n) (hA₂ : HasSides A₂)
    (hsm : ∀ k : Fin n, ∃ p₀, ‖e p₀ - k.val‖ ∈ Ioo (1 / 20) (1 / 2) ∧
      MDifferentiableAt (𝓡∂ (1 + 1)) 𝓘(ℝ, ℂ) e p₀ ∧
      P.bordism.orientation.PreservesAt PlanarDomain.planeOrientation e p₀)
    (r : C(R.bordism.carrier, P.bordism.carrier))
    (hr : ∀ y, r (R.bordism.outEnd y) = P.bordism.inEnd y)
    {w : List (Fin (n - 1) × Bool)} (hw : Braid.strandPerm w = 1) (κ : Fin n → ℤ)
    (L : C(P.bordism.carrier, P.bordism.carrier))
    (hL : ∀ p, e (L p) = monodromy w (holeTurn κ 1 (e p))) :
    ∃ q q' a : Fin n → C(S.closed.carrier, UnitAddCircle),
      (∀ k, (∀ p, q k (S.inclBordism (a₁ p)) = slotAngle (e (r p) - k.val)) ∧
        ∀ p, q k (S.inclBordism (a₂ p)) = slotAngle (e p - k.val)) ∧
      (∀ k, (∀ p, q' k (S.inclBordism (a₁ p)) = slotAngle (e (r p) - k.val)) ∧
        ∀ p, q' k (S.inclBordism (a₂ p)) = slotAngle (e (L p) - k.val)) ∧
      (∀ k, circleClass (q' k) = circleClass (q k) +
        ∑ j, ((strandMatrix w κ).map (Int.cast : ℤ → ℝ)) k j • circleClass (a j)) ∧
      (∀ j, circleClass (a j) ∈ LinearMap.range (singularCohomologyB.map ℝ ℝ 1 (boundaryMap S))) ∧
      ∀ {σ : singularChain S.closed.carrier 2}, IsFundamentalCycle S.closed.orientation σ →
        singularChainBoundary S.closed.carrier 2 σ = 0 →
        ∀ {B : LinearMap.BilinForm ℝ (singularCohomologyB ℝ S.closed.carrier ℝ 1)},
          (∀ φ ψ : singularCocyclesB ℝ S.closed.carrier ℝ 1,
            B (Submodule.Quotient.mk φ) (Submodule.Quotient.mk ψ) =
              Finsupp.linearCombination ℤ (cochainCup (LinearMap.mul ℝ ℝ) 1 1 φ.1 ψ.1) σ) →
          ∀ j k, B (circleClass (a j)) (circleClass (q k)) = if j = k then 1 else 0 := by
  obtain ⟨slot, χ, haxis, hslot, hχ, hχs⟩ := hA₂.exists_labels
    (c := fun y => e (P.bordism.inEnd y)) (he.comp P.bordism.inEnd.continuous) (fun y => hpage _)
    hend
  have hc : ∀ p (k : Fin n), 1 / 20 ≤ ‖e p - k.val‖ := fun p => (hpage p).2
  have hne : ∀ p (k : Fin n), e p ≠ k.val := fun p => ne_slot_of_mem_page (hpage p)
  have hangle : ∀ k : Fin n, Continuous fun p => slotAngle (e p - k.val) := fun k =>
    continuous_slotAngle_sub he fun p => hne p k
  have hq := fun k : Fin n => exists_closedComposite hS (vR := fun p => slotAngle (e (r p) - k.val))
    (vP := fun p => slotAngle (e p - k.val)) ((hangle k).comp r.continuous) (hangle k)
    fun y => by rw [hr]
  choose q hqR hqP using hq
  choose ℓ hℓ hℓ0 hℓs using exists_slotAngle_turning hw κ
  -- the real functions over the middle
  have hmid : ∀ k y, ℓ k ⟨e (P.bordism.inEnd y), hne _ k⟩ =
      ∑ j, strandMatrix w κ k j * (1 - 2 * χ j (A₂.bounding.outEnd y)) := fun k y => by
    rcases hy : slot y with _ | j
    · rw [hℓ0 k _ (haxis y hy).ge, Finset.sum_eq_zero fun j _ => by
        rw [hχs, hy, if_neg (Option.some_ne_none j).symm]
        ring]
    · rw [hℓs k j _ ((hslot y j hy).le.trans (by norm_num)), Finset.sum_eq_single j
        (fun i _ hi => by
          rw [hχs, hy, if_neg fun h => hi (Option.some_injective _ h).symm]
          norm_num) fun h => absurd (Finset.mem_univ j) h, hχs, hy, if_pos rfl]
      ring
  have hint : ∀ k y, (ℓ k ⟨e (P.bordism.inEnd y), hne _ k⟩ : UnitAddCircle) = 0 := fun k y => by
    rcases hy : slot y with _ | j
    · rw [hℓ0 k _ (haxis y hy).ge, AddCircle.coe_zero]
    · rw [hℓs k j _ ((hslot y j hy).le.trans (by norm_num)), coe_intCast_unitAddCircle]
  have hLℓ : ∀ k p, slotAngle (e (L p) - k.val) =
      slotAngle (e p - k.val) + (ℓ k ⟨e p, hne p k⟩ : UnitAddCircle) := fun k p => by
    rw [hL]
    exact hℓ k ⟨e p, hne p k⟩
  have hq' := fun k : Fin n => exists_closedComposite hS
    (vR := fun p => slotAngle (e (r p) - k.val)) (vP := fun p => slotAngle (e (L p) - k.val))
    ((hangle k).comp r.continuous) ((hangle k).comp L.continuous) fun y => by
      rw [hr, hLℓ, hint, add_zero]
  choose q' hq'R hq'P using hq'
  choose a u v har ha using fun j => exists_hasLifts hS (χ j) (hχ j)
  have h0 : ∀ j y, χ j (A₂.bounding.outEnd y) = 0 → ‖e (P.bordism.inEnd y) - j.val‖ = 1 / 20 :=
    fun j y h => hslot y j (by
      by_contra hn
      rw [hχs, if_neg hn] at h
      norm_num at h)
  have h1 : ∀ (j : Fin n) y, χ j (A₂.bounding.outEnd y) = 1 / 2 →
      1 / 2 ≤ ‖e (P.bordism.inEnd y) - j.val‖ := fun j y h => by
    rcases hy : slot y with _ | i
    · by_contra hlt
      exact (norm_add_nine_lt_of_near (not_le.1 hlt).le).ne (haxis y hy)
    · have hij : i ≠ j := fun hij => by
        rw [hχs, hy, hij, if_pos rfl] at h
        norm_num at h
      have := norm_sub_slot_ge (hslot y i hy).le (j := j.val) fun h => hij (Fin.ext h.symm)
      linarith
  refine ⟨q, q', a, fun k => ⟨hqR k, hqP k⟩, fun k => ⟨hq'R k, hq'P k⟩, fun k => ?_, har,
    fun {σ} hσ hσ0 {B} hB j k => ?_⟩
  · exact circleClass_eq_add_sum hS ha (fun p => by rw [hq'R, hqR])
      ((ℓ k).comp ⟨fun p => ⟨e p, hne p k⟩, by fun_prop⟩)
      (fun p => by rw [hq'P, hqP, hLℓ]; rfl) (strandMatrix w κ k) (hmid k)
  · split_ifs with hjk
    · subst hjk
      obtain ⟨p₀, hp₀, hd, ho⟩ := hsm j
      exact cupValue_slot hS (hχ j) (ha j) he hinj (hc · j) (h0 j) (h1 j) hp₀ hd ho (hqP j) hσ hσ0
        hB
    · exact cupValue_other_slot hS (hχ j) (ha j) he
        (one_le_norm_natCast_sub fun h => hjk (Fin.ext h.symm)) (hc · j) (hne · k) (h0 j) (h1 j)
        (hqP k) hσ0 hB

end FurtherProofs.BookValue

end
