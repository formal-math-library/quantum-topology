import Canon.Other.Proofs.Lemmas.HopfAlgebra.CyclicThree
import Canon.Other.Proofs.Lemmas.Knot.BottomTangleExamples
import Canon.Other.Proofs.Lemmas.QuantumInvariant.BeadCalculus

/-!
# The universal invariant of the simplest bottom tangles

The empty bottom tangle and the single arch have universal invariant `1`; with a positive curl the
arch gets the inverse of the ribbon element in the model of the cyclic group of order three, where
we also compute the clasp under any pair of functionals.
-/

noncomputable section

open scoped TensorProduct

namespace Canon

open SlicedTangle SlicedTangle.StrandTrace BeadCalculus

variable {k H : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] {R : H ⊗[k] H} {v : H}

lemma universalInvariant_of_slices_nil (hv : IsRibbonElement R v) (T : BottomTangleDiagram 0)
    (hT : T.diagram.slices = []) :
    universalInvariant hv T = PiTensorProduct.tprod k fun _ => 1 := by
  rcases T with ⟨⟨_ | ⟨x, w⟩, p⟩, h1, h2⟩
  · simp only [universalInvariant, wordTensor, decorate, BeadCalculus.addWord]
    rw [recount_tprod]
    refine (congrArg _ (PiTensorProduct.map_tprod _ _)).trans ?_
    exact (PiTensorProduct.reindex_tprod _ _).trans (congrArg _ (funext fun i => i.elim0))
  · simp at hT

lemma universalInvariant_of_slices_arch (hv : IsRibbonElement R v) (T : BottomTangleDiagram 1)
    (hT : T.diagram.slices = [⟨[], .cap ((), false), []⟩]) :
    universalInvariant hv T = PiTensorProduct.tprod k fun _ => 1 := by
  obtain ⟨⟨w, p⟩, h1, h2⟩ := T
  dsimp only at hT
  subst hT
  have h : wordTensor hv (⟨[⟨[], .cap ((), false), []⟩], p⟩ :
      SlicedTangle Unit (NoCoupon Unit) _ _) = PiTensorProduct.tprod k fun _ => 1 := by
    refine (addWord_tprod hv (ι := H × H) (fun o => (exists_sum_tmul (crossingElement hv o)).choose)
      (fun _ => Prod.fst) (fun _ => Prod.snd)
      (fun o => (exists_sum_tmul (crossingElement hv o)).choose_spec) _ _ _ _).trans ?_
    simp only [wordSum, labelSum]
    refine congrArg _ (funext fun j => ?_)
    simp [capWords, StrandTrace.initial, StrandTrace.numPieces, middle, absorb,
      capBead]
    change Function.update _ _ _ (Fin.cast _ (Fin.cast _ j)) = 1
    simp [Function.update_apply]
  simp only [universalInvariant]
  rw [h]
  refine (congrArg _ (PiTensorProduct.map_tprod _ _)).trans ?_
  refine (PiTensorProduct.reindex_tprod _ _).trans (congrArg _ (funext fun j => ?_))
  simp [readFrom_zero]

open CyclicThree in
lemma universalInvariant_curl_cyclicThree (hv : IsRibbonElement rMatrix ribbon)
    (T : BottomTangleDiagram 1)
    (hT : T.diagram.slices = [⟨[((), false), ((), true)], .cup ((), true), []⟩,
      ⟨[((), false)], .crossing ((), true) ((), true) true, [((), false)]⟩,
      ⟨[((), false), ((), true)], .cap ((), true), []⟩, ⟨[], .cap ((), false), []⟩]) :
    universalInvariant hv T =
      PiTensorProduct.tprod (ZMod 7) fun _ => ∑ a, (2 ^ (a * a).val : ZMod 7) • idem a := by
  obtain ⟨⟨w, p⟩, h1, h2⟩ := T
  dsimp only at hT
  subst hT
  have hR : ∀ o, crossingElement hv o = ∑ a ∈ (Finset.univ : Finset (ZMod 3)),
      (if o then point a else point (-a)) ⊗ₜ[ZMod 7] idem a := fun o => by
    cases o
    · simp [crossingElement, inv_rMatrix]
    · simp [crossingElement, rMatrix]
  have hw : wordTensor hv (⟨_, p⟩ : SlicedTangle Unit (NoCoupon Unit) _ _) =
      ∑ a : ZMod 3, PiTensorProduct.tprod (ZMod 7) fun _ =>
        TensorAlgebra.ι (ZMod 7) (HopfAlgebra.antipode (ZMod 7) (point a)) *
          TensorAlgebra.ι (ZMod 7) (1 : CyclicThree) *
              TensorAlgebra.ι (ZMod 7) (HopfAlgebra.antipode (ZMod 7) (idem a)) := by
    refine (addWord_tprod hv (fun _ => (Finset.univ : Finset (ZMod 3)))
      (fun o a => if o then point a else point (-a)) (fun _ a => idem a) hR _ _ _ _).trans ?_
    simp only [wordSum, labelSum]
    refine Finset.sum_congr rfl fun e _ => congrArg _ (funext fun j => ?_)
    obtain rfl : j = ⟨0, Nat.one_pos⟩ := Fin.ext (Nat.lt_one_iff.mp j.2)
    simp (config := { decide := true }) [capWords, legWords, StrandTrace.addCap,
      StrandTrace.addCrossing, StrandTrace.addCup,
      StrandTrace.initial, StrandTrace.numPieces, StrandTrace.top, middle, beside, absorb,
      Fin.snoc, Function.update, capBead, cupBead, legBead, balancedElement_eq]
    intro h
    exact absurd (Fin.ext rfl) h
  simp only [universalInvariant]
  rw [hw]
  refine (congrArg _ (map_sum _ _ _)).trans ?_
  refine (map_sum _ _ _).trans ?_
  refine (Finset.sum_congr rfl fun e _ => (congrArg _ (PiTensorProduct.map_tprod _ _)).trans
    (PiTensorProduct.reindex_tprod _ _)).trans ?_
  refine (tprod_sum_one (ZMod 7) Finset.univ fun e => readFrom (k := ZMod 7) 0
    (TensorAlgebra.ι (ZMod 7) (HopfAlgebra.antipode (ZMod 7) (point e)) *
      TensorAlgebra.ι (ZMod 7) (1 : CyclicThree) * TensorAlgebra.ι (ZMod 7) (HopfAlgebra.antipode
          (ZMod 7) (idem e)))).trans ?_
  refine congrArg _ (funext fun _ => ?_)
  simp [readFrom_zero, antipode_idem, antipode_point, point_mul_idem,
    sum_three, arith]
  match_scalars <;> decide

/-- A product of functionals on a sum of pure tensors of words. -/
lemma lift_sum {k H ι : Type*} [CommRing k] [Ring H] [Algebra k H] [Fintype ι] {n m : ℕ}
    (e : Fin m ≃ Fin n) (φ : Fin n → H →ₗ[k] k) (f : ι → Fin m → TensorAlgebra k H) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap φ)
      (PiTensorProduct.reindex k (fun _ => H) e (PiTensorProduct.map (fun _ => readFrom 0)
        (∑ a, PiTensorProduct.tprod k (f a)))) = ∑ a, ∏ i, φ i (readFrom 0 (f a (e.symm i))) := by
  simp [map_sum]

/-- A product of functionals on a double sum of pure tensors of words. -/
lemma lift_sum₂ {k H ι : Type*} [CommRing k] [Ring H] [Algebra k H] [Fintype ι] {n m : ℕ}
    (e : Fin m ≃ Fin n) (φ : Fin n → H →ₗ[k] k) (f : ι → ι → Fin m → TensorAlgebra k H) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra k (Fin n) k).compLinearMap φ)
      (PiTensorProduct.reindex k (fun _ => H) e (PiTensorProduct.map (fun _ => readFrom 0)
        (∑ a, ∑ b, PiTensorProduct.tprod k (f a b)))) =
      ∑ a, ∑ b, ∏ i, φ i (readFrom 0 (f a b (e.symm i))) := by
  simp [map_sum]

open CyclicThree BottomTangleExamples in
lemma universalInvariant_clasp_cyclicThree (hv : IsRibbonElement rMatrix ribbon)
    (φ ψ : CyclicThree →ₗ[ZMod 7] ZMod 7) (h1 : _) (h2 : _) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (ZMod 7) (Fin 2) (ZMod 7)).compLinearMap
      ![φ, ψ]) (universalInvariant hv (⟨clasp, h1, h2⟩ : BottomTangleDiagram 2)) =
      ∑ a, ∑ b, φ (point (-b) * idem (-a)) * ψ (point a * idem b) := by
  have hR : ∀ o, crossingElement hv o = ∑ a ∈ (Finset.univ : Finset (ZMod 3)),
      (if o then point a else point (-a)) ⊗ₜ[ZMod 7] idem a := fun o => by
    cases o
    · simp [crossingElement, inv_rMatrix]
    · simp [crossingElement, rMatrix]
  have hw : wordTensor hv clasp = wordSum hv (fun _ => (Finset.univ : Finset (ZMod 3)))
      (fun o a => if o then point a else point (-a)) (fun _ a => idem a) clasp.slices clasp.isPath
        (StrandTrace.initial _) fun _ => 1 :=
    addWord_tprod hv _ _ _ hR _ _ _ _
  simp only [universalInvariant, hw]
  simp only [clasp, wordSum, labelSum]
  refine (lift_sum₂ _ _ _).trans ?_
  refine Eq.trans (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      (Fin.prod_univ_two _).trans
    (show _ = φ (readFrom 0 (1 *
        (1 * (TensorAlgebra.ι (ZMod 7) (HopfAlgebra.antipode (ZMod 7) (point b)) *
        (TensorAlgebra.ι (ZMod 7) (HopfAlgebra.antipode (ZMod 7) (idem a)) * 1))))) *
      ψ (readFrom 0 ((1 * TensorAlgebra.ι (ZMod 7) (point a) *
          TensorAlgebra.ι (ZMod 7) (idem b)) * (1 * 1))) from rfl)) ?_
  simp [readFrom_zero, antipode_point, antipode_idem]

end Canon

end
