import Canon.Other.Proofs.Lemmas.Skein.BraceletTheta.NormalColourLead
import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.UnionProduct

/-!
# The diagrams of the bangles

For any natural numbers on the curves of a lamination the ordered product of the powers of the
curves is a power of `v` times the link with simultaneous ends of one simple multicurve, made of
parallel copies. The colouring of this multicurve in a triangulation is the combination, by these
numbers, of the colourings of the curves.

## Main results

* `Canon.MarkedSurface.IntegerLamination.exists_prod_eq_smul_flatLink`
* `Canon.MarkedSurface.IntegerLamination.exists_hasNormalColour_prod`
-/

noncomputable section

open Set Polynomial

namespace Canon.MarkedSurface

open CurveDiagram

variable {S : MarkedSurface}

namespace IntegerLamination

variable (μ : IntegerLamination S) (u : Fin μ.numCurves → ℕ)

/-- **Bangles as multicurves.** The ordered product of any powers of the curves of a lamination is
a power of `v` times the link with simultaneous ends of one simple multicurve of copies. -/
theorem exists_prod_eq_smul_flatLink (hS : S.BoundaryMarked) :
    ∃ (D : CurveDiagram S) (hD : D.IsIrreducible) (ρ : Fin D.numCurves → Fin μ.numCurves),
      (∀ k, (D.single k).IsIsotopic (μ.single (ρ k))) ∧
      (∀ i, (Finset.univ.filter fun k => ρ k = i).card = u i) ∧
      ∀ (R : Type*) [CommRing R] (v : Rˣ), ∃ z : ℤ,
        (List.ofFn fun i => MullerAlgebra.mk R v (μ.componentLink i) ^ u i).prod =
          ((v ^ z : Rˣ) : R) • MullerAlgebra.mk R v hD.1.flatLink := by
  classical
  -- one copy more of each curve, of which `u i` are taken, curve after curve
  obtain ⟨G, ρ, hG⟩ := exists_isCopies
    { μ with weight := fun i => u i + 1, weight_pos := fun i => Nat.succ_pos _ }
  change Fin G.numCurves → Fin μ.numCurves at ρ
  let part : Fin μ.numCurves → List (Fin G.numCurves) := fun i =>
    (Finset.univ.filter fun k => ρ k = i).toList.take (u i)
  have hlen : ∀ i, (part i).length = u i := fun i => by
    simp only [part, List.length_take, Finset.length_toList]
    exact min_eq_left ((Nat.le_succ _).trans_eq (hG.card_fiber i).symm)
  have hmem : ∀ i, ∀ k ∈ part i, ρ k = i := fun i k hk =>
    (Finset.mem_filter.1 (Finset.mem_toList.1 (List.mem_of_mem_take hk))).2
  set l := (List.finRange μ.numCurves).flatMap part
  have hnd : l.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => (Finset.nodup_toList _).sublist (List.take_sublist _ _),
      (List.nodup_finRange _).imp fun {i j} hij k hi hj =>
        hij ((hmem i k hi).symm.trans (hmem j k hj))⟩
  have hD : (G.select l.get hnd.injective_get).IsCrossingless := hG.isCrossingless.select _
  have hsingle : ∀ k, ((G.select l.get hnd.injective_get).single k).IsIsotopic
      (μ.single (ρ (l.get k))) := fun k =>
    Relation.EqvGen.trans _ _ _ (CurveDiagram.IsIsotopic.of_image_eq rfl)
      (hG.single_isIsotopic (l.get k))
  refine ⟨_, IsIrreducible.of_single_isIsotopic
    (fun {_ _} hB _ h _ => exists_disc_of_isIsotopic hB h) μ.isIrreducible hD
    fun k => ⟨_, hsingle k⟩, fun k => ρ (l.get k), hsingle, fun i => ?_, fun R _ v => ?_⟩
  · rw [← hlen i]
    have hfil : l.filter (fun k => ρ k = i) = part i := by
      have : ∀ s : List (Fin μ.numCurves), s.Nodup → (s.flatMap part).filter (fun k => ρ k = i) =
          if i ∈ s then part i else [] := by
        intro s hs
        induction s with
        | nil => simp
        | cons j s ih =>
          rw [List.flatMap_cons, List.filter_append, ih (List.nodup_cons.1 hs).2]
          rcases eq_or_ne j i with rfl | hne
          · rw [List.filter_eq_self.2 fun k hk => by simpa using hmem j k hk,
              if_neg (List.nodup_cons.1 hs).1]
            simp
          · rw [List.filter_eq_nil_iff.2 fun k hk => by simpa [hmem j k hk] using hne]
            simp [Ne.symm hne]
      simpa using this _ (List.nodup_finRange _)
    rw [← hfil, ← List.toFinset_card_of_nodup (hnd.filter _)]
    refine Finset.card_bij (fun k _ => l.get k) (fun k hk => ?_)
      (fun a _ b _ h => hnd.injective_get h)
      fun k hk => ?_
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      exact ⟨List.get_mem l k, (Finset.mem_filter.1 hk).2⟩
    · simp only [List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hk
      obtain ⟨a, rfl⟩ := List.get_of_mem hk.1
      exact ⟨a, Finset.mem_filter.2 ⟨Finset.mem_univ _, hk.2⟩, rfl⟩
  · let x : Fin G.numCurves → MullerAlgebra S R v := fun k =>
      MullerAlgebra.mk R v (μ.componentLink (ρ k))
    have hx : ∀ k, x k = MullerAlgebra.mk R v (hG.isCrossingless.single k).flatLink := fun k =>
      MullerAlgebra.mk_eq_of_isHomotopic (.trans _ _ _ (Link.IsHomotopic.of_eq rfl rfl)
        ((μ.isIrreducible.1.single (ρ k)).flatLink_isHomotopic_of_isIsotopic
          (Relation.EqvGen.symm _ _ (hG.single_isIsotopic k)) (hG.isCrossingless.single k)))
    obtain ⟨z, hz⟩ := hG.isCrossingless.exists_mk_select_eq_smul_prod hS R v l.get
      hnd.injective_get
    refine ⟨-z, Eq.trans ?_ ?_ (b := (List.ofFn fun m => x (l.get m)).prod)⟩
    swap
    · simp only [hx]
      rw [hz, smul_smul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero, Units.val_one,
        one_smul]
    have hp : ∀ i, ((part i).map x).prod = MullerAlgebra.mk R v (μ.componentLink i) ^ u i :=
      fun i => by
        rw [List.prod_eq_pow_card _ _ fun y hy => ?_, List.length_map, hlen]
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hy
        simp [x, hmem i k hk]
    rw [show (List.ofFn fun m => x (l.get m)) = l.map x by
        rw [← Function.comp_def, ← List.map_ofFn, List.ofFn_get],
      show l = (List.finRange μ.numCurves).flatMap part from rfl, List.flatMap_def,
      List.map_flatten, List.prod_flatten, List.map_map, List.map_map,
      List.ofFn_eq_map]
    exact congrArg List.prod (List.map_congr_left fun i _ => (hp i).symm)

/-- **The colouring of a bangle.** With colourings of the curves given, any powers of the curves
multiply to a power of `v` times the link of a diagram of copies whose colouring is the combination
of theirs. -/
theorem exists_hasNormalColour_prod (hS : S.BoundaryMarked) {B : ShiftBoxes S}
    {T : IdealTriangulation S} {cs : Fin μ.numCurves → Fin T.numFaces × Fin 3 → ℕ}
    (hcs : ∀ i, B.HasNormalColour T (μ.single i) (cs i)) :
    ∃ (D : CurveDiagram S) (hD : D.IsIrreducible),
      B.HasNormalColour T D (∑ i, u i • cs i) ∧
      (∃ ρ : Fin D.numCurves → Fin μ.numCurves,
        (∀ k, (D.single k).IsIsotopic (μ.single (ρ k))) ∧
        ∀ i, (Finset.univ.filter fun k => ρ k = i).card = u i) ∧
      ∀ (R : Type*) [CommRing R] (v : Rˣ), ∃ z : ℤ,
        (List.ofFn fun i => MullerAlgebra.mk R v (μ.componentLink i) ^ u i).prod =
          ((v ^ z : Rˣ) : R) • MullerAlgebra.mk R v hD.1.flatLink := by
  classical
  obtain ⟨D, hD, ρ, hρ, hcard, hprod⟩ := μ.exists_prod_eq_smul_flatLink u hS
  obtain ⟨c, hc⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hD
  have hk : ∀ k, B.HasNormalColour T (D.single k) (cs (ρ k)) := fun k => by
    have hirr : (D.single k).IsIrreducible := .of_single_isIsotopic
      (fun {_ _} hB _ h _ => exists_disc_of_isIsotopic hB h) μ.isIrreducible (hD.1.single k)
      fun a => ⟨ρ k, hρ k⟩
    obtain ⟨c', hc'⟩ := ShiftBoxes.exists_hasNormalColour (B := B) (T := T) hirr
    rwa [hc'.eq_of_isIsotopic (hcs _) (hρ k)] at hc'
  refine ⟨D, hD, ?_, ⟨ρ, hρ, hcard⟩, hprod⟩
  rwa [hc.eq_sum hS hk, ← Finset.sum_fiberwise Finset.univ ρ (fun k => cs (ρ k)),
    Finset.sum_congr rfl fun i _ => (Finset.sum_congr rfl fun k hk' => by
      rw [(Finset.mem_filter.1 hk').2]).trans ((Finset.sum_const (cs i)).trans (by rw [hcard i]))]
    at hc

/-- The quantum bangle is a power of `v` times the ordered product of the powers of the curves. -/
theorem quantumBangle_eq_smul_prod (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ z : ℤ, μ.quantumBangle R v = ((v ^ z : Rˣ) : R) •
      (List.ofFn fun i => MullerAlgebra.mk R v (μ.componentLink i) ^ μ.weight i).prod := by
  refine ⟨-∑ i, ∑ j ∈ Finset.Ioi i, (μ.weight i * μ.weight j : ℤ) * μ.pairTwist i j, ?_⟩
  simp only [quantumBangle, quantumProduct, Bool.cond_self, map_pow, aeval_X]

end IntegerLamination

end Canon.MarkedSurface

end
