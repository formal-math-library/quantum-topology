import Canon.Other.Proofs.Lemmas.Manifold.PuncturedSurface.WindingClasses
import Canon.Other.Proofs.Lemmas.Skein.QuarterTwist.Grading

/-!
# The number of winding classes of a punctured closed surface

For maps that are one outside a compact set the winding class of a link is a combination of `2g`
functions, so leading-term data graded by these classes attain at most `2 ^ (2g)` of them.
-/

noncomputable section

open Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData StandardFaces

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {F : Type*} [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  {o : ManifoldOrientation I F} {G : BandData F} {κ : Type*}

/-- The signs `(-1) ^ z` determine `z` modulo two. -/
private lemma neg_one_pow_val_injective :
    Function.Injective fun z : ZMod 2 => (-1 : ℤˣ) ^ z.val := by
  decide

omit [T2Space F] in
/-- **The count of winding classes.** Data on a punctured closed surface of genus `g` whose basis
consists of chord diagrams attain at most `2 ^ (2g)` winding classes. -/
theorem IsBandGraph.exists_finset_windingClass (hG : IsBandGraph o G) {g p : ℕ}
    (hF : IsPuncturedClosedSurface g p F)
    {W : (Fin G.numEdges → ZMod 2) →+ (CompactCircleMap I F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (I.prod 𝓘(ℝ)) (F × openUnitInterval), L.support = G.supportSet I Λ l →
        L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    {S : Shape (Fin G.numEdges ⊕ κ)}
    (hS : ∀ s : S.L, ∃ l, IsState G.sideDisc l ∧ ∀ e,
      (ends l).countP (fun u => side u = (e, false)) = (s : Fin G.numEdges ⊕ κ → ℕ) (.inl e)) :
    ∃ P : Finset W.range, (∀ s : S.L, windingClass W κ s ∈ P) ∧ P.card ≤ 2 ^ (2 * g) := by
  classical
  obtain ⟨v, hv⟩ := hF.exists_loopSign_eq_sum
  -- the vectors spanned by the functions of the closed surface
  let φ : (Fin (2 * g) → ZMod 2) → CompactCircleMap I F → ZMod 2 :=
    fun n q => ∑ i, n i * v i q.1
  have := Fintype.ofFinite W.range
  refine ⟨Finset.univ.filter fun x : W.range =>
    (x : CompactCircleMap I F → ZMod 2) ∈ Set.range φ, fun s => ?_, ?_⟩
  · obtain ⟨l, hl, hcount⟩ := hS s
    have hΛ := hG.isAdmissible_rankLayout hl
    obtain ⟨L, hL⟩ := exists_link (I := I) hG hl hΛ
    choose n hn using fun i => hv (fun t => (L.curve i t).1)
      (continuous_fst.comp (L.contMDiff_curve i).continuous)
      fun t => congrArg Prod.fst (L.periodic_curve i t)
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ∑ i, n i, funext fun q => ?_⟩
    refine neg_one_pow_val_injective ?_
    show (-1 : ℤˣ) ^ (φ (∑ i, n i) q).val =
      (-1) ^ (W (bandParity G κ s) q).val
    have hcast : bandParity G κ s =
        fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2) :=
      funext fun e => (congrArg (Nat.cast : ℕ → ZMod 2) (hcount e)).symm
    rw [hcast, ← hW q l hl _ hΛ L hL]
    have hpow : ∀ a b : ZMod 2, (-1 : ℤˣ) ^ (a + b).val = (-1) ^ a.val * (-1) ^ b.val := by decide
    have hterm : ∀ i, loopSign (fun t => q.1 (L.curve i t).1) = (-1) ^ (φ (n i) q).val := fun i =>
      hn i q.1 (Topology.IsInducing.subtypeVal.continuous_iff.2 q.2.1.continuous) q.2.2
    have hφ : φ (∑ i, n i) q = ∑ i, φ (n i) q := by
      simp only [φ, Finset.sum_apply, Finset.sum_mul]
      exact Finset.sum_comm
    rw [hφ, FramedLink.windingSign]
    simp only [hterm]
    induction (Finset.univ : Finset (Fin L.numComponents)) using Finset.induction_on with
    | empty => rfl
    | insert a t ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, hpow, ih]
  · refine (Finset.card_le_card_of_surjOn (s := Finset.univ) (fun n =>
      if h : ∃ x : W.range, (x : CompactCircleMap I F → ZMod 2) = φ n then h.choose else 0)
          ?_).trans
      (by simp)
    intro x hx
    obtain ⟨n, hn⟩ := (Finset.mem_filter.1 hx).2
    have h : ∃ y : W.range, (y : CompactCircleMap I F → ZMod 2) = φ n := ⟨x, hn.symm⟩
    exact ⟨n, Finset.mem_univ _, (dif_pos h).trans (Subtype.ext (h.choose_spec.trans hn))⟩

end Canon.Skein.BandModel

end
