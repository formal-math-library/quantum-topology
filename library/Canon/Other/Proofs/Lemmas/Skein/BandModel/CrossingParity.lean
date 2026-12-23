import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Skein.BandModel.ConnectedLoop
import Canon.Other.Proofs.Lemmas.Skein.BandModel.CurveCrossing
import Canon.Other.Proofs.Lemmas.Skein.BandModel.DiagramGrading

/-!
# The crossing parity with a loop is a winding class

A connected crossingless diagram is the diagram of a simple closed curve, and a map to the circle
dual to that curve does not wind along the curve. The parity of its winding along any other
diagram is that of the number of crossings with the loop. So diagrams whose band counts have
winding class zero cross every loop an even number of times.
-/

noncomputable section

open Set Function Real Canon.ChordCalculus
open scoped Manifold ContDiff

namespace Canon.Skein.BandModel

open BandData

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {F : Type*} [TopologicalSpace F] [T2Space F] [ChartedSpace E F] [IsManifold 𝓘(ℝ, E) ∞ F]
  {o : ManifoldOrientation 𝓘(ℝ, E) F} {G : BandData F}
  {k m : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))}

omit [TopologicalSpace F] in
open Classical in
/-- Each chord has one end among the starts, so crossing pairs of starts correspond to crossing
pairs of chords. -/
lemma ncard_crossing_starts (hkm : IsState G.sideDisc (k ++ m))
    {A : Set (Port (Fin G.numEdges))}
    (hAm : ∀ p ∈ ends (k ++ m), p ∈ A ↔ mate (k ++ m) p ∉ A) :
    {z : Port (Fin G.numEdges) × Port (Fin G.numEdges) | (z.1 ∈ A ∧ z.1 ∈ ends k) ∧
        (z.2 ∈ A ∧ z.2 ∈ ends m) ∧
        Cross G.sidePos (z.1, mate (k ++ m) z.1) (z.2, mate (k ++ m) z.2)}.ncard =
      (k ×ˢ m).countP fun z => Cross G.sidePos z.1 z.2 := by
  classical
  set start : Port (Fin G.numEdges) × Port (Fin G.numEdges) → Port (Fin G.numEdges) :=
    fun c => if c.1 ∈ A then c.1 else c.2
  have hspec : ∀ c ∈ k ++ m, start c ∈ A ∧
      ((start c, mate (k ++ m) (start c)) = c ∨
        (start c, mate (k ++ m) (start c)) = Prod.swap c) := by
    intro c hc
    obtain ⟨e₁, e₂⟩ := mate_of_mem hkm.nodup hc
    by_cases h : c.1 ∈ A
    · simp [start, h, e₁]
    · have h2 : c.2 ∈ A := by
        by_contra hn
        exact h ((hAm _ (List.mem_flatMap.2 ⟨c, hc, by simp⟩)).2 (e₁ ▸ hn))
      simp [start, h, h2, e₂, Prod.swap]
  have hend : ∀ {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} c, c ∈ l →
      start c ∈ ends l := fun c hc => List.mem_flatMap.2 ⟨c, hc, by
    by_cases h : c.1 ∈ A <;> simp [start, h]⟩
  have hswap : ∀ a b, a ∈ k ++ m → b ∈ k ++ m →
      (Cross G.sidePos (start a, mate (k ++ m) (start a)) (start b, mate (k ++ m) (start b)) ↔
        Cross G.sidePos a b) := fun a b ha hb => by
    rcases (hspec a ha).2 with e | e <;> rcases (hspec b hb).2 with e' | e' <;> rw [e, e'] <;>
      simp only [Prod.swap, cross_flip_left, cross_flip_right, Prod.mk.eta]
  have hpair : (k ++ m).Pairwise fun a b => List.Disjoint [a.1, a.2] [b.1, b.2] :=
    (List.nodup_flatMap.1 hkm.nodup).2
  have hnd : (k ++ m).Nodup := hpair.imp fun h e => by
    subst e
    exact h (List.mem_cons_self) (List.mem_cons_self)
  have hinj : ∀ a b, a ∈ k ++ m → b ∈ k ++ m → start a = start b → a = b := fun a b ha hb e => by
    by_contra hne
    have : Std.Symm fun a b : Port (Fin G.numEdges) × Port (Fin G.numEdges) =>
        List.Disjoint [a.1, a.2] [b.1, b.2] := ⟨fun _ _ h => List.Disjoint.symm h⟩
    refine (hpair.forall ha hb hne : List.Disjoint _ _) (a := start a) ?_ ?_
    · by_cases h : a.1 ∈ A <;> simp [start, h]
    · rw [e]; by_cases h : b.1 ∈ A <;> simp [start, h]
  have hmemA : ∀ {l : List (Port (Fin G.numEdges) × Port (Fin G.numEdges))} p, l ⊆ k ++ m →
      p ∈ A → p ∈ ends l → ∃ c ∈ l, start c = p := fun p hs hpA hp => by
    obtain ⟨c, hc, h⟩ := List.mem_flatMap.1 hp
    refine ⟨c, hc, ?_⟩
    obtain ⟨e₁, e₂⟩ := mate_of_mem hkm.nodup (hs hc)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · simp [start, hpA]
    · have : c.1 ∉ A := fun h1 => (hAm _ (List.mem_flatMap.2 ⟨c, hs hc, by simp⟩)).1 h1 (e₁ ▸ hpA)
      simp [start, this]
  obtain ⟨hk', hm', -⟩ := List.nodup_append.1 hnd
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((hk'.product hm').filter _), ← Set.ncard_coe_finset]
  refine (Set.ncard_congr (fun z _ => (start z.1, start z.2)) ?_ ?_ ?_).symm
  · rintro ⟨a, b⟩ hz
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_product,
      decide_eq_true_eq] at hz
    obtain ⟨⟨ha, hb⟩, hx⟩ := hz
    have ha' := List.mem_append_left m ha
    have hb' := List.mem_append_right k hb
    exact ⟨⟨(hspec a ha').1, hend a ha⟩, ⟨(hspec b hb').1, hend b hb⟩,
      (hswap a b ha' hb').2 hx⟩
  · rintro ⟨a, b⟩ ⟨a', b'⟩ hz hz' e
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_product,
      decide_eq_true_eq] at hz hz'
    obtain ⟨e₁, e₂⟩ := Prod.mk.inj e
    exact Prod.ext (hinj a a' (List.mem_append_left m hz.1.1) (List.mem_append_left m hz'.1.1) e₁)
      (hinj b b' (List.mem_append_right k hz.1.2) (List.mem_append_right k hz'.1.2) e₂)
  · rintro ⟨p, q⟩ ⟨⟨hpA, hp⟩, ⟨hqA, hq⟩, hx⟩
    obtain ⟨a, ha, rfl⟩ := hmemA p (List.subset_append_left k m) hpA hp
    obtain ⟨b, hb, rfl⟩ := hmemA q (List.subset_append_right k m) hqA hq
    refine ⟨(a, b), ?_, rfl⟩
    simp only [List.coe_toFinset, Set.mem_ofPred_eq, List.mem_filter, List.mem_product,
      decide_eq_true_eq]
    exact ⟨⟨ha, hb⟩, (hswap a b (List.mem_append_left m ha) (List.mem_append_right k hb)).1 hx⟩

open Classical in
/-- For a connected crossingless diagram `k` some map to the circle does not wind along `k` and
winds along any diagram `m` beside it with the parity of the crossings of `m` with `k`. -/
theorem IsBandGraph.exists_winding_eq_crossings (hG : IsBandGraph o G)
    {W : (Fin G.numEdges → ZMod 2) →+
      (CompactCircleMap 𝓘(ℝ, E) F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (𝓘(ℝ, E).prod 𝓘(ℝ)) (F × openUnitInterval),
        L.support = G.supportSet 𝓘(ℝ, E) Λ l → L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    (hk : IsState G.sideDisc k) (hc : IsConnected G.sideDisc k)
    (hcl : IsCrossingless G.sidePos k) (hm : IsState G.sideDisc m)
    (hkm : IsState G.sideDisc (k ++ m)) :
    ∃ p, W (fun e => (((ends k).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p = 0 ∧
      W (fun e => (((ends m).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p =
        (((k ×ˢ m).countP fun z => Cross G.sidePos z.1 z.2 : ℕ) : ZMod 2) := by
  have hΛ := hG.isAdmissible_rankLayout hkm
  set Λ := G.rankLayout (k ++ m) with hΛdef
  have hΛk := hΛ.sublist (List.sublist_append_left k m)
  have hΛm := hΛ.sublist (List.sublist_append_right k m)
  obtain ⟨L, hL⟩ := exists_link (I := 𝓘(ℝ, E)) hG hk hΛk
  obtain ⟨M, hM⟩ := exists_link (I := 𝓘(ℝ, E)) hG hm hΛm
  have h1 := numComponents_eq_one_of_isConnected hG hΛk hk hL hc
  obtain ⟨c, hc', -⟩ := L.exists_simpleClosedCurves_of_isVerticallyFramed
    (hΛk.isVerticallyFramed hL) (injective_projection_of_isCrossingless hG hΛk hk hL hcl)
  set i₀ : Fin L.numComponents := Fin.cast h1.symm 0
  obtain ⟨q, hq, hqc, hdq, hqs⟩ := (c i₀).exists_dualMap o
  have hrange : ∀ x, x ∈ (c i₀).range ↔
      ∃ P ∈ G.supportSet 𝓘(ℝ, E) Λ k, P.proj.1 = x := fun x => by
    rw [← hL]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨L.band i₀ t, mem_iUnion.2 ⟨i₀, t, rfl⟩, (hc' i₀ t).symm⟩
    · rintro ⟨P, hP, rfl⟩
      obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hP
      obtain rfl : i = i₀ := Fin.ext (by have := i.isLt; have := i₀.isLt; omega)
      exact ⟨t, hc' _ t⟩
  have hqd : MDifferentiable 𝓘(ℝ, E) 𝓘(ℝ, ℂ) fun x => (q x : ℂ) := hq.mdifferentiable (by simp)
  have hzero : ∀ s : ℤˣ, ∀ z : ZMod 2, s = (-1) ^ z.val → ∀ n : ℕ, s = (-1) ^ n → z = n := by
    intro s z hs n hn
    have h : (-1 : ℤ) ^ z.val = (-1) ^ n := by
      simpa using congrArg (Units.val : ℤˣ → ℤ) (hs.symm.trans hn)
    rw [neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := n)] at h
    rw [← ZMod.natCast_zmod_val z]
    refine (ZMod.natCast_eq_natCast_iff' _ _ _).2 ?_
    rcases Nat.mod_two_eq_zero_or_one z.val with a | a <;>
      rcases Nat.mod_two_eq_zero_or_one n with b | b <;> simp [a, b] at h ⊢
  refine ⟨⟨q, hqd, hqs⟩, ?_, ?_⟩
  · refine hzero _ _ (hW ⟨q, hqd, hqs⟩ k hk Λ hΛk L hL) 0 ?_ |>.trans Nat.cast_zero
    refine Finset.prod_eq_one fun i _ => ?_
    have he : (fun t => q (L.curve i t).1) = fun _ => Circle.exp π := funext fun t =>
      (hqc _).2 ((hrange _).2 ⟨L.band i t, hL ▸ mem_iUnion.2 ⟨i, t, rfl⟩, rfl⟩)
    show loopSign (fun t => q (L.curve i t).1) = 1
    rw [he, loopSign_eq_negOnePow (hasLogShift_of_angle (θ := fun _ => π) (k := 0) continuous_const
      (fun _ => rfl) fun _ => by simp)]
    simp
  · obtain ⟨A, hA, hAm, hAp⟩ := hkm.exists_starts
    refine hzero _ _ (hW ⟨q, hqd, hqs⟩ m hm Λ hΛm M hM) _ ?_
    rw [← ncard_crossing_starts hkm hAm]
    exact hG.windingSign_eq_neg_one_pow_crossings hk hcl hm hkm hΛ hqd
      (fun x => (hqc x).trans (hrange x)) (fun x hx => hdq x ((hqc x).1 hx)) hA hAm hAp hM

open Classical in
/-- A connected crossingless diagram crosses the rest evenly when the rest, or the whole, has
winding class zero. -/
theorem IsBandGraph.even_crossings_of_windingCharacter_eq_zero (hG : IsBandGraph o G)
    {W : (Fin G.numEdges → ZMod 2) →+
      (CompactCircleMap 𝓘(ℝ, E) F → ZMod 2)}
    (hW : ∀ p l, IsState G.sideDisc l → ∀ Λ, G.IsAdmissible Λ l →
      ∀ L : FramedLink (𝓘(ℝ, E).prod 𝓘(ℝ)) (F × openUnitInterval),
        L.support = G.supportSet 𝓘(ℝ, E) Λ l → L.windingSign (fun x => p.1 x.1) = (-1) ^
          (W (fun e => (((ends l).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) p).val)
    (hk : IsState G.sideDisc k) (hc : IsConnected G.sideDisc k)
    (hcl : IsCrossingless G.sidePos k) (hm : IsState G.sideDisc m)
    (hkm : IsState G.sideDisc (k ++ m))
    (h : W (fun e => (((ends m).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) = 0 ∨
      W (fun e => (((ends (k ++ m)).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) = 0) :
    Even ((k ×ˢ m).countP fun z => Cross G.sidePos z.1 z.2) := by
  obtain ⟨p, hpk, hpm⟩ := hG.exists_winding_eq_crossings hW hk hc hcl hm hkm
  rw [← ZMod.natCast_eq_zero_iff_even, ← hpm]
  rcases h with h | h
  · rw [h, Pi.zero_apply]
  · have e : (fun e => (((ends (k ++ m)).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) =
        (fun e => (((ends k).countP fun u => side u = (e, false) : ℕ) : ZMod 2)) +
          fun e => (((ends m).countP fun u => side u = (e, false) : ℕ) : ZMod 2) :=
      funext fun e => by simp [List.countP_append]
    have := congrFun h p
    rwa [e, map_add, Pi.add_apply, hpk, zero_add, Pi.zero_apply] at this

end Canon.Skein.BandModel
