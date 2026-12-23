import Canon.Other.Proofs.Lemmas.Skein.ClassicalBasis.DiscParam
import Canon.Other.Proofs.Lemmas.Skein.Positivity.SpiralUnion

/-!
# Products of Chebyshev polynomials of disjoint curves are sums of bracelets

In a diagram without crossings whose loops are not null-homotopic, take any curves, repetitions
allowed, with a degree on each. The product of their Chebyshev polynomials is a sum of bracelets:
the curves are grouped by isotopy class, `T_a * T_b = T_(a+b) + T_|a-b|` and `T₀ = 2`, while a
monogon is `0` and a loop around a puncture is `2`.

## Main results

* `Canon.MarkedSurface.CurveDiagram.isNullSegment_of_disc`;
* `Canon.MarkedSurface.CurveDiagram.IsCrossingless.prod_chebyshev_mem_closure`.
-/

noncomputable section

open Set Metric Function Polynomial Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

namespace CurveDiagram

variable {G : CurveDiagram S}

/-- A simple loop which bounds a disc without marked points is null-homotopic. -/
theorem isNullSegment_of_disc {i : Fin G.numCurves} (hi : G.isArc i = false)
    {f : closedBall (0 : ℂ) 1 → S.carrier} (hf : IsEmbedding f)
    (hfe : f '' {z | ‖(z : ℂ)‖ = 1} = G.component i)
    (hm : f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked = ∅) :
    IsNullSegment S.freePoints (G.curve i) 0 1 := by
  have hin : ∀ t, t ∈ innerDomain (G.isArc i) := fun t => by rw [hi]; trivial
  have hfree : ∀ z, f z ∈ S.freePoints := fun z => by
    refine ⟨range_subset_interior hi hf hfe (mem_range_self z), fun hz => ?_⟩
    rcases (range_disc_eq (f := f)) ▸ mem_range_self z with h | h
    · exact (eq_empty_iff_forall_notMem.1 hm) _ ⟨h, hz⟩
    · rw [hfe] at h
      obtain ⟨t, -, e⟩ := h
      exact (G.isTransverse.mem_freePoints (hin t)).2 (e ▸ hz)
  have hmem : ∀ t, G.curve i t ∈ range f := fun t => image_subset_range _ _
    (hfe.ge ⟨t, innerDomain_subset _ (hin t), rfl⟩)
  have hc : Continuous (G.curve i) := by
    have := G.isTransverse.continuousOn i
    rwa [hi, ← continuousOn_univ] at *
  let g : ℝ → closedBall (0 : ℂ) 1 := fun t => hf.toHomeomorph.symm ⟨_, hmem t⟩
  have hg : Continuous g := hf.toHomeomorph.symm.continuous.comp (hc.subtype_mk _)
  have hfg : ∀ t, f (g t) = G.curve i t := fun t =>
    congrArg Subtype.val (hf.toHomeomorph.apply_symm_apply ⟨_, hmem t⟩)
  let γ : ℝ × ℝ → closedBall (0 : ℂ) 1 := fun p =>
    ⟨(projIcc 0 1 zero_le_one p.1 : ℝ) • (g p.2 : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (projIcc 0 1 _ p.1).2.1]
      exact mul_le_one₀ (projIcc 0 1 _ p.1).2.2 (norm_nonneg _)
        (mem_closedBall_zero_iff.1 (g p.2).2)⟩
  have hγ : Continuous γ := Continuous.subtype_mk
    ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst)).smul
      (continuous_subtype_val.comp (hg.comp continuous_snd))) _
  let H : ℝ → ℝ → S.carrier := fun u t => f (γ (u, t))
  have hH : ContinuousOn (fun p : ℝ × ℝ => H p.1 p.2) (Icc 0 1 ×ˢ univ) :=
    (hf.continuous.comp hγ).continuousOn
  set o : closedBall (0 : ℂ) 1 := ⟨0, mem_closedBall_self zero_le_one⟩
  set x : S.freePoints := ⟨f o, hfree o⟩
  have e0 : H 0 = fun _ => f o := funext fun t => congrArg f (Subtype.ext (by simp [γ, o]))
  have e1 : H 1 = G.curve i := funext fun t =>
    (congrArg f (Subtype.ext (by simp [γ]) : γ (1, t) = g t)).trans (hfg t)
  have hr0 : RunsIn x (H 0) univ := by
    rw [e0]
    exact ⟨continuousOn_const, fun _ _ => ⟨hfree o, Joined.refl _⟩⟩
  have hr1 : RunsIn x (G.curve i) univ :=
    e1 ▸ RunsIn.of_family hH (fun u _ t _ => hfree _) hr0 (right_mem_Icc.2 zero_le_one)
  have hper : G.curve i 0 = G.curve i 1 := by
    simpa using (G.isTransverse.periodic hi 0).symm
  refine (isNullSegment_iff (hr1.mono (subset_univ _)) hper).2 ?_
  have hg01 : g 0 = g 1 := hf.injective (by rw [hfg, hfg, hper])
  have h := isConj_segmentValue_of_homotopy (a := 0) (b := 1)
    (hH.mono (prod_mono_right (subset_univ (uIcc (0 : ℝ) 1))))
    (fun u _ t _ => hfree _) (hr0.mono (subset_univ _))
    fun u _ => congrArg f (Subtype.ext (by simp [γ, hg01]))
  rw [segmentValue_of_const (hr0.mono (subset_univ _)) (fun t _ => by simp only [e0]), e1,
    isConj_one_right] at h
  exact h

/-- A curve without crossings which bounds a disc with few marked points is a monogon, of class
`0`, or a loop of class `2`, if loops are not null-homotopic. -/
lemma IsCrossingless.mk_single_eq_of_disc (hG : G.IsCrossingless) {i : Fin G.numCurves}
    (hnull : G.isArc i = false → ¬IsNullSegment S.freePoints (G.curve i) 0 1)
    (h : ∃ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = G.component i ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard ≤ bif G.isArc i then 0 else 1) :
    ClassicalSkeinAlgebra.mk (G.single i) = bif G.isArc i then 0 else 2 := by
  obtain ⟨f, hf, hcomp, hk⟩ := h
  have hopen : Disjoint (f '' {z | ‖(z : ℂ)‖ < 1}) (G.component i) :=
    hcomp ▸ disjoint_openDisc_edge hf
  cases hi : G.isArc i with
  | true =>
    refine ClassicalSkeinAlgebra.mk_eq_zero_of_hasMonogon
      ⟨(0 : Fin 1), hi, hG.ends_eq_of_component_eq_circle hi hf hcomp,
        fun j hj => absurd (Subsingleton.elim (α := Fin 1) j 0) hj, f, hf, hcomp, ?_⟩
    rw [hi, cond_true, Nat.le_zero, ncard_eq_zero (Set.toFinite _)] at hk
    rw [image_single, disjoint_union_right]
    exact ⟨hopen, disjoint_iff_inter_eq_empty.2 hk⟩
  | false =>
    rw [hi, cond_false] at hk
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hk with hk | hk
    · exact absurd (isNullSegment_of_disc hi hf hcomp
        ((ncard_eq_zero (Set.toFinite _)).1 hk)) (hnull hi)
    rw [cond_false, ClassicalSkeinAlgebra.mk_eq_of_isLoopRemoval_one (D' := CurveDiagram.empty S)
      ⟨f, hf, by rw [image_single, hcomp], ?_, by rwa [image_single], hk,
        by rw [image_single, hcomp, sdiff_self]; exact image_empty S⟩,
      ClassicalSkeinAlgebra.mk_empty_eq_one, mul_one]
    rintro y hy
    obtain ⟨t, -, rfl⟩ := hcomp.le hy
    exact G.isTransverse.2.2.2.2.1 i t (by rw [hi]; trivial)

/-- Isotopic curves without crossings are both arcs or both loops. -/
lemma isArc_eq_of_single_isotopic {i j : Fin G.numCurves} (hG : G.IsCrossingless)
    (h : (G.single i).IsIsotopic (G.single j)) : G.isArc j = G.isArc i := by
  obtain ⟨-, e, he⟩ := h.hasSameLoopValue
    fun a b s hs t ht est => ⟨Subsingleton.elim (α := Fin 1) a b, (hG i i s hs t ht est).2⟩
  exact (he (0 : Fin 1)).1

/-- The factor of a curve of weight `a` in a bracelet, `1` for weight `0`. -/
private def factor (G : CurveDiagram S) (i : Fin G.numCurves) (a : ℕ) : ClassicalSkeinAlgebra S :=
  if a = 0 then 1
  else aeval (ClassicalSkeinAlgebra.mk (G.single i))
    (bif G.isArc i then X ^ a else Chebyshev.C ℤ a)

/-- The factor of a curve times a Chebyshev polynomial of it is a sum of factors. -/
private lemma factor_mul_mem (i : Fin G.numCurves) (a k : ℕ) (hk : 0 < k)
    (harc : G.isArc i = true → k = 1) :
    G.factor i a * aeval (ClassicalSkeinAlgebra.mk (G.single i)) (Chebyshev.C ℤ k) ∈
      AddSubmonoid.closure (range (G.factor i)) := by
  set z := ClassicalSkeinAlgebra.mk (G.single i)
  have hmem : ∀ b, G.factor i b ∈ AddSubmonoid.closure (range (G.factor i)) := fun b =>
    AddSubmonoid.subset_closure ⟨b, rfl⟩
  cases hi : G.isArc i with
  | true =>
    obtain rfl := harc hi
    refine mem_of_eq_of_mem ?_ (hmem (a + 1))
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · simp [factor, hi, z]
    · simp [factor, hi, z, ha.ne', pow_succ]
  | false =>
    rcases Nat.eq_zero_or_pos a with rfl | ha
    · refine mem_of_eq_of_mem ?_ (hmem k)
      simp [factor, hi, z, hk.ne']
    have e : G.factor i a * aeval z (Chebyshev.C ℤ k) =
        aeval z (Chebyshev.C ℤ ↑(a + k)) +
          aeval z (Chebyshev.C ℤ ↑((a : ℤ) - k).natAbs) := by
      rw [factor, if_neg ha.ne', hi, cond_false, ← map_mul, Chebyshev.C_mul_C, map_add,
        Chebyshev.C_natAbs, Nat.cast_add]
    have hf : ∀ b : ℕ, b ≠ 0 → aeval z (Chebyshev.C ℤ b) = G.factor i b := fun b hb => by
      simp [factor, hi, z, hb]
    rw [e]
    refine add_mem (hf (a + k) (Nat.add_pos_left ha k).ne' ▸ hmem _) ?_
    rcases Nat.eq_zero_or_pos ((a : ℤ) - k).natAbs with h | h
    · rw [h, Nat.cast_zero, Chebyshev.C_zero,
        show aeval z (2 : ℤ[X]) = G.factor i 0 + G.factor i 0
        by simp [factor, one_add_one_eq_two, map_ofNat]]
      exact add_mem (hmem 0) (hmem 0)
    · exact hf _ h.ne' ▸ hmem _

open Classical in
/-- **Products of Chebyshev polynomials of curves of a diagram without crossings are sums of
bracelets.** -/
theorem IsCrossingless.prod_chebyshev_mem_closure (hG : G.IsCrossingless) {n : ℕ}
    (σ : Fin n → Fin G.numCurves) (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
    (harc : ∀ i, G.isArc (σ i) = true → k i = 1)
    (hloop : ∀ i, G.isArc (σ i) = false → ¬IsNullSegment S.freePoints (G.curve (σ i)) 0 1) :
    ∏ i, aeval (ClassicalSkeinAlgebra.mk (G.single (σ i))) (Chebyshev.C ℤ (k i)) ∈
      AddSubmonoid.closure (range (IntegerLamination.bracelet (S := S))) := by
  -- the curves bounding no small disc, one for each isotopy class
  let T := Finset.univ.filter fun i : Fin G.numCurves =>
    ¬∃ f : closedBall (0 : ℂ) 1 → S.carrier, IsEmbedding f ∧
      f '' {z | ‖(z : ℂ)‖ = 1} = G.component i ∧
      (f '' {z | ‖(z : ℂ)‖ < 1} ∩ S.marked).ncard ≤ bif G.isArc i then 0 else 1
  let cls : Fin G.numCurves → DiagramClass S := fun i => Quot.mk _ (G.single i)
  set C := T.image cls
  have hC : ∀ c : C, ∃ i ∈ T, cls i = c.1 := fun c => Finset.mem_image.1 c.2
  choose rep hrepT hrep using hC
  have hrepinj : Injective rep := fun c d h =>
    Subtype.ext ((hrep c).symm.trans ((congrArg cls h).trans (hrep d)))
  set P : (C → ℕ) → ClassicalSkeinAlgebra S := fun w => ∏ c, G.factor (rep c) (w c)
  -- a product of factors is a bracelet
  have hP : ∀ w, P w ∈ range (IntegerLamination.bracelet (S := S)) := by
    intro w
    let A := Finset.univ.filter fun c => w c ≠ 0
    let e : Fin A.card → Fin G.numCurves := fun j => rep (A.equivFin.symm j)
    have he : Injective e :=
      hrepinj.comp (Subtype.val_injective.comp A.equivFin.symm.injective)
    let μ : IntegerLamination S :=
      { toCurveDiagram := G.select e he
        isIrreducible := ⟨hG.select he, fun j => (Finset.mem_filter.1 (hrepT _)).2⟩
        weight := fun j => w (A.equivFin.symm j)
        weight_pos := fun j =>
          Nat.pos_of_ne_zero (Finset.mem_filter.1 (A.equivFin.symm j).2).2
        not_isotopic := fun a b hab h => hab (A.equivFin.symm.injective (Subtype.ext (Subtype.ext
          ((hrep _).symm.trans ((Quot.eqvGen_sound (Relation.EqvGen.rel _ _ h)).trans
            (hrep _)))))) }
    refine ⟨μ, ?_⟩
    show μ.bracelet = ∏ c, G.factor (rep c) (w c)
    rw [← Finset.prod_subset (Finset.subset_univ A) fun c _ hc => by
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hc
      simp [factor, hc], ← Finset.prod_coe_sort A]
    refine Fintype.prod_equiv A.equivFin.symm _ _ fun j => ?_
    rw [factor, if_neg (Finset.mem_filter.1 (A.equivFin.symm j).2).2]
    rfl
  -- multiplication by one more polynomial keeps sums of them
  have hstep : ∀ i, ∀ x ∈ AddSubmonoid.closure (range P),
      x * aeval (ClassicalSkeinAlgebra.mk (G.single (σ i))) (Chebyshev.C ℤ (k i)) ∈
        AddSubmonoid.closure (range P) := by
    intro i x hx
    set z := ClassicalSkeinAlgebra.mk (G.single (σ i))
    induction hx using AddSubmonoid.closure_induction with
    | zero => rw [zero_mul]; exact zero_mem _
    | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb
    | mem x hx =>
      obtain ⟨w, rfl⟩ := hx
      by_cases hT : σ i ∈ T
      · -- a curve of a class
        let c : C := ⟨cls (σ i), Finset.mem_image_of_mem _ hT⟩
        have hiso : (G.single (rep c)).IsIsotopic (G.single (σ i)) :=
          (Relation.EqvGen.is_equivalence _).eqvGen_iff.1 (Quot.eqvGen_exact (hrep c))
        have hz : z = ClassicalSkeinAlgebra.mk (G.single (rep c)) :=
          (ClassicalSkeinAlgebra.mk_eq_of_isIsotopic hiso).symm
        have h := factor_mul_mem (rep c) (w c) (k i) (hk i) fun h =>
          harc i (((isArc_eq_of_single_isotopic hG hiso)).trans h)
        rw [← hz] at h
        set R := ∏ d ∈ Finset.univ.erase c, G.factor (rep d) (w d)
        have hR : ∀ b, G.factor (rep c) b * R = P (update w c b) := fun b => by
          rw [show P (update w c b) = _ from
            (Finset.mul_prod_erase _ _ (Finset.mem_univ c)).symm, update_self]
          exact congrArg _ (Finset.prod_congr rfl fun d hd => by
            rw [update_of_ne (Finset.ne_of_mem_erase hd)])
        rw [← update_eq_self c w, ← hR (w c), mul_right_comm]
        have hle : (AddSubmonoid.closure (range (G.factor (rep c)))).map
            (AddMonoidHom.mulRight R) ≤ AddSubmonoid.closure (range P) := by
          rw [AddMonoidHom.map_mclosure, AddSubmonoid.closure_le]
          rintro _ ⟨_, ⟨b, rfl⟩, rfl⟩
          exact AddSubmonoid.subset_closure ⟨_, (hR b).symm⟩
        exact hle (AddSubmonoid.mem_map_of_mem _ h)
      · -- a monogon or a loop around a puncture
        have hz : z = bif G.isArc (σ i) then 0 else 2 := hG.mk_single_eq_of_disc (hloop i)
          (not_not.1 fun h => hT (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩))
        cases hi : G.isArc (σ i) with
        | true =>
          rw [harc i hi, Nat.cast_one, Chebyshev.C_one, aeval_X, hz, hi, cond_true, mul_zero]
          exact zero_mem _
        | false =>
          have h2 : aeval z (Chebyshev.C ℤ (k i)) = 2 := by
            rw [hz, hi, cond_false, ← map_ofNat (algebraMap ℤ (ClassicalSkeinAlgebra S)) 2,
              aeval_algebraMap_apply_eq_algebraMap_eval, Chebyshev.C_eval_two]
          rw [h2, mul_two]
          exact add_mem (AddSubmonoid.subset_closure ⟨w, rfl⟩)
            (AddSubmonoid.subset_closure ⟨w, rfl⟩)
  have h1 : (1 : ClassicalSkeinAlgebra S) ∈ AddSubmonoid.closure (range P) :=
    AddSubmonoid.subset_closure ⟨0, by simp [P, factor]⟩
  refine AddSubmonoid.closure_mono (range_subset_iff.2 hP) ?_
  induction (Finset.univ : Finset (Fin n)) using Finset.induction with
  | empty => simpa using h1
  | insert i s hi ih => rw [Finset.prod_insert hi, mul_comm]; exact hstep i _ ih

end CurveDiagram

end Canon.MarkedSurface
