import Canon.Other.Proofs.Lemmas.Skein.LaminationNumbering
import Canon.Other.Proofs.Skein.Marked.LocalizedBracelets

/-!
# Loops and arcs of a lamination as factors

The loops of a lamination commute with all its curves, so its bracelet is the product of the
Chebyshev polynomials of its loops and the bangle of its arcs, and products of powers of the
loops and of that bangle are bangles of the lamination with other weights, up to powers of `v`.

## Main results

* `Canon.MarkedSurface.IntegerLamination.quantumBracelet_eq_prod_loops_mul`
* `Canon.MarkedSurface.IntegerLamination.exists_prod_pow_eq_smul_quantumBangle`
-/

noncomputable section

open Polynomial

namespace Canon.MarkedSurface.IntegerLamination

variable {S : MarkedSurface} {R : Type*} [CommRing R] {v : Rˣ} (μ : IntegerLamination S)

/-- The arcs of a lamination, in the old order. -/
abbrev arcIndices : Finset (Fin μ.numCurves) := Finset.univ.filter fun i => μ.isArc i = true

/-- The loops of a lamination. -/
abbrev Loop : Type := {i : Fin μ.numCurves // μ.isArc i = false}

/-- Two words in the curves of a lamination with the same letters give the same product up to a
power of `v`. -/
theorem exists_prod_eq_smul_of_perm (hS : S.BoundaryMarked) {l l' : List (Fin μ.numCurves)}
    (h : l.Perm l') :
    ∃ z : ℤ, (l.map fun i => MullerAlgebra.mk R v (μ.componentLink i)).prod =
      ((v ^ z : Rˣ) : R) • (l'.map fun i => MullerAlgebra.mk R v (μ.componentLink i)).prod := by
  refine ⟨pairSum μ.pairTwist l - pairSum μ.pairTwist l', ?_⟩
  have e := twisted_prod_eq_of_perm μ.pairTwist
    (fun i => MullerAlgebra.mk R v (μ.componentLink i))
    (fun a b hab => μ.mk_mul_mk_comm hS hab) (fun a b hab => μ.pairTwist_swap hS hab) h
  replace e := congrArg (((v ^ pairSum μ.pairTwist l : Rˣ) : R) • ·) e
  simp only [smul_smul, ← Units.val_mul, ← zpow_add, add_neg_cancel, zpow_zero, Units.val_one,
    one_smul] at e
  rw [e, sub_eq_add_neg]

/-- The pairs of a word whose first part twists with nothing are those of its second part. -/
theorem pairSum_append_of_zero {ι : Type*} (m : ι → ι → ℤ) {l₁ l₂ : List ι}
    (h : ∀ a ∈ l₁, ∀ b, m a b = 0) : pairSum m (l₁ ++ l₂) = pairSum m l₂ := by
  induction l₁ with
  | nil => rfl
  | cons a l ih =>
    rw [List.cons_append, pairSum, ih fun c hc => h c (List.mem_cons_of_mem a hc),
      List.sum_eq_zero fun z hz => ?_, zero_add]
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 hz
    exact h a List.mem_cons_self b

/-- The pairs of a word of images are those of the word for the pulled back twists. -/
theorem pairSum_map {ι κ : Type*} (m : ι → ι → ℤ) (e : κ → ι) (l : List κ) :
    pairSum m (l.map e) = pairSum (fun a b => m (e a) (e b)) l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, pairSum, pairSum, ih, List.map_map]
    rfl

/-- **The bracelet by its loops and arcs.** -/
theorem quantumBracelet_eq_prod_loops_mul (hS : S.BoundaryMarked) :
    μ.quantumBracelet R v =
      (Finset.univ.toList.map fun j : μ.Loop =>
        aeval (MullerAlgebra.mk R v (μ.componentLink j)) (Chebyshev.C R (μ.weight j))).prod *
      (μ.restrict μ.arcIndices).quantumBangle R v := by
  classical
  let p : ℕ → R[X] := fun a => Chebyshev.C R a
  let m : Fin μ.numCurves → Fin μ.numCurves → ℤ := fun a b =>
    (μ.weight a * μ.weight b : ℤ) * μ.pairTwist a b
  let loops : List (Fin μ.numCurves) := (Finset.univ : Finset μ.Loop).toList.map Subtype.val
  let e := μ.arcIndices.orderEmbOfFin rfl
  let arcs : List (Fin μ.numCurves) := (List.ofFn id).map e
  have hloop : ∀ a ∈ loops, μ.isArc a = false := fun a ha => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
    exact j.2
  have hperm : (List.ofFn (id : Fin μ.numCurves → _)).Perm (loops ++ arcs) := by
    refine (List.perm_ext_iff_of_nodup (List.nodup_ofFn.2 Function.injective_id)
      (List.nodup_append.2 ⟨(Finset.nodup_toList _).map Subtype.val_injective,
        (List.nodup_ofFn.2 Function.injective_id).map e.injective, fun a ha b hb => ?_⟩)).2
      fun a => ?_
    · rintro rfl
      obtain ⟨i, -, rfl⟩ := List.mem_map.1 hb
      have := (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem μ.arcIndices rfl i)).2
      exact absurd ((hloop _ ha).symm.trans this) Bool.false_ne_true
    · simp only [List.mem_ofFn, id, exists_eq, true_iff, List.mem_append]
      cases ha : μ.isArc a
      · exact Or.inl (List.mem_map.2 ⟨⟨a, ha⟩, Finset.mem_toList.2 (Finset.mem_univ _), rfl⟩)
      · obtain ⟨i, hi⟩ : a ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          simpa using ha
        exact Or.inr (List.mem_map.2 ⟨i, List.mem_ofFn.2 ⟨i, rfl⟩, hi⟩)
  have hzero : ∀ a ∈ loops, ∀ b, m a b = 0 := fun a ha b => by
    simp [m, pairTwist, hloop a ha]
  rw [quantumBracelet, quantumProduct_eq_pairSum,
    twisted_prod_eq_of_perm m (μ.factor p) (fun a b hab => μ.factor_mul_factor hS p hab)
      (fun a b hab => by simp only [m]; rw [μ.pairTwist_swap hS hab]; ring) hperm,
    pairSum_append_of_zero m hzero, List.map_append, List.prod_append, ← mul_smul_comm,
    quantumBangle, quantumProduct_eq_pairSum, pairSum_map]
  refine congrArg₂ (· * ·) (congrArg List.prod ?_) (congrArg₂ (· • ·) rfl (congrArg List.prod ?_))
  · simp only [loops, List.map_map, Function.comp_def]
    refine List.map_congr_left fun j _ => ?_
    simp only [factor, j.2, Bool.cond_false, p]
  · simp only [arcs, List.map_map, Function.comp_def]
    refine List.map_congr_left fun i _ => ?_
    have ha : μ.isArc (e i) = true :=
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem μ.arcIndices rfl i)).2
    have ha' : (μ.restrict μ.arcIndices).isArc i = true := ha
    simp only [factor, ha, ha', Bool.cond_true, p]
    rfl

/-- **Products of powers are bangles.** For exponents `w` of the loops and of the bangle
of the arcs the product of the powers is, up to a power of `v`, the bangle of the lamination
with the integers `w` on the loops and `w` times the old ones on the arcs. -/
theorem exists_prod_pow_eq_smul_quantumBangle (hS : S.BoundaryMarked)
    {w : Option μ.Loop → ℕ} (u : Fin μ.numCurves → ℕ) (hu : ∀ i, 0 < u i)
    (hloop : ∀ j : μ.Loop, u j = w (some j))
    (harc : ∀ i, μ.isArc i = true → u i = w none * μ.weight i) :
    ∃ z : ℤ, (Finset.univ.toList.map fun o : Option μ.Loop =>
        o.elim ((μ.restrict μ.arcIndices).quantumBangle R v)
          (fun j => MullerAlgebra.mk R v (μ.componentLink j)) ^ w o).prod =
      ((v ^ z : Rˣ) : R) •
        ({ μ with weight := u, weight_pos := hu } : IntegerLamination S).quantumBangle R v := by
  classical
  let x : Fin μ.numCurves → MullerAlgebra S R v := fun i => MullerAlgebra.mk R v (μ.componentLink i)
  let e := μ.arcIndices.orderEmbOfFin rfl
  let arcWord : List (Fin μ.numCurves) :=
    ((List.ofFn id).map fun i => List.replicate (μ.weight (e i)) (e i)).flatten
  let word : Option μ.Loop → List (Fin μ.numCurves) := fun o =>
    o.elim (List.replicate (w none) arcWord).flatten fun j => List.replicate (w (some j)) j.1
  let lhs : List (Fin μ.numCurves) := (Finset.univ.toList.map word).flatten
  let rhs : List (Fin μ.numCurves) := ((List.ofFn id).map fun i => List.replicate (u i) i).flatten
  have hy : ∃ z : ℤ, (μ.restrict μ.arcIndices).quantumBangle R v =
      ((v ^ z : Rˣ) : R) • (arcWord.map x).prod := by
    rw [quantumBangle, quantumProduct]
    refine ⟨_, congrArg₂ (· • ·) rfl ?_⟩
    simp only [arcWord, List.map_flatten, List.prod_flatten, List.map_ofFn,
      Function.comp_def, id, List.map_replicate, List.prod_replicate]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    have ha' : (μ.restrict μ.arcIndices).isArc i = true :=
      (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem μ.arcIndices rfl i)).2
    simp only [ha', Bool.cond_true, map_pow, aeval_X]
    rfl
  obtain ⟨zy, hy⟩ := hy
  have hperm : lhs.Perm rhs := by
    refine List.perm_iff_count.2 fun a => ?_
    have hr : rhs.count a = u a := by
      simp only [rhs, List.count_flatten, List.map_ofFn, Function.comp_def, id,
        List.count_replicate, List.sum_ofFn, beq_iff_eq, Finset.sum_ite_eq', Finset.mem_univ,
        if_true]
    rw [hr]
    simp only [lhs, List.count_flatten, List.map_map, Function.comp_def, Finset.sum_map_toList,
      Fintype.sum_option]
    have hw' : ∀ j : μ.Loop, List.count a (word (some j)) = if j.1 = a then w (some j) else 0 :=
      fun j => by simp [word, List.count_replicate, beq_iff_eq]
    have harcs : List.count a arcWord = if μ.isArc a = true then μ.weight a else 0 := by
      simp only [arcWord, List.count_flatten, List.map_ofFn, Function.comp_def, id,
        List.count_replicate, List.sum_ofFn, beq_iff_eq]
      split_ifs with ha
      · obtain ⟨i, hi⟩ : a ∈ Set.range e := by
          rw [Finset.range_orderEmbOfFin]
          simpa using ha
        rw [Finset.sum_eq_single i (fun b _ hb => if_neg fun h =>
          hb (e.injective (h.trans hi.symm)))
          fun h => absurd (Finset.mem_univ _) h, if_pos hi, hi]
      · refine Finset.sum_eq_zero fun i _ => if_neg fun h => ha ?_
        rw [← h]
        exact (Finset.mem_filter.1 (Finset.orderEmbOfFin_mem μ.arcIndices rfl i)).2
    simp only [hw', word, Option.elim_none, List.count_flatten, List.map_replicate,
      List.sum_replicate, harcs, smul_eq_mul]
    cases ha : μ.isArc a
    · rw [Finset.sum_eq_single ⟨a, ha⟩ (fun b _ hb => if_neg fun h => hb (Subtype.ext h))
        fun h => absurd (Finset.mem_univ _) h, if_pos rfl, ← hloop ⟨a, ha⟩]
      simp
    · rw [Finset.sum_eq_zero fun j _ => if_neg fun h => by simpa [h, ha] using j.2, add_zero,
        if_pos rfl, harc a ha]
  obtain ⟨z, hz⟩ := μ.exists_prod_eq_smul_of_perm (R := R) (v := v) hS hperm
  have hpow : ∀ o : Option μ.Loop, ∃ d : ℤ,
      o.elim ((μ.restrict μ.arcIndices).quantumBangle R v) (fun j => x j) ^ w o =
        ((v ^ d : Rˣ) : R) • ((word o).map x).prod := fun o => by
    rcases o with _ | j
    · refine ⟨zy * w none, ?_⟩
      simp only [Option.elim_none, word, hy, smul_pow, List.map_flatten, List.prod_flatten,
        List.map_replicate, List.prod_replicate, ← Units.val_pow_eq_pow_val, zpow_mul,
        zpow_natCast]
    · exact ⟨0, by simp [word]⟩
  choose d hd using hpow
  have hprod : ∀ l : List (Option μ.Loop), (l.map fun o =>
      o.elim ((μ.restrict μ.arcIndices).quantumBangle R v) (fun j => x j) ^ w o).prod =
        ((v ^ (l.map d).sum : Rˣ) : R) • (((l.map word).flatten).map x).prod := fun l => by
    induction l with
    | nil => simp
    | cons o l ih =>
      simp only [List.map_cons, List.prod_cons, List.sum_cons, List.flatten_cons,
        List.map_append, List.prod_append, hd o, ih, smul_mul_smul_comm, zpow_add, Units.val_mul]
  have hbangle : ∃ c : ℤ, ({ μ with weight := u, weight_pos := hu } :
      IntegerLamination S).quantumBangle R v = ((v ^ c : Rˣ) : R) • (rhs.map x).prod := by
    rw [quantumBangle, quantumProduct]
    refine ⟨_, congrArg₂ (· • ·) rfl ?_⟩
    simp only [rhs, List.map_flatten, List.prod_flatten, List.map_ofFn,
      Function.comp_def, id, List.map_replicate, List.prod_replicate]
    refine congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))
    rw [Bool.cond_self, map_pow, aeval_X]
    rfl
  obtain ⟨c, hc⟩ := hbangle
  refine ⟨(Finset.univ.toList.map d).sum + z - c, ?_⟩
  rw [hprod, hc, smul_smul, ← Units.val_mul, ← zpow_add, sub_add_cancel, zpow_add, Units.val_mul,
    mul_smul]
  exact congrArg _ hz

end Canon.MarkedSurface.IntegerLamination
