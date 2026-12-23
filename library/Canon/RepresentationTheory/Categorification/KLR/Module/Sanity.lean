import Canon.RepresentationTheory.Categorification.KLR.Module
import Canon.RepresentationTheory.QuantumGroup.ModifiedSLn.SignedSequence
import Mathlib.RingTheory.HahnSeries.Multiplication
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous

noncomputable section

open CategoryTheory CategoryTheory.Limits QuiverHecke

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- `ψ(1_i) = 1_i` for `i ∈ Seq`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
p. 9, prose.

Catalogue: qt-def-projective-modules-pi-and-ip-for-i-seqd. -/
theorem klrPsi_idem {m : ℕ} (i : Fin m → I) :
    G.klrPsi k m (Hull.gen _ m ∅ (.idem i)) = .op (Hull.gen _ m ∅ (.idem i)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `ψ(x_{a,i}) = x_{a,i}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
p. 9, prose.

Catalogue: qt-def-projective-modules-pi-and-ip-for-i-seqd. -/
theorem klrPsi_dot {m : ℕ} (a : Fin m) (i : Fin m → I) :
    G.klrPsi k m (Hull.gen _ m ∅ (.dot a i)) = .op (Hull.gen _ m ∅ (.dot a i)) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- `ψ(τ_{c,i}) = τ_{c,s_c i}`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
p. 9, prose.

Catalogue: qt-def-projective-modules-pi-and-ip-for-i-seqd. -/
theorem klrPsi_cross {m : ℕ} (c : Fin (m - 1)) (i : Fin m → I) :
    G.klrPsi k m (Hull.gen _ m ∅ (.cross c i)) = .op (Hull.gen _ m ∅ (.cross c (i ∘ sw c))) :=
  (RingQuot.liftAlgHom_mkAlgHom_apply k _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

/-- A letter `c` of the word of `w₀` (`youngLongestWord`) joins two strands of one block of `î`,
so `î ∘ s_c = î`.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*,
p. 27-28, prose.

Catalogue: qt-def-projective-modules-pi-and-ip-for-i-seqd. -/
theorem klrExpand_comp_sw (i : List (I × ℕ)) {c : Fin ((i.map Prod.snd).sum - 1)}
    (hc : c.1 ∈ KLR.youngLongestWord (i.map Prod.snd)) : KLR.expand i ∘ sw c = KLR.expand i := by
  have hl : ∀ j : List (I × ℕ), ∀ c ∈ KLR.youngLongestWord (j.map Prod.snd),
      (j.flatMap fun p => List.replicate p.2 p.1)[c]? =
        (j.flatMap fun p => List.replicate p.2 p.1)[c + 1]? := by
    intro j
    induction j with
    | nil => intro c hc; simp [KLR.youngLongestWord] at hc
    | cons p j ih =>
      intro c hc
      rw [List.map_cons, KLR.youngLongestWord, List.mem_append, List.mem_map] at hc
      rw [List.flatMap_cons]
      rcases hc with hc | ⟨c', hc', rfl⟩
      · obtain ⟨b, hb, hcb⟩ := List.mem_flatMap.1 hc
        rw [List.mem_range] at hb
        rw [List.mem_reverse, List.mem_range] at hcb
        rw [List.getElem?_append_left (by rw [List.length_replicate]; omega),
          List.getElem?_append_left (by rw [List.length_replicate]; omega),
          List.getElem?_replicate, List.getElem?_replicate, if_pos (by omega), if_pos (by omega)]
      · rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.getElem?_append_right (by rw [List.length_replicate]; omega),
          List.length_replicate, show p.2 + c' - p.2 = c' by omega,
          show p.2 + c' + 1 - p.2 = c' + 1 by omega]
        exact ih c' hc'
  have key (a : Fin (i.map Prod.snd).sum) :
      some (KLR.expand i a) = (i.flatMap fun p => List.replicate p.2 p.1)[a.1]? := by
    rw [KLR.expand, List.get_eq_getElem]
    exact (List.getElem?_eq_getElem _).symm
  have h : KLR.expand i (lft c) = KLR.expand i (rgt c) :=
    Option.some_injective _ (by rw [key, key]; exact hl i c.1 hc)
  funext x
  simp only [Function.comp_apply, sw]
  rcases eq_or_ne x (lft c) with rfl | h₁
  · rw [Equiv.swap_apply_left, h]
  rcases eq_or_ne x (rgt c) with rfl | h₂
  · rw [Equiv.swap_apply_right, h]
  · rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂]

end SimpleGraph

namespace SimpleGraph.KlrModuleSanity

universe u

variable {I : Type*} (G : SimpleGraph I)

section CommRing

variable (k : Type u) [CommRing k]

open scoped Classical in
/-- On at most one strand (no crossings), `1_j ↦ [j = s]`, `x_{a,j} ↦ 0`. -/
def evalOne {m : ℕ} (h : m - 1 = 0) (s : Fin m → I) : G.KlrHull k m →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .idem j => if j = s then 1 else 0
    | .dot _ _ => 0
    | .cross c _ => (Fin.cast h c).elim0, by
    rintro a b (h' | ⟨h', -⟩)
    · cases h' with
      | idem ν ν' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp_all
      | dot a ν => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero, zero_mul]
      | dot_comm a b ν => simp only [map_mul, FreeAlgebra.lift_ι_apply]
      | cross c _ => exact (Fin.cast h c).elim0
      | quad c _ => exact (Fin.cast h c).elim0
      | far c _ _ _ => exact (Fin.cast h c).elim0
      | braid c _ _ _ => exact (Fin.cast h c).elim0
      | mixed c _ _ => exact (Fin.cast h c).elim0
    · exact h'.elim⟩

open scoped Classical in
/-- The value of `evalOne` on `1_j`. -/
theorem evalOne_idem {m : ℕ} (h : m - 1 = 0) (s j : Fin m → I) :
    evalOne G k h s (Hull.gen _ _ ∅ (.idem j)) = if j = s then 1 else 0 := by
  rw [evalOne, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- `evalOne` kills the dots. -/
theorem evalOne_dot {m : ℕ} (h : m - 1 = 0) (s j : Fin m → I) (a : Fin m) :
    evalOne G k h s (Hull.gen _ _ ∅ (.dot a j)) = 0 := by
  rw [evalOne, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

open scoped Classical in
/-- On at most one strand, `1_j ↦ [j = s]`, `x_{a,j} ↦ [j = s] x` into `k[x]`. -/
def evalPoly {m : ℕ} (h : m - 1 = 0) (s : Fin m → I) : G.KlrHull k m →ₐ[k] MvPolynomial Unit k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .idem j => if j = s then 1 else 0
    | .dot _ j => if j = s then MvPolynomial.X () else 0
    | .cross c _ => (Fin.cast h c).elim0, by
    rintro a b (h' | ⟨h', -⟩)
    · cases h' with
      | idem ν ν' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp_all
      | dot a ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp
      | dot_comm a b ν => simp only [map_mul, FreeAlgebra.lift_ι_apply]
      | cross c _ => exact (Fin.cast h c).elim0
      | quad c _ => exact (Fin.cast h c).elim0
      | far c _ _ _ => exact (Fin.cast h c).elim0
      | braid c _ _ _ => exact (Fin.cast h c).elim0
      | mixed c _ _ => exact (Fin.cast h c).elim0
    · exact h'.elim⟩

open scoped Classical in
/-- The value of `evalPoly` on `1_j`. -/
theorem evalPoly_idem {m : ℕ} (h : m - 1 = 0) (s j : Fin m → I) :
    evalPoly G k h s (Hull.gen _ _ ∅ (.idem j)) = if j = s then 1 else 0 := by
  rw [evalPoly, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

open scoped Classical in
/-- The value of `evalPoly` on `x_{a,j}`. -/
theorem evalPoly_dot {m : ℕ} (h : m - 1 = 0) (s j : Fin m → I) (a : Fin m) :
    evalPoly G k h s (Hull.gen _ _ ∅ (.dot a j)) = if j = s then MvPolynomial.X () else 0 := by
  rw [evalPoly, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The constant term of `evalPoly` is `evalOne`. -/
theorem constantCoeff_evalPoly {m : ℕ} (h : m - 1 = 0) (s : Fin m → I) (b : G.KlrHull k m) :
    MvPolynomial.constantCoeff (evalPoly G k h s b) = evalOne G k h s b := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  induction b using FreeAlgebra.induction with
  | grade0 c => simp only [AlgHom.commutes, MvPolynomial.algebraMap_eq,
      MvPolynomial.constantCoeff_C, Algebra.algebraMap_self, RingHom.id_apply]
  | grade1 g =>
    cases g with
    | idem j =>
      change MvPolynomial.constantCoeff (evalPoly G k h s (Hull.gen _ _ ∅ (.idem j))) =
        evalOne G k h s (Hull.gen _ _ ∅ (.idem j))
      rw [evalPoly_idem, evalOne_idem]
      split_ifs <;> simp
    | dot a j =>
      change MvPolynomial.constantCoeff (evalPoly G k h s (Hull.gen _ _ ∅ (.dot a j))) =
        evalOne G k h s (Hull.gen _ _ ∅ (.dot a j))
      rw [evalPoly_dot, evalOne_dot]
      split_ifs <;> simp
    | cross c _ => exact (Fin.cast h c).elim0
  | mul a b ha hb => rw [map_mul, map_mul, map_mul, map_mul, ha, hb]
  | add a b ha hb => rw [map_add, map_add, map_add, map_add, ha, hb]

open scoped Classical in
/-- `1_j 1_{j'} = δ_{jj'} 1_j`. -/
theorem idem_mul_idem {m : ℕ} (j j' : Fin m → I) :
    (Hull.gen _ _ ∅ (.idem j) * Hull.gen _ _ ∅ (.idem j') : G.KlrHull k m) =
      if j = j' then Hull.gen _ _ ∅ (.idem j) else 0 := by
  have e : (Hull.gen _ _ ∅ (.idem j) * Hull.gen _ _ ∅ (.idem j') : G.KlrHull k m) =
      RingQuot.mkAlgHom k _ (if j = j' then FreeAlgebra.ι k (Gen.idem j) else 0) := by
    simp only [Hull.gen, ← map_mul]
    exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.idem _ _))
  rw [e]
  split_ifs <;> simp [Hull.gen]

/-- `x_{a,j} = 1_j x_{a,j} 1_j`. -/
theorem dot_eq_idem_mul {m : ℕ} (a : Fin m) (j : Fin m → I) :
    (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k m) =
      Hull.gen _ _ ∅ (.idem j) * Hull.gen _ _ ∅ (.dot a j) * Hull.gen _ _ ∅ (.idem j) := by
  simp only [Hull.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.dot a j))

/-- Dots on one label commute. -/
theorem dot_mul_dot {m : ℕ} (a b : Fin m) (j : Fin m → I) :
    (Hull.gen _ _ ∅ (.dot a j) * Hull.gen _ _ ∅ (.dot b j) : G.KlrHull k m) =
      Hull.gen _ _ ∅ (.dot b j) * Hull.gen _ _ ∅ (.dot a j) := by
  simp only [Hull.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.dot_comm a b j))

open scoped Classical in
/-- `x_{a,j} 1_{j'} = δ_{jj'} x_{a,j}`. -/
theorem dot_mul_idem {m : ℕ} (a : Fin m) (j j' : Fin m → I) :
    (Hull.gen _ _ ∅ (.dot a j) * Hull.gen _ _ ∅ (.idem j') : G.KlrHull k m) =
      if j = j' then Hull.gen _ _ ∅ (.dot a j) else 0 := by
  conv_lhs => rw [dot_eq_idem_mul]
  rw [mul_assoc, idem_mul_idem]
  split_ifs
  · rw [← dot_eq_idem_mul]
  · rw [mul_zero]

open scoped Classical in
/-- `1_{j'} x_{a,j} = δ_{j'j} x_{a,j}`. -/
theorem idem_mul_dot {m : ℕ} (a : Fin m) (j j' : Fin m → I) :
    (Hull.gen _ _ ∅ (.idem j') * Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k m) =
      if j' = j then Hull.gen _ _ ∅ (.dot a j) else 0 := by
  conv_lhs => rw [dot_eq_idem_mul]
  rw [← mul_assoc, ← mul_assoc, idem_mul_idem]
  split_ifs with h
  · rw [h, ← dot_eq_idem_mul]
  · rw [zero_mul, zero_mul]

open scoped Classical in
/-- On at most one strand the dots are central. -/
theorem dot_mul_comm {m : ℕ} (h : m - 1 = 0) (a : Fin m) (s : Fin m → I) (b : G.KlrHull k m) :
    Hull.gen _ _ ∅ (.dot a s) * b = b * Hull.gen _ _ ∅ (.dot a s) := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  induction b using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, Algebra.commutes]
  | grade1 g =>
    cases g with
    | idem j =>
      change _ * Hull.gen _ _ ∅ (.idem j) = Hull.gen _ _ ∅ (.idem j) * _
      rw [dot_mul_idem, idem_mul_dot]
      exact if_congr eq_comm rfl rfl
    | dot b j =>
      change _ * Hull.gen _ _ ∅ (.dot b j) = Hull.gen _ _ ∅ (.dot b j) * _
      by_cases hj : j = s
      · subst hj
        exact dot_mul_dot G k a b j
      · have e1 : (Hull.gen _ _ ∅ (.dot a s) : G.KlrHull k m) * Hull.gen _ _ ∅ (.idem s) =
            Hull.gen _ _ ∅ (.dot a s) := by rw [dot_mul_idem, if_pos rfl]
        have e2 : (Hull.gen _ _ ∅ (.dot b j) : G.KlrHull k m) * Hull.gen _ _ ∅ (.idem j) =
            Hull.gen _ _ ∅ (.dot b j) := by rw [dot_mul_idem, if_pos rfl]
        have l : (Hull.gen _ _ ∅ (.dot a s) : G.KlrHull k m) * Hull.gen _ _ ∅ (.dot b j) = 0 := by
          rw [← e1, mul_assoc, idem_mul_dot, if_neg (Ne.symm hj), mul_zero]
        have r : (Hull.gen _ _ ∅ (.dot b j) : G.KlrHull k m) * Hull.gen _ _ ∅ (.dot a s) = 0 := by
          rw [← e2, mul_assoc, idem_mul_dot, if_neg hj, mul_zero]
        rw [l, r]
    | cross c _ => exact (Fin.cast h c).elim0
  | mul a b ha hb => rw [map_mul, ← mul_assoc, ha, mul_assoc, hb, ← mul_assoc]
  | add a b ha hb => rw [map_add, mul_add, add_mul, ha, hb]

/-- `R(i)` lives on one strand. -/
theorem degree_single_sub_one (i : I) : (Finsupp.single i 1).degree - 1 = 0 := by
  rw [Finsupp.degree_single]

/-- `Seq(i) = {i}`. -/
theorem seq_single (i : I) : KLR.seq (Finsupp.single i 1).degree (Finsupp.single i 1) =
    {fun _ => i} := by
  ext j
  simp only [KLR.seq, Set.mem_ofPred_eq, Set.mem_singleton_iff, Finsupp.toMultiset_single,
    one_nsmul]
  constructor
  · intro h
    funext a
    have : j a ∈ Finset.univ.val.map j := Multiset.mem_map_of_mem _
      (show a ∈ (Finset.univ : Finset (Fin _)).val from Finset.mem_univ a)
    rw [h] at this
    simpa using this
  · rintro rfl
    rw [Multiset.map_const', Finset.card_val, Finset.card_univ, Fintype.card_fin,
      Finsupp.degree_single, Multiset.replicate_one]

/-- `1_ν = 1_i` for `ν = i`. -/
theorem klrUnit_single (i : I) :
    G.klrUnit k (Finsupp.single i 1) = Hull.gen _ _ ∅ (.idem fun _ => i) := by
  rw [klrUnit, seq_single, finsum_mem_singleton]

/-- On `ν` of at most one strand with `1_ν = 1_s`, a `k`-algebra `F` in degree `0`, `1_s`
acting by `1`, the dots by `0` (KL's `L(i)` for `F = k`; `𝔽_p` for `k = ℤ`). -/
def residueModule {ν : I →₀ ℕ} (h : ν.degree - 1 = 0) (s : Fin ν.degree → I)
    (hs : G.klrUnit k ν = Hull.gen _ _ ∅ (.idem s)) (F : Type u) [CommRing F] [Algebra k F] :
    G.GradedKlrModule.{u} k ν :=
  letI : Module (G.KlrHull k ν.degree) F :=
    Module.compHom F ((algebraMap k F).comp (evalOne G k h s).toRingHom)
  haveI : IsScalarTower k (G.KlrHull k ν.degree) F :=
    ⟨fun c a x => show algebraMap k F (evalOne G k h s (c • a)) * x =
      c • (algebraMap k F (evalOne G k h s a) * x) by
        rw [map_smul, smul_eq_mul, map_mul, Algebra.smul_def, mul_assoc]⟩
  { carrier := F
    grading := fun d => if d = 0 then ⊤ else ⊥
    isInternal := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨fun d => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
      by_cases hd : d = 0
      · subst hd
        exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
      · simp only [hd, if_false]
        exact disjoint_bot_left
    gen_smul_mem := fun g d x hx => by
      cases g with
      | idem j =>
        show algebraMap k F (evalOne G k h s (Hull.gen _ _ ∅ (.idem j))) * x ∈ _
        rw [← Algebra.smul_def]
        exact Submodule.smul_mem _ _ (by simpa [klrDegree] using hx)
      | dot a j =>
        show algebraMap k F (evalOne G k h s (Hull.gen _ _ ∅ (.dot a j))) * x ∈ _
        rw [evalOne_dot, map_zero, zero_mul]
        exact zero_mem _
      | cross c j => exact (Fin.cast h c).elim0
    klrUnit_smul := fun x => show algebraMap k F (evalOne G k h s (G.klrUnit k ν)) * x = x by
      rw [hs, evalOne_idem, if_pos rfl, map_one, one_mul] }

/-- The grading of `residueModule`. -/
theorem residueModule_grading {ν : I →₀ ℕ} (h : ν.degree - 1 = 0) (s : Fin ν.degree → I)
    (hs : G.klrUnit k ν = Hull.gen _ _ ∅ (.idem s)) (F : Type u) [CommRing F] [Algebra k F]
    (d : ℤ) : (residueModule G k h s hs F).grading d = if d = 0 then ⊤ else ⊥ :=
  rfl

/-- `residueModule` is cyclic over `k`, hence an object of `R(ν)-mod`, when `F` is a
quotient of `k`. -/
theorem residueModule_finite {ν : I →₀ ℕ} (h : ν.degree - 1 = 0) (s : Fin ν.degree → I)
    (hs : G.klrUnit k ν = Hull.gen _ _ ∅ (.idem s)) (F : Type u) [CommRing F] [Algebra k F]
    (hF : Function.Surjective (algebraMap k F)) :
    Module.Finite (G.KlrHull k ν.degree) (residueModule G k h s hs F).carrier := by
  have : Module.Finite k (residueModule G k h s hs F).carrier :=
    Module.Finite.of_surjective (Algebra.linearMap k F) hF
  exact Module.Finite.of_restrictScalars_finite k _ _

/-- On `ν` of at most one strand with `1_ν = 1_s`, a graded module on which the dots act
by `0` is acted on through `evalOne`. -/
theorem smul_eq_evalOne_smul_of_unit {ν : I →₀ ℕ} (h : ν.degree - 1 = 0) (s : Fin ν.degree → I)
    (hs : G.klrUnit k ν = Hull.gen _ _ ∅ (.idem s)) (Y : G.GradedKlrModule.{u} k ν)
    (hY : ∀ a (y : Y.carrier), (Hull.gen _ _ ∅ (.dot a s) : G.KlrHull k ν.degree) • y = 0)
    (b : G.KlrHull k ν.degree) (y : Y.carrier) : b • y = evalOne G k h s b • y := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  induction b using FreeAlgebra.induction generalizing y with
  | grade0 c => simp only [AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_self,
      RingHom.id_apply]
  | grade1 g =>
    cases g with
    | idem j =>
      change Hull.gen _ _ ∅ (.idem j) • y = evalOne G k h s (Hull.gen _ _ ∅ (.idem j)) • y
      rw [evalOne_idem]
      conv_lhs => rw [← Y.klrUnit_smul y, hs, smul_smul, idem_mul_idem]
      split_ifs with hj
      · rw [hj, ← hs, Y.klrUnit_smul, one_smul]
      · rw [zero_smul, zero_smul]
    | dot a j =>
      change Hull.gen _ _ ∅ (.dot a j) • y = evalOne G k h s (Hull.gen _ _ ∅ (.dot a j)) • y
      rw [evalOne_dot, zero_smul]
      by_cases hj : j = s
      · rw [hj]; exact hY a y
      · rw [← Y.klrUnit_smul y, hs, smul_smul, dot_mul_idem, if_neg hj, zero_smul]
    | cross c _ => exact (Fin.cast h c).elim0
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_smul, hb, smul_comm, ha, smul_smul, mul_comm]
  | add a b ha hb => rw [map_add, map_add, add_smul, add_smul, ha, hb]

/-- On `ν` of at most one strand with `1_ν = 1_s`, a field `F` that is
a quotient of `k`, in degree `0` with the dots acting by `0`, is a simple object of `R(ν)-mod`
(at `k = ℤ`: every `𝔽_p`). A mono `f : Y ⟶ F` makes the dots act by
`0` on `Y`, and each homogeneous `y ∈ ker f` spans a copy of `k{d}` killed by `f`. -/
theorem simple_residueModule {ν : I →₀ ℕ} (h : ν.degree - 1 = 0) (s : Fin ν.degree → I)
    (hs : G.klrUnit k ν = Hull.gen _ _ ∅ (.idem s)) (F : Type u) [Field F] [Algebra k F]
    (hF : Function.Surjective (algebraMap k F)) :
    Simple (C := G.KlrMod.{u} k ν)
      ⟨residueModule G k h s hs F, residueModule_finite G k h s hs F hF⟩ where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hf h0
      have h' := (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero)
      have h1 : (1 : F) = 0 := congrArg (fun g => g.hom.hom (1 : F)) h'
      exact one_ne_zero h1
    · intro hf
      have hdot : ∀ a (y : Y.obj.carrier),
          (Hull.gen _ _ ∅ (.dot a s) : G.KlrHull k ν.degree) • y = 0 := by
        intro a
        have key : ∀ z : Y.obj.carrier, f.hom.hom ((Hull.gen _ _ ∅ (.dot a s) :
            G.KlrHull k ν.degree) • z) = 0 := fun z => by
          rw [LinearMap.map_smul]
          show algebraMap k F (evalOne G k h s (Hull.gen _ _ ∅ (.dot a s))) * _ = 0
          rw [evalOne_dot, map_zero]
          exact zero_mul (M₀ := F) _
        let m : (⟨Y.obj.shift 2, Y.property⟩ : G.KlrMod.{u} k ν) ⟶ Y :=
          ObjectProperty.homMk ⟨{
            toFun := fun y => (Hull.gen _ _ ∅ (.dot a s) : G.KlrHull k ν.degree) • y
            map_add' := smul_add _
            map_smul' := fun b y => (smul_smul _ _ _).trans ((congrArg (· • y)
              (dot_mul_comm G k h a s b)).trans (mul_smul _ _ _)) },
            fun d y hy => by
              have := Y.obj.gen_smul_mem (.dot a s) (d - 2) y hy
              have e : d - 2 + G.klrDegree (Gen.dot a s) = d := by
                simp [klrDegree]
              rw [e] at this
              exact this⟩
        have hm : m ≫ f = 0 ≫ f := by
          refine ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun y => ?_))
          exact (key y).trans (map_zero f.hom.hom).symm
        intro y
        exact congrArg (fun g => g.hom.hom y) ((cancel_mono f).1 hm)
      have hk : Function.Surjective (algebraMap k k) := fun c =>
        ⟨c, by rw [Algebra.algebraMap_self, RingHom.id_apply]⟩
      have hker : ∀ d (y : Y.obj.carrier), y ∈ Y.obj.grading d → f.hom.hom y = 0 → y = 0 := by
        intro d y hy hfy
        let g : (⟨(residueModule G k h s hs k).shift d, residueModule_finite G k h s hs k hk⟩ :
            G.KlrMod.{u} k ν) ⟶ Y :=
          ObjectProperty.homMk ⟨{
            toFun := fun c => @id k c • y
            map_add' := fun c c' => add_smul (@id k c) (@id k c') y
            map_smul' := fun b c => by
              show (algebraMap k k (evalOne G k h s b) * @id k c) • y = b • (@id k c • y)
              rw [smul_eq_evalOne_smul_of_unit G k h s hs Y.obj hdot b, Algebra.algebraMap_self,
                RingHom.id_apply, mul_smul] },
            fun e c hc => by
              by_cases he : e = d
              · subst he; exact Submodule.smul_mem _ _ hy
              · have hc' : c ∈ (residueModule G k h s hs k).grading (e - d) := hc
                rw [residueModule_grading, if_neg (sub_ne_zero.2 he)] at hc'
                have hc0 : @id k c = 0 := (Submodule.mem_bot k).1 hc'
                show @id k c • y ∈ _
                rw [hc0, zero_smul]
                exact zero_mem _⟩
        have hg : g ≫ f = 0 ≫ f := by
          refine ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun c => ?_))
          show f.hom.hom (@id k c • y) = f.hom.hom 0
          rw [map_zero, LinearMap.map_smul_of_tower, hfy, smul_zero]
        have h1 : (1 : k) • y = 0 := congrArg (fun g => g.hom.hom (1 : k)) ((cancel_mono f).1 hg)
        rwa [one_smul] at h1
      have hY0 : ∀ y : Y.obj.carrier, y ∈ Y.obj.grading 0 := by
        have hle : ∀ d, Y.obj.grading d ≤ Y.obj.grading 0 := by
          intro d y hy
          by_cases hd : d = 0
          · rwa [hd] at hy
          · have h1 := f.hom.map_mem d y hy
            rw [residueModule_grading, if_neg hd] at h1
            rw [hker d y hy ((Submodule.mem_bot k).1 h1)]
            exact zero_mem _
        intro y
        have : y ∈ ⨆ d, Y.obj.grading d := by
          rw [Y.obj.isInternal.submodule_iSup_eq_top]; trivial
        exact iSup_le hle this
      have hinj : Function.Injective f.hom.hom := by
        intro y y' hyy
        rw [← sub_eq_zero]
        exact hker 0 _ (hY0 _) (by rw [map_sub, hyy, sub_self])
      obtain ⟨y₀, hy₀⟩ : ∃ y, f.hom.hom y ≠ 0 := by
        by_contra h'
        push Not at h'
        exact hf (ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun y => h' y)))
      have hsurj : Function.Surjective f.hom.hom := fun c => by
        obtain ⟨r, hr⟩ := hF (@id F c / @id F (f.hom.hom y₀))
        refine ⟨r • y₀, ?_⟩
        rw [LinearMap.map_smul_of_tower]
        show r • @id F (f.hom.hom y₀) = @id F c
        rw [Algebra.smul_def, hr]
        exact div_mul_cancel₀ _ hy₀
      let e := LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩
      refine ⟨⟨ObjectProperty.homMk ⟨e.symm.toLinearMap, fun d c hc => ?_⟩, ?_, ?_⟩⟩
      · by_cases hd : d = 0
        · subst hd; exact hY0 _
        · rw [residueModule_grading, if_neg hd] at hc
          rw [(Submodule.mem_bot k).1 hc, map_zero]
          exact zero_mem _
      · exact ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun y =>
          e.symm_apply_apply y))
      · exact ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun c =>
          e.apply_symm_apply c))

/-- `1_0 = 1_{()}` in `R(0) = k` (no strands). -/
theorem klrUnit_zero : G.klrUnit k 0 =
    Hull.gen _ _ ∅ (.idem fun a => (Fin.cast (map_zero (Finsupp.degree (σ := I))) a).elim0) := by
  have hseq : KLR.seq (I := I) (0 : I →₀ ℕ).degree 0 =
      {fun a => (Fin.cast (map_zero (Finsupp.degree (σ := I))) a).elim0} := by
    have he : IsEmpty (Fin (0 : I →₀ ℕ).degree) :=
      ⟨fun a => (Fin.cast (map_zero (Finsupp.degree (σ := I))) a).elim0⟩
    ext j
    rw [Set.mem_singleton_iff]
    constructor
    · intro _
      funext a
      exact he.elim a
    · rintro rfl
      simp only [KLR.seq, Set.mem_ofPred_eq, Finsupp.toMultiset_zero]
      rw [Finset.univ_eq_empty_iff.2 he]
      rfl
  rw [klrUnit, hseq, finsum_mem_singleton]

/-- `algebraMap K K` is onto. -/
theorem algebraMap_self_surjective (K : Type u) [CommRing K] :
    Function.Surjective (algebraMap K K) := fun c =>
  ⟨c, by rw [Algebra.algebraMap_self, RingHom.id_apply]⟩

/-- Non-degenerate case: over a field `K`, `K` in degree `0` is a simple object of `R(0)-mod`,
so the degenerate fibre `B′_0` carries the label of `k` as the simple `R(0)`-module. -/
theorem simple_residueModule_zero (K : Type u) [Field K] :
    Simple (C := G.KlrMod.{u} K 0) ⟨residueModule G K (by simp) _ (klrUnit_zero G K) K,
      residueModule_finite G K _ _ _ K (algebraMap_self_surjective K)⟩ :=
  simple_residueModule G K _ _ _ K (algebraMap_self_surjective K)

/-- The cardinality of the carrier, constant on each label of `B′` (an isomorphism to a
shift is a bijection of carriers). -/
def labelCard (x : G.KlrSimpleLabels.{u} k) : ℕ :=
  Quot.lift (fun M => Nat.card M.1.obj.carrier) (fun _ _ ⟨_, ⟨e⟩⟩ => Nat.card_congr
    { toFun := fun x => e.hom.hom.hom x
      invFun := fun x => e.inv.hom.hom x
      left_inv := fun x => congrArg (fun g => g.hom.hom x) e.hom_inv_id
      right_inv := fun x => congrArg (fun g => g.hom.hom x) e.inv_hom_id }) x.2

/-- `algebraMap ℤ (ZMod p)` is onto. -/
theorem algebraMap_int_zmod_surjective (p : ℕ) :
    Function.Surjective (algebraMap ℤ (ZMod p)) := fun c => by
  obtain ⟨r, rfl⟩ := ZMod.intCast_surjective c
  exact ⟨r, eq_intCast _ r⟩

/-- `𝔽_p` over `ℤ` (degree `0`, `1_0` acting by `1`, the dot by `0`), an object of
`R(α₀)_ℤ-mod` for the Dynkin graph `A₂` (`⊤` on `Fin 2`). -/
abbrev residueModuleA₂ (p : ℕ) :
    (⊤ : SimpleGraph (Fin 2)).KlrMod.{0} ℤ (Finsupp.single 0 1) :=
  ⟨residueModule _ ℤ (degree_single_sub_one 0) _ (klrUnit_single _ ℤ 0) (ZMod p),
    residueModule_finite _ ℤ _ _ _ (ZMod p) (algebraMap_int_zmod_surjective p)⟩

/-- `𝔽_p` is simple in `R(α₀)_ℤ-mod`. -/
theorem simple_residueModuleA₂ (p : ℕ) [Fact p.Prime] : Simple (residueModuleA₂ p) :=
  simple_residueModule _ ℤ _ _ _ (ZMod p) (algebraMap_int_zmod_surjective p)

/-- Sanity (non-degenerate): `B′` does not collapse its fibres: over `k = ℤ`, `𝔽₂` and `𝔽₃` are
simple objects of `R(α₀)-mod` for `A₂` with different labels in `B′_{α₀}` (separated by the
cardinality of the carrier, which isomorphism and shift preserve). -/
theorem klrSimpleLabels_zmod_two_ne_three :
    (⟨Finsupp.single 0 1, Quot.mk _ ⟨residueModuleA₂ 2, simple_residueModuleA₂ 2⟩⟩ :
      (⊤ : SimpleGraph (Fin 2)).KlrSimpleLabels.{0} ℤ) ≠
      ⟨Finsupp.single 0 1, Quot.mk _ ⟨residueModuleA₂ 3, simple_residueModuleA₂ 3⟩⟩ := fun he => by
  have h := congrArg (labelCard _ ℤ) he
  change Nat.card (ZMod 2) = Nat.card (ZMod 3) at h
  rw [Nat.card_zmod, Nat.card_zmod] at h
  omega

end CommRing

variable (k : Type u) [Field k]

/-- KL's `L(i)`, the field `k` in degree `0`, `1_i` acting by `1`, `x` by `0`. -/
def trivialModule (i : I) : G.GradedKlrModule.{u} k (Finsupp.single i 1) :=
  letI : Module (G.KlrHull k (Finsupp.single i 1).degree) k :=
    Module.compHom k (evalOne G k (degree_single_sub_one i) fun _ => i).toRingHom
  haveI : IsScalarTower k (G.KlrHull k (Finsupp.single i 1).degree) k :=
    ⟨fun c a x => show evalOne G k (degree_single_sub_one i) (fun _ => i) (c • a) * x =
      c * (evalOne G k (degree_single_sub_one i) (fun _ => i) a * x) by
        rw [map_smul, smul_eq_mul, mul_assoc]⟩
  { carrier := k
    grading := fun d => if d = 0 then ⊤ else ⊥
    isInternal := by
      rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
      refine ⟨fun d => ?_, eq_top_iff.2 (le_iSup_of_le 0 (by simp))⟩
      by_cases hd : d = 0
      · subst hd
        exact disjoint_bot_right.mono_right (iSup₂_le fun j hj => by simp [hj])
      · simp only [hd, if_false]
        exact disjoint_bot_left
    gen_smul_mem := fun g d x hx => by
      cases g with
      | idem j => exact Submodule.smul_mem _ (evalOne G k (degree_single_sub_one i) (fun _ => i)
          (Hull.gen _ _ ∅ (.idem j))) (by simpa [klrDegree] using hx)
      | dot a j =>
        show evalOne G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.dot a j)) * x ∈ _
        rw [evalOne_dot, zero_mul]
        exact zero_mem _
      | cross c j => exact (Fin.cast (degree_single_sub_one i) c).elim0
    klrUnit_smul := fun x => show evalOne G k (degree_single_sub_one i) (fun _ => i)
        (G.klrUnit k _) * x = x by
      rw [klrUnit_single, evalOne_idem, if_pos rfl, one_mul] }

/-- The grading of `L(i)`. -/
theorem trivialModule_grading (i : I) (d : ℤ) :
    (trivialModule G k i).grading d = if d = 0 then ⊤ else ⊥ :=
  rfl

/-- `R(i) ≅ k[x]` acting on `k[x]` (`1_i ↦ 1`, `x ↦ x`), `x^n` in degree `2n`. -/
def polyModule (i : I) : G.GradedKlrModule.{u} k (Finsupp.single i 1) :=
  letI : Module (G.KlrHull k (Finsupp.single i 1).degree) (MvPolynomial Unit k) :=
    Module.compHom _ (evalPoly G k (degree_single_sub_one i) fun _ => i).toRingHom
  haveI : IsScalarTower k (G.KlrHull k (Finsupp.single i 1).degree) (MvPolynomial Unit k) :=
    ⟨fun c a x => show evalPoly G k (degree_single_sub_one i) (fun _ => i) (c • a) * x =
      c • (evalPoly G k (degree_single_sub_one i) (fun _ => i) a * x) by
        rw [map_smul, smul_mul_assoc]⟩
  { carrier := MvPolynomial Unit k
    grading := MvPolynomial.weightedHomogeneousSubmodule k fun _ : Unit => (2 : ℤ)
    isInternal := by
      classical
      have := MvPolynomial.weightedDecomposition (R := k) (w := fun _ : Unit => (2 : ℤ))
      exact DirectSum.Decomposition.isInternal
        (ℳ := MvPolynomial.weightedHomogeneousSubmodule k fun _ : Unit => (2 : ℤ))
    gen_smul_mem := fun g d x hx => by
      rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hx ⊢
      cases g with
      | idem j =>
        show (evalPoly G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.idem j))) *
          x |>.IsWeightedHomogeneous _ _
        rw [evalPoly_idem]
        simp only [klrDegree, add_zero]
        split_ifs
        · rwa [one_mul]
        · rw [zero_mul]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
      | dot a j =>
        show (evalPoly G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.dot a j))) *
          x |>.IsWeightedHomogeneous _ _
        rw [evalPoly_dot]
        simp only [klrDegree, if_true]
        split_ifs
        · rw [add_comm]
          exact (MvPolynomial.isWeightedHomogeneous_X k _ ()).mul hx
        · rw [zero_mul]; exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
      | cross c j => exact (Fin.cast (degree_single_sub_one i) c).elim0
    klrUnit_smul := fun x => show evalPoly G k (degree_single_sub_one i) (fun _ => i)
        (G.klrUnit k _) * x = x by
      rw [klrUnit_single, evalPoly_idem, if_pos rfl, one_mul] }

/-- The hull acts on `k[x]` through `evalPoly`. -/
theorem polyModule_smul (i : I) (b : G.KlrHull k (Finsupp.single i 1).degree)
    (p : (polyModule G k i).carrier) :
    b • p = evalPoly G k (degree_single_sub_one i) (fun _ => i) b * @id (MvPolynomial Unit k) p :=
  rfl

/-- `x ·`, the action of the dot on `k[x]`, a module map of degree `2`. -/
def polyDotMul (i : I) :
    (polyModule G k i).carrier →ₗ[G.KlrHull k (Finsupp.single i 1).degree]
      (polyModule G k i).carrier where
  toFun p := MvPolynomial.X () * @id (MvPolynomial Unit k) p
  map_add' p q := mul_add (MvPolynomial.X ()) (@id (MvPolynomial Unit k) p) (@id _ q)
  map_smul' b p := mul_left_comm (MvPolynomial.X ())
    (evalPoly G k (degree_single_sub_one i) (fun _ => i) b) (@id (MvPolynomial Unit k) p)

/-- The surjection `k[x] → L(i)`, `p ↦ p(0)`. -/
def polyToTrivial (i : I) : polyModule G k i ⟶ trivialModule G k i :=
  ⟨{ toFun := fun p => (MvPolynomial.constantCoeff (show MvPolynomial Unit k from p) : k)
     map_add' := fun p q => map_add (MvPolynomial.constantCoeff (R := k) (σ := Unit))
       (show MvPolynomial Unit k from p) (show MvPolynomial Unit k from q)
     map_smul' := fun b p => by
       show MvPolynomial.constantCoeff (evalPoly G k (degree_single_sub_one i) (fun _ => i) b *
         (show MvPolynomial Unit k from p)) = evalOne G k (degree_single_sub_one i) (fun _ => i) b *
           MvPolynomial.constantCoeff (show MvPolynomial Unit k from p)
       rw [map_mul, constantCoeff_evalPoly] },
   fun d p hp => by
    rw [trivialModule_grading]
    split_ifs with hd
    · exact Submodule.mem_top
    · refine (Submodule.mem_bot k).2 ?_
      have hp : MvPolynomial.IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ))
          (show MvPolynomial Unit k from p) d :=
        (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hp
      show MvPolynomial.constantCoeff (show MvPolynomial Unit k from p) = 0
      by_contra hc
      rw [MvPolynomial.constantCoeff_eq] at hc
      exact hd ((hp hc).symm.trans (map_zero _))⟩

/-- `polyToTrivial` is the constant term. -/
theorem polyToTrivial_apply (i : I) (p : MvPolynomial Unit k) :
    (polyToTrivial G k i).hom p = (MvPolynomial.constantCoeff p : k) :=
  rfl

/-- `evalPoly` is onto `k[x]`. -/
theorem evalPoly_surjective (i : I) :
    Function.Surjective (evalPoly G k (degree_single_sub_one i) fun _ => i) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨algebraMap k _ a, by rw [AlgHom.commutes, MvPolynomial.algebraMap_eq]⟩
  | add p q hp hq =>
    obtain ⟨b, rfl⟩ := hp
    obtain ⟨c, rfl⟩ := hq
    exact ⟨b + c, map_add _ _ _⟩
  | mul_X p u hp =>
    obtain ⟨b, rfl⟩ := hp
    exact ⟨b * Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ fun _ => i), by
      rw [map_mul, evalPoly_dot, if_pos rfl]⟩

/-- A graded `R(i)`-module on which the dots act by `0` is acted on through `evalOne`. -/
theorem smul_eq_evalOne_smul (i : I) (Y : G.GradedKlrModule.{u} k (Finsupp.single i 1))
    (hY : ∀ a (y : Y.carrier),
      (Hull.gen _ _ ∅ (.dot a fun _ => i) : G.KlrHull k (Finsupp.single i 1).degree) • y = 0)
    (b : G.KlrHull k (Finsupp.single i 1).degree) (y : Y.carrier) :
    b • y = evalOne G k (degree_single_sub_one i) (fun _ => i) b • y := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  induction b using FreeAlgebra.induction generalizing y with
  | grade0 c => simp only [AlgHom.commutes, algebraMap_smul, Algebra.algebraMap_self,
      RingHom.id_apply]
  | grade1 g =>
    cases g with
    | idem j =>
      change Hull.gen _ _ ∅ (.idem j) • y =
        evalOne G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.idem j)) • y
      rw [evalOne_idem]
      conv_lhs => rw [← Y.klrUnit_smul y, klrUnit_single, smul_smul, idem_mul_idem]
      split_ifs with hj
      · rw [hj, ← klrUnit_single G k i, Y.klrUnit_smul, one_smul]
      · rw [zero_smul, zero_smul]
    | dot a j =>
      change Hull.gen _ _ ∅ (.dot a j) • y =
        evalOne G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.dot a j)) • y
      rw [evalOne_dot, zero_smul]
      by_cases hj : j = fun _ => i
      · rw [hj]; exact hY a y
      · rw [← Y.klrUnit_smul y, klrUnit_single, smul_smul, dot_mul_idem, if_neg hj, zero_smul]
    | cross c _ => exact (Fin.cast (degree_single_sub_one i) c).elim0
  | mul a b ha hb =>
    rw [map_mul, map_mul, mul_smul, hb, smul_comm, ha, smul_smul, mul_comm]
  | add a b ha hb => rw [map_add, map_add, add_smul, add_smul, ha, hb]

/-- The dot `x_{0,i}` of `R(i)`. -/
abbrev dotOne (i : I) : G.KlrHull k (Finsupp.single i 1).degree :=
  Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ fun _ => i)

/-- `p ↦ p(x_{0,i})`, `k[x] → R(i)` (the dot is central on one strand). -/
def polyLift (i : I) : MvPolynomial Unit k →ₐ[k] G.KlrHull k (Finsupp.single i 1).degree :=
  (Polynomial.aeval (dotOne G k i)).comp (MvPolynomial.uniqueAlgEquiv k Unit).toAlgHom

/-- `polyLift` sends `x` to the dot. -/
theorem polyLift_X (i : I) : polyLift G k i (MvPolynomial.X ()) = dotOne G k i := by
  simp [polyLift]

/-- The values of `polyLift` are central. -/
theorem polyLift_commute (i : I) (p : MvPolynomial Unit k)
    (b : G.KlrHull k (Finsupp.single i 1).degree) : Commute (polyLift G k i p) b := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [← MvPolynomial.algebraMap_eq, AlgHom.commutes]; exact Algebra.commutes' a b
  | add p q hp hq => rw [map_add]; exact hp.add_left hq
  | mul_X p _ hp =>
    rw [map_mul, polyLift_X]
    exact hp.mul_left (dot_mul_comm G k (degree_single_sub_one i) _ _ b)

/-- `evalPoly ∘ polyLift = id`. -/
theorem evalPoly_polyLift (i : I) (p : MvPolynomial Unit k) :
    evalPoly G k (degree_single_sub_one i) (fun _ => i) (polyLift G k i p) = p := by
  have : (evalPoly G k (degree_single_sub_one i) fun _ => i).comp (polyLift G k i) =
      AlgHom.id k _ := MvPolynomial.algHom_ext fun u => by
    rw [AlgHom.comp_apply, polyLift_X, evalPoly_dot, if_pos rfl, AlgHom.id_apply]
  exact AlgHom.congr_fun this p

/-- On `R(i) 1_i`, every `b` acts as the polynomial `evalPoly b` in the dot. -/
theorem mul_idem_eq_polyLift (i : I) (b : G.KlrHull k (Finsupp.single i 1).degree) :
    b * Hull.gen _ _ ∅ (.idem fun _ => i) = polyLift G k i
      (evalPoly G k (degree_single_sub_one i) (fun _ => i) b) *
        Hull.gen _ _ ∅ (.idem fun _ => i) := by
  obtain ⟨b, rfl⟩ := RingQuot.mkAlgHom_surjective k _ b
  induction b using FreeAlgebra.induction with
  | grade0 c => rw [AlgHom.commutes, AlgHom.commutes, AlgHom.commutes]
  | grade1 g =>
    cases g with
    | idem j =>
      change Hull.gen _ _ ∅ (.idem j) * _ =
        polyLift G k i (evalPoly G k _ _ (Hull.gen _ _ ∅ (.idem j))) * _
      rw [evalPoly_idem, idem_mul_idem]
      split_ifs with hj
      · rw [hj, map_one, one_mul]
      · rw [map_zero, zero_mul]
    | dot a j =>
      change Hull.gen _ _ ∅ (.dot a j) * _ =
        polyLift G k i (evalPoly G k _ _ (Hull.gen _ _ ∅ (.dot a j))) * _
      rw [evalPoly_dot, dot_mul_idem]
      split_ifs with hj
      · have ha : a = ⟨0, by simp⟩ := Fin.ext (by have := a.2; simp at this; omega)
        rw [polyLift_X, dot_mul_idem, if_pos rfl, hj, ha]
      · rw [map_zero, zero_mul]
    | cross c _ => exact (Fin.cast (degree_single_sub_one i) c).elim0
  | mul a b ha hb =>
    rw [map_mul, mul_assoc, hb, ← mul_assoc, ← (polyLift_commute G k i _ _).eq, mul_assoc, ha,
      map_mul, map_mul, ← mul_assoc, (polyLift_commute G k i _ _).eq]
  | add a b ha hb => rw [map_add, add_mul, ha, hb, map_add, map_add, add_mul]

/-- On a graded `R(i)`-module every `b` acts as the polynomial `evalPoly b` in the dot. -/
theorem smul_eq_polyLift_smul (i : I) (Y : G.GradedKlrModule.{u} k (Finsupp.single i 1))
    (b : G.KlrHull k (Finsupp.single i 1).degree) (y : Y.carrier) :
    b • y = polyLift G k i (evalPoly G k (degree_single_sub_one i) (fun _ => i) b) • y := by
  rw [← Y.klrUnit_smul y, klrUnit_single, smul_smul, smul_smul, mul_idem_eq_polyLift]

/-- A `k`-linear map out of `k[x]` sending `x^n` into degree `2n` sends the polynomials of
weighted degree `d` into degree `d`. -/
theorem map_mem_of_mem_weightedHomogeneousSubmodule {T : Type*} [AddCommGroup T] [Module k T]
    (F : MvPolynomial Unit k →ₗ[k] T) (S : ℤ → Submodule k T)
    (hF : ∀ n : ℕ, F (MvPolynomial.X () ^ n) ∈ S (2 * n)) {d : ℤ} {p : MvPolynomial Unit k}
    (hp : p ∈ MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Unit => (2 : ℤ)) d) :
    F p ∈ S d := by
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
  rw [← MvPolynomial.support_sum_monomial_coeff p, map_sum]
  refine Submodule.sum_mem _ fun m hm => ?_
  have hw := hp (MvPolynomial.mem_support_iff.1 hm)
  rw [Finsupp.unique_single m] at hw ⊢
  rw [Finsupp.weight_single, nsmul_eq_mul] at hw
  rw [← mul_one (MvPolynomial.coeff _ p), ← smul_eq_mul, ← MvPolynomial.smul_monomial,
    ← MvPolynomial.X_pow_eq_monomial, map_smul, ← hw, mul_comm]
  exact Submodule.smul_mem _ _ (hF _)

/-- `x^n 1_i ∈ R_{2n}`. -/
theorem dotOne_pow_mul_idem_mem (i : I) (n : ℕ) :
    dotOne G k i ^ n * Hull.gen _ _ ∅ (.idem fun _ => i) ∈
      G.klrGradedPart k (Finsupp.single i 1).degree (2 * n) := by
  refine Submodule.subset_span ⟨List.replicate n (.dot ⟨0, by simp⟩ fun _ => i) ++
    [.idem fun _ => i], ?_, ?_⟩
  · simp [klrDegree, mul_comm]
  · simp [List.prod_replicate]

/-- `P_i → R(i)`, `p ↦ p(x_{0,i}) 1_i` on the model `k[x]` of `R(i)`. -/
def polyToHull (i : I) :
    (polyModule G k i).carrier →ₗ[G.KlrHull k (Finsupp.single i 1).degree]
      G.KlrHull k (Finsupp.single i 1).degree where
  toFun p := polyLift G k i p * Hull.gen _ _ ∅ (.idem fun _ => i)
  map_add' p q := by
    show polyLift G k i (@id (MvPolynomial Unit k) p + @id (MvPolynomial Unit k) q) * _ =
      polyLift G k i (@id (MvPolynomial Unit k) p) * _ +
        polyLift G k i (@id (MvPolynomial Unit k) q) * _
    rw [map_add, add_mul]
  map_smul' b p := by
    show polyLift G k i (evalPoly G k (degree_single_sub_one i) (fun _ => i) b *
      @id (MvPolynomial Unit k) p) * _ = b * (polyLift G k i (@id (MvPolynomial Unit k) p) * _)
    rw [map_mul, mul_assoc, (polyLift_commute G k i (@id (MvPolynomial Unit k) p) _).eq,
      ← mul_assoc, ← mul_assoc, mul_idem_eq_polyLift G k i b]

/-- `evalPoly` sends a word of degree `d` to a polynomial of weighted degree `d`. -/
theorem evalPoly_prod_isWeightedHomogeneous {m : ℕ} (h : m - 1 = 0) (s : Fin m → I)
    (l : List (Gen I m)) :
    ((evalPoly G k h s) (l.map (Hull.gen _ m ∅)).prod).IsWeightedHomogeneous
      (fun _ : Unit => (2 : ℤ)) (l.map G.klrDegree).sum := by
  induction l with
  | nil => simpa using MvPolynomial.isWeightedHomogeneous_one k _
  | cons g l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, List.map_cons, List.sum_cons]
    refine MvPolynomial.IsWeightedHomogeneous.mul ?_ ih
    cases g with
    | idem j =>
      rw [evalPoly_idem]
      split_ifs
      · simpa [klrDegree] using MvPolynomial.isWeightedHomogeneous_one k _
      · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    | dot a j =>
      rw [evalPoly_dot]
      split_ifs
      · simpa [klrDegree] using MvPolynomial.isWeightedHomogeneous_X k _ ()
      · exact MvPolynomial.isWeightedHomogeneous_zero _ _ _
    | cross c _ => exact (Fin.cast h c).elim0

/-- `1 ∈ k[x]` is not of weighted degree `d ≠ 0`. -/
theorem one_not_mem_weightedHomogeneousSubmodule {d : ℤ} (hd : d ≠ 0) :
    (1 : MvPolynomial Unit k) ∉
      MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Unit => (2 : ℤ)) d := by
  intro h
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at h
  have := h (show MvPolynomial.coeff 0 (1 : MvPolynomial Unit k) ≠ 0 by simp)
  rw [map_zero] at this
  exact hd this.symm

/-- `deg x = 2`, `deg δ_{ii} = -2`, `deg δ_{ij} = 1` on an edge. -/
theorem klrDegree_values :
    (⊤ : SimpleGraph (Fin 2)).klrDegree (Gen.dot (0 : Fin 2) ![0, 1]) = 2 ∧
    (⊤ : SimpleGraph (Fin 2)).klrDegree (Gen.cross (⟨0, by decide⟩ : Fin (2 - 1)) ![0, 0]) = -2 ∧
    (⊤ : SimpleGraph (Fin 2)).klrDegree (Gen.cross (⟨0, by decide⟩ : Fin (2 - 1)) ![0, 1]) = 1 := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [klrDegree, lft, rgt]

/-- Sanity (characterisation): the idempotents `1_j` have degree `0`. -/
theorem idem_mem_klrGradedPart_zero {m : ℕ} (j : Fin m → I) :
    (Hull.gen _ _ ∅ (.idem j) : G.KlrHull k m) ∈ G.klrGradedPart k m 0 :=
  Submodule.subset_span ⟨[.idem j], by simp [klrDegree], by simp⟩

/-- Sanity (characterisation): the dots `x_{a,j}` have degree `2`. -/
theorem dot_mem_klrGradedPart_two {m : ℕ} (a : Fin m) (j : Fin m → I) :
    (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k m) ∈ G.klrGradedPart k m 2 :=
  Submodule.subset_span ⟨[.dot a j], by simp [klrDegree], by simp⟩

/-- Sanity (characterisation): on at most one strand, `evalPoly` maps `R_d` into the polynomials
of weighted degree `d` (`deg x = 2`). -/
theorem evalPoly_mem_weightedHomogeneousSubmodule {m : ℕ} (h : m - 1 = 0) (s : Fin m → I)
    {d : ℤ} {b : G.KlrHull k m} (hb : b ∈ G.klrGradedPart k m d) :
    evalPoly G k h s b ∈
      MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Unit => (2 : ℤ)) d := by
  induction hb using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨l, hl, rfl⟩ := hx
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule, ← hl]
    exact evalPoly_prod_isWeightedHomogeneous G k h s l
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx

/-- Sanity (non-instance): on one strand `1_s ∉ R_d` for `d ≠ 0` (e.g. `1_i ∉ R(1)_1`). -/
theorem idem_not_mem_klrGradedPart {m : ℕ} (h : m - 1 = 0) (s : Fin m → I) {d : ℤ} (hd : d ≠ 0) :
    (Hull.gen _ _ ∅ (.idem s) : G.KlrHull k m) ∉ G.klrGradedPart k m d := fun hs => by
  have := evalPoly_mem_weightedHomogeneousSubmodule G k h s hs
  rw [evalPoly_idem, if_pos rfl] at this
  exact one_not_mem_weightedHomogeneousSubmodule k hd this

open scoped Classical in
/-- Non-instance: `1_i` kills every `R(j)`-module, `i ≠ j` (the hull acts through
`R(ν)`). -/
theorem idem_smul_eq_zero {i j : I} (hij : i ≠ j)
    (M : G.GradedKlrModule.{u} k (Finsupp.single j 1)) (x : M.carrier) :
    (Hull.gen _ _ ∅ (.idem fun _ => i) : G.KlrHull k (Finsupp.single j 1).degree) • x = 0 := by
  have e : (Hull.gen _ _ ∅ (.idem fun _ => i) * Hull.gen _ _ ∅ (.idem fun _ => j) :
      G.KlrHull k (Finsupp.single j 1).degree) = RingQuot.mkAlgHom k _
        (if (fun _ => i : Fin (Finsupp.single j 1).degree → I) = fun _ => j then
          FreeAlgebra.ι k (Gen.idem fun _ => i) else 0) := by
    simp only [Hull.gen, ← map_mul]
    exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.idem _ _))
  rw [if_neg (fun h => hij (congrFun h ⟨0, by rw [Finsupp.degree_single]; exact one_pos⟩)),
    map_zero] at e
  rw [← M.klrUnit_smul x, klrUnit_single, ← mul_smul, e, zero_smul]

/-- Sanity (non-instance): there is no nonzero morphism `L(i) → L(i){1}` (morphisms keep degree). -/
theorem hom_trivialModule_shift_eq_zero (i : I)
    (f : trivialModule G k i ⟶ (trivialModule G k i).shift 1) : f = 0 := by
  refine GradedKlrModule.Hom.ext (LinearMap.ext fun x => ?_)
  have hx : x ∈ (trivialModule G k i).grading 0 := by
    simp [trivialModule]
    exact Submodule.mem_top
  have h1 := f.map_mem 0 x hx
  simp [GradedKlrModule.shift, trivialModule] at h1
  exact (Submodule.mem_bot k).1 h1

/-- Characterisation: `N{a}_{d+a} = N_d`: the shift moves the grading up by `a`. -/
theorem mem_shift_grading {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) (a d : ℤ) (x : M.carrier) :
    x ∈ (M.shift a).grading (d + a) ↔ x ∈ M.grading d := by
  show x ∈ M.grading (d + a - a) ↔ _
  rw [add_sub_cancel_right]

/-- `shiftFunctor (-a)` undoes `shiftFunctor a` on gradings. -/
theorem shiftFunctor_neg_obj_grading {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) (a : ℤ) :
    ((GradedKlrModule.shiftFunctor (-a)).obj ((GradedKlrModule.shiftFunctor a).obj M)).grading =
      M.grading :=
  funext fun d => show M.grading (d - -a - a) = M.grading d by
    rw [sub_neg_eq_add, add_sub_cancel_right]

/-- Sanity (characterisation): `((shiftFunctor a).obj M)_{d+a} = M_d`. -/
theorem shiftFunctor_obj_grading {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) (a d : ℤ) :
    ((GradedKlrModule.shiftFunctor a).obj M).grading (d + a) = M.grading d :=
  show M.grading (d + a - a) = M.grading d by rw [add_sub_cancel_right]

/-- `Hom(M, N{a})` is the set of morphisms `M ⟶ N{a}` of the category. -/
theorem mem_gradedHom_iff {ν : I →₀ ℕ} (M N : G.GradedKlrModule.{u} k ν) (a : ℤ)
    (f : M.carrier →ₗ[G.KlrHull k ν.degree] N.carrier) :
    f ∈ M.gradedHom N a ↔ ∃ g : M ⟶ N.shift a, g.hom = f :=
  ⟨fun hf => ⟨⟨f, hf⟩, rfl⟩, fun ⟨g, hg⟩ => hg ▸ g.map_mem⟩

/-- Sanity (characterisation): a module map raising every degree by `t` is the degree-`t` part of
an element of `HOM(M, N)`. -/
theorem exists_gradedHomSpace_apply {ν : I →₀ ℕ} (M N : G.GradedKlrModule.{u} k ν) (t : ℤ)
    (f : M.carrier →ₗ[G.KlrHull k ν.degree] N.carrier)
    (hf : ∀ d x, x ∈ M.grading d → f x ∈ N.grading (d + t)) :
    ∃ h : M.GradedHomSpace N, (h t).1 = f :=
  ⟨DirectSum.of (fun a => M.gradedHom N (-a)) t ⟨f, fun d x hx => by
    rw [sub_neg_eq_add]; exact hf d x hx⟩, by rw [DirectSum.of_eq_same]⟩

/-- Sanity (non-degenerate): on `k[x]` the dot sends `1` (degree `0`) to `x ≠ 0`, of degree `2`. -/
theorem polyModule_dot_smul_one (i : I) :
    (Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ fun _ => i) : G.KlrHull k (Finsupp.single i 1).degree) •
        @id (polyModule G k i).carrier (1 : MvPolynomial Unit k) =
      (MvPolynomial.X () : MvPolynomial Unit k) ∧
    (MvPolynomial.X () : MvPolynomial Unit k) ≠ 0 ∧
    @id (polyModule G k i).carrier (MvPolynomial.X () : MvPolynomial Unit k) ∈
      (polyModule G k i).grading 2 :=
  ⟨by rw [polyModule_smul, evalPoly_dot, if_pos rfl]; exact mul_one (MvPolynomial.X ()),
    MvPolynomial.X_ne_zero _,
    (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_X k _ ())⟩

/-- `x ·` on `k[x]`, a map of degree `+2`, is the summand of degree `2` of
`HOM(k[x], k[x])` (the summand of degree `a` holds the maps of degree `a`). -/
theorem polyDotMul_mem_gradedHomSpace (i : I) :
    ∃ f : (polyModule G k i).GradedHomSpace (polyModule G k i), (f 2).1 = polyDotMul G k i := by
  refine ⟨DirectSum.of (fun a => (polyModule G k i).gradedHom (polyModule G k i) (-a)) 2
    ⟨polyDotMul G k i, fun d p hp => ?_⟩, by rw [DirectSum.of_eq_same]⟩
  have hp : MvPolynomial.IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ))
      (show MvPolynomial Unit k from p) d :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hp
  show MvPolynomial.X () * (show MvPolynomial Unit k from p) ∈
    MvPolynomial.weightedHomogeneousSubmodule k (fun _ : Unit => (2 : ℤ)) (d - -2)
  rw [MvPolynomial.mem_weightedHomogeneousSubmodule, sub_neg_eq_add, add_comm]
  exact (MvPolynomial.isWeightedHomogeneous_X k _ ()).mul hp

/-- `L(i)` is an object of `R(i)-fmod` and of `R(i)-mod`. -/
theorem trivialModule_finite (i : I) :
    Module.Finite k (trivialModule G k i).carrier ∧
      Module.Finite (G.KlrHull k (Finsupp.single i 1).degree) (trivialModule G k i).carrier := by
  have h : Module.Finite k (trivialModule G k i).carrier := inferInstanceAs (Module.Finite k k)
  exact ⟨h, Module.Finite.of_restrictScalars_finite k _ _⟩

/-- Non-instance: `k[x]` is an object of `R(i)-mod` (cyclic on `1`) but not of
`R(i)-fmod` (infinite-dimensional). -/
theorem polyModule_finite_not_finite (i : I) :
    Module.Finite (G.KlrHull k (Finsupp.single i 1).degree) (polyModule G k i).carrier ∧
      ¬Module.Finite k (polyModule G k i).carrier := by
  refine ⟨⟨⟨{@id (polyModule G k i).carrier (1 : MvPolynomial Unit k)},
    eq_top_iff.2 fun p _ => ?_⟩⟩, fun h => ?_⟩
  · rw [Finset.coe_singleton, Submodule.mem_span_singleton]
    obtain ⟨b, hb⟩ := evalPoly_surjective G k i (@id (MvPolynomial Unit k) p)
    exact ⟨b, by rw [polyModule_smul]; exact (mul_one _).trans hb⟩
  · have : Module.Finite k (MvPolynomial Unit k) := h
    have := Module.Finite.finite_basis (MvPolynomial.basisMonomials Unit k)
    exact not_finite (Unit →₀ ℕ)

/-- Non-degenerate: `L(i)` is a simple object of `R(i)-mod`, so `B′_{α_i}` is inhabited.
A mono `f : Y ⟶ L(i)` makes the dots act by `0` on `Y` (`x ·` is a morphism `Y{2} ⟶ Y` killed by
`f`), so each homogeneous `y ∈ ker f` spans a copy of `L(i){d}` killed by `f`. -/
theorem simple_trivialModule (i : I) :
    Simple (C := G.KlrMod.{u} k (Finsupp.single i 1))
      ⟨trivialModule G k i, (trivialModule_finite G k i).2⟩ where
  mono_isIso_iff_nonzero {Y} f _ := by
    constructor
    · intro hf h0
      have h := (IsIso.inv_hom_id f).symm.trans ((congrArg (inv f ≫ ·) h0).trans comp_zero)
      have h1 : (1 : k) = 0 := congrArg (fun g => g.hom.hom (1 : k)) h
      exact one_ne_zero h1
    · intro hf
      have hdot : ∀ a (y : Y.obj.carrier),
          (Hull.gen _ _ ∅ (.dot a fun _ => i) : G.KlrHull k (Finsupp.single i 1).degree) • y =
            0 := by
        intro a
        have key : ∀ z : Y.obj.carrier, f.hom.hom ((Hull.gen _ _ ∅ (.dot a fun _ => i) :
            G.KlrHull k (Finsupp.single i 1).degree) • z) = 0 := fun z => by
          rw [LinearMap.map_smul]
          show evalOne G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.dot a _)) *
            _ = 0
          rw [evalOne_dot]
          exact zero_mul (M₀ := k) _
        let m : (⟨Y.obj.shift 2, Y.property⟩ : G.KlrMod.{u} k _) ⟶ Y :=
          ObjectProperty.homMk ⟨{
            toFun := fun y => (Hull.gen _ _ ∅ (.dot a fun _ => i) :
              G.KlrHull k (Finsupp.single i 1).degree) • y
            map_add' := smul_add _
            map_smul' := fun b y => (smul_smul _ _ _).trans ((congrArg (· • y)
              (dot_mul_comm G k (degree_single_sub_one i) a _ b)).trans (mul_smul _ _ _)) },
            fun d y hy => by
              have := Y.obj.gen_smul_mem (.dot a fun _ => i) (d - 2) y hy
              have e : d - 2 + G.klrDegree (Gen.dot a fun _ => i) = d := by
                simp [klrDegree]
              rw [e] at this
              exact this⟩
        have hm : m ≫ f = 0 ≫ f := by
          refine ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun y => ?_))
          exact (key y).trans (map_zero f.hom.hom).symm
        intro y
        exact congrArg (fun g => g.hom.hom y) ((cancel_mono f).1 hm)
      have hker : ∀ d (y : Y.obj.carrier), y ∈ Y.obj.grading d → f.hom.hom y = 0 → y = 0 := by
        intro d y hy hfy
        let g : (⟨(trivialModule G k i).shift d, (trivialModule_finite G k i).2⟩ :
            G.KlrMod.{u} k _) ⟶ Y :=
          ObjectProperty.homMk ⟨{
            toFun := fun c => @id k c • y
            map_add' := fun c c' => add_smul (@id k c) (@id k c') y
            map_smul' := fun b c => by
              show (evalOne G k (degree_single_sub_one i) (fun _ => i) b * @id k c) • y =
                b • (@id k c • y)
              rw [smul_eq_evalOne_smul G k i Y.obj hdot b, mul_smul] },
            fun e c hc => by
              by_cases he : e = d
              · subst he; exact Submodule.smul_mem _ _ hy
              · have hc' : c ∈ (trivialModule G k i).grading (e - d) := hc
                rw [trivialModule_grading, if_neg (sub_ne_zero.2 he)] at hc'
                have hc0 : @id k c = 0 := (Submodule.mem_bot k).1 hc'
                show @id k c • y ∈ _
                rw [hc0, zero_smul]
                exact zero_mem _⟩
        have hg : g ≫ f = 0 ≫ f := by
          refine ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun c => ?_))
          show f.hom.hom (@id k c • y) = f.hom.hom 0
          rw [map_zero, LinearMap.map_smul_of_tower, hfy, smul_zero]
        have h1 : (1 : k) • y = 0 := congrArg (fun g => g.hom.hom (1 : k)) ((cancel_mono f).1 hg)
        rwa [one_smul] at h1
      have hY0 : ∀ y : Y.obj.carrier, y ∈ Y.obj.grading 0 := by
        have hle : ∀ d, Y.obj.grading d ≤ Y.obj.grading 0 := by
          intro d y hy
          by_cases hd : d = 0
          · rwa [hd] at hy
          · have h1 := f.hom.map_mem d y hy
            rw [trivialModule_grading, if_neg hd] at h1
            rw [hker d y hy ((Submodule.mem_bot k).1 h1)]
            exact zero_mem _
        intro y
        have : y ∈ ⨆ d, Y.obj.grading d := by
          rw [Y.obj.isInternal.submodule_iSup_eq_top]; trivial
        exact iSup_le hle this
      have hinj : Function.Injective f.hom.hom := by
        intro y y' h
        rw [← sub_eq_zero]
        exact hker 0 _ (hY0 _) (by rw [map_sub, h, sub_self])
      obtain ⟨y₀, hy₀⟩ : ∃ y, f.hom.hom y ≠ 0 := by
        by_contra h
        push Not at h
        exact hf (ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun y => h y)))
      have hsurj : Function.Surjective f.hom.hom := fun c =>
        ⟨(@id k c / @id k (f.hom.hom y₀)) • y₀, by
          rw [LinearMap.map_smul_of_tower]
          show @id k c / @id k (f.hom.hom y₀) * @id k (f.hom.hom y₀) = @id k c
          exact div_mul_cancel₀ _ hy₀⟩
      let e := LinearEquiv.ofBijective f.hom.hom ⟨hinj, hsurj⟩
      refine ⟨⟨ObjectProperty.homMk ⟨e.symm.toLinearMap, fun d c hc => ?_⟩, ?_, ?_⟩⟩
      · by_cases hd : d = 0
        · subst hd; exact hY0 _
        · rw [trivialModule_grading, if_neg hd] at hc
          rw [(Submodule.mem_bot k).1 hc, map_zero]
          exact zero_mem _
      · exact ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun y =>
          e.symm_apply_apply y))
      · exact ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun c =>
          e.apply_symm_apply c))

variable {G k} in
/-- The degree-`d` component `M → M_d ⊆ M` of a graded module. -/
def component {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) (d : ℤ) :
    M.carrier →ₗ[k] M.carrier :=
  letI := M.isInternal.chooseDecomposition
  (M.grading d).subtype ∘ₗ DirectSum.component k ℤ (fun d => M.grading d) d ∘ₗ
    (DirectSum.decomposeLinearEquiv M.grading).toLinearMap

variable {G k} in
/-- The degree-`d` component of an element of `M_d`. -/
theorem component_of_mem_same {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) {d : ℤ}
    {x : M.carrier} (hx : x ∈ M.grading d) : component M d x = x :=
  letI := M.isInternal.chooseDecomposition
  DirectSum.decompose_of_mem_same M.grading hx

variable {G k} in
/-- The degree-`d` component of an element of `M_j`, `j ≠ d`. -/
theorem component_of_mem_ne {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) {d j : ℤ}
    {x : M.carrier} (hx : x ∈ M.grading j) (hj : j ≠ d) : component M d x = 0 :=
  letI := M.isInternal.chooseDecomposition
  DirectSum.decompose_of_mem_ne M.grading hx hj

variable {G k} in
/-- The degree-`d` component lies in `M_d`. -/
theorem component_mem {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) (d : ℤ) (x : M.carrier) :
    component M d x ∈ M.grading d :=
  Subtype.prop _

variable {G k} in
/-- Morphisms commute with the components. -/
theorem map_component {ν : I →₀ ℕ} {M N : G.GradedKlrModule.{u} k ν} (f : M ⟶ N) (d : ℤ)
    (x : M.carrier) : f.hom (component M d x) = component N d (f.hom x) := by
  have hx : x ∈ ⨆ j, M.grading j := by rw [M.isInternal.submodule_iSup_eq_top]; trivial
  refine Submodule.iSup_induction M.grading
    (motive := fun x => f.hom (component M d x) = component N d (f.hom x)) hx
    (fun j y hy => ?_) (by rw [map_zero, map_zero, map_zero]) (fun y z hy hz => ?_)
  · by_cases hj : j = d
    · subst hj
      rw [component_of_mem_same M hy, component_of_mem_same N (f.map_mem _ _ hy)]
    · rw [component_of_mem_ne M hy hj, map_zero, component_of_mem_ne N (f.map_mem _ _ hy) hj]
  · rw [map_add, map_add, hy, hz, map_add, map_add]

variable {G k} in
/-- The cokernel `N / e(M)` of a morphism, graded by the images of the `N_d`. -/
def cokernelModule {ν : I →₀ ℕ} {M N : G.GradedKlrModule.{u} k ν} (e : M ⟶ N) :
    G.GradedKlrModule.{u} k ν where
  carrier := N.carrier ⧸ LinearMap.range e.hom
  grading d := (N.grading d).map ((LinearMap.range e.hom).mkQ.restrictScalars k)
  isInternal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · intro d
      rw [Submodule.disjoint_def]
      rintro _ ⟨y, hy, rfl⟩ hq
      simp_rw [← Submodule.map_iSup] at hq
      obtain ⟨z, hz, hzy⟩ := hq
      obtain ⟨x, hx⟩ := (Submodule.Quotient.eq _).1 hzy
      have hz0 : component N d z = 0 := by
        have hle : (⨆ (j : ℤ) (_ : j ≠ d), N.grading j) ≤ LinearMap.ker (component N d) :=
          iSup₂_le fun j hj w hw => LinearMap.mem_ker.2 (component_of_mem_ne N hw hj)
        exact LinearMap.mem_ker.1 (hle hz)
      have hyr : y ∈ LinearMap.range e.hom := by
        have h1 := congrArg (component N d) hx
        rw [← map_component, map_sub, hz0, component_of_mem_same N hy, zero_sub] at h1
        exact neg_mem_iff.1 (h1 ▸ LinearMap.mem_range_self _ _)
      exact (Submodule.Quotient.mk_eq_zero _).2 hyr
    · rw [← Submodule.map_iSup, N.isInternal.submodule_iSup_eq_top, Submodule.map_top,
        LinearMap.range_eq_top]
      intro q
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      exact ⟨y, rfl⟩
  gen_smul_mem g d q := by
    rintro ⟨y, hy, rfl⟩
    exact ⟨_, N.gen_smul_mem g d y hy, rfl⟩
  klrUnit_smul q := by
    induction q using Submodule.Quotient.induction_on with
    | H y => rw [← Submodule.Quotient.mk_smul, N.klrUnit_smul]

variable {G k} in
/-- An epimorphism of `R(ν)-mod` is onto (its graded cokernel is zero). -/
theorem surjective_of_epi {ν : I →₀ ℕ} {M N : G.KlrMod.{u} k ν} (e : M ⟶ N) [Epi e] :
    Function.Surjective e.hom.hom := by
  have := N.property
  let Q : G.KlrMod.{u} k ν := ⟨cokernelModule e.hom, Module.Finite.quotient _ _⟩
  let π : N ⟶ Q := ObjectProperty.homMk ⟨(LinearMap.range e.hom.hom).mkQ, fun d y hy =>
    ⟨y, hy, rfl⟩⟩
  have h : e ≫ π = e ≫ 0 := ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext
    fun x => (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩))
  intro y
  have := congrArg (fun g => g.hom.hom y) ((cancel_epi e).1 h)
  exact (Submodule.Quotient.mk_eq_zero _).1 this

/-- `R(α_i) ≅ k[x]` is a projective object of `R(α_i)-mod` (a morphism out of
`k[x]` is determined by the image of `1`, which lifts along an epimorphism to degree `0`). -/
theorem polyModule_projective (i : I) :
    Projective (C := G.KlrMod.{u} k (Finsupp.single i 1))
      ⟨polyModule G k i, (polyModule_finite_not_finite G k i).1⟩ where
  factors {E X} f e _ := by
    have hone : @id (polyModule G k i).carrier (1 : MvPolynomial Unit k) ∈
        (polyModule G k i).grading 0 :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_one k _)
    obtain ⟨x, hx⟩ := surjective_of_epi e
      (f.hom.hom (@id (polyModule G k i).carrier (1 : MvPolynomial Unit k)))
    have hx₀ : e.hom.hom (component E.obj 0 x) =
        f.hom.hom (@id (polyModule G k i).carrier (1 : MvPolynomial Unit k)) := by
      rw [map_component, hx, component_of_mem_same X.obj (f.hom.map_mem 0 _ hone)]
    have hmem : ∀ n : ℕ, ((polyLift G k i).toLinearMap.smulRight (component E.obj 0 x))
        (MvPolynomial.X () ^ n) ∈ E.obj.grading (2 * n) := by
      intro n
      show polyLift G k i (MvPolynomial.X () ^ n) • component E.obj 0 x ∈ _
      rw [map_pow, polyLift_X]
      induction n with
      | zero => simpa using component_mem E.obj 0 x
      | succ n ih =>
        rw [pow_succ', mul_smul]
        have := E.obj.gen_smul_mem (.dot ⟨0, by simp⟩ fun _ => i) _ _ ih
        rwa [show (2 * (n : ℤ) + G.klrDegree (Gen.dot ⟨0, by simp⟩ fun _ => i)) =
          2 * ((n + 1 : ℕ) : ℤ) by simp [klrDegree]; ring] at this
    refine ⟨ObjectProperty.homMk ⟨{
        toFun := fun p => polyLift G k i (@id (MvPolynomial Unit k) p) • component E.obj 0 x
        map_add' := fun p q => by
          show polyLift G k i (@id (MvPolynomial Unit k) p + @id (MvPolynomial Unit k) q) • _ = _
          rw [map_add, add_smul]
        map_smul' := fun b p => by
          show polyLift G k i (evalPoly G k (degree_single_sub_one i) (fun _ => i) b *
            @id (MvPolynomial Unit k) p) • _ =
              b • (polyLift G k i (@id (MvPolynomial Unit k) p) • _)
          rw [map_mul, mul_smul, ← smul_eq_polyLift_smul G k i E.obj] },
      fun d p hp => map_mem_of_mem_weightedHomogeneousSubmodule k _ _ hmem hp⟩, ?_⟩
    refine ObjectProperty.hom_ext _ (GradedKlrModule.Hom.ext (LinearMap.ext fun p => ?_))
    show e.hom.hom (polyLift G k i (@id (MvPolynomial Unit k) p) • component E.obj 0 x) =
      f.hom.hom p
    rw [LinearMap.map_smul, hx₀, ← LinearMap.map_smul]
    congr 1
    show evalPoly G k _ _ (polyLift G k i (@id (MvPolynomial Unit k) p)) * 1 = p
    rw [evalPoly_polyLift, mul_one]
    rfl

/-- Non-instance: `L(i)` is not projective in `R(α_i)-mod`: the identity does not lift
along `k[x] → L(i)` (a lift would send `1` to some `p` with `x p = 0`). -/
theorem trivialModule_not_projective (i : I) :
    ¬Projective (C := G.KlrMod.{u} k (Finsupp.single i 1))
      ⟨trivialModule G k i, (trivialModule_finite G k i).2⟩ := by
  intro hP
  let π : (⟨polyModule G k i, (polyModule_finite_not_finite G k i).1⟩ :
      G.KlrMod.{u} k (Finsupp.single i 1)) ⟶
        ⟨trivialModule G k i, (trivialModule_finite G k i).2⟩ :=
    ObjectProperty.homMk (polyToTrivial G k i)
  have : Epi π := ⟨fun {Z} g h hgh => ObjectProperty.hom_ext _ (SimpleGraph.GradedKlrModule.Hom.ext
    (LinearMap.ext fun c => by
      have := congrArg (fun f => f.hom.hom (@id (polyModule G k i).carrier
        (MvPolynomial.C (@id k c)))) hgh
      change g.hom.hom ((polyToTrivial G k i).hom (MvPolynomial.C c)) =
        h.hom.hom ((polyToTrivial G k i).hom (MvPolynomial.C c)) at this
      rw [polyToTrivial_apply] at this; erw [MvPolynomial.constantCoeff_C] at this; exact this))⟩
  obtain ⟨f', hf'⟩ := hP.factors (𝟙 _) π
  set p : MvPolynomial Unit k := f'.hom.hom (@id (trivialModule G k i).carrier (1 : k)) with hp
  have hx : MvPolynomial.X () * p = 0 := by
    have h1 := f'.hom.hom.map_smul
      (Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ fun _ => i) :
        G.KlrHull k (Finsupp.single i 1).degree) (@id (trivialModule G k i).carrier (1 : k))
    have h2 : (Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ fun _ => i) :
        G.KlrHull k (Finsupp.single i 1).degree) • @id (trivialModule G k i).carrier (1 : k) = 0 :=
      show evalOne G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.dot _ _)) * 1 = 0 by
        rw [evalOne_dot, zero_mul]
    rw [h2, map_zero, polyModule_smul, evalPoly_dot, if_pos rfl] at h1
    exact h1.symm
  have hp0 : p = 0 := (mul_eq_zero.1 hx).resolve_left (MvPolynomial.X_ne_zero ())
  have h1 := congrArg (fun f => f.hom.hom (@id (trivialModule G k i).carrier (1 : k))) hf'
  change (polyToTrivial G k i).hom p = (1 : k) at h1
  rw [polyToTrivial_apply, hp0, map_zero] at h1
  exact zero_ne_one (α := k) h1

/-- Sanity (degenerate): the family of zero modules lies in the direct sum. -/
theorem zero_mem_piFiniteSupport :
    ObjectProperty.piFiniteSupport (fun _ : ℕ => ModuleCat.{0} ℚ)
      fun _ => ModuleCat.of ℚ PUnit := by
  simp only [ObjectProperty.piFiniteSupport, ModuleCat.isZero_of_subsingleton, not_true_eq_false,
    Set.ofPred_false, Set.finite_empty]

/-- Infinitely many nonzero components are not in the direct sum. -/
theorem const_not_mem_piFiniteSupport :
    ¬ObjectProperty.piFiniteSupport (fun _ : ℕ => ModuleCat.{0} ℚ) fun _ => ModuleCat.of ℚ ℚ := by
  have h : ¬IsZero (ModuleCat.of ℚ ℚ) := fun h =>
    one_ne_zero (@Subsingleton.elim ℚ (ModuleCat.isZero_iff_subsingleton.1 h) 1 0)
  simp only [ObjectProperty.piFiniteSupport, h, not_false_eq_true, Set.ofPred_true]
  exact Set.infinite_univ

/-- Sanity (degenerate): the dual of a zero module is zero. -/
theorem projDual_subsingleton {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (P : G.GradedKlrModule.{u} k ν) [Subsingleton P.carrier] : Subsingleton (P.projDual ψ) :=
  show Subsingleton (P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree) from
    ⟨fun f g => LinearMap.ext fun x => by rw [Subsingleton.elim x 0, map_zero, map_zero]⟩

/-- Characterisation: in `P̄`, `(b f)(x) = f(x) ψ(b)`. -/
theorem projDual_smul_apply {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (P : G.GradedKlrModule.{u} k ν) (b : G.KlrHull k ν.degree)
    (f : P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree) (x : P.carrier) :
    (show P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from
      (b • (show P.projDual ψ from f))) x = f x * (ψ b).unop :=
  rfl

/-- `(P{c})‾_a = P̄_{a+c}`, i.e. `(P{c})‾ = P̄{-c}` (KL: `(P_i{a})‾ ≅ P_i{-a}`). -/
theorem projDualGradedPart_shift {ν : I →₀ ℕ} (P : G.GradedKlrModule.{u} k ν) (c a : ℤ) :
    (P.shift c).projDualGradedPart a = P.projDualGradedPart (a + c) := by
  ext f
  constructor
  · intro h d x hx
    have := h (d + c) x (show x ∈ P.grading (d + c - c) by rwa [add_sub_cancel_right])
    rwa [show d + c + a = d + (a + c) by ring] at this
  · intro h d x hx
    have := h (d - c) x hx
    rwa [show d - c + (a + c) = d + a by ring] at this

/-- `p ↦ p(x_{0,i}) 1_i`, `k[x] → R(α_i)`, is a non-zero map of degree `0`
(`P̄_i ≅ P_i` in degree `0` at `ν = α_i`), and not of degree `1`. -/
theorem polyToHull_mem_projDualGradedPart (i : I) :
    polyToHull G k i ∈ (polyModule G k i).projDualGradedPart 0 ∧ polyToHull G k i ≠ 0 ∧
      polyToHull G k i ∉ (polyModule G k i).projDualGradedPart 1 := by
  have h1 : polyToHull G k i (@id (polyModule G k i).carrier (1 : MvPolynomial Unit k)) =
      Hull.gen _ _ ∅ (.idem fun _ => i) := by
    show polyLift G k i 1 * _ = _
    rw [map_one, one_mul]
  have hone : @id (polyModule G k i).carrier (1 : MvPolynomial Unit k) ∈
      (polyModule G k i).grading 0 :=
    (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
      (MvPolynomial.isWeightedHomogeneous_one k _)
  refine ⟨fun d p hp => ?_, fun h => ?_, fun h => ?_⟩
  · rw [add_zero]
    exact map_mem_of_mem_weightedHomogeneousSubmodule k
      ((polyToHull G k i).restrictScalars k) (G.klrGradedPart k _)
      (fun n => by
        show polyLift G k i _ * _ ∈ _
        rw [map_pow, polyLift_X]
        exact dotOne_pow_mul_idem_mem G k i n) hp
  · have := congrArg (fun f => evalOne G k (degree_single_sub_one i) (fun _ => i)
      (f (@id (polyModule G k i).carrier (1 : MvPolynomial Unit k)))) h
    simp only [h1, LinearMap.zero_apply, map_zero, evalOne_idem] at this
    exact one_ne_zero this
  · have := h 0 _ hone
    rw [h1, zero_add] at this
    exact idem_not_mem_klrGradedPart G k (degree_single_sub_one i) _ one_ne_zero this

/-- The functor `P ↦ P̄` takes `P` to `projDual ψ P`. -/
theorem projDualFunctor_obj {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (P : G.GradedKlrModule.{u} k ν) :
    (GradedKlrModule.projDualFunctor ψ).obj (Opposite.op P) = P.projDual ψ :=
  rfl

/-- `P ↦ P̄` sends `f : M ⟶ N` to `g ↦ g ∘ f`. -/
theorem projDualFunctor_map_apply {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) {M N : G.GradedKlrModule.{u} k ν}
    (f : M ⟶ N) (g : N.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree) (x : M.carrier) :
    (show M.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from
      ((GradedKlrModule.projDualFunctor ψ).map f.op).hom (show N.projDual ψ from g)) x =
      g (f.hom x) :=
  rfl

/-- Sanity (characterisation): in `M^{*ψ}`, `(b φ)(x) = φ(ψ(b) x)`. -/
theorem finDual_smul_apply {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (M : G.GradedKlrModule.{u} k ν)
    (b : G.KlrHull k ν.degree) (φ : Module.Dual k M.carrier) (x : M.carrier) :
    (show Module.Dual k M.carrier from (b • (show M.finDual ψ from φ))) x =
      φ ((ψ b).unop • x) :=
  rfl

/-- Sanity (agreement): the functor `M ↦ M^{*ψ}` takes `M` to `finDual ψ M`. -/
theorem finDualFunctor_obj {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (M : G.GradedKlrModule.{u} k ν) :
    (GradedKlrModule.finDualFunctor ψ).obj (Opposite.op M) = M.finDual ψ :=
  rfl

/-- `M ↦ M^{*ψ}` sends `f : M ⟶ N` to its transpose `φ ↦ φ ∘ f`. -/
theorem finDualFunctor_map_apply {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) {M N : G.GradedKlrModule.{u} k ν}
    (f : M ⟶ N) (φ : Module.Dual k N.carrier) (x : M.carrier) :
    (show Module.Dual k M.carrier from
      ((GradedKlrModule.finDualFunctor ψ).map f.op).hom (show N.finDual ψ from φ)) x =
      φ (f.hom x) :=
  rfl

/-- Sanity (non-instance): `L(i){1}^*` has nothing in degree `1`. -/
theorem finDualGradedPart_trivialModule_shift_one (i : I) :
    ((trivialModule G k i).shift 1).finDualGradedPart 1 = ⊥ := by
  have htop : ((trivialModule G k i).shift 1).grading 1 = ⊤ := by
    simp [GradedKlrModule.shift, trivialModule]; rfl
  have hle : ((trivialModule G k i).shift 1).grading 1 ≤
      ⨆ (e : ℤ) (_ : e ≠ -(1 : ℤ)), ((trivialModule G k i).shift 1).grading e :=
    le_iSup₂_of_le (f := fun (e : ℤ) (_ : e ≠ -(1 : ℤ)) =>
      ((trivialModule G k i).shift 1).grading e) 1 (by decide) le_rfl
  rw [GradedKlrModule.finDualGradedPart]
  refine eq_bot_iff.2 ((Submodule.dualAnnihilator_anti hle).trans ?_)
  rw [htop, Submodule.dualAnnihilator_top]

/-- `L(i){1}^*` is everything in degree `-1`. -/
theorem finDualGradedPart_trivialModule_shift_neg_one (i : I) :
    ((trivialModule G k i).shift 1).finDualGradedPart (-1) = ⊤ := by
  have hbot : (⨆ (e : ℤ) (_ : e ≠ -(-1 : ℤ)), ((trivialModule G k i).shift 1).grading e) = ⊥ := by
    refine iSup₂_eq_bot.2 fun e he => ?_
    show (trivialModule G k i).grading (e - 1) = ⊥
    rw [trivialModule_grading, if_neg (sub_ne_zero.2 (by simpa using he))]
  rw [GradedKlrModule.finDualGradedPart, hbot, Submodule.dualAnnihilator_bot]

/-- On at most one strand (no crossings), `1_j ↦ 1_j`, `x_{a,j} ↦ t x_{a,j}`, into
`R(ν)ᵐᵒᵖ`; at `t = 1` this is KL's `ψ` there (the flip fixes `1_j` and the dots). -/
def psiOne {m : ℕ} (h : m - 1 = 0) (t : k) : G.KlrHull k m →ₐ[k] (G.KlrHull k m)ᵐᵒᵖ :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .idem j => MulOpposite.op (Hull.gen _ _ ∅ (.idem j))
    | .dot a j => t • MulOpposite.op (Hull.gen _ _ ∅ (.dot a j))
    | .cross c _ => (Fin.cast h c).elim0, by
    classical
    rintro a b (h' | ⟨h', -⟩)
    · cases h' with
      | idem ν ν' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        rw [← MulOpposite.op_mul, idem_mul_idem]
        by_cases hν : ν = ν'
        · subst hν
          rw [if_pos rfl, if_pos rfl, FreeAlgebra.lift_ι_apply]
        · rw [if_neg (Ne.symm hν), if_neg hν, map_zero, MulOpposite.op_zero]
      | dot a ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        rw [mul_smul_comm, smul_mul_assoc, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
          ← mul_assoc, ← dot_eq_idem_mul]
      | dot_comm a b ν =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        rw [smul_mul_smul_comm, smul_mul_smul_comm, ← MulOpposite.op_mul, ← MulOpposite.op_mul,
          dot_mul_dot]
      | cross c _ => exact (Fin.cast h c).elim0
      | quad c _ => exact (Fin.cast h c).elim0
      | far c _ _ _ => exact (Fin.cast h c).elim0
      | braid c _ _ _ => exact (Fin.cast h c).elim0
      | mixed c _ _ => exact (Fin.cast h c).elim0
    · exact h'.elim⟩

/-- `psiOne` fixes `1_j`. -/
theorem psiOne_idem {m : ℕ} (h : m - 1 = 0) (t : k) (j : Fin m → I) :
    psiOne G k h t (Hull.gen _ _ ∅ (.idem j)) = MulOpposite.op (Hull.gen _ _ ∅ (.idem j)) := by
  rw [psiOne, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- `psiOne` sends `x_{a,j}` to `t x_{a,j}`. -/
theorem psiOne_dot {m : ℕ} (h : m - 1 = 0) (t : k) (a : Fin m) (j : Fin m → I) :
    psiOne G k h t (Hull.gen _ _ ∅ (.dot a j)) =
      t • MulOpposite.op (Hull.gen _ _ ∅ (.dot a j)) := by
  rw [psiOne, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]
  rfl

/-- Sanity: on one strand KL's `ψ` (`1_j`, dots fixed) meets the pins of `IsKlrPsi`. -/
theorem isKlrPsi_psiOne {m : ℕ} (h : m - 1 = 0) : G.IsKlrPsi k (psiOne G k h 1).toRingHom :=
  ⟨fun c a => show psiOne G k h 1 (c • a) = c • psiOne G k h 1 a from map_smul _ c a,
    fun j => psiOne_idem G k h 1 j, fun c _ => (Fin.cast h c).elim0,
    fun a j => show psiOne G k h 1 _ = _ by rw [psiOne_dot, one_smul]⟩

/-- Sanity (near miss): `x ↦ 0` on `R(i)` is `k`-linear, fixes `1_j` and meets the crossing pin
(there are no crossings), but is not pinned: it moves the dot. -/
theorem psiOne_zero_not_isKlrPsi (i : I) :
    ((∀ (c : k) (a : G.KlrHull k (Finsupp.single i 1).degree),
        (psiOne G k (degree_single_sub_one i) 0).toRingHom (c • a) =
          c • (psiOne G k (degree_single_sub_one i) 0).toRingHom a) ∧
      (∀ j : Fin (Finsupp.single i 1).degree → I,
        (psiOne G k (degree_single_sub_one i) 0).toRingHom (Hull.gen _ _ ∅ (.idem j)) =
          MulOpposite.op (Hull.gen _ _ ∅ (.idem j))) ∧
      ∀ (c : Fin ((Finsupp.single i 1).degree - 1)) (j : Fin (Finsupp.single i 1).degree → I),
        (psiOne G k (degree_single_sub_one i) 0).toRingHom (Hull.gen _ _ ∅ (.cross c j)) =
          MulOpposite.op (Hull.gen _ _ ∅ (.cross c (j ∘ sw c)))) ∧
      ¬ G.IsKlrPsi k (psiOne G k (degree_single_sub_one i) 0).toRingHom := by
  refine ⟨⟨fun c a => map_smul (psiOne G k (degree_single_sub_one i) 0) c a,
    fun j => psiOne_idem G k _ 0 j, fun c _ => (Fin.cast (degree_single_sub_one i) c).elim0⟩,
    fun hψ => ?_⟩
  have h₁ := hψ.2.2.2 ⟨0, by rw [Finsupp.degree_single]; exact Nat.one_pos⟩ fun _ => i
  change psiOne G k _ 0 _ = _ at h₁
  rw [psiOne_dot, zero_smul] at h₁
  have h₂ := congrArg (fun b => evalPoly G k (degree_single_sub_one i) (fun _ => i) b.unop) h₁
  simp only [MulOpposite.unop_zero, MulOpposite.unop_op, map_zero, evalPoly_dot] at h₂
  exact MvPolynomial.X_ne_zero () h₂.symm

/-- Sanity (characterisation): in `P̄` for a pinned `ψ`, the dot acts on the right:
`(x_{a,i} f)(p) = f(p) x_{a,i}`. -/
theorem projDualPinned_dot_smul_apply {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi k ψ)
    (P : G.GradedKlrModule.{u} k ν) (a : Fin ν.degree) (i : Fin ν.degree → I)
    (f : P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree) (p : P.carrier) :
    (show P.carrier →ₗ[G.KlrHull k ν.degree] G.KlrHull k ν.degree from
      ((Hull.gen _ _ ∅ (.dot a i) : G.KlrHull k ν.degree) •
        (show P.projDualPinned ψ hψ from f))) p = f p * Hull.gen _ _ ∅ (.dot a i) := by
  change f p * (ψ _).unop = _
  rw [hψ.2.2.2, MulOpposite.unop_op]

/-- In `M^{*ψ}` for a pinned `ψ`, `(x_{a,i} φ)(y) = φ(x_{a,i} y)`. -/
theorem finDualPinned_dot_smul_apply {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi k ψ)
    (M : G.GradedKlrModule.{u} k ν) (a : Fin ν.degree) (i : Fin ν.degree → I)
    (φ : Module.Dual k M.carrier) (y : M.carrier) :
    (show Module.Dual k M.carrier from ((Hull.gen _ _ ∅ (.dot a i) : G.KlrHull k ν.degree) •
      (show M.finDualPinned ψ hψ from φ))) y = φ ((Hull.gen _ _ ∅ (.dot a i) :
        G.KlrHull k ν.degree) • y) := by
  change φ ((ψ _).unop • y) = _
  rw [hψ.2.2.2, MulOpposite.unop_op]

/-- Sanity (agreement): the pinned forms are the auxiliary ones at the pinned `ψ`. -/
theorem projDualPinned_eq_projDual {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi k ψ)
    (P : G.GradedKlrModule.{u} k ν) :
    P.projDualPinned ψ hψ = P.projDual ψ ∧ P.finDualPinned ψ hψ = P.finDual ψ :=
  ⟨rfl, rfl⟩

/-- Characterisation: `(M^{*ψ})_d = (M_{-d})^*` for the graded dual. -/
theorem finDualGraded_grading {K : Type u} [Field K] {ν : I →₀ ℕ}
    (ψ : G.KlrHull K ν.degree →+* (G.KlrHull K ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi K ψ)
    (M : G.GradedKlrModule.{u} K ν) (hM : Module.Finite K M.carrier) (d : ℤ) :
    (M.finDualGraded ψ hψ hM).grading d = M.finDualGradedPart d :=
  rfl

/-- The functor `M ↦ M^{*ψ}` on `R(ν)-fmod` sends `f` to `φ ↦ φ ∘ f`. -/
theorem finDualFunctorPinned_map_apply {K : Type u} [Field K] {ν : I →₀ ℕ}
    (ψ : G.KlrHull K ν.degree →+* (G.KlrHull K ν.degree)ᵐᵒᵖ) (hψ : G.IsKlrPsi K ψ)
    {M N : G.KlrFMod.{u} K ν} (f : M ⟶ N) (φ : Module.Dual K N.obj.carrier)
    (x : M.obj.carrier) :
    (show Module.Dual K M.obj.carrier from
      ((GradedKlrModule.finDualFunctorPinned ψ hψ).map f.op).hom.hom φ) x = φ (f.hom.hom x) :=
  rfl

/-- Sanity: `i^{(2)} j` and `j i^{(2)}` lie in `Seqd(2i + j)`. -/
theorem seqd_divided_mem :
    [((0 : Fin 2), 2), (1, 1)] ∈ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) ∧
    [((1 : Fin 2), 1), (0, 2)] ∈ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) :=
  ⟨⟨by decide, by simp⟩, ⟨by decide, by simp [add_comm]⟩⟩

/-- `iij`, `iji` and `jii` lie in `Seqd(2i + j)`. -/
theorem seqd_undivided_mem :
    [((0 : Fin 2), 1), (0, 1), (1, 1)] ∈ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) ∧
    [((0 : Fin 2), 1), (1, 1), (0, 1)] ∈ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) ∧
    [((1 : Fin 2), 1), (0, 1), (0, 1)] ∈ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) := by
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩ <;>
    ext a <;> fin_cases a <;> simp

/-- Sanity (non-instance): a zero multiplicity `i^{(0)}` is not allowed. -/
theorem seqd_zero_not_mem :
    [((0 : Fin 2), 0), (0, 2), (1, 1)] ∉ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) :=
  fun h => by simpa using h.1 (0, 0) (by simp)

/-- Sanity (non-instance): `jij ∉ Seqd(2i + j)`. -/
theorem seqd_jij_not_mem :
    [((1 : Fin 2), 1), (0, 1), (1, 1)] ∉ KLR.seqd (Finsupp.single 0 2 + Finsupp.single 1 1) :=
  fun h => by
    have := congrArg (· 0) h.2
    simp at this

/-- `Seqd(2i + j) = {iij, iji, jii, i^{(2)}j, ji^{(2)}}` (both inclusions). -/
theorem seqd_test : KLR.seqd (Finsupp.single (0 : Fin 2) 2 + Finsupp.single 1 1) =
    {[(0, 1), (0, 1), (1, 1)], [(0, 1), (1, 1), (0, 1)], [(1, 1), (0, 1), (0, 1)],
      [(0, 2), (1, 1)], [(1, 1), (0, 2)]} := by
  ext l
  constructor
  · rintro ⟨hpos, hsum⟩
    have h0 := congrArg (· 0) hsum
    have h1 := congrArg (· 1) hsum
    rcases l with _ | ⟨⟨a, n⟩, _ | ⟨⟨b, m⟩, _ | ⟨⟨c, o⟩, _ | ⟨⟨d, r⟩, l⟩⟩⟩⟩
    · simp at h0
    · have := hpos (a, n) (by simp)
      fin_cases a <;> simp at h0 h1 this ⊢
    · have := hpos (a, n) (by simp); have := hpos (b, m) (by simp)
      fin_cases a <;> fin_cases b <;> simp at h0 h1 this ⊢ <;> omega
    · have := hpos (a, n) (by simp); have := hpos (b, m) (by simp)
      have := hpos (c, o) (by simp)
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp at h0 h1 ⊢ <;> omega
    · exfalso
      have ha := hpos (a, n) (by simp); have hb := hpos (b, m) (by simp)
      have hc := hpos (c, o) (by simp); have hd := hpos (d, r) (by simp)
      have hdeg := congrArg Finsupp.degree hsum
      simp only [List.map_cons, List.sum_cons, map_add, Finsupp.degree_single] at hdeg
      omega
  · intro h
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · exact seqd_undivided_mem.1
    · exact seqd_undivided_mem.2.1
    · exact seqd_undivided_mem.2.2
    · exact seqd_divided_mem.1
    · exact seqd_divided_mem.2

/-- A divided-power signed sequence as a word of `(label, multiplicity)` pairs (the sign
forgotten, the `ℕ+` multiplicity coerced). -/
def dpssToKlr (s : QuantumGroup.DividedPowerSignedSequence I) : List (I × ℕ) :=
  s.map fun p => (p.2.1, (p.2.2 : ℕ))

/-- A word as a positive divided-power signed sequence (a multiplicity `0` sent to `1`). -/
def klrToDpss (l : List (I × ℕ)) : QuantumGroup.DividedPowerSignedSequence I :=
  l.map fun p => (1, p.1, p.2.toPNat')

/-- On positive sequences, `s ∈ Seqd(ν)` (KL III's realisation) iff its image lies in
`KLR.seqd ν`. -/
theorem mem_seqd_iff_dpssToKlr (ν : I →₀ ℕ) (s : QuantumGroup.DividedPowerSignedSequence I)
    (hs : s.IsPositive) :
    s ∈ QuantumGroup.DividedPowerSignedSequence.seqd ν ↔ dpssToKlr s ∈ KLR.seqd ν := by
  have hw : s.weight = Finsupp.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero
      ((dpssToKlr s).map fun p => Finsupp.single p.1 p.2).sum := by
    unfold QuantumGroup.DividedPowerSignedSequence.weight dpssToKlr
    induction s with
    | nil => simp
    | cons p s ih =>
      have hp : p.1 = 1 := hs p (List.mem_cons_self ..)
      simp only [List.map_cons, List.sum_cons]
      rw [ih fun q hq => hs q (List.mem_cons_of_mem _ hq), hp,
        Finsupp.mapRange_add (fun a b => Nat.cast_add a b), Finsupp.mapRange_single]
      simp
  have hinj : Function.Injective
      (Finsupp.mapRange (α := I) ((↑) : ℕ → ℤ) Nat.cast_zero) :=
    Finsupp.mapRange_injective _ Nat.cast_zero Nat.cast_injective
  constructor
  · rintro ⟨-, h⟩
    refine ⟨fun q hq => ?_, hinj (hw ▸ h)⟩
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hq
    exact p.2.2.pos
  · rintro ⟨-, h⟩
    exact ⟨hs, hw.trans (congrArg _ h)⟩

/-- Sanity (agreement): `KLR.seqd ν` is the library's other realisation of `Seqd(ν)`,
`QuantumGroup.DividedPowerSignedSequence.seqd ν` (Khovanov–Lauda III recalling I): forgetting the
sign and coercing the multiplicity is a bijection of the one onto the other. -/
theorem bijOn_dpssToKlr_seqd (ν : I →₀ ℕ) :
    Set.BijOn dpssToKlr (QuantumGroup.DividedPowerSignedSequence.seqd ν) (KLR.seqd ν) := by
  have hleft : ∀ u ∈ QuantumGroup.DividedPowerSignedSequence.seqd ν,
      klrToDpss (dpssToKlr u) = u := by
    intro u hu
    unfold klrToDpss dpssToKlr
    rw [List.map_map]
    conv_rhs => rw [← List.map_id u]
    refine List.map_congr_left fun p hp => ?_
    obtain ⟨ε, i, n⟩ := p
    have h1 : ε = 1 := hu.1 _ hp
    subst h1
    simp [PNat.coe_toPNat']
  refine ⟨fun s hs => (mem_seqd_iff_dpssToKlr ν s hs.1).1 hs, fun s hs t ht hst => ?_,
    fun l hl => ?_⟩
  · rw [← hleft s hs, hst, hleft t ht]
  · have hl' : dpssToKlr (klrToDpss l) = l := by
      unfold klrToDpss dpssToKlr
      rw [List.map_map]
      conv_rhs => rw [← List.map_id l]
      refine List.map_congr_left fun p hp => ?_
      have h1 := hl.1 p hp
      simp [PNat.toPNat'_coe h1]
    have hpos : (klrToDpss l).IsPositive := fun p hp => by
      obtain ⟨q, -, rfl⟩ := List.mem_map.1 hp
      rfl
    exact ⟨klrToDpss l, (mem_seqd_iff_dpssToKlr ν _ hpos).2 (hl'.symm ▸ hl), hl'⟩

/-- Sanity: the reduced words of `w₀` for `S_2`, `S_3` and `S_2 × S_2`. -/
theorem youngLongestWord_values :
    KLR.youngLongestWord [2] = [0] ∧ KLR.youngLongestWord [3] = [0, 1, 0] ∧
    KLR.youngLongestWord [2, 2] = [0, 2] := by
  decide

/-- `ψ(1_{i^{(2)}}) = δ_{0,ii} x_{0,ii} 1_{ii}`, `δ = -τ` (the flipped diagram,
the crossing above the dot). -/
theorem klrDividedIdempotentFlip_pair (i : I) : G.klrDividedIdempotentFlip k [(i, 2)] =
    -(Hull.gen _ _ ∅ (.cross ⟨0, by simp⟩ (KLR.expand [(i, 2)])) : G.KlrHull k _) *
      Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ (KLR.expand [(i, 2)])) *
        Hull.gen _ _ ∅ (.idem (KLR.expand [(i, 2)])) := by
  simp only [klrDividedIdempotentFlip, klrDividedDots, klrDividedCrossings]
  rw [show KLR.youngLongestWord ([(i, 2)].map Prod.snd) = [0] from youngLongestWord_values.1]
  simp [List.ofFn_succ]
  rfl

/-- Non-instance: if `1_i` acts by `0` on `M`, then `ch(M, i) = 0`. -/
theorem characterCoeff_eq_zero {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν)
    (i : Fin ν.degree → I)
    (h : ∀ x : M.carrier, (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) • x = 0) (d : ℤ) :
    M.characterCoeff i d = 0 := by
  have h0 : DistribSMul.toLinearMap k M.carrier
      (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) = 0 :=
    LinearMap.ext fun x => h x
  rw [GradedKlrModule.characterCoeff, h0, Submodule.map_zero, finrank_bot, Nat.cast_zero]

open scoped Classical in
/-- Characterisation: `ch(M, i) = Σ_d dim_k (1_i M)_d q^d` when bounded below. -/
theorem characterAt_coeff {ν : I →₀ ℕ} (M : G.GradedKlrModule.{u} k ν) (i : Fin ν.degree → I)
    (h : BddBelow (Function.support (M.characterCoeff i))) (d : ℤ) :
    (M.characterAt i).coeff d = M.characterCoeff i d := by
  rw [GradedKlrModule.characterAt, dif_pos h]
  rfl

/-- `dim_k (1_i L(i))_d = [d = 0]`. -/
theorem characterCoeff_trivialModule (i : I) (d : ℤ) :
    (trivialModule G k i).characterCoeff (fun _ => i) d = if d = 0 then 1 else 0 := by
  rw [GradedKlrModule.characterCoeff, trivialModule_grading]
  by_cases hd : d = 0
  · rw [if_pos hd, if_pos hd]
    have htop : (⊤ : Submodule k (trivialModule G k i).carrier).map
        (DistribSMul.toLinearMap k (trivialModule G k i).carrier
          (Hull.gen _ _ ∅ (.idem fun _ => i) : G.KlrHull k (Finsupp.single i 1).degree)) = ⊤ := by
      refine eq_top_iff.2 fun c _ => ⟨c, Submodule.mem_top, ?_⟩
      show evalOne G k (degree_single_sub_one i) (fun _ => i) (Hull.gen _ _ ∅ (.idem _)) *
        @id k c = @id k c
      rw [evalOne_idem, if_pos rfl, one_mul]
    rw [htop, finrank_top]
    exact_mod_cast Module.finrank_self k
  · rw [if_neg hd, if_neg hd, Submodule.map_bot, finrank_bot, Nat.cast_zero]

/-- `ch(L(i), i) = 1` (`q^0`). -/
theorem characterAt_trivialModule (i : I) :
    (trivialModule G k i).characterAt (fun _ => i) = 1 := by
  have hc : (trivialModule G k i).characterCoeff (fun _ => i) = fun d => if d = 0 then 1 else 0 :=
    funext (characterCoeff_trivialModule G k i)
  have hb : BddBelow (Function.support ((trivialModule G k i).characterCoeff fun _ => i)) :=
    ⟨0, fun d hd => by
      rw [hc, Function.mem_support] at hd
      split_ifs at hd with h
      · exact h.ge
      · exact absurd rfl hd⟩
  rw [GradedKlrModule.characterAt, dif_pos hb]
  ext d
  rw [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_one, hc]
  by_cases h : d = 0 <;> simp [h]

/-- `dim_k (1_i L(i){a})_d = [d = a]`. -/
theorem characterCoeff_trivialModule_shift (i : I) (a d : ℤ) :
    ((trivialModule G k i).shift a).characterCoeff (fun _ => i) d = if d = a then 1 else 0 := by
  have : ((trivialModule G k i).shift a).characterCoeff (fun _ => i) d =
      (trivialModule G k i).characterCoeff (fun _ => i) (d - a) := rfl
  rw [this, characterCoeff_trivialModule]
  exact if_congr sub_eq_zero rfl rfl

/-- `ch(L(i){a}, i) = q^a` (KL: `ch(M{a}) = q^a ch(M)`). -/
theorem characterAt_trivialModule_shift (i : I) (a : ℤ) :
    ((trivialModule G k i).shift a).characterAt (fun _ => i) = HahnSeries.single a 1 := by
  have hc : ((trivialModule G k i).shift a).characterCoeff (fun _ => i) =
      fun d => if d = a then 1 else 0 :=
    funext (characterCoeff_trivialModule_shift G k i a)
  have hb : BddBelow (Function.support
      (((trivialModule G k i).shift a).characterCoeff fun _ => i)) :=
    ⟨a, fun d hd => by
      rw [hc, Function.mem_support] at hd
      split_ifs at hd with h
      · exact h.ge
      · exact absurd rfl hd⟩
  rw [GradedKlrModule.characterAt, dif_pos hb]
  ext d
  rw [HahnSeries.coeff_ofSuppBddBelow, HahnSeries.coeff_single, hc]
  by_cases h : d = a <;> simp [h]

/-- Sanity (characterisation): a simple module and its shifts have one label in `B′`. -/
theorem klrSimpleLabels_shift {ν : I →₀ ℕ} (M N : {M : G.KlrMod.{u} k ν // Simple M}) (a : ℤ)
    (e : M.1 ≅ ⟨N.1.obj.shift a, N.1.property⟩) :
    (⟨ν, Quot.mk _ M⟩ : G.KlrSimpleLabels.{u} k) = ⟨ν, Quot.mk _ N⟩ :=
  congrArg (Sigma.mk ν) (Quot.sound ⟨a, ⟨e⟩⟩)

/-- KL's simple module `L(0)` of `R(α₀)` for the Dynkin graph `A₂` (`⊤` on `Fin 2`) over `ℚ`:
`ℚ` in degree `0`, `1_0` acting by `1`, the dot by `0`. -/
def trivialModuleA₂ : (⊤ : SimpleGraph (Fin 2)).GradedKlrModule.{0} ℚ (Finsupp.single 0 1) :=
  trivialModule _ ℚ 0

/-- The identity morphism `L(0) → L(0)` of graded `R(α₀)`-modules for `A₂` over `ℚ`. -/
def trivialModuleA₂Id : GradedKlrModule.Hom trivialModuleA₂ trivialModuleA₂ :=
  ⟨LinearMap.id, fun _ _ h => h⟩

/-- Non-degeneracy: the carrier of `L(0)` is nonzero. -/
theorem trivialModuleA₂Id_ne_zero : trivialModuleA₂Id.hom ≠ 0 := fun h =>
  one_ne_zero (congrArg (fun f => f (1 : ℚ)) h : (1 : ℚ) = 0)

/-- KL's `R(α₀) ≅ ℚ[x]` acting on `ℚ[x]` for the Dynkin graph `A₂` (`⊤` on `Fin 2`), `x^n` in
degree `2n`: the dot acts by `x`, non-zero and of degree `2` (`polyModule_dot_smul_one`). -/
def polyModuleA₂ : (⊤ : SimpleGraph (Fin 2)).GradedKlrModule.{0} ℚ (Finsupp.single 0 1) :=
  polyModule _ ℚ 0

/-- The surjection `ℚ[x] → L(0)`, `p ↦ p(0)`, of graded `R(α₀)`-modules for `A₂`. -/
def polyModuleA₂ToTrivial : GradedKlrModule.Hom polyModuleA₂ trivialModuleA₂ :=
  polyToTrivial _ ℚ 0

/-- `ℚ[x] → L(0)` is non-zero and not injective (it kills `x`). -/
theorem polyModuleA₂ToTrivial_ne_zero_not_injective :
    polyModuleA₂ToTrivial.hom ≠ 0 ∧ ¬Function.Injective polyModuleA₂ToTrivial.hom := by
  constructor
  · intro h
    have h1 := LinearMap.congr_fun h (@id polyModuleA₂.carrier (1 : MvPolynomial Unit ℚ))
    change MvPolynomial.constantCoeff (1 : MvPolynomial Unit ℚ) = 0 at h1
    exact one_ne_zero (h1.symm.trans (map_one _)).symm
  · intro h
    have h1 := @h (@id polyModuleA₂.carrier (MvPolynomial.X ()))
      (@id polyModuleA₂.carrier (0 : MvPolynomial Unit ℚ)) (by
        show MvPolynomial.constantCoeff (MvPolynomial.X () : MvPolynomial Unit ℚ) =
          MvPolynomial.constantCoeff (0 : MvPolynomial Unit ℚ)
        rw [MvPolynomial.constantCoeff_X, map_zero])
    exact MvPolynomial.X_ne_zero () h1

end SimpleGraph.KlrModuleSanity

namespace SimpleGraph.KlrModuleSanity

universe u'

variable {I : Type*} (G : SimpleGraph I) (k : Type u') [CommRing k]

/-- In `R(ν)-mod`, `IsUniversalProjectiveCover p` is KL's projective cover
condition unfolded: `P` projective, `p` epi, and every epimorphism `g : Q ↠ X` from a projective
`Q` factors as `h ≫ p` with `h` epi (the cover `P_b ↠ Ŝ_b` of a simple module).
Catalogue: qt-def-projective-cover-2. -/
theorem isUniversalProjectiveCover_agreement {ν : I →₀ ℕ} {P X : G.KlrMod.{u'} k ν}
    (p : P ⟶ X) :
    IsUniversalProjectiveCover p ↔ Projective P ∧ Epi p ∧
      ∀ (Q : G.KlrMod.{u'} k ν) (g : Q ⟶ X), Projective Q → Epi g →
        ∃ h : Q ⟶ P, Epi h ∧ h ≫ p = g :=
  ⟨fun h => ⟨h.projective, h.epi, fun _ g hQ hg => h.exists_epi_fac g hQ hg⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, fun g hQ hg => h₃ _ g hQ hg⟩⟩

/-- Sanity (characterisation): in `R(ν)-mod` a projective object is its own projective cover
(`P_i ↠ P_i`, via the identity). Catalogue: qt-def-projective-cover-2. -/
theorem isUniversalProjectiveCover_id {ν : I →₀ ℕ} (P : G.KlrMod.{u'} k ν) [Projective P] :
    IsUniversalProjectiveCover (𝟙 P) :=
  ⟨inferInstance, inferInstance, fun g _ hg => ⟨g, hg, Category.comp_id g⟩⟩

/-- Sanity (agreement): `^ψM` for a right `R(ν)`-module `M` (a left `R(ν)ᵐᵒᵖ`-module) is
`ModuleCat.restrictScalars ψ` of `M`: underlying set `M`, and `b` acts as `m ↦ m · ψ(b)`.
Catalogue: qt-not-twisted-module-notation. -/
theorem restrictScalars_agreement {ν : I →₀ ℕ}
    (ψ : G.KlrHull k ν.degree →+* (G.KlrHull k ν.degree)ᵐᵒᵖ)
    (M : ModuleCat.{u'} (G.KlrHull k ν.degree)ᵐᵒᵖ) (b : G.KlrHull k ν.degree) (m : M) :
    (show M from b • (show (ModuleCat.restrictScalars ψ).obj M from m)) =
      MulOpposite.op (ψ b).unop • m :=
  rfl

/-- `klrPsi` meets every pin of `IsKlrPsi`, on any number of strands,
so the `ψ` of the pinned dualities (`finDualGraded`, `projDualPinned`) can be KL's own.
Catalogue: qt-con-contravariant-duality-on-r-pmod. -/
theorem isKlrPsi_klrPsi (m : ℕ) : G.IsKlrPsi k (G.klrPsi k m).toRingHom :=
  ⟨fun c a => map_smul (G.klrPsi k m) c a, fun i => G.klrPsi_idem k i,
    fun c i => G.klrPsi_cross k c i, fun a i => G.klrPsi_dot k a i⟩

end SimpleGraph.KlrModuleSanity

namespace SimpleGraph.KlrModuleSanity

/-- Sanity: the family `ℚ, 0, 0, …` lies in the direct sum and the constant family `ℚ`
does not, so `piFiniteSupport` is neither always true nor always false.
Catalogue: qt-def-categories-r-mod-r-fmod-r-pmod-of-r-modules. -/
theorem piFiniteSupport_test :
    ObjectProperty.piFiniteSupport (fun _ : ℕ => ModuleCat.{0} ℚ)
        (fun n => if n = 0 then ModuleCat.of ℚ ℚ else ModuleCat.of ℚ PUnit) ∧
      ¬ObjectProperty.piFiniteSupport (fun _ : ℕ => ModuleCat.{0} ℚ)
        fun _ => ModuleCat.of ℚ ℚ := by
  refine ⟨(Set.finite_singleton 0).subset fun n hn => ?_, const_not_mem_piFiniteSupport⟩
  rw [Set.mem_singleton_iff]
  by_contra h
  exact hn (by simp only [if_neg h]; exact ModuleCat.isZero_of_subsingleton _)

/-- for `i = 0^{(2)} 1` the labelling `î` is `0 0 1`: strand `1` carries `0` and
strand `2` carries `1` (not a constant labelling). Catalogue: qt-def-idempotent-1i-for-i-seqd. -/
theorem expand_test :
    KLR.expand [((0 : Fin 2), 2), (1, 1)] ⟨1, by decide⟩ = 0 ∧
      KLR.expand [((0 : Fin 2), 2), (1, 1)] ⟨2, by decide⟩ = 1 := by
  decide

/-- Sanity: `R(α₀)` for `A₂` over `ℚ` is not the one-point type: `1_0 ≠ 0` in it
(`evalOne` sends `1_0` to `1`). Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrHull_idem_ne_zero :
    (Hull.gen _ _ ∅ (.idem fun _ => 0) : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ 1) ≠ 0 := fun h => by
  have := congrArg (evalOne (⊤ : SimpleGraph (Fin 2)) ℚ (m := 1) rfl fun _ => 0) h
  rw [evalOne_idem, if_pos rfl, map_zero] at this
  exact one_ne_zero this

/-- The dots of `1_{0^{(2)}}` are `x_{0,00}` (one dot on the left strand), not the
empty product `1`. Catalogue: qt-def-idempotent-1i-for-i-seqd. -/
theorem klrDividedDots_pair :
    (⊤ : SimpleGraph (Fin 2)).klrDividedDots ℚ [(0, 2)] =
      Hull.gen _ _ ∅ (.dot ⟨0, by simp⟩ (KLR.expand [((0 : Fin 2), 2)])) := by
  simp [klrDividedDots, List.ofFn_succ]
  rfl

/-- Sanity: the crossings of `1_{0^{(2)}}` along the word `[0]` are `δ_{0,00} = -τ_{0,00}`,
not the empty product `1`. Catalogue: qt-def-idempotent-1i-for-i-seqd. -/
theorem klrDividedCrossings_pair :
    (⊤ : SimpleGraph (Fin 2)).klrDividedCrossings ℚ [(0, 2)] [0] =
      -Hull.gen _ _ ∅ (.cross ⟨0, by simp⟩ (KLR.expand [((0 : Fin 2), 2)])) := by
  first
  | rfl
  | simp [klrDividedCrossings]

/-- Sanity: `ch(L(0))` at its only sequence `0` is `1 = q^0`, not the zero character.
Catalogue: qt-def-character-ch-m-of-a-graded-r-module. -/
theorem character_trivialModule :
    (trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).character
        ⟨fun _ => 0, by rw [seq_single]; exact Set.mem_singleton _⟩ = 1 :=
  characterAt_trivialModule _ ℚ 0

/-- Sanity: for every `ψ`, `P̄` of `P = ℚ[x]` (`R(α₀)` for `A₂`) is not the zero module:
it contains `p ↦ p(x) 1_0 ≠ 0`. Catalogue: qt-con-contravariant-duality-on-r-pmod. -/
theorem projDual_polyModule_ne_zero
    (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
      ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ) :
    (show (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).projDual ψ from
      polyToHull (⊤ : SimpleGraph (Fin 2)) ℚ 0) ≠ 0 :=
  (polyToHull_mem_projDualGradedPart _ ℚ 0).2.1

/-- Sanity: for every `ψ`, the functor `P ↦ P̄` is not the zero functor: its value at
`ℚ[x]` contains `p ↦ p(x) 1_0 ≠ 0`. Catalogue: qt-con-contravariant-duality-on-r-pmod. -/
theorem projDualFunctor_obj_polyModule_ne_zero
    (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
      ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ) :
    (show (GradedKlrModule.projDualFunctor ψ).obj
        (Opposite.op (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0)) from
      polyToHull (⊤ : SimpleGraph (Fin 2)) ℚ 0) ≠ 0 :=
  (polyToHull_mem_projDualGradedPart _ ℚ 0).2.1

/-- For every `ψ`, `L(0)^{*ψ}` is not the zero module: the form `id : ℚ → ℚ` is a
non-zero element. Catalogue: qt-def-contravariant-duality-functor-on-r-fmod. -/
theorem finDual_trivialModule_ne_zero
    (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
      ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ) :
    (show (trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).finDual ψ from
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ≠ 0 := fun h =>
  one_ne_zero (LinearMap.congr_fun (show (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 0 from h) 1)

/-- Sanity: for every `ψ`, the functor `M ↦ M^{*ψ}` is not the zero functor: its value at
`L(0)` contains the non-zero form `id : ℚ → ℚ`.
Catalogue: qt-def-contravariant-duality-functor-on-r-fmod. -/
theorem finDualFunctor_obj_trivialModule_ne_zero
    (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
      ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ) :
    (show (GradedKlrModule.finDualFunctor ψ).obj
        (Opposite.op (trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0)) from
      (LinearMap.id : ℚ →ₗ[ℚ] ℚ)) ≠ 0 := fun h =>
  one_ne_zero (LinearMap.congr_fun (show (LinearMap.id : ℚ →ₗ[ℚ] ℚ) = 0 from h) 1)

/-- At `P = ℚ[x]` (`R(α₀)` for `A₂`) and `f = (p ↦ p(x) 1_0)`, for `ψ` fixing the dot, the
dot acting on `f ∈ HOM(P, R)^ψ`, evaluated at `1`, is the dot `x_{0,0} ≠ 0`. -/
theorem polyToHull_dot_smul_one_ne_zero
    (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
      ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ)
    (hdot : ψ (Hull.gen _ _ ∅ (.dot ⟨0, by rw [Finsupp.degree_single]; exact Nat.one_pos⟩
        fun _ => 0)) =
      MulOpposite.op (Hull.gen _ _ ∅ (.dot ⟨0, by rw [Finsupp.degree_single]; exact Nat.one_pos⟩
        fun _ => 0) :
          (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)) :
    (show (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier →ₗ[(⊤ : SimpleGraph (Fin 2)).KlrHull
        ℚ (Finsupp.single (0 : Fin 2) 1).degree] (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ
          (Finsupp.single (0 : Fin 2) 1).degree from
      ((Hull.gen _ _ ∅ (.dot ⟨0, by rw [Finsupp.degree_single]; exact Nat.one_pos⟩ fun _ => 0) :
          (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree) •
        (show (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).projDual ψ from
          polyToHull (⊤ : SimpleGraph (Fin 2)) ℚ 0)))
      (@id (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier (1 : MvPolynomial Unit ℚ)) ≠ 0 := by
  change polyToHull (⊤ : SimpleGraph (Fin 2)) ℚ 0 _ * (ψ _).unop ≠ 0
  rw [hdot, MulOpposite.unop_op]
  intro h
  have h₁ : polyToHull (⊤ : SimpleGraph (Fin 2)) ℚ 0
      (@id (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier (1 : MvPolynomial Unit ℚ)) =
        Hull.gen _ _ ∅ (.idem fun _ => 0) := by
    show polyLift _ ℚ 0 1 * _ = _
    rw [map_one, one_mul]
  rw [h₁, idem_mul_dot, if_pos rfl] at h
  have h₂ := congrArg (evalPoly (⊤ : SimpleGraph (Fin 2)) ℚ (degree_single_sub_one 0)
    fun _ => 0) h
  rw [evalPoly_dot, if_pos rfl, map_zero] at h₂
  exact MvPolynomial.X_ne_zero () h₂

/-- For every `ψ` pinned on the generators, some `f ∈ P̄` has `x_{0,0} f ≠ 0`
(`P = ℚ[x]`, `R(α₀)` for `A₂`): the dot acts on `P̄` by a non-zero map. Under an unpinned `ψ`
such as `1_j ↦ 1_j`, `x ↦ 0` it acts by `0` on every `P̄`.
Catalogue: qt-con-contravariant-duality-on-r-pmod. -/
theorem projDualPinned_dot_smul_ne_zero :
    ∀ (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
        ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ)
      (hψ : (⊤ : SimpleGraph (Fin 2)).IsKlrPsi ℚ ψ),
      ∃ (P : (⊤ : SimpleGraph (Fin 2)).GradedKlrModule.{0} ℚ (Finsupp.single 0 1))
        (f : P.carrier →ₗ[(⊤ : SimpleGraph (Fin 2)).KlrHull ℚ
          (Finsupp.single (0 : Fin 2) 1).degree] (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ
            (Finsupp.single (0 : Fin 2) 1).degree) (p : P.carrier),
        (show P.carrier →ₗ[(⊤ : SimpleGraph (Fin 2)).KlrHull ℚ
          (Finsupp.single (0 : Fin 2) 1).degree] (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ
            (Finsupp.single (0 : Fin 2) 1).degree from
          ((Hull.gen _ _ ∅ (.dot ⟨0, by rw [Finsupp.degree_single]; exact Nat.one_pos⟩
              fun _ => 0) :
              (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree) •
            (show P.projDualPinned ψ hψ from f))) p ≠ 0 :=
  fun ψ hψ => ⟨polyModule _ ℚ 0, polyToHull _ ℚ 0,
    @id (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier (1 : MvPolynomial Unit ℚ),
    polyToHull_dot_smul_one_ne_zero ψ (hψ.2.2.2 _ _)⟩

/-- Sanity: for every pinned `ψ`, in `ℚ[x]^{*ψ}` the coefficient of `x` is sent by the dot
to a form that is `1` at `1` (`(x φ)(1) = φ(x)`), so the dot acts on `M^{*ψ}` by a non-zero map.
Catalogue: qt-def-contravariant-duality-functor-on-r-fmod. -/
theorem finDualPinned_dot_smul_ne_zero :
    ∀ (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
        ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ)
      (hψ : (⊤ : SimpleGraph (Fin 2)).IsKlrPsi ℚ ψ),
      (show Module.Dual ℚ (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier from
        ((Hull.gen _ _ ∅ (.dot ⟨0, by rw [Finsupp.degree_single]; exact Nat.one_pos⟩ fun _ => 0) :
            (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree) •
          (show (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).finDualPinned ψ hψ from
            (MvPolynomial.lcoeff ℚ (Finsupp.single () 1) :
              Module.Dual ℚ (MvPolynomial Unit ℚ)))))
        (@id (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier (1 : MvPolynomial Unit ℚ)) = 1 :=
  fun ψ hψ => by
    refine (finDualPinned_dot_smul_apply _ ℚ ψ hψ _ _ _ _ _).trans ?_
    rw [(polyModule_dot_smul_one _ ℚ 0).1]
    show MvPolynomial.coeff (Finsupp.single () 1) (MvPolynomial.X () : MvPolynomial Unit ℚ) = 1
    rw [MvPolynomial.coeff_X, if_pos rfl]

/-- At KL's `ψ` on one strand, `L(0){1}^{*ψ}` is all in degree `-1` and has
nothing in degree `1`. Catalogue: qt-def-contravariant-duality-functor-on-r-fmod. -/
theorem finDualGraded_trivialModule_shift_grading :
    (((trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).shift 1).finDualGraded
        (psiOne _ ℚ (degree_single_sub_one (0 : Fin 2)) 1).toRingHom
        (isKlrPsi_psiOne _ ℚ (degree_single_sub_one (0 : Fin 2)))
        (Module.Finite.self ℚ)).grading (-1) = ⊤ ∧
      (((trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).shift 1).finDualGraded
        (psiOne _ ℚ (degree_single_sub_one (0 : Fin 2)) 1).toRingHom
        (isKlrPsi_psiOne _ ℚ (degree_single_sub_one (0 : Fin 2)))
        (Module.Finite.self ℚ)).grading 1 = ⊥ :=
  ⟨finDualGradedPart_trivialModule_shift_neg_one _ ℚ 0,
    finDualGradedPart_trivialModule_shift_one _ ℚ 0⟩

/-- For every pinned `ψ`, the duality functor on `R(α₀)-fmod` takes `L(0){1}` to
a module all in degree `-1`, nothing in degree `1` (`(M^{*ψ})_d = (M_{-d})^*`).
Catalogue: qt-def-contravariant-duality-functor-on-r-fmod. -/
theorem finDualFunctorPinned_obj_trivialModule_shift_grading :
    ∀ (ψ : (⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree →+*
        ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ (Finsupp.single (0 : Fin 2) 1).degree)ᵐᵒᵖ)
      (hψ : (⊤ : SimpleGraph (Fin 2)).IsKlrPsi ℚ ψ),
      ((GradedKlrModule.finDualFunctorPinned ψ hψ).obj (Opposite.op
        ⟨(trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).shift 1, Module.Finite.self ℚ⟩)).obj.grading
          (-1) = ⊤ ∧
      ((GradedKlrModule.finDualFunctorPinned ψ hψ).obj (Opposite.op
        ⟨(trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).shift 1, Module.Finite.self ℚ⟩)).obj.grading
          1 = ⊥ :=
  fun _ _ => ⟨finDualGradedPart_trivialModule_shift_neg_one _ ℚ 0,
    finDualGradedPart_trivialModule_shift_one _ ℚ 0⟩

/-- Sanity: KL's `ψ` on `R(α₀)` for `A₂` (`1_j`, the dot fixed) meets the pins, and
`x ↦ 0` does not. Catalogue: qt-con-contravariant-duality-on-r-pmod. -/
theorem isKlrPsi_psiOne_A₂ :
    (⊤ : SimpleGraph (Fin 2)).IsKlrPsi ℚ
        (psiOne _ ℚ (degree_single_sub_one (0 : Fin 2)) 1).toRingHom ∧
      ¬ (⊤ : SimpleGraph (Fin 2)).IsKlrPsi ℚ
        (psiOne _ ℚ (degree_single_sub_one (0 : Fin 2)) 0).toRingHom :=
  ⟨isKlrPsi_psiOne _ ℚ _, (psiOne_zero_not_isKlrPsi _ ℚ 0).2⟩

/-- `dim_ℚ (1_0 L(0){1})_d` is `1` at `d = 1` and `0` at `d = 0`, so
`shiftFunctor 1` moves the degree of `L(0)` (it is not the identity functor).
Catalogue: qt-not-graded-hom-spaces-and-the-shift-functor. -/
theorem characterCoeff_shiftFunctor_obj_trivialModule :
    ((GradedKlrModule.shiftFunctor 1).obj
        (trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0)).characterCoeff (fun _ => 0) 1 = 1 ∧
      ((GradedKlrModule.shiftFunctor 1).obj
        (trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0)).characterCoeff (fun _ => 0) 0 = 0 :=
  ⟨(characterCoeff_trivialModule_shift _ ℚ 0 1 1).trans (if_pos rfl),
    (characterCoeff_trivialModule_shift _ ℚ 0 1 0).trans (if_neg (by decide))⟩

/-- An object of a full subcategory whose underlying object is zero is zero. -/
theorem isZero_fullSubcategory_of_isZero {C : Type*} [Category C] {P : ObjectProperty C}
    {X : P.FullSubcategory} (h : IsZero X.obj) : IsZero X :=
  ⟨fun Y => ⟨⟨⟨ObjectProperty.homMk (h.to_ Y.obj)⟩,
      fun _ => ObjectProperty.hom_ext _ (h.eq_of_src _ _)⟩⟩,
    fun Y => ⟨⟨⟨ObjectProperty.homMk (h.from_ Y.obj)⟩,
      fun _ => ObjectProperty.hom_ext _ (h.eq_of_tgt _ _)⟩⟩⟩

/-- The zero graded `R(ν)`-module (`PUnit`) for `A₂` over `ℚ`, the filler of the direct
sums below. -/
def zeroModuleA₂ (ν : Fin 2 →₀ ℕ) : (⊤ : SimpleGraph (Fin 2)).GradedKlrModule.{0} ℚ ν where
  carrier := PUnit
  grading _ := ⊤
  isInternal := by
    haveI : Subsingleton (Submodule ℚ PUnit.{1}) := (Submodule.subsingleton_iff ℚ).2 inferInstance
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨fun _ => disjoint_iff.2 (Subsingleton.elim _ _), Subsingleton.elim _ _⟩
  gen_smul_mem _ _ _ _ := Submodule.mem_top
  klrUnit_smul _ := Subsingleton.elim _ _

/-- The zero module is finitely generated over `R(ν)`. -/
theorem zeroModuleA₂_finite (ν : Fin 2 →₀ ℕ) :
    Module.Finite ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ ν.degree) (zeroModuleA₂ ν).carrier := by
  haveI : Subsingleton (Submodule ((⊤ : SimpleGraph (Fin 2)).KlrHull ℚ ν.degree)
      (zeroModuleA₂ ν).carrier) :=
    (Submodule.subsingleton_iff _).2 (inferInstanceAs (Subsingleton PUnit))
  exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩

/-- The zero module is finite-dimensional over `ℚ`. -/
theorem zeroModuleA₂_finite_rat (ν : Fin 2 →₀ ℕ) : Module.Finite ℚ (zeroModuleA₂ ν).carrier := by
  haveI : Subsingleton (Submodule ℚ (zeroModuleA₂ ν).carrier) :=
    (Submodule.subsingleton_iff _).2 (inferInstanceAs (Subsingleton PUnit))
  exact ⟨⟨∅, Subsingleton.elim _ _⟩⟩

/-- The zero module is a zero object of graded `R(ν)`-modules. -/
theorem isZero_zeroModuleA₂ (ν : Fin 2 →₀ ℕ) : IsZero (zeroModuleA₂ ν) :=
  ⟨fun Y => ⟨⟨⟨⟨0, fun _ _ _ => zero_mem _⟩⟩, fun f => GradedKlrModule.Hom.ext
      (LinearMap.ext fun x => by
        have hx : x = 0 := Subsingleton.elim (α := PUnit) x 0
        subst hx
        exact (map_zero f.hom).trans (map_zero _).symm)⟩⟩,
    fun Y => ⟨⟨⟨⟨0, fun _ _ _ => zero_mem _⟩⟩, fun _ => GradedKlrModule.Hom.ext
      (LinearMap.ext fun _ => Subsingleton.elim (α := PUnit) _ _)⟩⟩⟩

/-- The zero module is projective in `R(ν)-mod`. -/
theorem projective_zeroModuleA₂ (ν : Fin 2 →₀ ℕ) :
    Projective (C := (⊤ : SimpleGraph (Fin 2)).KlrMod.{0} ℚ ν)
      ⟨zeroModuleA₂ ν, zeroModuleA₂_finite ν⟩ :=
  ⟨fun _ _ _ => ⟨(isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν)).to_ _,
    (isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν)).eq_of_src _ _⟩⟩

/-- The zero object of `R-mod` for `A₂` over `ℚ`. -/
def klrModSumZero : (⊤ : SimpleGraph (Fin 2)).KlrModSum.{0} ℚ :=
  ⟨fun ν => ⟨zeroModuleA₂ ν, zeroModuleA₂_finite ν⟩, Set.finite_empty.subset fun ν hν =>
    hν (isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν))⟩

/-- `L(0)` in the summand `ν = α₀` of `R-mod` for `A₂` over `ℚ`, zero elsewhere. -/
def klrModSumL : (⊤ : SimpleGraph (Fin 2)).KlrModSum.{0} ℚ :=
  ⟨fun ν => if h : ν = Finsupp.single 0 1 then
      h ▸ ⟨trivialModule _ ℚ 0, (trivialModule_finite _ ℚ 0).2⟩
    else ⟨zeroModuleA₂ ν, zeroModuleA₂_finite ν⟩,
    (Set.finite_singleton (Finsupp.single 0 1)).subset fun ν hν => by
      rw [Set.mem_singleton_iff]
      by_contra h
      exact hν (by
        simp only [dif_neg h]
        exact isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν))⟩

/-- `R-mod` for `A₂` over `ℚ` is not the one-point type: `L(0)` placed in the
summand `α₀` differs from the zero family (its `α₀` carrier `ℚ` is not a subsingleton).
Catalogue: qt-def-categories-r-mod-r-fmod-r-pmod-of-r-modules. -/
theorem klrModSum_test :
    (klrModSumL : (⊤ : SimpleGraph (Fin 2)).KlrModSum.{0} ℚ) ≠ klrModSumZero := fun h => by
  have hs : Subsingleton (klrModSumL.obj (Finsupp.single 0 1)).obj.carrier := by
    rw [h]; exact inferInstanceAs (Subsingleton PUnit)
  have hL : klrModSumL.obj (Finsupp.single 0 1) =
      ⟨trivialModule _ ℚ 0, (trivialModule_finite _ ℚ 0).2⟩ := dif_pos rfl
  rw [hL] at hs
  exact one_ne_zero (@Subsingleton.elim ℚ hs 1 0)

/-- The zero object of `R-fmod` for `A₂` over `ℚ`. -/
def klrFModSumZero : (⊤ : SimpleGraph (Fin 2)).KlrFModSum.{0} ℚ :=
  ⟨fun ν => ⟨zeroModuleA₂ ν, zeroModuleA₂_finite_rat ν⟩, Set.finite_empty.subset fun ν hν =>
    hν (isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν))⟩

/-- `L(0)` in the summand `ν = α₀` of `R-fmod` for `A₂` over `ℚ`, zero elsewhere. -/
def klrFModSumL : (⊤ : SimpleGraph (Fin 2)).KlrFModSum.{0} ℚ :=
  ⟨fun ν => if h : ν = Finsupp.single 0 1 then
      h ▸ ⟨trivialModule _ ℚ 0, (trivialModule_finite _ ℚ 0).1⟩
    else ⟨zeroModuleA₂ ν, zeroModuleA₂_finite_rat ν⟩,
    (Set.finite_singleton (Finsupp.single 0 1)).subset fun ν hν => by
      rw [Set.mem_singleton_iff]
      by_contra h
      exact hν (by
        simp only [dif_neg h]
        exact isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν))⟩

/-- `R-fmod` for `A₂` over `ℚ` is not the one-point type: `L(0)` placed in the
summand `α₀` differs from the zero family (its `α₀` carrier `ℚ` is not a subsingleton).
Catalogue: qt-def-categories-r-mod-r-fmod-r-pmod-of-r-modules. -/
theorem klrFModSum_test :
    (klrFModSumL : (⊤ : SimpleGraph (Fin 2)).KlrFModSum.{0} ℚ) ≠ klrFModSumZero := fun h => by
  have hs : Subsingleton (klrFModSumL.obj (Finsupp.single 0 1)).obj.carrier := by
    rw [h]; exact inferInstanceAs (Subsingleton PUnit)
  have hL : klrFModSumL.obj (Finsupp.single 0 1) =
      ⟨trivialModule _ ℚ 0, (trivialModule_finite _ ℚ 0).1⟩ := dif_pos rfl
  rw [hL] at hs
  exact one_ne_zero (@Subsingleton.elim ℚ hs 1 0)

/-- The zero object of `R-pmod` for `A₂` over `ℚ`. -/
def klrPModSumZero : (⊤ : SimpleGraph (Fin 2)).KlrPModSum.{0} ℚ :=
  ⟨fun ν => ⟨⟨zeroModuleA₂ ν, zeroModuleA₂_finite ν⟩, projective_zeroModuleA₂ ν⟩,
    Set.finite_empty.subset fun ν hν => hν (isZero_fullSubcategory_of_isZero
      (isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν)))⟩

/-- `R(α₀) ≅ ℚ[x]` in the summand `ν = α₀` of `R-pmod` for `A₂` over `ℚ`, zero elsewhere. -/
def klrPModSumPoly : (⊤ : SimpleGraph (Fin 2)).KlrPModSum.{0} ℚ :=
  ⟨fun ν => if h : ν = Finsupp.single 0 1 then
      h ▸ ⟨⟨polyModule _ ℚ 0, (polyModule_finite_not_finite _ ℚ 0).1⟩, polyModule_projective _ ℚ 0⟩
    else ⟨⟨zeroModuleA₂ ν, zeroModuleA₂_finite ν⟩, projective_zeroModuleA₂ ν⟩,
    (Set.finite_singleton (Finsupp.single 0 1)).subset fun ν hν => by
      rw [Set.mem_singleton_iff]
      by_contra h
      exact hν (by
        simp only [dif_neg h]
        exact isZero_fullSubcategory_of_isZero
          (isZero_fullSubcategory_of_isZero (isZero_zeroModuleA₂ ν)))⟩

/-- `R-pmod` for `A₂` over `ℚ` is not the one-point type: `R(α₀) ≅ ℚ[x]` placed
in the summand `α₀` differs from the zero family (its `α₀` carrier `ℚ[x]` is not a subsingleton).
Catalogue: qt-def-categories-r-mod-r-fmod-r-pmod-of-r-modules. -/
theorem klrPModSum_test :
    (klrPModSumPoly : (⊤ : SimpleGraph (Fin 2)).KlrPModSum.{0} ℚ) ≠ klrPModSumZero := fun h => by
  have hs : Subsingleton (klrPModSumPoly.obj (Finsupp.single 0 1)).obj.obj.carrier := by
    rw [h]; exact inferInstanceAs (Subsingleton PUnit)
  have hP : klrPModSumPoly.obj (Finsupp.single 0 1) =
      ⟨⟨polyModule _ ℚ 0, (polyModule_finite_not_finite _ ℚ 0).1⟩,
        polyModule_projective _ ℚ 0⟩ := dif_pos rfl
  rw [hP] at hs
  exact one_ne_zero (@Subsingleton.elim (MvPolynomial Unit ℚ) hs 1 0)

end SimpleGraph.KlrModuleSanity

namespace SimpleGraph.KlrModuleSanity

/-- In `R(α₀)-mod` for `A₂` (`⊤` on `Fin 2`) over `ℚ`, the module `ℚ[x]` (KL's
`R(α₀)`, cyclic on `1`) is an object and is projective, `L(0)` (`ℚ` in degree `0`, the dot by `0`)
is an object and is not projective, and the object `ℚ[x]` is infinite-dimensional over `ℚ`. So the
category holds two objects told apart by projectivity, and it is not `R(α₀)-fmod`. A `KlrMod` that
accepted no module, or only the finite-dimensional ones, fails here.
Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrMod_test :
    Projective (⟨polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0, (polyModule_finite_not_finite _ ℚ 0).1⟩ :
        (⊤ : SimpleGraph (Fin 2)).KlrMod.{0} ℚ (Finsupp.single 0 1)) ∧
      ¬Projective (⟨trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0, (trivialModule_finite _ ℚ 0).2⟩ :
        (⊤ : SimpleGraph (Fin 2)).KlrMod.{0} ℚ (Finsupp.single 0 1)) ∧
      ¬Module.Finite ℚ (⟨polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0,
        (polyModule_finite_not_finite _ ℚ 0).1⟩ :
          (⊤ : SimpleGraph (Fin 2)).KlrMod.{0} ℚ (Finsupp.single 0 1)).obj.carrier :=
  ⟨polyModule_projective _ ℚ 0, trivialModule_not_projective _ ℚ 0,
    (polyModule_finite_not_finite _ ℚ 0).2⟩

/-- In `R(α₀)-fmod` for `A₂` over `ℚ`, `L(0)` (`ℚ`, dimension `1`) is an object,
and `ℚ[x]` (infinite-dimensional over `ℚ`, though cyclic over `R(α₀)`) is not. A `KlrFMod` that
took every module, or the finitely generated ones of `R(α₀)-mod`, fails the second half; one that
took none fails the first. Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrFMod_test :
    (∃ M : (⊤ : SimpleGraph (Fin 2)).KlrFMod.{0} ℚ (Finsupp.single 0 1),
        M.obj = trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0) ∧
      ¬∃ M : (⊤ : SimpleGraph (Fin 2)).KlrFMod.{0} ℚ (Finsupp.single 0 1),
        M.obj = polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0 := by
  refine ⟨⟨⟨trivialModule _ ℚ 0, (trivialModule_finite _ ℚ 0).1⟩, rfl⟩, ?_⟩
  rintro ⟨⟨M, hMf⟩, hM⟩
  change M = _ at hM
  subst hM
  exact (polyModule_finite_not_finite _ ℚ 0).2 hMf

/-- In `R(α₀)-pmod` for `A₂` over `ℚ`, `ℚ[x] ≅ R(α₀)` is an object (it is
projective: a map out of it is fixed by the image of `1`), and `L(0)` is not (the identity of
`L(0)` does not lift along `ℚ[x] ↠ L(0)`, `p ↦ p(0)`). A `KlrPMod` that took every object of
`R(α₀)-mod` fails the second half. Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrPMod_test :
    (∃ P : (⊤ : SimpleGraph (Fin 2)).KlrPMod.{0} ℚ (Finsupp.single 0 1),
        P.obj.obj = polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0) ∧
      ¬∃ P : (⊤ : SimpleGraph (Fin 2)).KlrPMod.{0} ℚ (Finsupp.single 0 1),
        P.obj.obj = trivialModule (⊤ : SimpleGraph (Fin 2)) ℚ 0 := by
  refine ⟨⟨⟨⟨polyModule _ ℚ 0, (polyModule_finite_not_finite _ ℚ 0).1⟩,
    polyModule_projective _ ℚ 0⟩, rfl⟩, ?_⟩
  rintro ⟨⟨⟨M, hMf⟩, hP⟩, hM⟩
  change M = _ at hM
  subst hM
  exact trivialModule_not_projective _ ℚ 0 hP

/-- On `ℚ[x]` (`R(α₀)` for `A₂`, `x^n` in degree `2n`) the map `x ·` sends degree
`d` to degree `d + 2`, so it lies in `Hom(ℚ[x], ℚ[x]{-2})` (the maps `M_d → N_{d-a}` at `a = -2`)
and not in `Hom(ℚ[x], ℚ[x]{2})`: at `1` (degree `0`) its value `x` has degree `2`, not `0 - 2`.
A `gradedHom` with the opposite sign, or with every map (or none), fails here.
Catalogue: qt-not-graded-hom-spaces-and-the-shift-functor. -/
theorem gradedHom_polyDotMul_test :
    polyDotMul (⊤ : SimpleGraph (Fin 2)) ℚ 0 ∈
        (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).gradedHom (polyModule _ ℚ 0) (-2) ∧
      polyDotMul (⊤ : SimpleGraph (Fin 2)) ℚ 0 ∉
        (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).gradedHom (polyModule _ ℚ 0) 2 := by
  refine ⟨?_, fun h => ?_⟩
  · intro d p hp
    have hp' : MvPolynomial.IsWeightedHomogeneous (fun _ : Unit => (2 : ℤ))
        (show MvPolynomial Unit ℚ from p) d :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hp
    show MvPolynomial.X () * (show MvPolynomial Unit ℚ from p) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Unit => (2 : ℤ)) (d - -2)
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule, sub_neg_eq_add, add_comm]
    exact (MvPolynomial.isWeightedHomogeneous_X ℚ _ ()).mul hp'
  · have hone : @id (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier
        (1 : MvPolynomial Unit ℚ) ∈ (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).grading 0 :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_one ℚ _)
    have hx := h 0 _ hone
    change MvPolynomial.X () * (1 : MvPolynomial Unit ℚ) ∈
      MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Unit => (2 : ℤ)) (0 - 2) at hx
    rw [mul_one, MvPolynomial.mem_weightedHomogeneousSubmodule] at hx
    have hw := hx (show MvPolynomial.coeff (Finsupp.single () 1)
      (MvPolynomial.X () : MvPolynomial Unit ℚ) ≠ 0 by simp [MvPolynomial.coeff_X])
    norm_num [Finsupp.weight_single] at hw

/-- On `ℚ[x]` (`R(α₀)` for `A₂`, `x^n` in degree `2n`) the form `p ↦` (the
coefficient of `x` in `p`) vanishes on every `ℚ[x]_e` with `e ≠ 2`, so it lies in the part of
degree `-2` of `ℚ[x]^*` (`(M^*)_d = (M_{-d})^*`, `d = -2`), and it is `1` at `x ∈ ℚ[x]_2`, so it
does not lie in the part of degree `2`. A `finDualGradedPart` without the sign (`(M_d)^*` in
degree `d`), or `⊤`, or `⊥`, fails here.
Catalogue: qt-def-contravariant-duality-functor-on-r-fmod. -/
theorem finDualGradedPart_polyModule_test :
    (show Module.Dual ℚ (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier from
        MvPolynomial.lcoeff ℚ (Finsupp.single () 1)) ∈
        (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).finDualGradedPart (-2) ∧
      (show Module.Dual ℚ (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier from
        MvPolynomial.lcoeff ℚ (Finsupp.single () 1)) ∉
        (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).finDualGradedPart 2 := by
  unfold GradedKlrModule.finDualGradedPart
  refine ⟨(Submodule.mem_dualAnnihilator _).2 fun w hw => ?_, fun h => ?_⟩
  · have hle : ∀ e : ℤ, e ≠ - -2 → (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).grading e ≤
        LinearMap.ker (show Module.Dual ℚ (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier from
          MvPolynomial.lcoeff ℚ (Finsupp.single () 1)) := fun e he p hp => by
      rw [LinearMap.mem_ker]
      change MvPolynomial.coeff (Finsupp.single () 1) (@id (MvPolynomial Unit ℚ) p) = 0
      by_contra hc
      have hw := ((MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).1 hp) hc
      norm_num [Finsupp.weight_single] at hw
      exact he (by omega)
    exact LinearMap.mem_ker.1 (iSup₂_le hle hw)
  · have hX : @id (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).carrier
        (MvPolynomial.X () : MvPolynomial Unit ℚ) ∈
          (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).grading 2 :=
      (MvPolynomial.mem_weightedHomogeneousSubmodule _ _ _ _).2
        (MvPolynomial.isWeightedHomogeneous_X ℚ _ ())
    have h1 := (Submodule.mem_dualAnnihilator _).1 h _ (le_iSup₂_of_le (f := fun (e : ℤ)
      (_ : e ≠ -(2 : ℤ)) => (polyModule (⊤ : SimpleGraph (Fin 2)) ℚ 0).grading e) 2
        (by norm_num) le_rfl hX)
    change MvPolynomial.coeff (Finsupp.single () 1) (MvPolynomial.X () : MvPolynomial Unit ℚ) = 0
      at h1
    rw [MvPolynomial.coeff_X] at h1
    simp at h1

end SimpleGraph.KlrModuleSanity

namespace SimpleGraph.KlrModuleSanity

/-- In a ring, `a b - c a = -d` gives `(-a) b - c (-a) = d`. -/
theorem ring_neg_comm_of {R : Type*} [Ring R] (a b c d : R) (h : a * b - c * a = -d) :
    -a * b - c * -a = d := by
  rw [neg_mul, mul_neg, sub_neg_eq_add, neg_add_eq_sub, ← neg_sub, h, neg_neg]

/-- In a ring, from `e² = e`, `t = e t e`, `t² = 0` and `t x - x' t = -e`, the element
`x (-t) e` is an idempotent. -/
theorem ring_idem_of {R : Type*} [Ring R] (x x' t e : R) (hee : e * e = e) (ht : t = e * t * e)
    (htt : t * t = 0) (hmix : t * x - x' * t = -e) :
    x * -t * e * (x * -t * e) = x * -t * e := by
  have hte : t * e = t := by rw [ht, mul_assoc, hee]
  have het : e * t = t := by rw [ht, ← mul_assoc, ← mul_assoc, hee]
  have hmix' : t * x = x' * t - e := by
    rw [sub_eq_iff_eq_add] at hmix
    rw [hmix]
    abel
  have h1 : x * -t * e = -(x * t) := by rw [mul_neg, neg_mul, mul_assoc, hte]
  rw [h1, neg_mul_neg, mul_assoc, ← mul_assoc t x t, hmix', sub_mul, mul_assoc x' t t, htt,
    mul_zero, zero_sub, mul_neg, het]

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- On equal labels `ν_c = ν_{c+1}` the transposition `s_c` fixes the sequence `ν`. -/
theorem comp_sw_eq {m : ℕ} (c : Fin (m - 1)) (ν : Fin m → I) (h : ν (lft c) = ν (rgt c)) :
    ν ∘ sw c = ν := by
  funext a
  simp only [Function.comp_apply, sw]
  by_cases ha : a = lft c
  · subst ha
    rw [Equiv.swap_apply_left, h]
  · by_cases hb : a = rgt c
    · subst hb
      rw [Equiv.swap_apply_right, h]
    · rw [Equiv.swap_apply_of_ne_of_ne ha hb]

/-- `τ_c x_c - x_{c+1} τ_c = -1_ν` on equal labels (the mixed relation of the hull). -/
theorem cross_dot_sub {m : ℕ} (c : Fin (m - 1)) (ν : Fin m → I) (h : ν (lft c) = ν (rgt c)) :
    (Hull.gen _ _ ∅ (.cross c ν) : G.KlrHull k m) * Hull.gen _ _ ∅ (.dot (lft c) ν) -
      Hull.gen _ _ ∅ (.dot (rgt c) ν) * Hull.gen _ _ ∅ (.cross c ν) =
      -Hull.gen _ _ ∅ (.idem ν) := by
  have e := RingQuot.mkAlgHom_rel k
    (s := fun a b => Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b ∨
      a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0) (Or.inl (Rel.mixed c (lft c) ν))
  rw [if_pos h, if_pos rfl, map_neg, map_sub, map_mul, map_mul, comp_sw_eq c ν h,
    show sw c (lft c) = rgt c from Equiv.swap_apply_left _ _] at e
  exact e

/-- `τ_c τ_c = 0` on equal labels (the quadratic relation, `Q_{ii} = 0`). -/
theorem cross_mul_cross {m : ℕ} (c : Fin (m - 1)) (ν : Fin m → I) (h : ν (lft c) = ν (rgt c)) :
    (Hull.gen _ _ ∅ (.cross c ν) : G.KlrHull k m) * Hull.gen _ _ ∅ (.cross c ν) = 0 := by
  have e := RingQuot.mkAlgHom_rel k
    (s := fun a b => Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b ∨
      a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0) (Or.inl (Rel.quad c ν))
  rw [map_mul, comp_sw_eq c ν h] at e
  refine e.trans ?_
  simp [Matrix.map_apply, h, SimpleGraph.klrQ, evalMul]

/-- `τ_c = 1_ν τ_c 1_ν` on equal labels. -/
theorem cross_sandwich {m : ℕ} (c : Fin (m - 1)) (ν : Fin m → I) (h : ν (lft c) = ν (rgt c)) :
    (Hull.gen _ _ ∅ (.cross c ν) : G.KlrHull k m) =
      Hull.gen _ _ ∅ (.idem ν) * Hull.gen _ _ ∅ (.cross c ν) * Hull.gen _ _ ∅ (.idem ν) := by
  have e := RingQuot.mkAlgHom_rel k
    (s := fun a b => Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b ∨
      a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0) (Or.inl (Rel.cross c ν))
  rw [map_mul, map_mul, comp_sw_eq c ν h] at e
  exact e

/-- `1_ν 1_ν = 1_ν`. -/
theorem idem_mul_self {m : ℕ} (ν : Fin m → I) :
    (Hull.gen _ _ ∅ (.idem ν) : G.KlrHull k m) * Hull.gen _ _ ∅ (.idem ν) =
      Hull.gen _ _ ∅ (.idem ν) := by
  have e := RingQuot.mkAlgHom_rel k
    (s := fun a b => Rel (G.klrQ.map (MvPolynomial.map (Int.castRingHom k))) a b ∨
      a ∈ (∅ : Set (FreeAlgebra k (Gen I m))) ∧ b = 0) (Or.inl (Rel.idem ν ν))
  rw [map_mul, if_pos rfl] at e
  exact e

/-- `x_c δ_c 1_ν` (`δ = -τ`) is an idempotent on equal labels. -/
theorem dot_negCross_idem_mul_self {m : ℕ} (c : Fin (m - 1)) (ν : Fin m → I)
    (h : ν (lft c) = ν (rgt c)) :
    (Hull.gen _ _ ∅ (.dot (lft c) ν) : G.KlrHull k m) * -Hull.gen _ _ ∅ (.cross c ν) *
        Hull.gen _ _ ∅ (.idem ν) *
      ((Hull.gen _ _ ∅ (.dot (lft c) ν) : G.KlrHull k m) * -Hull.gen _ _ ∅ (.cross c ν) *
        Hull.gen _ _ ∅ (.idem ν)) =
      (Hull.gen _ _ ∅ (.dot (lft c) ν) : G.KlrHull k m) * -Hull.gen _ _ ∅ (.cross c ν) *
        Hull.gen _ _ ∅ (.idem ν) :=
  ring_idem_of _ (Hull.gen _ _ ∅ (.dot (rgt c) ν)) _ _ (idem_mul_self G k ν)
    (cross_sandwich G k c ν h) (cross_mul_cross G k c ν h)
    (cross_dot_sub G k c ν h)

/-- Sanity (sign): KL's crossing on equal labels is `δ = -τ`, and it obeys the nilHecke rule `δ x_c
- x_{c+1} δ = 1_ν` (`ν_c = ν_{c+1}`). With `δ = τ` the right side would
be `-1_ν`.
Catalogue: qt-def-idempotent-1i-for-i-seqd. -/
theorem neg_cross_dot {m : ℕ} (c : Fin (m - 1)) (ν : Fin m → I) (h : ν (lft c) = ν (rgt c)) :
    -(Hull.gen _ _ ∅ (.cross c ν) : G.KlrHull k m) * Hull.gen _ _ ∅ (.dot (lft c) ν) -
      Hull.gen _ _ ∅ (.dot (rgt c) ν) * -(Hull.gen _ _ ∅ (.cross c ν) : G.KlrHull k m) =
      Hull.gen _ _ ∅ (.idem ν) :=
  ring_neg_comm_of _ _ _ _ (cross_dot_sub G k c ν h)

end SimpleGraph.KlrModuleSanity

namespace SimpleGraph.KlrModuleSanity

section Unit

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- The sequences of a weight form a finite set. -/
theorem finite_seq (ν : I →₀ ℕ) : (KLR.seq ν.degree ν).Finite := by
  classical
  refine (Set.Finite.pi (t := fun _ : Fin ν.degree => (ν.support : Set I))
    fun _ => ν.support.finite_toSet).subset fun i (hi : Finset.univ.val.map i = _) b _ => ?_
  have : i b ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
  rw [hi, Finsupp.mem_toMultiset] at this
  exact this

open scoped Classical in
/-- `1_ν` fixes the idempotents of the sequences of `ν` and kills all others. -/
theorem klrUnit_mul_idem {ν : I →₀ ℕ} (j : Fin ν.degree → I) :
    G.klrUnit k ν * Hull.gen _ _ ∅ (.idem j) =
      if j ∈ KLR.seq ν.degree ν then (Hull.gen _ _ ∅ (.idem j) : G.KlrHull k ν.degree) else 0 := by
  rw [klrUnit, finsum_mem_eq_finite_toFinset_sum _ (finite_seq ν), Finset.sum_mul]
  simp only [idem_mul_idem, Finset.sum_ite_eq', Set.Finite.mem_toFinset]

/-- `1_ν` is idempotent. -/
theorem klrUnit_idempotent (ν : I →₀ ℕ) : IsIdempotentElem (G.klrUnit k ν) := by
  classical
  show G.klrUnit k ν * G.klrUnit k ν = G.klrUnit k ν
  conv_lhs => arg 2; rw [klrUnit, finsum_mem_eq_finite_toFinset_sum _ (finite_seq ν)]
  conv_rhs => rw [klrUnit, finsum_mem_eq_finite_toFinset_sum _ (finite_seq ν)]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j hj => by
    rw [klrUnit_mul_idem, if_pos ((Set.Finite.mem_toFinset _).1 hj)]

open scoped Classical in
/-- The character of the hull on two strands that sends the idempotent of a sequence `s` of two
adjacent colours to `1`, and the other idempotents, the dots and the crossings to `0`. -/
def evalTwo {m : ℕ} (h : m = 2) (s : Fin m → I)
    (hs : ∀ c : Fin (m - 1), G.Adj (s (lft c)) (s (rgt c))) : G.KlrHull k m →ₐ[k] k :=
  RingQuot.liftAlgHom k ⟨FreeAlgebra.lift k fun
    | .idem j => if j = s then 1 else 0
    | .dot _ _ => 0
    | .cross _ _ => 0, by
    rintro a b (h' | ⟨h', -⟩)
    · cases h' with
      | idem ν ν' =>
        simp only [map_mul, FreeAlgebra.lift_ι_apply]
        split_ifs <;> simp_all
      | dot a ν => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero, zero_mul]
      | dot_comm a b ν => simp only [map_mul, FreeAlgebra.lift_ι_apply]
      | cross c ν => simp only [map_mul, FreeAlgebra.lift_ι_apply, mul_zero, zero_mul]
      | quad c ν =>
        rw [map_mul, FreeAlgebra.lift_ι_apply, FreeAlgebra.lift_ι_apply, mul_zero, evalMul,
          map_sum]
        refine (Finset.sum_eq_zero fun e he => ?_).symm
        rw [map_smul, map_mul, map_list_prod, FreeAlgebra.lift_ι_apply]
        by_cases hν : ν = s
        · subst hν
          have h0 : e ≠ 0 := by
            rintro rfl
            rw [MvPolynomial.mem_support_iff] at he
            refine he ?_
            simp [klrQ, Matrix.map_apply, (hs c).ne, hs c]
          obtain ⟨p, hp⟩ : ∃ p, e p ≠ 0 := by
            by_contra hh
            push Not at hh
            exact h0 (Finsupp.ext hh)
          rw [List.prod_eq_zero (List.mem_map.2 ⟨_, List.mem_ofFn.2 ⟨p, rfl⟩, ?_⟩), zero_mul,
            smul_zero]
          rw [map_pow]
          fin_cases p <;> simp_all [FreeAlgebra.lift_ι_apply, zero_pow]
        · show _ • (_ * (if ν = s then (1 : k) else 0)) = 0
          rw [if_neg hν, mul_zero, smul_zero]
      | far c d _ hcd => have := c.2; have := d.2; omega
      | braid c d _ hcd => have := c.2; have := d.2; omega
      | mixed c a ν =>
        simp only [map_sub, map_mul, FreeAlgebra.lift_ι_apply, mul_zero, sub_zero]
        by_cases hc : ν (lft c) = ν (rgt c)
        · have hν : ν ≠ s := fun e => (hs c).ne (by rw [← e]; exact hc)
          rw [if_pos hc]
          split_ifs <;> simp [hν]
        · rw [if_neg hc, map_zero]
    · exact h'.elim⟩

open scoped Classical in
/-- The value of `evalTwo` on an idempotent. -/
theorem evalTwo_idem {m : ℕ} (h : m = 2) (s j : Fin m → I)
    (hs : ∀ c : Fin (m - 1), G.Adj (s (lft c)) (s (rgt c))) :
    evalTwo G k h s hs (Hull.gen _ _ ∅ (.idem j)) = if j = s then 1 else 0 := by
  rw [evalTwo, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

/-- The weight `i + j` of two colours, the vertices `0` and `1` of an edge. -/
abbrev edgeWeight : Fin 2 →₀ ℕ := Finsupp.single 0 1 + Finsupp.single 1 1

/-- Two strands carry the weight `i + j`. -/
theorem degree_edgeWeight : edgeWeight.degree = 2 := by simp

/-- The sequence `(i, j)` if `b` is `true`, the sequence `(j, i)` otherwise. -/
def edgeSeq (b : Bool) {m : ℕ} (a : Fin m) : Fin 2 :=
  if (a : ℕ) = 0 then (if b then 0 else 1) else (if b then 1 else 0)

/-- Both orders are sequences of `i + j`. -/
theorem edgeSeq_mem (b : Bool) :
    edgeSeq b ∈ KLR.seq edgeWeight.degree edgeWeight := by
  have key : ∀ m, m = 2 → edgeSeq b ∈ KLR.seq m edgeWeight := by
    rintro m rfl
    show Finset.univ.val.map (edgeSeq b) = Finsupp.toMultiset edgeWeight
    rw [map_add, Finsupp.toMultiset_single, Finsupp.toMultiset_single, one_nsmul, one_nsmul]
    cases b <;> decide
  exact key _ degree_edgeWeight

/-- The two colours of either order are adjacent in the graph with one edge. -/
theorem edgeSeq_adj (b : Bool) (c : Fin (edgeWeight.degree - 1)) :
    (⊤ : SimpleGraph (Fin 2)).Adj (edgeSeq b (lft c)) (edgeSeq b (rgt c)) := by
  have : (c : ℕ) = 0 := by have := c.2; have := degree_edgeWeight; omega
  cases b <;> simp [edgeSeq, lft, rgt, this]

/-- Value at `ν = i + j` with `i` adjacent to `j`: `1_ν` evaluates to `1` at both orders of the
colours, so neither of the two idempotents alone is the unit. -/
theorem klrUnit_edgeWeight (b : Bool) :
    evalTwo (⊤ : SimpleGraph (Fin 2)) ℚ degree_edgeWeight (edgeSeq b) (edgeSeq_adj b)
        ((⊤ : SimpleGraph (Fin 2)).klrUnit ℚ edgeWeight) = 1 := by
  have h := congrArg (evalTwo (⊤ : SimpleGraph (Fin 2)) ℚ degree_edgeWeight (edgeSeq b)
    (edgeSeq_adj b)) (klrUnit_mul_idem (⊤ : SimpleGraph (Fin 2)) ℚ (edgeSeq b))
  rwa [if_pos (edgeSeq_mem b), map_mul, evalTwo_idem, if_pos rfl, mul_one] at h

/-- At `ν = i + j` the unit is not the idempotent of a single sequence. -/
theorem klrUnit_edgeWeight_ne_idem (j : Fin edgeWeight.degree → Fin 2) :
    (⊤ : SimpleGraph (Fin 2)).klrUnit ℚ edgeWeight ≠ Hull.gen _ _ ∅ (.idem j) := by
  intro h
  obtain ⟨b, hb⟩ : ∃ b, j ≠ edgeSeq b := by
    by_contra hh
    push Not at hh
    have := congrFun ((hh true).symm.trans (hh false)) ⟨0, by rw [degree_edgeWeight]; norm_num⟩
    simp [edgeSeq] at this
  have h' := klrUnit_edgeWeight b
  rw [h, evalTwo_idem, if_neg hb] at h'
  exact zero_ne_one h'

end Unit

end SimpleGraph.KlrModuleSanity
