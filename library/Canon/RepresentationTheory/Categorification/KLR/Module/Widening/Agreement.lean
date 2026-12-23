import Canon.RepresentationTheory.Categorification.KLR.Module

noncomputable section

open QuiverHecke

namespace SimpleGraph

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

/-- The idempotent `1_j` of the hull. -/
abbrev klrIdemGen {m : ℕ} (j : Fin m → I) : G.KlrHull k m :=
  Hull.gen _ m ∅ (.idem j)

/-- The sum `Σ_{j ∈ S} 1_j` of the idempotents of a finite set `S` of sequences. -/
abbrev klrIdemSum {m : ℕ} (S : Finset (Fin m → I)) : G.KlrHull k m :=
  ∑ j ∈ S, G.klrIdemGen k j

/-- The block `{}_jR(ν)_i = 1_j R(ν) 1_i`: ⸤all diagrams⸥ with bottom sequence `i` and top
sequence `j`, as a `k`-submodule of the hull.
See more: Khovanov–Lauda, *A diagrammatic approach to categorification of quantum groups I*, §2.1,
formula (2.13), unnumbered prose. -/
def klrIdemBlock {m : ℕ} (j i : Fin m → I) : Submodule k (G.KlrHull k m) :=
  LinearMap.range
    (LinearMap.mulLeft k (G.klrIdemGen k j) ∘ₗ LinearMap.mulRight k (G.klrIdemGen k i))

variable {G k}

open scoped Classical in
/-- `1_j 1_{j'} = δ_{jj'} 1_j`. -/
theorem klrIdemGen_mul_klrIdemGen {m : ℕ} (j j' : Fin m → I) :
    G.klrIdemGen k j * G.klrIdemGen k j' = if j = j' then G.klrIdemGen k j else 0 := by
  have e : G.klrIdemGen k j * G.klrIdemGen k j' =
      RingQuot.mkAlgHom k _ (if j = j' then FreeAlgebra.ι k (Gen.idem j) else 0) := by
    simp only [klrIdemGen, Hull.gen, ← map_mul]
    exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.idem _ _))
  rw [e]
  split_ifs <;> simp [klrIdemGen, Hull.gen]

/-- `1_j` is an idempotent. -/
theorem klrIdemGen_mul_self {m : ℕ} (j : Fin m → I) :
    G.klrIdemGen k j * G.klrIdemGen k j = G.klrIdemGen k j := by
  rw [klrIdemGen_mul_klrIdemGen, if_pos rfl]

/-- `1_j = 1_j 1_j 1_j`. -/
theorem klrIdemGen_sandwich {m : ℕ} (j : Fin m → I) :
    G.klrIdemGen k j = G.klrIdemGen k j * G.klrIdemGen k j * G.klrIdemGen k j := by
  rw [klrIdemGen_mul_self, klrIdemGen_mul_self]

/-- `x_{a,j} = 1_j x_{a,j} 1_j`. -/
theorem klrDot_sandwich {m : ℕ} (a : Fin m) (j : Fin m → I) :
    (Hull.gen _ _ ∅ (.dot a j) : G.KlrHull k m) =
      G.klrIdemGen k j * Hull.gen _ _ ∅ (.dot a j) * G.klrIdemGen k j := by
  simp only [klrIdemGen, Hull.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.dot a j))

/-- `τ_{c,j} = 1_{s_c j} τ_{c,j} 1_j`. -/
theorem klrCross_sandwich {m : ℕ} (c : Fin (m - 1)) (j : Fin m → I) :
    (Hull.gen _ _ ∅ (.cross c j) : G.KlrHull k m) =
      G.klrIdemGen k (j ∘ sw c) * Hull.gen _ _ ∅ (.cross c j) * G.klrIdemGen k j := by
  simp only [klrIdemGen, Hull.gen, ← map_mul]
  exact RingQuot.mkAlgHom_rel k (Or.inl (Rel.cross c j))

/-- `(Σ_{j ∈ S} 1_j) 1_i = 1_i` for `i ∈ S`. -/
theorem klrIdemSum_mul_klrIdemGen {m : ℕ} {S : Finset (Fin m → I)} {i : Fin m → I}
    (hi : i ∈ S) : G.klrIdemSum k S * G.klrIdemGen k i = G.klrIdemGen k i := by
  classical
  rw [Finset.sum_mul]
  simp only [klrIdemGen_mul_klrIdemGen]
  rw [Finset.sum_ite_eq', if_pos hi]

/-- `1_i (Σ_{j ∈ S} 1_j) = 1_i` for `i ∈ S`. -/
theorem klrIdemGen_mul_klrIdemSum {m : ℕ} {S : Finset (Fin m → I)} {i : Fin m → I}
    (hi : i ∈ S) : G.klrIdemGen k i * G.klrIdemSum k S = G.klrIdemGen k i := by
  classical
  rw [Finset.mul_sum]
  simp only [klrIdemGen_mul_klrIdemGen]
  rw [Finset.sum_ite_eq, if_pos hi]

/-- `1_j y = δ_{jt} y` when `y = 1_t y 1_s`. -/
theorem klrIdemGen_mul_of_sandwich {m : ℕ} {y : G.KlrHull k m} {t s : Fin m → I}
    (hy : y = G.klrIdemGen k t * y * G.klrIdemGen k s) (j : Fin m → I) [Decidable (j = t)] :
    G.klrIdemGen k j * y = if j = t then y else 0 := by
  conv_lhs => rw [hy]
  rw [← mul_assoc, ← mul_assoc, klrIdemGen_mul_klrIdemGen]
  split_ifs with h
  · subst h
    exact hy.symm
  · rw [zero_mul, zero_mul]

/-- `y 1_i = δ_{si} y` when `y = 1_t y 1_s`. -/
theorem mul_klrIdemGen_of_sandwich {m : ℕ} {y : G.KlrHull k m} {t s : Fin m → I}
    (hy : y = G.klrIdemGen k t * y * G.klrIdemGen k s) (i : Fin m → I) [Decidable (s = i)] :
    y * G.klrIdemGen k i = if s = i then y else 0 := by
  conv_lhs => rw [hy]
  rw [mul_assoc, klrIdemGen_mul_klrIdemGen]
  split_ifs with h
  · exact hy.symm
  · rw [mul_zero]

/-- For `y = 1_t y 1_s` with `s ∈ S → t ∈ S` and `i ∈ S`: `y 1_i = (Σ_{j ∈ S} 1_j) y 1_i`. -/
theorem mul_klrIdemGen_eq_of_sandwich {m : ℕ} {S : Finset (Fin m → I)} {y : G.KlrHull k m}
    {t s : Fin m → I} (hy : y = G.klrIdemGen k t * y * G.klrIdemGen k s) (hts : s ∈ S → t ∈ S)
    {i : Fin m → I} (hi : i ∈ S) :
    y * G.klrIdemGen k i = G.klrIdemSum k S * y * G.klrIdemGen k i := by
  classical
  have h1 : G.klrIdemSum k S * y = if t ∈ S then y else 0 := by
    rw [Finset.sum_mul]
    simp only [klrIdemGen_mul_of_sandwich hy]
    rw [Finset.sum_ite_eq']
  rw [h1]
  by_cases ht : t ∈ S
  · rw [if_pos ht]
  · rw [if_neg ht, zero_mul, mul_klrIdemGen_of_sandwich hy, if_neg]
    rintro rfl
    exact ht (hts hi)

/-- For `y = 1_t y 1_s` with `t ∈ S → s ∈ S` and `j ∈ S`: `1_j y = 1_j y (Σ_{i ∈ S} 1_i)`. -/
theorem klrIdemGen_mul_eq_of_sandwich {m : ℕ} {S : Finset (Fin m → I)} {y : G.KlrHull k m}
    {t s : Fin m → I} (hy : y = G.klrIdemGen k t * y * G.klrIdemGen k s) (hts : t ∈ S → s ∈ S)
    {j : Fin m → I} (hj : j ∈ S) :
    G.klrIdemGen k j * y = G.klrIdemGen k j * y * G.klrIdemSum k S := by
  classical
  have h1 : y * G.klrIdemSum k S = if s ∈ S then y else 0 := by
    rw [Finset.mul_sum]
    simp only [mul_klrIdemGen_of_sandwich hy]
    rw [Finset.sum_ite_eq]
  rw [mul_assoc, h1]
  by_cases hs : s ∈ S
  · rw [if_pos hs]
  · rw [if_neg hs, mul_zero, klrIdemGen_mul_of_sandwich hy, if_neg]
    rintro rfl
    exact hs (hts hj)

/-- `s_c s_c = 1` on sequences. -/
theorem comp_sw_comp_sw {m : ℕ} (j : Fin m → I) (c : Fin (m - 1)) : (j ∘ sw c) ∘ sw c = j := by
  funext a
  simp [sw, Equiv.swap_apply_self]

/-- For a finite set `S` of sequences closed under the transpositions `s_c`, every `x` of the hull
satisfies `x 1_i = (Σ_{j ∈ S} 1_j) x 1_i` for `i ∈ S`. -/
theorem mul_klrIdemGen_eq_klrIdemSum_mul {m : ℕ} (S : Finset (Fin m → I))
    (hS : ∀ j ∈ S, ∀ c : Fin (m - 1), j ∘ sw c ∈ S) (x : G.KlrHull k m) :
    ∀ i ∈ S, x * G.klrIdemGen k i = G.klrIdemSum k S * x * G.klrIdemGen k i := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    intro i hi
    rw [AlgHom.commutes, ← Algebra.commutes c (G.klrIdemSum k S), mul_assoc,
      klrIdemSum_mul_klrIdemGen hi]
  | grade1 g =>
    intro i hi
    cases g with
    | idem l => exact mul_klrIdemGen_eq_of_sandwich (klrIdemGen_sandwich l) id hi
    | dot a l => exact mul_klrIdemGen_eq_of_sandwich (klrDot_sandwich a l) id hi
    | cross c l =>
      exact mul_klrIdemGen_eq_of_sandwich (klrCross_sandwich c l) (fun h => hS l h c) hi
  | mul a b ha hb =>
    intro i hi
    rw [map_mul]
    set x := RingQuot.mkAlgHom k _ a
    set y := RingQuot.mkAlgHom k _ b
    set E := G.klrIdemSum k S
    have hxE : x * E = E * x * E := by
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun l hl => ha l hl
    calc x * y * G.klrIdemGen k i = x * (y * G.klrIdemGen k i) := mul_assoc _ _ _
      _ = x * (E * y * G.klrIdemGen k i) := by rw [hb i hi]
      _ = x * E * y * G.klrIdemGen k i := by simp only [mul_assoc]
      _ = E * x * E * y * G.klrIdemGen k i := by rw [hxE]
      _ = E * x * (E * y * G.klrIdemGen k i) := by simp only [mul_assoc]
      _ = E * x * (y * G.klrIdemGen k i) := by rw [← hb i hi]
      _ = E * (x * y) * G.klrIdemGen k i := by simp only [mul_assoc]
  | add a b ha hb =>
    intro i hi
    rw [map_add, add_mul, ha i hi, hb i hi, mul_add, add_mul]

/-- For a finite set `S` of sequences closed under the transpositions `s_c`, every `x` of the hull
satisfies `1_j x = 1_j x (Σ_{i ∈ S} 1_i)` for `j ∈ S`. -/
theorem klrIdemGen_mul_eq_mul_klrIdemSum {m : ℕ} (S : Finset (Fin m → I))
    (hS : ∀ j ∈ S, ∀ c : Fin (m - 1), j ∘ sw c ∈ S) (x : G.KlrHull k m) :
    ∀ j ∈ S, G.klrIdemGen k j * x = G.klrIdemGen k j * x * G.klrIdemSum k S := by
  obtain ⟨x, rfl⟩ := RingQuot.mkAlgHom_surjective k _ x
  induction x using FreeAlgebra.induction with
  | grade0 c =>
    intro j hj
    rw [AlgHom.commutes, mul_assoc, Algebra.commutes c (G.klrIdemSum k S), ← mul_assoc,
      klrIdemGen_mul_klrIdemSum hj]
  | grade1 g =>
    intro j hj
    cases g with
    | idem l => exact klrIdemGen_mul_eq_of_sandwich (klrIdemGen_sandwich l) id hj
    | dot a l => exact klrIdemGen_mul_eq_of_sandwich (klrDot_sandwich a l) id hj
    | cross c l =>
      refine klrIdemGen_mul_eq_of_sandwich (klrCross_sandwich c l) (fun h => ?_) hj
      have := hS _ h c
      rwa [comp_sw_comp_sw] at this
  | mul a b ha hb =>
    intro j hj
    rw [map_mul]
    set x := RingQuot.mkAlgHom k _ a
    set y := RingQuot.mkAlgHom k _ b
    set E := G.klrIdemSum k S
    have hEy : E * y = E * y * E := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun l hl => hb l hl
    calc G.klrIdemGen k j * (x * y) = G.klrIdemGen k j * x * y := (mul_assoc _ _ _).symm
      _ = G.klrIdemGen k j * x * E * y := by rw [← ha j hj]
      _ = G.klrIdemGen k j * x * (E * y) := by simp only [mul_assoc]
      _ = G.klrIdemGen k j * x * (E * y * E) := by rw [← hEy]
      _ = G.klrIdemGen k j * x * E * y * E := by simp only [mul_assoc]
      _ = G.klrIdemGen k j * x * y * E := by rw [← ha j hj]
      _ = G.klrIdemGen k j * (x * y) * E := by simp only [mul_assoc]
  | add a b ha hb =>
    intro j hj
    rw [map_add, mul_add, add_mul, ← ha j hj, ← hb j hj]

/-- `Seq(ν)` on `m` strands is finite. -/
theorem klrSeq_finite (m : ℕ) (ν : I →₀ ℕ) : (KLR.seq m ν).Finite :=
  (Set.Finite.pi (t := fun _ : Fin m => (ν.support : Set I))
    fun _ => ν.support.finite_toSet).subset fun i (hi : Finset.univ.val.map i = _) b _ => by
      have : i b ∈ Finset.univ.val.map i := Multiset.mem_map_of_mem _ (Finset.mem_univ_val b)
      rw [hi, Finsupp.mem_toMultiset] at this
      exact this

/-- `Seq(ν)` is closed under the transpositions `s_c`. -/
theorem klrSeq_comp_sw {m : ℕ} {ν : I →₀ ℕ} {j : Fin m → I} (hj : j ∈ KLR.seq m ν)
    (c : Fin (m - 1)) : j ∘ sw c ∈ KLR.seq m ν := by
  change Finset.univ.val.map (j ∘ sw c) = _
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]
  exact hj

/-- The `S_m`-orbit `{i ∘ σ}` of a sequence `i`, a finite set. -/
def klrSeqOrbit {m : ℕ} (i : Fin m → I) : Finset (Fin m → I) := by
  classical
  exact Finset.univ.image fun σ : Equiv.Perm (Fin m) => i ∘ σ

/-- Membership in the `S_m`-orbit. -/
theorem mem_klrSeqOrbit {m : ℕ} {i j : Fin m → I} :
    j ∈ klrSeqOrbit i ↔ ∃ σ : Equiv.Perm (Fin m), j = i ∘ σ := by
  classical
  simp only [klrSeqOrbit, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨σ, h⟩ => ⟨σ, h.symm⟩, fun ⟨σ, h⟩ => ⟨σ, h.symm⟩⟩

/-- The `S_m`-orbit is closed under the transpositions `s_c`. -/
theorem klrSeqOrbit_comp_sw {m : ℕ} {i j : Fin m → I} (hj : j ∈ klrSeqOrbit i)
    (c : Fin (m - 1)) : j ∘ sw c ∈ klrSeqOrbit i := by
  obtain ⟨σ, rfl⟩ := mem_klrSeqOrbit.1 hj
  exact mem_klrSeqOrbit.2 ⟨σ * sw c, by rw [Equiv.Perm.coe_mul]; rfl⟩

/-- A sequence lies in its own `S_m`-orbit. -/
theorem self_mem_klrSeqOrbit {m : ℕ} (i : Fin m → I) : i ∈ klrSeqOrbit i :=
  mem_klrSeqOrbit.2 ⟨1, rfl⟩

/-- `1_j R 1_i = 0` for `j` outside the `S_m`-orbit of `i`. -/
theorem klrIdemGen_mul_mul_klrIdemGen_eq_zero {m : ℕ} {i j : Fin m → I}
    (hj : ∀ σ : Equiv.Perm (Fin m), j ≠ i ∘ σ) (x : G.KlrHull k m) :
    G.klrIdemGen k j * x * G.klrIdemGen k i = 0 := by
  classical
  have hjS : j ∉ klrSeqOrbit i := fun h => by
    obtain ⟨σ, hσ⟩ := mem_klrSeqOrbit.1 h
    exact hj σ hσ
  have hE : G.klrIdemGen k j * G.klrIdemSum k (klrSeqOrbit i) = 0 := by
    rw [Finset.mul_sum]
    simp only [klrIdemGen_mul_klrIdemGen]
    rw [Finset.sum_ite_eq, if_neg hjS]
  rw [mul_assoc, mul_klrIdemGen_eq_klrIdemSum_mul (klrSeqOrbit i)
    (fun _ h c => klrSeqOrbit_comp_sw h c) x i (self_mem_klrSeqOrbit i), ← mul_assoc,
    ← mul_assoc, hE, zero_mul, zero_mul]

/-- `1_j R 1_i = 0`, as a submodule, for `j` outside the `S_m`-orbit of `i`. -/
theorem klrIdemBlock_eq_bot {m : ℕ} {i j : Fin m → I}
    (hj : ∀ σ : Equiv.Perm (Fin m), j ≠ i ∘ σ) : G.klrIdemBlock k j i = ⊥ := by
  refine eq_bot_iff.2 ?_
  rintro _ ⟨x, rfl⟩
  rw [Submodule.mem_bot]
  change G.klrIdemGen k j * (x * G.klrIdemGen k i) = 0
  rw [← mul_assoc]
  exact klrIdemGen_mul_mul_klrIdemGen_eq_zero hj x

/-- The blocks `1_j R 1_i` with `i` fixed and `j` varying are independent. -/
theorem iSupIndep_klrIdemBlock_left {m : ℕ} (ν : I →₀ ℕ) (i : Fin m → I) :
    iSupIndep fun j : KLR.seq m ν => G.klrIdemBlock k j.1 i := by
  classical
  refine iSupIndep_def.2 fun j => Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨y, rfl⟩ := hx
  have hker : (⨆ (l : KLR.seq m ν) (_ : l ≠ j), G.klrIdemBlock k l.1 i) ≤
      LinearMap.ker (LinearMap.mulLeft k (G.klrIdemGen k j.1)) := by
    refine iSup₂_le fun l hl => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change G.klrIdemGen k j.1 * (G.klrIdemGen k l.1 * (z * G.klrIdemGen k i)) = 0
    rw [← mul_assoc, klrIdemGen_mul_klrIdemGen, if_neg (fun h => hl (Subtype.ext h).symm),
      zero_mul]
  have h := hker hx'
  rw [LinearMap.mem_ker] at h
  change G.klrIdemGen k j.1 * (G.klrIdemGen k j.1 * (y * G.klrIdemGen k i)) = 0 at h
  change G.klrIdemGen k j.1 * (y * G.klrIdemGen k i) = 0
  rwa [← mul_assoc, klrIdemGen_mul_self] at h

/-- The blocks `1_j R 1_i` with `j` fixed and `i` varying are independent. -/
theorem iSupIndep_klrIdemBlock_right {m : ℕ} (ν : I →₀ ℕ) (j : Fin m → I) :
    iSupIndep fun i : KLR.seq m ν => G.klrIdemBlock k j i.1 := by
  classical
  refine iSupIndep_def.2 fun i => Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨y, rfl⟩ := hx
  have hker : (⨆ (l : KLR.seq m ν) (_ : l ≠ i), G.klrIdemBlock k j l.1) ≤
      LinearMap.ker (LinearMap.mulRight k (G.klrIdemGen k i.1)) := by
    refine iSup₂_le fun l hl => ?_
    rintro _ ⟨z, rfl⟩
    rw [LinearMap.mem_ker]
    change G.klrIdemGen k j * (z * G.klrIdemGen k l.1) * G.klrIdemGen k i.1 = 0
    rw [mul_assoc, mul_assoc, klrIdemGen_mul_klrIdemGen, if_neg (fun h => hl (Subtype.ext h)),
      mul_zero, mul_zero]
  have h := hker hx'
  rw [LinearMap.mem_ker] at h
  change G.klrIdemGen k j * (y * G.klrIdemGen k i.1) * G.klrIdemGen k i.1 = 0 at h
  change G.klrIdemGen k j * (y * G.klrIdemGen k i.1) = 0
  rw [mul_assoc, mul_assoc, klrIdemGen_mul_self, ← mul_assoc] at h
  rwa [mul_assoc] at h

/-- A sequence lies in `Seq(ν)` for `ν` its content. -/
theorem mem_klrSeq_content [DecidableEq I] {m : ℕ} (i : Fin m → I) :
    i ∈ KLR.seq m (Multiset.toFinsupp (Finset.univ.val.map i)) :=
  (Multiset.toFinsupp_toMultiset _).symm

/-- `R_d 1_i ⊆ R_d`. -/
theorem klrGradedPart_mul_klrIdemGen {m : ℕ} (i : Fin m → I) (d : ℤ) :
    (G.klrGradedPart k m d).map (LinearMap.mulRight k (G.klrIdemGen k i)) ≤
      G.klrGradedPart k m d := by
  rw [klrGradedPart, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨l ++ [.idem i], ?_, ?_⟩
  · rw [List.map_append, List.sum_append, hl]
    simp [klrDegree]
  · simp

/-- A generator `g` maps `R_d` into `R_{d + deg g}`. -/
theorem klrGen_mul_klrGradedPart {m : ℕ} (g : Gen I m) (d : ℤ) :
    (G.klrGradedPart k m d).map (LinearMap.mulLeft k (Hull.gen _ m ∅ g : G.KlrHull k m)) ≤
      G.klrGradedPart k m (d + G.klrDegree g) := by
  rw [klrGradedPart, klrGradedPart, Submodule.map_span]
  refine Submodule.span_mono ?_
  rintro _ ⟨x, ⟨l, hl, rfl⟩, rfl⟩
  refine ⟨g :: l, ?_, ?_⟩
  · simp [hl, add_comm]
  · simp

/-- `1_ν = Σ_{j ∈ Seq(ν)} 1_j`, written over the finite set `Seq(ν)`.
Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrUnit_eq_klrIdemSum (ν : I →₀ ℕ) :
    G.klrUnit k ν = G.klrIdemSum k (klrSeq_finite ν.degree ν).toFinset := by
  rw [klrUnit, finsum_mem_eq_finite_toFinset_sum _ (klrSeq_finite ν.degree ν)]

/-- `1_ν` is an idempotent of the hull: `1_ν 1_ν = 1_ν`.
Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrUnit_mul_klrUnit (ν : I →₀ ℕ) : G.klrUnit k ν * G.klrUnit k ν = G.klrUnit k ν := by
  rw [klrUnit_eq_klrIdemSum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj => klrIdemGen_mul_klrIdemSum hj

/-- `1_ν` is central in the hull on `|ν|` strands: `1_ν x = x 1_ν` (both are `1_ν x 1_ν`, since
`Seq(ν)` is closed under the transpositions `s_c`).
Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrUnit_mul_comm (ν : I →₀ ℕ) (x : G.KlrHull k ν.degree) :
    G.klrUnit k ν * x = x * G.klrUnit k ν := by
  have hfin := klrSeq_finite ν.degree ν
  have hS : ∀ j ∈ hfin.toFinset, ∀ c : Fin (ν.degree - 1), j ∘ sw c ∈ hfin.toFinset :=
    fun j hj c => hfin.mem_toFinset.2 (klrSeq_comp_sw (hfin.mem_toFinset.1 hj) c)
  rw [klrUnit_eq_klrIdemSum]
  have h1 : x * G.klrIdemSum k hfin.toFinset =
      G.klrIdemSum k hfin.toFinset * x * G.klrIdemSum k hfin.toFinset := by
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i hi => mul_klrIdemGen_eq_klrIdemSum_mul _ hS x i hi
  have h2 : G.klrIdemSum k hfin.toFinset * x =
      G.klrIdemSum k hfin.toFinset * x * G.klrIdemSum k hfin.toFinset := by
    rw [Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j hj => klrIdemGen_mul_eq_mul_klrIdemSum _ hS x j hj
  exact h2.trans h1.symm

/-- `1_i 1_ν = 0` for a sequence `i` outside `Seq(ν)`.
Catalogue: qt-def-categories-of-graded-r-modules. -/
theorem klrIdemGen_mul_klrUnit_of_not_mem {ν : I →₀ ℕ} {i : Fin ν.degree → I}
    (hi : i ∉ KLR.seq ν.degree ν) : G.klrIdemGen k i * G.klrUnit k ν = 0 := by
  classical
  rw [klrUnit_eq_klrIdemSum, Finset.mul_sum]
  simp only [klrIdemGen_mul_klrIdemGen]
  rw [Finset.sum_ite_eq, if_neg fun h => hi ((klrSeq_finite ν.degree ν).mem_toFinset.1 h)]

/-- For `i` outside `Seq(ν)`, `1_i` kills every graded `R(ν)`-module, so `ch(M, i) = 0` (`k`
nontrivial, as a field is).
Catalogue: qt-def-character-ch-m-of-a-graded-r-module. -/
theorem characterAt_eq_zero_of_not_mem [Nontrivial k] {ν : I →₀ ℕ} (M : G.GradedKlrModule k ν)
    {i : Fin ν.degree → I} (hi : i ∉ KLR.seq ν.degree ν) : M.characterAt i = 0 := by
  have hkill : ∀ x : M.carrier, G.klrIdemGen k i • x = 0 := fun x => by
    rw [← M.klrUnit_smul x, ← mul_smul, klrIdemGen_mul_klrUnit_of_not_mem hi, zero_smul]
  have hcoeff : ∀ d, M.characterCoeff i d = 0 := fun d => by
    have hbot : (M.grading d).map (DistribSMul.toLinearMap k M.carrier
        (Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree)) = ⊥ := by
      refine eq_bot_iff.2 ?_
      rintro _ ⟨x, -, rfl⟩
      exact (Submodule.mem_bot k).2 (hkill x)
    rw [GradedKlrModule.characterCoeff, hbot, finrank_bot, Nat.cast_zero]
  have hsupp : Function.support (M.characterCoeff i) = ∅ :=
    Function.support_eq_empty_iff.2 (funext hcoeff)
  rw [GradedKlrModule.characterAt, dif_pos (by rw [hsupp]; exact bddBelow_empty)]
  ext d
  simp [hcoeff d]

/-- `Σ_{j < n} j`, over a list range, is the `Finset` sum. -/
theorem list_range_sum_eq (n : ℕ) :
    ((List.range n).map fun j => j).sum = ∑ j ∈ Finset.range n, j := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The reduced word `youngLongestWord [n₁, …, n_r]` has length `Σ_a n_a(n_a - 1)/2 = ⟨i⟩`, the
length of the longest element of `S_{n₁} × ⋯ × S_{n_r}`.
Catalogue: qt-def-idempotent-1i-for-i-seqd. -/
theorem youngLongestWord_length (ns : List ℕ) :
    (KLR.youngLongestWord ns).length = (ns.map fun n => n * (n - 1) / 2).sum := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    rw [KLR.youngLongestWord, List.length_append, List.length_map, ih, List.length_flatMap]
    simp only [List.length_reverse, List.length_range, List.map_cons, List.sum_cons]
    rw [list_range_sum_eq, Finset.sum_range_id]

end SimpleGraph
