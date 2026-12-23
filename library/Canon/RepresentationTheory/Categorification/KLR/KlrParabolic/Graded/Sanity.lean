import Canon.RepresentationTheory.Categorification.KLR.KlrParabolic.Graded

noncomputable section

open QuiverHecke TensorProduct

namespace SimpleGraph.KlrParabolicGradedSanity

section Helpers

variable {I : Type*} (G : SimpleGraph I) (k : Type*) [CommRing k]

open scoped Classical in
/-- On at most one strand (no crossings), the character `1_j ↦ [j = s]`, `x_{a,j} ↦ 0`
of the hull. -/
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

open scoped Classical in
/-- On at most one strand, `1_j ↦ [j = s]`, `x_{a,j} ↦ [j = s] x`, into `k[x]`. -/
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
/-- The value of `evalPoly` on `x_{a,j}`. -/
theorem evalPoly_dot {m : ℕ} (h : m - 1 = 0) (s j : Fin m → I) (a : Fin m) :
    evalPoly G k h s (Hull.gen _ _ ∅ (.dot a j)) = if j = s then MvPolynomial.X () else 0 := by
  rw [evalPoly, Hull.gen, RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

variable {G k} in
/-- The grading of the hull is direct, so an element of two different degrees is `0`. -/
theorem eq_zero_of_mem_of_mem {m : ℕ} {d d' : ℤ} (hdd : d ≠ d') {x : G.KlrHull k m}
    (hx : x ∈ G.klrGradedPart k m d) (hx' : x ∈ G.klrGradedPart k m d') : x = 0 :=
  Submodule.disjoint_def.1
    ((G.isInternal_klrGradedPart k m).submodule_iSupIndep.pairwiseDisjoint hdd) x hx hx'

end Helpers

/-- Check (the hull form, for every term of the structure): `ι(x_{a,i} ⊗ 1)` lies in degree `2`
and `ι(1_i ⊗ 1)` in degree `0`. -/
theorem hull_dot_idem_mem {I : Type*} {G : SimpleGraph I} {k : Type*} [CommRing k]
    {ν ν' μ : I →₀ ℕ} {h : ν + ν' = μ} (ι : G.KlrParabolicInclusion k ν ν' μ h)
    (a : Fin ν.degree) (i : Fin ν.degree → I) :
    ι.toHom ((Hull.gen _ _ ∅ (.dot a i) : G.KlrHull k ν.degree) ⊗ₜ[k]
        (1 : G.KlrHull k ν'.degree)) ∈ G.klrGradedPart k μ.degree 2 ∧
      ι.toHom ((Hull.gen _ _ ∅ (.idem i) : G.KlrHull k ν.degree) ⊗ₜ[k]
        (1 : G.KlrHull k ν'.degree)) ∈ G.klrGradedPart k μ.degree 0 := by
  have h2 := gen_mem_klrGradedPart (G := G) (k := k) (Gen.dot a i)
  rw [klrDegree_dot] at h2
  have h0 := gen_mem_klrGradedPart (G := G) (k := k) (Gen.idem i)
  rw [klrDegree_idem] at h0
  have h1 := one_mem_klrGradedPart (G := G) (k := k) (m := ν'.degree)
  refine ⟨?_, ?_⟩
  · simpa using ι.toHom_tmul_mem_klrGradedPart h2 h1
  · simpa using ι.toHom_tmul_mem_klrGradedPart h0 h1

/-- The graph with one vertex and no edge. -/
abbrev oneVertex : SimpleGraph (Fin 1) := ⊥

/-- The weight `α₀` (one strand labelled `0`). -/
abbrev alpha0 : Fin 1 →₀ ℕ := Finsupp.single 0 1

/-- `α₀ + 0 = α₀`. -/
theorem alpha0_add_zero : alpha0 + 0 = alpha0 := add_zero _

/-- `0 + 0 = 0`. -/
theorem zero_add_zero : (0 : Fin 1 →₀ ℕ) + 0 = 0 := add_zero _

/-- The only sequence of `Seq(0)`: no strands. -/
def seqZero : Fin (Finsupp.degree (0 : Fin 1 →₀ ℕ)) → Fin 1 := fun _ => 0

/-- The only sequence of `Seq(α₀)`: one strand labelled `0`. -/
def seqAlpha0 : Fin alpha0.degree → Fin 1 := fun _ => 0

/-- `seqZero ∈ Seq(0)`. -/
theorem seqZero_mem : seqZero ∈ KLR.seq _ (0 : Fin 1 →₀ ℕ) := by
  show Finset.univ.val.map seqZero = Finsupp.toMultiset 0
  have : IsEmpty (Fin (Finsupp.degree (0 : Fin 1 →₀ ℕ))) := ⟨fun a => absurd a.isLt (by simp)⟩
  simp

/-- `seqAlpha0 ∈ Seq(α₀)`. -/
theorem seqAlpha0_mem : seqAlpha0 ∈ KLR.seq _ alpha0 := by
  show Finset.univ.val.map (fun _ : Fin alpha0.degree => (0 : Fin 1)) = Finsupp.toMultiset alpha0
  rw [Finsupp.toMultiset_single, one_nsmul, Multiset.map_const', Finset.card_val,
    Finset.card_univ, Fintype.card_fin, Finsupp.degree_single, Multiset.replicate_one]

/-- The strand of `α₀`. -/
def strand0 : Fin alpha0.degree := ⟨0, by simp⟩

/-- `1_∅ ∈ R(0)`, the empty idempotent, as an element of the corner. -/
def idemZero : oneVertex.klrCorner ℚ 0 :=
  ⟨Hull.gen _ _ ∅ (.idem seqZero), gen_mem_klrCorner (.idem seqZero) seqZero_mem⟩

/-- The dot `x_{1,0} ∈ R(α₀)`, as an element of the corner. -/
def dotAlpha0 : oneVertex.klrCorner ℚ alpha0 :=
  ⟨Hull.gen _ _ ∅ (.dot strand0 seqAlpha0),
    gen_mem_klrCorner (.dot strand0 seqAlpha0) seqAlpha0_mem⟩

/-- `1_∅` has degree `0`. -/
theorem idemZero_mem : (idemZero : oneVertex.KlrHull ℚ (Finsupp.degree (0 : Fin 1 →₀ ℕ))) ∈
    oneVertex.klrGradedPart ℚ _ 0 := by
  have := gen_mem_klrGradedPart (G := oneVertex) (k := ℚ) (Gen.idem seqZero)
  rwa [klrDegree_idem] at this

/-- `x_{1,0}` has degree `2`. -/
theorem dotAlpha0_mem : (dotAlpha0 : oneVertex.KlrHull ℚ alpha0.degree) ∈
    oneVertex.klrGradedPart ℚ _ 2 := by
  have := gen_mem_klrGradedPart (G := oneVertex) (k := ℚ) (Gen.dot strand0 seqAlpha0)
  rwa [klrDegree_dot] at this

/-- `0` strands: `|0| - 1 = 0`. -/
theorem degree_zero_sub_one : Finsupp.degree (0 : Fin 1 →₀ ℕ) - 1 = 0 := by simp

/-- The character `1_∅ ↦ 1` of the hull on `0` strands. -/
abbrev evalZero : oneVertex.KlrHull ℚ (Finsupp.degree (0 : Fin 1 →₀ ℕ)) →ₐ[ℚ] ℚ :=
  evalOne oneVertex ℚ degree_zero_sub_one seqZero

/-- `1_0 = 1_∅`: `Seq(0)` has the one element `seqZero`. -/
theorem klrUnit_zero_eq : oneVertex.klrUnit ℚ 0 = Hull.gen _ _ ∅ (.idem seqZero) := by
  rw [klrUnit_eq_sum]
  have hs : (KLR.seq_finite (Finsupp.degree (0 : Fin 1 →₀ ℕ)) 0).toFinset = {seqZero} :=
    Finset.eq_singleton_iff_unique_mem.2
      ⟨(Set.Finite.mem_toFinset _).2 seqZero_mem, fun _ _ => Subsingleton.elim _ _⟩
  rw [hs, Finset.sum_singleton]

/-- On `0` strands, `1_∅ x = φ(x) 1_∅` with `φ = evalZero`: the hull is spanned by `1` and `1_∅`,
and `1_∅` cuts it to the line `k 1_∅`. -/
theorem idem_mul_eq_smul (x : oneVertex.KlrHull ℚ (Finsupp.degree (0 : Fin 1 →₀ ℕ))) :
    Hull.gen _ _ ∅ (.idem seqZero) * x = evalZero x • Hull.gen _ _ ∅ (.idem seqZero) := by
  classical
  obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective ℚ _ x
  induction a using FreeAlgebra.induction with
  | grade0 r =>
    rw [AlgHom.commutes, AlgHom.commutes, ← Algebra.commutes, ← Algebra.smul_def]
    rfl
  | grade1 g =>
    cases g with
    | idem j =>
      obtain rfl : j = seqZero := Subsingleton.elim _ _
      change Hull.gen _ _ ∅ (.idem seqZero) * Hull.gen _ _ ∅ (.idem seqZero) =
        evalZero (Hull.gen _ _ ∅ (.idem seqZero)) • Hull.gen _ _ ∅ (.idem seqZero)
      rw [Hull.gen_idem_mul_gen_idem, if_pos rfl, evalOne_idem, if_pos rfl, one_smul]
    | dot a j => exact absurd a.isLt (by simp)
    | cross c j => exact absurd c.isLt (by simp)
  | mul a b ha hb =>
    rw [map_mul, ← mul_assoc, ha, smul_mul_assoc, hb, smul_smul, map_mul]
  | add a b ha hb => rw [map_add, mul_add, ha, hb, map_add, add_smul]

/-- Every element of the corner `R(0)` is a multiple of `1_∅`. -/
theorem corner_zero_eq_smul (x : oneVertex.klrCorner ℚ 0) :
    x = evalZero (x : oneVertex.KlrHull ℚ (Finsupp.degree (0 : Fin 1 →₀ ℕ))) • idemZero := by
  apply Subtype.ext
  have hx : oneVertex.klrUnit ℚ 0 * (x : oneVertex.KlrHull ℚ (Finsupp.degree (0 : Fin 1 →₀ ℕ))) =
      (x : oneVertex.KlrHull ℚ (Finsupp.degree (0 : Fin 1 →₀ ℕ))) := mem_klrCorner.1 x.2
  rw [klrUnit_zero_eq, idem_mul_eq_smul] at hx
  rw [SetLike.val_smul]
  exact hx.symm

/-- Every element of `R(0) ⊗ R(0)` is a multiple of `1_∅ ⊗ 1_∅`. -/
theorem tensor_zero_eq_smul (z : oneVertex.klrCorner ℚ 0 ⊗[ℚ] oneVertex.klrCorner ℚ 0) :
    ∃ c : ℚ, z = c • (idemZero ⊗ₜ[ℚ] idemZero) := by
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, by rw [zero_smul]⟩
  | tmul x y =>
    refine ⟨evalZero (x : oneVertex.KlrHull ℚ _) * evalZero (y : oneVertex.KlrHull ℚ _), ?_⟩
    conv_lhs => rw [corner_zero_eq_smul x, corner_zero_eq_smul y]
    rw [smul_tmul_smul]
  | add a b ha hb =>
    obtain ⟨c, rfl⟩ := ha
    obtain ⟨c', rfl⟩ := hb
    exact ⟨c + c', by rw [add_smul]⟩

end SimpleGraph.KlrParabolicGradedSanity
