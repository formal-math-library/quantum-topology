import Canon.Lemmas.Published5.AssociatedGraded
import Canon.Lemmas.Published5.EnvelopingFiltration
import Canon.Lemmas.Published5.SweedlerFiltration
import Canon.Lemmas.RingTheory.AlgebraFiltration
import Canon.Published5.AssociatedGraded
import Canon.Published5.GradedOperations.Sanity
import Canon.RingTheory.HopfAlgebra.Pointed.Lifting.Coradical

/-!
# Tests for the associated graded algebra, coalgebra and bialgebra
-/

namespace Published5.AssociatedGradedTests

open DirectSum FilteredAlgebraTests FilteredBialgebraTests GradedOperationsTests TensorProduct

variable {K A : Type*} [Field K]

section Degrees

variable [AddCommGroup A] [Module K A] (F : VectorSpaceFiltration K A) [Decomposition (grPiece F)]

/-- The class of an element in degree `n` has only a part of degree `n`. -/
theorem decompose_toGr (m n : ℕ) (a : step F n) :
    (decompose (grPiece F) (toGr F n a) m : Gr F) = if n = m then toGr F n a else 0 := by
  split_ifs with h
  · subst h
    exact decompose_of_mem_same (grPiece F) ⟨a, rfl⟩
  · exact decompose_of_mem_ne (grPiece F) ⟨a, rfl⟩ h

/-- A linear map from a graded space to the associated graded space that respects the degrees
commutes with taking parts. -/
theorem map_decompose {B : Type*} [AddCommGroup B] [Module K B] (ℬ : ℕ → Submodule K B)
    [Decomposition ℬ] (e : B →ₗ[K] Gr F) (he : ∀ n, ∀ b ∈ ℬ n, e b ∈ grPiece F n) (b : B) (n : ℕ) :
    e (decompose ℬ b n) = decompose (grPiece F) (e b) n := by
  induction b using Decomposition.inductionOn ℬ with
  | zero => simp
  | add a b ha hb => simp [decompose_add, ha, hb]
  | @homogeneous i b =>
    rcases eq_or_ne i n with rfl | hi
    · rw [decompose_of_mem_same ℬ b.2, decompose_of_mem_same _ (he i b b.2)]
    · rw [decompose_of_mem_ne ℬ b.2 hi, decompose_of_mem_ne _ (he i b b.2) hi, map_zero]

end Degrees

section Isomorphisms

variable {B : Type*}

/-- An isomorphism of graded algebras sends the parts of each element to those of its image. -/
def IsGradedAlgEquiv [Ring A] [Algebra K A] [Ring B] [Algebra K B] (𝒜 : ℕ → Submodule K A)
    (ℬ : ℕ → Submodule K B) [GradedAlgebra 𝒜] [GradedAlgebra ℬ] (e : A ≃ₐ[K] B) : Prop :=
  ∀ a n, e (decompose 𝒜 a n) = decompose ℬ (e a) n

/-- An isomorphism of graded coalgebras sends the parts of each element to those of its image. -/
def IsGradedCoalgEquiv [AddCommGroup A] [Module K A] [Coalgebra K A] [AddCommGroup B] [Module K B]
    [Coalgebra K B] (𝒜 : ℕ → Submodule K A) (ℬ : ℕ → Submodule K B) [GradedCoalgebra 𝒜]
    [GradedCoalgebra ℬ] (e : A ≃ₗc[K] B) : Prop :=
  ∀ a n, e (decompose 𝒜 a n) = decompose ℬ (e a) n

/-- An isomorphism of graded bialgebras sends the parts of each element to those of its image. -/
def IsGradedBialgEquiv [Ring A] [Bialgebra K A] [Ring B] [Bialgebra K B] (𝒜 : ℕ → Submodule K A)
    (ℬ : ℕ → Submodule K B) [GradedBialgebra 𝒜] [GradedBialgebra ℬ] (e : A ≃ₐc[K] B) : Prop :=
  ∀ a n, e (decompose 𝒜 a n) = decompose ℬ (e a) n

end Isomorphisms

section Canonical

section Space

variable [AddCommGroup A] [Module K A] (𝒜 : ℕ → Submodule K A)

/-- An element of degree less than `n` has no part of degree `n`. -/
theorem decompose_eq_zero [Decomposition 𝒜] (n : ℕ) {a : A}
    (ha : a ∈ (canonicalIncreasingFiltration 𝒜).below n) : (decompose 𝒜 a n : A) = 0 := by
  cases n with
  | zero =>
    rw [(Submodule.mem_bot K).1 ha, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero]
  | succ n =>
    refine (iSup₂_le fun i hi b hb => ?_ : canonicalIncreasingFiltration 𝒜 n ≤
      LinearMap.ker ((𝒜 (n + 1)).subtype ∘ₗ DirectSum.component K ℕ (fun n => 𝒜 n) (n + 1) ∘ₗ
        (decomposeLinearEquiv 𝒜).toLinearMap)) ha
    exact decompose_of_mem_ne 𝒜 hb (by omega)

/-- An element of degree at most `n` is the sum of one of degree `n` and one of smaller degree. -/
theorem exists_sub_mem (n : ℕ) {a : A} (ha : a ∈ canonicalIncreasingFiltration 𝒜 n) :
    ∃ b ∈ 𝒜 n, a - b ∈ (canonicalIncreasingFiltration 𝒜).below n := by
  have h : canonicalIncreasingFiltration 𝒜 n ≤ 𝒜 n ⊔ (canonicalIncreasingFiltration 𝒜).below n := by
    refine iSup₂_le fun i hi => ?_
    rcases hi.eq_or_lt with rfl | hi
    · exact le_sup_left
    · obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      exact le_sup_of_le_right (le_iSup₂_of_le (f := fun i (_ : i ≤ n) => 𝒜 i) i (by omega) le_rfl)
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (h ha)
  exact ⟨b, hb, by rwa [add_sub_cancel_left]⟩

theorem mem_canonical (n : ℕ) (a : A) (ha : a ∈ 𝒜 n) : LinearMap.id (R := K) a ∈
    step (.increasing (canonicalIncreasingFiltration 𝒜)) n :=
  le_iSup₂_of_le (f := fun i (_ : i ≤ n) => 𝒜 i) n le_rfl le_rfl ha

end Space

/-- Example: the associated graded algebra of a graded algebra, with its filtration by the degree,
is that graded algebra. -/
theorem exists_algEquiv_canonical [Ring A] [Algebra K A] (𝒜 : ℕ → Submodule K A) [GradedAlgebra 𝒜] :
    haveI := (isFilteredAlgebra_canonical 𝒜).1
    ∃ e : A ≃ₐ[K] Gr (.increasing (canonicalIncreasingFiltration 𝒜)),
      IsGradedAlgEquiv 𝒜 (grPiece _) e := by
  have := (isFilteredAlgebra_canonical 𝒜).1
  obtain ⟨e, he⟩ := exists_algEquiv_of_graded _ 𝒜 LinearMap.id (mem_canonical 𝒜)
    (fun n b hb hb' => (decompose_of_mem_same 𝒜 hb).symm.trans (decompose_eq_zero 𝒜 n hb'))
    (fun n a ha => exists_sub_mem 𝒜 n ha) (by simp) (by simp)
  exact ⟨e, map_decompose _ 𝒜 e.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩⟩

/-- Example: the associated graded coalgebra of a graded coalgebra, with its filtration by the
degree, is that graded coalgebra. -/
theorem exists_coalgEquiv_canonical [AddCommGroup A] [Module K A] [Coalgebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedCoalgebra 𝒜] :
    haveI := (isFilteredCoalgebra_canonical 𝒜).1
    ∃ e : A ≃ₗc[K] Gr (.increasing (canonicalIncreasingFiltration 𝒜)),
      IsGradedCoalgEquiv 𝒜 (grPiece _) e := by
  have := (isFilteredCoalgebra_canonical 𝒜).1
  obtain ⟨e, he⟩ := exists_coalgEquiv_of_graded _ 𝒜 LinearMap.id (mem_canonical 𝒜)
    (fun n b hb hb' => (decompose_of_mem_same 𝒜 hb).symm.trans (decompose_eq_zero 𝒜 n hb'))
    (fun n a ha => exists_sub_mem 𝒜 n ha) (by simp) (by simp)
  exact ⟨e, map_decompose _ 𝒜 e.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩⟩

/-- Example: the associated graded bialgebra of a graded bialgebra, with its filtration by the
degree, is that graded bialgebra. -/
theorem exists_bialgEquiv_canonical [Ring A] [Bialgebra K A] (𝒜 : ℕ → Submodule K A)
    [GradedBialgebra 𝒜] :
    haveI := isFilteredBialgebra_canonicalIncreasingFiltration 𝒜
    ∃ e : A ≃ₐc[K] Gr (.increasing (canonicalIncreasingFiltration 𝒜)),
      IsGradedBialgEquiv 𝒜 (grPiece _) e := by
  have := isFilteredBialgebra_canonicalIncreasingFiltration 𝒜
  obtain ⟨e, he⟩ := exists_bialgEquiv_of_graded _ 𝒜 LinearMap.id (mem_canonical 𝒜)
    (fun n b hb hb' => (decompose_of_mem_same 𝒜 hb).symm.trans (decompose_eq_zero 𝒜 n hb'))
    (fun n a ha => exists_sub_mem 𝒜 n ha) (by simp) (by simp) (by simp) (by simp)
  exact ⟨e, map_decompose _ 𝒜 e.toCoalgEquiv.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩⟩

end Canonical

section CanonicalDecreasing

section Space

variable [AddCommGroup A] [Module K A] (𝒜 : ℕ → Submodule K A) [Decomposition 𝒜]

/-- An element of degree greater than `n` has no part of degree `n`. -/
theorem decompose_eq_zero_of_mem_decreasing (n : ℕ) {a : A}
    (ha : a ∈ canonicalDecreasingFiltration 𝒜 (n + 1)) : (decompose 𝒜 a n : A) = 0 := by
  refine (iSup₂_le fun i hi b hb => ?_ : canonicalDecreasingFiltration 𝒜 (n + 1) ≤
    LinearMap.ker ((𝒜 n).subtype ∘ₗ DirectSum.component K ℕ (fun n => 𝒜 n) n ∘ₗ
      (decomposeLinearEquiv 𝒜).toLinearMap)) ha
  exact decompose_of_mem_ne 𝒜 hb (by omega)

/-- An element of degree at least `n` is the sum of one of degree `n` and one of greater degree. -/
theorem exists_sub_mem_decreasing (n : ℕ) {a : A} (ha : a ∈ canonicalDecreasingFiltration 𝒜 n) :
    ∃ b ∈ 𝒜 n, a - b ∈ canonicalDecreasingFiltration 𝒜 (n + 1) := by
  have h : canonicalDecreasingFiltration 𝒜 n ≤ 𝒜 n ⊔ canonicalDecreasingFiltration 𝒜 (n + 1) := by
    refine iSup₂_le fun i hi => ?_
    rcases hi.eq_or_lt with rfl | hi
    · exact le_sup_left
    · exact le_sup_of_le_right (le_iSup₂_of_le (f := fun i (_ : n + 1 ≤ i) => 𝒜 i) i hi le_rfl)
  obtain ⟨b, hb, c, hc, rfl⟩ := Submodule.mem_sup.1 (h ha)
  exact ⟨b, hb, by rwa [add_sub_cancel_left]⟩

theorem mem_canonical_decreasing (n : ℕ) (a : A) (ha : a ∈ 𝒜 n) : LinearMap.id (R := K) a ∈
    step (.decreasing (canonicalDecreasingFiltration 𝒜)) n :=
  le_iSup₂_of_le (f := fun i (_ : n ≤ i) => 𝒜 i) n le_rfl le_rfl ha

end Space

/-- The counit of a graded coalgebra vanishes in positive degrees. -/
theorem hasFilteredCounit_canonical [AddCommGroup A] [Module K A] [Coalgebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedCoalgebra 𝒜] :
    Fact (HasFilteredCounit (.decreasing (canonicalDecreasingFiltration 𝒜))) :=
  ⟨fun a ha => (iSup₂_le fun i hi b hb => GradedCoalgebra.counit_eq_zero i (by omega) b hb :
    canonicalDecreasingFiltration 𝒜 1 ≤ LinearMap.ker (Coalgebra.counit (R := K) (A := A))) ha⟩

/-- Example: the associated graded algebra of a graded algebra, with its decreasing filtration by
the degree, is that graded algebra. -/
theorem exists_algEquiv_canonical_decreasing [Ring A] [Algebra K A] (𝒜 : ℕ → Submodule K A)
    [GradedAlgebra 𝒜] :
    haveI := (isFilteredAlgebra_canonical 𝒜).2
    ∃ e : A ≃ₐ[K] Gr (.decreasing (canonicalDecreasingFiltration 𝒜)),
      IsGradedAlgEquiv 𝒜 (grPiece _) e := by
  have := (isFilteredAlgebra_canonical 𝒜).2
  obtain ⟨e, he⟩ := exists_algEquiv_of_graded _ 𝒜 LinearMap.id (mem_canonical_decreasing 𝒜)
    (fun n b hb hb' => (decompose_of_mem_same 𝒜 hb).symm.trans
      (decompose_eq_zero_of_mem_decreasing 𝒜 n hb'))
    (fun n a ha => exists_sub_mem_decreasing 𝒜 n ha) (by simp) (by simp)
  exact ⟨e, map_decompose _ 𝒜 e.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩⟩

/-- Example: the associated graded coalgebra of a graded coalgebra, with its decreasing filtration
by the degree, is that graded coalgebra. -/
theorem exists_coalgEquiv_canonical_decreasing [AddCommGroup A] [Module K A] [Coalgebra K A]
    (𝒜 : ℕ → Submodule K A) [GradedCoalgebra 𝒜] :
    haveI := (isFilteredCoalgebra_canonical 𝒜).2
    haveI := hasFilteredCounit_canonical 𝒜
    ∃ e : A ≃ₗc[K] Gr (.decreasing (canonicalDecreasingFiltration 𝒜)),
      IsGradedCoalgEquiv 𝒜 (grPiece _) e := by
  have := (isFilteredCoalgebra_canonical 𝒜).2
  have := hasFilteredCounit_canonical 𝒜
  obtain ⟨e, he⟩ := exists_coalgEquiv_of_graded _ 𝒜 LinearMap.id (mem_canonical_decreasing 𝒜)
    (fun n b hb hb' => (decompose_of_mem_same 𝒜 hb).symm.trans
      (decompose_eq_zero_of_mem_decreasing 𝒜 n hb'))
    (fun n a ha => exists_sub_mem_decreasing 𝒜 n ha) (by simp) (by simp)
  exact ⟨e, map_decompose _ 𝒜 e.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩⟩

/-- Example: the associated graded bialgebra of a graded bialgebra, with its decreasing filtration
by the degree, is that graded bialgebra. -/
theorem exists_bialgEquiv_canonical_decreasing [Ring A] [Bialgebra K A] (𝒜 : ℕ → Submodule K A)
    [GradedBialgebra 𝒜] :
    haveI : IsFilteredBialgebra (.decreasing (canonicalDecreasingFiltration 𝒜)) :=
      { (isFilteredAlgebra_canonical 𝒜).2, (isFilteredCoalgebra_canonical 𝒜).2 with }
    haveI := hasFilteredCounit_canonical 𝒜
    ∃ e : A ≃ₐc[K] Gr (.decreasing (canonicalDecreasingFiltration 𝒜)),
      IsGradedBialgEquiv 𝒜 (grPiece _) e := by
  have : IsFilteredBialgebra (.decreasing (canonicalDecreasingFiltration 𝒜)) :=
    { (isFilteredAlgebra_canonical 𝒜).2, (isFilteredCoalgebra_canonical 𝒜).2 with }
  have := hasFilteredCounit_canonical 𝒜
  obtain ⟨e, he⟩ := exists_bialgEquiv_of_graded _ 𝒜 LinearMap.id (mem_canonical_decreasing 𝒜)
    (fun n b hb hb' => (decompose_of_mem_same 𝒜 hb).symm.trans
      (decompose_eq_zero_of_mem_decreasing 𝒜 n hb'))
    (fun n a ha => exists_sub_mem_decreasing 𝒜 n ha) (by simp) (by simp) (by simp) (by simp)
  exact ⟨e, map_decompose _ 𝒜 e.toCoalgEquiv.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩⟩

end CanonicalDecreasing

section Algebra

variable [Ring A] [Algebra K A]

/-- Example: with the filtration `K ⊆ A ⊆ A ⊆ …` the elements of the associated graded algebra have
parts in the degrees `0` and `1` only, and the product of two parts of degree `1` is zero. -/
theorem mul_eq_zero_of_twoSteps :
    letI F : VectorSpaceFiltration K A := .increasing (twoSteps ⊤ le_top)
    haveI : IsFilteredAlgebra F := (isFilteredAlgebra_twoSteps_iff _ _).2 le_top
    ∀ x y : Gr F, (∀ n > 1, decompose (grPiece F) x n = 0) ∧
      (decompose (grPiece F) x 1 * decompose (grPiece F) y 1 : Gr F) = 0 := by
  set F : VectorSpaceFiltration K A := .increasing (twoSteps ⊤ le_top)
  have : IsFilteredAlgebra F := (isFilteredAlgebra_twoSteps_iff _ _).2 le_top
  refine fun x y => ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨a, ha⟩ := (decompose (grPiece F) x n).2
    obtain ⟨n, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
    exact Subtype.ext (ha.symm.trans ((toGr_eq_zero_iff F _ _).2 trivial))
  · obtain ⟨a, ha⟩ := (decompose (grPiece F) x 1).2
    obtain ⟨b, hb⟩ := (decompose (grPiece F) y 1).2
    rw [← ha, ← hb]
    exact (toGr_mul_toGr _ 1 1 a b).trans ((toGr_eq_zero_iff _ 2 _).2 trivial)

/-- Link: for an increasing filtration whose union is the algebra, the associated graded algebra is
the quotient of the Rees algebra by which the library defines it. -/
theorem exists_algEquiv_rees (G : AlgebraFiltration K A) :
    letI F : VectorSpaceFiltration K A := .increasing ⟨G.piece, G.mono⟩
    ∃ (_ : IsFilteredAlgebra F) (e : Gr F ≃ₐ[K] G.AssociatedGraded),
      (∀ n a, e (toGr F n a) = G.gradedProj n a) ∧
        ∀ x n, e (decompose (grPiece F) x n) ∈ G.gradedPiece n := by
  classical
  set F : VectorSpaceFiltration K A := .increasing ⟨G.piece, G.mono⟩
  have hF : IsFilteredAlgebra F := ⟨G.one_mem, fun p q => Submodule.mul_le.2 fun _ hx _ hy =>
    G.mul_mem hx hy⟩
  have h0 : ∀ n (a : step F n), G.gradedProj n a = 0 ↔ (a : A) ∈ nextStep F n
    | 0, a => (map_eq_zero_iff _ G.gradedProj_zero_injective).trans
        (Subtype.ext_iff.trans (Submodule.mem_bot K).symm)
    | n + 1, a => G.gradedProj_succ_eq_zero_iff a
  let f : Gr F →ₗ[K] G.AssociatedGraded :=
    liftSymbol F (fun n => G.gradedProj n) fun n a ha => (h0 n a).2 ha
  have hf : ∀ n a, f (toGr F n a) = G.gradedProj n a := fun n a => liftSymbol_symbol ..
  have hinj : Function.Injective f := (injective_iff_map_eq_zero f).2 fun x hx => by
    choose a ha using fun n => (decompose (grPiece F) x n).2
    have hx' : x = ∑ n ∈ (decompose (grPiece F) x).support, toGr F n (a n) := by
      simp only [ha]
      exact (sum_support_decompose (grPiece F) x).symm
    rw [hx', map_sum] at hx
    simp only [hf] at hx
    rw [hx']
    exact Finset.sum_eq_zero fun n hn => (toGr_eq_zero_iff F n _).2
      ((h0 n _).1 ((G.sum_gradedProj_eq_zero_iff _ a).1 hx n hn))
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.1 <| eq_top_iff.2 <|
    G.iSup_gradedPiece.ge.trans <| iSup_le fun n => by
      rintro _ ⟨a, rfl⟩
      exact ⟨toGr F n a, hf n a⟩
  refine ⟨hF, .ofLinearEquiv (.ofBijective f ⟨hinj, hsurj⟩) ((hf 0 _).trans G.gradedProj_one)
    fun x y => ?_, hf, fun x n => ?_⟩
  swap
  · obtain ⟨a, ha⟩ := (decompose (grPiece F) x n).2
    exact ⟨a, (hf n a).symm.trans (congrArg f ha)⟩
  change f (x * y) = f x * f y
  induction x using toGr_induction F with
  | zero => rw [zero_mul, map_zero, zero_mul]
  | add x x' hx hx' => rw [add_mul, map_add, map_add, add_mul, hx, hx']
  | toGr p a =>
    induction y using toGr_induction F with
    | zero => rw [mul_zero, map_zero, mul_zero]
    | add y y' hy hy' => rw [mul_add, map_add, map_add, mul_add, hy, hy']
    | toGr q b =>
      rw [toGr_mul_toGr, hf, hf, hf]
      exact (G.gradedProj_mul a b).symm

end Algebra

section Sweedler

open Hopf SweedlerFiltration

/-- The associated graded bialgebra of Sweedler's Hopf algebra with its coradical filtration. -/
abbrev SweedlerGr : Type := Gr (.increasing filtration)

/-- The class of `g` in degree `0`. -/
def classG : SweedlerGr := toGr (.increasing filtration) 0 ⟨Sweedler.g, g_mem 0⟩

/-- The class of `x` in degree `1`. -/
def classX : SweedlerGr := toGr (.increasing filtration) 1 ⟨Sweedler.x, Submodule.mem_top⟩

/-- The class of `gx` in degree `1`. -/
def classGX : SweedlerGr := toGr (.increasing filtration) 1 ⟨Sweedler.gx, Submodule.mem_top⟩

/-- Example: products in the associated graded bialgebra of Sweedler's Hopf algebra. -/
theorem mul_sweedler : classG * classX = classGX ∧ classX * classG = -classGX ∧
    (decompose (grPiece (.increasing filtration)) classGX 1 : SweedlerGr) = classGX ∧ classGX ≠ 0 :=
  ⟨grMul_sweedler.1, grMul_sweedler.2.1, decompose_of_mem_same _ ⟨_, rfl⟩, grMul_sweedler.2.2⟩

/-- Example: the class of `x` has degree `1`, and its coproduct is `x ⊗ g + 1 ⊗ x`. -/
theorem comul_sweedler :
    (decompose (grPiece (.increasing filtration)) classX 1 : SweedlerGr) = classX ∧
      Coalgebra.comul (R := ℚ) classX = classX ⊗ₜ[ℚ] classG + 1 ⊗ₜ[ℚ] classX :=
  ⟨decompose_of_mem_same _ ⟨_, rfl⟩, grComul_sweedler⟩

end Sweedler

section Enveloping

open EnvelopingFiltration (filtration linearPart ι_mem)
open UniversalEnvelopingAlgebra (ι)

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra

variable (K) (L : Type*) [LieRing L] [LieAlgebra K L]

/-- The class in degree one of an element of the Lie algebra. -/
def generator (x : L) : Gr (.increasing (filtration K L)) :=
  toGr (.increasing (filtration K L)) 1 ⟨ι K x, ι_mem K x⟩

/-- The associated graded bialgebra of an enveloping algebra is generated by the classes in degree
one of the elements of the Lie algebra. -/
theorem adjoin_range_generator : Algebra.adjoin K (Set.range (generator K L)) = ⊤ := by
  set F : VectorSpaceFiltration K _ := .increasing (filtration K L)
  have key : ∀ n a, toGr F n a ∈ Algebra.adjoin K (Set.range (generator K L)) := by
    intro n
    induction n with
    | zero =>
      rintro ⟨a, ha⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ((pow_zero (linearPart K L)).le ha)
      exact (toGr_algebraMap F c).symm ▸ Subalgebra.algebraMap_mem _ c
    | succ n ih =>
      rintro ⟨a, ha⟩
      have h : ∀ a ∈ linearPart K L ^ n * linearPart K L, ∃ h : a ∈ filtration K L (n + 1),
          toGr F (n + 1) ⟨a, h⟩ ∈ Algebra.adjoin K (Set.range (generator K L)) := by
        intro a ha
        induction ha using Submodule.mul_induction_on' with
        | mem_mul_mem m hm v hv =>
          obtain ⟨_, hc, _, ⟨x, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hv
          obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hc
          have h := Submodule.mul_mem_mul hm hv
          rw [← pow_succ] at h
          have h1 : toGr F (n + 1) ⟨_, h⟩ = toGr F n ⟨m, hm⟩ * generator K L x := by
            refine Eq.trans ?_ (toGr_mul_toGr F n 1 _ _).symm
            refine (toGr_eq_iff F (n + 1) _ _).2 ?_
            change m * (algebraMap K _ c + ι K x) - m * ι K x ∈ linearPart K L ^ n
            rw [mul_add, add_sub_cancel_right, ← Algebra.commutes, ← Algebra.smul_def]
            exact Submodule.smul_mem _ c hm
          exact ⟨h, h1 ▸ mul_mem (ih ⟨m, hm⟩) (Algebra.subset_adjoin ⟨x, rfl⟩)⟩
        | add a ha b hb ha' hb' =>
          obtain ⟨h, h'⟩ := ha'
          obtain ⟨k, k'⟩ := hb'
          exact ⟨add_mem h k, (map_add (toGr F (n + 1)) ⟨a, h⟩ ⟨b, k⟩).symm ▸ add_mem h' k'⟩
      exact (h a (pow_succ (linearPart K L) n ▸ ha)).2
  refine eq_top_iff.2 fun x _ => ?_
  induction x using toGr_induction F with
  | zero => exact zero_mem _
  | toGr n a => exact key n a
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)

/-- Example: the associated graded bialgebra of an enveloping algebra is commutative, and its part
of degree `0` consists of the scalars. -/
theorem enveloping : letI F : VectorSpaceFiltration K _ := .increasing (filtration K L)
    (∀ x y : Gr F, x * y = y * x) ∧
      ∀ x : Gr F, decompose (grPiece F) x 0 = algebraMap K (Gr F) (Coalgebra.counit x) := by
  set F : VectorSpaceFiltration K _ := .increasing (filtration K L)
  refine ⟨fun x y => ?_, fun x => ?_⟩
  · have h : ∀ x, x ∈ Algebra.adjoin K (Set.range (generator K L)) := fun x =>
      adjoin_range_generator K L ▸ Algebra.mem_top
    refine Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h y) ?_
    rintro _ ⟨b, rfl⟩
    refine (Algebra.commute_of_mem_adjoin_of_forall_mem_commute (h x) ?_).symm
    rintro _ ⟨a, rfl⟩
    exact grMul_ι_comm K b a
  · induction x using toGr_induction F with
    | zero => rw [decompose_zero, map_zero, map_zero]; rfl
    | add x y hx hy => rw [decompose_add, map_add, map_add, ← hx, ← hy]; rfl
    | toGr n a =>
      rw [decompose_toGr]
      split_ifs with hn
      · subst hn
        obtain ⟨a, ha⟩ := a
        obtain ⟨c, rfl⟩ := Submodule.mem_one.1 ((pow_zero (linearPart K L)).le ha)
        rw [counit_toGr_zero, Bialgebra.counit_algebraMap]
        exact toGr_algebraMap F c
      · rw [counit_toGr_of_ne F hn, map_zero]

end Enveloping

section Coradical

/-- Link: for the coradical filtration, the associated graded space of a coalgebra is the one that
the library defines. -/
theorem exists_equiv_coradical [AddCommGroup A] [Module K A] [Coalgebra K A]
    (F : IncreasingFiltration K A) (h : F.toFun = Coalgebra.coradicalFiltration K A)
    [IsFilteredCoalgebra (.increasing F)] :
    ∃ e : Gr (.increasing F) ≃ₗ[K] Coalgebra.AssociatedGraded K A,
      (∀ n (a : F n), e (toGr (.increasing F) n a) = DirectSum.lof K ℕ
        (Coalgebra.AssociatedGradedPiece K A) n (Submodule.Quotient.mk ⟨a, h ▸ a.2⟩)) ∧
      ∀ x n, e (decompose (grPiece (.increasing F)) x n) =
        DirectSum.lof K ℕ (Coalgebra.AssociatedGradedPiece K A) n (e x n) := by
  obtain ⟨F, hmono⟩ := F
  obtain rfl : F = Coalgebra.coradicalFiltration K A := h
  set F : VectorSpaceFiltration K A := .increasing ⟨Coalgebra.coradicalFiltration K A, hmono⟩
  have hb : ∀ n, IncreasingFiltration.below ⟨Coalgebra.coradicalFiltration K A, hmono⟩ n =
    Coalgebra.coradicalFiltrationPred K A n := fun n => by cases n <;> rfl
  let e : Gr F ≃ₗ[K] Coalgebra.AssociatedGraded K A :=
    DFinsupp.mapRange.linearEquiv fun n => Submodule.quotEquivOfEq _ _ (by rw [hb])
  have he : ∀ n a, e (toGr F n a) = DirectSum.lof K ℕ (Coalgebra.AssociatedGradedPiece K A) n
      (Submodule.Quotient.mk ⟨a, a.2⟩) := fun n a =>
    DFinsupp.mapRange_single (hf := fun _ => map_zero _)
  refine ⟨e, he, fun x n => ?_⟩
  induction x using toGr_induction F with
  | zero => rw [decompose_zero, map_zero]; exact (map_zero e).trans (map_zero _).symm
  | add x y hx hy =>
    have h : (decompose (grPiece F) (x + y) n : Gr F) =
        decompose (grPiece F) x n + decompose (grPiece F) y n := by rw [decompose_add]; rfl
    rw [h, map_add, map_add, hx, hy]
    exact (map_add (DirectSum.lof K ℕ (Coalgebra.AssociatedGradedPiece K A) n) _ _).symm
  | toGr m a =>
    rw [decompose_toGr, he]
    split_ifs with hm
    · subst hm
      rw [he, DirectSum.lof_apply]
    · refine (map_zero e).trans (Eq.symm (Eq.trans (congrArg _ ?_) (map_zero _)))
      exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hm)

/-- Link: a pointed Hopf algebra `H` is a lifting of a graded Hopf algebra `A` only if the
associated graded bialgebra of `H` for the coradical filtration is `A`. -/
theorem exists_equiv_of_lifting {A H : Type*} [Ring A] [HopfAlgebra K A] [Ring H] [HopfAlgebra K H]
    (𝒜 : ℕ → Submodule K A) [GradedBialgebra 𝒜] (L : HopfAlgebra.Lifting 𝒜 H)
    (F : IncreasingFiltration K H) (h : F.toFun = Coalgebra.coradicalFiltration K H)
    [IsFilteredBialgebra (.increasing F)] :
    ∃ e : A ≃ₐc[K] Gr (.increasing F), IsGradedBialgEquiv 𝒜 (grPiece _) e := by
  obtain ⟨F, hmono⟩ := F
  obtain rfl : F = Coalgebra.coradicalFiltration K H := h
  obtain ⟨ψ, hψ, hone, hmul⟩ := L.exists_section
  set F : VectorSpaceFiltration K H := .increasing ⟨Coalgebra.coradicalFiltration K H, hmono⟩
  have hb : ∀ n, nextStep F n = Coalgebra.coradicalFiltrationPred K H n :=
    fun n => by cases n <;> rfl
  refine (exists_bialgEquiv_of_graded F 𝒜 ψ hψ.mem (fun n b hbn hb' => ?_) (fun n a ha => ?_) ?_
    (fun i j a ha b hb' => ?_) hψ.counit_eq fun n b hbn => ?_).imp fun e he =>
      map_decompose _ 𝒜 e.toCoalgEquiv.toLinearMap fun n a ha => ⟨_, (he n a ha).symm⟩
  · rw [hb] at hb'
    have h1 := (hψ.mk_eq n ⟨b, hbn⟩).symm.trans ((Submodule.Quotient.mk_eq_zero _).2 hb')
    exact congrArg Subtype.val ((L.equiv n).map_eq_zero_iff.1 h1)
  · obtain ⟨b, hb'⟩ := (L.equiv n).surjective (Submodule.Quotient.mk ⟨a, ha⟩)
    have h1 := (Submodule.Quotient.eq _).1 (hb'.symm.trans (hψ.mk_eq n b).symm)
    rw [hb]
    exact ⟨b, b.2, h1⟩
  · rw [hone, sub_self]
    exact zero_mem _
  · rw [hb]
    exact hmul i j a ha b hb'
  · have h1 := hψ.comul_sub_mem n b hbn
    cases n with
    | zero =>
      refine (iSup₂_le fun pq hpq => absurd hpq (Nat.succ_ne_zero _) : _ ≤ (⊥ : Submodule K _)) h1
    | succ n =>
      refine (iSup₂_le fun pq hpq => ?_ :
        _ ≤ Submodule.tensorAntidiagonal (Coalgebra.coradicalFiltration K H) n) h1
      exact le_iSup₂_of_le (f := fun (pq : ℕ × ℕ) (_ : pq.1 + pq.2 = n) =>
        Submodule.map₂ (TensorProduct.mk K H H) (Coalgebra.coradicalFiltration K H pq.1)
          (Coalgebra.coradicalFiltration K H pq.2)) pq (by omega) le_rfl

end Coradical

end Published5.AssociatedGradedTests
