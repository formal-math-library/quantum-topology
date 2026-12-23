/-
Tests for the continuation map with powers of variables.
-/
import Canon.FloerAnalysis.Naturality.Continuation.Sanity
import Canon.Lemmas.Links2.WeightedCounts.Sums
import Canon.Published2.WeightedCounts.Continuation
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Tests for `Published2.WeightedCounts.continuationMap`

* With one basepoint and a variable `U` the coefficient of `U^n · y` in the value at `x` is
  `FloerAnalysis.continuationCount`, the number of strips from `x` to `y` of multiplicity `n`.
* The map preserves the Maslov grading, where every variable has grading `-2`.
* On the zero-fold symmetric product, and on the torus between a meridian and a longitude for the
  complex structure, the map is the identity.
* A family without square `-1` gives zero.
-/

namespace Published2.WeightedCounts.ContinuationSanity

open Set HeegaardFloer FloerAnalysis
open scoped Manifold ContDiff

/-- Numbers of elements read from a weighted count, when an additive map takes the weights to zero
and one. -/
theorem map_finsum_ncard {Φ V R : Type*} [AddCommMonoid R] [Module (ZMod 2) R] {I Q : Φ → Prop}
    [DecidablePred Q] {M : Φ → Set V} {W : Φ → R} (hM : ∀ φ ψ, ∀ u ∈ M φ, u ∈ M ψ → φ = ψ)
    (hfin : {u | ∃ φ, I φ ∧ u ∈ M φ}.Finite) (g : R →+ ZMod 2)
    (hg : ∀ φ, g (W φ) = if Q φ then 1 else 0) :
    g (∑ᶠ (φ) (_ : I φ), ((M φ).ncard : ZMod 2) • W φ) =
      {u | ∃ φ, I φ ∧ Q φ ∧ u ∈ M φ}.ncard := by
  have hd : Pairwise (Function.onFun Disjoint M) := fun φ ψ h =>
    disjoint_left.2 fun u hu hu' => h (hM φ ψ u hu hu')
  have := hfin.to_subtype
  have ht : {φ | I φ ∧ (M φ).Nonempty}.Finite := by
    refine Finite.of_injective (fun φ : {φ | I φ ∧ (M φ).Nonempty} =>
      (⟨φ.2.2.some, φ.1, φ.2.1, φ.2.2.some_mem⟩ : {u | ∃ φ, I φ ∧ u ∈ M φ})) fun φ ψ h => ?_
    have h' : φ.2.2.some = ψ.2.2.some := congrArg Subtype.val h
    exact Subtype.ext (hM _ _ _ φ.2.2.some_mem (h' ▸ ψ.2.2.some_mem))
  have hsum : ∑ᶠ (φ) (_ : I φ), ((M φ).ncard : ZMod 2) • W φ =
      ∑ᶠ φ ∈ {φ | I φ ∧ (M φ).Nonempty}, ((M φ).ncard : ZMod 2) • W φ := by
    refine finsum_congr fun φ => ?_
    by_cases h : (M φ).Nonempty
    · simp [h]
    · simp [not_nonempty_iff_eq_empty.1 h]
  have hset : {u | ∃ φ, I φ ∧ Q φ ∧ u ∈ M φ} =
      ⋃ φ ∈ {φ | I φ ∧ (M φ).Nonempty} ∩ {φ | Q φ}, M φ := by
    ext u
    simp only [mem_ofPred_eq, mem_iUnion, mem_inter_iff, exists_prop]
    exact exists_congr fun φ => ⟨fun h => ⟨⟨⟨h.1, u, h.2.2⟩, h.2.1⟩, h.2.2⟩,
      fun h => ⟨h.1.1.1, h.1.2, h.2⟩⟩
  rw [hsum, g.map_finsum_mem _ ht, hset, (ht.subset inter_subset_left).ncard_biUnion
    (fun φ hφ => hfin.subset fun u hu => ⟨φ, hφ.1.1, hu⟩) (hd.set_pairwise _),
    Nat.cast_finsum_mem (ht.subset inter_subset_left)]
  refine finsum_congr fun φ => ?_
  rw [Nat.cast_smul_eq_nsmul, map_nsmul, hg]
  by_cases h : Q φ <;> simp [h]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d k : ℕ} {R : Type*} [CommSemiring R] [Algebra (ZMod 2) R] {a b : Fin d → Set S} {w : Fin k → S}
  {U : Fin k → R} {K : StripFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- The coefficient of `y` in the value at `x`. -/
theorem continuationMap_single_apply [Finite ↥(torus a ∩ torus b)] (x y : ↥(torus a ∩ torus b)) :
    continuationMap a b w U K (Finsupp.single x 1) y =
      ∑ᶠ (φ : WhitneyClass (torus a) (torus b) x.1 y.1) (_ : ∀ μ, IsMaslovIndex a b φ μ ↔ μ = 0),
        ((continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x.1 y.1 φ).ncard : ZMod 2) •
          discWeight a b w U φ := by
  classical
  have := Fintype.ofFinite ↥(torus a ∩ torus b)
  rw [continuationMap, Finsupp.linearCombination_single, one_smul, finsum_eq_sum_of_fintype,
    Finsupp.finsetSum_apply, Finset.sum_eq_single y (fun y' _ h => Finsupp.single_eq_of_ne' h)
      (fun h => absurd (Finset.mem_univ y) h), Finsupp.single_eq_same]

/-- For one variable the coefficients are the numbers of strips by multiplicity, when there are
finitely many strips of index zero. -/
theorem coeff_continuationMap [Finite ↥(torus a ∩ torus b)] (z : S) (x y : ↥(torus a ∩ torus b))
    (hfin : {u | ∃ φ : WhitneyClass (torus a) (torus b) x.1 y.1,
      (∀ μ, IsMaslovIndex a b φ μ ↔ μ = 0) ∧
        u ∈ continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x.1 y.1 φ}.Finite) (n : ℕ) :
    (continuationMap a b (fun _ : Fin 1 => z)
      (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) (ZMod 2)) K (Finsupp.single x 1) y).coeff
        (Finsupp.single 0 n) = continuationCount a b z K x y n := by
  classical
  rw [continuationMap_single_apply]
  refine (map_finsum_ncard (Q := fun φ => ∀ m, IsClassMultiplicity a b z φ m ↔ m = n)
    (M := continuationModuli 𝓘(ℝ, Fin d → ℂ) K (torus a) (torus b) x.1 y.1)
    (fun φ ψ u ⟨_, _, h, _⟩ ⟨_, _, h', _⟩ => h.symm.trans h') hfin
    (MvPolynomial.lcoeff (ZMod 2) (Finsupp.single 0 n)).toAddMonoidHom fun φ => ?_).trans ?_
  · change MvPolynomial.coeff _ (discWeight _ _ _ _ φ) = _
    by_cases h : ∃ m : ℕ, ∀ i, IsClassMultiplicity a b z φ i ↔ i = m
    · obtain ⟨m, hm⟩ := h
      rw [discWeight_eq (n := fun _ => m) fun _ => hm]
      simp [hm, MvPolynomial.coeff_X_pow]
    · rw [discWeight, dif_neg fun ⟨m, hm⟩ => h ⟨m 0, hm 0⟩, if_neg fun h' => h ⟨n, h'⟩]
      exact MvPolynomial.coeff_zero _
  · rfl

/-- A family of endomorphisms that is not one of almost complex structures gives zero. -/
theorem continuationMap_eq_zero (hK : ¬ IsAlmostComplexFamily 𝓘(ℝ, Fin d → ℂ) K) :
    continuationMap a b w U K = 0 := by
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring ?_
  simp [continuationMap, continuationModuli, hK]

/-- The map preserves the Maslov grading when every variable has grading `-2`. -/
theorem continuationMap_mem_maslovPiece {z : Fin k → S}
    {J : ℝ → ∀ x : SymmetricProductSpace S d,
      TangentSpace 𝓘(ℝ, Fin d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin d → ℂ) x}
    {r : ℕ} {comp : Fin k → Fin r} {M : ↥(torus a ∩ torus b) → ℤ}
    {A : ↥(torus a ∩ torus b) → Fin r → ℚ} (h : IsGrading a b w z J comp M A) (e : ℤ) :
    maslovPiece M e ≤ (maslovPiece M e).comap (continuationMap a b w
      (MvPolynomial.X : Fin k → MvPolynomial (Fin k) (ZMod 2)) K).toAddMonoidHom := by
  refine (AddSubgroup.closure_le _).2 ?_
  rintro _ ⟨x, m, hx, rfl⟩
  change continuationMap a b w MvPolynomial.X K (Finsupp.single x _) ∈ maslovPiece M e
  rw [continuationMap, Finsupp.linearCombination_single]
  refine finsum_induction (p := fun c => MvPolynomial.monomial m (1 : ZMod 2) • c ∈ maslovPiece M e)
    ?_ ?_ fun y => ?_
  · rw [smul_zero]
    exact zero_mem _
  · intro c c' hc hc'
    rw [smul_add]
    exact add_mem hc hc'
  refine finsum_induction (p := fun q => MvPolynomial.monomial m (1 : ZMod 2) •
    Finsupp.single y q ∈ maslovPiece M e) ?_ ?_ fun φ => ?_
  · rw [Finsupp.single_zero, smul_zero]
    exact zero_mem _
  · intro q q' hq hq'
    rw [Finsupp.single_add, smul_add]
    exact add_mem hq hq'
  refine finsum_induction (p := fun q => MvPolynomial.monomial m (1 : ZMod 2) •
    Finsupp.single y q ∈ maslovPiece M e) ?_ ?_ fun hφ => ?_
  · rw [Finsupp.single_zero, smul_zero]
    exact zero_mem _
  · intro q q' hq hq'
    rw [Finsupp.single_add, smul_add]
    exact add_mem hq hq'
  by_cases hn : ∃ n : Fin k → ℕ, ∀ i m, IsClassMultiplicity a b (w i) φ m ↔ m = n i
  · obtain ⟨n, hn⟩ := hn
    rw [discWeight_eq hn, Nat.cast_smul_eq_nsmul, ← Finsupp.smul_single, smul_comm]
    refine nsmul_mem ?_ _
    refine AddSubgroup.subset_closure ⟨y, m + Finsupp.equivFunOnFinite.symm n, ?_, ?_⟩
    · have h1 : M x - M y = maslovDifference 0 fun i => (n i : ℤ) :=
        h.1 x y φ 0 (fun i => n i) ((hφ 0).2 rfl) fun i => (hn i _).2 rfl
      simp only [maslovDifference, Finsupp.add_apply, Finsupp.equivFunOnFinite_symm_apply_apply,
        Nat.cast_add, Finset.sum_add_distrib] at h1 ⊢
      linarith
    · have hX : ∏ i, (MvPolynomial.X i : MvPolynomial (Fin k) (ZMod 2)) ^ n i =
          MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm n) 1 := by
        rw [MvPolynomial.monomial_eq, map_one, one_mul,
          Finsupp.prod_fintype _ _ fun i => pow_zero _]
        rfl
      rw [hX, Finsupp.smul_single, smul_eq_mul, MvPolynomial.monomial_mul, one_mul]
  · rw [discWeight, dif_neg hn, smul_zero, Finsupp.single_zero, smul_zero]
    exact zero_mem _

/-- On the zero-fold symmetric product, one point, every family gives the identity. -/
theorem continuationMap_point {a b : Fin 0 → Set S}
    {K : StripFamily 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)} :
    continuationMap a b w U K = LinearMap.id := by
  classical
  obtain ⟨hu⟩ := PointModel.nonempty_unique_torus_inter a b
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  obtain rfl := Subsingleton.elim x y
  have : Subsingleton (TangentBundle 𝓘(ℝ, Fin 0 → ℂ) (SymmetricProductSpace S 0)) :=
    ⟨fun v w => by
      obtain ⟨p, v⟩ := v
      obtain ⟨p', w⟩ := w
      obtain rfl : p = p' := Subsingleton.elim _ _
      exact congrArg _ (Subsingleton.elim (α := Fin 0 → ℂ) v w)⟩
  change continuationMap a b w U K (Finsupp.single x 1) x = Finsupp.single x 1 x
  have hW := PointModel.isWhitneyDisk_disk SymmetricProductSpace.mk a b x.1 x.1
  let φ : WhitneyClass (torus a) (torus b) x.1 x.1 := Quot.mk _ ⟨_, hW⟩
  have hφ : continuationModuli 𝓘(ℝ, Fin 0 → ℂ) K (torus a) (torus b) x.1 x.1 φ =
      {PointModel.disk SymmetricProductSpace.mk} := by
    refine Subset.antisymm (fun u _ => PointModel.disk_eq _ u) (singleton_subset_iff.2 ?_)
    exact ⟨⟨fun s _ t p v => Subsingleton.elim (α := Fin 0 → ℂ) _ _, contMDiffOn_of_subsingleton⟩,
      hW, rfl, contMDiffOn_const.congr fun w _ => Subsingleton.elim _ x.1,
      fun w _ => Subsingleton.elim (α := Fin 0 → ℂ) _ _⟩
  have h₀ : ∀ μ, IsMaslovIndex a b φ μ ↔ μ = 0 := PointModel.hasClassMaslovIndex_iff _ a b φ
  rw [continuationMap_single_apply, finsum_eq_single _ φ, finsum_eq_if, if_pos h₀,
    discWeight_eq (n := 0) fun i => PointModel.hasClassMultiplicity_iff _ a b (w i) φ, hφ]
  · simp
  · exact fun ψ h => absurd (PointModel.whitneyClass_eq _ a b x.1 x.1 ψ φ) h

/-- On the torus, between a meridian and a longitude, the family that stays at the complex structure
gives the identity. -/
theorem continuationMap_torus :
    continuationMap (TorusModel.meridian 1) (TorusModel.longitude 1)
      (fun _ : Fin 1 => AngleTorus.mk (-1) (-1))
      (MvPolynomial.X : Fin 1 → MvPolynomial (Fin 1) (ZMod 2))
      (fun s _ => complexStructurePath (SymmetricProductSpace AngleTorus 1) s) = LinearMap.id := by
  have hx : ∀ x ∈ torus (TorusModel.meridian 1) ∩ torus (TorusModel.longitude 1),
      x = TorusShear.crossing := fun x hx => by
    rwa [TorusModel.torus_inter_torus] at hx
  have : Subsingleton ↥(torus (TorusModel.meridian 1) ∩ torus (TorusModel.longitude 1)) :=
    ⟨fun x y => Subtype.ext ((hx _ x.2).trans (hx _ y.2).symm)⟩
  refine Finsupp.lhom_ext' fun x => LinearMap.ext_ring (Finsupp.ext fun y => ?_)
  obtain rfl := Subsingleton.elim x y
  refine MvPolynomial.ext _ _ fun m => ?_
  obtain ⟨n, rfl⟩ : ∃ n, m = Finsupp.single 0 n := ⟨m 0, Finsupp.ext fun i => by
    rw [Subsingleton.elim i 0, Finsupp.single_eq_same]⟩
  refine (coeff_continuationMap _ x x (Set.Subsingleton.finite ?_) n).trans ?_
  · rintro u ⟨φ, -, hu⟩ u' ⟨φ', -, hu'⟩
    obtain ⟨-, h, -, h'⟩ := hu
    obtain ⟨-, k, -, k'⟩ := hu'
    exact (NaturalityContinuationSanity.eq_const_of_holomorphic_torus h h').trans
      (NaturalityContinuationSanity.eq_const_of_holomorphic_torus k k').symm
  · obtain ⟨x, hx'⟩ := x
    obtain rfl := hx x hx'
    rw [NaturalityContinuationSanity.continuationCount_torus]
    simp [MvPolynomial.coeff_one, eq_comm]

end Published2.WeightedCounts.ContinuationSanity
