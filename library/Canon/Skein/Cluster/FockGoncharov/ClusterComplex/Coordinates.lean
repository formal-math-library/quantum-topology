import Canon.Skein.Cluster.FockGoncharov.ClusterComplex


noncomputable section

namespace ClusterEnsemble.Seed

open scoped Pointwise

variable {I : Type} [Fintype I] [DecidableEq I] (s : Seed I)

theorem vertex_mul_simple_of_ne (w : s.Simplex) (k : {k // k ∉ s.frozen}) {j : I}
    (h : j ≠ k) : s.vertex (w * s.mutationCoxeterMatrix.simple k) j = s.vertex w j := by
  rw [vertex, vertex, Sigma.mk.inj_iff]
  refine ⟨rfl, heq_of_eq (QuotientGroup.eq.2 ?_)⟩
  rw [mul_inv_rev, inv_mul_cancel_right]
  exact Subgroup.inv_mem _ (Subgroup.subset_closure ⟨k, Ne.symm h, rfl⟩)

theorem exists_vertex_eq (v : s.Vertex) : ∃ w, s.vertex w v.1 = v := by
  obtain ⟨j, q⟩ := v
  obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨w, rfl⟩

theorem IsAAssignment.eq_of_initial {K : Type*} [Field K] {A A' : s.Vertex → K}
    (hA : s.IsAAssignment A) (hA' : s.IsAAssignment A')
    (h1 : ∀ j, A (s.vertex 1 j) = A' (s.vertex 1 j)) : A = A' := by
  have key : ∀ w, ∀ j, A (s.vertex w j) = A' (s.vertex w j) := by
    intro w
    refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
      (p := fun w => ∀ j, A (s.vertex w j) = A' (s.vertex w j)) w h1 fun w k ih j => ?_
    rw [CoxeterMatrix.toCoxeterSystem_simple]
    by_cases hj : j = k
    · subst hj
      have e1 := hA.2 w k
      have e2 := hA'.2 w k
      simp only [← ih] at e2
      exact mul_right_cancel₀ (hA.1 (s.vertex w k)) (e1.trans e2.symm)
    · rw [vertex_mul_simple_of_ne s w k hj]
      exact ih j
  funext v
  obtain ⟨w, hw⟩ := s.exists_vertex_eq v
  rw [← hw]
  exact key w v.1

theorem IsXAssignment.eq_of_initial {K : Type*} [Field K] {X X' : s.Simplex → I → K}
    (hX : s.IsXAssignment X) (hX' : s.IsXAssignment X') (h1 : X 1 = X' 1) : X = X' := by
  funext w
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
    (p := fun w => X w = X' w) w h1 fun w k ih => ?_
  rw [CoxeterMatrix.toCoxeterSystem_simple]
  funext a
  rw [hX.2 w k a, hX'.2 w k a, ih]

theorem coordinateStabilizerA_eq_of_generic
    {A₀ : s.Vertex → FractionRing (MvPolynomial I ℤ)}
    (h₀ : s.IsAAssignment A₀ ∧
      ∀ j, A₀ (s.vertex 1 j) = algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) :
    s.coordinateStabilizerA = s.exchangeStabilizer ⊓
      ⨅ q : FractionRing (MvPolynomial I ℤ),
        MulAction.stabilizer (Equiv.Perm s.Vertex) (A₀ ⁻¹' {q}) := by
  rw [coordinateStabilizerA]
  congr 1
  refine le_antisymm (le_iInf fun q => iInf_le_of_le A₀ (iInf_le_of_le h₀ (iInf_le _ q)))
    (le_iInf fun A => le_iInf fun hA => ?_)
  obtain rfl : A = A₀ :=
    IsAAssignment.eq_of_initial s hA.1 h₀.1 fun j => (hA.2 j).trans (h₀.2 j).symm
  exact le_rfl

theorem mem_coordinateStabilizerA_iff_of_generic
    {A₀ : s.Vertex → FractionRing (MvPolynomial I ℤ)}
    (h₀ : s.IsAAssignment A₀ ∧
      ∀ j, A₀ (s.vertex 1 j) = algebraMap _ _ (MvPolynomial.X (R := ℤ) j))
    (γ : Equiv.Perm s.Vertex) :
    γ ∈ s.coordinateStabilizerA ↔ γ ∈ s.exchangeStabilizer ∧ ∀ v, A₀ (γ v) = A₀ v := by
  rw [s.coordinateStabilizerA_eq_of_generic h₀, Subgroup.mem_inf, Subgroup.mem_iInf]
  refine and_congr Iff.rfl ⟨fun h v => ?_, fun h q => ?_⟩
  · exact (Set.ext_iff.1 (MulAction.mem_stabilizer_iff.1 (h (A₀ v))) (γ v)).1
      (Set.smul_mem_smul_set (a := γ) (show v ∈ A₀ ⁻¹' {A₀ v} from rfl))
  · refine MulAction.mem_stabilizer_iff.2 (Set.ext fun x => ?_)
    rw [Set.mem_smul_set_iff_inv_smul_mem, Equiv.Perm.smul_def, Set.mem_preimage,
      Set.mem_preimage, ← h (γ⁻¹ x)]
    simp

theorem coordinateStabilizerA_eq_of_not_generic
    (h : ∀ A : s.Vertex → FractionRing (MvPolynomial I ℤ), ¬ (s.IsAAssignment A ∧
      ∀ j, A (s.vertex 1 j) = algebraMap _ _ (MvPolynomial.X (R := ℤ) j))) :
    s.coordinateStabilizerA = s.exchangeStabilizer := by
  rw [coordinateStabilizerA]
  refine inf_eq_left.2 (le_iInf fun A => le_iInf fun hA => absurd hA (h A))

open scoped Classical in
theorem coordinateStabilizerX_eq_of_generic
    {X₀ : s.Simplex → I → FractionRing (MvPolynomial I ℤ)}
    (h₀ : s.IsXAssignment X₀ ∧ ∀ j, X₀ 1 j = algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) :
    s.coordinateStabilizerX = s.exchangeStabilizer ⊓
      ⨅ q : FractionRing (MvPolynomial I ℤ), MulAction.stabilizer (Equiv.Perm s.Vertex)
        {p | ∃ w j, p = (s.facet w, (s.facet w).erase (s.vertex w j)) ∧ X₀ w j = q} := by
  rw [coordinateStabilizerX]
  congr 1
  refine le_antisymm (le_iInf fun q => iInf_le_of_le X₀ (iInf_le_of_le h₀ (iInf_le _ q)))
    (le_iInf fun X => le_iInf fun hX => ?_)
  obtain rfl : X = X₀ :=
    IsXAssignment.eq_of_initial s hX.1 h₀.1 (funext fun j => (hX.2 j).trans (h₀.2 j).symm)
  exact le_rfl

theorem coordinateStabilizerX_eq_of_not_generic
    (h : ∀ X : s.Simplex → I → FractionRing (MvPolynomial I ℤ), ¬ (s.IsXAssignment X ∧
      ∀ j, X 1 j = algebraMap _ _ (MvPolynomial.X (R := ℤ) j))) :
    s.coordinateStabilizerX = s.exchangeStabilizer := by
  rw [coordinateStabilizerX]
  refine inf_eq_left.2 (le_iInf fun X => le_iInf fun hX => absurd hX (h X))


theorem exists_int_half_abs_mul_add (m n : ℤ) :
    ∃ z : ℤ, (|(m : ℚ)| * n + m * |(n : ℚ)|) / 2 = z := by
  rcases le_total 0 (m : ℚ) with hm | hm <;> rcases le_total 0 (n : ℚ) with hn | hn
  · exact ⟨m * n, by rw [abs_of_nonneg hm, abs_of_nonneg hn]; push_cast; ring⟩
  · exact ⟨0, by rw [abs_of_nonneg hm, abs_of_nonpos hn]; push_cast; ring⟩
  · exact ⟨0, by rw [abs_of_nonpos hm, abs_of_nonneg hn]; push_cast; ring⟩
  · exact ⟨-(m * n), by rw [abs_of_nonpos hm, abs_of_nonpos hn]; push_cast; ring⟩

theorem matrixMutation_integral {ε : Matrix I I ℚ}
    (hε : ∀ a b, ¬(a ∈ s.frozen ∧ b ∈ s.frozen) → ∃ z : ℤ, ε a b = z) {k : I}
    (hk : k ∉ s.frozen) (a b : I) (hab : ¬(a ∈ s.frozen ∧ b ∈ s.frozen)) :
    ∃ z : ℤ, matrixMutation k ε a b = z := by
  change ∃ z : ℤ, (if a = k ∨ b = k then -ε a b else
    ε a b + (|ε a k| * ε k b + ε a k * |ε k b|) / 2) = z
  split_ifs with h
  · obtain ⟨z, hz⟩ := hε a b hab
    exact ⟨-z, by rw [hz]; push_cast; ring⟩
  · obtain ⟨z, hz⟩ := hε a b hab
    obtain ⟨m, hm⟩ := hε a k fun h' => hk h'.2
    obtain ⟨n, hn⟩ := hε k b fun h' => hk h'.1
    obtain ⟨z', hz'⟩ := exists_int_half_abs_mul_add m n
    refine ⟨z + z', ?_⟩
    rw [hz, hm, hn, hz']
    push_cast
    ring

theorem mutationAction_simple_eq (k : {k // k ∉ s.frozen}) :
    s.mutationAction (s.mutationCoxeterMatrix.simple k) = matrixMutation (k : I) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ k

theorem exchangeMatrixAt_integral (w : s.Simplex) (a b : I)
    (hab : ¬(a ∈ s.frozen ∧ b ∈ s.frozen)) : ∃ z : ℤ, s.exchangeMatrixAt w a b = z := by
  rw [exchangeMatrixAt]
  generalize w⁻¹ = u
  revert a b
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => ∀ a b, ¬(a ∈ s.frozen ∧ b ∈ s.frozen) →
      ∃ z : ℤ, s.mutationAction u s.ε a b = z) u s.ε_int fun u k ih => ?_
  intro a b hab
  rw [map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
    s.mutationAction_simple_eq]
  exact s.matrixMutation_integral ih k.2 a b hab


section XCoordinates

variable (K : Type*) [Field K]

def xMutation (k : I) (p : Matrix I I ℚ × (I → K)) : I → K := fun a =>
  if a = k then (p.2 k)⁻¹ else p.2 a * (1 + p.2 k ^ (-⌊p.1 a k⌋.sign)) ^ (-⌊p.1 a k⌋)

theorem xMutation_eq_mutateXCluster (i : ClusterAlgebra.Feed I) (k : I) (x : I → K) :
    xMutation K k (i.ε.map (Int.cast : ℤ → ℚ), x) = i.mutateXCluster k x := by
  funext a
  simp only [xMutation, ClusterAlgebra.Feed.mutateXCluster, Matrix.map_apply, Int.floor_intCast]

theorem xMutation_cancel {y : K} (hy : y ≠ 0) (hy1 : 1 + y ≠ 0) (z : ℤ) (c : K) :
    c * (1 + y ^ (-z.sign)) ^ (-z) * (1 + y⁻¹ ^ (-(-z).sign)) ^ (-(-z)) = c := by
  rw [Int.sign_neg, neg_neg, neg_neg, inv_zpow']
  rcases Int.sign_trichotomy z with h | h | h
  · have hne : 1 + y ^ (-z.sign) ≠ 0 := by
      rw [h, zpow_neg_one, show 1 + y⁻¹ = y⁻¹ * (1 + y) by
        rw [mul_add, mul_one, inv_mul_cancel₀ hy, add_comm]]
      exact mul_ne_zero (inv_ne_zero hy) hy1
    rw [mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]
  · rw [Int.sign_eq_zero_iff_zero.1 h]
    simp
  · have hne : 1 + y ^ (-z.sign) ≠ 0 := by rwa [h, neg_neg, zpow_one]
    rw [mul_assoc, ← zpow_add₀ hne, neg_add_cancel, zpow_zero, mul_one]

open scoped Classical in
def xSeedMutation (k : I) : Equiv.Perm (Matrix I I ℚ × (I → K)) :=
  Function.Involutive.toPerm (fun p => (matrixMutation k p.1,
    if (∀ a, ∃ z : ℤ, p.1 a k = z) ∧ p.2 k ≠ 0 ∧ 1 + p.2 k ≠ 0 then xMutation K k p else p.2))
    fun p => by
    obtain ⟨ε, x⟩ := p
    have hcol : ∀ a, matrixMutation k ε a k = -ε a k := fun a => by
      change (if a = k ∨ k = k then -ε a k else _) = -ε a k
      rw [if_pos (Or.inr rfl)]
    have hint : (∀ a, ∃ z : ℤ, matrixMutation k ε a k = z) ↔ ∀ a, ∃ z : ℤ, ε a k = z := by
      refine forall_congr' fun a => ?_
      rw [hcol]
      exact ⟨fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩,
        fun ⟨z, hz⟩ => ⟨-z, by rw [hz]; push_cast; ring⟩⟩
    have hmm : matrixMutation k (matrixMutation k ε) = ε :=
      Function.Involutive.toPerm_involutive _ ε
    by_cases hg : (∀ a, ∃ z : ℤ, ε a k = z) ∧ x k ≠ 0 ∧ 1 + x k ≠ 0
    · have hxk : xMutation K k (ε, x) k = (x k)⁻¹ := if_pos rfl
      have hg' : (∀ a, ∃ z : ℤ, matrixMutation k ε a k = z) ∧ xMutation K k (ε, x) k ≠ 0 ∧
          1 + xMutation K k (ε, x) k ≠ 0 := by
        refine ⟨hint.2 hg.1, by rw [hxk]; exact inv_ne_zero hg.2.1, ?_⟩
        rw [hxk, show 1 + (x k)⁻¹ = (x k)⁻¹ * (1 + x k) by
          rw [mul_add, mul_one, inv_mul_cancel₀ hg.2.1, add_comm]]
        exact mul_ne_zero (inv_ne_zero hg.2.1) hg.2.2
      simp only [if_pos hg, if_pos hg', hmm]
      refine Prod.ext rfl (funext fun a => ?_)
      by_cases ha : a = k
      · subst ha
        simp [xMutation]
      · obtain ⟨z, hz⟩ := hg.1 a
        have hz' : matrixMutation k ε a k = ((-z : ℤ) : ℚ) := by rw [hcol, hz]; push_cast; ring
        have e2 : xMutation K k (ε, x) a = x a * (1 + x k ^ (-z.sign)) ^ (-z) := by
          simp only [xMutation, if_neg ha, hz, Int.floor_intCast]
        have e1 : xMutation K k (matrixMutation k ε, xMutation K k (ε, x)) a =
            xMutation K k (ε, x) a * (1 + (x k)⁻¹ ^ (-(-z).sign)) ^ (-(-z)) := by
          simp only [xMutation, if_neg ha, hz', Int.floor_intCast, ↓reduceIte]
        change xMutation K k (matrixMutation k ε, xMutation K k (ε, x)) a = x a
        rw [e1, e2]
        exact xMutation_cancel K hg.2.1 hg.2.2 z (x a)
    · have hg' : ¬ ((∀ a, ∃ z : ℤ, matrixMutation k ε a k = z) ∧ x k ≠ 0 ∧ 1 + x k ≠ 0) :=
        fun h => hg ⟨hint.1 h.1, h.2⟩
      simp only [if_neg hg, if_neg hg', hmm]

theorem xSeedMutation_snd (k : I) (p : Matrix I I ℚ × (I → K))
    (h : (∀ a, ∃ z : ℤ, p.1 a k = z) ∧ p.2 k ≠ 0 ∧ 1 + p.2 k ≠ 0) :
    (xSeedMutation K k p).2 = xMutation K k p :=
  if_pos h

def xSeedAction : s.Simplex →* Equiv.Perm (Matrix I I ℚ × (I → K)) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift ⟨fun k => xSeedMutation K (k : I), fun k l => by
    by_cases h : k = l
    · subst h
      refine Equiv.ext fun p => ?_
      simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply]
      exact Function.Involutive.toPerm_involutive _ p
    · simp [mutationCoxeterMatrix, h]⟩

theorem xSeedAction_simple (k : {k // k ∉ s.frozen}) :
    s.xSeedAction K (s.mutationCoxeterMatrix.simple k) = xSeedMutation K (k : I) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ k

theorem xSeedAction_fst (u : s.Simplex) (p : Matrix I I ℚ × (I → K)) :
    (s.xSeedAction K u p).1 = s.mutationAction u p.1 := by
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => (s.xSeedAction K u p).1 = s.mutationAction u p.1) u
    (by simp only [map_one, Equiv.Perm.one_apply]) fun u k ih => ?_
  simp only [map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
    xSeedAction_simple, mutationAction_simple_eq]
  rw [← ih]
  rfl

def xAssignmentOf (x₀ : I → K) : s.Simplex → I → K := fun w =>
  (s.xSeedAction K w⁻¹ (s.ε, x₀)).2

theorem xAssignmentOf_one (x₀ : I → K) : s.xAssignmentOf K x₀ 1 = x₀ := by
  simp only [xAssignmentOf, inv_one, map_one, Equiv.Perm.one_apply]

theorem xAssignmentOf_mul_simple (x₀ : I → K) (w : s.Simplex) (k : {k // k ∉ s.frozen}) :
    s.xAssignmentOf K x₀ (w * s.mutationCoxeterMatrix.simple k) =
      (xSeedMutation K (k : I) (s.exchangeMatrixAt w, s.xAssignmentOf K x₀ w)).2 := by
  have hq : s.xSeedAction K w⁻¹ (s.ε, x₀) = (s.exchangeMatrixAt w, s.xAssignmentOf K x₀ w) :=
    Prod.ext (s.xSeedAction_fst K w⁻¹ (s.ε, x₀)) rfl
  rw [xAssignmentOf, mul_inv_rev,
    show (s.mutationCoxeterMatrix.simple k)⁻¹ = s.mutationCoxeterMatrix.simple k from
      s.mutationCoxeterMatrix.toCoxeterSystem.inv_simple k,
    map_mul, Equiv.Perm.mul_apply, xSeedAction_simple, hq]

open scoped Classical in
theorem isXAssignment_xAssignmentOf (P : Set K) (hP0 : (0 : K) ∉ P) (hP1 : (1 : K) ∈ P)
    (hPmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hPinv : ∀ x ∈ P, x⁻¹ ∈ P)
    (hPadd : ∀ x ∈ P, 1 + x ∈ P) {x₀ : I → K} (hx₀ : ∀ j, x₀ j ∈ P) :
    s.IsXAssignment (s.xAssignmentOf K x₀) ∧ ∀ w a, s.xAssignmentOf K x₀ w a ∈ P := by
  have hnat : ∀ y ∈ P, ∀ m : ℕ, y ^ m ∈ P := fun y hy m => by
    induction m with
    | zero => simpa using hP1
    | succ m ih => rw [pow_succ]; exact hPmul _ ih _ hy
  have hzpow : ∀ y ∈ P, ∀ n : ℤ, y ^ n ∈ P := fun y hy n => by
    cases n with
    | ofNat m => simpa using hnat y hy m
    | negSucc m => rw [zpow_negSucc]; exact hPinv _ (hnat y hy _)
  have hne : ∀ y ∈ P, y ≠ 0 := fun y hy h => hP0 (h ▸ hy)
  have hmem : ∀ w a, s.xAssignmentOf K x₀ w a ∈ P := by
    intro w
    refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
      (p := fun w => ∀ a, s.xAssignmentOf K x₀ w a ∈ P) w
      (by rw [xAssignmentOf_one]; exact hx₀) fun w k ih a => ?_
    rw [CoxeterMatrix.toCoxeterSystem_simple, xAssignmentOf_mul_simple]
    change (if _ then xMutation K (k : I) _ else _) a ∈ P
    split_ifs
    · simp only [xMutation]
      split_ifs
      · exact hPinv _ (ih _)
      · exact hPmul _ (ih a) _ (hzpow _ (hPadd _ (hzpow _ (ih _) _)) _)
    · exact ih a
  refine ⟨⟨fun w a => hne _ (hmem w a), fun w k a => ?_⟩, hmem⟩
  rw [xAssignmentOf_mul_simple]
  have hgood : (∀ b, ∃ z : ℤ, s.exchangeMatrixAt w b k = z) ∧ s.xAssignmentOf K x₀ w k ≠ 0 ∧
      1 + s.xAssignmentOf K x₀ w k ≠ 0 :=
    ⟨fun b => s.exchangeMatrixAt_integral w b k fun h => k.2 h.2, hne _ (hmem w k),
      hne _ (hPadd _ (hmem w k))⟩
  change (if _ then xMutation K (k : I) _ else _) a = _
  rw [if_pos hgood]
  rfl

end XCoordinates


def positiveCone (J : Type) : Set (FractionRing (MvPolynomial J ℤ)) :=
  {f | ∃ p q : MvPolynomial J ℤ, p ≠ 0 ∧ q ≠ 0 ∧ (∀ m, 0 ≤ p.coeff m) ∧ (∀ m, 0 ≤ q.coeff m) ∧
    f = algebraMap _ _ p / algebraMap _ _ q}

theorem positiveCone_props (J : Type) :
    (0 : FractionRing (MvPolynomial J ℤ)) ∉ positiveCone J ∧ 1 ∈ positiveCone J ∧
    (∀ x ∈ positiveCone J, ∀ y ∈ positiveCone J, x * y ∈ positiveCone J) ∧
    (∀ x ∈ positiveCone J, x⁻¹ ∈ positiveCone J) ∧
    (∀ x ∈ positiveCone J, 1 + x ∈ positiveCone J) ∧
    ∀ j : J, algebraMap (MvPolynomial J ℤ) (FractionRing (MvPolynomial J ℤ))
      (MvPolynomial.X j) ∈ positiveCone J := by
  classical
  have hinj := IsFractionRing.injective (MvPolynomial J ℤ) (FractionRing (MvPolynomial J ℤ))
  have hmap : ∀ q : MvPolynomial J ℤ, q ≠ 0 →
      algebraMap _ (FractionRing (MvPolynomial J ℤ)) q ≠ 0 := fun q hq =>
    (map_ne_zero_iff _ hinj).2 hq
  have hmul : ∀ p q : MvPolynomial J ℤ, (∀ m, 0 ≤ p.coeff m) → (∀ m, 0 ≤ q.coeff m) →
      ∀ m, 0 ≤ (p * q).coeff m := fun p q hp hq m => by
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)
  refine ⟨?_, ⟨1, 1, one_ne_zero, one_ne_zero, ?_, ?_, by simp⟩, ?_, ?_, ?_, ?_⟩
  · rintro ⟨p, q, hp, hq, -, -, h⟩
    exact hmap p hp ((div_eq_zero_iff.1 h.symm).resolve_right (hmap q hq))
  · intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  · intro m
    rw [MvPolynomial.coeff_one]
    split_ifs <;> simp
  · rintro _ ⟨p, q, hp, hq, hp', hq', rfl⟩ _ ⟨p₁, q₁, hp₁, hq₁, hp₁', hq₁', rfl⟩
    exact ⟨p * p₁, q * q₁, mul_ne_zero hp hp₁, mul_ne_zero hq hq₁, hmul _ _ hp' hp₁',
      hmul _ _ hq' hq₁', by rw [map_mul, map_mul, div_mul_div_comm]⟩
  · rintro _ ⟨p, q, hp, hq, hp', hq', rfl⟩
    exact ⟨q, p, hq, hp, hq', hp', by rw [inv_div]⟩
  · rintro _ ⟨p, q, hp, hq, hp', hq', rfl⟩
    refine ⟨q + p, q, fun h => hq ?_, hq, fun m => ?_, hq', ?_⟩
    · ext m
      have h1 := congrArg (MvPolynomial.coeff m) h
      rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at h1
      have := hq' m
      have := hp' m
      rw [MvPolynomial.coeff_zero]
      linarith
    · rw [MvPolynomial.coeff_add]
      exact add_nonneg (hq' m) (hp' m)
    · rw [map_add, add_div, div_self (hmap q hq)]
  · intro j
    refine ⟨MvPolynomial.X j, 1, MvPolynomial.X_ne_zero j, one_ne_zero, fun m => ?_, fun m => ?_,
      by simp⟩
    · rw [MvPolynomial.coeff_X]
      split_ifs <;> simp
    · rw [MvPolynomial.coeff_one]
      split_ifs <;> simp

def genericXAssignment : s.Simplex → I → FractionRing (MvPolynomial I ℤ) :=
  s.xAssignmentOf _ fun j => algebraMap _ _ (MvPolynomial.X (R := ℤ) j)

theorem genericXAssignment_spec :
    (s.IsXAssignment s.genericXAssignment ∧
      ∀ j, s.genericXAssignment 1 j = algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) ∧
    ∀ w a, s.genericXAssignment w a ∈ positiveCone I := by
  obtain ⟨h0, h1, hmul, hinv, hadd, hX⟩ := positiveCone_props I
  obtain ⟨hX', hmem⟩ := s.isXAssignment_xAssignmentOf _ (positiveCone I) h0 h1 hmul hinv hadd hX
  exact ⟨⟨hX', fun j => by rw [genericXAssignment, xAssignmentOf_one]⟩, hmem⟩

open scoped Classical in
theorem coordinateStabilizerX_eq_genericX :
    s.coordinateStabilizerX = s.exchangeStabilizer ⊓
      ⨅ q : FractionRing (MvPolynomial I ℤ), MulAction.stabilizer (Equiv.Perm s.Vertex)
        {p | ∃ w j, p = (s.facet w, (s.facet w).erase (s.vertex w j)) ∧
          s.genericXAssignment w j = q} :=
  s.coordinateStabilizerX_eq_of_generic s.genericXAssignment_spec.1


omit [Fintype I] in
theorem matrixMutation_skew (d : I → ℤ) (hd : ∀ i, 0 < d i) {ε : Matrix I I ℚ}
    (hε : ∀ i j, ε i j / d j = -(ε j i / d i)) (k a b : I) :
    matrixMutation k ε a b / d b = -(matrixMutation k ε b a / d a) := by
  have hpos : ∀ i, (0 : ℚ) < d i := fun i => by exact_mod_cast hd i
  change (if a = k ∨ b = k then -ε a b else
      ε a b + (|ε a k| * ε k b + ε a k * |ε k b|) / 2) / d b =
    -((if b = k ∨ a = k then -ε b a else
      ε b a + (|ε b k| * ε k a + ε b k * |ε k a|) / 2) / d a)
  by_cases h : a = k ∨ b = k
  · rw [if_pos h, if_pos h.symm, neg_div, neg_div, hε a b]
  · rw [if_neg h, if_neg fun h' => h h'.symm]
    have hk := hpos k
    have ha := hpos a
    have hb := hpos b
    obtain ⟨x, hak⟩ : ∃ x : ℚ, ε a k = x * d k := ⟨ε a k / d k, by field_simp⟩
    obtain ⟨y, hkb⟩ : ∃ y : ℚ, ε k b = y * d b := ⟨ε k b / d b, by field_simp⟩
    have hka : ε k a = -x * d a := by
      have e := hε a k
      rw [hak, mul_div_cancel_right₀ _ hk.ne'] at e
      rw [e]
      field_simp
    have hbk : ε b k = -y * d k := by
      have e := hε k b
      rw [hkb, mul_div_cancel_right₀ _ hb.ne'] at e
      rw [e]
      field_simp
    have hba : ε b a = -(ε a b / d b) * d a := by
      rw [hε a b, neg_neg, div_mul_cancel₀ _ ha.ne']
    rw [hak, hkb, hka, hbk, hba, abs_mul, abs_mul, abs_mul, abs_mul, abs_neg, abs_neg,
      abs_of_pos hk, abs_of_pos ha, abs_of_pos hb]
    field_simp
    ring

theorem exchangeMatrixAt_skew (w : s.Simplex) (i j : I) :
    s.exchangeMatrixAt w i j / s.d j = -(s.exchangeMatrixAt w j i / s.d i) := by
  rw [exchangeMatrixAt]
  generalize w⁻¹ = u
  revert i j
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => ∀ i j, s.mutationAction u s.ε i j / s.d j =
      -(s.mutationAction u s.ε j i / s.d i)) u s.skew fun u k ih => ?_
  intro i j
  rw [map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
    s.mutationAction_simple_eq]
  exact matrixMutation_skew s.d s.d_pos ih k i j

theorem exchangeMatrixAt_diag (w : s.Simplex) (i : I) : s.exchangeMatrixAt w i i = 0 := by
  have h := s.exchangeMatrixAt_skew w i i
  have hd : (s.d i : ℚ) ≠ 0 := by exact_mod_cast (s.d_pos i).ne'
  have h2 : s.exchangeMatrixAt w i i / s.d i = 0 := by linarith
  rwa [div_eq_zero_iff, or_iff_left hd] at h2


section ACoordinates

variable (K : Type*) [Field K]

def aNumerator (k : I) (p : Matrix I I ℚ × (I → K)) : K :=
  ∏ b, p.2 b ^ ⌊p.1 k b⌋.toNat + ∏ b, p.2 b ^ (-⌊p.1 k b⌋).toNat

def aMutation (k : I) (p : Matrix I I ℚ × (I → K)) : I → K :=
  Function.update p.2 k (aNumerator K k p / p.2 k)

theorem aMutation_self (k : I) (p : Matrix I I ℚ × (I → K)) :
    aMutation K k p k = aNumerator K k p / p.2 k :=
  Function.update_self _ _ _

theorem aMutation_of_ne {k i : I} (h : i ≠ k) (p : Matrix I I ℚ × (I → K)) :
    aMutation K k p i = p.2 i :=
  Function.update_of_ne h _ _

theorem aMutation_eq_mutateACluster (i : ClusterAlgebra.Feed I) (k : I) (x : I → K) :
    aMutation K k (i.ε.map (Int.cast : ℤ → ℚ), x) = i.mutateACluster k x := by
  simp only [aMutation, aNumerator, ClusterAlgebra.Feed.mutateACluster, Matrix.map_apply,
    Int.floor_intCast, div_eq_inv_mul]

theorem aNumerator_matrixMutation {k : I} {ε : Matrix I I ℚ} (hint : ∀ b, ∃ z : ℤ, ε k b = z)
    (hkk : ε k k = 0) (a a' : I → K) (h : ∀ b, b ≠ k → a' b = a b) :
    aNumerator K k (matrixMutation k ε, a') = aNumerator K k (ε, a) := by
  have hrow : ∀ b, matrixMutation k ε k b = -ε k b := fun b => by
    change (if k = k ∨ b = k then -ε k b else _) = -ε k b
    rw [if_pos (Or.inl rfl)]
  have hzero : ∀ z : ℤ, ε k k = z → z = 0 := fun z hz => by
    have h0 : (z : ℚ) = 0 := hz ▸ hkk
    exact_mod_cast h0
  simp only [aNumerator, hrow]
  rw [add_comm]
  congr 1
  · refine Finset.prod_congr rfl fun b _ => ?_
    obtain ⟨z, hz⟩ := hint b
    rw [hz, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast, neg_neg]
    by_cases hb : b = k
    · rw [hb] at hz ⊢
      rw [hzero z hz, Int.toNat_zero, pow_zero, pow_zero]
    · rw [h b hb]
  · refine Finset.prod_congr rfl fun b _ => ?_
    obtain ⟨z, hz⟩ := hint b
    rw [hz, ← Int.cast_neg, Int.floor_intCast, Int.floor_intCast]
    by_cases hb : b = k
    · rw [hb] at hz ⊢
      rw [hzero z hz, neg_zero, Int.toNat_zero, pow_zero, pow_zero]
    · rw [h b hb]

open scoped Classical in
def aSeedMutation (k : I) : Equiv.Perm (Matrix I I ℚ × (I → K)) :=
  Function.Involutive.toPerm (fun p => (matrixMutation k p.1,
    if (∀ b, ∃ z : ℤ, p.1 k b = z) ∧ p.1 k k = 0 ∧ p.2 k ≠ 0 ∧ aNumerator K k p ≠ 0 then
      aMutation K k p else p.2))
    fun p => by
    obtain ⟨ε, x⟩ := p
    have hrow : ∀ b, matrixMutation k ε k b = -ε k b := fun b => by
      change (if k = k ∨ b = k then -ε k b else _) = -ε k b
      rw [if_pos (Or.inl rfl)]
    have hint : (∀ b, ∃ z : ℤ, matrixMutation k ε k b = z) ↔ ∀ b, ∃ z : ℤ, ε k b = z := by
      refine forall_congr' fun b => ?_
      rw [hrow]
      exact ⟨fun ⟨z, hz⟩ => ⟨-z, by push_cast; linarith⟩,
        fun ⟨z, hz⟩ => ⟨-z, by rw [hz]; push_cast; ring⟩⟩
    have hdiag : matrixMutation k ε k k = 0 ↔ ε k k = 0 := by rw [hrow, neg_eq_zero]
    have hmm : matrixMutation k (matrixMutation k ε) = ε :=
      Function.Involutive.toPerm_involutive _ ε
    by_cases hg : (∀ b, ∃ z : ℤ, ε k b = z) ∧ ε k k = 0 ∧ x k ≠ 0 ∧ aNumerator K k (ε, x) ≠ 0
    · have hN := aNumerator_matrixMutation K hg.1 hg.2.1 x (aMutation K k (ε, x))
        fun b hb => aMutation_of_ne K hb _
      have hxk : aMutation K k (ε, x) k = aNumerator K k (ε, x) / x k := aMutation_self K k _
      have hg' : (∀ b, ∃ z : ℤ, matrixMutation k ε k b = z) ∧ matrixMutation k ε k k = 0 ∧
          aMutation K k (ε, x) k ≠ 0 ∧
          aNumerator K k (matrixMutation k ε, aMutation K k (ε, x)) ≠ 0 :=
        ⟨hint.2 hg.1, hdiag.2 hg.2.1, by rw [hxk]; exact div_ne_zero hg.2.2.2 hg.2.2.1,
          by rw [hN]; exact hg.2.2.2⟩
      simp only [if_pos hg, if_pos hg', hmm]
      refine Prod.ext rfl (funext fun b => ?_)
      change aMutation K k (matrixMutation k ε, aMutation K k (ε, x)) b = x b
      by_cases hb : b = k
      · rw [hb, aMutation_self, hN]
        change aNumerator K k (ε, x) / aMutation K k (ε, x) k = x k
        rw [hxk]
        field_simp [hg.2.2.1, hg.2.2.2]
      · rw [aMutation_of_ne K hb]
        change aMutation K k (ε, x) b = x b
        rw [aMutation_of_ne K hb]
    · have hg' : ¬ ((∀ b, ∃ z : ℤ, matrixMutation k ε k b = z) ∧ matrixMutation k ε k k = 0 ∧
          x k ≠ 0 ∧ aNumerator K k (matrixMutation k ε, x) ≠ 0) := fun h => by
        refine hg ⟨hint.1 h.1, hdiag.1 h.2.1, h.2.2.1, ?_⟩
        rw [← aNumerator_matrixMutation K (hint.1 h.1) (hdiag.1 h.2.1) x x fun _ _ => rfl]
        exact h.2.2.2
      simp only [if_neg hg, if_neg hg', hmm]

def aSeedAction : s.Simplex →* Equiv.Perm (Matrix I I ℚ × (I → K)) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift ⟨fun k => aSeedMutation K (k : I), fun k l => by
    by_cases h : k = l
    · subst h
      refine Equiv.ext fun p => ?_
      simp only [mutationCoxeterMatrix, Matrix.of_apply, if_true, pow_one, Equiv.Perm.mul_apply,
        Equiv.Perm.one_apply]
      exact Function.Involutive.toPerm_involutive _ p
    · simp [mutationCoxeterMatrix, h]⟩

theorem aSeedAction_simple (k : {k // k ∉ s.frozen}) :
    s.aSeedAction K (s.mutationCoxeterMatrix.simple k) = aSeedMutation K (k : I) :=
  s.mutationCoxeterMatrix.toCoxeterSystem.lift_apply_simple _ k

theorem aSeedAction_fst (u : s.Simplex) (p : Matrix I I ℚ × (I → K)) :
    (s.aSeedAction K u p).1 = s.mutationAction u p.1 := by
  refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_left
    (p := fun u => (s.aSeedAction K u p).1 = s.mutationAction u p.1) u
    (by simp only [map_one, Equiv.Perm.one_apply]) fun u k ih => ?_
  simp only [map_mul, Equiv.Perm.mul_apply, CoxeterMatrix.toCoxeterSystem_simple,
    aSeedAction_simple, mutationAction_simple_eq]
  rw [← ih]
  rfl

open scoped Classical in
theorem aSeedAction_snd_of_mem (j : I) {h : s.Simplex} (hh : h ∈ s.vertexStabilizer j)
    (p : Matrix I I ℚ × (I → K)) : (s.aSeedAction K h p).2 j = p.2 j := by
  induction hh using Subgroup.closure_induction generalizing p with
  | mem x hx =>
    obtain ⟨k, hk, rfl⟩ := hx
    rw [aSeedAction_simple]
    change (if _ then aMutation K (k : I) _ else _) j = _
    split_ifs
    · exact aMutation_of_ne K (Ne.symm hk) _
    · rfl
  | one => rfl
  | mul x y _ _ hx hy =>
    rw [map_mul, Equiv.Perm.mul_apply, hx, hy]
  | inv x _ hx =>
    have e := hx ((s.aSeedAction K x⁻¹) p)
    rw [← Equiv.Perm.mul_apply, ← map_mul, mul_inv_cancel, map_one, Equiv.Perm.one_apply] at e
    exact e.symm

def aAssignmentOf (a₀ : I → K) : s.Vertex → K := fun v =>
  Quotient.liftOn' v.2 (fun w => (s.aSeedAction K w⁻¹ (s.ε, a₀)).2 v.1) fun u w h => by
    have h' : u⁻¹ * w ∈ s.vertexStabilizer v.1 := QuotientGroup.leftRel_apply.1 h
    change (s.aSeedAction K u⁻¹ (s.ε, a₀)).2 v.1 = (s.aSeedAction K w⁻¹ (s.ε, a₀)).2 v.1
    rw [show w⁻¹ = (u⁻¹ * w)⁻¹ * u⁻¹ by
        rw [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel, mul_one],
      map_mul, Equiv.Perm.mul_apply, s.aSeedAction_snd_of_mem K v.1 (Subgroup.inv_mem _ h')]

theorem aAssignmentOf_vertex (a₀ : I → K) (w : s.Simplex) (j : I) :
    s.aAssignmentOf K a₀ (s.vertex w j) = (s.aSeedAction K w⁻¹ (s.ε, a₀)).2 j :=
  rfl

open scoped Classical in
theorem isAAssignment_aAssignmentOf (P : Set K) (hP0 : (0 : K) ∉ P) (hP1 : (1 : K) ∈ P)
    (hPmul : ∀ x ∈ P, ∀ y ∈ P, x * y ∈ P) (hPinv : ∀ x ∈ P, x⁻¹ ∈ P)
    (hPadd : ∀ x ∈ P, ∀ y ∈ P, x + y ∈ P) {a₀ : I → K} (ha₀ : ∀ j, a₀ j ∈ P) :
    s.IsAAssignment (s.aAssignmentOf K a₀) ∧ (∀ j, s.aAssignmentOf K a₀ (s.vertex 1 j) = a₀ j) ∧
      ∀ v, s.aAssignmentOf K a₀ v ∈ P := by
  have hnat : ∀ y ∈ P, ∀ m : ℕ, y ^ m ∈ P := fun y hy m => by
    induction m with
    | zero => simpa using hP1
    | succ m ih => rw [pow_succ]; exact hPmul _ ih _ hy
  have hprod : ∀ f : I → K, (∀ b, f b ∈ P) → ∀ e : I → ℕ, ∏ b, f b ^ e b ∈ P := fun f hf e =>
    Finset.prod_induction _ (· ∈ P) (fun x y hx hy => hPmul x hx y hy) hP1
      fun b _ => hnat _ (hf b) _
  have hne : ∀ y ∈ P, y ≠ 0 := fun y hy h => hP0 (h ▸ hy)
  have hpair : ∀ w, s.aSeedAction K w⁻¹ (s.ε, a₀) =
      (s.exchangeMatrixAt w, fun j => s.aAssignmentOf K a₀ (s.vertex w j)) :=
    fun w => Prod.ext (s.aSeedAction_fst K w⁻¹ (s.ε, a₀)) rfl
  have hmem : ∀ w j, s.aAssignmentOf K a₀ (s.vertex w j) ∈ P := by
    intro w
    refine s.mutationCoxeterMatrix.toCoxeterSystem.simple_induction_right
      (p := fun w => ∀ j, s.aAssignmentOf K a₀ (s.vertex w j) ∈ P) w
      (fun j => by
        rw [aAssignmentOf_vertex, inv_one, map_one, Equiv.Perm.one_apply]
        exact ha₀ j) fun w k ih j => ?_
    rw [CoxeterMatrix.toCoxeterSystem_simple, aAssignmentOf_vertex, mul_inv_rev,
      show (s.mutationCoxeterMatrix.simple k)⁻¹ = s.mutationCoxeterMatrix.simple k from
        s.mutationCoxeterMatrix.toCoxeterSystem.inv_simple k,
      map_mul, Equiv.Perm.mul_apply, aSeedAction_simple, hpair]
    change (if _ then aMutation K (k : I) _ else _) j ∈ P
    split_ifs
    · by_cases hj : j = k
      · subst hj
        rw [aMutation, Function.update_self, div_eq_mul_inv]
        exact hPmul _ (hPadd _ (hprod _ ih _) _ (hprod _ ih _)) _ (hPinv _ (ih _))
      · rw [aMutation, Function.update_of_ne hj]
        exact ih j
    · exact ih j
  have hmemv : ∀ v, s.aAssignmentOf K a₀ v ∈ P := fun v => by
    obtain ⟨w, hw⟩ := s.exists_vertex_eq v
    rw [← hw]
    exact hmem w v.1
  refine ⟨⟨fun v => hne _ (hmemv v), fun w k => ?_⟩, fun j => by
    rw [aAssignmentOf_vertex, inv_one, map_one, Equiv.Perm.one_apply], hmemv⟩
  have hgood : (∀ b, ∃ z : ℤ, s.exchangeMatrixAt w k b = z) ∧ s.exchangeMatrixAt w k k = 0 ∧
      s.aAssignmentOf K a₀ (s.vertex w k) ≠ 0 ∧
      aNumerator K (k : I) (s.exchangeMatrixAt w,
        fun j => s.aAssignmentOf K a₀ (s.vertex w j)) ≠ 0 :=
    ⟨fun b => s.exchangeMatrixAt_integral w k b fun h => k.2 h.1, s.exchangeMatrixAt_diag w k,
      hne _ (hmem w k), hne _ (hPadd _ (hprod _ (hmem w) _) _ (hprod _ (hmem w) _))⟩
  rw [aAssignmentOf_vertex, mul_inv_rev,
    show (s.mutationCoxeterMatrix.simple k)⁻¹ = s.mutationCoxeterMatrix.simple k from
      s.mutationCoxeterMatrix.toCoxeterSystem.inv_simple k,
    map_mul, Equiv.Perm.mul_apply, aSeedAction_simple, hpair]
  change (if _ then aMutation K (k : I) _ else _) k * _ = _
  rw [if_pos hgood, aMutation, Function.update_self, div_mul_cancel₀ _ hgood.2.2.1]
  rfl

end ACoordinates


theorem positiveCone_add (J : Type) :
    ∀ x ∈ positiveCone J, ∀ y ∈ positiveCone J, x + y ∈ positiveCone J := by
  classical
  have hinj := IsFractionRing.injective (MvPolynomial J ℤ) (FractionRing (MvPolynomial J ℤ))
  have hmap : ∀ q : MvPolynomial J ℤ, q ≠ 0 →
      algebraMap _ (FractionRing (MvPolynomial J ℤ)) q ≠ 0 := fun q hq =>
    (map_ne_zero_iff _ hinj).2 hq
  have hmul : ∀ p q : MvPolynomial J ℤ, (∀ m, 0 ≤ p.coeff m) → (∀ m, 0 ≤ q.coeff m) →
      ∀ m, 0 ≤ (p * q).coeff m := fun p q hp hq m => by
    rw [MvPolynomial.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (hp _) (hq _)
  rintro _ ⟨p, q, hp, hq, hp', hq', rfl⟩ _ ⟨p₁, q₁, hp₁, hq₁, hp₁', hq₁', rfl⟩
  refine ⟨p * q₁ + p₁ * q, q * q₁, fun h => mul_ne_zero hp hq₁ ?_, mul_ne_zero hq hq₁,
    fun m => ?_, hmul _ _ hq' hq₁', ?_⟩
  · ext m
    have h1 := congrArg (MvPolynomial.coeff m) h
    rw [MvPolynomial.coeff_add, MvPolynomial.coeff_zero] at h1
    have := hmul _ _ hp' hq₁' m
    have := hmul _ _ hp₁' hq' m
    rw [MvPolynomial.coeff_zero]
    linarith
  · rw [MvPolynomial.coeff_add]
    exact add_nonneg (hmul _ _ hp' hq₁' m) (hmul _ _ hp₁' hq' m)
  · rw [map_add, map_mul, map_mul, map_mul, div_add_div _ _ (hmap q hq) (hmap q₁ hq₁)]
    ring

def genericAAssignment : s.Vertex → FractionRing (MvPolynomial I ℤ) :=
  s.aAssignmentOf _ fun j => algebraMap _ _ (MvPolynomial.X (R := ℤ) j)

theorem genericAAssignment_spec :
    (s.IsAAssignment s.genericAAssignment ∧
      ∀ j, s.genericAAssignment (s.vertex 1 j) = algebraMap _ _ (MvPolynomial.X (R := ℤ) j)) ∧
    ∀ v, s.genericAAssignment v ∈ positiveCone I := by
  obtain ⟨h0, h1, hmul, hinv, -, hX⟩ := positiveCone_props I
  obtain ⟨hA, hinit, hmem⟩ :=
    s.isAAssignment_aAssignmentOf _ (positiveCone I) h0 h1 hmul hinv (positiveCone_add I) hX
  exact ⟨⟨hA, hinit⟩, hmem⟩

theorem mem_coordinateStabilizerA_iff (γ : Equiv.Perm s.Vertex) :
    γ ∈ s.coordinateStabilizerA ↔
      γ ∈ s.exchangeStabilizer ∧ ∀ v, s.genericAAssignment (γ v) = s.genericAAssignment v :=
  s.mem_coordinateStabilizerA_iff_of_generic s.genericAAssignment_spec.1 γ

end ClusterEnsemble.Seed
