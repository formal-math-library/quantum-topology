import Canon.Other.Proofs.Lemmas.QuantumGroup.CoordinateSL2.Positivity
import Canon.Other.Proofs.Lemmas.Skein.Bigon.Chords
import Mathlib.Data.List.OfFn

/-!
# The canonical basis of the bigon algebra

Parallel arcs are the product of their arcs, the uppermost first. Hence the standard isomorphism
carries `B_can` onto Kashiwara's basis, and `B_can` inherits the positivity of that basis.
-/

noncomputable section

open scoped TensorProduct

namespace Canon.Skein.BigonSkeinAlgebra

open CoordinateSL2 (Entry gen)

variable {R : Type*} [CommRing R] {u : Rˣ}

lemma parallelArcs_zero (η μ : Fin 0 → ℤˣ) : parallelArcs u η μ = 1 := by
  have e : Bigon.parallelTangle η μ = StatedTangle.empty bigon.punctured := by
    unfold Bigon.parallelTangle Bigon.horizontalArcs StatedTangle.empty Tangle.empty
    congr 1
    · congr 1
      funext i; exact i.elim0
    · funext p; exact p.1.elim0
  rw [parallelArcs, tangleClass, e]
  exact map_one (Ideal.Quotient.mk _)

lemma mk_eq_of_isIsotopic {α β : StatedTangle bigon.punctured} (h : α.IsIsotopic β) :
    StatedSkeinAlgebra.mk bigon.puncturedOrientation u α =
      StatedSkeinAlgebra.mk bigon.puncturedOrientation u β :=
  congrArg (fun x => Ideal.Quotient.mk _ (MonoidAlgebra.single x 1)) (Quotient.sound h)

/-- The uppermost of parallel arcs splits off as a left factor. -/
lemma parallelArcs_snoc {n : ℕ} (η μ : Fin n → ℤˣ) (ε δ : ℤˣ) :
    parallelArcs u (Fin.snoc η ε) (Fin.snoc μ δ) = arc u ε δ * parallelArcs u η μ := by
  simp only [arc, parallelArcs, tangleClass, StatedSkeinAlgebra.mk_mul_mk]
  exact (mk_eq_of_isIsotopic (Bigon.isIsotopic_stack_parallelTangle η μ ε δ)).symm

/-- Two parallel horizontal arcs are the product of the upper one and the lower one. -/
lemma parallelArcs_two (ν ν' μ μ' : ℤˣ) :
    parallelArcs u ![ν, ν'] ![μ, μ'] = arc u ν' μ' * arc u ν μ := by
  rw [show arc u ν μ = parallelArcs u ![ν] ![μ] by
      simp only [arc, show ∀ x : ℤˣ, ![x] = fun _ : Fin 1 => x from fun x => by
        funext i; fin_cases i; rfl],
    ← parallelArcs_snoc]
  congr 1 <;> funext i <;> fin_cases i <;> rfl

/-- The product of the arcs of a list, the first uppermost. -/
def arcWord (L : List (ℤˣ × ℤˣ)) : BigonSkeinAlgebra u := (L.map fun p => arc u p.1 p.2).prod

lemma parallelArcs_eq_arcWord : ∀ {n : ℕ} (η μ : Fin n → ℤˣ),
    parallelArcs u η μ = arcWord (List.ofFn fun i => (η i, μ i)).reverse
  | 0, η, μ => by simp [arcWord, parallelArcs_zero]
  | n + 1, η, μ => by
    rw [← Fin.snoc_init_self η, ← Fin.snoc_init_self μ, parallelArcs_snoc,
      parallelArcs_eq_arcWord, List.ofFn_succ']
    simp [arcWord, Fin.init]

/-- The sum `g_{ν+} ⊗ g_{+μ} + g_{ν-} ⊗ g_{-μ}`: an entry of the product of two matrices whose
entries are indexed by signs, in the tensor square. -/
def splitEntry {A : Type*} [Ring A] [Algebra R A] (g : ℤˣ → ℤˣ → A) (ν μ : ℤˣ) : A ⊗[R] A :=
  g ν 1 ⊗ₜ[R] g 1 μ + g ν (-1) ⊗ₜ[R] g (-1) μ

/-- An entry of the product of two matrices is the sum over the middle sign. -/
lemma splitEntry_eq_sum {A : Type*} [Ring A] [Algebra R A] (g : ℤˣ → ℤˣ → A) (ν μ : ℤˣ) :
    splitEntry (R := R) g ν μ = ∑ x : ℤˣ, g ν x ⊗ₜ[R] g x μ := by
  rw [show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  rfl

/-- An algebra homomorphism with the values (40) on the arcs takes parallel arcs to the sum over
the signs on the middle of their left parts tensor their right parts. -/
lemma map_parallelArcs_of_arc
    {Δ : BigonSkeinAlgebra u →ₐ[R] BigonSkeinAlgebra u ⊗[R] BigonSkeinAlgebra u}
    (h : ∀ ν μ, Δ (arc u ν μ) = splitEntry (arc u) ν μ) : ∀ (n : ℕ) (η μ : Fin n → ℤˣ),
    Δ (parallelArcs u η μ) = ∑ ν : Fin n → ℤˣ, parallelArcs u η ν ⊗ₜ[R] parallelArcs u ν μ := by
  intro n
  induction n with
  | zero =>
    intro η μ
    simp [parallelArcs_zero, Algebra.TensorProduct.one_def]
  | succ n ih =>
    intro η μ
    rw [← Fin.snoc_init_self η, ← Fin.snoc_init_self μ, parallelArcs_snoc, map_mul, h,
      splitEntry_eq_sum, ih, Finset.sum_mul_sum, ← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.snocEquiv fun _ => ℤˣ) _ _ fun p => ?_
    rw [Algebra.TensorProduct.tmul_mul_tmul]
    show _ = parallelArcs u (Fin.snoc (Fin.init η) (η (Fin.last n))) (Fin.snoc p.2 p.1) ⊗ₜ[R]
      parallelArcs u (Fin.snoc p.2 p.1) (Fin.snoc (Fin.init μ) (μ (Fin.last n)))
    simp only [parallelArcs_snoc]

/-- The order of the arcs of `B_can`, from the top. -/
def IsSortedPair (p q : ℤˣ × ℤˣ) : Prop := p.1 ≤ q.1 ∧ q.2 ≤ p.2

lemma canonicalBasis_eq_arcWord :
    canonicalBasis u = {x | ∃ L : List (ℤˣ × ℤˣ), L.Pairwise IsSortedPair ∧ x = arcWord L} := by
  refine Set.ext fun x => ⟨?_, ?_⟩
  · rintro ⟨n, η, μ, hη, hμ, rfl⟩
    exact ⟨_, List.pairwise_reverse.2 (List.pairwise_ofFn.2 fun i j h => ⟨hη h.le, hμ h.le⟩),
      parallelArcs_eq_arcWord η μ⟩
  · rintro ⟨L, hL, rfl⟩
    obtain ⟨M, rfl⟩ := List.reverse_surjective L
    rw [List.pairwise_reverse] at hL
    have h : ∀ i j : Fin M.length, i < j → M[j].1 ≤ M[i].1 ∧ M[i].2 ≤ M[j].2 := fun i j hij =>
      List.pairwise_iff_getElem.1 hL i j i.2 j.2 hij
    refine ⟨M.length, fun i => M[i].1, fun i => M[i].2, ?_, ?_, ?_⟩
    · exact antitone_iff_forall_lt.2 fun i j hij => (h i j hij).1
    · exact monotone_iff_forall_lt.2 fun i j hij => (h i j hij).2
    · rw [parallelArcs_eq_arcWord]
      exact congrArg (fun M => arcWord (List.reverse M)) (List.ofFn_getElem (xs := M)).symm

lemma sorted_blocks : ∀ {L : List (ℤˣ × ℤˣ)}, L.Pairwise IsSortedPair →
    ∃ l m n : ℕ, ∃ x : ℤˣ, L = List.replicate l (-1, 1) ++ List.replicate m (x, x) ++
      List.replicate n (1, -1)
  | [], _ => ⟨0, 0, 0, 1, rfl⟩
  | p :: L, h => by
    rw [List.pairwise_cons] at h
    obtain ⟨hp, hL⟩ := h
    obtain ⟨l, m, n, x, rfl⟩ := sorted_blocks hL
    simp only [List.mem_append, List.mem_replicate] at hp
    have e1 : (1 : ℤˣ) ≤ -1 ↔ False := by decide
    rcases p with ⟨ε, δ⟩
    rcases Int.units_eq_one_or ε with rfl | rfl <;> rcases Int.units_eq_one_or δ with rfl | rfl
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      swap
      · have := (hp (-1, 1) (.inl (.inl ⟨hl.ne', rfl⟩))).1; simp [e1] at this
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, 1, n, 1, by simp⟩
      · rcases Int.units_eq_one_or x with rfl | rfl
        · exact ⟨0, m + 1, n, 1, by simp [List.replicate_succ]⟩
        · have := (hp (-1, -1) (.inl (.inr ⟨hm.ne', rfl⟩))).1; simp [e1] at this
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      swap
      · have := (hp (-1, 1) (.inl (.inl ⟨hl.ne', rfl⟩))).1; simp [e1] at this
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, 0, n + 1, 1, by simp [List.replicate_succ]⟩
      · have := hp (x, x) (.inl (.inr ⟨hm.ne', rfl⟩))
        rcases Int.units_eq_one_or x with rfl | rfl
        · have := this.2; simp [e1] at this
        · have := this.1; simp [e1] at this
    · exact ⟨l + 1, m, n, x, by simp [List.replicate_succ]⟩
    · rcases Nat.eq_zero_or_pos l with rfl | hl
      swap
      · have := (hp (-1, 1) (.inl (.inl ⟨hl.ne', rfl⟩))).2; simp [e1] at this
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · exact ⟨0, 1, n, -1, by simp⟩
      · rcases Int.units_eq_one_or x with rfl | rfl
        · have := (hp (1, 1) (.inl (.inr ⟨hm.ne', rfl⟩))).2; simp [e1] at this
        · exact ⟨0, m + 1, n, -1, by simp [List.replicate_succ]⟩

variable {φ : BigonSkeinAlgebra u ≃ₐ[R] CoordinateSL2 (u ^ 4)}
  {f : BigonSkeinAlgebra u →ₐ[R] CoordinateSL2 (u ^ 4)}

lemma map_arcWord_blocks (hf : ∀ ν μ, f (arc u ν μ) = standardEntry (u ^ 4) ν μ) (l m n : ℕ)
    (x : ℤˣ) :
    f (arcWord (List.replicate l (-1, 1) ++ List.replicate m (x, x) ++
      List.replicate n (1, -1))) =
      gen .c ^ l * (if x = 1 then gen .a else gen .d) ^ m * gen .b ^ n := by
  simp only [arcWord, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate,
    map_mul, map_pow, hf _ _]
  rcases Int.units_eq_one_or x with rfl | rfl <;> simp [standardEntry]

/-- A homomorphism with the standard values on the arcs carries `B_can` onto Kashiwara's basis. -/
theorem image_canonicalBasis_of_standard (hf : ∀ ν μ, f (arc u ν μ) = standardEntry (u ^ 4) ν μ) :
    f '' canonicalBasis u = CoordinateSL2.canonicalBasis (u ^ 4) := by
  rw [canonicalBasis_eq_arcWord]
  refine Set.ext fun z => ⟨?_, ?_⟩
  · rintro ⟨_, ⟨L, hL, rfl⟩, rfl⟩
    obtain ⟨l, m, n, x, rfl⟩ := sorted_blocks hL
    rw [map_arcWord_blocks hf]
    split_ifs
    exacts [CoordinateSL2.monomial_a_mem _ _ _, CoordinateSL2.monomial_d_mem _ _ _]
  · have key : ∀ l m n x, (List.replicate l ((-1 : ℤˣ), (1 : ℤˣ)) ++ List.replicate m (x, x) ++
        List.replicate n (1, -1)).Pairwise IsSortedPair := fun l m n x => by
      simp only [List.pairwise_append, List.pairwise_replicate, List.mem_append,
        List.mem_replicate]
      have e : (-1 : ℤˣ) ≤ 1 := by decide
      rcases Int.units_eq_one_or x with rfl | rfl <;>
        simp +contextual [IsSortedPair, or_imp, e]
    rintro (⟨l, m, n, rfl⟩ | ⟨l, m, n, -, rfl⟩)
    · exact ⟨_, ⟨_, key l m n 1, rfl⟩, by rw [map_arcWord_blocks hf, if_pos rfl]⟩
    · exact ⟨_, ⟨_, key l m n (-1), rfl⟩, by rw [map_arcWord_blocks hf, if_neg (by decide)]⟩

/-- The standard isomorphism carries `B_can` onto Kashiwara's basis. -/
theorem image_canonicalBasis (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ) :
    φ '' canonicalBasis u = CoordinateSL2.canonicalBasis (u ^ 4) :=
  image_canonicalBasis_of_standard (f := φ.toAlgHom) hφ

/-- Products of members of `B_can` are combinations of members with coefficients in `ℕ[q, q⁻¹]`,
`q = u²`. -/
theorem mul_mem_positiveSpan_canonicalBasis (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ)
    {x y : BigonSkeinAlgebra u}
    (hx : x ∈ positiveSpan (u ^ 2) (canonicalBasis u))
    (hy : y ∈ positiveSpan (u ^ 2) (canonicalBasis u)) :
    x * y ∈ positiveSpan (u ^ 2) (canonicalBasis u) := by
  have himg := image_canonicalBasis hφ
  have hback : ∀ z ∈ positiveSpan (u ^ 4) (CoordinateSL2.canonicalBasis (u ^ 4)),
      φ.symm z ∈ positiveSpan (u ^ 2) (canonicalBasis u) := fun z hz => by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨k, _, hb, rfl⟩ := hz
      rw [← himg] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      rw [map_smul, AlgEquiv.symm_apply_apply, show u ^ 4 = (u ^ 2) ^ (2 : ℤ) by
        rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast, ← pow_mul], ← zpow_mul]
      exact smul_mem_positiveSpan_of_mem _ hb
    | zero => simp
    | add a b _ _ ha hb => rw [map_add]; exact add_mem ha hb
  have hbasis : ∀ b ∈ canonicalBasis u, ∀ c ∈ canonicalBasis u,
      b * c ∈ positiveSpan (u ^ 2) (canonicalBasis u) := fun b hb c hc => by
    have h := hback _ (CoordinateSL2.mul_mem_positiveSpan
      (mem_positiveSpan_of_mem (himg ▸ Set.mem_image_of_mem φ hb))
      (mem_positiveSpan_of_mem (himg ▸ Set.mem_image_of_mem φ hc)))
    rwa [map_mul, AlgEquiv.symm_apply_apply, AlgEquiv.symm_apply_apply] at h
  induction hx using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨k, b, hb, rfl⟩ := hx
    rw [smul_mul_assoc]
    refine zpow_smul_mem_positiveSpan k ?_
    induction hy using AddSubmonoid.closure_induction with
    | mem y hy =>
      obtain ⟨j, c, hc, rfl⟩ := hy
      rw [mul_smul_comm]
      exact zpow_smul_mem_positiveSpan j (hbasis b hb c hc)
    | zero => simp
    | add a c _ _ ha hc => rw [mul_add]; exact add_mem ha hc
  | zero => simp
  | add a b _ _ ha hb => rw [add_mul]; exact add_mem ha hb

/-- A homomorphism with the values (40) on the arcs sends a member of `B_can` to a positive
combination of tensors of members. -/
theorem coproduct_mem_positiveSpan (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ)
    {Δ : BigonSkeinAlgebra u →ₐ[R] BigonSkeinAlgebra u ⊗[R] BigonSkeinAlgebra u}
    (hΔ : ∀ ν μ, Δ (arc u ν μ) = splitEntry (arc u) ν μ) {x : BigonSkeinAlgebra u}
    (hx : x ∈ canonicalBasis u) :
    Δ x ∈ AddSubmonoid.closure {z | ∃ k : ℤ, ∃ b ∈ canonicalBasis u, ∃ c ∈ canonicalBasis u,
      z = (((u ^ 2) ^ k : Rˣ) : R) • b ⊗ₜ[R] c} := by
  set P := AddSubmonoid.closure {z | ∃ k : ℤ, ∃ b ∈ canonicalBasis u, ∃ c ∈ canonicalBasis u,
    z = (((u ^ 2) ^ k : Rˣ) : R) • b ⊗ₜ[R] c}
  have htmul : ∀ {a b : BigonSkeinAlgebra u}, a ∈ positiveSpan (u ^ 2) (canonicalBasis u) →
      b ∈ positiveSpan (u ^ 2) (canonicalBasis u) → a ⊗ₜ[R] b ∈ P := fun {a b} ha hb => by
    induction ha using AddSubmonoid.closure_induction with
    | mem a ha =>
      obtain ⟨k, a, ha, rfl⟩ := ha
      induction hb using AddSubmonoid.closure_induction with
      | mem b hb =>
        obtain ⟨j, b, hb, rfl⟩ := hb
        refine AddSubmonoid.subset_closure ⟨k + j, a, ha, b, hb, ?_⟩
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul, ← Units.val_mul,
          ← zpow_add]
      | zero => simp
      | add c d _ _ hc hd => rw [TensorProduct.tmul_add]; exact add_mem hc hd
    | zero => simp
    | add c d _ _ hc hd => rw [TensorProduct.add_tmul]; exact add_mem hc hd
  have hone : (1 : BigonSkeinAlgebra u) ∈ canonicalBasis u := by
    rw [canonicalBasis_eq_arcWord]; exact ⟨[], List.Pairwise.nil, rfl⟩
  have harc : ∀ ν μ : ℤˣ, arc u ν μ ∈ canonicalBasis u := fun ν μ => by
    rw [canonicalBasis_eq_arcWord]
    exact ⟨[(ν, μ)], List.pairwise_singleton _ _, by simp [arcWord]⟩
  have hscale : ∀ (k : ℤ) z, z ∈ P → (((u ^ 2) ^ k : Rˣ) : R) • z ∈ P := fun k z hz => by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨j, a, ha, b, hb, rfl⟩ := hz
      exact AddSubmonoid.subset_closure ⟨k + j, a, ha, b, hb, by
        rw [smul_smul, ← Units.val_mul, ← zpow_add]⟩
    | zero => simp
    | add a b _ _ ha hb => rw [smul_add]; exact add_mem ha hb
  have hmul : ∀ {z w}, z ∈ P → w ∈ P → z * w ∈ P := fun {z w} hz hw => by
    induction hz using AddSubmonoid.closure_induction with
    | mem z hz =>
      obtain ⟨k, a, ha, b, hb, rfl⟩ := hz
      rw [smul_mul_assoc]
      refine hscale k _ ?_
      induction hw using AddSubmonoid.closure_induction with
      | mem w hw =>
        obtain ⟨j, c, hc, d, hd, rfl⟩ := hw
        rw [mul_smul_comm, Algebra.TensorProduct.tmul_mul_tmul]
        exact hscale j _ (htmul
          (mul_mem_positiveSpan_canonicalBasis hφ (mem_positiveSpan_of_mem ha)
            (mem_positiveSpan_of_mem hc))
          (mul_mem_positiveSpan_canonicalBasis hφ (mem_positiveSpan_of_mem hb)
            (mem_positiveSpan_of_mem hd)))
      | zero => simp
      | add c d _ _ hc hd => rw [mul_add]; exact add_mem hc hd
    | zero => simp
    | add c d _ _ hc hd => rw [add_mul]; exact add_mem hc hd
  rw [canonicalBasis_eq_arcWord] at hx
  obtain ⟨L, -, rfl⟩ := hx
  rw [arcWord, map_list_prod, List.map_map]
  induction L with
  | nil =>
    rw [List.map_nil, List.prod_nil, Algebra.TensorProduct.one_def]
    exact htmul (mem_positiveSpan_of_mem hone) (mem_positiveSpan_of_mem hone)
  | cons p L ih =>
    rw [List.map_cons, List.prod_cons]
    refine hmul ?_ ih
    rw [Function.comp_apply, hΔ, splitEntry]
    exact add_mem (htmul (mem_positiveSpan_of_mem (harc _ _)) (mem_positiveSpan_of_mem (harc _ _)))
      (htmul (mem_positiveSpan_of_mem (harc _ _)) (mem_positiveSpan_of_mem (harc _ _)))

/-- Under an isomorphism with the standard values exactly one homomorphism has the values (40)
on the arcs. -/
theorem existsUnique_splitEntry {φ : BigonSkeinAlgebra u ≃ₐ[R] CoordinateSL2 (u ^ 4)}
    (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ) :
    ∃! Δ : BigonSkeinAlgebra u →ₐ[R] BigonSkeinAlgebra u ⊗[R] BigonSkeinAlgebra u,
      ∀ ν μ, Δ (arc u ν μ) = splitEntry (arc u) ν μ := by
  have hs : ∀ ν μ, φ.symm (standardEntry (u ^ 4) ν μ) = arc u ν μ := fun ν μ => by
    rw [← hφ ν μ]; exact φ.symm_apply_apply _
  have harc : ∀ x : Entry, ∃ ν μ, φ.symm (gen x) = arc u ν μ := fun x => by
    obtain rfl | rfl | rfl | rfl := x.eq_or
    exacts [⟨1, 1, by simpa [standardEntry] using hs 1 1⟩,
        ⟨1, -1, by simpa [standardEntry] using hs 1 (-1)⟩,
      ⟨-1, 1, by simpa [standardEntry] using hs (-1) 1⟩,
        ⟨-1, -1, by simpa [standardEntry] using hs (-1) (-1)⟩]
  set P := (Algebra.TensorProduct.map φ.symm.toAlgHom φ.symm.toAlgHom).comp
    (CoordinateSL2.comul.comp φ.toAlgHom) with hP
  have hP' : ∀ ν μ, P (arc u ν μ) = splitEntry (arc u) ν μ := fun ν μ => by
    simp only [hP, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hφ ν μ]
    rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl <;>
      simp [splitEntry, standardEntry, CoordinateSL2.comul, CoordinateSL2.values, ← hs]
  refine ⟨P, hP', fun Δ hΔ => ?_⟩
  have e : Δ.comp φ.symm.toAlgHom = P.comp φ.symm.toAlgHom := CoordinateSL2.algHom_ext fun x => by
    obtain ⟨ν, μ, h⟩ := harc x
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, h, hΔ ν μ, hP' ν μ]
  ext x
  simpa using DFunLike.congr_fun e (φ x)

/-- An isomorphism with the standard values carries the homomorphism with the values (40) on the
arcs to the comultiplication. -/
theorem map_coproduct {φ : BigonSkeinAlgebra u ≃ₐ[R] CoordinateSL2 (u ^ 4)}
    (hφ : ∀ ν μ, φ (arc u ν μ) = standardEntry (u ^ 4) ν μ)
    {Δ : BigonSkeinAlgebra u →ₐ[R] BigonSkeinAlgebra u ⊗[R] BigonSkeinAlgebra u}
    (hΔ : ∀ ν μ, Δ (arc u ν μ) = splitEntry (arc u) ν μ) (x : BigonSkeinAlgebra u) :
    Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom (Δ x) = CoordinateSL2.comul (φ x) := by
  have hs : ∀ ν μ, φ.symm (standardEntry (u ^ 4) ν μ) = arc u ν μ := fun ν μ => by
    rw [← hφ ν μ]; exact φ.symm_apply_apply _
  have key : ((Algebra.TensorProduct.map φ.toAlgHom φ.toAlgHom).comp Δ).comp φ.symm.toAlgHom =
      CoordinateSL2.comul := CoordinateSL2.algHom_ext fun e => by
    obtain ⟨ν, μ, he⟩ : ∃ ν μ, standardEntry (u ^ 4) ν μ = gen e := by
      obtain rfl | rfl | rfl | rfl := e.eq_or
      exacts [⟨1, 1, by simp [standardEntry]⟩, ⟨1, -1, by simp [standardEntry]⟩,
        ⟨-1, 1, by simp [standardEntry]⟩, ⟨-1, -1, by simp [standardEntry]⟩]
    rw [← he]
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, hs ν μ, hΔ ν μ]
    rcases Int.units_eq_one_or ν with rfl | rfl <;> rcases Int.units_eq_one_or μ with rfl | rfl <;>
      simp [splitEntry, standardEntry, CoordinateSL2.comul, CoordinateSL2.values, hφ _ _]
  simpa using DFunLike.congr_fun key (φ x)

end Canon.Skein.BigonSkeinAlgebra

end
