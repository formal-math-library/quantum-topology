import Canon.Other.Proofs.Lemmas.QuantumGroup.QuantumSeed.Adjacent

/-!
# Gradings of the tori of two adjacent seeds

A monomial of the mutation at `i` with non-negative `i`-th exponent is homogeneous in the old torus
for every grading that kills the column `i` of the exchange matrix. It follows that the
intersection of the two tori is graded.

## See more

* [A. Berenstein, A. Zelevinsky, *Quantum cluster algebras*][berenstein-zelevinsky-quantum-cluster]
-/

namespace Canon.QuantumSeed

open Set Submodule

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {ex : Finset ι}
  {k : Type*} [CommRing k] {v : kˣ} {F : Type*} [DivisionRing F] [Algebra k F]
  (S : QuantumSeed v F ex)

/-- A monomial lies in the based quantum torus of its seed. -/
lemma M_mem_laurentTorus (α : ι → ℤ) : S.M α ∈ S.laurentTorus :=
  subset_span (mem_range_self α)

variable {S} {s t u : Set (ι → ℤ)}

/-- A monomial lies in the span of every set containing its exponent. -/
lemma M_mem_span_image {α : ι → ℤ} (h : α ∈ s) : S.M α ∈ span k (S.M '' s) :=
  subset_span ⟨α, h, rfl⟩

/-- Spans of monomials are monotone in the set of exponents. -/
lemma span_image_mono (h : s ⊆ t) : span k (S.M '' s) ≤ span k (S.M '' t) :=
  span_mono (image_mono h)

/-- A product of spans of monomials lies in the span of the sums of exponents. -/
lemma mul_mem_span_image (h : ∀ α ∈ s, ∀ β ∈ t, α + β ∈ u) {x y : F}
    (hx : x ∈ span k (S.M '' s)) (hy : y ∈ span k (S.M '' t)) : x * y ∈ span k (S.M '' u) := by
  refine (Submodule.span_mul_span k _ _).trans_le (Submodule.span_le.2 ?_)
    (Submodule.mul_mem_mul hx hy)
  rintro _ ⟨_, ⟨α, hα, rfl⟩, _, ⟨β, hβ, rfl⟩, rfl⟩
  dsimp only
  rw [M_mul_M]
  exact Submodule.smul_mem _ _ (M_mem_span_image (h α hα β hβ))

/-- A span of monomials splits along any set of exponents. -/
lemma exists_add_of_mem_span (t : Set (ι → ℤ)) {x : F} (hx : x ∈ span k (S.M '' s)) :
    ∃ a ∈ span k (S.M '' (s ∩ t)), ∃ b ∈ span k (S.M '' (s \ t)), x = a + b := by
  rw [← inter_union_sdiff s t, image_union, span_union] at hx
  obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup.1 hx
  exact ⟨a, ha, b, hb, rfl⟩

/-- An element of the torus involves only finitely many values of a function on exponents. -/
lemma exists_finset_mem_span (f : (ι → ℤ) → ℤ) {x : F} (hx : x ∈ S.laurentTorus) :
    ∃ u : Finset ℤ, x ∈ span k (S.M '' {α : ι → ℤ | f α ∈ u}) := by
  classical
  change x ∈ Submodule.span k (Set.range S.M) at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨α, rfl⟩ := hx
    exact ⟨{f α}, M_mem_span_image (Finset.mem_singleton_self _)⟩
  | zero => exact ⟨∅, zero_mem _⟩
  | add x y _ _ hx hy =>
    obtain ⟨u, hu⟩ := hx
    obtain ⟨w, hw⟩ := hy
    refine ⟨u ∪ w, Submodule.add_mem _ ?_ ?_⟩
    · exact span_image_mono (fun α (h : f α ∈ u) => Finset.mem_union_left w h) hu
    · exact span_image_mono (fun α (h : f α ∈ w) => Finset.mem_union_right u h) hw
  | smul c x _ hx =>
    obtain ⟨u, hu⟩ := hx
    exact ⟨u, Submodule.smul_mem _ c hu⟩

/-! ### One mutation -/

variable (S) (i : ex)

/-- The new variable of the mutation at `i` is the exchange sum. -/
lemma mutate_M_single : (S.mutate i).M (Pi.single (i : ι) 1) = S.exchangeSum i :=
  S.mutatedFrame_single i

/-- The map of exponents of a mutation is additive. -/
lemma exchangeMap_add (γ δ : ι → ℤ) :
    S.exchangeMap i (γ + δ) = S.exchangeMap i γ + S.exchangeMap i δ := by
  rw [exchangeMap_def, exchangeMap_def, exchangeMap_def, Pi.add_apply, add_smul]
  abel

/-- A monomial without `i`-th exponent is unchanged by the mutation at `i`. -/
lemma mutate_M_of_eq_zero {α : ι → ℤ} (h : α i = 0) : (S.mutate i).M α = S.M α :=
  S.mutatedFrame_of_eq_zero i h

variable {f : (ι → ℤ) →+ ℤ}

/-- A power of the new variable is homogeneous in the old torus. -/
lemma exchangeSum_pow_mem_span (hf : f (fun j => S.B j i) = 0) (n : ℕ) :
    S.exchangeSum i ^ n ∈
      span k (S.M '' {β : ι → ℤ | β i = -(n : ℤ) ∧ f β = n * f (S.exchangeNeg i)}) := by
  induction n with
  | zero =>
    rw [pow_zero, ← S.M_zero]
    exact M_mem_span_image ⟨by simp, by simp⟩
  | succ n ih =>
    rw [pow_succ]
    refine mul_mem_span_image (t := {β : ι → ℤ | β i = -1 ∧ f β = f (S.exchangeNeg i)}) ?_ ih ?_
    · rintro α ⟨hα, hα'⟩ β ⟨hβ, hβ'⟩
      refine ⟨?_, ?_⟩
      · rw [Pi.add_apply, hα, hβ]; push_cast; ring
      · rw [map_add, hα', hβ']; push_cast; ring
    · have : f (S.exchangePos i) = f (S.exchangeNeg i) := by
        rw [← sub_eq_zero, ← map_sub, exchangePos_sub_exchangeNeg, hf]
      exact add_mem (M_mem_span_image ⟨exchangePos_apply_self .., this⟩)
        (M_mem_span_image ⟨exchangeNeg_apply_self .., rfl⟩)

/-- A monomial of the mutation with non-negative `i`-th exponent is homogeneous in the old
torus. -/
lemma mutate_M_mem_span (hf : f (fun j => S.B j i) = 0) {γ : ι → ℤ} (h : 0 ≤ γ i) :
    (S.mutate i).M γ ∈ span k (S.M '' {β : ι → ℤ | β i = -γ i ∧ f β = f (S.exchangeMap i γ)}) := by
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le h
  change S.mutatedFrame i γ ∈ _
  rw [mutatedFrame_def, hn, zpow_natCast]
  refine Submodule.smul_mem _ _ (mul_mem_span_image ?_
    (M_mem_span_image (s := {γ - γ i • Pi.single (i : ι) 1}) (by rw [hn]; rfl))
    (S.exchangeSum_pow_mem_span i hf n))
  rintro α (rfl : α = _) β ⟨hβ, hβ'⟩
  refine ⟨by simp [hβ, hn], ?_⟩
  rw [exchangeMap_def, map_add, map_add, map_sub, hβ', map_zsmul, map_zsmul, map_sub, hn,
    smul_eq_mul, smul_eq_mul]
  ring

/-- The span of monomials of the mutation with non-negative `i`-th exponent, read in the old
torus. -/
lemma span_mutate_image_le (hf : f (fun j => S.B j i) = 0) (h₀ : ∀ γ ∈ s, 0 ≤ γ i)
    (h : ∀ γ ∈ s, ∀ β : ι → ℤ, β i = -γ i → f β = f (S.exchangeMap i γ) → β ∈ t) :
    span k ((S.mutate i).M '' s) ≤ span k (S.M '' t) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨γ, hγ, rfl⟩
  exact span_image_mono (fun β hβ => h γ hγ β hβ.1 hβ.2)
    (S.mutate_M_mem_span i hf (h₀ γ hγ))

/-- After multiplication by a high power of the new variable, every exponent at `i` of an element
of the mutated torus is non-negative. -/
lemma exists_mul_exchangeSum_pow_mem {x : F} (hx : x ∈ span k ((S.mutate i).M '' s)) :
    ∃ N : ℕ, ∀ m ≥ N, x * S.exchangeSum i ^ m ∈ span k
      ((S.mutate i).M '' {γ : ι → ℤ | 0 ≤ γ i ∧ γ - (m : ℤ) • Pi.single (i : ι) 1 ∈ s}) := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨γ, hγ, rfl⟩ := hx
    refine ⟨(-γ i).toNat, fun m hm => ?_⟩
    rw [← S.mutate_M_single, ← zpow_natCast, ← M_zsmul, M_mul_M]
    refine Submodule.smul_mem _ _ (M_mem_span_image ⟨?_, by simpa using hγ⟩)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one]
    omega
  | zero => exact ⟨0, fun m _ => by simp⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun m hm => ?_⟩
    rw [add_mul]
    exact add_mem (h₁ m (le_of_max_le_left hm)) (h₂ m (le_of_max_le_right hm))
  | smul c x _ hx =>
    obtain ⟨N, hN⟩ := hx
    exact ⟨N, fun m hm => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c (hN m hm)⟩

/-- The intersection of the tori of a seed and of its mutation at `i` is graded by every additive
function that kills the column `i` of the exchange matrix. -/
lemma mem_laurentTorus_mutate_of_homogeneous (hf : f (fun j => S.B j i) = 0) {d : ℤ} {a b : F}
    (ha : a ∈ span k (S.M '' {β : ι → ℤ | f β = d})) (hb : b ∈ span k
      (S.M '' {β : ι → ℤ | f β ≠ d}))
    (hy : a + b ∈ (S.mutate i).laurentTorus) : a ∈ (S.mutate i).laurentTorus := by
  obtain ⟨a', ha', b', hb', hab⟩ :=
    (S.mutate i).exists_add_of_mem_laurentTorus hy {γ : ι → ℤ | f (S.exchangeMap i γ) = d}
  obtain ⟨N₁, h₁⟩ := S.exists_mul_exchangeSum_pow_mem i ha'
  obtain ⟨N₂, h₂⟩ := S.exists_mul_exchangeSum_pow_mem i hb'
  set N := max N₁ N₂ with hN
  set c := (N : ℤ) * f (S.exchangeNeg i) with hc
  have hX := S.exchangeSum_pow_mem_span i hf N
  have hshift : ∀ γ : ι → ℤ, f (S.exchangeMap i (γ - (N : ℤ) • Pi.single (i : ι) 1)) + c =
      f (S.exchangeMap i γ) := fun γ => by
    have h := congrArg f
      (S.exchangeMap_add i (γ - (N : ℤ) • Pi.single (i : ι) 1) ((N : ℤ) • Pi.single (i : ι) 1))
    have e : S.exchangeMap i ((N : ℤ) • Pi.single (i : ι) 1) = (N : ℤ) • S.exchangeNeg i := by
      simp [exchangeMap_def, smul_sub]
    rw [sub_add_cancel, e, map_add, map_zsmul, smul_eq_mul, ← hc] at h
    exact h.symm
  have e : (a - a') * S.exchangeSum i ^ N = (b' - b) * S.exchangeSum i ^ N := by
    congr 1
    rw [sub_eq_sub_iff_add_eq_add, ← hab, add_comm b' a']
  have l : (a - a') * S.exchangeSum i ^ N ∈ span k (S.M '' {β : ι → ℤ | f β = d + c}) := by
    rw [sub_mul]
    refine sub_mem (mul_mem_span_image (fun α hα β hβ => ?_) ha hX)
      (S.span_mutate_image_le i hf (fun γ hγ => hγ.1) (fun γ hγ β _ hβ => ?_)
        (h₁ N (le_max_left ..)))
    · simp only [Set.mem_ofPred_eq, map_add] at hα hβ ⊢
      rw [hα, hβ.2]
    · have := hγ.2
      simp only [Set.mem_ofPred_eq] at this ⊢
      rw [hβ, ← hshift, this]
  have r : (b' - b) * S.exchangeSum i ^ N ∈ span k (S.M '' {β : ι → ℤ | f β ≠ d + c}) := by
    rw [sub_mul]
    refine sub_mem (S.span_mutate_image_le i hf (fun γ hγ => hγ.1) (fun γ hγ β _ hβ => ?_)
        (h₂ N (le_max_right ..))) (mul_mem_span_image (fun α hα β hβ => ?_) hb hX)
    · have := hγ.2
      simp only [Set.mem_ofPred_eq] at this ⊢
      rw [hβ, ← hshift]
      exact fun h => this (add_right_cancel h)
    · simp only [Set.mem_ofPred_eq, map_add] at hα hβ ⊢
      rw [hβ.2]
      exact fun h => hα (add_right_cancel h)
  rw [← e] at r
  have hd : Disjoint {β : ι → ℤ | f β = d + c} {β : ι → ℤ | f β ≠ d + c} :=
    Set.disjoint_left.2 fun β h h' => h' h
  have hz := S.eq_zero_of_mem_span_of_mem_span hd l r
  rw [mul_eq_zero, sub_eq_zero] at hz
  rw [hz.resolve_right (pow_ne_zero _ (S.exchangeSum_ne_zero i))]
  exact (S.mutate i).span_image_le_laurentTorus _ ha'

end Canon.QuantumSeed
