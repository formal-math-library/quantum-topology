import Canon.Lemmas.GarsideBaxter.Artin.FiniteType
import Canon.Published3.Coxeter.PositiveRoot.Sanity
import Canon.Published3.Coxeter.PositiveRoots
import Canon.Published3.Coxeter.Root.Sanity
import Canon.RootSystem.Basic

/-!
# Tests for the positive roots of a Coxeter group

* Every root is either positive or the negative of a positive root, and not both.
* The simple roots are positive, and a simple reflection permutes the other positive roots.
* In finite type these properties determine the set of the positive roots.
* Type `A₂`: the three positive roots.  The infinite dihedral group has infinitely many.
* When the Cartan matrix is that of a Cartan datum, the positive roots are those of the datum.
-/

namespace Published3.Coxeter.PositiveRootsSanity

open CoxeterMatrix.TitsConeSanity QuantumGroup RootSanity

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-- A root is either positive or the negative of a positive root. -/
theorem xor_positiveRoots {f : B → ℝ} (hf : f ∈ rootSystem M) :
    Xor (f ∈ positiveRoots M) (-f ∈ positiveRoots M) := by
  have h0 : f ≠ 0 := fun h => zero_notMem M (h ▸ hf)
  rcases nonneg_or_nonpos M hf with h | h
  · exact .inl ⟨⟨hf, h⟩, fun h' => h0 (le_antisymm (neg_nonneg.1 h'.2) h)⟩
  · exact .inr ⟨⟨neg_mem_rootSystem M hf, neg_nonneg.2 h⟩, fun h' => h0 (le_antisymm h h'.2)⟩

/-- The simple roots are positive. -/
theorem single_mem_positiveRoots (s : B) : Pi.single s 1 ∈ positiveRoots M :=
  ⟨⟨1, s, root_one M s⟩, Pi.single_nonneg.2 zero_le_one⟩

/-- The group acts on the roots. -/
theorem apply_mem_rootSystem (w : M.Group) {f : B → ℝ} (hf : f ∈ rootSystem M) :
    M.titsRepresentation w f ∈ rootSystem M := by
  obtain ⟨u, s, rfl⟩ := hf
  exact ⟨w * u, s, root_mul M w u s⟩

/-- A simple reflection takes the positive roots other than its own simple root to positive ones. -/
theorem simple_apply_mem {s : B} {f : B → ℝ} (hf : f ∈ positiveRoots M)
    (h : f ≠ Pi.single s 1) : M.titsRepresentation (M.simple s) f ∈ positiveRoots M := by
  obtain ⟨⟨w, t, rfl⟩, hp⟩ := hf
  exact ⟨apply_mem_rootSystem M _ ⟨w, t, rfl⟩,
    GarsideBaxter.IsRoot.nonneg_simple_apply ⟨w, t, (root_eq M w t).symm⟩ hp h⟩

/-- **Finite type.**  When the Cartan matrix is positive definite, the positive roots are the only
set of vectors with nonnegative coordinates and square length `2` that contains the simple roots and
that every simple reflection maps to itself, apart from its own simple root. -/
theorem eq_positiveRoots (hM : M.geometricCartanMatrix.PosDef) {R : Set (B → ℝ)}
    (h0 : ∀ f ∈ R, 0 ≤ f)
    (h2 : ∀ f ∈ R, ∑ r, ∑ t, f r * f t * M.geometricCartanMatrix r t = 2)
    (hs : ∀ s, Pi.single s 1 ∈ R)
    (h : ∀ s, ∀ f ∈ R, f ≠ Pi.single s 1 → M.titsRepresentation (M.simple s) f ∈ R) :
    R = positiveRoots M := by
  have key : ∀ w s, root M w s ∈ R ∨ -root M w s ∈ R := fun w s => by
    induction w using M.toCoxeterSystem.simple_induction_left with
    | one => exact .inl (root_one M s ▸ hs s)
    | mul_simple_left w t ih =>
      rw [root_mul, M.toCoxeterSystem_simple]
      have ht := root_simple_self M t
      rw [root_one, root_eq] at ht
      rcases ih with h' | h'
      · by_cases he : root M w s = Pi.single t 1
        · exact .inr (by rw [he, ht, neg_neg]; exact hs t)
        · exact .inl (h t _ h' he)
      · by_cases he : -root M w s = Pi.single t 1
        · exact .inl (by rw [← neg_neg (root M w s), he, map_neg, ht, neg_neg]; exact hs t)
        · exact .inr (map_neg (M.titsRepresentation _) _ ▸ h t _ h' he)
  refine Set.Subset.antisymm (fun r hr => ⟨?_, h0 r hr⟩) ?_
  · by_contra hn
    have : Finite M.Group := GarsideBaxter.finite_group_of_posDef M hM
    have := Fintype.ofFinite M.Group
    have hw : ∀ w, M.titsRepresentation w r ∈ R := fun w => by
      induction w using M.toCoxeterSystem.simple_induction_left with
      | one => simpa using hr
      | mul_simple_left w t ih =>
        rw [map_mul, M.toCoxeterSystem_simple]
        refine h t _ ih fun he => hn ?_
        have := apply_mem_rootSystem M w⁻¹ (single_mem_positiveRoots M t).1
        rwa [← he, Representation.inv_self_apply] at this
    set v := ∑ w, M.titsRepresentation w r with hv
    have hfix : ∀ s, M.titsRepresentation (M.simple s) v = v := fun s => by
      rw [hv, map_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (M.simple s)) _ _ fun w => by simp
    have hv0 : v = 0 := by
      refine Matrix.mulVec_injective_of_isUnit hM.isUnit (funext fun s => ?_)
      have h' := congrFun (hfix s) s
      rw [GarsideBaxter.titsRepresentation_simple, GarsideBaxter.rootReflection_apply,
        GarsideBaxter.cartanForm_eq_dotProduct, single_one_dotProduct] at h'
      simpa using h'
    have hr0 : r ≤ 0 := hv0 ▸ by
      simpa using Finset.single_le_sum (f := fun w => M.titsRepresentation w r)
        (fun w _ => h0 _ (hw w)) (Finset.mem_univ 1)
    simpa [le_antisymm hr0 (h0 r hr)] using h2 r hr
  · rintro _ ⟨⟨w, s, rfl⟩, hp⟩
    refine (key w s).resolve_right fun h' => zero_notMem M ⟨w, s, ?_⟩
    exact le_antisymm (neg_nonneg.1 (h0 _ h')) hp

/-- Every positive root is the positive root of exactly one reflection. -/
theorem bijOn_positiveRoot :
    Set.BijOn (positiveRoot M) {t | M.toCoxeterSystem.IsReflection t} (positiveRoots M) := by
  refine ⟨fun t ht => (PositiveRootSanity.reflection_positiveRoot ht).1,
    PositiveRootSanity.positiveRoot_injOn M, fun f hf =>
      ⟨reflection M f, ?_, PositiveRootSanity.positiveRoot_reflection hf⟩⟩
  rw [Set.mem_ofPred_eq, ← reflectionOf_eq_reflection]
  exact GarsideBaxter.isReflection_reflectionOf (mem_positiveRoots_iff.1 hf).1

/-- Type `A₂` has three positive roots: the simple roots and their sum. -/
theorem positiveRoots_typeA₂ : positiveRoots typeA₂ = {![1, 0], ![0, 1], ![1, 1]} := by
  rw [positiveRoots, rootSystem_typeA₂]
  ext f
  constructor
  · rintro ⟨rfl | rfl | rfl | rfl | rfl | rfl, h⟩
    · simp
    · simp
    · simp
    · exact absurd (h 0) (by norm_num)
    · exact absurd (h 1) (by norm_num)
    · exact absurd (h 0) (by norm_num)
  · rintro (rfl | rfl | rfl) <;> refine ⟨by simp, fun t => ?_⟩ <;> fin_cases t <;> simp

/-- The infinite dihedral group has infinitely many positive roots. -/
theorem infinite_positiveRoots : (positiveRoots infiniteDihedral).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => ![2 * (n : ℝ) + 1, 2 * n])
    (fun m n h => by simpa using congrFun h 1) fun n => ⟨⟨_, _, root_infiniteDihedral n⟩, ?_⟩
  intro t
  fin_cases t
  · change (0 : ℝ) ≤ 2 * n + 1
    positivity
  · change (0 : ℝ) ≤ 2 * n
    positivity

/-- **Cartan data.**  When the Cartan matrix of the group is that of a Cartan datum, as for the
simply laced types, the positive roots of both agree. -/
theorem image_positiveRoots (C : CartanDatum B)
    (h : ∀ s t, (C.cartan s t : ℝ) = M.geometricCartanMatrix s t) :
    (fun β s => (β s : ℝ)) '' C.positiveRoots = positiveRoots M := by
  have key (β γ : B → ℤ) (s : B) (h1 : γ s = β s - C.toWeight β s) (h2 : ∀ t ≠ s, γ t = β t) :
      M.titsRepresentation (M.simple s) (fun t => (β t : ℝ)) = fun t => (γ t : ℝ) := by
    funext t
    rw [CoxeterMatrix.titsRepresentation_simple_apply']
    split_ifs with ht
    · subst ht
      rw [h1, CartanDatum.toWeight, Finset.sum_apply, Int.cast_sub, Int.cast_sum]
      refine congrArg _ (Finset.sum_congr rfl fun q _ => ?_)
      rw [Pi.smul_apply, smul_eq_mul, CartanDatum.simpleRoot, Int.cast_mul, h]
      rw [M.geometricCartanMatrix_comm]
    · rw [h2 t ht, sub_zero]
  have h0 (α : B → ℤ) (s : B) (h1 : α s = 1) (h2 : ∀ t, t ≠ s → α t = 0) :
      (fun t => (α t : ℝ)) = Pi.single s 1 := by
    funext t
    obtain rfl | ht := eq_or_ne t s
    · rw [h1, Pi.single_eq_same, Int.cast_one]
    · rw [h2 t ht, Pi.single_eq_of_ne ht, Int.cast_zero]
  ext f
  constructor
  · rintro ⟨β, ⟨⟨α, ⟨s, h1, h2⟩, hβ⟩, hp⟩, rfl⟩
    refine ⟨?_, fun s => Int.cast_nonneg (hp s)⟩
    clear hp
    induction hβ with
    | refl => exact ⟨1, s, (root_one M s).trans (h0 α s h1 h2).symm⟩
    | tail _ hs ih =>
      obtain ⟨t, h3, h4⟩ := hs
      have := apply_mem_rootSystem M (M.simple t) ih
      rwa [key _ _ t h3 h4] at this
  · rintro ⟨⟨w, s, rfl⟩, hp⟩
    have h1 : ∃ β ∈ C.roots, (fun t => (β t : ℝ)) = root M w s := by
      clear hp
      induction w using M.toCoxeterSystem.simple_induction_left with
      | one =>
        refine ⟨Pi.single s 1, ⟨_, ⟨s, by simp, fun t ht => by simp [ht]⟩, .refl⟩, ?_⟩
        rw [root_one]
        exact h0 _ s (by simp) fun t ht => by simp [ht]
      | mul_simple_left w t ih =>
        obtain ⟨β, ⟨α, hα, hβ⟩, h1⟩ := ih
        have h2 : Function.update β t (β t - C.toWeight β t) t = β t - C.toWeight β t := by simp
        have h3 : ∀ r ≠ t, Function.update β t (β t - C.toWeight β t) r = β r :=
          fun r hr => by simp [hr]
        refine ⟨_, ⟨α, hα, hβ.tail ⟨t, h2, h3⟩⟩, ?_⟩
        rw [root_mul, ← h1, M.toCoxeterSystem_simple]
        exact (key _ _ t h2 h3).symm
    obtain ⟨β, hβ, h1⟩ := h1
    exact ⟨β, ⟨hβ, fun t => Int.cast_nonneg_iff.1 ((hp t).trans_eq (congrFun h1 t).symm)⟩, h1⟩

end Published3.Coxeter.PositiveRootsSanity
