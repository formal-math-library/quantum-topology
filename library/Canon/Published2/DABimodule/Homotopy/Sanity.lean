/-
Tests for mapping cones and homotopy equivalence of type DA bimodules.
-/
import Canon.Published2.DABimodule.Homotopy
import Canon.Published2.DABimodule.Morphism.Sanity
import Canon.BorderedFloer.TypeDStructure
import Canon.Lemmas.BorderedKnot.Duality.DD.Tensor

/-!
# Tests for mapping cones and homotopy equivalence of type DA bimodules

* The mapping cone of `f` is a type DA bimodule exactly if `f` is a graded, strictly unital morphism
  with differential zero.
* A bimodule is adapted to a one-manifold exactly if its operations are homogeneous of degree `-1`.
* Degrees add up in composites.  Homotopy equivalence is an equivalence relation.
* Two bimodules are homotopy equivalent exactly if a homomorphism between them has a contractible
  cone.
* The cone of the identity is homotopy equivalent to the bimodule without generators, and the
  bimodule of an empty diagram is not.
* A graded morphism of type D structures has no inputs, and homotopy equivalent type D structures
  are homotopy equivalent in the sense of `BorderedFloer.TypeDStructure`.
-/

namespace Published2.DABimodule.HomotopySanity

open BorderedKnot SliceAlgebra DAOperations MorphismSanity

variable {m₂ k₂ m₁ k₁ : ℕ} {S₂ S₁ : Finset ℕ} {X Y Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁}

/-! ### Terms -/

/-- A term of a sum is a term of a summand. -/
theorem coeff_add_ne_zero {a a' : SliceAlgebra m₂ k₂ S₂} {b : PureElement m₂ k₂ S₂}
    (h : coeff (a + a') b ≠ 0) : coeff a b ≠ 0 ∨ coeff a' b ≠ 0 := by
  by_contra hn
  simp only [not_or, not_not] at hn
  refine h ?_
  rw [coeff_eq] at hn ⊢
  rw [map_add, Finsupp.add_apply, hn.1, ← coeff_eq, hn.2, add_zero]

/-- Zero has no terms. -/
theorem coeff_zero (b : PureElement m₂ k₂ S₂) : coeff (0 : SliceAlgebra m₂ k₂ S₂) b = 0 := by
  rw [coeff_eq, map_zero, Finsupp.zero_apply]

/-- The only term of an idempotent. -/
theorem eq_of_coeff_idempotent {s : IdemState m₂ k₂} {b : PureElement m₂ k₂ S₂}
    (h : coeff (idempotent s) b ≠ 0) : b = PureElement.idem s := by
  by_contra e
  exact h (Finsupp.single_eq_of_ne e)

/-- A term of a sum of products is a product of terms. -/
theorem exists_of_coeff_comp {f : MapFamily X Y} {g : MapFamily Y Z} {x as z}
    {b : PureElement m₂ k₂ S₂} (h : coeff (comp g f x as z) b ≠ 0) :
    ∃ j y p q, coeff (f x (as.take j) y) p ≠ 0 ∧ coeff (g y (as.drop j) z) q ≠ 0 ∧
      PureElement.mul p q = some b := by
  rw [coeff_eq, comp, map_sum, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [map_sum, Finsupp.finsetSum_apply] at hj
  obtain ⟨y, -, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
  rw [← coeff_eq] at hy
  obtain ⟨p, q, hp, hq, hm⟩ := exists_mul_of_coeff_ne_zero hy
  exact ⟨j, y, p, q, hp, hq, hm⟩

/-- An element is fixed by two idempotents exactly if its terms go from the one to the other. -/
theorem idempotent_mul_mul_iff (s t : IdemState m₂ k₂) (a : SliceAlgebra m₂ k₂ S₂) :
    idempotent s * a * idempotent t = a ↔ ∀ b, coeff a b ≠ 0 → b.left = s ∧ b.right = t := by
  refine ⟨fun h b hb => ?_, fun h => ?_⟩
  · rw [← h] at hb
    obtain ⟨p, q, hp, hq, hm⟩ := exists_mul_of_coeff_ne_zero hb
    obtain ⟨p', q', hp', -, hm'⟩ := exists_mul_of_coeff_ne_zero hp
    obtain rfl := eq_of_coeff_idempotent hp'
    obtain rfl := eq_of_coeff_idempotent hq
    exact ⟨(PureElement.of_mul_eq_some hm).2.2.1.trans (PureElement.of_mul_eq_some hm').2.2.1,
      (PureElement.of_mul_eq_some hm).2.2.2.1⟩
  · rw [idempotent, idem_mul_of_left fun b hb => (h b hb).1]
    exact mul_idem_of_right fun b hb => (h b hb).2

/-! ### Cones -/

/-- A sum over the generators of a cone. -/
theorem sum_cone (f : MapFamily X Y) (φ : (cone f).Gen → SliceAlgebra m₂ k₂ S₂) :
    ∑ z, φ z = ∑ x : X.Gen, φ (.inl x) + ∑ y : Y.Gen, φ (.inr y) :=
  Fintype.sum_sum_type φ

/-- The relation of a cone is that of `X` and of `Y`, and from the first part to the second it is
the differential of the morphism. -/
theorem relation_cone (f : MapFamily X Y) (as : List (PureElement m₁ k₁ S₁)) :
    (∀ x x', (cone f).relation (.inl x) as (.inl x') = X.relation x as x') ∧
      (∀ y y', (cone f).relation (.inr y) as (.inr y') = Y.relation y as y') ∧
      (∀ x y, (cone f).relation (.inl x) as (.inr y) = differential f x as y) ∧
      ∀ x y, (cone f).relation (.inr y) as (.inl x) = 0 := by
  refine ⟨fun x x' => ?_, fun y y' => ?_, fun x y => ?_, fun x y => ?_⟩
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [sum_cone]
    simp [cone]
  · refine congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_)
    rw [sum_cone]
    simp [cone]
  · refine Eq.trans (congrArg₂ (· + ·) rfl ?_) (add_assoc _ _ _).symm
    refine Eq.trans (Finset.sum_congr rfl fun j _ => sum_cone f _) Finset.sum_add_distrib
  · have h0 : ∀ bs (y : Y.Gen) (x : X.Gen), (cone f).op (.inr y) bs (.inl x) = 0 := fun _ _ _ => rfl
    have h1 : extend (fun _ : PureElement m₁ k₁ S₁ => (0 : SliceAlgebra m₂ k₂ S₂)) = 0 :=
      ext_basisElem fun b => by rw [extend_basisElem, LinearMap.zero_apply]
    have h2 : ∀ j, ∑ z : (cone f).Gen,
        (cone f).op (.inr y) (as.take j) z * (cone f).op z (as.drop j) (.inl x) = 0 := fun j => by
      rw [sum_cone]
      simp [h0]
    simp [relation, h0, h1, h2]

/-- **The cone of a homomorphism.** The mapping cone of `f` is a type DA bimodule exactly if `f` is
a strictly unital morphism that respects both gradings and has differential zero. -/
theorem isDABimodule_cone_iff (hX : X.IsDABimodule) (hY : Y.IsDABimodule) (f : MapFamily X Y) :
    (cone f).IsDABimodule ↔ f ∈ morphisms X Y ∧ differential f = 0 ∧
      (∀ x as y, (∃ s, PureElement.idem s ∈ as) → f x as y = 0) ∧
      ∀ x as y, ∀ b : PureElement m₂ k₂ S₂, coeff (f x as y) b ≠ 0 →
        b.maslov + Y.maslov y = X.maslov x + (as.map PureElement.maslov).sum + as.length ∧
        b.alexander + Y.alexander y = X.alexander x + (as.map PureElement.alexander).sum := by
  constructor
  · intro h
    have hm : f ∈ morphisms X Y := fun x as y =>
      ⟨h.incoming (.inl x) as (.inr y),
        (idempotent_mul_mul_iff _ _ _).2 (h.outgoing (.inl x) as (.inr y))⟩
    refine ⟨hm, ?_, fun x as y hs => ?_, fun x as y b hb => ⟨?_, ?_⟩⟩
    · funext x as y
      exact ((relation_cone f as).2.2.1 x y).symm.trans (h.structure_eq (.inl x) as (.inr y))
    · obtain ⟨s, hs⟩ := hs
      match as, hs with
      | [a], hs =>
        obtain rfl := List.mem_singleton.1 hs
        by_contra h0
        have h1 : s = X.right x := ((hm x _ y).1 h0).1
        subst h1
        exact h0 (h.unit_other (.inl x) (.inr y) Sum.inl_ne_inr)
      | a :: a' :: as, hs =>
        exact h.unit_among (.inl x) _ (.inr y) (by simp) ⟨s, hs⟩
    · have h1 := h.maslov_op (.inl x) as (.inr y) b hb
      change b.maslov + Y.maslov y = X.maslov x + 1 + _ + _ - 1 at h1
      omega
    · exact h.alexander_op (.inl x) as (.inr y) b hb
  · rintro ⟨hm, hd, hu, hg⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro (x | x) as (y | y) b hb
      · exact hX.outgoing x as y b hb
      · exact (idempotent_mul_mul_iff _ _ _).1 (hm x as y).2 b hb
      · exact absurd (coeff_zero b) hb
      · exact hY.outgoing x as y b hb
    · rintro (x | x) as (y | y) hne
      · exact hX.incoming x as y hne
      · exact (hm x as y).1 hne
      · exact absurd rfl hne
      · exact hY.incoming x as y hne
    · rintro (x | x)
      · exact hX.unit_self x
      · exact hY.unit_self x
    · rintro (x | x) (y | y) hne
      · exact hX.unit_other x y fun h => hne (congrArg _ h)
      · exact hu x _ y ⟨_, List.mem_singleton_self _⟩
      · rfl
      · exact hY.unit_other x y fun h => hne (congrArg _ h)
    · rintro (x | x) as (y | y) h2 hs
      · exact hX.unit_among x as y h2 hs
      · exact hu x as y hs
      · rfl
      · exact hY.unit_among x as y h2 hs
    · rintro (x | x) as (y | y) b hb
      · have h1 := hX.maslov_op x as y b hb
        change b.maslov + (X.maslov y + 1) = X.maslov x + 1 + _ + _ - 1
        omega
      · have h1 := (hg x as y b hb).1
        change b.maslov + Y.maslov y = X.maslov x + 1 + _ + _ - 1
        omega
      · exact absurd (coeff_zero b) hb
      · exact hY.maslov_op x as y b hb
    · rintro (x | x) as (y | y) b hb
      · exact hX.alexander_op x as y b hb
      · exact (hg x as y b hb).2
      · exact absurd (coeff_zero b) hb
      · exact hY.alexander_op x as y b hb
    · rintro (x | x) as (y | y)
      · exact ((relation_cone f as).1 x y).trans (hX.structure_eq x as y)
      · exact ((relation_cone f as).2.2.1 x y).trans (congrFun (congrFun (congrFun hd x) as) y)
      · exact (relation_cone f as).2.2.2 y x
      · exact ((relation_cone f as).2.1 x y).trans (hY.structure_eq x as y)

/-! ### Graded morphisms -/

variable {W : ℕ ⊕ ℕ → ℕ ⊕ ℕ} {gX : X.Gen → ℕ ⊕ ℕ → ℚ} {gY : Y.Gen → ℕ ⊕ ℕ → ℚ}
  {gZ : Z.Gen → ℕ ⊕ ℕ → ℚ} {d e : ℤ}

/-- A bimodule is graded by a one-manifold exactly if its operations have degree `-1` for a
multi-grading that is constant on arcs and sums up to the Alexander grading. -/
theorem isGradedBy_iff : X.IsGradedBy W ↔ IsOrientedMatching m₂ S₂ m₁ S₁ W ∧
    ∃ g : X.Gen → ℕ ⊕ ℕ → ℚ, (∀ x, ∀ p ∈ boundaryPoints m₂ m₁, g x (W p) = g x p) ∧
      (∀ x, X.alexander x = (∑ p ∈ boundaryPoints m₂ m₁, g x p) / 2) ∧
      IsHomogeneous W g g (-1) (X := X) (Y := X) X.op := by
  have key : ∀ (b : PureElement m₂ k₂ S₂) (as : List (PureElement m₁ k₁ S₁)) (σ : ℕ ⊕ ℕ → ℚ)
      (p q : ℕ ⊕ ℕ) (u v : ℚ),
      u + (σ p * Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2) p +
          σ q * Sum.elim (fun _ => 0) (fun t => (inputWeight as t : ℚ) / 2) q) =
        v + (σ p * Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0) p +
          σ q * Sum.elim (fun t => (b.totalWeight t : ℚ) / 2) (fun _ => 0) q) ↔
      u = v + (σ p * Sum.elim (fun t => (b.totalWeight t : ℚ))
            (fun t => -(inputWeight as t : ℚ)) p +
          σ q * Sum.elim (fun t => (b.totalWeight t : ℚ))
            (fun t => -(inputWeight as t : ℚ)) q) / 2 := by
    rintro b as σ (p | p) (q | q) u v <;> simp only [Sum.elim_inl, Sum.elim_inr] <;>
      constructor <;> intro h <;> linarith
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨hM, g, h1, h2, h3⟩
    refine ⟨g, h1, h2, fun x as y b hb => ⟨by rw [hM x as y b hb]; ring, fun p hp => ?_⟩⟩
    exact (key b as _ p (W p) _ _).1 (h3 x as y b hb p hp)
  · rintro ⟨g, h1, h2, h3⟩
    refine ⟨fun x as y b hb => by rw [(h3 x as y b hb).1]; ring, g, h1, h2,
      fun x as y b hb p hp => ?_⟩
    exact (key b as _ p (W p) _ _).2 ((h3 x as y b hb).2 p hp)

/-- The operations of a cone are homogeneous of degree `-1` exactly if those of `X` and of `Y` are
and `f` has degree zero. -/
theorem isHomogeneous_cone_iff (f : MapFamily X Y) :
    IsHomogeneous W (Sum.elim gX gY) (Sum.elim gX gY) (-1) (X := cone f) (Y := cone f) (cone f).op ↔
      IsHomogeneous W gX gX (-1) (X := X) (Y := X) X.op ∧
      IsHomogeneous W gY gY (-1) (X := Y) (Y := Y) Y.op ∧ IsHomogeneous W gX gY 0 f := by
  constructor
  · refine fun h => ⟨fun x as y b hb => ?_, fun x as y => h (.inr x) as (.inr y),
      fun x as y b hb => ?_⟩
    · refine ⟨?_, (h (.inl x) as (.inl y) b hb).2⟩
      have h1 := (h (.inl x) as (.inl y) b hb).1
      change b.maslov + (X.maslov y + 1) = X.maslov x + 1 + _ + _ + _ at h1
      omega
    · refine ⟨?_, (h (.inl x) as (.inr y) b hb).2⟩
      have h1 := (h (.inl x) as (.inr y) b hb).1
      change b.maslov + Y.maslov y = X.maslov x + 1 + _ + _ + _ at h1
      omega
  · rintro ⟨hX, hY, hf⟩ (x | x) as (y | y) b hb
    · refine ⟨?_, (hX x as y b hb).2⟩
      have h1 := (hX x as y b hb).1
      change b.maslov + (X.maslov y + 1) = X.maslov x + 1 + _ + _ + _
      omega
    · refine ⟨?_, (hf x as y b hb).2⟩
      have h1 := (hf x as y b hb).1
      change b.maslov + Y.maslov y = X.maslov x + 1 + _ + _ + _
      omega
    · exact absurd (coeff_zero b) hb
    · exact hY x as y b hb

/-- The sum of two homogeneous morphisms of one degree has that degree. -/
theorem isHomogeneous_add {h h' : MapFamily X Y} (hh : IsHomogeneous W gX gY d h)
    (hh' : IsHomogeneous W gX gY d h') : IsHomogeneous W gX gY d (h + h') := fun x as y b hb =>
  (coeff_add_ne_zero hb).elim (hh x as y b) (hh' x as y b)

/-- The identity has degree zero. -/
theorem isHomogeneous_identity : IsHomogeneous W gX gX 0 (identity X) := by
  intro x as y b hb
  unfold identity at hb
  split_ifs at hb with h
  · obtain ⟨rfl, rfl⟩ := h
    obtain rfl := eq_of_coeff_idempotent hb
    obtain ⟨h1, -, h3⟩ := PureElement.idem_gradings (S := S₂) (X.left x)
    have h4 : ∀ p : ℕ ⊕ ℕ, (Sum.elim
        (fun t => ((PureElement.idem (S := S₂) (X.left x)).totalWeight t : ℚ))
        (fun t => -(inputWeight ([] : List (PureElement m₁ k₁ S₁)) t : ℚ)) p) = 0 := by
      rintro (p | p) <;> simp [h3, inputWeight]
    refine ⟨by simp [h1], fun p _ => ?_⟩
    simp only [h4]
    ring
  · exact absurd (coeff_zero b) hb

/-- Degrees add up in a composite. -/
theorem isHomogeneous_comp {f : MapFamily X Y} {g : MapFamily Y Z} (hf : IsHomogeneous W gX gY d f)
    (hg : IsHomogeneous W gY gZ e g) : IsHomogeneous W gX gZ (d + e) (comp g f) := by
  intro x as z b hb
  obtain ⟨j, y, p, q, hp, hq, hm⟩ := exists_of_coeff_comp hb
  obtain ⟨h1, h2⟩ := hf x _ y p hp
  obtain ⟨h3, h4⟩ := hg y _ z q hq
  have h5 : (as.map PureElement.maslov).sum =
      ((as.take j).map PureElement.maslov).sum + ((as.drop j).map PureElement.maslov).sum := by
    rw [← List.sum_append, ← List.map_append, List.take_append_drop]
  have h6 : as.length = (as.take j).length + (as.drop j).length := by
    rw [← List.length_append, List.take_append_drop]
  have h7 : ∀ t, inputWeight as t = inputWeight (as.take j) t + inputWeight (as.drop j) t :=
      fun t => by
    rw [inputWeight, inputWeight, inputWeight, ← List.sum_append, ← List.map_append,
      List.take_append_drop]
  refine ⟨?_, fun r hr => ?_⟩
  · rw [PureElement.maslov_mul hm, h5, h6]
    push_cast
    omega
  · have h8 : ∀ r : ℕ ⊕ ℕ, Sum.elim (fun t => (b.totalWeight t : ℚ))
          (fun t => -(inputWeight as t : ℚ)) r =
        Sum.elim (fun t => (p.totalWeight t : ℚ)) (fun t => -(inputWeight (as.take j) t : ℚ)) r +
          Sum.elim (fun t => (q.totalWeight t : ℚ))
            (fun t => -(inputWeight (as.drop j) t : ℚ)) r := by
      rintro (r | r)
      · simp only [Sum.elim_inl, PureElement.totalWeight_mul hm]
        push_cast
        ring
      · simp only [Sum.elim_inr, h7]
        push_cast
        ring
    have h9 := h2 r hr
    have h10 := h4 r hr
    simp only [h8] at h9 h10 ⊢
    rw [h9, h10]
    ring

/-- Graded morphisms can be added. -/
theorem isGradedMorphism_add {h h' : MapFamily X Y} (hh : IsGradedMorphism W gX gY d h)
    (hh' : IsGradedMorphism W gX gY d h') : IsGradedMorphism W gX gY d (h + h') :=
  ⟨add_mem hh.1 hh'.1, fun x as y hs => by
    rw [Pi.add_apply, Pi.add_apply, Pi.add_apply, hh.2.1 x as y hs, hh'.2.1 x as y hs, add_zero],
    isHomogeneous_add hh.2.2 hh'.2.2⟩

/-- The identity is a graded morphism. -/
theorem isGradedMorphism_identity : IsGradedMorphism W gX gX 0 (identity X) := by
  refine ⟨identity_mem, fun x as y hs => if_neg fun h => ?_, isHomogeneous_identity⟩
  obtain ⟨s, hs⟩ := hs
  rw [h.1] at hs
  exact List.not_mem_nil hs

/-- Graded morphisms can be composed. -/
theorem isGradedMorphism_comp {f : MapFamily X Y} {g : MapFamily Y Z}
    (hf : IsGradedMorphism W gX gY d f) (hg : IsGradedMorphism W gY gZ e g) :
    IsGradedMorphism W gX gZ (d + e) (comp g f) := by
  refine ⟨comp_mem hf.1 hg.1, fun x as z hs => ?_, isHomogeneous_comp hf.2.2 hg.2.2⟩
  obtain ⟨s, hs⟩ := hs
  refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => ?_
  rw [← List.take_append_drop j as, List.mem_append] at hs
  rcases hs with hs | hs
  · rw [hf.2.1 x _ y ⟨s, hs⟩, zero_mul]
  · rw [hg.2.1 y _ z ⟨s, hs⟩, mul_zero]

/-! ### Homotopy equivalence -/

/-- Composites with the zero morphism vanish. -/
theorem comp_zero (g : MapFamily Y Z) : comp g (0 : MapFamily X Y) = 0 := by
  funext x as z
  simp [comp]

/-- Composites with the zero morphism vanish. -/
theorem zero_comp (f : MapFamily X Y) : comp (0 : MapFamily Y Z) f = 0 := by
  funext x as z
  simp [comp]

/-- The differential is additive. -/
theorem differential_add (h h' : MapFamily X Y) :
    differential (h + h') = differential h + differential h' := by
  simp only [differential, boundary_add, comp_add, add_comp]
  abel

/-- The differential of zero is zero. -/
theorem differential_zero : differential (0 : MapFamily X Y) = 0 := by
  have h := differential_add (0 : MapFamily X Y) 0
  rwa [add_zero, left_eq_add] at h

/-- Homotopy equivalence is reflexive. -/
theorem isHomotopyEquivalent_refl (hX : X.IsDABimodule) (g : X.Gen → ℕ ⊕ ℕ → ℚ) :
    IsHomotopyEquivalent W g g (X := X) (Y := X) := by
  have h0 : IsGradedMorphism W g g 1 (0 : MapFamily X X) :=
    ⟨zero_mem _, fun _ _ _ _ => rfl, fun _ _ _ b hb => absurd (coeff_zero b) hb⟩
  refine ⟨identity X, identity X, 0, 0, isGradedMorphism_identity, isGradedMorphism_identity, h0,
    h0, differential_identity hX, differential_identity hX, ?_, ?_⟩ <;>
  rw [identity_comp identity_mem, differential_zero, add_zero]

/-- Homotopy equivalence is symmetric. -/
theorem isHomotopyEquivalent_symm (h : IsHomotopyEquivalent W gX gY) :
    IsHomotopyEquivalent W gY gX :=
  let ⟨f, g, k, k', hf, hg, hk, hk', df, dg, h1, h2⟩ := h
  ⟨g, f, k', k, hg, hf, hk', hk, dg, df, h2, h1⟩

/-- Homotopy equivalence is transitive. -/
theorem isHomotopyEquivalent_trans (h : IsHomotopyEquivalent W gX gY)
    (h' : IsHomotopyEquivalent W gY gZ) : IsHomotopyEquivalent W gX gZ := by
  have key : ∀ {X Y Z : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {f : MapFamily X Y} {g : MapFamily Y X}
      {f' : MapFamily Y Z} {g' : MapFamily Z Y} {k : MapFamily X X} {l : MapFamily Y Y},
      f ∈ morphisms X Y → differential f = 0 → differential g = 0 →
      comp g f = identity X + differential k → comp g' f' = identity Y + differential l →
      comp (comp g g') (comp f' f) = identity X + differential (k + comp g (comp l f)) := by
    intro X Y Z f g f' g' k l hf df dg h1 h2
    rw [← comp_assoc, comp_assoc g' f' f, h2, add_comp, comp_add, identity_comp hf, h1,
      differential_add, differential_comp, differential_comp, df, dg, zero_comp, comp_zero,
      zero_add, add_zero, add_assoc]
  obtain ⟨f, g, k, l, hf, hg, hk, hl, df, dg, h1, h2⟩ := h
  obtain ⟨f', g', k', l', hf', hg', hk', hl', df', dg', h1', h2'⟩ := h'
  have hk'' := isGradedMorphism_comp (isGradedMorphism_comp hf hk') hg
  have hl'' := isGradedMorphism_comp (isGradedMorphism_comp hg' hl) hf'
  have hf'' := isGradedMorphism_comp hf hf'
  have hg'' := isGradedMorphism_comp hg' hg
  rw [add_zero] at hf'' hg''
  rw [zero_add, add_zero] at hk'' hl''
  refine ⟨comp f' f, comp g g', k + comp g (comp k' f), l' + comp f' (comp l g'), hf'', hg'',
    isGradedMorphism_add hk hk'', isGradedMorphism_add hl' hl'', ?_, ?_, key hf.1 df dg h1 h1',
    key hg'.1 dg' df' h2' h2⟩
  · rw [differential_comp, df, df', zero_comp, comp_zero, add_zero]
  · rw [differential_comp, dg, dg', zero_comp, comp_zero, add_zero]

/-! ### Contractible cones -/

/-- A composite of maps of a cone, divided by the part of the generator in the middle. -/
theorem comp_cone (f : MapFamily X Y) (H K : MapFamily (cone f) (cone f)) (z as w) :
    comp K H z as w =
      ∑ j ∈ Finset.range (as.length + 1),
        ∑ x : X.Gen, H z (as.take j) (.inl x) * K (.inl x) (as.drop j) w +
      ∑ j ∈ Finset.range (as.length + 1),
        ∑ y : Y.Gen, H z (as.take j) (.inr y) * K (.inr y) (as.drop j) w :=
  (Finset.sum_congr rfl fun _ _ => sum_cone f _).trans Finset.sum_add_distrib

/-- The differential of a map of a cone, from its four parts. -/
theorem differential_of_cone (f : MapFamily X Y) (H : MapFamily (cone f) (cone f)) :
    let h : MapFamily X X := fun x as x' => H (.inl x) as (.inl x')
    let k : MapFamily X Y := fun x as y => H (.inl x) as (.inr y)
    let g : MapFamily Y X := fun y as x => H (.inr y) as (.inl x)
    let h' : MapFamily Y Y := fun y as y' => H (.inr y) as (.inr y')
    (∀ x as x', differential H (.inl x) as (.inl x') = (differential h + comp g f) x as x') ∧
    (∀ x as y, differential H (.inl x) as (.inr y) =
      (differential k + comp f h + comp h' f) x as y) ∧
    (∀ y as x, differential H (.inr y) as (.inl x) = differential g y as x) ∧
    ∀ y as y', differential H (.inr y) as (.inr y') = (differential h' + comp f g) y as y' := by
  intro h k g h'
  have e0 : ∀ z as w {a b c : SliceAlgebra m₂ k₂ S₂}, boundary H z as w = a →
      comp H (cone f).op z as w = b → comp (cone f).op H z as w = c →
      differential H z as w = a + b + c := fun z as w a b c ha hb hc => by
    rw [← ha, ← hb, ← hc]
    rfl
  refine ⟨fun x as x' => ?_, fun x as y => ?_, fun y as x => ?_, fun y as y' => ?_⟩
  · have e2 : comp H (cone f).op (.inl x) as (.inl x') = comp h X.op x as x' + comp g f x as x' :=
      comp_cone f (cone f).op H (.inl x) as (.inl x')
    have e3 : comp (cone f).op H (.inl x) as (.inl x') =
        comp X.op h x as x' + comp (0 : MapFamily Y X) k x as x' :=
      comp_cone f H (cone f).op (.inl x) as (.inl x')
    rw [e0 (.inl x) as (.inl x') (a := boundary h x as x') rfl e2 e3, zero_comp, differential]
    simp only [Pi.add_apply, Pi.zero_apply]
    abel
  · have e2 : comp H (cone f).op (.inl x) as (.inr y) = comp k X.op x as y + comp h' f x as y :=
      comp_cone f (cone f).op H (.inl x) as (.inr y)
    have e3 : comp (cone f).op H (.inl x) as (.inr y) = comp f h x as y + comp Y.op k x as y :=
      comp_cone f H (cone f).op (.inl x) as (.inr y)
    rw [e0 (.inl x) as (.inr y) (a := boundary k x as y) rfl e2 e3, differential]
    simp only [Pi.add_apply]
    abel
  · have e2 : comp H (cone f).op (.inr y) as (.inl x) =
        comp h (0 : MapFamily Y X) y as x + comp g Y.op y as x :=
      comp_cone f (cone f).op H (.inr y) as (.inl x)
    have e3 : comp (cone f).op H (.inr y) as (.inl x) =
        comp X.op g y as x + comp (0 : MapFamily Y X) h' y as x :=
      comp_cone f H (cone f).op (.inr y) as (.inl x)
    rw [e0 (.inr y) as (.inl x) (a := boundary g y as x) rfl e2 e3, zero_comp, comp_zero,
      differential]
    simp only [Pi.add_apply, Pi.zero_apply]
    abel
  · have e2 : comp H (cone f).op (.inr y) as (.inr y') =
        comp k (0 : MapFamily Y X) y as y' + comp h' Y.op y as y' :=
      comp_cone f (cone f).op H (.inr y) as (.inr y')
    have e3 : comp (cone f).op H (.inr y) as (.inr y') = comp f g y as y' + comp Y.op h' y as y' :=
      comp_cone f H (cone f).op (.inr y) as (.inr y')
    rw [e0 (.inr y) as (.inr y') (a := boundary h' y as y') rfl e2 e3, comp_zero, differential]
    simp only [Pi.add_apply, Pi.zero_apply]
    abel

/-- The four parts of a graded morphism of a cone. -/
theorem isGradedMorphism_of_cone (f : MapFamily X Y) (H : MapFamily (cone f) (cone f)) :
    IsGradedMorphism W (Sum.elim gX gY) (Sum.elim gX gY) d H ↔
      IsGradedMorphism W gX gX d (fun x as x' => H (.inl x) as (.inl x') : MapFamily X X) ∧
      IsGradedMorphism W gX gY (d + 1) (fun x as y => H (.inl x) as (.inr y) : MapFamily X Y) ∧
      IsGradedMorphism W gY gX (d - 1) (fun y as x => H (.inr y) as (.inl x) : MapFamily Y X) ∧
      IsGradedMorphism W gY gY d (fun y as y' => H (.inr y) as (.inr y') : MapFamily Y Y) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨fun x as x' => h1 (.inl x) as (.inl x'), fun x as x' => h2 (.inl x) as (.inl x'),
        fun x as x' b hb => ⟨?_, (h3 (.inl x) as (.inl x') b hb).2⟩⟩,
      ⟨fun x as y => h1 (.inl x) as (.inr y), fun x as y => h2 (.inl x) as (.inr y),
        fun x as y b hb => ⟨?_, (h3 (.inl x) as (.inr y) b hb).2⟩⟩,
      ⟨fun y as x => h1 (.inr y) as (.inl x), fun y as x => h2 (.inr y) as (.inl x),
        fun y as x b hb => ⟨?_, (h3 (.inr y) as (.inl x) b hb).2⟩⟩,
      ⟨fun y as y' => h1 (.inr y) as (.inr y'), fun y as y' => h2 (.inr y) as (.inr y'),
        fun y as y' b hb => h3 (.inr y) as (.inr y') b hb⟩⟩
    · have h4 := (h3 (.inl x) as (.inl x') b hb).1
      change b.maslov + (X.maslov x' + 1) = X.maslov x + 1 + _ + _ + _ at h4
      omega
    · have h4 := (h3 (.inl x) as (.inr y) b hb).1
      change b.maslov + Y.maslov y = X.maslov x + 1 + _ + _ + _ at h4
      omega
    · have h4 := (h3 (.inr y) as (.inl x) b hb).1
      change b.maslov + (X.maslov x + 1) = Y.maslov y + _ + _ + _ at h4
      omega
  · rintro ⟨⟨h1, h2, h3⟩, ⟨k1, k2, k3⟩, ⟨g1, g2, g3⟩, ⟨l1, l2, l3⟩⟩
    refine ⟨?_, ?_, ?_⟩
    · rintro (x | x) as (y | y)
      exacts [h1 x as y, k1 x as y, g1 x as y, l1 x as y]
    · rintro (x | x) as (y | y)
      exacts [h2 x as y, k2 x as y, g2 x as y, l2 x as y]
    · rintro (x | x) as (y | y) b hb
      · refine ⟨?_, (h3 x as y b hb).2⟩
        have h4 := (h3 x as y b hb).1
        change b.maslov + (X.maslov y + 1) = X.maslov x + 1 + _ + _ + _
        omega
      · refine ⟨?_, (k3 x as y b hb).2⟩
        have h4 := (k3 x as y b hb).1
        change b.maslov + Y.maslov y = X.maslov x + 1 + _ + _ + _
        omega
      · refine ⟨?_, (g3 x as y b hb).2⟩
        have h4 := (g3 x as y b hb).1
        change b.maslov + (X.maslov y + 1) = Y.maslov x + _ + _ + _
        omega
      · exact l3 x as y b hb

/-- The identity of a cone. -/
theorem identity_cone (f : MapFamily X Y) (as : List (PureElement m₁ k₁ S₁)) :
    (∀ x x', identity (cone f) (.inl x) as (.inl x') = identity X x as x') ∧
      (∀ x y, identity (cone f) (.inl x) as (.inr y) = 0) ∧
      (∀ y x, identity (cone f) (.inr y) as (.inl x) = 0) ∧
      ∀ y y', identity (cone f) (.inr y) as (.inr y') = identity Y y as y' := by
  refine ⟨fun x x' => ?_, fun x y => if_neg fun h => Sum.inl_ne_inr h.2,
    fun x y => if_neg fun h => Sum.inr_ne_inl h.2, fun y y' => ?_⟩
  · by_cases h : as = [] ∧ x = x'
    · exact (if_pos ⟨h.1, congrArg _ h.2⟩).trans (if_pos h).symm
    · exact (if_neg fun h' => h ⟨h'.1, Sum.inl_injective h'.2⟩).trans (if_neg h).symm
  · by_cases h : as = [] ∧ y = y'
    · exact (if_pos ⟨h.1, congrArg _ h.2⟩).trans (if_pos h).symm
    · exact (if_neg fun h' => h ⟨h'.1, Sum.inr_injective h'.2⟩).trans (if_neg h).symm

/-- In characteristic two a summand can change the side of an equation. -/
theorem add_eq_of_eq_add {a b c : MapFamily X Y} (h : a = b + c) : c + a = b := by
  rw [h, add_comm b, ← add_assoc, add_self, zero_add]

/-- **Contractible cones.** Two bimodules are homotopy equivalent exactly if the identity of the
cone of some homomorphism between them is homotopic to zero. -/
theorem isHomotopyEquivalent_iff_cone : IsHomotopyEquivalent W gX gY ↔
    ∃ f : MapFamily X Y, IsGradedMorphism W gX gY 0 f ∧ differential f = 0 ∧
      ∃ H : MapFamily (cone f) (cone f), IsGradedMorphism W (Sum.elim gX gY) (Sum.elim gX gY) 1 H ∧
        differential H = identity (cone f) := by
  constructor
  · rintro ⟨f, g, h, h', hf, hg, hh, hh', df, dg, h1, h2⟩
    have dh := add_eq_of_eq_add (h1.trans (add_comm _ _))
    have dh' := add_eq_of_eq_add (h2.trans (add_comm _ _))
    obtain ⟨c, hc'⟩ : ∃ c, comp f h + comp h' f = c := ⟨_, rfl⟩
    have hc : IsGradedMorphism W gX gY 1 c := hc' ▸
      isGradedMorphism_add (by simpa using isGradedMorphism_comp hh hf)
        (by simpa using isGradedMorphism_comp hf hh')
    have dc : differential c = 0 := by
      rw [← hc', differential_add, differential_comp, differential_comp, df, zero_comp, comp_zero,
        zero_add, add_zero, ← dh, ← dh', comp_add, add_comp, comp_identity hf.1,
        identity_comp hf.1, comp_assoc, add_self]
    let H : MapFamily (cone f) (cone f)
      | .inl x, as, .inl x' => h x as x'
      | .inl x, as, .inr y => comp c h x as y
      | .inr y, as, .inl x => g y as x
      | .inr y, as, .inr y' => (h' + comp c g) y as y'
    refine ⟨f, hf, df, H, (isGradedMorphism_of_cone f H).2 ⟨hh, ?_, ?_, ?_⟩, ?_⟩
    · exact isGradedMorphism_comp hh hc
    · simpa using hg
    · exact isGradedMorphism_add hh' (by simpa using isGradedMorphism_comp hg hc)
    · obtain ⟨e1, e2, e3, e4⟩ := differential_of_cone f H
      funext z as w
      obtain ⟨i1, i2, i3, i4⟩ := identity_cone f as
      match z, w with
      | .inl x, .inl x' =>
        refine (e1 x as x').trans (Eq.trans ?_ (i1 x x').symm)
        exact congrFun (congrFun (congrFun (add_eq_of_eq_add h1) x) as) x'
      | .inl x, .inr y =>
        refine (e2 x as y).trans (Eq.trans ?_ (i2 x y).symm)
        have h3 : differential (comp c h) + comp f h + comp (h' + comp c g) f = 0 := by
          rw [differential_comp, dc, zero_comp, zero_add, ← dh, comp_add, comp_identity hc.1,
            add_comp, ← comp_assoc]
          have h4 : c + comp c (comp g f) + comp f h + (comp h' f + comp c (comp g f)) =
              c + (comp f h + comp h' f) + (comp c (comp g f) + comp c (comp g f)) := by abel
          rw [h4, hc', add_self, add_self, add_zero]
        exact congrFun (congrFun (congrFun h3 x) as) y
      | .inr y, .inl x =>
        exact (e3 y as x).trans ((congrFun (congrFun (congrFun dg y) as) x).trans (i3 y x).symm)
      | .inr y, .inr y' =>
        refine (e4 y as y').trans (Eq.trans ?_ (i4 y y').symm)
        have h3 : differential (h' + comp c g) + comp f g = identity Y := by
          rw [differential_add, differential_comp, dc, dg, zero_comp, comp_zero, add_zero, add_zero]
          exact add_eq_of_eq_add h2
        exact congrFun (congrFun (congrFun h3 y) as) y'
  · rintro ⟨f, hf, df, H, hH, dH⟩
    obtain ⟨h1, -, h3, h4⟩ := (isGradedMorphism_of_cone f H).1 hH
    obtain ⟨e1, -, e3, e4⟩ := differential_of_cone f H
    refine ⟨f, _, _, _, hf, by simpa using h3, h1, h4, df, ?_, ?_, ?_⟩
    · funext y as x
      exact (e3 y as x).symm.trans ((congrFun (congrFun (congrFun dH _) as) _).trans
        ((identity_cone f as).2.2.1 y x))
    · rw [add_comm]
      refine (add_eq_of_eq_add (funext fun x => funext fun as => funext fun x' => ?_)).symm
      rw [add_comm]
      exact ((identity_cone f as).1 x x').symm.trans
        ((congrFun (congrFun (congrFun dH _) as) _).symm.trans (e1 x as x'))
    · rw [add_comm]
      refine (add_eq_of_eq_add (funext fun y => funext fun as => funext fun y' => ?_)).symm
      rw [add_comm]
      exact ((identity_cone f as).2.2.2 y y').symm.trans
        ((congrFun (congrFun (congrFun dH _) as) _).symm.trans (e4 y as y'))

/-! ### Values without inputs -/

/-- The part of the differential which comes from the algebras, without inputs. -/
theorem boundary_nil (h : MapFamily X Y) (x y) :
    boundary h x [] y = SliceAlgebra.differential (h x [] y) := by
  have h1 : IsEmpty (Fin (([] : List (PureElement m₁ k₁ S₁)).length - 1)) := Fin.isEmpty
  have h2 : IsEmpty (Fin ([] : List (PureElement m₁ k₁ S₁)).length) := Fin.isEmpty
  rw [boundary, Finset.sum_of_isEmpty, Finset.sum_of_isEmpty, add_zero, add_zero]

/-- A composite without inputs. -/
theorem comp_nil (g : MapFamily Y Z) (f : MapFamily X Y) (x z) :
    comp g f x [] z = ∑ y, f x [] y * g y [] z :=
  (Finset.sum_range_succ _ _).trans (zero_add _)

/-- The differential of a morphism without inputs. -/
theorem differential_nil (h : MapFamily X Y) (x y) : differential h x [] y =
    ∑ z, X.op x [] z * h z [] y + ∑ z, h x [] z * Y.op z [] y +
      SliceAlgebra.differential (h x [] y) := by
  change boundary h x [] y + comp h X.op x [] y + comp Y.op h x [] y = _
  rw [boundary_nil, comp_nil, comp_nil, add_assoc, add_comm]

/-! ### Examples -/

/-- The bimodule without generators. -/
def noGenerators (m₂ k₂ : ℕ) (S₂ : Finset ℕ) (m₁ k₁ : ℕ) (S₁ : Finset ℕ) :
    DAOperations m₂ k₂ S₂ m₁ k₁ S₁ where
  Gen := Empty
  fintype := inferInstance
  left := Empty.elim
  right := Empty.elim
  maslov := Empty.elim
  alexander := Empty.elim
  op := fun x => x.elim

/-- A bimodule is homotopy equivalent to the one without generators exactly if its identity is
homotopic to zero. -/
theorem isHomotopyEquivalent_noGenerators_iff :
    IsHomotopyEquivalent W (Y := noGenerators m₂ k₂ S₂ m₁ k₁ S₁) gX Empty.elim ↔
      ∃ H : MapFamily X X, IsGradedMorphism W gX gX 1 H ∧ differential H = identity X := by
  have h0 : ∀ {d : ℤ} (h : MapFamily X (noGenerators m₂ k₂ S₂ m₁ k₁ S₁)),
      IsGradedMorphism W gX Empty.elim d h := fun h =>
    ⟨fun _ _ y => y.elim, fun _ _ y => y.elim, fun _ _ y => y.elim⟩
  have h1 : ∀ {Y : DAOperations m₂ k₂ S₂ m₁ k₁ S₁} {gY : Y.Gen → ℕ ⊕ ℕ → ℚ} {d : ℤ}
      (h : MapFamily (noGenerators m₂ k₂ S₂ m₁ k₁ S₁) Y), IsGradedMorphism W Empty.elim gY d h :=
    fun h => ⟨fun y => y.elim, fun y => y.elim, fun y => y.elim⟩
  have h2 : ∀ (g : MapFamily (noGenerators m₂ k₂ S₂ m₁ k₁ S₁) X) f,
      comp g f = (0 : MapFamily X X) := fun g f => funext fun x => funext fun as => funext fun z =>
    Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun y _ => y.elim
  constructor
  · rintro ⟨f, g, h, h', -, -, hh, -, -, -, h3, -⟩
    refine ⟨h, hh, ?_⟩
    rw [← add_eq_of_eq_add (h3.trans (add_comm _ _)), h2, add_zero]
  · rintro ⟨H, hH, dH⟩
    refine ⟨fun _ _ y => y.elim, fun y => y.elim, H, fun y => y.elim, h0 _, h1 _, hH, h1 _,
      funext fun x => funext fun as => funext fun y => y.elim, funext fun y => y.elim, ?_,
      funext fun y => y.elim⟩
    rw [h2, dH, add_self]

/-- **The cone of the identity** is homotopy equivalent to the bimodule without generators. -/
theorem isHomotopyEquivalent_cone_identity (hX : X.IsDABimodule) :
    IsHomotopyEquivalent W (X := cone (identity X)) (Y := noGenerators m₂ k₂ S₂ m₁ k₁ S₁)
      (Sum.elim gX gX) Empty.elim := by
  refine isHomotopyEquivalent_noGenerators_iff.2 ?_
  let H : MapFamily (cone (identity X)) (cone (identity X))
    | .inl _, _, _ => 0
    | .inr x, as, .inl x' => identity X x as x'
    | .inr _, _, .inr _ => 0
  have h0 : ∀ {d : ℤ}, IsGradedMorphism W gX gX d (0 : MapFamily X X) :=
    ⟨zero_mem _, fun _ _ _ _ => rfl, fun _ _ _ b hb => absurd (coeff_zero b) hb⟩
  obtain ⟨e1, e2, e3, e4⟩ := differential_of_cone (identity X) H
  refine ⟨H, (isGradedMorphism_of_cone (identity X) H).2 ⟨h0, h0, ?_, h0⟩, ?_⟩
  · exact isGradedMorphism_identity
  · funext z as w
    obtain ⟨i1, i2, i3, i4⟩ := identity_cone (identity X) as
    have h1 : differential (0 : MapFamily X X) + comp (identity X) (identity X) = identity X := by
      rw [differential_zero, zero_add, identity_comp identity_mem]
    match z, w with
    | .inl x, .inl x' =>
      exact (e1 x as x').trans ((congrFun (congrFun (congrFun h1 x) as) x').trans (i1 x x').symm)
    | .inl x, .inr y =>
      have h2 : differential (0 : MapFamily X X) + comp (identity X) (0 : MapFamily X X) +
          comp (0 : MapFamily X X) (identity X) = 0 := by
        rw [differential_zero, comp_zero, zero_comp, add_zero, add_zero]
      exact (e2 x as y).trans ((congrFun (congrFun (congrFun h2 x) as) y).trans (i2 x y).symm)
    | .inr y, .inl x =>
      exact (e3 y as x).trans
        ((congrFun (congrFun (congrFun (differential_identity hX) y) as) x).trans (i3 y x).symm)
    | .inr y, .inr y' =>
      exact (e4 y as y').trans ((congrFun (congrFun (congrFun h1 y) as) y').trans (i4 y y').symm)

/-- The only pure element without points is an idempotent. -/
theorem eq_idem (b : PureElement 0 0 ∅) : b = PureElement.idem b.left :=
  PureElement.ext rfl (Subtype.ext ((Finset.card_eq_zero.1 b.right.card).trans
    (Finset.card_eq_zero.1 b.left.card).symm)) (funext fun t => b.support t (by omega))
    (Finset.subset_empty.1 (by simpa using b.gens_subset))

/-- The bimodule of an empty diagram is not homotopy equivalent to the one without generators. -/
theorem not_isHomotopyEquivalent_empty (g : DAOperations.empty.Gen → ℕ ⊕ ℕ → ℚ) :
    ¬ IsHomotopyEquivalent W (Y := noGenerators 0 0 ∅ 0 0 ∅) g Empty.elim := by
  rw [isHomotopyEquivalent_noGenerators_iff]
  rintro ⟨H, hH, dH⟩
  have h1 : ∀ x y, H x [] y = 0 := fun x y => by
    refine toFinsupp.injective (Finsupp.ext fun b => ?_)
    by_contra hb
    have h2 := (hH.2.2 x [] y b hb).1
    rw [eq_idem b, (PureElement.idem_gradings _).1] at h2
    simp [DAOperations.empty] at h2
  let x : DAOperations.empty.Gen := (⟨∅, by decide⟩ : IdemState 0 0)
  have h2 := congrFun (congrFun (congrFun dH x) []) x
  rw [differential_nil, identity, if_pos ⟨rfl, rfl⟩] at h2
  simp only [h1, mul_zero, zero_mul, Finset.sum_const_zero, add_zero, map_zero] at h2
  exact idempotent_ne_zero _ h2.symm

/-! ### Type D structures -/

section TypeD

open BorderedFloer

variable {m k : ℕ} {S : Finset ℕ} {M N : DAOperations m k S 0 0 ∅} {gM : M.Gen → ℕ ⊕ ℕ → ℚ}
  {gN : N.Gen → ℕ ⊕ ℕ → ℚ}

/-- A graded morphism of type D structures has no inputs. -/
theorem apply_eq_zero_of_typeD {h : MapFamily M N} (hh : IsGradedMorphism W gM gN d h) (x y)
    {as : List (PureElement 0 0 ∅)} (has : as ≠ []) : h x as y = 0 := by
  obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil has
  exact hh.2.1 x _ y ⟨a.left, by rw [← eq_idem a]; exact List.mem_cons_self⟩

/-- The slice algebra over its ring of idempotents. -/
noncomputable def groundedSlice (m k : ℕ) (S : Finset ℕ) :
    GroundedDGA (SliceAlgebra m k S) (IdemState m k) where
  d := SliceAlgebra.differential
  d_d := SliceAlgebra.differential_differential
  d_mul := SliceAlgebra.differential_mul
  ι := idempotent
  ι_mul_ι s t := by
    rw [idempotent, idempotent, mul_def, mulHom_basisElem, SliceAlgebra.idem_mul]
    by_cases h : s = t
    · rw [if_pos h, if_pos (show s = (PureElement.idem (S := S) t).left from h), h]
      rfl
    · rw [if_neg h, if_neg (show s ≠ (PureElement.idem (S := S) t).left from h)]
      rfl
  sum_ι := rfl
  d_ι := differential_idem
  ι_ne_zero := idempotent_ne_zero

/-- A type DA bimodule whose incoming algebra is the field with two elements as a type D structure.
-/
noncomputable def typeD (hM : M.IsDABimodule) : TypeDStructure (groundedSlice m k S) where
  Gen := M.Gen
  decidableEq := Classical.decEq _
  idem := M.left
  δ := fun x y => M.op x [] y
  idem_mul_δ_mul_idem x y := (op_mem hM x [] y).2
  relation := by
    funext x y
    have h : 0 = boundary (X := M) (Y := M) M.op x [] y + comp (Y := M) M.op M.op x [] y :=
      (hM.structure_eq x [] y).symm.trans (congrFun (congrFun (congrFun (relation_eq M) x) []) y)
    rw [boundary_nil, comp_nil, add_comm] at h
    exact h.symm

/-- The values of a morphism without inputs. -/
def values (f : MapFamily X Y) : Matrix X.Gen Y.Gen (SliceAlgebra m₂ k₂ S₂) := fun x y => f x [] y

/-- Homotopy equivalent bimodules over the field with two elements are homotopy equivalent as type D
structures. -/
theorem isHomotopyEquivalent_typeD (hM : M.IsDABimodule) (hN : N.IsDABimodule)
    (h : IsHomotopyEquivalent W gM gN) : (typeD hM).IsHomotopyEquivalent (typeD hN) := by
  have key : ∀ {M N : DAOperations m k S 0 0 ∅} (hM : M.IsDABimodule) {f : MapFamily M N}
      {g : MapFamily N M} {l : MapFamily M M}, l ∈ morphisms M M →
      comp g f = identity M + differential l →
      TypeDStructure.IsHomotopic (typeD hM) (typeD hM) (values f * values g : Matrix M.Gen M.Gen _)
        (typeD hM).identity := by
    intro M N hM f g l hl h
    have h2 : ∀ x y : M.Gen, identity M x [] y = (typeD hM).identity x y := fun x y => by
      by_cases he : x = y
      · exact (if_pos ⟨rfl, he⟩).trans (if_pos he).symm
      · exact (if_neg fun h' => he h'.2).trans (if_neg he).symm
    have h3 : ∀ x y : M.Gen, ∑ z, f x [] z * g z [] y = (typeD hM).identity x y +
        (∑ z, M.op x [] z * l z [] y + ∑ z, l x [] z * M.op z [] y +
          SliceAlgebra.differential (l x [] y)) := fun x y => by
      rw [← comp_nil, h, Pi.add_apply, Pi.add_apply, Pi.add_apply, differential_nil, h2]
    refine ⟨values l, fun x y => (hl x [] y).2, ?_⟩
    funext x y
    exact sub_eq_of_eq_add' (h3 x y)
  obtain ⟨f, g, l, l', hf, hg, hl, hl', df, dg, h1, h2⟩ := h
  refine ⟨values f, values g, ⟨fun x y => (hf.1 x [] y).2, ?_⟩,
    ⟨fun x y => (hg.1 x [] y).2, ?_⟩, key hM hl.1 h1, key hN hl'.1 h2⟩
  · funext x y
    exact (differential_nil f x y).symm.trans (congrFun (congrFun (congrFun df x) []) y)
  · funext x y
    exact (differential_nil g x y).symm.trans (congrFun (congrFun (congrFun dg x) []) y)

end TypeD

end Published2.DABimodule.HomotopySanity
