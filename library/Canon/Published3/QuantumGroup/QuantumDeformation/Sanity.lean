/-
Tests for quantum deformations of representations.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample
import Canon.Published3.QuantumGroup.QuantumDeformation
import Canon.Published3.QuantumGroup.WeightRepBaseChange
import Canon.Published3.QuantumGroup.WeightRepTrivial
import Mathlib.Tactic

/-!
# Tests for quantum deformations

* The specialisation along a surjective ring homomorphism is unique up to isomorphism, and extension
  of scalars is one.
* A deformation has weight spaces of the same dimensions as the representation of the Lie algebra.
  At `q = 1` it is isomorphic to this representation.
* For `sl₂` the vector representation at `q` is a deformation of the vector representation at `1`,
  and not of the trivial one.
* A specialisation carries the parameter of the one quantum group to that of the other.
-/

namespace Published3.QuantumGroup.QuantumDeformationSanity

universe u

open _root_.QuantumGroup TensorProduct WeightRep

section General

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {A k : Type u} [CommRing A] [CommRing k] {p : Aˣ} {q : kˣ}
  {φ : A →+* k} {L : WeightRep D A p} {M M' : WeightRep D k q}

/-- Every vector is the sum of a vector of weight `x` and of vectors of other weights. -/
theorem exists_add_eq (L : WeightRep D A p) (x : X) (l : L.V) :
    ∃ l' ∈ L.weight x, ∃ r ∈ ⨆ (y) (_ : y ≠ x), L.weight y, l' + r = l := by
  have hl : l ∈ L.weight x ⊔ ⨆ (y) (_ : y ≠ x), L.weight y := by
    have h1 : (⨆ y, L.weight y) ≤ L.weight x ⊔ ⨆ (y) (_ : y ≠ x), L.weight y := iSup_le fun y => by
      by_cases hy : y = x
      · exact hy ▸ le_sup_left
      · exact le_sup_of_le_right (le_iSup₂_of_le y hy le_rfl)
    exact h1 (L.iSup_weight ▸ Submodule.mem_top)
  obtain ⟨l', hl', r, hr, e⟩ := Submodule.mem_sup.1 hl
  exact ⟨l', hl', r, hr, e⟩

/-- A semilinear map that respects the weights and is surjective is surjective on each weight
space. -/
theorem exists_mem_weight {π : L.V →ₛₗ[φ] M.V} (hπ : Function.Surjective π)
    (hw : ∀ x, ∀ v ∈ L.weight x, π v ∈ M.weight x) {x : X} {m : M.V} (hm : m ∈ M.weight x) :
    ∃ l ∈ L.weight x, π l = m := by
  obtain ⟨l, rfl⟩ := hπ m
  obtain ⟨l', hl', r, hr, rfl⟩ := exists_add_eq L x l
  have h1 : π r ∈ ⨆ (y) (_ : y ≠ x), M.weight y := by
    clear hm
    induction hr using Submodule.iSup_induction' with
    | mem y v hv =>
      by_cases hy : y = x
      · simp only [hy, ne_eq, not_true_eq_false, iSup_false, Submodule.mem_bot] at hv
        rw [hv, map_zero]
        exact zero_mem _
      · simp only [hy, ne_eq, not_false_eq_true, iSup_true] at hv
        exact Submodule.mem_iSup_of_mem y (Submodule.mem_iSup_of_mem hy (hw y v hv))
    | zero => exact (map_zero π).symm ▸ zero_mem _
    | add v w _ _ hv hw => exact (map_add π v w).symm ▸ add_mem hv hw
  have h2 : π r ∈ M.weight x := by
    have h3 := sub_mem hm (hw x l' hl')
    rwa [map_add, add_sub_cancel_left] at h3
  exact ⟨l', hl', by
    rw [map_add, Submodule.disjoint_def.1 (M.iSupIndep_weight x) _ h2 h1, add_zero]⟩

variable [RingHomSurjective φ]

open CategoryTheory

/-- The specialisation maps to every other one. -/
theorem exists_hom {π : L.V →ₛₗ[φ] M.V} (hπ : Function.Surjective π)
    (hk : ∀ v, π v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule A L.V))
    (hE : ∀ i v, π (L.E i v) = M.E i (π v)) (hF : ∀ i v, π (L.F i v) = M.F i (π v))
    (hw : ∀ x, ∀ v ∈ L.weight x, π v ∈ M.weight x) {π' : L.V →ₛₗ[φ] M'.V}
    (hk' : ∀ v, π' v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule A L.V))
    (hE' : ∀ i v, π' (L.E i v) = M'.E i (π' v)) (hF' : ∀ i v, π' (L.F i v) = M'.F i (π' v))
    (hw' : ∀ x, ∀ v ∈ L.weight x, π' v ∈ M'.weight x) : ∃ f : M ⟶ M', ∀ v, f.1 (π v) = π' v := by
  have h1 : ∀ l, π' (Function.surjInv hπ (π l)) = π' l := fun l => by
    rw [← sub_eq_zero, ← map_sub, hk', ← hk, map_sub, Function.surjInv_eq hπ, sub_self]
  let f : M.V →ₗ[k] M'.V :=
    { toFun := fun m => π' (Function.surjInv hπ m)
      map_add' := fun m n => by
        obtain ⟨l, rfl⟩ := hπ m
        obtain ⟨l', rfl⟩ := hπ n
        rw [← map_add, h1, h1, h1, map_add]
      map_smul' := fun c m => by
        obtain ⟨l, rfl⟩ := hπ m
        obtain ⟨a, rfl⟩ := RingHomSurjective.is_surjective (σ := φ) c
        rw [← map_smulₛₗ, h1, h1, map_smulₛₗ]
        rfl }
  refine ⟨⟨f, fun i => LinearMap.ext fun m => ?_, fun i => LinearMap.ext fun m => ?_,
    fun x m hm => ?_⟩, h1⟩
  · obtain ⟨l, rfl⟩ := hπ m
    change π' (Function.surjInv hπ (M.E i (π l))) = M'.E i (π' (Function.surjInv hπ (π l)))
    rw [← hE, h1, h1, hE']
  · obtain ⟨l, rfl⟩ := hπ m
    change π' (Function.surjInv hπ (M.F i (π l))) = M'.F i (π' (Function.surjInv hπ (π l)))
    rw [← hF, h1, h1, hF']
  · obtain ⟨l, hl, rfl⟩ := exists_mem_weight hπ hw hm
    exact (h1 l).symm ▸ hw' x l hl

/-- The specialisation is unique up to isomorphism. -/
theorem nonempty_iso_of_isSpecialization (hM : L.IsSpecialization φ M)
    (hM' : L.IsSpecialization φ M') : Nonempty (M ≅ M') := by
  obtain ⟨-, π, h1, h2, h3, h4, h5⟩ := hM
  obtain ⟨-, π', h1', h2', h3', h4', h5'⟩ := hM'
  obtain ⟨f, hf⟩ := exists_hom h1 h2 h3 h4 h5 h2' h3' h4' h5'
  obtain ⟨g, hg⟩ := exists_hom h1' h2' h3' h4' h5' h2 h3 h4 h5
  refine ⟨⟨f, g, hom_ext (LinearMap.ext fun m => ?_), hom_ext (LinearMap.ext fun m => ?_)⟩⟩
  · obtain ⟨l, rfl⟩ := h1 m
    exact (congrArg g.1 (hf l)).trans (hg l)
  · obtain ⟨l, rfl⟩ := h1' m
    exact (congrArg f.1 (hg l)).trans (hf l)

/-- A basis of a weight space of `L` gives a basis of the weight space of the specialisation. -/
theorem nonempty_basis_weight (hM : L.IsSpecialization φ M) {x : X} {ι : Type*}
    (b : Module.Basis ι A (L.weight x)) : Nonempty (Module.Basis ι k (M.weight x)) := by
  obtain ⟨-, π, h1, h2, -, -, h5⟩ := hM
  have hc : IsCompl (L.weight x) (⨆ (y) (_ : y ≠ x), L.weight y) :=
    ⟨L.iSupIndep_weight x, codisjoint_iff.2 (eq_top_iff.2 fun l _ => by
      obtain ⟨l', hl', r, hr, rfl⟩ := exists_add_eq L x l
      exact add_mem (Submodule.mem_sup_left hl') (Submodule.mem_sup_right hr))⟩
  have key : ∀ v : L.weight x, π v = 0 → ∀ i, φ (b.repr v i) = 0 := fun v hv i => by
    have h3 : ∀ w ∈ RingHom.ker φ • (⊤ : Submodule A L.V),
        φ (b.repr (Submodule.projectionOnto _ _ hc w) i) = 0 := fun w hw => by
      induction hw using Submodule.smul_induction_on' with
      | smul a ha w _ =>
        rw [map_smul, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
          RingHom.mem_ker.1 ha, zero_mul]
      | add w _ w' _ hw hw' => rw [map_add, map_add, Finsupp.add_apply, map_add, hw, hw', add_zero]
    have h4 := h3 v ((h2 v).1 hv)
    rwa [Submodule.projectionOnto_apply_left] at h4
  let ρ : L.weight x →ₛₗ[φ] M.weight x :=
    (π.domRestrict (L.weight x)).codRestrict (M.weight x) fun v => h5 x v v.2
  refine ⟨Module.Basis.mk (v := ρ ∘ b) ?_ ?_⟩
  · rw [linearIndependent_iff']
    intro s c hs i hi
    have h6 : ∀ i, φ (Function.surjInv (RingHomSurjective.is_surjective (σ := φ)) (c i)) = c i :=
      fun i => Function.surjInv_eq _ _
    have h7 := key (∑ j ∈ s,
      Function.surjInv (RingHomSurjective.is_surjective (σ := φ)) (c j) • b j) (by
        have h8 : ρ (∑ j ∈ s,
            Function.surjInv (RingHomSurjective.is_surjective (σ := φ)) (c j) • b j) = 0 := by
          simpa [h6] using hs
        exact congrArg Subtype.val h8) i
    classical
    simpa [Finsupp.single_apply, hi, h6] using h7
  · rintro ⟨_, hm⟩ -
    obtain ⟨l, hl, rfl⟩ := exists_mem_weight h1 h5 hm
    have h6 : (⟨l, hl⟩ : L.weight x) ∈ Submodule.span A (Set.range b) :=
      b.span_eq ▸ Submodule.mem_top
    have h7 : ∀ l ∈ Submodule.span A (Set.range b), ρ l ∈ Submodule.span k (Set.range (ρ ∘ b)) :=
      fun l hl => by
      induction hl using Submodule.span_induction with
      | mem l hl =>
        obtain ⟨i, rfl⟩ := hl
        exact Submodule.subset_span ⟨i, rfl⟩
      | zero => exact (map_zero ρ).symm ▸ zero_mem _
      | add v w _ _ hv hw => exact (map_add ρ v w).symm ▸ add_mem hv hw
      | smul a v _ hv => exact (map_smulₛₗ ρ a v).symm ▸ Submodule.smul_mem _ _ hv
    exact h7 _ h6

/-- The extension of scalars along a surjective ring homomorphism is a specialisation. -/
theorem isSpecialization_baseChange [Algebra A k] [RingHomSurjective (algebraMap A k)] :
    L.IsSpecialization (algebraMap A k) (L.baseChange k) := by
  let π : L.V →ₛₗ[algebraMap A k] k ⊗[A] L.V :=
    { toFun := fun v => 1 ⊗ₜ v
      map_add' := fun v w => TensorProduct.tmul_add _ _ _
      map_smul' := fun a v => by
        rw [TensorProduct.tmul_smul, algebraMap_smul] }
  refine ⟨rfl, π, fun m => ?_, fun v => ?_, fun i v => rfl, fun i v => rfl,
    fun x v hv => Submodule.tmul_mem_baseChange_of_mem _ hv⟩
  · have h1 : ∀ m : k ⊗[A] L.V, ∃ v, π v = m := fun m => by
      induction m using TensorProduct.induction_on with
      | zero => exact ⟨0, map_zero π⟩
      | tmul c v =>
        obtain ⟨a, rfl⟩ := RingHomSurjective.is_surjective (σ := algebraMap A k) c
        refine ⟨a • v, ?_⟩
        change (1 : k) ⊗ₜ[A] (a • v) = _
        rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      | add m n hm hn =>
        obtain ⟨v, rfl⟩ := hm
        obtain ⟨w, rfl⟩ := hn
        exact ⟨v + w, map_add π v w⟩
    exact h1 m
  · let e : (A ⧸ RingHom.ker (algebraMap A k)) ≃ₐ[A] k :=
      Ideal.quotientKerAlgEquivOfSurjective (f := Algebra.ofId A k)
        (RingHomSurjective.is_surjective (σ := algebraMap A k))
    have h2 : (TensorProduct.congr e.toLinearEquiv (LinearEquiv.refl A L.V)) (1 ⊗ₜ v) =
        (1 : k) ⊗ₜ[A] v := by
      rw [TensorProduct.congr_tmul]
      exact congrArg (· ⊗ₜ[A] v) (map_one e)
    change (1 : k) ⊗ₜ[A] v = 0 ↔ _
    rw [← h2, LinearEquiv.map_eq_zero_iff, ← LinearMap.ker_tensorProductMk]
    rfl

end General

section Field

variable {I : Type*} {C : CartanDatum I} {X : Type*} [AddCommGroup X] {α : I → X} {h : I → X →+ ℤ}
  {D : ∀ i j, h i (α j) = C.cartan i j} {k : Type u} [Field k] {q : kˣ}

/-- The weight spaces of a deformation have the same dimensions as those of the representation of
the Lie algebra. -/
theorem finrank_weight_eq {M : WeightRep D k q} {V : WeightRep D k 1}
    (hM : IsQuantumDeformation M V) (x : X) :
    Module.finrank k (M.weight x) = Module.finrank k (V.weight x) := by
  obtain ⟨L, hL, h1, h2⟩ := hM
  have := hL x
  obtain ⟨b⟩ := nonempty_basis_weight h1 (Module.Free.chooseBasis _ (L.weight x))
  obtain ⟨b'⟩ := nonempty_basis_weight h2 (Module.Free.chooseBasis _ (L.weight x))
  rw [Module.finrank_eq_nat_card_basis b, Module.finrank_eq_nat_card_basis b']

open CategoryTheory in
/-- At `q = 1` a representation has no deformation apart from itself. -/
theorem nonempty_iso_of_isQuantumDeformation {V V' : WeightRep D k 1}
    (hV : IsQuantumDeformation V' V) : Nonempty (V' ≅ V) := by
  obtain ⟨L, -, h1, h2⟩ := hV
  exact nonempty_iso_of_isSpecialization h1 h2

end Field

section SlTwo

/-- The vector representation of quantum `sl₂` specialises to the vector representation. -/
theorem isSpecialization_vectorRep {A k : Type u} [CommRing A] [CommRing k] {p : Aˣ} {q : kˣ}
    (φ : A →+* k) [RingHomSurjective φ] (hpq : φ p = q) :
    (vectorRep A p).IsSpecialization φ (vectorRep k q) := by
  let π : (Fin 2 → A) →ₛₗ[φ] (Fin 2 → k) :=
    { toFun := fun v j => φ (v j)
      map_add' := fun v w => funext fun j => map_add φ _ _
      map_smul' := fun a v => funext fun j => map_mul φ _ _ }
  have hk : ∀ v : Fin 2 → A,
      π v = 0 ↔ v ∈ RingHom.ker φ • (⊤ : Submodule A (Fin 2 → A)) := fun v => by
    constructor
    · intro hv
      have h1 : ∀ j, v j ∈ RingHom.ker φ := fun j => RingHom.mem_ker.2 (congrFun hv j)
      have h2 : v = v 0 • (![1, 0] : Fin 2 → A) + v 1 • (![0, 1] : Fin 2 → A) := by
        funext j
        fin_cases j <;> simp
      rw [h2]
      exact add_mem (Submodule.smul_mem_smul (h1 0) Submodule.mem_top)
        (Submodule.smul_mem_smul (h1 1) Submodule.mem_top)
    · intro hv
      induction hv using Submodule.smul_induction_on' with
      | smul a ha w _ => rw [map_smulₛₗ, RingHom.mem_ker.1 ha, zero_smul]
      | add w _ w' _ hw hw' => rw [map_add, hw, hw', add_zero]
  refine ⟨hpq, π, fun m => ?_, hk, fun i v => ?_, fun i v => ?_, fun x v hv => ?_⟩
  · exact ⟨fun j => Function.surjInv (RingHomSurjective.is_surjective (σ := φ)) (m j),
      funext fun j => Function.surjInv_eq _ _⟩
  · refine (congrArg π (vectorRep_E A p i v)).trans (Eq.trans ?_ (vectorRep_E k q i (π v)).symm)
    funext j
    fin_cases j
    · rfl
    · exact map_zero φ
  · refine (congrArg π (vectorRep_F A p i v)).trans (Eq.trans ?_ (vectorRep_F k q i (π v)).symm)
    funext j
    fin_cases j
    · exact map_zero φ
    · rfl
  · exact fun j hj => (congrArg φ (hv j hj)).trans (map_zero φ)

/-- The vectors with coordinates in a fibre of a function are the functions on the fibre. -/
theorem free_coordDegree (k : Type*) [CommRing k] {ι Λ : Type*} [Finite ι] (f : ι → Λ) (x : Λ) :
    Module.Free k (coordDegree k f x) := by
  classical
  let e : ({j // f j = x} → k) ≃ₗ[k] coordDegree k f x :=
    { toFun := fun w => ⟨fun j => if h : f j = x then w ⟨j, h⟩ else 0, fun j hj => dif_neg hj⟩
      map_add' := fun v w => Subtype.ext (funext fun j => by
        by_cases h : f j = x <;> simp [h])
      map_smul' := fun a w => Subtype.ext (funext fun j => by
        by_cases h : f j = x <;> simp [h])
      invFun := fun v j => v.1 j
      left_inv := fun w => funext fun j => dif_pos j.2
      right_inv := fun v => Subtype.ext (funext fun j => by
        by_cases h : f j = x
        · exact dif_pos h
        · exact (dif_neg h).trans (v.2 j h).symm) }
  exact Module.Free.of_equiv e

/-- The vector representation of quantum `sl₂` is a deformation of that of `sl₂`. -/
theorem isQuantumDeformation_vectorRep (k : Type u) [Field k] (q : kˣ) :
    IsQuantumDeformation (vectorRep k q) (vectorRep k 1) :=
  ⟨vectorRep _ _, free_coordDegree _ _, isSpecialization_vectorRep _ (by simp),
    isSpecialization_vectorRep _ (by simp)⟩

/-- The trivial representation at the parameter `3` is not a specialisation of the trivial
representation at the parameter `2` over the same field. -/
theorem not_isSpecialization_trivial :
    ¬ (WeightRep.trivial slTwo_pairing ℚ (Units.mk0 2 two_ne_zero)).IsSpecialization (RingHom.id ℚ)
      (WeightRep.trivial slTwo_pairing ℚ (Units.mk0 3 three_ne_zero)) := by
  rintro ⟨h, -⟩
  norm_num at h

/-- The vector representation is not a deformation of the trivial one. -/
theorem not_isQuantumDeformation_trivial {k : Type u} [Field k] (q : kˣ) :
    ¬ IsQuantumDeformation (vectorRep k q) (WeightRep.trivial slTwo_pairing k 1) := by
  intro h
  have h1 := finrank_weight_eq h 1
  have h2 : (WeightRep.trivial slTwo_pairing k 1).weight 1 = ⊥ :=
    singleDegree_of_ne k k one_ne_zero
  have h3 : Module.Finite k (vectorRep k q).V := inferInstanceAs (Module.Finite k (Fin 2 → k))
  rw [h2, finrank_bot, Submodule.finrank_eq_zero] at h1
  have h4 : (![1, 0] : Fin 2 → k) ∈ (vectorRep k q).weight 1 :=
    (mem_vectorRep_weight k q).2 ⟨fun h => absurd rfl h, fun _ => rfl⟩
  rw [h1] at h4
  have h5 : (![1, 0] : Fin 2 → k) = 0 := h4
  exact one_ne_zero (congrFun h5 0)

end SlTwo

end Published3.QuantumGroup.QuantumDeformationSanity
