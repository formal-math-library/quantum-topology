/-
Tests for the horizontal roots of a Coxeter element.
-/
import Canon.GarsideBaxter.CoxeterInterval
import Canon.Lemmas.GarsideBaxter.Artin.Affine.RootClasses
import Canon.Lemmas.Links3.Coxeter.HorizontalRoot
import Canon.Lemmas.Links3.Coxeter.TypeAffineA2
import Canon.Published3.Coxeter.BilinearForm.Sanity
import Canon.Published3.Coxeter.EulerForm.Sanity
import Canon.Published3.Coxeter.HorizontalRoot
import Canon.Published3.Coxeter.Root.Sanity

/-!
# Tests for the horizontal roots of a Coxeter element

* The horizontal roots form a root system, on which the Coxeter element acts.
* A root that some power of the Coxeter element fixes is horizontal.
* For an irreducible affine group the axis is a line, and the horizontal roots are the finitely many
  roots of defect `0`.
* A finite Coxeter group has no axis, and all its roots satisfy the condition.
* Type `Ã₁`, the infinite dihedral group: there are no horizontal roots.
* Type `Ã₂`: the direction of the axis, the horizontal roots, which are two opposite vectors, the
  roots of the horizontal reflections, and the two simple ones, which the Coxeter element exchanges.
-/

namespace Published3.Coxeter.HorizontalRootSanity

open CoxeterMatrix.TitsConeSanity RootSanity

variable {B : Type*} [Fintype B] [DecidableEq B] (M : CoxeterMatrix B)

/-! ### The bilinear form -/

theorem form_comm (u v : B → ℝ) : bilinearForm M u v = bilinearForm M v u :=
  BilinearFormSanity.bilinearForm_comm M u v

theorem form_map (w : M.Group) (u v : B → ℝ) :
    bilinearForm M (M.titsRepresentation w u) (M.titsRepresentation w v) = bilinearForm M u v :=
  BilinearFormSanity.bilinearForm_titsRepresentation M w u v

omit [DecidableEq B] in
theorem map_inv_map (w : M.Group) (v : B → ℝ) :
    M.titsRepresentation w⁻¹ (M.titsRepresentation w v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply]

omit [DecidableEq B] in
theorem map_map_inv (w : M.Group) (v : B → ℝ) :
    M.titsRepresentation w (M.titsRepresentation w⁻¹ v) = v := by
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply]

/-- The group preserves the radical of the form. -/
theorem form_map_eq_zero (w : M.Group) {v : B → ℝ} (h : bilinearForm M v = 0) :
    bilinearForm M (M.titsRepresentation w v) = 0 := by
  refine LinearMap.ext fun u => ?_
  rw [← map_map_inv M w u, form_map, h]
  rfl

/-- The vectors in the direction of the axis are those that `w` fixes modulo the radical. -/
theorem mem_axisDirection {w : M.Group} {v : B → ℝ} :
    v ∈ axisDirection M w ↔ bilinearForm M (M.titsRepresentation w v - v) = 0 :=
  Iff.rfl

/-! ### The root system of the horizontal roots -/

/-- The root `(α, ·)` of the Euclidean space is horizontal exactly when the reflection of `α` is. -/
theorem mem_iff {w : M.Group} {α : B → ℝ} (hα : α ∈ rootSystem M) :
    bilinearForm M α ∈ horizontalRootSystem M w ↔
      ∀ v ∈ axisDirection M w, bilinearForm M v α = 0 :=
  ⟨fun h => ((mem_rootsAlong_horizontalRootSystem M).1 ⟨hα, h⟩).2, fun h =>
    ((mem_rootsAlong_horizontalRootSystem M).2 ⟨hα, h⟩).2⟩

/-- The opposite of a horizontal root is horizontal. -/
theorem neg_mem {w : M.Group} {x : Module.Dual ℝ (B → ℝ)} (h : x ∈ horizontalRootSystem M w) :
    -x ∈ horizontalRootSystem M w := by
  obtain ⟨⟨α, hα, rfl⟩, h⟩ := h
  exact ⟨⟨-α, neg_mem_rootSystem M hα, map_neg _ α⟩, fun v hv => by
    rw [LinearMap.neg_apply, h v hv, neg_zero]⟩

/-- An element `g` of the group carries the horizontal roots of `w` to those of `g w g⁻¹`. -/
theorem conj_mem {w : M.Group} {x : Module.Dual ℝ (B → ℝ)} (h : x ∈ horizontalRootSystem M w)
    (g : M.Group) : x ∘ₗ M.titsRepresentation g⁻¹ ∈ horizontalRootSystem M (g * w * g⁻¹) := by
  obtain ⟨⟨α, ⟨u, s, rfl⟩, rfl⟩, h2⟩ := h
  refine ⟨⟨M.titsRepresentation g (root M u s), ⟨g * u, s, root_mul M g u s⟩,
    LinearMap.ext fun v => ?_⟩, fun v hv => h2 _ ?_⟩
  · rw [← map_map_inv M g v, form_map, map_map_inv, LinearMap.comp_apply]
  · have h3 := form_map_eq_zero M g⁻¹ ((mem_axisDirection M).1 hv)
    rw [map_sub, ← Module.End.mul_apply, ← map_mul] at h3
    rwa [mem_axisDirection, ← Module.End.mul_apply, ← map_mul,
      show w * g⁻¹ = g⁻¹ * (g * w * g⁻¹) by group]

/-- The Coxeter element permutes its horizontal roots. -/
theorem map_mem {w : M.Group} {x : Module.Dual ℝ (B → ℝ)} (h : x ∈ horizontalRootSystem M w) :
    x ∘ₗ M.titsRepresentation w⁻¹ ∈ horizontalRootSystem M w := by
  simpa using conj_mem M h w

/-- The horizontal roots form a root system: the reflection of a horizontal root `(α, ·)` permutes
them. -/
theorem reflection_mem {w : M.Group} {α : B → ℝ} {y : Module.Dual ℝ (B → ℝ)}
    (hα : α ∈ rootsAlong M (horizontalRootSystem M w)) (hy : y ∈ horizontalRootSystem M w) :
    y - (2 * y α) • bilinearForm M α ∈ horizontalRootSystem M w := by
  obtain ⟨⟨β, hβ, rfl⟩, h⟩ := hy
  refine ⟨⟨M.titsRepresentation (reflection M α) β, map_mem_rootSystem _ hβ, ?_⟩, fun v hv => ?_⟩
  · rw [BilinearFormSanity.reflection_apply M hα.1, map_sub, map_smul, form_comm]
  · rw [LinearMap.sub_apply, LinearMap.smul_apply, h v hv, hα.2.2 v hv, smul_zero, sub_zero]

/-! ### Coxeter elements -/

/-- Twice the form is the Euler form and its transpose. -/
theorem two_mul_form {l : List B} (hl : ∀ s, s ∈ l) (x y : B → ℝ) :
    eulerForm M l x y + eulerForm M l y x = 2 * bilinearForm M x y := by
  rw [EulerFormSanity.eulerForm_add_flip M hl, bilinearForm_apply, Matrix.toBilin'_apply,
    mul_div_cancel₀ _ two_ne_zero]
  exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun t _ => by ring

/-- The vectors that a Coxeter element fixes form the radical of the form. -/
theorem form_eq_zero_of_map_eq {w : M.Group}
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w) {v : B → ℝ}
    (h : M.titsRepresentation w v = v) : bilinearForm M v = 0 := by
  obtain ⟨l, hl, hl', rfl⟩ := hw
  refine LinearMap.ext fun x => ?_
  have h1 := EulerFormSanity.eulerForm_coxeter M hl hl' v x
  have h2 := two_mul_form M hl' v x
  rw [h] at h1
  rw [LinearMap.zero_apply]
  linarith

/-- **Periodic roots.** A root that a positive power of the Coxeter element fixes is horizontal. -/
theorem mem_of_pow {w : M.Group} (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w)
    {α : B → ℝ} (hα : α ∈ rootSystem M) {k : ℕ} (hk : 0 < k)
    (h : M.titsRepresentation (w ^ k) α = α) : bilinearForm M α ∈ horizontalRootSystem M w := by
  refine (mem_iff M hα).2 fun v hv => ?_
  have h1 : ∀ u : B → ℝ, bilinearForm M v (M.titsRepresentation w u) = bilinearForm M v u :=
    fun u => by
      rw [← form_map M w v u, ← sub_eq_zero, ← LinearMap.sub_apply, ← map_sub, ← neg_sub, map_neg,
        (mem_axisDirection M).1 hv, neg_zero, LinearMap.zero_apply]
  have h2 : ∀ j : ℕ, bilinearForm M v (M.titsRepresentation (w ^ j) α) = bilinearForm M v α := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', map_mul, Module.End.mul_apply, h1, ih]
  have h3 : M.titsRepresentation w (∑ j ∈ Finset.range k, M.titsRepresentation (w ^ j) α) =
      ∑ j ∈ Finset.range k, M.titsRepresentation (w ^ j) α := by
    rw [map_sum, ← add_right_inj (M.titsRepresentation (w ^ 0) α)]
    simp_rw [← Module.End.mul_apply, ← map_mul, ← pow_succ']
    rw [add_comm, ← Finset.sum_range_succ' fun j => M.titsRepresentation (w ^ j) α,
      Finset.sum_range_succ, h, add_comm, pow_zero, map_one, Module.End.one_apply]
  have h4 := LinearMap.congr_fun (form_eq_zero_of_map_eq M hw h3) v
  rw [form_comm, map_sum, Finset.sum_congr rfl fun j _ => h2 j, Finset.sum_const,
    Finset.card_range, LinearMap.zero_apply, nsmul_eq_mul] at h4
  exact (mul_eq_zero.1 h4).resolve_left (Nat.cast_ne_zero.2 hk.ne')

/-- **Finite groups.** For a form without a radical, as that of a finite Coxeter group, a Coxeter
element has no axis, and all roots satisfy the condition. -/
theorem eq_rootSystem_of_nondegenerate {w : M.Group}
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w)
    (hM : ∀ v : B → ℝ, bilinearForm M v = 0 → v = 0) :
    horizontalRootSystem M w = bilinearForm M '' rootSystem M := by
  refine Set.Subset.antisymm (fun x h => h.1) ?_
  rintro _ ⟨α, hα, rfl⟩
  refine (mem_iff M hα).2 fun v hv => ?_
  rw [mem_axisDirection] at hv
  rw [form_eq_zero_of_map_eq M hw (sub_eq_zero.1 (hM _ hv)), LinearMap.zero_apply]

/-! ### Irreducible affine groups -/

/-- For an irreducible affine group the radical of the form is the line of any of its nonzero
vectors `δ`. -/
theorem form_eq_zero_iff (hM : M.IsIrreducibleAffine) {δ : B → ℝ} (hδ : δ ≠ 0)
    (hδ' : bilinearForm M δ = 0) (v : B → ℝ) : bilinearForm M v = 0 ↔ ∃ t : ℝ, v = t • δ := by
  have h : ∀ v : B → ℝ, bilinearForm M v = 0 → ∃ a : ℝ, a • GarsideBaxter.nullVector M = v :=
    fun v hv => by
      rw [← Submodule.mem_span_singleton, ← GarsideBaxter.ker_cartanForm_eq_span_nullVector hM,
        LinearMap.mem_ker]
      refine LinearMap.ext fun u => ?_
      have := LinearMap.congr_fun hv u
      rw [BilinearFormSanity.bilinearForm_eq, LinearMap.zero_apply] at this
      rw [LinearMap.zero_apply]
      linarith
  constructor
  · intro hv
    obtain ⟨a, rfl⟩ := h v hv
    obtain ⟨b, rfl⟩ := h δ hδ'
    have hb : b ≠ 0 := fun h => hδ (by rw [h, zero_smul])
    exact ⟨a / b, by rw [smul_smul, div_mul_cancel₀ _ hb]⟩
  · rintro ⟨t, rfl⟩
    rw [map_smul, hδ', smul_zero]

variable {l : List B}

/-- For an irreducible affine group with the Coxeter element `c` and a nonzero vector `δ` in the
radical of the form, the vector `δ` is `c v - v` for some `v`: on the Euclidean space the Coxeter
element is not the identity in the direction of its axis, but a translation. -/
theorem exists_map_sub_eq (hM : M.IsIrreducibleAffine) (hl : l.Nodup) (hl' : ∀ s, s ∈ l)
    {δ : B → ℝ} (hδ : δ ≠ 0) (hδ' : bilinearForm M δ = 0) :
    ∃ v, M.titsRepresentation (M.toCoxeterSystem.wordProd l) v - v = δ := by
  have hrad := form_eq_zero_iff M hM hδ hδ'
  set c := M.titsRepresentation (M.toCoxeterSystem.wordProd l)
  have h1 : ∀ x, eulerForm M l δ x + eulerForm M l x δ = 0 := fun x => by
    rw [two_mul_form M hl', hδ', LinearMap.zero_apply, mul_zero]
  have h2 : LinearMap.range (c - 1) = LinearMap.ker ((eulerForm M l).flip δ) := by
    have hT : LinearMap.ker (c - 1) ≤ Submodule.span ℝ {δ} := fun v hv => by
      obtain ⟨t, rfl⟩ := (hrad v).1 (form_eq_zero_of_map_eq M ⟨l, hl, hl', rfl⟩
        (sub_eq_zero.1 (LinearMap.mem_ker.1 hv)))
      exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self δ)
    have hD : LinearMap.range ((eulerForm M l).flip δ) ≠ ⊥ := fun h => hδ <| funext fun s =>
      (EulerFormSanity.eulerForm_projectiveRoot M hl hl' δ s).symm.trans
        (LinearMap.congr_fun (LinearMap.range_eq_bot.1 h) (projectiveRoot M l s))
    refine Submodule.eq_of_le_of_finrank_le ?_ ?_
    · rintro _ ⟨v, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, map_sub, LinearMap.BilinForm.flip_apply,
        LinearMap.BilinForm.flip_apply, EulerFormSanity.eulerForm_coxeter M hl hl',
        Module.End.one_apply]
      linarith [h1 v]
    · have e1 := LinearMap.finrank_range_add_finrank_ker (c - 1)
      have e2 := LinearMap.finrank_range_add_finrank_ker ((eulerForm M l).flip δ)
      have e3 := (Submodule.finrank_mono hT).trans_eq (finrank_span_singleton hδ)
      have e4 := Submodule.one_le_finrank_iff.2 hD
      omega
  have h3 : δ ∈ LinearMap.range (c - 1) := by
    rw [h2, LinearMap.mem_ker, LinearMap.BilinForm.flip_apply]
    linarith [h1 δ]
  exact h3

/-- **The axis is a line.** For a Coxeter element of an irreducible affine group the direction of
the axis is spanned by a vector `δ` of the radical and one more vector. -/
theorem finrank_axisDirection (hM : M.IsIrreducibleAffine) {w : M.Group}
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w) :
    Module.finrank ℝ (axisDirection M w) = 2 := by
  obtain ⟨l, hl, hl', rfl⟩ := hw
  obtain ⟨s⟩ := hM.1.nonempty
  have hδ : GarsideBaxter.nullVector M ≠ 0 := fun h =>
    (GarsideBaxter.nullVector_pos hM s).ne' (congrFun h s)
  have hδ' : bilinearForm M (GarsideBaxter.nullVector M) = 0 := LinearMap.ext fun u => by
    rw [BilinearFormSanity.bilinearForm_eq, GarsideBaxter.cartanForm_nullVector_left, mul_zero]
    rfl
  obtain ⟨v, hv⟩ := exists_map_sub_eq M hM hl hl' hδ hδ'
  have hfix := GarsideBaxter.titsRepresentation_nullVector (M := M) (M.toCoxeterSystem.wordProd l)
  generalize GarsideBaxter.nullVector M = δ at hδ hδ' hv hfix
  have h1 : LinearIndependent ℝ ![v, δ] := LinearIndependent.pair_iff.2 fun a b h => by
    have h2 := congrArg (M.titsRepresentation (M.toCoxeterSystem.wordProd l)) h
    rw [map_add, map_smul, map_smul, hfix, map_zero, ← h, ← sub_eq_zero, add_sub_add_right_eq_sub,
      ← smul_sub, hv, smul_eq_zero] at h2
    have ha := h2.resolve_right hδ
    rw [ha, zero_smul, zero_add, smul_eq_zero] at h
    exact ⟨ha, h.resolve_right hδ⟩
  have h2 : axisDirection M (M.toCoxeterSystem.wordProd l) =
      Submodule.span ℝ (Set.range ![v, δ]) := by
    refine le_antisymm (fun x hx => ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨t, ht⟩ := (form_eq_zero_iff M hM hδ hδ' _).1 ((mem_axisDirection M).1 hx)
      have h3 : M.titsRepresentation (M.toCoxeterSystem.wordProd l) (x - t • v) = x - t • v := by
        rw [map_sub, map_smul, ← sub_eq_zero, sub_sub_sub_comm, ht, ← smul_sub, hv, sub_self]
      obtain ⟨a, ha⟩ := (form_eq_zero_iff M hM hδ hδ' _).1
        (form_eq_zero_of_map_eq M ⟨l, hl, hl', rfl⟩ h3)
      rw [← sub_add_cancel x (t • v), ha]
      exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))
        (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    · rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact (congrArg (bilinearForm M) hv).trans hδ'
      · refine (congrArg (bilinearForm M) ?_).trans (map_zero _)
        exact sub_eq_zero.2 hfix
  rw [h2, finrank_span_eq_card h1, Fintype.card_fin]

/-- **The defect.** Let `δ` be a nonzero vector in the radical of the form of an irreducible affine
group, and let `E` be the Euler form of the Coxeter element `c`.  A root `α` is horizontal if and
only if its defect `E (δ, α)` vanishes. -/
theorem mem_iff_eulerForm_eq_zero (hM : M.IsIrreducibleAffine) (hl : l.Nodup)
    (hl' : ∀ s, s ∈ l) {δ : B → ℝ} (hδ : δ ≠ 0) (hδ' : bilinearForm M δ = 0) {α : B → ℝ}
    (hα : α ∈ rootSystem M) : bilinearForm M α ∈
      horizontalRootSystem M (M.toCoxeterSystem.wordProd l) ↔ eulerForm M l δ α = 0 := by
  rw [mem_iff M hα]
  have h1 : ∀ (v : B → ℝ) (t : ℝ),
      M.titsRepresentation (M.toCoxeterSystem.wordProd l) v - v = t • δ →
      2 * bilinearForm M v α = -t * eulerForm M l δ α := by
    intro v t h
    have h2 := EulerFormSanity.eulerForm_coxeter M hl hl' v α
    rw [← sub_add_cancel (M.titsRepresentation (M.toCoxeterSystem.wordProd l) v) v, h, map_add,
      map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at h2
    rw [← two_mul_form M hl']
    linear_combination h2
  constructor
  · intro h
    obtain ⟨v, hv⟩ := exists_map_sub_eq M hM hl hl' hδ hδ'
    have h2 := h1 v 1 (hv.trans (one_smul _ _).symm)
    rw [h v ((congrArg (bilinearForm M) hv).trans hδ')] at h2
    linarith
  · intro h v hv
    obtain ⟨t, ht⟩ := (form_eq_zero_iff M hM hδ hδ' _).1 ((mem_axisDirection M).1 hv)
    have := h1 v t ht
    rw [h, mul_zero] at this
    linarith

/-- **Finiteness.** For an irreducible affine group the Euclidean space has finitely many roots, and
so there are finitely many horizontal roots. -/
theorem finite_horizontalRootSystem (hM : M.IsIrreducibleAffine) (w : M.Group) :
    (horizontalRootSystem M w).Finite := by
  refine Set.Finite.subset ?_ fun x hx => hx.1
  set K := {k : ℝ | |k| < 2 ∧ ∃ α β, GarsideBaxter.IsRoot M α ∧ GarsideBaxter.IsRoot M β ∧
    GarsideBaxter.cartanForm M α β = k}
  have hK : (insert 2 (insert (-2) K)).Finite :=
    ((GarsideBaxter.finite_setOf_cartanForm_eq hM).insert _).insert _
  refine Set.Finite.of_finite_image (f := fun (x : Module.Dual ℝ (B → ℝ)) (s : B) =>
    2 * x (Pi.single s 1)) ((Set.Finite.pi' fun _ : B => hK).subset ?_) fun x _ y _ h => ?_
  · rintro _ ⟨_, ⟨α, ⟨g, t, rfl⟩, rfl⟩, rfl⟩ s
    have h1 : GarsideBaxter.IsRoot M (root M g t) := ⟨g, t, (root_eq M g t).symm⟩
    have h2 : GarsideBaxter.IsRoot M (Pi.single s 1) := ⟨1, s, by simp⟩
    have h3 := GarsideBaxter.sq_dotProduct_mulVec_le hM.2.1 (root M g t) (Pi.single s 1)
    rw [← GarsideBaxter.cartanForm_eq_dotProduct, ← GarsideBaxter.cartanForm_eq_dotProduct,
      ← GarsideBaxter.cartanForm_eq_dotProduct, h1.cartanForm_self, h2.cartanForm_self] at h3
    have h4 : 2 * bilinearForm M (root M g t) (Pi.single s 1) =
        GarsideBaxter.cartanForm M (root M g t) (Pi.single s 1) := by
      rw [BilinearFormSanity.bilinearForm_eq]
      ring
    change 2 * bilinearForm M (root M g t) (Pi.single s 1) ∈ _
    rw [h4]
    rcases (abs_le_of_sq_le_sq (a := GarsideBaxter.cartanForm M (root M g t) (Pi.single s 1))
      (b := 2) (by linarith) two_pos.le).lt_or_eq with h5 | h5
    · exact .inr (.inr ⟨h5, _, _, h1, h2, rfl⟩)
    · rcases eq_or_eq_neg_of_abs_eq h5 with h6 | h6
      · exact .inl h6
      · exact .inr (.inl h6)
  · refine LinearMap.pi_ext' fun s => LinearMap.ext_ring ?_
    simpa using congrFun h s

/-! ### Type `Ã₁` -/

/-- In the infinite dihedral group the Coxeter element `s₀ s₁` has no horizontal root: the group
acts on the axis itself. -/
theorem horizontalRootSystem_infiniteDihedral :
    horizontalRootSystem infiniteDihedral
      (infiniteDihedral.simple 0 * infiniteDihedral.simple 1) = ∅ := by
  refine Set.eq_empty_of_forall_notMem ?_
  rintro _ ⟨⟨α, hα, rfl⟩, h⟩
  have h1 : ∀ v : Fin 2 → ℝ, bilinearForm infiniteDihedral (infiniteDihedral.titsRepresentation
      (infiniteDihedral.simple 0 * infiniteDihedral.simple 1) v - v) = 0 := fun v => by
    refine LinearMap.ext fun u => ?_
    rw [map_mul, Module.End.mul_apply, bilinearForm_apply]
    simp only [Pi.sub_apply, titsRepresentation_simple_apply, Fin.sum_univ_two]
    norm_num [CoxeterMatrix.geometricCartanMatrix, infiniteDihedral]
    ring
  have h2 := h α (h1 α)
  rw [bilinearForm_apply, form_self _ hα] at h2
  norm_num at h2

/-! ### Type `Ã₂` -/

/-- The roots of type `Ã₂` have integral coordinates. -/
theorem exists_int {α : Fin 3 → ℝ} (h : α ∈ rootSystem typeAffineA₂) :
    ∃ x y z : ℤ, α = ![(x : ℝ), y, z] := by
  obtain ⟨w, s, rfl⟩ := h
  induction w using typeAffineA₂.toCoxeterSystem.simple_induction_left with
  | one =>
    rw [root_one]
    refine ⟨if s = 0 then 1 else 0, if s = 1 then 1 else 0, if s = 2 then 1 else 0, ?_⟩
    funext t
    fin_cases s <;> fin_cases t <;> simp
  | mul_simple_left w t ih =>
    obtain ⟨x, y, z, h⟩ := ih
    rw [root_mul, typeAffineA₂.toCoxeterSystem_simple, h]
    fin_cases t
    · exact ⟨y + z - x, y, z, by
        push_cast
        exact (simple_typeAffineA₂ _ _ _).1⟩
    · exact ⟨x, x + z - y, z, by
        push_cast
        exact (simple_typeAffineA₂ _ _ _).2.1⟩
    · exact ⟨x, y, x + y - z, by
        push_cast
        exact (simple_typeAffineA₂ _ _ _).2.2⟩

/-- **The axis of type `Ã₂`.** The Coxeter element `s₀ s₁ s₂` translates in the direction of
`e₀ - e₂`. -/
theorem mem_axisDirection_typeAffineA₂ (a b c : ℝ) :
    ![a, b, c] ∈ axisDirection typeAffineA₂ coxeterA₂ ↔ a + c = 2 * b := by
  have h1 : ![2 * a + b - 2 * c, 2 * a - c, a + b - c] - ![a, b, c] =
      ![a + b - 2 * c, 2 * a - b - c, a + b - 2 * c] := by
    funext t
    fin_cases t <;> simp <;> ring
  rw [mem_axisDirection, coxeterA₂_apply, h1]
  constructor
  · intro h
    have h2 := LinearMap.congr_fun h ![0, 1, 0]
    rw [bilinearForm_typeAffineA₂, LinearMap.zero_apply] at h2
    linarith
  · intro h
    refine LinearMap.ext fun u => ?_
    obtain ⟨x, y, z, rfl⟩ : ∃ x y z : ℝ, u = ![x, y, z] :=
      ⟨u 0, u 1, u 2, by funext t; fin_cases t <;> rfl⟩
    rw [bilinearForm_typeAffineA₂, LinearMap.zero_apply]
    linear_combination (y - x / 2 - z / 2) * h

/-- **Horizontal reflections of type `Ã₂`.** The roots of the horizontal reflections for `s₀ s₁ s₂`
are `e₁ + k δ` and `-e₁ + k δ` for the integers `k`, where `δ = (1, 1, 1)`. -/
theorem rootsAlong_typeAffineA₂ :
    rootsAlong typeAffineA₂ (horizontalRootSystem typeAffineA₂ coxeterA₂) =
      {α | ∃ k : ℤ, α = ![(k : ℝ), k + 1, k] ∨ α = ![(k : ℝ) + 1, k, k + 1]} := by
  apply Set.Subset.antisymm
  · intro α hα
    obtain ⟨h1, h2⟩ := (mem_rootsAlong_horizontalRootSystem _).1 hα
    obtain ⟨x, y, z, rfl⟩ := exists_int h1
    have h3 := h2 ![1, 0, -1] ((mem_axisDirection_typeAffineA₂ _ _ _).2 (by norm_num))
    rw [bilinearForm_typeAffineA₂] at h3
    have h4 : x = z := by
      have : (x : ℝ) = z := by linarith
      exact_mod_cast this
    subst h4
    have h5 := form_self _ h1
    rw [← mul_div_cancel_left₀ (∑ r, _) (two_ne_zero (α := ℝ)), mul_div_assoc, ← bilinearForm_apply,
      bilinearForm_typeAffineA₂] at h5
    have h6 : (y - x) * (y - x) = 1 := by
      have : ((y : ℝ) - x) * (y - x) = 1 := by linarith
      exact_mod_cast this
    rcases mul_self_eq_one_iff.1 h6 with h | h
    · exact ⟨x, .inl (by rw [show y = x + 1 by linarith]; push_cast; rfl)⟩
    · exact ⟨y, .inr (by rw [show x = y + 1 by linarith]; push_cast; rfl)⟩
  · have key : ∀ k : ℤ, ![(k : ℝ), k + 1, k] ∈
        rootsAlong typeAffineA₂ (horizontalRootSystem typeAffineA₂ coxeterA₂) := by
      refine fun k => (mem_rootsAlong_horizontalRootSystem _).2
        ⟨mem_rootSystem_typeAffineA₂ k, fun v hv => ?_⟩
      obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, v = ![a, b, c] :=
        ⟨v 0, v 1, v 2, by funext t; fin_cases t <;> rfl⟩
      have h1 := (mem_axisDirection_typeAffineA₂ _ _ _).1 hv
      rw [bilinearForm_typeAffineA₂]
      linarith
    rintro α ⟨k, rfl | rfl⟩
    · exact key k
    · obtain ⟨h1, h2⟩ := (mem_rootsAlong_horizontalRootSystem _).1 (key (-k - 1))
      refine (mem_rootsAlong_horizontalRootSystem _).2 ?_
      rw [show ![(k : ℝ) + 1, k, k + 1] =
          -![((-k - 1 : ℤ) : ℝ), (-k - 1 : ℤ) + 1, (-k - 1 : ℤ)] by
        funext t
        fin_cases t <;> simp [add_comm]]
      exact ⟨neg_mem_rootSystem _ h1, fun v hv => by rw [map_neg, h2 v hv, neg_zero]⟩

/-- **Horizontal roots of type `Ã₂`.** The horizontal roots of `s₀ s₁ s₂` are two opposite vectors,
a root system of type `A₁`. -/
theorem horizontalRootSystem_typeAffineA₂ :
    horizontalRootSystem typeAffineA₂ coxeterA₂ =
      {bilinearForm typeAffineA₂ ![0, 1, 0], -bilinearForm typeAffineA₂ ![0, 1, 0]} := by
  have h0 : ![(0 : ℝ), 1, 0] ∈
      rootsAlong typeAffineA₂ (horizontalRootSystem typeAffineA₂ coxeterA₂) := by
    rw [rootsAlong_typeAffineA₂]
    exact ⟨0, .inl (by simp)⟩
  refine Set.Subset.antisymm ?_ (Set.insert_subset h0.2 (Set.singleton_subset_iff.2
    (neg_mem _ h0.2)))
  intro x hx
  obtain ⟨α, hα, rfl⟩ := hx.1
  have h1 : α ∈ rootsAlong typeAffineA₂ (horizontalRootSystem typeAffineA₂ coxeterA₂) := ⟨hα, hx⟩
  rw [rootsAlong_typeAffineA₂] at h1
  obtain ⟨k, rfl | rfl⟩ := h1
  · refine .inl (LinearMap.ext fun v => ?_)
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, v = ![a, b, c] :=
      ⟨v 0, v 1, v 2, by funext t; fin_cases t <;> rfl⟩
    rw [bilinearForm_typeAffineA₂, bilinearForm_typeAffineA₂]
    ring
  · refine .inr (LinearMap.ext fun v => ?_)
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, v = ![a, b, c] :=
      ⟨v 0, v 1, v 2, by funext t; fin_cases t <;> rfl⟩
    rw [LinearMap.neg_apply, bilinearForm_typeAffineA₂, bilinearForm_typeAffineA₂]
    ring

/-- The positive roots of the horizontal reflections of type `Ã₂`. -/
theorem nonneg_iff_typeAffineA₂ (β : Fin 3 → ℝ) :
    β ∈ rootsAlong typeAffineA₂ (horizontalRootSystem typeAffineA₂ coxeterA₂) ∧ 0 ≤ β ↔
      ∃ k : ℕ, β = ![(k : ℝ), k + 1, k] ∨ β = ![(k : ℝ) + 1, k, k + 1] := by
  rw [rootsAlong_typeAffineA₂]
  constructor
  · rintro ⟨⟨k, rfl | rfl⟩, h⟩
    · have h0 := h 0
      have : 0 ≤ k := by simpa using h0
      lift k to ℕ using this
      exact ⟨k, .inl rfl⟩
    · have h0 := h 1
      have : 0 ≤ k := by simpa using h0
      lift k to ℕ using this
      exact ⟨k, .inr rfl⟩
  · rintro ⟨k, h⟩
    refine ⟨⟨k, h⟩, ?_⟩
    rcases h with rfl | rfl <;> intro t <;> fin_cases t <;> simp <;> positivity

/-- **Simple horizontal roots of type `Ã₂`.** The simple horizontal roots of `s₀ s₁ s₂` are `e₁` and
`e₀ + e₂`. -/
theorem simpleHorizontalRoots_typeAffineA₂ :
    simpleHorizontalRoots typeAffineA₂ coxeterA₂ = {![0, 1, 0], ![1, 0, 1]} := by
  set R := rootsAlong typeAffineA₂ (horizontalRootSystem typeAffineA₂ coxeterA₂)
  have h1 : ![(0 : ℝ), 1, 0] ∈ {β ∈ R | 0 ≤ β} :=
    (nonneg_iff_typeAffineA₂ _).2 ⟨0, .inl (by simp)⟩
  have h2 : ![(1 : ℝ), 0, 1] ∈ {β ∈ R | 0 ≤ β} :=
    (nonneg_iff_typeAffineA₂ _).2 ⟨0, .inr (by simp)⟩
  apply Set.Subset.antisymm
  · rintro α ⟨ha, hb, hc⟩
    obtain ⟨k, h⟩ := (nonneg_iff_typeAffineA₂ α).1 ⟨ha, hb⟩
    by_contra hne
    rw [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hne
    have h3 : ![(0 : ℝ), 1, 0] ∈ Submodule.span NNReal ({β ∈ R | 0 ≤ β} \ {α}) :=
      Submodule.subset_span ⟨h1, Ne.symm hne.1⟩
    have h4 : ![(1 : ℝ), 0, 1] ∈ Submodule.span NNReal ({β ∈ R | 0 ≤ β} \ {α}) :=
      Submodule.subset_span ⟨h2, Ne.symm hne.2⟩
    rcases h with rfl | rfl
    · refine hc ?_
      convert Submodule.add_mem _ (Submodule.smul_mem _ ((k : NNReal) + 1) h3)
        (Submodule.smul_mem _ (k : NNReal) h4) using 1
      funext t
      fin_cases t <;> simp [NNReal.smul_def]
    · refine hc ?_
      convert Submodule.add_mem _ (Submodule.smul_mem _ (k : NNReal) h3)
        (Submodule.smul_mem _ ((k : NNReal) + 1) h4) using 1
      funext t
      fin_cases t <;> simp [NNReal.smul_def]
  · rintro α (rfl | rfl)
    · refine ⟨h1.1, h1.2, fun h => ?_⟩
      have := nonneg_of_mem_span ((2 : ℝ) • LinearMap.proj 0 - LinearMap.proj 1) ?_ h
      · norm_num at this
      · rintro β ⟨hβ, hne⟩
        obtain ⟨k, rfl | rfl⟩ := (nonneg_iff_typeAffineA₂ β).1 hβ
        · have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => hne (by simp [h])
          have : (1 : ℝ) ≤ k := by exact_mod_cast this
          simp
          linarith
        · simp
          have : (0 : ℝ) ≤ k := k.cast_nonneg
          linarith
    · refine ⟨h2.1, h2.2, fun h => ?_⟩
      have := nonneg_of_mem_span ((2 : ℝ) • LinearMap.proj 1 - LinearMap.proj 0) ?_ h
      · norm_num at this
      · rintro β ⟨hβ, hne⟩
        obtain ⟨k, rfl | rfl⟩ := (nonneg_iff_typeAffineA₂ β).1 hβ
        · simp
          have : (0 : ℝ) ≤ k := k.cast_nonneg
          linarith
        · have : 1 ≤ k := Nat.one_le_iff_ne_zero.2 fun h => hne (by simp [h])
          have : (1 : ℝ) ≤ k := by exact_mod_cast this
          simp
          linarith

/-- The Coxeter element exchanges the two simple horizontal roots of type `Ã₂`. -/
theorem coxeterA₂_simple :
    typeAffineA₂.titsRepresentation coxeterA₂ ![0, 1, 0] = ![1, 0, 1] ∧
      typeAffineA₂.titsRepresentation coxeterA₂ ![1, 0, 1] = ![0, 1, 0] := by
  constructor <;> rw [coxeterA₂_apply] <;> norm_num

end Published3.Coxeter.HorizontalRootSanity
