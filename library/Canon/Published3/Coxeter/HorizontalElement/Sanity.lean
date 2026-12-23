import Canon.GarsideBaxter.DualArtin.Sanity
import Canon.Lemmas.GarsideBaxter.Artin.Affine.EllipticSubspace
import Canon.Published3.Coxeter.HorizontalElement
import Canon.Published3.Coxeter.HorizontalRoot.Sanity
import Canon.Published3.Coxeter.PositiveRoot.Sanity
import Canon.Published3.Coxeter.ReflectionFactorization.Sanity

/-!
# Tests for horizontal elements

* An element of the interval is horizontal if it fixes the vectors in the direction of the axis.
* The identity is horizontal, and a Coxeter element of an irreducible affine group is not.
* A horizontal element of the interval is elliptic: it fixes a point of the Euclidean space.
* A reflection is horizontal exactly when its root is, and an element is horizontal exactly when all
  reflections below it are.
* Type `Ã₂`: below `s₀ s₁ s₂` the reflection `s₁` is horizontal, and `s₀` is not.
-/

namespace Published3.Coxeter.HorizontalElementSanity

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {w u : M.Group}

/-- An element of the interval is horizontal exactly when it fixes the vectors in the direction of
the axis. -/
theorem iff_map_eq : IsHorizontalElement M w u ↔
    u ∈ GarsideBaxter.reflectionInterval M.toCoxeterSystem w ∧
      ∀ v ∈ axisDirection M w, M.titsRepresentation u v = v := by
  refine and_congr_right fun _ => ⟨fun h v hv => ?_, fun h f v hv => ?_⟩
  · have h1 : M.titsRepresentation u⁻¹ v = v := by
      rw [← sub_eq_zero]
      refine dotProduct_eq_zero _ fun f => ?_
      rw [dotProduct_comm, dotProduct_sub, ← GarsideBaxter.dualTitsRepresentation_dotProduct,
        ← sub_dotProduct]
      exact h f v hv
    conv_lhs => rw [← h1]
    exact HorizontalRootSanity.map_map_inv M u v
  · rw [sub_dotProduct, GarsideBaxter.dualTitsRepresentation_dotProduct, ← dotProduct_sub]
    conv_lhs => rw [← h v hv, HorizontalRootSanity.map_inv_map, h v hv, sub_self, dotProduct_zero]

/-- The identity is horizontal. -/
theorem isHorizontalElement_one (M : CoxeterMatrix B) (w : M.Group) : IsHorizontalElement M w 1 :=
  iff_map_eq.2 ⟨GarsideBaxter.one_mem_reflectionInterval _ w, fun v _ => by
    rw [map_one, Module.End.one_apply]⟩

/-- A Coxeter element of an irreducible affine group is not horizontal: it translates its axis. -/
theorem not_isHorizontalElement_self (hM : M.IsIrreducibleAffine)
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w) : ¬ IsHorizontalElement M w w := by
  obtain ⟨l, hl, hl', rfl⟩ := hw
  intro h
  have hδ : GarsideBaxter.nullVector M ≠ 0 := fun h0 => by
    obtain ⟨s⟩ := hM.1.nonempty
    exact (GarsideBaxter.nullVector_pos hM s).ne' (congrFun h0 s)
  have hδ' : bilinearForm M (GarsideBaxter.nullVector M) = 0 := LinearMap.ext fun u => by
    rw [BilinearFormSanity.bilinearForm_eq, GarsideBaxter.cartanForm_nullVector_left, mul_zero]
    rfl
  obtain ⟨v, hv⟩ := HorizontalRootSanity.exists_map_sub_eq M hM hl hl' hδ hδ'
  refine hδ (hv.symm.trans (sub_eq_zero.2 ((iff_map_eq.1 h).2 v ?_)))
  exact (congrArg (bilinearForm M) hv).trans hδ'

/-- **Fixed points.** Let `δ` be a nonzero vector in the radical of the form of an irreducible
affine group.  The Euclidean space consists of the linear forms with the value `1` at `δ`, and a
horizontal element below a Coxeter element fixes one of them. -/
theorem exists_fixed_point (hM : M.IsIrreducibleAffine)
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w) (hu : IsHorizontalElement M w u)
    {δ : B → ℝ} (hδ : δ ≠ 0) (hδ' : bilinearForm M δ = 0) :
    ∃ f : B → ℝ, f ⬝ᵥ δ = 1 ∧ M.dualTitsRepresentation u f = f := by
  obtain ⟨l, hl, hl', rfl⟩ := hw
  have hker := GarsideBaxter.finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM
  have h1 : δ ∉ GarsideBaxter.intervalSpace M u := fun h => by
    obtain ⟨v, hv⟩ := HorizontalRootSanity.exists_map_sub_eq M hM hl hl' hδ hδ'
    refine hδ (GarsideBaxter.eq_zero_of_mem_intervalSpace hl hl' hker hu.1 h fun a ha => ?_)
    have h2 := GarsideBaxter.eulerForm_sub_titsRepresentation hl hl' hker hu.1 ha v
    rw [(iff_map_eq.1 hu).2 v ((congrArg (bilinearForm M) hv).trans hδ'), sub_self, map_zero,
      ← GarsideBaxter.eulerForm_sub_coxeter hl hl', ← neg_sub, hv, map_neg] at h2
    exact neg_eq_zero.1 h2.symm
  obtain ⟨φ, hφ, hφ'⟩ := Submodule.exists_dual_map_eq_bot_of_notMem h1 inferInstance
  have h2 (x : B → ℝ) : (fun s => (φ δ)⁻¹ * φ (Pi.single s 1)) ⬝ᵥ x = (φ δ)⁻¹ * φ x := by
    conv_rhs => rw [pi_eq_sum_univ' x, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [map_smul, smul_eq_mul, mul_assoc, mul_comm (x s)]
  refine ⟨fun s => (φ δ)⁻¹ * φ (Pi.single s 1), by rw [h2, inv_mul_cancel₀ hφ], ?_⟩
  rw [← sub_eq_zero]
  refine dotProduct_eq_zero _ fun v => ?_
  have h3 := GarsideBaxter.sub_titsRepresentation_mem_intervalSpace hl hl' hker hu.1
    (M.titsRepresentation u⁻¹ v)
  rw [HorizontalRootSanity.map_map_inv] at h3
  have h4 : φ (M.titsRepresentation u⁻¹ v - v) = 0 :=
    (Submodule.eq_bot_iff _).1 hφ' _ (Submodule.mem_map_of_mem h3)
  rw [sub_dotProduct, GarsideBaxter.dualTitsRepresentation_dotProduct, ← dotProduct_sub, h2, h4,
    mul_zero]

/-- A reflection of the interval is horizontal exactly when its root is. -/
theorem reflection_iff {α : B → ℝ} (hα : α ∈ rootSystem M)
    (h : reflection M α ∈ GarsideBaxter.reflectionInterval M.toCoxeterSystem w) :
    IsHorizontalElement M w (reflection M α) ↔ bilinearForm M α ∈ horizontalRootSystem M w := by
  have hα0 : α ≠ 0 := fun h0 => RootSanity.zero_notMem M (h0 ▸ hα)
  rw [iff_map_eq, and_iff_right h, HorizontalRootSanity.mem_iff M hα]
  refine forall₂_congr fun v _ => ?_
  rw [BilinearFormSanity.reflection_apply M hα, sub_eq_self, smul_eq_zero, or_iff_left hα0,
    mul_eq_zero, or_iff_right two_ne_zero, BilinearFormSanity.bilinearForm_comm]

/-- **Reflections below.** An element of the interval is horizontal exactly when the roots of all
reflections below it are horizontal. -/
theorem iff_forall_reflection (hM : M.IsIrreducibleAffine)
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w)
    (hu : u ∈ GarsideBaxter.reflectionInterval M.toCoxeterSystem w) :
    IsHorizontalElement M w u ↔ ∀ t, IsReflectionBelow M.toCoxeterSystem u t →
      positiveRoot M t ∈ rootsAlong M (horizontalRootSystem M w) := by
  have hform : ∀ (v : B → ℝ) (t : M.Group), bilinearForm M v (GarsideBaxter.positiveRoot M t) =
      1 / 2 * GarsideBaxter.cartanForm M (GarsideBaxter.positiveRoot M t) v :=
    fun v t => by rw [BilinearFormSanity.bilinearForm_eq, GarsideBaxter.cartanForm_comm]
  simp only [← PositiveRootSanity.positiveRoot_eq]
  rw [iff_map_eq, and_iff_right hu]
  simp only [mem_rootsAlong_horizontalRootSystem]
  constructor
  · obtain ⟨l, hl, hl', rfl⟩ := hw
    intro h t ht
    replace ht : GarsideBaxter.IsReflectionBelow M.toCoxeterSystem u t :=
      ⟨ht.1, (ReflectionFactorizationSanity.isReflectionBelow_iff_length.1 ht).2⟩
    have hx := GarsideBaxter.IsReflectionBelow.positiveRoot_mem_intervalSpace ht
    obtain ⟨⟨g, s, hr⟩, -, -⟩ := GarsideBaxter.positiveRoot_spec ht.isReflection
    refine ⟨⟨g, s, (RootSanity.root_eq M g s).trans hr⟩, fun v hv => ?_⟩
    have h1 := GarsideBaxter.eulerForm_sub_titsRepresentation hl hl'
      (GarsideBaxter.finrank_ker_cartanForm_le_one_of_isIrreducibleAffine hM) hu hx v
    rw [h v hv, sub_self, map_zero] at h1
    rw [hform, ← h1, mul_zero]
  · intro h v hv
    obtain ⟨L, hL⟩ := GarsideBaxter.exists_isReducedFactorization M.toCoxeterSystem u
    have h1 : ∀ t ∈ L, M.titsRepresentation t v = v := fun t ht => by
      have hb := hL.isReflectionBelow ht
      obtain ⟨hr, -, he⟩ := GarsideBaxter.positiveRoot_spec hb.isReflection
      have h2 := (h t (ReflectionFactorizationSanity.isReflectionBelow_iff_length.2
        ⟨hb.1, hb.2⟩)).2 v hv
      rw [hform, mul_eq_zero, or_iff_right (by norm_num)] at h2
      conv_lhs => rw [← he, GarsideBaxter.titsRepresentation_reflectionOf hr,
        GarsideBaxter.rootReflection_apply, h2, zero_smul, sub_zero]
    rw [← hL.prod_eq]
    clear hL
    induction L with
    | nil => simp
    | cons t L ih =>
      rw [List.prod_cons, map_mul, Module.End.mul_apply, ih fun s hs => h1 s (by simp [hs]),
        h1 t (by simp)]

/-- **Type `Ã₂`.** Below the Coxeter element `s₀ s₁ s₂` the reflection `s₁` is horizontal, and `s₀`
is not. -/
theorem typeAffineA₂_simple :
    IsHorizontalElement typeAffineA₂ coxeterA₂ (typeAffineA₂.simple 1) ∧
      ¬ IsHorizontalElement typeAffineA₂ coxeterA₂ (typeAffineA₂.simple 0) := by
  constructor
  · refine iff_map_eq.2 ⟨?_, fun v hv => ?_⟩
    · have h := GarsideBaxter.DualArtinGroup.simple_mem_reflectionInterval
        (cs := typeAffineA₂.toCoxeterSystem) (l := [0, 1, 2]) (w := coxeterA₂) (i := 1) (by decide)
        (by simp [CoxeterSystem.wordProd, coxeterA₂, mul_assoc]) (by decide)
      simpa using h
    · obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, v = ![a, b, c] :=
        ⟨v 0, v 1, v 2, by funext t; fin_cases t <;> rfl⟩
      rw [(simple_typeAffineA₂ a b c).2.1,
        (HorizontalRootSanity.mem_axisDirection_typeAffineA₂ a b c).1 hv]
      congr 2
      ring
  · intro h
    have h1 := (iff_map_eq.1 h).2 ![1, 0, -1]
      ((HorizontalRootSanity.mem_axisDirection_typeAffineA₂ _ _ _).2 (by norm_num))
    rw [(simple_typeAffineA₂ _ _ _).1] at h1
    have := congrFun h1 0
    norm_num at this

/-- The Coxeter element `s₀ s₁ s₂` of type `Ã₂` is not horizontal. -/
theorem not_isHorizontalElement_coxeterA₂ :
    ¬ IsHorizontalElement typeAffineA₂ coxeterA₂ coxeterA₂ := fun h => by
  have h1 := (iff_map_eq.1 h).2 ![1, 0, -1]
    ((HorizontalRootSanity.mem_axisDirection_typeAffineA₂ _ _ _).2 (by norm_num))
  rw [coxeterA₂_apply] at h1
  have := congrFun h1 1
  norm_num at this

end Published3.Coxeter.HorizontalElementSanity
