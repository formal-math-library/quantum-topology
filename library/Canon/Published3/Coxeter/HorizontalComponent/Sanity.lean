import Canon.Lemmas.Links3.Coxeter.HorizontalRoot
import Canon.Lemmas.Links3.Coxeter.TypeAffineA3
import Canon.Published3.Coxeter.HorizontalComponent
import Canon.Published3.Coxeter.HorizontalElement.Sanity
import Canon.Published3.Coxeter.PositiveRoot.Sanity

/-!
# Tests for the horizontal components

* The component of a horizontal root is a root system, it is irreducible, and it is orthogonal to
  the other components.
* A product of horizontal reflections has a factor in each component, and for an affine group the
  factor is unique.  The horizontal elements of the interval are such products.
* Type `Ã₂` has one component.
* Type `Ã₃`: for the Coxeter element `s₀ s₂ s₁ s₃` there are two components, and the factors of a
  product of two reflections are the two reflections.
-/

namespace Published3.Coxeter.HorizontalComponentSanity

variable {B : Type*} [Fintype B] [DecidableEq B] {M : CoxeterMatrix B} {w : M.Group}
  {x y : Module.Dual ℝ (B → ℝ)} {α β γ : B → ℝ}

/-- Roots have length `1`. -/
theorem form_self (h : β ∈ rootSystem M) : bilinearForm M β β = 1 := by
  rw [bilinearForm_apply, RootSanity.form_self M h, div_self two_ne_zero]

/-! ### The components -/

/-- A horizontal root lies in its component. -/
theorem self_mem (w : M.Group) (x : Module.Dual ℝ (B → ℝ)) : x ∈ horizontalComponent M w x := .refl

/-- The component of a horizontal root consists of horizontal roots. -/
theorem component_subset (hx : x ∈ horizontalRootSystem M w) :
    horizontalComponent M w x ⊆ horizontalRootSystem M w := fun y h => by
  induction h with
  | refl => exact hx
  | tail _ h _ => exact h.2.1

/-- Roots of different components are orthogonal. -/
theorem orthogonal (hx : x ∈ horizontalRootSystem M w) (hy : y ∈ horizontalComponent M w x)
    (hγ : bilinearForm M γ ∈ horizontalRootSystem M w \ horizontalComponent M w x) : y γ = 0 := by
  by_contra h
  exact hγ.2 (hy.tail ⟨component_subset hx hy, hγ.1, γ, rfl, h⟩)

/-- A component is a root system: the reflection in one of its roots permutes it. -/
theorem reflection_mem (hx : x ∈ horizontalRootSystem M w)
    (hβ : β ∈ rootsAlong M (horizontalComponent M w x)) (hy : y ∈ horizontalComponent M w x) :
    y - (2 * y β) • bilinearForm M β ∈ horizontalComponent M w x := by
  have hβ' := component_subset hx hβ.2
  by_cases h : y β = 0
  · rwa [h, mul_zero, zero_smul, sub_zero]
  · obtain ⟨γ, hγ, rfl⟩ := (component_subset hx hy).1
    refine hβ.2.tail ⟨hβ', HorizontalRootSanity.reflection_mem M ⟨hβ.1, hβ'⟩
      (component_subset hx hy), γ - (2 * bilinearForm M γ β) • β, by rw [map_sub, map_smul], ?_⟩
    rw [map_sub, map_smul, form_self hβ.1, smul_eq_mul, mul_one, bilinearForm_swap M β γ]
    intro h'
    exact h (by linarith)

/-- **Irreducibility.** A component is not the union of two parts that are orthogonal to each
other: a set of horizontal roots that is orthogonal to all other horizontal roots contains the
component of each of its members. -/
theorem component_subset_of_orthogonal {A : Set (Module.Dual ℝ (B → ℝ))} (hx : x ∈ A)
    (h : ∀ y ∈ A, ∀ γ, bilinearForm M γ ∈ horizontalRootSystem M w \ A → y γ = 0) :
    horizontalComponent M w x ⊆ A := fun y hy => by
  induction hy with
  | refl => exact hx
  | tail _ h' ih =>
    obtain ⟨-, h1, γ, rfl, h2⟩ := h'
    exact by_contra fun hn => h2 (h _ ih γ ⟨h1, hn⟩)

/-! ### The factors -/

/-- The reflections in two orthogonal roots commute. -/
theorem reflection_commute (hβ : β ∈ rootSystem M) (hγ : γ ∈ rootSystem M)
    (h : bilinearForm M β γ = 0) :
    reflection M β * reflection M γ = reflection M γ * reflection M β := by
  refine GarsideBaxter.titsRepresentation_injective M (LinearMap.ext fun v => ?_)
  have h' := (BilinearFormSanity.bilinearForm_comm M γ β).trans h
  simp only [map_mul, Module.End.mul_apply, BilinearFormSanity.reflection_apply M hβ,
    BilinearFormSanity.reflection_apply M hγ, map_sub, map_smul, h, h', smul_zero, sub_zero]
  exact sub_right_comm _ _ _

/-- Products of reflections of one component commute with those of the others. -/
theorem commute (hx : x ∈ horizontalRootSystem M w) {g h : M.Group}
    (hg : g ∈ Subgroup.closure (reflection M '' rootsAlong M (horizontalComponent M w x)))
    (hh : h ∈ Subgroup.closure (reflection M ''
      rootsAlong M (horizontalRootSystem M w \ horizontalComponent M w x))) :
    g * h = h * g := by
  have key : Subgroup.closure (reflection M '' rootsAlong M (horizontalRootSystem M w \
      horizontalComponent M w x)) ≤ Subgroup.centralizer (Subgroup.closure
        (reflection M '' rootsAlong M (horizontalComponent M w x))) := by
    rw [Subgroup.centralizer_closure, Subgroup.closure_le]
    rintro _ ⟨γ, hγ, rfl⟩
    refine Subgroup.mem_centralizer_iff.2 ?_
    rintro _ ⟨β, hβ, rfl⟩
    exact reflection_commute hβ.1 hγ.1 (orthogonal hx hβ.2 hγ.2)
  exact Subgroup.mem_centralizer_iff.1 (key hh) g hg

/-- Every product of horizontal reflections has a factor in each component. -/
theorem exists_factor (hx : x ∈ horizontalRootSystem M w) {u : M.Group}
    (hu : u ∈ Subgroup.closure (reflection M '' rootsAlong M (horizontalRootSystem M w))) :
    ∃ g, IsHorizontalFactor M w x u g := by
  induction hu using Subgroup.closure_induction with
  | mem u h =>
    obtain ⟨β, hβ, rfl⟩ := h
    by_cases h : bilinearForm M β ∈ horizontalComponent M w x
    · exact ⟨_, Subgroup.subset_closure ⟨β, ⟨hβ.1, h⟩, rfl⟩, by simp⟩
    · refine ⟨1, one_mem _, ?_⟩
      rw [inv_one, one_mul]
      exact Subgroup.subset_closure ⟨β, ⟨hβ.1, hβ.2, h⟩, rfl⟩
  | one => exact ⟨1, one_mem _, by simp⟩
  | mul u v _ _ hu hv =>
    obtain ⟨g, hg, hg'⟩ := hu
    obtain ⟨h, hh, hh'⟩ := hv
    refine ⟨g * h, mul_mem hg hh, ?_⟩
    have e : (g * h)⁻¹ * (u * v) = (g⁻¹ * u) * (h⁻¹ * v) := by
      have := commute hx (inv_mem hh) hg'
      rw [mul_inv_rev, mul_assoc, ← mul_assoc g⁻¹, ← mul_assoc, this, mul_assoc]
    exact e ▸ mul_mem hg' hh'
  | inv u _ hu =>
    obtain ⟨g, hg, hg'⟩ := hu
    refine ⟨g⁻¹, inv_mem hg, ?_⟩
    have e : g⁻¹⁻¹ * u⁻¹ = (g⁻¹ * u)⁻¹ := by
      have := commute hx hg (inv_mem hg')
      rw [mul_inv_rev, inv_inv] at this ⊢
      rw [← mul_left_inj g⁻¹] at this
      simpa [mul_assoc] using this
    exact e ▸ inv_mem hg'

/-- A positive semidefinite form has an orthogonal projection to every subspace. -/
theorem exists_projection (hM : M.geometricCartanMatrix.PosSemidef) (W : Submodule ℝ (B → ℝ))
    (v : B → ℝ) : ∃ c ∈ W, ∀ a ∈ W, bilinearForm M a c = bilinearForm M a v := by
  let f : W →ₗ[ℝ] Module.Dual ℝ W := (bilinearForm M).domRestrict₁₂ W W
  have h : (bilinearForm M v).comp W.subtype ∈ (LinearMap.ker f).dualAnnihilator := by
    refine (Submodule.mem_dualAnnihilator _).2 fun a ha => ?_
    have h1 : bilinearForm M a a = 0 := LinearMap.congr_fun (LinearMap.mem_ker.1 ha) a
    have h2 := GarsideBaxter.sq_dotProduct_mulVec_le hM v a
    rw [← GarsideBaxter.cartanForm_eq_dotProduct, ← GarsideBaxter.cartanForm_eq_dotProduct,
      ← GarsideBaxter.cartanForm_eq_dotProduct] at h2
    rw [BilinearFormSanity.bilinearForm_eq] at h1
    rw [show GarsideBaxter.cartanForm M (a : B → ℝ) a = 0 by linarith, mul_zero] at h2
    change bilinearForm M v a = 0
    rw [BilinearFormSanity.bilinearForm_eq, pow_eq_zero_iff two_ne_zero |>.1
      (le_antisymm h2 (sq_nonneg _)), mul_zero]
  rw [← LinearMap.range_dualMap_eq_dualAnnihilator_ker] at h
  obtain ⟨ψ, hψ⟩ := h
  obtain ⟨c, rfl⟩ := (Module.evalEquiv ℝ W).surjective ψ
  exact ⟨c, c.2, fun a ha => (LinearMap.congr_fun hψ ⟨a, ha⟩).trans
    (BilinearFormSanity.bilinearForm_comm M v a)⟩

/-- A product of reflections fixes the vectors that are orthogonal to all their roots. -/
theorem map_eq_of_orthogonal {S : Set (B → ℝ)} (hS : S ⊆ rootSystem M) {g : M.Group}
    (hg : g ∈ Subgroup.closure (reflection M '' S)) {v : B → ℝ}
    (hv : ∀ β ∈ S, bilinearForm M β v = 0) : M.titsRepresentation g v = v := by
  induction hg using Subgroup.closure_induction with
  | mem g h =>
    obtain ⟨β, hβ, rfl⟩ := h
    rw [BilinearFormSanity.reflection_apply M (hS hβ), hv β hβ, mul_zero, zero_smul, sub_zero]
  | one => simp
  | mul g h _ _ hg hh => rw [map_mul, Module.End.mul_apply, hh, hg]
  | inv g _ hg =>
    conv_lhs => rw [← hg]
    exact HorizontalRootSanity.map_inv_map M g v

/-- **Uniqueness.** In an affine group the factor in a component is unique. -/
theorem factor_unique (hM : M.geometricCartanMatrix.PosSemidef)
    (hx : x ∈ horizontalRootSystem M w) {u g h : M.Group} (hg : IsHorizontalFactor M w x u g)
    (hh : IsHorizontalFactor M w x u h) : g = h := by
  have h1 : g⁻¹ * h ∈ Subgroup.closure
      (reflection M '' rootsAlong M (horizontalComponent M w x)) := mul_mem (inv_mem hg.1) hh.1
  have h2 : g⁻¹ * h ∈ Subgroup.closure (reflection M ''
      rootsAlong M (horizontalRootSystem M w \ horizontalComponent M w x)) := by
    have := mul_mem hg.2 (inv_mem hh.2)
    rwa [mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel_left] at this
  refine inv_mul_eq_one.1 (GarsideBaxter.titsRepresentation_injective M (LinearMap.ext fun v => ?_))
  obtain ⟨c, hc, hv⟩ := exists_projection hM
    (Submodule.span ℝ (rootsAlong M (horizontalComponent M w x))) v
  have h3 : M.titsRepresentation (g⁻¹ * h) (v - c) = v - c :=
    map_eq_of_orthogonal (fun β h => h.1) h1 fun β hβ => by
      rw [map_sub, hv β (Submodule.subset_span hβ), sub_self]
  have h4 : M.titsRepresentation (g⁻¹ * h) c = c :=
    map_eq_of_orthogonal (fun β h => h.1) h2 fun γ hγ => by
      clear hv h3
      induction hc using Submodule.span_induction with
      | mem β hβ =>
        exact (BilinearFormSanity.bilinearForm_comm M γ β).trans (orthogonal hx hβ.2 hγ.2)
      | zero => rw [map_zero]
      | add a b _ _ ha hb => rw [map_add, ha, hb, add_zero]
      | smul t a _ ha => rw [map_smul, ha, smul_zero]
  rw [map_one, Module.End.one_apply, ← sub_add_cancel v c, map_add, h3, h4]

/-- **Horizontal elements.** A horizontal element of the interval below a Coxeter element of an
irreducible affine group has a factor in each component. -/
theorem exists_factor_of_isHorizontalElement (hM : M.IsIrreducibleAffine)
    (hw : GarsideBaxter.IsCoxeterElement M.toCoxeterSystem w) (hx : x ∈ horizontalRootSystem M w)
    {u : M.Group} (hu : IsHorizontalElement M w u) : ∃ g, IsHorizontalFactor M w x u g := by
  refine exists_factor hx ?_
  obtain ⟨L, hL⟩ := GarsideBaxter.exists_isReducedFactorization M.toCoxeterSystem u
  rw [← hL.prod_eq]
  refine list_prod_mem fun t ht => Subgroup.subset_closure ⟨positiveRoot M t, ?_, ?_⟩
  · have hb := hL.isReflectionBelow ht
    exact (HorizontalElementSanity.iff_forall_reflection hM hw hu.1).1 hu t
      (ReflectionFactorizationSanity.isReflectionBelow_iff_length.2 ⟨hb.1, hb.2⟩)
  · exact (PositiveRootSanity.reflection_positiveRoot (hL.isReflectionBelow ht).isReflection).2

/-! ### Type `Ã₂` -/

/-- Type `Ã₂` has one component. -/
theorem horizontalComponent_typeAffineA₂ :
    horizontalComponent typeAffineA₂ coxeterA₂ (bilinearForm typeAffineA₂ ![0, 1, 0]) =
      horizontalRootSystem typeAffineA₂ coxeterA₂ := by
  have h0 : bilinearForm typeAffineA₂ ![0, 1, 0] ∈ horizontalRootSystem typeAffineA₂ coxeterA₂ := by
    rw [HorizontalRootSanity.horizontalRootSystem_typeAffineA₂]
    exact .inl rfl
  refine (component_subset h0).antisymm fun y hy => .single ⟨h0, hy, ?_⟩
  rw [HorizontalRootSanity.horizontalRootSystem_typeAffineA₂] at hy
  rcases hy with rfl | rfl
  · exact ⟨_, rfl, by rw [bilinearForm_typeAffineA₂]; norm_num⟩
  · exact ⟨-![0, 1, 0], map_neg _ _, by rw [map_neg, bilinearForm_typeAffineA₂]; norm_num⟩

/-! ### Type `Ã₃` -/

/-- The Coxeter element `s₀ s₂ s₁ s₃` of type `Ã₃` translates in the direction of `e₀ + e₂`. -/
theorem mem_axisDirection_typeAffineA₃ (a b c d : ℝ) :
    ![a, b, c, d] ∈ axisDirection typeAffineA₃ coxeterA₃ ↔ a = c ∧ b = d := by
  have h1 : typeAffineA₃.titsRepresentation coxeterA₃ ![a, b, c, d] - ![a, b, c, d] =
      ![2 * c - b - d, a + c - 2 * b, 2 * a - b - d, a + c - 2 * d] := by
    rw [coxeterA₃_apply]
    funext t
    fin_cases t <;> simp <;> ring
  rw [HorizontalRootSanity.mem_axisDirection, h1]
  constructor
  · intro h
    have h2 := LinearMap.congr_fun h ![1, 0, 0, 0]
    have h3 := LinearMap.congr_fun h ![0, 1, 0, 0]
    have h4 := LinearMap.congr_fun h ![0, 0, 1, 0]
    rw [bilinearForm_typeAffineA₃, LinearMap.zero_apply] at h2 h3 h4
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    refine LinearMap.ext fun u => ?_
    obtain ⟨x, y, z, t, rfl⟩ : ∃ x y z t : ℝ, u = ![x, y, z, t] :=
      ⟨u 0, u 1, u 2, u 3, by funext i; fin_cases i <;> rfl⟩
    rw [bilinearForm_typeAffineA₃, LinearMap.zero_apply]
    ring

/-- The roots of the horizontal reflections for the Coxeter element `s₀ s₂ s₁ s₃` of type `Ã₃` are
`±(e₀ + e₁) + k δ` and `±(e₁ + e₂) + k δ` for the integers `k`, where `δ = (1, 1, 1, 1)`. -/
theorem mem_rootsAlong_typeAffineA₃ {α : Fin 4 → ℝ} :
    α ∈ rootsAlong typeAffineA₃ (horizontalRootSystem typeAffineA₃ coxeterA₃) ↔
      (∃ k : ℤ, α = ![(k : ℝ) + 1, k + 1, k, k] ∨ α = ![(k : ℝ), k, k + 1, k + 1]) ∨
        ∃ k : ℤ, α = ![(k : ℝ), k + 1, k + 1, k] ∨ α = ![(k : ℝ) + 1, k, k, k + 1] := by
  rw [mem_rootsAlong_horizontalRootSystem]
  constructor
  · rintro ⟨h1, h2⟩
    obtain ⟨x, y, z, t, rfl⟩ := exists_int_typeAffineA₃ h1
    have h3 := h2 ![1, 0, 1, 0] ((mem_axisDirection_typeAffineA₃ _ _ _ _).2 (by norm_num))
    have h4 := form_self h1
    rw [bilinearForm_typeAffineA₃] at h3 h4
    have h5 : t = x + z - y := by
      have : (t : ℝ) = x + z - y := by linarith
      exact_mod_cast this
    subst h5
    have h6 : (x - y) * (x - y) + (y - z) * (y - z) = 1 := by
      have : ((x : ℝ) - y) * (x - y) + (y - z) * (y - z) = 1 := by
        push_cast at h4
        linarith
      exact_mod_cast this
    have h7 : x - y ≤ 1 := by nlinarith [mul_self_nonneg (y - z)]
    have h8 : -1 ≤ x - y := by nlinarith [mul_self_nonneg (y - z)]
    obtain h | h | h : x = y - 1 ∨ x = y ∨ x = y + 1 := by omega
    · subst h
      obtain rfl : y = z := by
        have : (y - z) * (y - z) = 0 := by linarith
        have := mul_self_eq_zero.1 this
        omega
      exact .inr ⟨y - 1, .inl (by simp)⟩
    · subst h
      rw [sub_self, mul_zero, zero_add, mul_self_eq_one_iff] at h6
      obtain h | h : x = z + 1 ∨ z = x + 1 := by omega
      · subst h
        exact .inl ⟨z, .inl (by simp)⟩
      · subst h
        exact .inl ⟨x, .inr (by simp)⟩
    · subst h
      obtain rfl : y = z := by
        have : (y - z) * (y - z) = 0 := by linarith
        have := mul_self_eq_zero.1 this
        omega
      exact .inr ⟨y, .inr (by simp)⟩
  · have h1 (k : ℤ) (α : Fin 4 → ℝ) (hα : α = ![(k : ℝ) + 1, k + 1, k, k] ∨
        α = ![(k : ℝ), k + 1, k + 1, k]) : α ∈ rootSystem typeAffineA₃ ∧
          ∀ v ∈ axisDirection typeAffineA₃ coxeterA₃, bilinearForm typeAffineA₃ v α = 0 := by
      constructor
      · rcases hα with rfl | rfl
        exacts [(mem_rootSystem_typeAffineA₃ k).1, (mem_rootSystem_typeAffineA₃ k).2]
      · intro v hv
        obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℝ, v = ![a, b, c, d] :=
          ⟨v 0, v 1, v 2, v 3, by funext i; fin_cases i <;> rfl⟩
        obtain ⟨rfl, rfl⟩ := (mem_axisDirection_typeAffineA₃ _ _ _ _).1 hv
        rcases hα with rfl | rfl <;> rw [bilinearForm_typeAffineA₃] <;> ring
    have h2 (k : ℤ) (α : Fin 4 → ℝ) (hα : α = ![(k : ℝ), k, k + 1, k + 1] ∨
        α = ![(k : ℝ) + 1, k, k, k + 1]) : α ∈ rootSystem typeAffineA₃ ∧
          ∀ v ∈ axisDirection typeAffineA₃ coxeterA₃, bilinearForm typeAffineA₃ v α = 0 := by
      obtain ⟨h3, h4⟩ := h1 (-k - 1) (-α) (by
        have : (-1 : ℝ) + -k = -k - 1 := by ring
        rcases hα with rfl | rfl
        · exact .inl (by simp [this])
        · exact .inr (by simp [this]))
      exact ⟨neg_neg α ▸ RootSanity.neg_mem_rootSystem _ h3, fun v hv => by
        rw [← neg_eq_zero, ← map_neg, h4 v hv]⟩
    rintro (⟨k, h | h⟩ | ⟨k, h | h⟩)
    exacts [h1 k α (.inl h), h2 k α (.inl h), h1 k α (.inr h), h2 k α (.inr h)]

/-- **Horizontal roots of type `Ã₃`.** For the Coxeter element `s₀ s₂ s₁ s₃` of type `Ã₃` there are
two pairs of opposite horizontal roots. -/
theorem horizontalRootSystem_typeAffineA₃ : horizontalRootSystem typeAffineA₃ coxeterA₃ =
    {bilinearForm typeAffineA₃ ![1, 1, 0, 0], -bilinearForm typeAffineA₃ ![1, 1, 0, 0],
      bilinearForm typeAffineA₃ ![0, 1, 1, 0], -bilinearForm typeAffineA₃ ![0, 1, 1, 0]} := by
  have h1 : bilinearForm typeAffineA₃ ![1, 1, 0, 0] ∈ horizontalRootSystem typeAffineA₃ coxeterA₃ :=
    (mem_rootsAlong_typeAffineA₃.2 (.inl ⟨0, .inl (by simp)⟩)).2
  have h2 : bilinearForm typeAffineA₃ ![0, 1, 1, 0] ∈ horizontalRootSystem typeAffineA₃ coxeterA₃ :=
    (mem_rootsAlong_typeAffineA₃.2 (.inr ⟨0, .inl (by simp)⟩)).2
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨α, hα, rfl⟩ := hx.1
    have h3 : ∀ v : Fin 4 → ℝ, ∃ a b c d : ℝ, v = ![a, b, c, d] := fun v =>
      ⟨v 0, v 1, v 2, v 3, by funext i; fin_cases i <;> rfl⟩
    obtain ⟨k, rfl | rfl⟩ | ⟨k, rfl | rfl⟩ := mem_rootsAlong_typeAffineA₃.1 ⟨hα, hx⟩
    · refine .inl (LinearMap.ext fun v => ?_)
      obtain ⟨a, b, c, d, rfl⟩ := h3 v
      rw [bilinearForm_typeAffineA₃, bilinearForm_typeAffineA₃]
      ring
    · refine .inr (.inl (LinearMap.ext fun v => ?_))
      obtain ⟨a, b, c, d, rfl⟩ := h3 v
      rw [LinearMap.neg_apply, bilinearForm_typeAffineA₃, bilinearForm_typeAffineA₃]
      ring
    · refine .inr (.inr (.inl (LinearMap.ext fun v => ?_)))
      obtain ⟨a, b, c, d, rfl⟩ := h3 v
      rw [bilinearForm_typeAffineA₃, bilinearForm_typeAffineA₃]
      ring
    · refine .inr (.inr (.inr (LinearMap.ext fun v => ?_)))
      obtain ⟨a, b, c, d, rfl⟩ := h3 v
      rw [LinearMap.neg_apply, bilinearForm_typeAffineA₃, bilinearForm_typeAffineA₃]
      ring
  · rintro x (rfl | rfl | rfl | rfl)
    exacts [h1, HorizontalRootSanity.neg_mem _ h1, h2, HorizontalRootSanity.neg_mem _ h2]

/-- **Two components.** Type `Ã₃` has two components for the Coxeter element `s₀ s₂ s₁ s₃`, and the
component of the root of `e₀ + e₁` consists of this root and its opposite. -/
theorem horizontalComponent_typeAffineA₃ :
    horizontalComponent typeAffineA₃ coxeterA₃ (bilinearForm typeAffineA₃ ![1, 1, 0, 0]) =
      {bilinearForm typeAffineA₃ ![1, 1, 0, 0], -bilinearForm typeAffineA₃ ![1, 1, 0, 0]} := by
  have hH := horizontalRootSystem_typeAffineA₃
  apply Set.Subset.antisymm
  · refine component_subset_of_orthogonal (.inl rfl) fun y hy γ hγ => ?_
    have h1 : bilinearForm typeAffineA₃ γ ![1, 1, 0, 0] = 0 := by
      have h2 := hγ.1
      rw [hH] at h2
      rcases h2 with h2 | h2 | h2 | h2
      · exact absurd (.inl h2) hγ.2
      · exact absurd (.inr h2) hγ.2
      · rw [h2, bilinearForm_typeAffineA₃]
        norm_num
      · rw [h2, LinearMap.neg_apply, bilinearForm_typeAffineA₃]
        norm_num
    rw [bilinearForm_swap] at h1
    rcases hy with rfl | rfl
    · exact h1
    · rw [LinearMap.neg_apply, h1, neg_zero]
  · rintro y (rfl | rfl)
    · exact self_mem _ _
    · refine .single ⟨?_, ?_, -![1, 1, 0, 0], map_neg _ _, ?_⟩
      · rw [hH]
        exact .inl rfl
      · rw [hH]
        exact .inr (.inl rfl)
      · rw [map_neg, bilinearForm_typeAffineA₃]
        norm_num

/-- The factor of the product of the reflections in `e₀ + e₁` and `e₁ + e₂` in the component of
`e₀ + e₁` is the reflection in `e₀ + e₁`. -/
theorem isHorizontalFactor_typeAffineA₃ :
    IsHorizontalFactor typeAffineA₃ coxeterA₃ (bilinearForm typeAffineA₃ ![1, 1, 0, 0])
      (reflection typeAffineA₃ ![1, 1, 0, 0] * reflection typeAffineA₃ ![0, 1, 1, 0])
      (reflection typeAffineA₃ ![1, 1, 0, 0]) := by
  have h1 := (mem_rootsAlong_typeAffineA₃ (α := ![1, 1, 0, 0])).2 (.inl ⟨0, .inl (by simp)⟩)
  have h2 := (mem_rootsAlong_typeAffineA₃ (α := ![0, 1, 1, 0])).2 (.inr ⟨0, .inl (by simp)⟩)
  refine ⟨Subgroup.subset_closure ⟨_, ⟨h1.1, self_mem _ _⟩, rfl⟩, ?_⟩
  rw [inv_mul_cancel_left]
  refine Subgroup.subset_closure ⟨_, ⟨h2.1, h2.2, ?_⟩, rfl⟩
  rw [horizontalComponent_typeAffineA₃]
  have h3 : bilinearForm typeAffineA₃ ![0, 1, 1, 0] ![0, 1, 1, 0] = 1 := form_self h2.1
  rintro (h | h) <;> rw [h] at h3
  · rw [bilinearForm_typeAffineA₃] at h3
    norm_num at h3
  · rw [LinearMap.neg_apply, bilinearForm_typeAffineA₃] at h3
    norm_num at h3

end Published3.Coxeter.HorizontalComponentSanity
