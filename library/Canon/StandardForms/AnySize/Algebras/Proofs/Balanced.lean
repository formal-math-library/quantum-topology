import Canon.Morita.RelativeTensor

/-!
# Bilinear maps that present a relative tensor product

For `k`-spaces `M`, `A`, `N` and bilinear maps `r : M → A → M`, `l : A → N → N`, a bilinear map
`c : M → N → L` is a balanced tensor product when every bilinear map `f` out of `M × N` with
`f (r m a) n = f m (l a n)` factors through `c` in exactly one way.  Neither `A` nor the two
actions need satisfy any law, so the notion applies alike to tensor products over an algebra and,
with scalars for `A`, over the ground field.

## Main results

* `StandardForms.AnySize.Algebras.IsBalanced.equiv`: uniqueness.
* `StandardForms.AnySize.Algebras.IsBalanced.assocRight`, `assocLeft`: cancellation in an
  associative square.
* `StandardForms.AnySize.Algebras.isBalanced_tmul`: the relative tensor product is one.
-/

universe u

namespace StandardForms.AnySize.Algebras

variable {k : Type u} [CommRing k] {M A N L : Type u}
  [AddCommGroup M] [Module k M] [AddCommGroup A] [Module k A] [AddCommGroup N] [Module k N]
  [AddCommGroup L] [Module k L]

/-- A bilinear map `c` presents the tensor product of `M` and `N` balanced over the two actions
`r` and `l`. -/
structure IsBalanced (r : M →ₗ[k] A →ₗ[k] M) (l : A →ₗ[k] N →ₗ[k] N)
    (c : M →ₗ[k] N →ₗ[k] L) : Prop where
  /-- The map is balanced over the two actions. -/
  balanced : ∀ m a n, c (r m a) n = c m (l a n)
  /-- Every balanced bilinear map factors through it in exactly one way. -/
  existsUnique : ∀ (Z : Type u) [AddCommGroup Z] [Module k Z] (f : M →ₗ[k] N →ₗ[k] Z),
    (∀ m a n, f (r m a) n = f m (l a n)) → ∃! g : L →ₗ[k] Z, c.compr₂ g = f

namespace IsBalanced

variable {r : M →ₗ[k] A →ₗ[k] M} {l : A →ₗ[k] N →ₗ[k] N} {c : M →ₗ[k] N →ₗ[k] L}
  {Z : Type u} [AddCommGroup Z] [Module k Z]

/-- The linear map given by a balanced bilinear map. -/
noncomputable def lift (h : IsBalanced r l c) (f : M →ₗ[k] N →ₗ[k] Z)
    (hf : ∀ m a n, f (r m a) n = f m (l a n)) : L →ₗ[k] Z :=
  (h.existsUnique Z f hf).choose

/-- The lift takes a pure tensor to the value of the bilinear map. -/
@[simp]
theorem lift_apply (h : IsBalanced r l c) (f : M →ₗ[k] N →ₗ[k] Z)
    (hf : ∀ m a n, f (r m a) n = f m (l a n)) (m : M) (n : N) :
    h.lift f hf (c m n) = f m n :=
  LinearMap.congr_fun₂ (h.existsUnique Z f hf).choose_spec.1 m n

/-- Linear maps that agree on pure tensors are equal. -/
theorem hom_ext (h : IsBalanced r l c) {g g' : L →ₗ[k] Z}
    (e : ∀ m n, g (c m n) = g' (c m n)) : g = g' :=
  (h.existsUnique Z (c.compr₂ g') fun m a n => congrArg g' (h.balanced m a n)).unique
    (LinearMap.ext₂ e) rfl

/-- Pure tensors span. -/
theorem induction_on (h : IsBalanced r l c) {motive : L → Prop} (z : L) (zero : motive 0)
    (tmul : ∀ m n, motive (c m n)) (add : ∀ x y, motive x → motive y → motive (x + y)) :
    motive z := by
  let W : Submodule k L := Submodule.span k (Set.range fun p : M × N => c p.1 p.2)
  have e : W.mkQ = 0 := h.hom_ext fun m n =>
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.subset_span ⟨(m, n), rfl⟩)
  have hz : z ∈ W := (Submodule.Quotient.mk_eq_zero W).1 (LinearMap.congr_fun e z)
  refine Submodule.span_induction (p := fun x _ => ∀ s : k, motive (s • x)) ?_ ?_ ?_ ?_ hz 1
    |> fun t => by simpa using t
  · rintro _ ⟨⟨m, n⟩, rfl⟩ s
    simpa using tmul (s • m) n
  · simpa using fun _ : k => zero
  · intro x y _ _ hx hy s
    simpa [smul_add] using add _ _ (hx s) (hy s)
  · intro a x _ hx s
    simpa [smul_smul] using hx (s * a)

/-- Two balanced tensor products of the same pair are canonically isomorphic. -/
noncomputable def equiv {L' : Type u} [AddCommGroup L'] [Module k L'] {c' : M →ₗ[k] N →ₗ[k] L'}
    (h : IsBalanced r l c) (h' : IsBalanced r l c') : L ≃ₗ[k] L' :=
  LinearEquiv.ofLinearMap (h.lift c' h'.balanced) (h'.lift c h.balanced)
    (h'.hom_ext fun m n => by simp) (h.hom_ext fun m n => by simp)

/-- The canonical isomorphism on pure tensors. -/
@[simp]
theorem equiv_apply {L' : Type u} [AddCommGroup L'] [Module k L'] {c' : M →ₗ[k] N →ₗ[k] L'}
    (h : IsBalanced r l c) (h' : IsBalanced r l c') (m : M) (n : N) :
    h.equiv h' (c m n) = c' m n :=
  h.lift_apply c' h'.balanced m n

/-- A tensor product followed by a linear isomorphism is a tensor product. -/
theorem comp_equiv {L' : Type u} [AddCommGroup L'] [Module k L'] (h : IsBalanced r l c)
    (e : L ≃ₗ[k] L') : IsBalanced r l (c.compr₂ e.toLinearMap) where
  balanced m a n := congrArg e (h.balanced m a n)
  existsUnique Z _ _ f hf := by
    refine ⟨h.lift f hf ∘ₗ e.symm.toLinearMap, LinearMap.ext₂ fun m n => by simp, fun g hg => ?_⟩
    refine LinearMap.ext fun z => ?_
    obtain ⟨w, rfl⟩ := e.surjective z
    have h' : g ∘ₗ e.toLinearMap = h.lift f hf :=
      h.hom_ext fun m n => (LinearMap.congr_fun₂ hg m n).trans (h.lift_apply f hf m n).symm
    simpa using LinearMap.congr_fun h' w

/-- The tensor product in the opposite order. -/
theorem flip (h : IsBalanced r l c) : IsBalanced l.flip r.flip c.flip where
  balanced n a m := (h.balanced m a n).symm
  existsUnique Z _ _ f hf := by
    obtain ⟨g, hg, hu⟩ := h.existsUnique Z f.flip fun m a n => (hf n a m).symm
    exact ⟨g, LinearMap.ext₂ fun n m => LinearMap.congr_fun₂ hg m n,
      fun g' hg' => hu g' (LinearMap.ext₂ fun m n => LinearMap.congr_fun₂ hg' n m)⟩

end IsBalanced

section Square

variable {M₁₂ M₂₃ M₃₄ M₁₃ M₂₄ M₁₄ A₂ A₃ : Type u}
  [AddCommGroup M₁₂] [Module k M₁₂] [AddCommGroup M₂₃] [Module k M₂₃]
  [AddCommGroup M₃₄] [Module k M₃₄] [AddCommGroup M₁₃] [Module k M₁₃]
  [AddCommGroup M₂₄] [Module k M₂₄] [AddCommGroup M₁₄] [Module k M₁₄]
  [AddCommGroup A₂] [Module k A₂] [AddCommGroup A₃] [Module k A₃]
  {r₂ : M₁₂ →ₗ[k] A₂ →ₗ[k] M₁₂} {l₂₃ : A₂ →ₗ[k] M₂₃ →ₗ[k] M₂₃} {l₂₄ : A₂ →ₗ[k] M₂₄ →ₗ[k] M₂₄}
  {r₂₃ : M₂₃ →ₗ[k] A₃ →ₗ[k] M₂₃} {r₁₃ : M₁₃ →ₗ[k] A₃ →ₗ[k] M₁₃} {l₃ : A₃ →ₗ[k] M₃₄ →ₗ[k] M₃₄}
  {c₁₂₃ : M₁₂ →ₗ[k] M₂₃ →ₗ[k] M₁₃} {c₂₃₄ : M₂₃ →ₗ[k] M₃₄ →ₗ[k] M₂₄}
  {c₁₂₄ : M₁₂ →ₗ[k] M₂₄ →ₗ[k] M₁₄} {c₁₃₄ : M₁₃ →ₗ[k] M₃₄ →ₗ[k] M₁₄}

/-- If three faces of an associative square are tensor products, the face composing the first
two factors first is one: `(M ⊗ N) ⊗ Q` is `M ⊗ (N ⊗ Q)`. -/
theorem IsBalanced.assocRight (h₁₂₃ : IsBalanced r₂ l₂₃ c₁₂₃)
    (h₂₃₄ : IsBalanced r₂₃ l₃ c₂₃₄) (h₁₂₄ : IsBalanced r₂ l₂₄ c₁₂₄)
    (hr : ∀ a b x, c₁₂₃ a (r₂₃ b x) = r₁₃ (c₁₂₃ a b) x)
    (hl : ∀ x b d, c₂₃₄ (l₂₃ x b) d = l₂₄ x (c₂₃₄ b d))
    (hassoc : ∀ a b d, c₁₃₄ (c₁₂₃ a b) d = c₁₂₄ a (c₂₃₄ b d)) :
    IsBalanced r₁₃ l₃ c₁₃₄ where
  balanced m a n := by
    induction m using h₁₂₃.induction_on with
    | zero => simp
    | tmul p q => rw [← hr, hassoc, hassoc, h₂₃₄.balanced]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  existsUnique Z _ _ f hf := by
    have hb : ∀ p b x d, (f ∘ₗ c₁₂₃ p) (r₂₃ b x) d = (f ∘ₗ c₁₂₃ p) b (l₃ x d) := fun p b x d => by
      simp [hr, hf]
    let G : M₁₂ →ₗ[k] M₂₄ →ₗ[k] Z :=
      { toFun := fun p => h₂₃₄.lift (f ∘ₗ c₁₂₃ p) (hb p)
        map_add' := fun p p' => h₂₃₄.hom_ext fun b d => by simp
        map_smul' := fun s p => h₂₃₄.hom_ext fun b d => by simp }
    have hG : ∀ p a q, G (r₂ p a) q = G p (l₂₄ a q) := fun p a q => by
      induction q using h₂₃₄.induction_on with
      | zero => simp
      | tmul b d => simp [G, ← hl, h₁₂₃.balanced]
      | add p q hp hq => simp only [map_add, hp, hq]
    refine ⟨h₁₂₄.lift G hG, LinearMap.ext₂ fun m n => ?_, fun g hg => h₁₂₄.hom_ext fun p q => ?_⟩
    · induction m using h₁₂₃.induction_on with
      | zero => simp
      | tmul p q =>
        rw [LinearMap.compr₂_apply, hassoc, IsBalanced.lift_apply]
        exact h₂₃₄.lift_apply _ (hb p) q n
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    · induction q using h₂₃₄.induction_on with
      | zero => simp
      | tmul b d =>
        rw [IsBalanced.lift_apply, ← hassoc]
        exact (LinearMap.congr_fun₂ hg _ _).trans (h₂₃₄.lift_apply _ (hb p) b d).symm
      | add p q hp hq => simp only [map_add, hp, hq]

/-- If three faces of an associative square are tensor products, the face composing the last
two factors first is one: `M ⊗ (N ⊗ Q)` is `(M ⊗ N) ⊗ Q`. -/
theorem IsBalanced.assocLeft (h₁₂₃ : IsBalanced r₂ l₂₃ c₁₂₃)
    (h₂₃₄ : IsBalanced r₂₃ l₃ c₂₃₄) (h₁₃₄ : IsBalanced r₁₃ l₃ c₁₃₄)
    (hr : ∀ a b x, c₁₂₃ a (r₂₃ b x) = r₁₃ (c₁₂₃ a b) x)
    (hl : ∀ x b d, c₂₃₄ (l₂₃ x b) d = l₂₄ x (c₂₃₄ b d))
    (hassoc : ∀ a b d, c₁₃₄ (c₁₂₃ a b) d = c₁₂₄ a (c₂₃₄ b d)) :
    IsBalanced r₂ l₂₄ c₁₂₄ :=
  (IsBalanced.assocRight h₂₃₄.flip h₁₂₃.flip h₁₃₄.flip (r₁₃ := l₂₄.flip)
    (c₁₃₄ := c₁₂₄.flip)
    (fun d b x => hl x b d) (fun x b a => hr a b x) fun d b a => (hassoc a b d).symm).flip

end Square

namespace IsBalanced

variable {r : M →ₗ[k] A →ₗ[k] M} {l : A →ₗ[k] N →ₗ[k] N} {c : M →ₗ[k] N →ₗ[k] L}

/-- Transport of a tensor product along linear equivalences of all four spaces that commute with
the two actions. -/
theorem congr {M' A' N' L' : Type u} [AddCommGroup M'] [Module k M'] [AddCommGroup A']
    [Module k A'] [AddCommGroup N'] [Module k N'] [AddCommGroup L'] [Module k L']
    {r' : M' →ₗ[k] A' →ₗ[k] M'} {l' : A' →ₗ[k] N' →ₗ[k] N'} {c' : M' →ₗ[k] N' →ₗ[k] L'}
    (h : IsBalanced r l c) (eM : M ≃ₗ[k] M') (eA : A ≃ₗ[k] A') (eN : N ≃ₗ[k] N')
    (eL : L ≃ₗ[k] L') (hr : ∀ m a, r' (eM m) (eA a) = eM (r m a))
    (hl : ∀ a n, l' (eA a) (eN n) = eN (l a n))
    (hc : ∀ m n, c' (eM m) (eN n) = eL (c m n)) : IsBalanced r' l' c' where
  balanced m' a' n' := by
    obtain ⟨m, rfl⟩ := eM.surjective m'
    obtain ⟨a, rfl⟩ := eA.surjective a'
    obtain ⟨n, rfl⟩ := eN.surjective n'
    rw [hr, hl, hc, hc, h.balanced]
  existsUnique Z _ _ f hf := by
    have hb : ∀ m a n, (f.compl₁₂ eM.toLinearMap eN.toLinearMap) (r m a) n =
        (f.compl₁₂ eM.toLinearMap eN.toLinearMap) m (l a n) := fun m a n => by
      simp [← hr, ← hl, hf]
    refine ⟨h.lift _ hb ∘ₗ eL.symm.toLinearMap, LinearMap.ext₂ fun m' n' => ?_, fun g hg => ?_⟩
    · obtain ⟨m, rfl⟩ := eM.surjective m'
      obtain ⟨n, rfl⟩ := eN.surjective n'
      simp [hc]
    · refine LinearMap.ext fun z' => ?_
      obtain ⟨z, rfl⟩ := eL.surjective z'
      have e : g ∘ₗ eL.toLinearMap = h.lift _ hb := h.hom_ext fun m n => by
        simpa [hc] using LinearMap.congr_fun₂ hg (eM m) (eN n)
      simpa using LinearMap.congr_fun e z

/-- The map of tensor products given by maps of the factors that commute with the actions. -/
noncomputable def map {M' A' N' L' : Type u} [AddCommGroup M'] [Module k M'] [AddCommGroup A']
    [Module k A'] [AddCommGroup N'] [Module k N'] [AddCommGroup L'] [Module k L']
    {r' : M' →ₗ[k] A' →ₗ[k] M'} {l' : A' →ₗ[k] N' →ₗ[k] N'} {c' : M' →ₗ[k] N' →ₗ[k] L'}
    (h : IsBalanced r l c) (h' : IsBalanced r' l' c') (f : M →ₗ[k] M') (e : A →ₗ[k] A')
    (g : N →ₗ[k] N') (hr : ∀ m a, f (r m a) = r' (f m) (e a))
    (hl : ∀ a n, g (l a n) = l' (e a) (g n)) : L →ₗ[k] L' :=
  h.lift (c'.compl₁₂ f g) fun m a n => by simp [hr, hl, h'.balanced]

/-- The map of tensor products on a pure tensor. -/
@[simp]
theorem map_apply {M' A' N' L' : Type u} [AddCommGroup M'] [Module k M'] [AddCommGroup A']
    [Module k A'] [AddCommGroup N'] [Module k N'] [AddCommGroup L'] [Module k L']
    {r' : M' →ₗ[k] A' →ₗ[k] M'} {l' : A' →ₗ[k] N' →ₗ[k] N'} {c' : M' →ₗ[k] N' →ₗ[k] L'}
    (h : IsBalanced r l c) (h' : IsBalanced r' l' c') (f : M →ₗ[k] M') (e : A →ₗ[k] A')
    (g : N →ₗ[k] N') (hr : ∀ m a, f (r m a) = r' (f m) (e a))
    (hl : ∀ a n, g (l a n) = l' (e a) (g n)) (m : M) (n : N) :
    h.map h' f e g hr hl (c m n) = c' (f m) (g n) := by
  simp [map]

end IsBalanced

/-- A left unit law presents the tensor product with the algebra itself: if `one` acts as the
identity, then `A ⊗_A N` is `N`. -/
theorem isBalanced_of_left_unit (μ : A →ₗ[k] A →ₗ[k] A) (l : A →ₗ[k] N →ₗ[k] N) (one : A)
    (one_μ : ∀ a, μ one a = a) (l_one : ∀ n, l one n = n)
    (l_assoc : ∀ a b n, l (μ a b) n = l a (l b n)) : IsBalanced μ l l where
  balanced := l_assoc
  existsUnique Z _ _ f hf :=
    ⟨f one, LinearMap.ext₂ fun a n => by simp [← hf, one_μ], fun g hg =>
      LinearMap.ext fun n => by simpa [l_one] using LinearMap.congr_fun₂ hg one n⟩

/-- A right unit law presents the tensor product with the algebra itself: `M ⊗_A A` is `M`. -/
theorem isBalanced_of_right_unit (μ : A →ₗ[k] A →ₗ[k] A) (r : M →ₗ[k] A →ₗ[k] M) (one : A)
    (μ_one : ∀ a, μ a one = a) (r_one : ∀ m, r m one = m)
    (r_assoc : ∀ m a b, r m (μ a b) = r (r m a) b) : IsBalanced r μ r :=
  (isBalanced_of_left_unit μ.flip r.flip one μ_one r_one
    fun b a m => r_assoc m a b).flip

section External

open scoped TensorProduct

/-- The tensor product over `k` is balanced over scalars. -/
theorem isBalanced_mk :
    IsBalanced (LinearMap.lsmul k M).flip (LinearMap.lsmul k N) (TensorProduct.mk k M N) where
  balanced m a n := TensorProduct.smul_tmul a m n
  existsUnique _ _ _ f _ :=
    ⟨TensorProduct.lift f, LinearMap.ext₂ fun m n => TensorProduct.lift.tmul m n,
      fun _ hg => TensorProduct.ext (hg.trans (LinearMap.ext₂ fun m n =>
        (TensorProduct.lift.tmul m n).symm))⟩

variable {M' A' N' L' M₂ A₂ N₂ L₂ : Type u}
  [AddCommGroup M'] [Module k M'] [AddCommGroup A'] [Module k A'] [AddCommGroup N'] [Module k N']
  [AddCommGroup L'] [Module k L'] [AddCommGroup M₂] [Module k M₂] [AddCommGroup A₂]
  [Module k A₂] [AddCommGroup N₂] [Module k N₂] [AddCommGroup L₂] [Module k L₂]
  {r : M →ₗ[k] A →ₗ[k] M} {l : A →ₗ[k] N →ₗ[k] N} {c : M →ₗ[k] N →ₗ[k] L}
  {r' : M' →ₗ[k] A' →ₗ[k] M'} {l' : A' →ₗ[k] N' →ₗ[k] N'} {c' : M' →ₗ[k] N' →ₗ[k] L'}
  {r₂ : M₂ →ₗ[k] A₂ →ₗ[k] M₂} {l₂ : A₂ →ₗ[k] N₂ →ₗ[k] N₂} {c₂ : M₂ →ₗ[k] N₂ →ₗ[k] L₂}
  {pM : M →ₗ[k] M' →ₗ[k] M₂} {pA : A →ₗ[k] A' →ₗ[k] A₂} {pN : N →ₗ[k] N' →ₗ[k] N₂}
  {pL : L →ₗ[k] L' →ₗ[k] L₂}

/-- The tensor product over `k` of two balanced tensor products: with `M₂ = M ⊗ M'`, and likewise
for the algebra and for `N` and `L`, and all operations of the products taken factor by factor,
`c₂` presents `M₂ ⊗_(A ⊗ A') N₂` if `c` and `c'` present the factors. -/
theorem IsBalanced.external (h : IsBalanced r l c) (h' : IsBalanced r' l' c')
    (hM : IsBalanced (LinearMap.lsmul k M).flip (LinearMap.lsmul k M') pM)
    (hA : IsBalanced (LinearMap.lsmul k A).flip (LinearMap.lsmul k A') pA)
    (hN : IsBalanced (LinearMap.lsmul k N).flip (LinearMap.lsmul k N') pN)
    (hL : IsBalanced (LinearMap.lsmul k L).flip (LinearMap.lsmul k L') pL)
    (one : A) (one' : A') (r_one : ∀ m, r m one = m) (r'_one : ∀ m, r' m one' = m)
    (l_one : ∀ n, l one n = n) (l'_one : ∀ n, l' one' n = n)
    (hr : ∀ m m' a a', r₂ (pM m m') (pA a a') = pM (r m a) (r' m' a'))
    (hl : ∀ a a' n n', l₂ (pA a a') (pN n n') = pN (l a n) (l' a' n'))
    (hc : ∀ m m' n n', c₂ (pM m m') (pN n n') = pL (c m n) (c' m' n')) :
    IsBalanced r₂ l₂ c₂ where
  balanced x a y := by
    induction x using hM.induction_on with
    | zero => simp
    | tmul m m' =>
      induction a using hA.induction_on with
      | zero => simp
      | tmul a a' =>
        induction y using hN.induction_on with
        | zero => simp
        | tmul n n' => rw [hr, hl, hc, hc, h.balanced, h'.balanced]
        | add p q hp hq => simp only [map_add, hp, hq]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
  existsUnique Z _ _ f hf := by
    have hb : ∀ m n m' a' n', (f.compl₁₂ (pM m) (pN n)) (r' m' a') n' =
        (f.compl₁₂ (pM m) (pN n)) m' (l' a' n') := fun m n m' a' n' => by
      simpa [hr, hl, r_one, l_one] using hf (pM m m') (pA one a') (pN n n')
    let F (m : M) (n : N) : L' →ₗ[k] Z := h'.lift (f.compl₁₂ (pM m) (pN n)) (hb m n)
    let G : M →ₗ[k] N →ₗ[k] L' →ₗ[k] Z := LinearMap.mk₂ k F
      (fun m₁ m₂ n => h'.hom_ext fun m' n' => by simp [F])
      (fun s m n => h'.hom_ext fun m' n' => by simp [F])
      (fun m n₁ n₂ => h'.hom_ext fun m' n' => by simp [F])
      (fun s m n => h'.hom_ext fun m' n' => by simp [F])
    have hG : ∀ m a n, G (r m a) n = G m (l a n) := fun m a n => h'.hom_ext fun m' n' => by
      simpa [G, F, hr, hl, r'_one, l'_one] using hf (pM m m') (pA a one') (pN n n')
    let H : L →ₗ[k] L' →ₗ[k] Z := h.lift G hG
    have hbal : ∀ x (s : k) y, H ((LinearMap.lsmul k L).flip x s) y =
        H x (LinearMap.lsmul k L' s y) := fun x s y => by simp
    refine ⟨hL.lift H hbal, LinearMap.ext₂ fun x y => ?_, fun g hg => ?_⟩
    · induction x using hM.induction_on with
      | zero => simp
      | tmul m m' =>
        induction y using hN.induction_on with
        | zero => simp
        | tmul n n' => simp [hc, H, G, F]
        | add p q hp hq => simp only [map_add, hp, hq]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    · refine hL.hom_ext fun x y => ?_
      induction x using h.induction_on with
      | zero => simp
      | tmul m n =>
        induction y using h'.induction_on with
        | zero => simp
        | tmul m' n' =>
          rw [← hc]
          refine (LinearMap.congr_fun₂ hg _ _).trans ?_
          rw [hc, IsBalanced.lift_apply]
          simp [H, G, F]
        | add p q hp hq => simp only [map_add, hp, hq]
      | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]

end External

section RelativeTensor

open Morita MulOpposite

variable {B C D : Type u} [Ring B] [Algebra k B] [Ring C] [Algebra k C] [Ring D] [Algebra k D]

/-- The relative tensor product of two bimodules presents the tensor product balanced over the
two inner actions. -/
theorem isBalanced_tmul {X Y : Type u} [AddCommGroup X] [Module k X] [AddCommGroup Y]
    [Module k Y] (s : Bimodule k B C X) (t : Bimodule k C D Y) :
    IsBalanced ((s.rsmul.toLinearMap ∘ₗ (opLinearEquiv k).toLinearMap).flip)
      t.lsmul.toLinearMap (Bimodule.tmul s t) where
  balanced x b y := Bimodule.tmul_rsmul b x y
  existsUnique _ _ _ f hf :=
    ⟨Bimodule.Tensor.lift f fun b x y => hf x b y, LinearMap.ext₂ fun _ _ => rfl,
      fun _ hg => Bimodule.Tensor.ext hg⟩

end RelativeTensor

end StandardForms.AnySize.Algebras
