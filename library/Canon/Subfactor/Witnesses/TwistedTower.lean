import Canon.Subfactor.Witnesses.JonesTowerAmplification

/-!
# A Jones tower twisted by an automorphism 

`C` is a star-algebra with a faithful normalised trace `φ`, `A` a star-subalgebra and `U` a unitary
of `C` that normalises `A`. On the amplified tower of matrix algebras
`C ⊆ M_2 ⊗ C ⊆ M_2 ⊗ M_2 ⊗ C ⊆ ⋯` let `D a = e₀₀ ⊗ 1 + e₁₁ ⊗ U` (site `a` even) or
`e₀₀ ⊗ 1 + e₁₁ ⊗ U⋆` (site `a` odd), and `V k = D 0 * ⋯ * D (k - 1)`. The twisted level `k` is
`V k * (M_2^{⊗ k} ⊗ A) * (V k)⋆`. Level `0` is `1 ⊗ A`, level `1` is
`{[[a, b U⋆], [U c, U d U⋆]] : a b c d ∈ A}`, in which `1 ⊗ A` sits as `a ↦ diag (a, a)`:
after conjugation by `diag (1, U⋆)` this is the inclusion `a ↦ diag (a, U⋆ a U)` of `A` in
`M_2(A)`. The twisted levels, with the Jones projections `e k ⊗ 1` and the trace `tr ⊗ φ`, have
the algebraic properties of the iterated basic construction.
-/

open scoped TensorProduct
open TensorTower

namespace Subfactor

namespace TwistedTower

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {C : Type*} [Ring C] [StarRing C] [Algebra ℂ C] [StarModule ℂ C]

/-- The amplification `S ⊗ A` of a star-subalgebra `S` of `B` by a star-subalgebra `A` of `C`:
the span in `B ⊗ C` of the pure tensors `t ⊗ a` with `t` in `S` and `a` in `A`. -/
def ampSub (S : StarSubalgebra ℂ B) (A : StarSubalgebra ℂ C) : StarSubalgebra ℂ (B ⊗[ℂ] C) where
  carrier := Submodule.span ℂ {z : B ⊗[ℂ] C | ∃ t ∈ S, ∃ a ∈ A, z = t ⊗ₜ[ℂ] a}
  mul_mem' := by
    intro x y hx hy
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, ha, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨s, hs, b, hb, rfl⟩ := hy
        rw [Algebra.TensorProduct.tmul_mul_tmul]
        exact Submodule.subset_span ⟨t * s, mul_mem ht hs, a * b, mul_mem ha hb, rfl⟩
      | zero => rw [mul_zero]; exact Submodule.zero_mem _
      | add y z _ _ hy hz => rw [mul_add]; exact Submodule.add_mem _ hy hz
      | smul c y _ hy => rw [mul_smul_comm]; exact Submodule.smul_mem _ c hy
    | zero => rw [zero_mul]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [add_mul]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hx
  one_mem' := Submodule.subset_span ⟨1, one_mem S, 1, one_mem A, Algebra.TensorProduct.one_def⟩
  add_mem' := fun hx hy => Submodule.add_mem _ hx hy
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' := by
    intro c
    rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span ⟨1, one_mem S, 1, one_mem A, Algebra.TensorProduct.one_def⟩)
  star_mem' := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨t, ht, a, ha, rfl⟩ := hx
      rw [TensorProduct.star_tmul]
      exact Submodule.subset_span ⟨star t, star_mem ht, star a, star_mem ha, rfl⟩
    | zero => rw [star_zero]; exact Submodule.zero_mem _
    | add x z _ _ hx hz => rw [star_add]; exact Submodule.add_mem _ hx hz
    | smul c x _ hx => rw [star_smul]; exact Submodule.smul_mem _ _ hx

/-- The diagonal unitary of the site `a`, as an element: `e₀₀ ⊗ 1 + e₁₁ ⊗ U` for even `a` and
`e₀₀ ⊗ 1 + e₁₁ ⊗ U⋆` for odd `a`. -/
noncomputable def siteTwistElem (U : C) (a : ℕ) : TensorTower 2 ⊗[ℂ] C :=
  siteUnit a 0 0 ⊗ₜ[ℂ] (1 : C) + siteUnit a 1 1 ⊗ₜ[ℂ] (if Even a then U else star U)

/-- The diagonal element `e₀₀ ⊗ 1 + e₁₁ ⊗ w` of the site `a`, for an element `w` of `C`. -/
private noncomputable def diag (a : ℕ) (w : C) : TensorTower 2 ⊗[ℂ] C :=
  siteUnit a 0 0 ⊗ₜ[ℂ] (1 : C) + siteUnit a 1 1 ⊗ₜ[ℂ] w

omit [StarRing C] [StarModule ℂ C] in
/-- Diagonal elements of one site multiply entrywise. -/
private theorem diag_mul_diag (a : ℕ) (w w' : C) : diag a w * diag a w' = diag a (w * w') := by
  unfold diag
  rw [add_mul, mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, siteUnit_mul_siteUnit_same, siteUnit_mul_siteUnit_same,
    siteUnit_mul_siteUnit_of_ne a (by decide), siteUnit_mul_siteUnit_of_ne a (by decide),
    TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero, zero_add, mul_one]

omit [StarRing C] [StarModule ℂ C] in
/-- The diagonal element with entries `1`, `1` is the unit. -/
private theorem diag_one (a : ℕ) : diag a (1 : C) = 1 := by
  unfold diag
  rw [← TensorProduct.add_tmul, ← Fin.sum_univ_two (fun k : Fin 2 => siteUnit (n := 2) a k k),
    sum_siteUnit_diag, Algebra.TensorProduct.one_def]

/-- The adjoint of a diagonal element. -/
private theorem star_diag (a : ℕ) (w : C) : star (diag a w) = diag a (star w) := by
  unfold diag
  rw [star_add, TensorProduct.star_tmul, TensorProduct.star_tmul, star_siteUnit, star_siteUnit,
    star_one]

omit [StarRing C] [StarModule ℂ C] in
/-- A diagonal element of the site `a` commutes with `y ⊗ 1` for `y` in a local algebra of sites
other than `a`. -/
private theorem diag_mul_tmul_one {a : ℕ} {T : Finset ℕ} (ha : a ∉ T) {y : TensorTower 2}
    (hy : y ∈ loc 2 T) (w : C) :
    diag a w * y ⊗ₜ[ℂ] (1 : C) = y ⊗ₜ[ℂ] (1 : C) * diag a w := by
  unfold diag
  rw [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    siteUnit_commute ha 0 0 hy, siteUnit_commute ha 1 1 hy, mul_one, mul_one, one_mul]

omit [StarRing C] [StarModule ℂ C] in
/-- Conjugation of `x ⊗ c` by diagonal elements of the site `a`, for `x` in a local algebra of
sites other than `a`. -/
private theorem diag_mul_tmul_mul_diag {a : ℕ} {T : Finset ℕ} (ha : a ∉ T) {x : TensorTower 2}
    (hx : x ∈ loc 2 T) (w w' c : C) :
    diag a w * x ⊗ₜ[ℂ] c * diag a w' =
      (x * siteUnit a 0 0) ⊗ₜ[ℂ] c + (x * siteUnit a 1 1) ⊗ₜ[ℂ] (w * c * w') := by
  unfold diag
  simp only [add_mul, mul_add, Algebra.TensorProduct.tmul_mul_tmul, siteUnit_commute ha 0 0 hx,
    siteUnit_commute ha 1 1 hx, mul_assoc x, siteUnit_mul_siteUnit_same, one_mul, mul_one]
  rw [siteUnit_mul_siteUnit_of_ne a (by decide), siteUnit_mul_siteUnit_of_ne a (by decide),
    mul_zero, TensorProduct.zero_tmul, TensorProduct.zero_tmul, add_zero, zero_add]

/-- A matrix unit of the site `b` acts on the projection onto the maximally entangled vector of
the sites `a`, `b` as the transposed matrix unit of the site `a`. -/
private theorem siteUnit_mul_jonesAt {a b : ℕ} (hab : a ≠ b) (k l : Fin 2) :
    siteUnit (n := 2) b k l * jonesAt a b = siteUnit a l k * jonesAt a b := by
  unfold jonesAt
  rw [mul_smul_comm, mul_smul_comm, siteUnit_mul_pairSum_transpose hab]

/-- The right-handed form of `siteUnit_mul_jonesAt`. -/
private theorem jonesAt_mul_siteUnit {a b : ℕ} (hab : a ≠ b) (k l : Fin 2) :
    jonesAt (n := 2) a b * siteUnit b k l = jonesAt a b * siteUnit a l k := by
  have h := congrArg star (siteUnit_mul_jonesAt hab l k)
  rwa [star_mul, star_mul, star_jonesAt hab, star_siteUnit, star_siteUnit] at h

omit [StarRing C] [StarModule ℂ C] in
/-- On the projection onto the maximally entangled vector of the sites `a`, `b`, a diagonal
element of the site `b` acts as the same diagonal element of the site `a`. -/
private theorem diag_mul_jonesAt {a b : ℕ} (hab : a ≠ b) (w : C) :
    diag b w * jonesAt a b ⊗ₜ[ℂ] (1 : C) = diag a w * jonesAt a b ⊗ₜ[ℂ] (1 : C) := by
  unfold diag
  rw [add_mul, add_mul, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    siteUnit_mul_jonesAt hab, siteUnit_mul_jonesAt hab]

omit [StarRing C] [StarModule ℂ C] in
/-- The right-handed form of `diag_mul_jonesAt`. -/
private theorem jonesAt_mul_diag {a b : ℕ} (hab : a ≠ b) (w : C) :
    jonesAt a b ⊗ₜ[ℂ] (1 : C) * diag b w = jonesAt a b ⊗ₜ[ℂ] (1 : C) * diag a w := by
  unfold diag
  rw [mul_add, mul_add, Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
    jonesAt_mul_siteUnit hab, jonesAt_mul_siteUnit hab]

omit [StarModule ℂ C] in
/-- The diagonal element of a unitary at the site `a` is a diagonal element with a unitary
entry `w`, and the one at the site `a + 1` has the entry `w⋆`. -/
private theorem exists_siteTwistElem_eq (U : unitary C) (a : ℕ) :
    ∃ w : C, star w * w = 1 ∧ w * star w = 1 ∧ siteTwistElem (U : C) a = diag a w ∧
      siteTwistElem (U : C) (a + 1) = diag (a + 1) (star w) ∧
      (w = (U : C) ∨ w = star (U : C)) := by
  unfold siteTwistElem diag
  by_cases ha : Even a
  · refine ⟨(U : C), Unitary.coe_star_mul_self U, Unitary.coe_mul_star_self U, ?_, ?_, Or.inl rfl⟩
    · rw [if_pos ha]
    · rw [if_neg (by rw [Nat.even_add_one]; exact not_not.2 ha)]
  · refine ⟨star (U : C), ?_, ?_, ?_, ?_, Or.inr rfl⟩
    · rw [star_star]; exact Unitary.coe_mul_star_self U
    · rw [star_star]; exact Unitary.coe_star_mul_self U
    · rw [if_neg ha]
    · rw [if_pos (by rw [Nat.even_add_one]; exact ha), star_star]

/-- The diagonal element of a unitary is unitary. -/
private theorem siteTwistElem_mem_unitary (U : unitary C) (a : ℕ) :
    siteTwistElem (U : C) a ∈ unitary (TensorTower 2 ⊗[ℂ] C) := by
  obtain ⟨w, hw, hw', h, -, -⟩ := exists_siteTwistElem_eq U a
  rw [h, Unitary.mem_iff, star_diag, diag_mul_diag, diag_mul_diag, hw, hw', diag_one]
  exact ⟨rfl, rfl⟩

/-- The diagonal unitary of the site `a`. -/
noncomputable def siteTwist (U : unitary C) (a : ℕ) : unitary (TensorTower 2 ⊗[ℂ] C) :=
  ⟨siteTwistElem (U : C) a, siteTwistElem_mem_unitary U a⟩

/-- The product `D 0 * ⋯ * D (k - 1)` of the diagonal unitaries of the sites below `k`. -/
noncomputable def twistUnitary (U : unitary C) : ℕ → unitary (TensorTower 2 ⊗[ℂ] C)
  | 0 => 1
  | k + 1 => twistUnitary U k * siteTwist U k

/-- The level `k` of the twisted tower: the conjugate of `M_2^{⊗ k} ⊗ A` by the product of the
diagonal unitaries of the sites below `k`. -/
noncomputable def twistedLevel (A : StarSubalgebra ℂ C) (U : unitary C) (k : ℕ) :
    StarSubalgebra ℂ (TensorTower 2 ⊗[ℂ] C) :=
  (ampSub (level 2 k) A).map
    (Unitary.conjStarAlgAut ℂ (TensorTower 2 ⊗[ℂ] C) (twistUnitary U k) :
      TensorTower 2 ⊗[ℂ] C →⋆ₐ[ℂ] TensorTower 2 ⊗[ℂ] C)

/-- Membership in a twisted level. -/
theorem mem_twistedLevel {A : StarSubalgebra ℂ C} {U : unitary C} {k : ℕ}
    {x : TensorTower 2 ⊗[ℂ] C} :
    x ∈ twistedLevel A U k ↔ ∃ z ∈ ampSub (level 2 k) A,
      x = (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * z *
        star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) := by
  unfold twistedLevel
  rw [StarSubalgebra.mem_map]
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z, hz, rfl⟩

/-- Pure tensors with legs in `S` and `A` lie in the amplification of `S` by `A`. -/
private theorem tmul_mem_ampSub {S : StarSubalgebra ℂ B} {A : StarSubalgebra ℂ C} {t : B}
    (ht : t ∈ S) {a : C} (ha : a ∈ A) : t ⊗ₜ[ℂ] a ∈ ampSub S A :=
  Submodule.subset_span ⟨t, ht, a, ha, rfl⟩

/-- The amplification by a star-subalgebra of `C` lies in the amplification by `C`. -/
private theorem ampSub_le_ampLevel (S : StarSubalgebra ℂ B) (A : StarSubalgebra ℂ C) :
    ampSub S A ≤ JonesAmplification.ampLevel C S :=
  fun _ hx => Submodule.span_mono (by
    rintro z ⟨t, ht, a, -, hz⟩
    exact ⟨t, ht, a, hz⟩) hx

/-- The product of the diagonal unitaries of the sites below `k + 1`, as an element. -/
private theorem coe_twistUnitary_succ (U : unitary C) (k : ℕ) :
    (twistUnitary U (k + 1) : TensorTower 2 ⊗[ℂ] C) =
      (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * siteTwistElem (U : C) k :=
  rfl

/-- A diagonal matrix unit of the site `k` lies in the level `k + 1`. -/
private theorem siteUnit_mem_level (k : ℕ) (p : Fin 2) : siteUnit k p p ∈ level 2 (k + 1) :=
  loc_mono (Finset.singleton_subset_iff.2 (Finset.mem_range.2 (Nat.lt_succ_self k)))
    (siteUnit_mem_loc k p p)

/-- The product of the diagonal unitaries of the sites below `k` lies in the level `k` of the
amplified tower with coefficients in `C`. -/
private theorem twistUnitary_mem_ampLevel (U : unitary C) (k : ℕ) :
    (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) ∈ JonesAmplification.ampLevel C (level 2 k) := by
  induction k with
  | zero => exact one_mem _
  | succ k ih =>
    rw [coe_twistUnitary_succ]
    refine mul_mem (JonesAmplification.ampLevel_mono (level_mono k) ih) (add_mem ?_ ?_)
    · exact JonesAmplification.tmul_mem_ampLevel (siteUnit_mem_level k 0) _
    · exact JonesAmplification.tmul_mem_ampLevel (siteUnit_mem_level k 1) _

/-- The twisted levels lie in the levels of the amplified tower with coefficients in `C`. -/
theorem twistedLevel_le (A : StarSubalgebra ℂ C) (U : unitary C) (k : ℕ) :
    twistedLevel A U k ≤ JonesAmplification.ampLevel C (level 2 k) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_twistedLevel.1 hx
  exact mul_mem (mul_mem (twistUnitary_mem_ampLevel U k) (ampSub_le_ampLevel _ _ hz))
    (star_mem (twistUnitary_mem_ampLevel U k))

/-- A tower of star-subalgebras inside a tower with the algebraic properties of the iterated
basic construction has these properties, with the same projections and trace, as soon as it
contains the projections, is stable under the compressions `x ↦ e x e` and each level is spanned
by the products `x * e * y` of the level below. -/
private theorem isAlgebraicJonesTower_of_le {T S : ℕ → StarSubalgebra ℂ B} {e : ℕ → B}
    {tr : B →ₗ[ℂ] ℂ} (h : IsAlgebraicJonesTower T e tr) (hST : ∀ k, S k ≤ T k)
    (hmono : ∀ k, S k ≤ S (k + 1)) (he : ∀ k, e (k + 1) ∈ S (k + 2))
    (hexp : ∀ k, ∀ x ∈ S (k + 1), ∃ y ∈ S k, e (k + 1) * x * e (k + 1) = y * e (k + 1))
    (hspan : ∀ k, ∀ z ∈ S (k + 2),
      z ∈ Submodule.span ℂ {z : B | ∃ x ∈ S (k + 1), ∃ y ∈ S (k + 1), z = x * e (k + 1) * y}) :
    IsAlgebraicJonesTower S e tr := by
  refine ⟨hmono, h.tr_one, fun k x hx y hy => h.tr_mul_comm k x (hST k hx) y (hST k hy),
    fun k x hx => h.tr_star_mul_self_pos k x (hST k hx), h.e_zero, h.e_isStarProjection,
    fun k x hx => ?_, fun k => le_antisymm (Submodule.span_le.2 ?_) (hspan k),
    fun k x hx => h.markov k x (hST _ hx)⟩
  · obtain ⟨y, hy, hye⟩ := hexp k x hx
    obtain ⟨y₀, hy₀, hy₀z, hy₀e⟩ := h.e_mul_mul_e k x (hST _ hx)
    have h0 : y - y₀ = 0 := by
      refine h.eq_zero_of_mul_e k (h.mono k (sub_mem (hST k hy) hy₀)) ?_
      rw [sub_mul, ← hye, ← hy₀e, sub_self]
    rw [sub_eq_zero] at h0
    subst h0
    exact ⟨y, hy, fun z hz => hy₀z z (hST k hz), hye⟩
  · rintro z ⟨x, hx, y, hy, rfl⟩
    exact (S (k + 2)).mul_mem ((S (k + 2)).mul_mem (hmono _ hx) (he k)) (hmono _ hy)

/-- The product of the diagonal unitaries of the sites below `j` commutes with `y ⊗ 1` for `y`
in a local algebra of sites not below `j`. -/
private theorem twistUnitary_mul_tmul_one (U : unitary C) {T : Finset ℕ} {y : TensorTower 2}
    (hy : y ∈ loc 2 T) (j : ℕ) (hj : ∀ a < j, a ∉ T) :
    (twistUnitary U j : TensorTower 2 ⊗[ℂ] C) * y ⊗ₜ[ℂ] (1 : C) =
      y ⊗ₜ[ℂ] (1 : C) * (twistUnitary U j : TensorTower 2 ⊗[ℂ] C) := by
  induction j with
  | zero =>
    change (1 : TensorTower 2 ⊗[ℂ] C) * y ⊗ₜ[ℂ] (1 : C) = y ⊗ₜ[ℂ] (1 : C) * 1
    rw [one_mul, mul_one]
  | succ j ih =>
    obtain ⟨w, -, -, h, -, -⟩ := exists_siteTwistElem_eq U j
    rw [coe_twistUnitary_succ, h, mul_assoc, diag_mul_tmul_one (hj j (Nat.lt_succ_self j)) hy,
      ← mul_assoc, ih (fun a ha => hj a (Nat.lt_succ_of_lt ha)), mul_assoc]

/-- The adjoint of the product of the diagonal unitaries of the sites below `j` commutes with
`y ⊗ 1` for `y` in a local algebra of sites not below `j`. -/
private theorem star_twistUnitary_mul_tmul_one (U : unitary C) {T : Finset ℕ}
    {y : TensorTower 2} (hy : y ∈ loc 2 T) (j : ℕ) (hj : ∀ a < j, a ∉ T) :
    star (twistUnitary U j : TensorTower 2 ⊗[ℂ] C) * y ⊗ₜ[ℂ] (1 : C) =
      y ⊗ₜ[ℂ] (1 : C) * star (twistUnitary U j : TensorTower 2 ⊗[ℂ] C) := by
  have h := congrArg star (twistUnitary_mul_tmul_one U (star_mem hy) j hj)
  rw [star_mul, star_mul, TensorProduct.star_tmul, star_star, star_one] at h
  exact h.symm

/-- The product of the diagonal unitaries of the sites below `k` commutes with the Jones
projection of index `k + 1`. -/
private theorem twistUnitary_mul_jonesAt (U : unitary C) (k : ℕ) :
    (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) =
      jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) :=
  twistUnitary_mul_tmul_one U (jonesAt_mem_loc k (k + 1)) k fun a ha => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- The adjoint of the product of the diagonal unitaries of the sites below `k` commutes with
the Jones projection of index `k + 1`. -/
private theorem star_twistUnitary_mul_jonesAt (U : unitary C) (k : ℕ) :
    star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) =
      jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) :=
  star_twistUnitary_mul_tmul_one U (jonesAt_mem_loc k (k + 1)) k fun a ha => by
    rw [Finset.mem_insert, Finset.mem_singleton]
    omega

/-- A unitary that normalises `A`, and its adjoint, conjugate `A` into itself from both
sides. -/
private theorem conj_mem_of_eq {A : StarSubalgebra ℂ C} {U : unitary C}
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) {w : C}
    (hw : w = (U : C) ∨ w = star (U : C)) :
    (∀ c ∈ A, w * c * star w ∈ A) ∧ ∀ c ∈ A, star w * c * w ∈ A := by
  rcases hw with rfl | rfl
  · exact ⟨hUA, hUA'⟩
  · rw [star_star]
    exact ⟨hUA', hUA⟩

/-- Conjugation by the adjoint of a diagonal element of the site `k` whose entry normalises `A`
maps `M_2^{⊗ k} ⊗ A` into `M_2^{⊗ (k + 1)} ⊗ A`. -/
private theorem star_diag_mul_mul_diag_mem (A : StarSubalgebra ℂ C) {w : C}
    (hw : ∀ c ∈ A, star w * c * w ∈ A) (k : ℕ) {z : TensorTower 2 ⊗[ℂ] C}
    (hz : z ∈ ampSub (level 2 k) A) :
    diag k (star w) * z * diag k w ∈ ampSub (level 2 (k + 1)) A := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, c, hc, rfl⟩ := hz
    rw [diag_mul_tmul_mul_diag Finset.notMem_range_self hx]
    exact add_mem
      (tmul_mem_ampSub (mul_mem (level_mono k hx) (siteUnit_mem_level k 0)) hc)
      (tmul_mem_ampSub (mul_mem (level_mono k hx) (siteUnit_mem_level k 1)) (hw c hc))
  | zero => rw [mul_zero, zero_mul]; exact zero_mem _
  | add z z' _ _ hz hz' => rw [mul_add, add_mul]; exact add_mem hz hz'
  | smul r z _ hz =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact (ampSub (level 2 (k + 1)) A).smul_mem hz r

/-- The twisted levels increase. -/
private theorem twistedLevel_mono (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) (k : ℕ) :
    twistedLevel A U k ≤ twistedLevel A U (k + 1) := by
  intro x hx
  obtain ⟨z, hz, rfl⟩ := mem_twistedLevel.1 hx
  obtain ⟨w, -, hw', h, -, hU⟩ := exists_siteTwistElem_eq U k
  refine mem_twistedLevel.2 ⟨diag k (star w) * z * diag k w,
    star_diag_mul_mul_diag_mem A (conj_mem_of_eq hUA hUA' hU).2 k hz, ?_⟩
  have hD : diag k w * diag k (star w) = 1 := by rw [diag_mul_diag, hw', diag_one]
  rw [coe_twistUnitary_succ, h, star_mul, star_diag]
  calc (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * z *
        star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C)
      = (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * (diag k w * diag k (star w)) * z *
          (diag k w * diag k (star w)) * star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) := by
        rw [hD, mul_one, mul_one]
    _ = _ := by simp only [mul_assoc]

/-- The Jones projection of index `k + 1` lies in the twisted level `k + 2`. -/
private theorem jones_tmul_mem_twistedLevel (A : StarSubalgebra ℂ C) (U : unitary C) (k : ℕ) :
    jones 2 (k + 1) ⊗ₜ[ℂ] (1 : C) ∈ twistedLevel A U (k + 2) := by
  obtain ⟨w, -, hw', h, h', -⟩ := exists_siteTwistElem_eq U k
  refine mem_twistedLevel.2 ⟨jones 2 (k + 1) ⊗ₜ[ℂ] (1 : C),
    tmul_mem_ampSub (jones_succ_mem_level k) (one_mem A), ?_⟩
  have hab : k ≠ k + 1 := (Nat.succ_ne_self k).symm
  have h1 : diag k w * diag (k + 1) (star w) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) =
      jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) := by
    rw [mul_assoc, diag_mul_jonesAt hab, ← mul_assoc, diag_mul_diag, hw', diag_one, one_mul]
  have h2 : jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (diag (k + 1) w * diag k (star w)) =
      jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) := by
    rw [← mul_assoc, jonesAt_mul_diag hab, mul_assoc, diag_mul_diag, hw', diag_one, mul_one]
  rw [coe_twistUnitary_succ, coe_twistUnitary_succ, h, h', star_mul, star_mul, star_diag,
    star_diag, star_star, jones_succ]
  symm
  calc (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * diag k w * diag (k + 1) (star w) *
        jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) *
        (diag (k + 1) w * (diag k (star w) * star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C)))
      = (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
          (diag k w * diag (k + 1) (star w) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)) *
          (diag (k + 1) w * diag k (star w)) *
          star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) := by simp only [mul_assoc]
    _ = (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
          (jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (diag (k + 1) w * diag k (star w))) *
          star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) := by rw [h1]; simp only [mul_assoc]
    _ = jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * ((twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
          star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C)) := by
        rw [h2, twistUnitary_mul_jonesAt, mul_assoc]
    _ = jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) := by
        rw [Unitary.mul_star_self_of_mem (twistUnitary U k).2, mul_one]

/-- The compression by the Jones projection of index `k + 1` of the conjugate of
`M_2^{⊗ (k + 1)} ⊗ A` by a diagonal element of the site `k` whose entry normalises `A` lies in
`(M_2^{⊗ k} ⊗ A) e`. -/
private theorem exists_jones_mul_diag_mul_jones (A : StarSubalgebra ℂ C) {w : C}
    (hw : ∀ c ∈ A, w * c * star w ∈ A) (k : ℕ) {z : TensorTower 2 ⊗[ℂ] C}
    (hz : z ∈ ampSub (level 2 (k + 1)) A) :
    ∃ c ∈ ampSub (level 2 k) A,
      jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (diag k w * z * diag k (star w)) *
        jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) = c * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) := by
  have hab : k ≠ k + 1 := (Nat.succ_ne_self k).symm
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨x, hx, a, ha, rfl⟩ := hz
    have hp : ∀ p : Fin 2, jonesAt k (k + 1) * (x * siteUnit (k + 1) p p) * jonesAt k (k + 1) =
        cond (Finset.range k) (x * siteUnit k p p) * jonesAt k (k + 1) := by
      intro p
      rw [mul_assoc, mul_assoc x, siteUnit_mul_jonesAt hab, ← mul_assoc x, ← mul_assoc,
        ← jones_succ, jones_mul_mul_jones_level k (mul_mem hx (siteUnit_mem_level k p))]
    refine ⟨cond (Finset.range k) (x * siteUnit k 0 0) ⊗ₜ[ℂ] a +
      cond (Finset.range k) (x * siteUnit k 1 1) ⊗ₜ[ℂ] (w * a * star w),
      add_mem (tmul_mem_ampSub (cond_mem_loc _ _) ha)
        (tmul_mem_ampSub (cond_mem_loc _ _) (hw a ha)), ?_⟩
    calc jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (diag k w * x ⊗ₜ[ℂ] a * diag k (star w)) *
          jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)
        = jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * diag k w * x ⊗ₜ[ℂ] a *
            (diag k (star w) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)) := by simp only [mul_assoc]
      _ = jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) *
            (diag (k + 1) w * x ⊗ₜ[ℂ] a * diag (k + 1) (star w)) *
            jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) := by
          rw [← jonesAt_mul_diag hab, ← diag_mul_jonesAt hab]
          simp only [mul_assoc]
      _ = _ := by
          rw [diag_mul_tmul_mul_diag Finset.notMem_range_self hx, mul_add, add_mul, add_mul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul,
            Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, hp, hp]
          simp only [one_mul, mul_one]
  | zero => exact ⟨0, zero_mem _, by simp only [mul_zero, zero_mul]⟩
  | add z z' _ _ hz hz' =>
    obtain ⟨c, hc, hce⟩ := hz
    obtain ⟨c', hc', hce'⟩ := hz'
    exact ⟨c + c', add_mem hc hc', by rw [mul_add, add_mul, mul_add, add_mul, hce, hce', add_mul]⟩
  | smul r z _ hz =>
    obtain ⟨c, hc, hce⟩ := hz
    exact ⟨r • c, (ampSub (level 2 k) A).smul_mem hc r, by
      rw [mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, hce, smul_mul_assoc]⟩

/-- The Jones projection of index `k + 1` compresses the twisted level `k + 1` into the twisted
level `k`. -/
private theorem exists_jones_mul_mul_jones (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) (k : ℕ) {x : TensorTower 2 ⊗[ℂ] C}
    (hx : x ∈ twistedLevel A U (k + 1)) :
    ∃ y ∈ twistedLevel A U k,
      jones 2 (k + 1) ⊗ₜ[ℂ] (1 : C) * x * jones 2 (k + 1) ⊗ₜ[ℂ] (1 : C) =
        y * jones 2 (k + 1) ⊗ₜ[ℂ] (1 : C) := by
  obtain ⟨z, hz, rfl⟩ := mem_twistedLevel.1 hx
  obtain ⟨w, -, -, h, -, hU⟩ := exists_siteTwistElem_eq U k
  obtain ⟨c, hc, hce⟩ := exists_jones_mul_diag_mul_jones A (conj_mem_of_eq hUA hUA' hU).1 k hz
  refine ⟨(twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * c *
    star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C), mem_twistedLevel.2 ⟨c, hc, rfl⟩, ?_⟩
  rw [coe_twistUnitary_succ, h, star_mul, star_diag, jones_succ]
  calc jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * ((twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * diag k w * z *
          (diag k (star w) * star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C))) *
          jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)
      = jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
          (diag k w * z * diag k (star w)) *
          (star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)) := by
        simp only [mul_assoc]
    _ = (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
          (jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (diag k w * z * diag k (star w)) *
            jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)) *
          star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) := by
        rw [← twistUnitary_mul_jonesAt, star_twistUnitary_mul_jonesAt]
        simp only [mul_assoc]
    _ = _ := by
        rw [hce, mul_assoc, mul_assoc, mul_assoc, ← star_twistUnitary_mul_jonesAt]
        simp only [mul_assoc]

/-- An identity between products in a ring, used for the spanning property of the twisted
levels: with `D * Ds = 1`, `E` idempotent and commuting with `c`, `D'` and `Ds'` commuting with
`x` and `y`, and `D'`, `Ds'` acting on `E` as `Ds`, `D`, the conjugate of `x * E * c * y` by
`V * D'` is the product `(V * (x * (Ds * c * D)) * Vs) * E * (V * y * Vs)`. -/
private theorem conj_mul_eq {R : Type*} [Ring R] {V Vs D Ds D' Ds' x y c E : R}
    (hD : D * Ds = 1) (hE : E * E = E) (hEc : E * c = c * E) (hx : D' * x = x * D')
    (hy : y * Ds' = Ds' * y) (hD' : D' * E = Ds * E) (hDs' : E * Ds' = E * D)
    (hV : Vs * E * V = Ds * E * D) :
    V * D' * (x * E * c * y) * (Ds' * Vs) = V * (x * (Ds * c * D)) * Vs * E * (V * y * Vs) := by
  have key : D' * E * c * Ds' = Ds * c * E * D := by
    calc D' * E * c * Ds' = D' * (E * E) * c * Ds' := by rw [hE]
      _ = D' * E * (E * c) * Ds' := by simp only [mul_assoc]
      _ = D' * E * c * (E * Ds') := by rw [hEc]; simp only [mul_assoc]
      _ = Ds * (E * c) * (E * D) := by rw [hD', hDs']; simp only [mul_assoc]
      _ = Ds * c * (E * E) * D := by rw [hEc]; simp only [mul_assoc]
      _ = Ds * c * E * D := by rw [hE]
  calc V * D' * (x * E * c * y) * (Ds' * Vs) = V * (D' * x) * E * c * (y * Ds') * Vs := by
        simp only [mul_assoc]
    _ = V * x * (D' * E * c * Ds') * y * Vs := by rw [hx, hy]; simp only [mul_assoc]
    _ = V * x * Ds * c * (D * Ds) * E * D * y * Vs := by
        rw [key, hD, mul_one]; simp only [mul_assoc]
    _ = V * x * Ds * c * D * (Ds * E * D) * y * Vs := by simp only [mul_assoc]
    _ = V * (x * (Ds * c * D)) * Vs * E * (V * y * Vs) := by rw [← hV]; simp only [mul_assoc]

/-- The twisted level `k + 2` is spanned by the products `x * e * y` with `x`, `y` in the twisted
level `k + 1` and `e` the Jones projection of index `k + 1`. -/
private theorem mem_span_of_mem_twistedLevel (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A) (k : ℕ) {x : TensorTower 2 ⊗[ℂ] C}
    (hx : x ∈ twistedLevel A U (k + 2)) :
    x ∈ Submodule.span ℂ {z : TensorTower 2 ⊗[ℂ] C | ∃ x ∈ twistedLevel A U (k + 1),
      ∃ y ∈ twistedLevel A U (k + 1), z = x * jones 2 (k + 1) ⊗ₜ[ℂ] (1 : C) * y} := by
  obtain ⟨z, hz, rfl⟩ := mem_twistedLevel.1 hx
  clear hx
  obtain ⟨w, -, hw', h, h', hU⟩ := exists_siteTwistElem_eq U k
  have hab : k ≠ k + 1 := (Nat.succ_ne_self k).symm
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨t, ht, a, ha, rfl⟩ := hz
    have ht' : t ∈ Submodule.span ℂ {z : TensorTower 2 | ∃ x ∈ level 2 (k + 1),
        ∃ y ∈ level 2 (k + 1), z = x * jones 2 (k + 1) * y} := by
      rw [span_level_mul_jones_mul]
      exact ht
    clear ht
    induction ht' using Submodule.span_induction with
    | mem t ht =>
      obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := ht
      refine Submodule.subset_span
        ⟨(twistUnitary U (k + 1) : TensorTower 2 ⊗[ℂ] C) *
            (x₁ ⊗ₜ[ℂ] (1 : C) * (diag k (star w) * (1 : TensorTower 2) ⊗ₜ[ℂ] a * diag k w)) *
            star (twistUnitary U (k + 1) : TensorTower 2 ⊗[ℂ] C),
          mem_twistedLevel.2 ⟨_, mul_mem (tmul_mem_ampSub hx₁ (one_mem A))
            (star_diag_mul_mul_diag_mem A (conj_mem_of_eq hUA hUA' hU).2 k
              (tmul_mem_ampSub (one_mem _) ha)), rfl⟩,
          (twistUnitary U (k + 1) : TensorTower 2 ⊗[ℂ] C) * x₂ ⊗ₜ[ℂ] (1 : C) *
            star (twistUnitary U (k + 1) : TensorTower 2 ⊗[ℂ] C),
          mem_twistedLevel.2 ⟨_, tmul_mem_ampSub hx₂ (one_mem A), rfl⟩, ?_⟩
      have hten : (x₁ * jonesAt k (k + 1) * x₂) ⊗ₜ[ℂ] a =
          x₁ ⊗ₜ[ℂ] (1 : C) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) * (1 : TensorTower 2) ⊗ₜ[ℂ] a *
            x₂ ⊗ₜ[ℂ] (1 : C) := by
        simp only [Algebra.TensorProduct.tmul_mul_tmul, one_mul, mul_one]
      rw [coe_twistUnitary_succ U (k + 1), h', star_mul, star_diag, star_star, jones_succ, hten]
      refine conj_mul_eq (D := diag k w) (Ds := diag k (star w)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · rw [diag_mul_diag, hw', diag_one]
      · rw [Algebra.TensorProduct.tmul_mul_tmul, jonesAt_mul_self hab, mul_one]
      · rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          mul_one, one_mul, mul_one]
      · exact diag_mul_tmul_one Finset.notMem_range_self hx₁ _
      · exact (diag_mul_tmul_one Finset.notMem_range_self hx₂ _).symm
      · exact diag_mul_jonesAt hab _
      · exact jonesAt_mul_diag hab _
      · rw [coe_twistUnitary_succ, h, star_mul, star_diag]
        calc diag k (star w) * star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
              jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) *
              ((twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * diag k w)
            = diag k (star w) * (star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
                jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C)) *
                (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) * diag k w := by
              simp only [mul_assoc]
          _ = diag k (star w) * jonesAt k (k + 1) ⊗ₜ[ℂ] (1 : C) *
                (star (twistUnitary U k : TensorTower 2 ⊗[ℂ] C) *
                  (twistUnitary U k : TensorTower 2 ⊗[ℂ] C)) * diag k w := by
              rw [star_twistUnitary_mul_jonesAt]
              simp only [mul_assoc]
          _ = _ := by rw [Unitary.star_mul_self_of_mem (twistUnitary U k).2, mul_one]
    | zero =>
      rw [TensorProduct.zero_tmul, mul_zero, zero_mul]
      exact Submodule.zero_mem _
    | add t t' _ _ ht ht' =>
      rw [TensorProduct.add_tmul, mul_add, add_mul]
      exact Submodule.add_mem _ ht ht'
    | smul r t _ ht =>
      rw [← TensorProduct.smul_tmul', mul_smul_comm, smul_mul_assoc]
      exact Submodule.smul_mem _ r ht
  | zero =>
    rw [mul_zero, zero_mul]
    exact Submodule.zero_mem _
  | add z z' _ _ hz hz' =>
    rw [mul_add, add_mul]
    exact Submodule.add_mem _ hz hz'
  | smul r z _ hz =>
    rw [mul_smul_comm, smul_mul_assoc]
    exact Submodule.smul_mem _ r hz

/-- **The twisted tower.** If the unitary `U` normalises the star-subalgebra `A` of `C` and `φ`
is a faithful normalised trace on `C`, the twisted levels, with the Jones projections of the
tower of matrix algebras and the trace `tr ⊗ φ`, have the algebraic properties of the iterated
basic construction. -/
theorem isAlgebraicJonesTower_twistedLevel (A : StarSubalgebra ℂ C) (U : unitary C)
    (hUA : ∀ a ∈ A, (U : C) * a * star (U : C) ∈ A)
    (hUA' : ∀ a ∈ A, star (U : C) * a * (U : C) ∈ A)
    {φ : C →ₗ[ℂ] ℂ} (hφ1 : φ 1 = 1) (hφ : ∀ a b, φ (a * b) = φ (b * a))
    (hφpos : ∀ a : C, a ≠ 0 → ∃ r : ℝ, 0 < r ∧ φ (star a * a) = r) :
    IsAlgebraicJonesTower (twistedLevel A U) (fun k => jones 2 k ⊗ₜ[ℂ] (1 : C))
      (JonesAmplification.ampTr TensorTower.tr φ) :=
  isAlgebraicJonesTower_of_le
    (JonesAmplification.isAlgebraicJonesTower_ampLevel_level hφ1 hφ hφpos) (twistedLevel_le A U)
    (twistedLevel_mono A U hUA hUA') (jones_tmul_mem_twistedLevel A U)
    (fun k _ hx => exists_jones_mul_mul_jones A U hUA hUA' k hx)
    (fun k _ hz => mem_span_of_mem_twistedLevel A U hUA hUA' k hz)

end TwistedTower

end Subfactor
