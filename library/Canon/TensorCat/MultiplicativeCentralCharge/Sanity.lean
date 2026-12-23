import Canon.TensorCat.MultiplicativeCentralCharge
import Canon.TensorCat.GaussSum.Sanity
import Canon.Lemmas.TensorCat.CyclotomicEmbedding
import Canon.Lemmas.TensorCat.VecG.GaussSum

/-!
# Tests for the multiplicative central charge of an embedding of the cyclotomic numbers

`TensorCat.multiplicativeCentralCharge ι θ` is computed on

* the category of finite-dimensional complex vector spaces: the value is `1` for every
  embedding;
* the categories `Vec_G^(ω,c)` of graded vector spaces of an abelian 3-cocycle on a finite
  abelian group over an algebraically closed field of characteristic zero, where the value is
  the normalised Gauss sum `(∑ ι(c(g, g))) / √|G|` of the quadratic function `c(g, g)`: the
  semion, where the two embeddings of the Gaussian numbers give the two values `(1 ± i) / √2`;
  the toric code, of central charge `1`, and the three fermion category, of central charge
  `-1`, for every embedding; the model of super vector spaces, which is pre-modular and not
  modular, where the value is `0`;
* the pointed categories of bicharacters, which are not pre-modular: the value is the default
  `0`.

The general tests are: the source's formula with the positive root of a positive real number;
the agreement with `TensorCat.centralCharge φ θ` when the embedding is the restriction of a
homomorphism `φ` from the whole field to `ℂ`; the relation `ξ^2 = τ⁺ / τ⁻` in a modular
category, which makes `ξ` a root of unity, of absolute value `1`; and the independence of the
embedding, up to the image of an element of the field, when the global dimension is the square
of an integer.
-/

namespace TensorCat

namespace MultiplicativeCentralChargeSanity

open CategoryTheory MonoidalCategory groupCohomology

universe w v u

/-! ### The source's formula -/

section General

variable {k : Type w} [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a pre-modular category whose Gauss sum and global dimension lie in the maximal cyclotomic
subfield, the central charge is the quotient of the image of the Gauss sum by the real square
root of the real part of the image of the global dimension. -/
theorem multiplicativeCentralCharge_eq (h : IsPremodular k θ) (ι : maxCyclotomic k →+* ℂ)
    (h₁ : gaussSum k θ 1 ∈ maxCyclotomic k) (h₂ : globalDim k C ∈ maxCyclotomic k) :
    multiplicativeCentralCharge ι θ =
      ι ⟨gaussSum k θ 1, h₁⟩ / (Real.sqrt (ι ⟨globalDim k C, h₂⟩).re : ℝ) :=
  dif_pos ⟨h, h₁, h₂⟩

/-- The central charge is `0` when the category with `θ` is not pre-modular. -/
theorem multiplicativeCentralCharge_of_not_isPremodular (ι : maxCyclotomic k →+* ℂ)
    (h : ¬ IsPremodular k θ) : multiplicativeCentralCharge ι θ = 0 :=
  dif_neg fun h' => h h'.1

/-- When the global dimension is a natural number `n` and `τ` is the Gauss sum as an element
of the maximal cyclotomic subfield, the central charge is `ι(τ) / √n`. -/
theorem multiplicativeCentralCharge_eq_of_globalDim_eq_natCast (h : IsPremodular k θ)
    (ι : maxCyclotomic k →+* ℂ) (τ : maxCyclotomic k) (hτ : (τ : k) = gaussSum k θ 1) (n : ℕ)
    (hn : globalDim k C = n) :
    multiplicativeCentralCharge ι θ = ι τ / (Real.sqrt n : ℝ) := by
  have h₁ : gaussSum k θ 1 ∈ maxCyclotomic k := hτ ▸ τ.2
  have h₂ : globalDim k C ∈ maxCyclotomic k := hn ▸ natCast_mem _ n
  have e₁ : (⟨gaussSum k θ 1, h₁⟩ : maxCyclotomic k) = τ := Subtype.ext hτ.symm
  have e₂ : (⟨globalDim k C, h₂⟩ : maxCyclotomic k) = (n : maxCyclotomic k) :=
    Subtype.ext (hn.trans (by simp))
  rw [multiplicativeCentralCharge_eq h ι h₁ h₂, e₁, e₂, map_natCast, Complex.natCast_re]

variable [IsAlgClosed k] [CharZero k]

/-- **The formula of the source.**  In a pre-modular category over an algebraically closed field
of characteristic zero the Gauss sum `τ⁺` and the global dimension lie in the maximal
cyclotomic subfield, every embedding `ι` of that subfield maps the global dimension to a
positive real number `r`, and the central charge is `ι(τ⁺) / √r`, with the positive root. -/
theorem multiplicativeCentralCharge_eq_div_sqrt (h : IsPremodular k θ)
    (ι : maxCyclotomic k →+* ℂ) :
    ∃ (τ D : maxCyclotomic k) (r : ℝ), (τ : k) = gaussSum k θ 1 ∧ (D : k) = globalDim k C ∧
      0 < r ∧ ι D = (r : ℂ) ∧ 0 < Real.sqrt r ∧
      multiplicativeCentralCharge ι θ = ι τ / (Real.sqrt r : ℝ) := by
  have := h.1
  have h₁ := h.gaussSum_mem_maxCyclotomic k 1
  have h₂ := globalDim_mem_maxCyclotomic k C
  obtain ⟨r, hr, hD⟩ := exists_pos_map_globalDim k C ι h₂
  refine ⟨⟨_, h₁⟩, ⟨_, h₂⟩, r, rfl, rfl, hr, hD, Real.sqrt_pos.2 hr, ?_⟩
  rw [multiplicativeCentralCharge_eq h ι h₁ h₂, hD, Complex.ofReal_re]

/-- **The central charge of the restriction of an embedding of the field.**  For a homomorphism
`φ` from an algebraically closed field of characteristic zero to `ℂ`, the central charge for
the restriction of `φ` to the maximal cyclotomic subfield is `TensorCat.centralCharge φ θ`,
the quotient `φ(τ⁺) / √(φ(∑ d(X)^2))`. -/
theorem multiplicativeCentralCharge_comp_subtype (φ : k →+* ℂ) (θ : 𝟭 C ≅ 𝟭 C) :
    multiplicativeCentralCharge (φ.comp (maxCyclotomic k).subtype) θ = centralCharge φ θ := by
  by_cases h : IsPremodular k θ
  · have := h.1
    rw [multiplicativeCentralCharge_eq h _ (h.gaussSum_mem_maxCyclotomic k 1)
      (globalDim_mem_maxCyclotomic k C), centralCharge_eq, ← h.2.globalDim_eq_premodularDim k]
    rfl
  · rw [multiplicativeCentralCharge_of_not_isPremodular _ h, centralCharge_of_not_isPremodular φ h]

/-- In a modular category over an algebraically closed field of characteristic zero,
`ξ^2 = τ⁺ / τ⁻`: the square of the central charge is the quotient of the images of the two
Gauss sums. -/
theorem multiplicativeCentralCharge_sq (h : IsModular k θ) (ι : maxCyclotomic k →+* ℂ) :
    ∃ τp τm : maxCyclotomic k, (τp : k) = gaussSum k θ 1 ∧ (τm : k) = gaussSum k θ (-1) ∧
      ι τm ≠ 0 ∧ multiplicativeCentralCharge ι θ ^ 2 = ι τp / ι τm := by
  have := h.1.1
  have h₁ := h.1.gaussSum_mem_maxCyclotomic k 1
  have h₂ := h.1.gaussSum_mem_maxCyclotomic k (-1)
  have h₃ := globalDim_mem_maxCyclotomic k C
  obtain ⟨r, hr, hD⟩ := exists_pos_map_globalDim k C ι h₃
  have hprod := h.map_gaussSum_mul_map_gaussSum k ι h₁ h₂ h₃
  rw [hD] at hprod
  have hr0 : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hm : ι ⟨gaussSum k θ (-1), h₂⟩ ≠ 0 := fun h0 => by
    rw [h0, mul_zero] at hprod
    exact hr0 hprod.symm
  refine ⟨⟨_, h₁⟩, ⟨_, h₂⟩, rfl, rfl, hm, ?_⟩
  have hs : ((Real.sqrt r : ℝ) : ℂ) ^ 2 = (r : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hr.le]
  rw [multiplicativeCentralCharge_eq h.1 ι h₁ h₃, hD, Complex.ofReal_re, div_pow, hs, ← hprod]
  field_simp

/-- **The central charge of a modular category is a root of unity** (Drinfeld, Gelaki,
Nikshych, Ostrik, after (125)), for every embedding of the maximal cyclotomic subfield. -/
theorem isOfFinOrder_multiplicativeCentralCharge (h : IsModular k θ)
    (ι : maxCyclotomic k →+* ℂ) : IsOfFinOrder (multiplicativeCentralCharge ι θ) := by
  obtain ⟨τp, τm, hp, hm, hm0, hsq⟩ := multiplicativeCentralCharge_sq h ι
  have hq : IsOfFinOrder (τp / τm) := by
    have h0 := h.isOfFinOrder_gaussSum_div_gaussSum k
    rw [← hp, ← hm] at h0
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h0
    exact isOfFinOrder_iff_pow_eq_one.2 ⟨n, hn, Subtype.ext (by simpa using hpow)⟩
  have h2 : IsOfFinOrder (multiplicativeCentralCharge ι θ ^ 2) := by
    rw [hsq, ← map_div₀]
    exact (ι : maxCyclotomic k →* ℂ).isOfFinOrder hq
  exact IsOfFinOrder.of_pow h2 two_ne_zero

/-- The central charge of a modular category has absolute value `1`. -/
theorem norm_multiplicativeCentralCharge (h : IsModular k θ) (ι : maxCyclotomic k →+* ℂ) :
    ‖multiplicativeCentralCharge ι θ‖ = 1 := by
  obtain ⟨n, hn, hpow⟩ :=
    isOfFinOrder_iff_pow_eq_one.1 (isOfFinOrder_multiplicativeCentralCharge h ι)
  exact Complex.norm_eq_one_of_pow_eq_one hpow hn.ne'

/-- When the global dimension is the square of a natural number `n`, the central charge is the
image of the element `τ⁺ / n` of the maximal cyclotomic subfield (Drinfeld, Gelaki, Nikshych,
Ostrik, Remark 6.8 (i)). -/
theorem multiplicativeCentralCharge_of_globalDim_eq_sq (h : IsPremodular k θ)
    (ι : maxCyclotomic k →+* ℂ) (n : ℕ) (hn : globalDim k C = (n : k) ^ 2) :
    ∃ x : maxCyclotomic k, (x : k) = gaussSum k θ 1 / n ∧
      multiplicativeCentralCharge ι θ = ι x := by
  have h₁ := h.gaussSum_mem_maxCyclotomic k 1
  have hs : Real.sqrt ((n ^ 2 : ℕ) : ℝ) = n := by
    rw [Nat.cast_pow, Real.sqrt_sq (Nat.cast_nonneg n)]
  refine ⟨⟨gaussSum k θ 1, h₁⟩ / (n : maxCyclotomic k), by simp, ?_⟩
  rw [multiplicativeCentralCharge_eq_of_globalDim_eq_natCast h ι ⟨_, h₁⟩ rfl (n ^ 2)
    (by rw [hn]; push_cast; rfl), hs, map_div₀, map_natCast, Complex.ofReal_natCast]

end General

/-! ### Finite-dimensional vector spaces -/

/-- The central charge of finite-dimensional complex vector spaces is `1`, for every embedding
of the maximal cyclotomic subfield of `ℂ`. -/
theorem multiplicativeCentralCharge_vec (ι : maxCyclotomic ℂ →+* ℂ) :
    multiplicativeCentralCharge ι (Iso.refl (𝟭 (FGModuleCat.{0} ℂ))) = 1 := by
  have := fgModuleCat_isFusion (k := ℂ)
  have hpre := GaussSumSanity.isPremodular_vec
  have hD : globalDim ℂ (FGModuleCat.{0} ℂ) = ((1 : ℕ) : ℂ) := by
    rw [hpre.2.globalDim_eq_premodularDim ℂ, hpre.premodularDim_eq, premodularDimAux,
      GaussSumSanity.finsum_simpleClass_vec fun _ d => d ^ 2]
    simp
  rw [multiplicativeCentralCharge_eq_of_globalDim_eq_natCast hpre ι 1
    (by rw [GaussSumSanity.gaussSum_vec]; rfl) 1 hD]
  simp

/-! ### Graded vector spaces -/

section GradedVectorSpaces

/-- **Graded vector spaces.**  For an abelian 3-cocycle `(ω, c)` on a finite abelian group `G`
over an algebraically closed field of characteristic zero, with the twist `c(g, g)`, the
central charge is the normalised Gauss sum `(∑ ι(c(g, g))) / √|G|` of the quadratic function
`c(g, g)`, whose values `q g` lie in the maximal cyclotomic subfield. -/
theorem multiplicativeCentralCharge_vecG {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    {G : Type v} [CommGroup G] [Fintype G] (ζ : mulAbelianCocycles₃ G kˣ)
    (ι : maxCyclotomic k →+* ℂ) (q : G → maxCyclotomic k)
    (hq : ∀ g, (q g : k) = ((ζ.1.2 g g : kˣ) : k)) :
    multiplicativeCentralCharge ι (VecG.twist ζ) =
      (∑ g : G, ι (q g)) / (Real.sqrt (Fintype.card G) : ℝ) := by
  have hpre := VecG.isPremodular_twist ζ
  have hD : globalDim k (VecG k (mulAbelianCocycles₃.toCocycle ζ)) = (Fintype.card G : k) := by
    rw [hpre.2.globalDim_eq_premodularDim k, VecG.premodularDim_twist, Nat.card_eq_fintype_card]
  rw [multiplicativeCentralCharge_eq_of_globalDim_eq_natCast hpre ι (∑ g : G, q g)
    (by rw [VecG.gaussSum_twist]; simp [hq]) _ hD, map_sum]

/-- **The semion.**  For the inclusion of the maximal cyclotomic subfield of `ℂ`, the central
charge of the semion, the graded vector spaces of the group with two elements with twists `1`
and `i`, is `(1 + i) / √2`, a primitive eighth root of unity. -/
theorem multiplicativeCentralCharge_semion
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    multiplicativeCentralCharge (maxCyclotomic ℂ).subtype
        (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
          (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) =
      (1 + Complex.I) / (Real.sqrt 2 : ℝ) := by
  have h := multiplicativeCentralCharge_comp_subtype (RingHom.id ℂ)
    (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
      (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂))
  rw [RingHom.id_comp] at h
  rw [h, centralCharge_id, VecG.gaussSum_twist_cyclic_two, VecG.premodularDim_twist_cyclic_two]
  simp

/-- **The semion and the conjugate embedding.**  For the inclusion of the maximal cyclotomic
subfield of `ℂ` followed by the complex conjugation, the central charge of the semion is
`(1 - i) / √2`: the central charge depends on the embedding. -/
theorem multiplicativeCentralCharge_semion_conj
    (h₁ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1)
    (h₂ : Units.mk0 Complex.I Complex.I_ne_zero ^ (2 * 2) = 1) :
    multiplicativeCentralCharge ((starRingEnd ℂ).comp (maxCyclotomic ℂ).subtype)
        (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2)
          (Units.mk0 Complex.I Complex.I_ne_zero) h₁ h₂)) =
      (1 - Complex.I) / (Real.sqrt 2 : ℝ) := by
  rw [multiplicativeCentralCharge_comp_subtype (starRingEnd ℂ), centralCharge_eq,
    VecG.gaussSum_twist_cyclic_two, VecG.premodularDim_twist_cyclic_two]
  simp [sub_eq_add_neg]

/-- **The semion, every embedding.**  For an embedding `ι` of the maximal cyclotomic subfield
of an algebraically closed field of characteristic zero and a square root `i` of `-1`, the
central charge of the semion with twists `1` and `i` is `(1 + ι(i)) / √2`, and `ι(i)` is one of
the two complex square roots of `-1`. -/
theorem multiplicativeCentralCharge_semion_embedding {k : Type u} [Field k] [IsAlgClosed k]
    [CharZero k] (i : kˣ) (h₁ : i ^ (2 * 2) = 1) (h₂ : i ^ (2 * 2) = 1)
    (z : maxCyclotomic k) (hz : (z : k) = (i : k)) (hi : (i : k) ^ 2 = -1)
    (ι : maxCyclotomic k →+* ℂ) :
    multiplicativeCentralCharge ι
        (VecG.twist (mulAbelianCocycles₃.cyclic (n := 2) i h₁ h₂)) =
      (1 + ι z) / (Real.sqrt 2 : ℝ) ∧ (ι z = Complex.I ∨ ι z = -Complex.I) := by
  have hpre := VecG.isPremodular_twist (mulAbelianCocycles₃.cyclic (n := 2) i h₁ h₂)
  have hD : globalDim k (VecG k (mulAbelianCocycles₃.toCocycle
      (mulAbelianCocycles₃.cyclic (n := 2) i h₁ h₂))) = ((2 : ℕ) : k) := by
    rw [hpre.2.globalDim_eq_premodularDim k, VecG.premodularDim_twist_cyclic_two]
    norm_num
  refine ⟨?_, ?_⟩
  · rw [multiplicativeCentralCharge_eq_of_globalDim_eq_natCast hpre ι (1 + z)
      (by rw [VecG.gaussSum_twist_cyclic_two]; simp [hz]) 2 hD, map_add, map_one]
    norm_num
  · have hz2 : z ^ 2 = -1 := Subtype.ext (by simp [hz, hi])
    have h2 : ι z ^ 2 = -1 := by rw [← map_pow, hz2, map_neg, map_one]
    have h3 : (ι z - Complex.I) * (ι z + Complex.I) = 0 := by
      linear_combination h2 - Complex.I_sq
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact Or.inl (sub_eq_zero.1 h4)
    · exact Or.inr (eq_neg_of_add_eq_zero_left h4)

/-- **The toric code**, the graded vector spaces of `ℤ/2 × ℤ/2` with braiding `(-1)^(a b')`:
a modular category with Gauss sum `1 + 1 + 1 - 1 = 2` and global dimension `4`, of central
charge `2 / √4 = 1` for every embedding. -/
theorem multiplicativeCentralCharge_toric (ι : maxCyclotomic ℂ →+* ℂ) :
    IsModular ℂ (VecG.twist (VecG.toricCocycle ℂ)) ∧
      multiplicativeCentralCharge ι (VecG.twist (VecG.toricCocycle ℂ)) = 1 := by
  refine ⟨(VecG.isModular_twist_iff _).2 (VecG.toricCocycle_nondegenerate two_ne_zero), ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [multiplicativeCentralCharge_vecG (VecG.toricCocycle ℂ) ι
    (fun g => if g.toAdd = (1, 1) then -1 else 1)
    (fun g => by rw [VecG.toricCocycle_braid_self]; split_ifs <;> simp),
    GaussSumSanity.sum_multiplicative_zmod_two_prod]
  simp only [toAdd_ofAdd, Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
  norm_num [h4]

/-- **The three fermion category**, the graded vector spaces of `ℤ/2 × ℤ/2` with braiding
`(-1)^(a a' + b b' + a b')`: a modular category with Gauss sum `1 - 1 - 1 - 1 = -2` and global
dimension `4`, of central charge `-2 / √4 = -1` for every embedding. -/
theorem multiplicativeCentralCharge_threeFermion (ι : maxCyclotomic ℂ →+* ℂ) :
    IsModular ℂ (VecG.twist (VecG.threeFermionCocycle ℂ)) ∧
      multiplicativeCentralCharge ι (VecG.twist (VecG.threeFermionCocycle ℂ)) = -1 := by
  refine ⟨(VecG.isModular_twist_iff _).2 (VecG.threeFermionCocycle_nondegenerate two_ne_zero),
    ?_⟩
  have h4 : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hne : ∀ x : ZMod 2 × ZMod 2, x ≠ 0 → Multiplicative.ofAdd x ≠ 1 := fun x hx h =>
    hx (Multiplicative.ofAdd.injective h)
  rw [multiplicativeCentralCharge_vecG (VecG.threeFermionCocycle ℂ) ι
    (fun g => if g = 1 then 1 else -1)
    (fun g => by rw [VecG.threeFermionCocycle_braid_self]; split_ifs <;> simp),
    GaussSumSanity.sum_multiplicative_zmod_two_prod]
  rw [if_pos (show Multiplicative.ofAdd ((0, 0) : ZMod 2 × ZMod 2) = 1 from rfl),
    if_neg (hne (0, 1) (by decide)), if_neg (hne (1, 0) (by decide)),
    if_neg (hne (1, 1) (by decide))]
  simp only [Fintype.card_multiplicative, Fintype.card_prod, ZMod.card]
  norm_num [h4]

/-- **Super vector spaces**, the graded vector spaces of the group with two elements with
braiding `(-1)^(a b)`, form a pre-modular category that is not modular; the Gauss sum is
`1 - 1 = 0`, so the central charge is `0` for every embedding, and is not a root of unity. -/
theorem multiplicativeCentralCharge_sVec (ι : maxCyclotomic ℂ →+* ℂ) :
    IsPremodular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      ¬ IsModular ℂ (VecG.twist (VecG.sVecCocycle ℂ)) ∧
      multiplicativeCentralCharge ι (VecG.twist (VecG.sVecCocycle ℂ)) = 0 ∧
      ¬ IsOfFinOrder (multiplicativeCentralCharge ι (VecG.twist (VecG.sVecCocycle ℂ))) := by
  have hpre := VecG.isPremodular_twist (VecG.sVecCocycle ℂ)
  have hD : globalDim ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))) =
      ((2 : ℕ) : ℂ) := by
    rw [hpre.2.globalDim_eq_premodularDim ℂ, VecG.premodularDim_twist_sVec]
    norm_num
  have h0 : multiplicativeCentralCharge ι (VecG.twist (VecG.sVecCocycle ℂ)) = 0 := by
    rw [multiplicativeCentralCharge_eq_of_globalDim_eq_natCast hpre ι 0
      (by rw [VecG.gaussSum_twist_sVec]; rfl) 2 hD, map_zero, zero_div]
  refine ⟨hpre, fun hmod => ?_, h0, ?_⟩
  · have h1 := norm_multiplicativeCentralCharge hmod ι
    rw [h0, norm_zero] at h1
    exact zero_ne_one h1
  · rw [h0]
    intro h
    obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    rw [zero_pow hn.ne'] at hpow
    exact zero_ne_one hpow

end GradedVectorSpaces

/-! ### Outside pre-modular categories -/

/-- The pointed category of a bicharacter, whose only objects are the elements of the group, is
not a fusion category, so no automorphism of its identity functor makes it pre-modular: the
central charge takes the default value `0`. -/
theorem multiplicativeCentralCharge_pointed {G : Type u} [AddCommGroup G]
    (b : Bicharacter G ℂ) (θ : 𝟭 (Pointed b) ≅ 𝟭 (Pointed b)) (ι : maxCyclotomic ℂ →+* ℂ) :
    multiplicativeCentralCharge ι θ = 0 :=
  multiplicativeCentralCharge_of_not_isPremodular ι (Pointed.not_isPremodular b θ)

end MultiplicativeCentralChargeSanity

end TensorCat
