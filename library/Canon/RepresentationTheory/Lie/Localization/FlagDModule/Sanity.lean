import Canon.RepresentationTheory.Lie.Localization.FlagDModule
import Canon.AlgebraicGeometry.DModule.CharacteristicVariety.Conical

noncomputable section

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

namespace FlagDModuleSanity

/-- Conjugation by the transposition `(0 1)`, an involution of `S₃`. -/
def conjSwap : Equiv.Perm (Fin 3) →* Equiv.Perm (Fin 3) :=
  (MulAut.conj (Equiv.swap (0 : Fin 3) 1)).toMonoidHom

/-- `S₃` on `{0, 1, 2}` with `σ` the conjugation by `(0 1)`: the twisted action of `(1 2)` sends
`(0, 0)` to `((1 2)·0, (0 2)·0) = (0, 2)`.
Catalogue: rt-con-twisted-diagonal-g-action-x-x-via-involution. -/
theorem twistedDiagonal_swap :
    (MulAction.twistedDiagonal (X := Fin 3) conjSwap).smul (Equiv.swap 1 2) (0, 0) = (0, 2) := by
  decide

/-- For an inner twist `σ = Ad h`, the map `(x, y) ↦ (x, h⁻¹y)` intertwines the twisted action with
the diagonal action `Prod.mulAction`.
Catalogue: rt-con-twisted-diagonal-g-action-x-x-via-involution. -/
theorem twistedDiagonal_conj {G X : Type*} [Group G] [MulAction G X] (h g : G) (p : X × X) :
    (((MulAction.twistedDiagonal (MulAut.conj h).toMonoidHom).smul g p).1,
      h⁻¹ • ((MulAction.twistedDiagonal (MulAut.conj h).toMonoidHom).smul g p).2) =
      g • (p.1, h⁻¹ • p.2) := by
  show (g • p.1, h⁻¹ • (h * g * h⁻¹) • p.2) = (g • p.1, g • h⁻¹ • p.2)
  rw [mul_smul, mul_smul, inv_smul_smul]

section Enveloping

open LieAlgebra LieAlgebra.ActionEnveloping

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

/-- On `U(𝔤) ⊆ U°` the extension of `τ` is the differentiation homomorphism `τ : U(𝔤) → End_k(A)`
of `Lie.UniversalEnveloping.Filtration`.
Catalogue: rt-con-sheaf-rings-u-o-x-k-u. -/
theorem toEnd_comp_ofEnveloping :
    (toEnd α).comp (ofEnveloping α) = UniversalEnvelopingAlgebra.differentiation k L A α := by
  apply UniversalEnvelopingAlgebra.hom_ext
  refine LieHom.ext fun ξ => ?_
  show toEnd α (ofEnveloping α (UniversalEnvelopingAlgebra.ι k ξ)) =
    UniversalEnvelopingAlgebra.differentiation k L A α (UniversalEnvelopingAlgebra.ι k ξ)
  rw [ofEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply]
  show toEnd α (RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (0, ξ))) = _
  rw [toEnd, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp

/-- On `g° = O_X ⊗ 𝔤 ⊆ U°` the extension of `τ` is the anchor `τ : g° → T_X` of
`DModule.TwistedFlag`: `f ⊗ ξ ↦ f τ(ξ)`.
Catalogue: rt-con-sheaf-rings-u-o-x-k-u. -/
theorem toEnd_ofSection (s : A ⊗[k] L) :
    toEnd α (ofSection α s) = (actionAnchor α s : A →ₗ[k] A) := by
  induction s using TensorProduct.induction_on with
  | zero => simp
  | tmul f ξ =>
    have hs : ofSection α (f ⊗ₜ ξ) = ofFun α f * ofLie α ξ := by simp [ofSection]
    have hf : ofFun α f = RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (f, 0)) := rfl
    have hl : ofLie α ξ = RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (0, ξ)) := rfl
    rw [hs, map_mul, hf, hl, toEnd, RingQuot.liftAlgHom_mkAlgHom_apply,
      RingQuot.liftAlgHom_mkAlgHom_apply]
    ext b
    simp [actionAnchor, UniversalEnvelopingAlgebra.differentiation]
  | add s t hs ht => rw [map_add, map_add, hs, ht, map_add, Derivation.coe_add_linearMap]

/-- The `U(𝔤)`-module structure of `U°` at `η = 1`: `ξ(f ⊗ 1) = τ(ξ)f ⊗ 1 + f ⊗ ξ`.
Catalogue: rt-con-sheaf-rings-u-o-x-k-u. -/
theorem ofEnveloping_mul_ofFun (ξ : L) (f : A) :
    ofEnveloping α (UniversalEnvelopingAlgebra.ι k ξ) * ofFun α f =
      ofFun α (α ξ f) + ofFun α f * ofLie α ξ := by
  have h := RingQuot.mkAlgHom_rel k (Rel.anchor (α := α) ξ f)
  simp only [map_mul, map_add] at h
  have he : ofEnveloping α (UniversalEnvelopingAlgebra.ι k ξ) =
      RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (0, ξ)) := by
    rw [ofEnveloping, UniversalEnvelopingAlgebra.lift_ι_apply]
    rfl
  have hf : ∀ a, ofFun α a = RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (a, 0)) :=
    fun _ => rfl
  have hl : ofLie α ξ = RingQuot.mkAlgHom k (Rel α) (TensorAlgebra.ι k (0, ξ)) := rfl
  rw [he, hf, hf, hl, add_comm]
  exact h

/-- Degenerate case, the zero action `τ = 0`: the extension of `τ` sends `η ∈ U(𝔤) ⊆ U°` to the
scalar `ε(η)`, with `ε : U(𝔤) → k` the augmentation (the lift of `0 : 𝔤 → k`).
Catalogue: rt-con-sheaf-rings-u-o-x-k-u. -/
theorem toEnd_ofEnveloping_zero (η : UniversalEnvelopingAlgebra k L) :
    toEnd (0 : L →ₗ⁅k⁆ Derivation k A A) (ofEnveloping 0 η) =
      algebraMap k (Module.End k A) (UniversalEnvelopingAlgebra.lift k (0 : L →ₗ⁅k⁆ k) η) := by
  have h : (toEnd (0 : L →ₗ⁅k⁆ Derivation k A A)).comp (ofEnveloping 0) =
      (Algebra.ofId k (Module.End k A)).comp (UniversalEnvelopingAlgebra.lift k 0) := by
    rw [toEnd_comp_ofEnveloping]
    apply UniversalEnvelopingAlgebra.hom_ext
    refine LieHom.ext fun ξ => ?_
    simp [UniversalEnvelopingAlgebra.differentiation]
  exact AlgHom.congr_fun h η

end Enveloping

section FlagDiffOp

open LieAlgebra LieAlgebra.ActionEnveloping

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

/-- The sections of `b° = ker τ` vanish in `D`.
Catalogue: rt-con-sheaf-d-d-b-differential-operators-flag-variety-via-smash-pr. -/
theorem flagDiffOp_isotropy (s : A ⊗[k] L) (hs : s ∈ actionIsotropy α) :
    (RingQuot.mkAlgHom k _ : ActionEnveloping α →ₐ[k] FlagDiffOp α) (ofSection α s) = 0 := by
  rw [← map_zero (RingQuot.mkAlgHom k _)]
  apply RingQuot.mkAlgHom_rel
  rw [sub_zero]
  exact TwoSidedIdeal.subset_span ⟨s, hs, rfl⟩

/-- `D` acts on `O_X`: the extension `U° → End_k(O_X)` of `τ` factors through `D`.
Catalogue: rt-con-sheaf-d-d-b-differential-operators-flag-variety-via-smash-pr. -/
theorem flagDiffOp_acts :
    ∃ φ : FlagDiffOp α →ₐ[k] Module.End k A,
      φ.comp (RingQuot.mkAlgHom k _ : ActionEnveloping α →ₐ[k] FlagDiffOp α) = toEnd α := by
  have hle : isotropyIdeal α ≤ TwoSidedIdeal.ker (toEnd α) := by
    rw [isotropyIdeal, TwoSidedIdeal.span_le]
    rintro _ ⟨s, hs, rfl⟩
    rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, toEnd_ofSection, LinearMap.mem_ker.mp hs,
      Derivation.coe_zero_linearMap]
  refine ⟨RingQuot.liftAlgHom k ⟨toEnd α, fun x y h => ?_⟩, ?_⟩
  · have := hle h
    rwa [TwoSidedIdeal.mem_ker, map_sub, sub_eq_zero] at this
  · exact AlgHom.ext fun x => RingQuot.liftAlgHom_mkAlgHom_apply k (toEnd α) _ x

/-- A point (`A = k`, `𝔤` acting by `0`): `b° = g°`, so every `ξ ∈ 𝔤` vanishes in `D`.
Catalogue: rt-con-sheaf-d-d-b-differential-operators-flag-variety-via-smash-pr. -/
theorem flagDiffOp_point (ξ : L) :
    (RingQuot.mkAlgHom k _ :
        ActionEnveloping (0 : L →ₗ⁅k⁆ Derivation k k k) →ₐ[k] FlagDiffOp (0 : L →ₗ⁅k⁆ _))
      (ofLie _ ξ) = 0 := by
  have h := flagDiffOp_isotropy (0 : L →ₗ⁅k⁆ Derivation k k k) ((1 : k) ⊗ₜ ξ)
    (LinearMap.mem_ker.mpr (by simp [actionAnchor]))
  simpa [ofSection] using h

end FlagDiffOp

section PartialFlag

open Matrix

variable (K : Type*) [Field K]

/-- The upper triangular Borel subgroup of `SL₂(K)`. -/
def upperBorel : Subgroup (SpecialLinearGroup (Fin 2) K) where
  carrier := {g | (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0}
  mul_mem' {a b} ha hb := by
    have ha : (a : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := ha
    have hb : (b : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := hb
    show (↑(a * b) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    simp only [SpecialLinearGroup.coe_mul, mul_apply, Fin.sum_univ_two]
    rw [ha, hb]
    ring
  one_mem' := by simp
  inv_mem' {a} ha := by
    have ha : (a : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 := ha
    show (↑(a⁻¹) : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
    simp [SpecialLinearGroup.coe_inv, adjugate_fin_two, ha]

/-- The representative `w = !![0, -1; 1, 0]` of the simple reflection of `SL₂`. -/
def weyl : SpecialLinearGroup (Fin 2) K :=
  ⟨!![0, -1; 1, 0], by rw [det_fin_two_of]; ring⟩

/-- Bruhat for `SL₂`: `P_α = B ⊔ ⟨w⟩` is all of `SL₂(K)`.
Catalogue: rt-con-variety-x-alpha-projection-p-alpha-fibered-product-y-alpha. -/
theorem minimalParabolic_weyl : FlagVariety.minimalParabolic (upperBorel K) (weyl K) = ⊤ := by
  refine eq_top_iff.mpr fun g _ => ?_
  show g ∈ upperBorel K ⊔ Subgroup.zpowers (weyl K)
  by_cases hc : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · exact Subgroup.mem_sup_left hc
  have hdet := g.2
  rw [det_fin_two] at hdet
  obtain ⟨u, hu, hu'⟩ : ∃ u : SpecialLinearGroup (Fin 2) K, u ∈ upperBorel K ∧
      (u : Matrix (Fin 2) (Fin 2) K) = !![1, (g : Matrix (Fin 2) (Fin 2) K) 0 0 /
        (g : Matrix (Fin 2) (Fin 2) K) 1 0; 0, 1] :=
    ⟨⟨_, by rw [det_fin_two_of]; ring⟩, by show (!![_, _; _, _] : Matrix _ _ K) 1 0 = 0; simp,
      rfl⟩
  obtain ⟨b, hb, hb'⟩ : ∃ b : SpecialLinearGroup (Fin 2) K, b ∈ upperBorel K ∧
      (b : Matrix (Fin 2) (Fin 2) K) = !![(g : Matrix (Fin 2) (Fin 2) K) 1 0,
        (g : Matrix (Fin 2) (Fin 2) K) 1 1; 0, ((g : Matrix (Fin 2) (Fin 2) K) 1 0)⁻¹] :=
    ⟨⟨_, by rw [det_fin_two_of, mul_zero, sub_zero, mul_inv_cancel₀ hc]⟩,
      by show (!![_, _; _, _] : Matrix _ _ K) 1 0 = 0; simp, rfl⟩
  have hg : g = u * weyl K * b := by
    refine SpecialLinearGroup.ext _ _ fun i j => ?_
    rw [SpecialLinearGroup.coe_mul, SpecialLinearGroup.coe_mul, hu', hb']
    fin_cases i <;> fin_cases j <;> simp [weyl, mul_apply, Fin.sum_univ_two]
    all_goals field_simp
    all_goals first | linear_combination hdet | linear_combination -hdet
  rw [hg]
  exact mul_mem (mul_mem (Subgroup.mem_sup_left hu)
    (Subgroup.mem_sup_right (Subgroup.mem_zpowers _))) (Subgroup.mem_sup_left hb)

/-- For `SL₂` (one simple root `α`) `X_α` is a point, while `X = SL₂/B` is not.
Catalogue: rt-con-variety-x-alpha-projection-p-alpha-fibered-product-y-alpha. -/
theorem partialOfType_sl2 :
    Subsingleton (FlagVariety.PartialOfType (upperBorel K) (weyl K)) ∧
      ¬ Subsingleton (FlagVariety (upperBorel K)) := by
  refine ⟨⟨fun x y => ?_⟩, ?_⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
    exact QuotientGroup.eq.mpr (by rw [minimalParabolic_weyl]; exact Subgroup.mem_top _)
  · rintro ⟨h⟩
    have := QuotientGroup.eq.mp (h (QuotientGroup.mk 1) (QuotientGroup.mk (weyl K)))
    rw [inv_one, one_mul] at this
    change (!![0, -1; 1, 0] : Matrix (Fin 2) (Fin 2) K) 1 0 = 0 at this
    simp at this

/-- `(x, y) ∈ Y_α` exactly when `g⁻¹h ∈ P_α` for `x = gB`, `y = hB`: the relative position of `x`
and `y` lies in `P_α` (`Z₁ ∪ Z_{s_α}` for a Tits system).
Catalogue: rt-con-variety-x-alpha-projection-p-alpha-fibered-product-y-alpha. -/
theorem mem_fibreSquareOfType_iff {G : Type*} [Group G] (B : Subgroup G) (s : G)
    (x y : FlagVariety B) :
    (∃ q : FlagVariety.FibreSquareOfType B s, q.1 = (x, y)) ↔
      (Quotient.out x)⁻¹ * Quotient.out y ∈ FlagVariety.minimalParabolic B s := by
  have hp : ∀ z : FlagVariety B,
      FlagVariety.projOfType B s z = ((Quotient.out z : G) : FlagVariety.PartialOfType B s) := by
    intro z
    conv_lhs => rw [← QuotientGroup.out_eq' z]
    rfl
  constructor
  · rintro ⟨⟨p, hq⟩, rfl⟩
    rw [hp, hp] at hq
    exact QuotientGroup.eq.mp hq
  · intro h
    exact ⟨⟨(x, y), by rw [hp, hp]; exact QuotientGroup.eq.mpr h⟩, rfl⟩

/-- Degenerate type: if the representative `s` lies in `B`, then `P_α = B` and `p_α` is
injective (`X_α = X`).
Catalogue: rt-con-variety-x-alpha-projection-p-alpha-fibered-product-y-alpha. -/
theorem projOfType_injective_of_mem {G : Type*} [Group G] (B : Subgroup G) (s : G) (hs : s ∈ B) :
    Function.Injective (FlagVariety.projOfType B s) := by
  have hP : FlagVariety.minimalParabolic B s = B := sup_eq_left.mpr (Subgroup.zpowers_le.mpr hs)
  intro x y hxy
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
  have hxy' : (g : FlagVariety.PartialOfType B s) = h := hxy
  have := QuotientGroup.eq.mp hxy'
  rw [hP] at this
  exact QuotientGroup.eq.mpr this

end PartialFlag

section SymbolVariety

open AlgebraicGeometry.cotangentBundle

variable {k A L : Type*} [CommRing k] [CommRing A] [Algebra k A] [LieRing L] [LieAlgebra k L]
  (α : L →ₗ⁅k⁆ Derivation k A A)

/-- Trivial `K`: `N_{1} = T*X`.
Catalogue: rt-con-ideal-i-k-variety-n-k. -/
theorem symbolVariety_bot : symbolVariety α ⊥ = Set.univ := by
  refine Set.eq_univ_of_forall fun p => ?_
  rw [symbolVariety, PrimeSpectrum.mem_zeroLocus, symbolIdeal]
  show Ideal.span _ ≤ p.asIdeal
  rw [Ideal.span_le]
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [SetLike.mem_coe, LieSubalgebra.mem_bot] at hξ
  simp [hξ]

/-- `N_K` is conical: stable under the fibre scalings `ω ↦ cω` of `T*X`.
Catalogue: rt-con-ideal-i-k-variety-n-k. -/
theorem symbolVariety_isConical (K : LieSubalgebra k L) : IsConical (symbolVariety α K) := by
  intro c p hp
  rw [symbolVariety, PrimeSpectrum.mem_zeroLocus] at hp ⊢
  rw [PrimeSpectrum.comap_asIdeal]
  show symbolIdeal α K ≤ _
  rw [symbolIdeal, Ideal.span_le]
  rintro _ ⟨ξ, hξ, rfl⟩
  rw [SetLike.mem_coe, Ideal.mem_comap]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, scaling_ι]
  rw [Algebra.smul_def]
  exact Ideal.mul_mem_left _ _ (hp (Ideal.subset_span ⟨ξ, hξ, rfl⟩))

/-- `N_K` contains the zero section of `T*X`: a point of `T*X` at which every cotangent fibre
coordinate `ι(D)` vanishes lies in `N_K`.
Catalogue: rt-con-ideal-i-k-variety-n-k. -/
theorem zeroSection_subset_symbolVariety (K : LieSubalgebra k L)
    (p : PrimeSpectrum (SymmetricAlgebra A (Derivation k A A)))
    (hp : Set.range (SymmetricAlgebra.ι A (Derivation k A A)) ⊆ p.asIdeal) :
    p ∈ symbolVariety α K := by
  rw [symbolVariety, PrimeSpectrum.mem_zeroLocus, symbolIdeal]
  show Ideal.span _ ≤ p.asIdeal
  rw [Ideal.span_le]
  rintro _ ⟨ξ, -, rfl⟩
  exact hp ⟨_, rfl⟩

end SymbolVariety

section SymbolVarietyLine

open AlgebraicGeometry.cotangentBundle Polynomial

variable (k : Type*) [Field k]

/-- Evaluation of a derivation of `k[X]` at `X`, the fibre coordinate `ω ↦ ω(d/dX)` of `T*𝔸¹`. -/
def derivationEvalX : Derivation k k[X] k[X] →ₗ[k[X]] k[X] where
  toFun D := D X
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The affine line `A = k[X]` with `𝔤 = Der_k(k[X])` acting by itself and `K = G`: `N_K` is not
all of `T*X` (it is the zero section); the point `ker(ι(D) ↦ D(X))` misses it, as `d/dX ↦ 1`.
Catalogue: rt-con-ideal-i-k-variety-n-k. -/
theorem symbolVariety_top_ne_univ :
    symbolVariety (LieHom.id : Derivation k k[X] k[X] →ₗ⁅k⁆ Derivation k k[X] k[X]) ⊤ ≠
      Set.univ := by
  intro h
  let φ := SymmetricAlgebra.lift (derivationEvalX k)
  have hp : (RingHom.ker φ.toRingHom).IsPrime := RingHom.ker_isPrime _
  have hmem := h ▸ Set.mem_univ (⟨RingHom.ker φ.toRingHom, hp⟩ : PrimeSpectrum _)
  rw [symbolVariety, PrimeSpectrum.mem_zeroLocus, symbolIdeal] at hmem
  have := hmem (Ideal.subset_span ⟨derivative', Submodule.mem_top, rfl⟩)
  simp [φ, SymmetricAlgebra.lift_ι_apply, derivationEvalX] at this

end SymbolVarietyLine

end FlagDModuleSanity
