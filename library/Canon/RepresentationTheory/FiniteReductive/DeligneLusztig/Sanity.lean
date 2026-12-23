import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoBlock
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.GLTwoJordanData
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.MultiplicativeSeries
import Canon.Lemmas.ComplementaryLemmas.FiniteReductive.TrivialRadical
import Canon.RepresentationTheory.FiniteReductive.DeligneLusztig

noncomputable section

section Tests

open CategoryTheory MonoidAlgebra HopfAlgebra ComplementaryLemmas

universe u

variable {G : Type u} [Group G]

namespace MonoidHom

variable (F : G →* G)

/-- `G^F ⊆ X_P`: an `F`-fixed `g` has `g⁻¹F(g) = 1 ∈ U`. -/
theorem fixed_mem_deligneLusztigVariety (U : Subgroup G) {g : G} (hg : F g = g) :
    g ∈ F.deligneLusztigVariety U := by
  change g⁻¹ * F g ∈ U
  rw [hg, inv_mul_cancel]
  exact U.one_mem

/-- `X_P` is stable under `G^F` on the left and under `F`-fixed `l` normalising `U` on the right. -/
theorem mul_mem_deligneLusztigVariety (U : Subgroup G) {g x l : G} (hg : F g = g) (hl : F l = l)
    (hU : ∀ u ∈ U, l⁻¹ * u * l ∈ U) (hx : x ∈ F.deligneLusztigVariety U) :
    g * x * l ∈ F.deligneLusztigVariety U := by
  change (g * x * l)⁻¹ * F (g * x * l) ∈ U
  rw [map_mul, map_mul, hg, hl,
    show (g * x * l)⁻¹ * (g * F x * l) = l⁻¹ * (x⁻¹ * F x) * l by
      simp only [mul_inv_rev, mul_assoc, inv_mul_cancel_left]]
  exact hU _ hx

/-- For `U = 1` (a torus, `P = T`), `X_P = G^F`. -/
theorem deligneLusztigVariety_bot : F.deligneLusztigVariety ⊥ = {g | F g = g} := by
  ext g
  simp only [deligneLusztigVariety, langMap, Set.mem_ofPred_eq, Subgroup.mem_bot, inv_mul_eq_one]
  exact eq_comm

end MonoidHom

namespace ComplementaryLemmas.DeligneLusztig

variable {F : G →* G} {U L : Subgroup G} {Λ : Type u} [CommRing Λ] {V : Rep.{u} Λ (ActingGroup F L)}

/-- `G^F` acts freely on the permutation models, as it does on the Deligne–Lusztig variety. -/
theorem IsPermutationSummand.left_free (h : IsPermutationSummand F U L V) :
    ∃ (Ω : Type u) (_ : Finite Ω) (_ : MulAction (ActingGroup F L) Ω),
      (∀ (ω : Ω) (g : F.eqLocus (MonoidHom.id G)), ((g, 1) : ActingGroup F L) • ω = ω → g = 1) ∧
      Nonempty (Retract V (Rep.ofMulAction Λ (ActingGroup F L) Ω)) := by
  obtain ⟨Ω, h1, h2, hst, hV⟩ := h
  refine ⟨Ω, h1, h2, fun ω g hg => ?_, hV⟩
  obtain ⟨x, -, hx⟩ := hst ω
  simpa only [MulOpposite.unop_one, OneMemClass.coe_one, mul_one, mul_eq_right,
    OneMemClass.coe_eq_one] using (hx _).1 hg

/-- `L^F` acts freely on the permutation models, as it does on the Deligne–Lusztig variety. -/
theorem IsPermutationSummand.right_free (h : IsPermutationSummand F U L V) :
    ∃ (Ω : Type u) (_ : Finite Ω) (_ : MulAction (ActingGroup F L) Ω),
      (∀ (ω : Ω) (l : (L.subgroupOf (F.eqLocus (MonoidHom.id G)))ᵐᵒᵖ),
        ((1, l) : ActingGroup F L) • ω = ω → l = 1) ∧
      Nonempty (Retract V (Rep.ofMulAction Λ (ActingGroup F L) Ω)) := by
  obtain ⟨Ω, h1, h2, hst, hV⟩ := h
  refine ⟨Ω, h1, h2, fun ω l hl => ?_, hV⟩
  obtain ⟨x, -, hx⟩ := hst ω
  apply MulOpposite.unop_injective
  simpa only [OneMemClass.coe_one, one_mul, mul_eq_left, OneMemClass.coe_eq_one,
    MulOpposite.unop_one] using (hx _).1 hl

end ComplementaryLemmas.DeligneLusztig

section TrivialRadical

variable {k : Type u} [Field k] [IsSepClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (F : Points k H k →* Points k H k) [Finite (F.eqLocus (MonoidHom.id _))]
  {L : Subgroup (Points k H k)}
  (hU : L ≤ Subgroup.normalizer ((⊥ : Subgroup (Points k H k)) : Set (Points k H k)))

/-- If the unipotent radical is trivial, then the variety is the finite group `G^F`, and there is a complex
for its cohomology. -/
theorem nonempty_deligneLusztigComplex_bot (Λ : Type u) [CommRing Λ]
    (hΛ : ∃ ℓ n : ℕ, ℓ.Prime ∧ (ℓ : k) ≠ 0 ∧ (ℓ : Λ) ^ n = 0) :
    Nonempty (F.DeligneLusztigComplex hU Λ) :=
  ⟨⟨_, TrivialRadical.isPermutationComplex_pointRep F hU Λ,
    TrivialRadical.computesCohomology_pointRep F hU Λ hΛ⟩⟩

variable {F hU} {K : Type u} [Field K]

/-- The character of such a complex at `(g, l)` is the number of elements `x` of `G^F` with `g x l = x`. -/
theorem lefschetzCharacter_deligneLusztigComplex_bot (X : F.DeligneLusztigComplex hU K)
    (γ : DeligneLusztig.ActingGroup F L) :
    X.lefschetzCharacter γ = Nat.card {x : F.eqLocus (MonoidHom.id _) // γ.1 * x * γ.2.unop = x} := by
  refine (TrivialRadical.finsum_trace_eq_deligneLusztigTrace F hU X.isPermutation X.cohomology γ).trans ?_
  rw [deligneLusztigTrace_bot, Int.cast_natCast]
  exact congrArg _ (Nat.card_congr
    ⟨fun x => ⟨⟨x, x.2.1⟩, Subtype.ext x.2.2⟩, fun x => ⟨x.1, x.1.2, congrArg Subtype.val x.2⟩,
      fun _ => rfl, fun _ => rfl⟩)

end TrivialRadical

section HarishChandra

variable (K : Type*) [Field K] [CharZero K] [Fintype G]

private theorem harishChandraCharacter_top (L : Subgroup G) (gl : G × L) :
    harishChandraCharacter K ⊤ L gl = 1 := by
  simp only [harishChandraCharacter, Subgroup.mem_top,
    Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : G => trivial)]
  exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')

omit [CharZero K] [Fintype G] in
open scoped Classical in
private theorem harishChandraCharacter_bot (g : G) (h : (⊥ : Subgroup G)) :
    harishChandraCharacter K ⊥ ⊥ (g, h) = if g = 1 then (Nat.card G : K) else 0 := by
  have hh : (h : G) = 1 := Subgroup.mem_bot.1 h.2
  have e : ∀ x : G, x⁻¹ * g * x * (h : G) ∈ (⊥ : Subgroup G) ↔ g = 1 := fun x => by
    rw [hh, mul_one, Subgroup.mem_bot, mul_assoc, inv_mul_eq_one, eq_comm, mul_eq_right]
  simp only [harishChandraCharacter, e, Subgroup.card_bot, Nat.cast_one, inv_one, one_mul]
  split_ifs with hg
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ : G => hg)]
  · have : IsEmpty {x : G // g = 1} := ⟨fun x => hg x.2⟩
    rw [Nat.card_of_isEmpty, Nat.cast_zero]

/-- `U = G`, `L = 1`: `K[G/G]` is trivial, `R_1^G(β) = β(1) · 1_G` (the `|U|⁻¹` normalisation). -/
theorem harishChandraInduction_top_bot (β : (⊥ : Subgroup G) → K) :
    harishChandraInduction K ⊤ ⊥ β = fun _ => β 1 := by
  funext g
  simp only [harishChandraInduction, bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk,
    harishChandraCharacter_top, one_mul, Fintype.sum_unique, Fintype.card_unique, Nat.cast_one,
    inv_one]
  rfl

omit [CharZero K] in
/-- `U = L = 1`: `R_1^G(β)(1) = |G| β(1)` (the regular character). -/
theorem harishChandraInduction_bot_bot_one (β : (⊥ : Subgroup G) → K) :
    harishChandraInduction K ⊥ ⊥ β 1 = Nat.card G * β 1 := by
  simp only [harishChandraInduction, bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk,
    Fintype.sum_unique, Fintype.card_unique, Nat.cast_one, inv_one, one_mul]
  rw [harishChandraCharacter_bot, if_pos rfl]
  rfl

private theorem harishChandraRestriction_bot_one (U : Subgroup G) (hU : U = ⊥ ∨ U = ⊤) :
    harishChandraRestriction K U ⊥ (fun _ => 1) 1 = 1 := by
  classical
  simp only [harishChandraRestriction, bimoduleInduction, LinearMap.coe_mk, AddHom.coe_mk, mul_one]
  rcases hU with rfl | rfl
  · rw [Finset.sum_eq_single (1 : G) (fun b _ hb => by
        rw [harishChandraCharacter_bot, if_neg (inv_ne_one.2 hb)])
        (by simp only [Finset.mem_univ, not_true_eq_false, inv_one, IsEmpty.forall_iff]),
      harishChandraCharacter_bot, if_pos inv_one, Nat.card_eq_fintype_card]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  · simp only [harishChandraCharacter_top, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- Families indexed by `Finset Unit` (not a Levi system; a test of the sign `(-1)^{|I|}`):
`L_I = 1` for both `I`, `U_∅ = 1` and `U_S = G`, so the `I = ∅` term is `R_1^G *R_1^G` through
`K[G]` and the `I = S` term is `R_1^G *R_1^G` through `K[G/G]`: `D(1)(1) = |G| − 1`. -/
theorem alvisCurtisDuality_one :
    alvisCurtisDuality K (fun _ : Finset Unit => (⊥ : Subgroup G))
      (fun I => if I = ∅ then ⊥ else ⊤)
      (fun _ => 1) 1 = Nat.card G - 1 := by
  have huniv : (Finset.univ : Finset (Finset Unit)) = {∅, {()}} := by decide
  have hne : (∅ : Finset Unit) ≠ {()} := by decide
  simp only [alvisCurtisDuality, LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul, huniv]
  rw [Finset.sum_pair hne]
  simp only [Finset.card_empty, Finset.card_singleton, pow_zero, pow_one, ↓reduceIte,
    Finset.singleton_ne_empty]
  have h0 : harishChandraInduction K (⊥ : Subgroup G) ⊥
      (harishChandraRestriction K ⊥ ⊥ fun _ => 1) 1 =
      Nat.card G := by
    rw [harishChandraInduction_bot_bot_one, harishChandraRestriction_bot_one K ⊥ (.inl rfl),
      mul_one]
  have h1 : harishChandraInduction K (⊤ : Subgroup G) ⊥
      (harishChandraRestriction K ⊤ ⊥ fun _ => 1) 1 = 1 := by
    rw [harishChandraInduction_top_bot, harishChandraRestriction_bot_one K ⊤ (.inr rfl)]
  rw [h0, h1]
  ring

omit [CharZero K] [Fintype G] in
private theorem harishChandraCharacter_bot_left (L : Subgroup G) (gl : G × L) :
    harishChandraCharacter K ⊥ L gl = Nat.card {x : G // x⁻¹ * gl.1 * x * gl.2 = 1} := by
  rw [harishChandraCharacter, Subgroup.card_bot, Nat.cast_one, inv_one, one_mul]
  simp only [Subgroup.mem_bot]

omit [Group G] [CharZero K] in
open scoped Classical in
private theorem sum_card_mul {ι : Type*} [Fintype ι] (p : G → ι → Prop) (f : ι → K)
    (φ : G → ι) (hp : ∀ x i, p x i ↔ i = φ x) :
    ∑ i, (Nat.card {x : G // p x i} : K) * f i = ∑ x, f (φ x) := by
  have hc : ∀ i, (Nat.card {x : G // p x i} : K) = ∑ x, if i = φ x then 1 else 0 := fun i => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun x _ => by
      simp only [hp, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp only [hc, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- Rank zero (`S = ∅`, `L_∅ = G`, `U_∅ = 1`): `D_G` is the identity on class functions. -/
theorem alvisCurtisDuality_rankZero (β : G → K) (hβ : ∀ g x : G, β (x⁻¹ * g * x) = β g) :
    alvisCurtisDuality K (fun _ : Finset Empty => (⊤ : Subgroup G)) (fun _ => ⊥) β = β := by
  classical
  have hG : (Fintype.card G : K) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hres : ∀ l : (⊤ : Subgroup G), harishChandraRestriction K ⊥ ⊤ β l = β l := fun l => by
    have e := sum_card_mul K (fun x (h : G) => x⁻¹ * h⁻¹ * x * (l : G) = 1) β
      (fun x => x * l * x⁻¹) fun x h => by
        constructor
        · intro e
          calc h = x * l * (x⁻¹ * h⁻¹ * x * l)⁻¹ * x⁻¹ := by group
            _ = x * l * x⁻¹ := by rw [e, inv_one, mul_one]
        · rintro rfl
          group
    beta_reduce at e
    change (Fintype.card G : K)⁻¹ * ∑ h, harishChandraCharacter K ⊥ ⊤ (h⁻¹, l) * β h = β l
    simp only [harishChandraCharacter_bot_left]
    rw [e, Finset.sum_congr rfl fun x _ =>
      (by simpa only [inv_inv] using hβ (l : G) x⁻¹ : β (x * l * x⁻¹) = β l),
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hG, one_mul]
  have hu : (Finset.univ : Finset (Finset Empty)) = {∅} := by decide
  funext g
  simp only [alvisCurtisDuality, LinearMap.smul_apply,
    LinearMap.comp_apply, Pi.smul_apply, smul_eq_mul, hu, Finset.sum_singleton,
    Finset.card_empty, pow_zero, one_mul]
  rw [show harishChandraRestriction K ⊥ ⊤ β = fun l : (⊤ : Subgroup G) => β l from funext hres]
  have e := sum_card_mul K (fun x (l : (⊤ : Subgroup G)) => x⁻¹ * g * x * (l : G)⁻¹ = 1)
    (fun l : (⊤ : Subgroup G) => β l) (fun x => ⟨x⁻¹ * g * x, Subgroup.mem_top _⟩) fun x l => by
      rw [mul_inv_eq_one, Subtype.ext_iff, eq_comm]
  beta_reduce at e
  have hT : (Fintype.card (⊤ : Subgroup G) : K) = Fintype.card G := by
    rw [Fintype.card_eq_nat_card, Subgroup.card_top, Fintype.card_eq_nat_card]
  change (Fintype.card (⊤ : Subgroup G) : K)⁻¹ *
    ∑ l : (⊤ : Subgroup G), harishChandraCharacter K ⊥ ⊤ (g, l⁻¹) * β l = β g
  simp only [harishChandraCharacter_bot_left, InvMemClass.coe_inv]
  rw [e, Finset.sum_congr rfl fun x _ => hβ g x, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, hT, ← mul_assoc, inv_mul_cancel₀ hG, one_mul]

end HarishChandra

variable {K : Type u} [Field K]

/-- `Irr(0) = ∅`: the zero virtual character has no constituents. -/
theorem irreducibleConstituents_zero {Γ : Type u} [Group Γ] [Finite Γ] :
    irreducibleConstituents (0 : Γ → K) = ∅ := by
  ext χ
  simp only [irreducibleConstituents, classFunctionInner, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, ne_eq, not_true_eq_false, and_false, Set.mem_ofPred_eq,
    Set.mem_empty_iff_false]

/-- Inducing along the zero map gives no constituents. -/
theorem inducedConstituents_zero {Γ H : Type u} [Group Γ] [Finite Γ] (A : Set (H → K)) :
    inducedConstituents (0 : (H → K) →ₗ[K] (Γ → K)) A = ∅ := by
  simp only [inducedConstituents, LinearMap.zero_apply, irreducibleConstituents_zero,
    Set.iUnion_empty]

/-- The trivial one-dimensional representation is irreducible. -/
private theorem isIrreducible_trivial (Γ : Type u) [Group Γ] :
    (Representation.trivial K Γ K).IsIrreducible where
  exists_pair_ne := ⟨⊥, ⊤, fun h => bot_ne_top (congrArg Subrepresentation.toSubmodule h)⟩
  eq_bot_or_eq_top W := (IsSimpleOrder.eq_bot_or_eq_top (W.toSubmodule : Submodule K K)).imp
    Subrepresentation.ext Subrepresentation.ext

/-- `1_Γ ∈ Irr(1_Γ)` in characteristic `0`: the trivial character is irreducible and
`⟨1_Γ, 1_Γ⟩ = 1`. -/
theorem one_mem_irreducibleConstituents_one [CharZero K] {Γ : Type u} [Group Γ] [Finite Γ] :
    (fun _ => (1 : K)) ∈ irreducibleConstituents (fun _ : Γ => (1 : K)) := by
  let _ := Fintype.ofFinite Γ
  refine ⟨⟨FDRep.of (Representation.trivial K Γ K), isIrreducible_trivial Γ, ?_⟩, ?_⟩
  · funext g
    change LinearMap.trace K K LinearMap.id = 1
    rw [LinearMap.trace_id, Module.finrank_self, Nat.cast_one]
  · simp only [classFunctionInner, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    exact one_ne_zero

/-- Inducing `{1_Γ}` along the identity gives `1_Γ` as a constituent (characteristic `0`). -/
theorem one_mem_inducedConstituents_id [CharZero K] {Γ : Type u} [Group Γ] [Finite Γ] :
    (fun _ => (1 : K)) ∈
      inducedConstituents (LinearMap.id : (Γ → K) →ₗ[K] (Γ → K)) {fun _ => (1 : K)} :=
  Set.mem_biUnion (Set.mem_singleton _) one_mem_irreducibleConstituents_one
namespace DeligneLusztigDatum

variable {k : Type u} [Field k] [IsAlgClosed k] {H H' : Type u} [CommRing H] [HopfAlgebra k H]
  [CommRing H'] [HopfAlgebra k H'] {ι X Y : Type u} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] {𝒢 : ReductiveGroupWithFrobenius k H ι X Y}
  {𝒢' : ReductiveGroupWithFrobenius k H' ι Y X} [IsAlgClosed K] [CharZero K]
  (D : DeligneLusztigDatum 𝒢 𝒢' K) [Finite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))]

/-- The characters in the series of `1` are unipotent. -/
theorem lusztigSeries_one_subset :
    D.lusztigSeries (ConjClasses.mk 1) ⊆ unipotentCharacters 𝒢.frobenius K := by
  rintro χ ⟨T, θ, T', t, ⟨P, -, hT, -, hP⟩, ht, hχ⟩
  obtain rfl : t = 1 := isConj_one_left.1 (ConjClasses.mk_eq_mk_iff_isConj.1 ht)
  refine ⟨T, ?_⟩
  have hθ (g : T.fixed) : θ g = 1 := by
    obtain ⟨t, ht⟩ : ((g : (pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _)) : Points k H k) ∈
      Set.range P.point := hT ▸ g.2
    exact hP.apply_eq_one ht
  simpa only [hθ, Units.val_one] using hχ

omit [Finite ((pointsEnd 𝒢.frobenius k).eqLocus (MonoidHom.id _))] in
/-- For tori in duality, the characters of the finite torus on one side are the elements of the finite torus
on the other side. -/
theorem exists_mulEquiv_fixed {T : FrobeniusTorus 𝒢.frobenius} {T' : FrobeniusTorus 𝒢'.frobenius}
    (P : DualTori 𝒢.frobenius 𝒢'.frobenius ι X Y) (hT : Set.range P.point = T.torus)
    (hT' : Set.range P.point' = T'.torus) :
    ∃ e : (T.fixed →* Kˣ) ≃* T'.fixed,
      ∀ θ, D.IsDualAt P θ (e θ : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) :=
  TorusDuality.exists_mulEquiv D hT hT'

/-- The series of `s` is contained in `E_ℓ(G^F, s)`. -/
theorem lusztigSeries_subset_ellSeries (ℓ : ℕ)
    (s : (pointsEnd 𝒢'.frobenius k).eqLocus (MonoidHom.id _)) :
    D.lusztigSeries (ConjClasses.mk s) ⊆ D.ellSeries ℓ s := fun χ h =>
  ⟨1, Commute.one_right s, ⟨0, by rw [orderOf_one, pow_zero]⟩, by rwa [mul_one]⟩

end DeligneLusztigDatum

section MultiplicativeGroup

open ComplementaryLemmas.GmFrobenius

/-- The multiplicative group over an algebraic closure of the field with `p` elements, with the Frobenius
endomorphism `x ↦ x^q`, is dual to itself, and the choices of roots of unity exist. -/
theorem nonempty_deligneLusztigDatum (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    ∃ D : DeligneLusztigDatum (withFrobenius (AlgebraicClosure (ZMod p)) p f hf)
      (withFrobenius (AlgebraicClosure (ZMod p)) p f hf) ℂ, D.dualTori = dualTori _ p f :=
  exists_datum _ p f hf fun _ ha => RootsOfUnity.isOfFinOrder_of_isAlgebraic p ha

variable {k : Type} [Field k] [IsAlgClosed k] {p f : ℕ} [Fact p.Prime] {K : Type} [Field K]
  [IsAlgClosed K] [CharZero K]

/-- The trivial character is the only unipotent character of the finite multiplicative group; in
particular the character of order two of the field with three elements is not unipotent. -/
theorem unipotentCharacters_multiplicativeGroup
    [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))] :
    DeligneLusztigDatum.unipotentCharacters (frobenius k p f) K = {fun _ => 1} :=
  unipotentCharacters_eq (torus k p f)

variable [CharP k p] {hf : 1 ≤ f}
  (D : DeligneLusztigDatum (withFrobenius k p f hf) (withFrobenius k p f hf) K)
  (hD : D.dualTori = dualTori k p f) (s : (pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))

include hD

/-- The series of the elements of the finite multiplicative group are not empty, and those of different
elements are disjoint. -/
theorem lusztigSeries_multiplicativeGroup
    [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))] :
    (D.lusztigSeries (ConjClasses.mk s)).Nonempty ∧
      ∀ t, s ≠ t → Disjoint (D.lusztigSeries (ConjClasses.mk s)) (D.lusztigSeries (ConjClasses.mk t)) := by
  obtain ⟨θ, -, h⟩ := exists_lusztigSeries_eq D hD s
  exact ⟨h ▸ Set.singleton_nonempty _, fun t hst => disjoint_lusztigSeries D hD hst⟩

/-- The finite multiplicative group has exactly one Jordan decomposition. -/
theorem nonempty_unique_jordanDecomposition_multiplicativeGroup
    [Finite ((pointsEnd (frobenius k p f) k).eqLocus (MonoidHom.id _))]
    [Finite (((pointsEnd (frobenius k p f) k).centralizerRestrict s).eqLocus (MonoidHom.id _))] :
    Nonempty (Unique (D.JordanDecomposition s)) :=
  nonempty_unique_jordanDecomposition D hD s

/-- The data of the Jordan decomposition exist for the elements of the finite multiplicative group whose
order is prime to `ℓ`. -/
theorem nonempty_jordanDecompositionData_iff_multiplicativeGroup (ℓ : ℕ) :
    Nonempty (JordanDecompositionData D ℓ s) ↔ IsPRegular ℓ s :=
  ⟨fun ⟨J⟩ => J.isPRegular, nonempty_jordanDecompositionData D hD s⟩

/-- The linear character of these data is trivial only for the element `1`. -/
theorem linearCharacter_eq_one_iff_multiplicativeGroup (ℓ : ℕ) (J : JordanDecompositionData D ℓ s) :
    J.linearCharacter = 1 ↔ s = 1 :=
  linearCharacter_eq_one_iff D hD J

end MultiplicativeGroup

section RankTwo

/-- The general linear group of rank two over an algebraic closure of the field with `p` elements is dual
to itself, and the choices of roots of unity exist. -/
theorem nonempty_deligneLusztigDatum_glTwo (p f : ℕ) [Fact p.Prime] (hf : 1 ≤ f) :
    ∃ D : DeligneLusztigDatum (GLTwoFrobenius.withFrobenius (AlgebraicClosure (ZMod p)) p f hf)
      (GLTwoFrobenius.dualWithFrobenius (AlgebraicClosure (ZMod p)) p f hf) ℂ,
      D.dualTori = GLTwoFrobenius.dualTori _ p f :=
  GLTwoFrobenius.exists_datum _ p f hf fun _ ha => RootsOfUnity.isOfFinOrder_of_isAlgebraic p ha

variable (k : Type) [Field k] [IsAlgClosed k] {K : Type} [Field K]

/-- The unipotent characters of the group of the matrices of rank two and determinant one over the field
with `q` elements are the trivial character and the Steinberg character. -/
theorem unipotentCharacters_slTwo [IsAlgClosed K] [CharZero K] (p f : ℕ) [Fact p.Prime] [CharP k p]
    (hf : 1 ≤ f) [Finite ((pointsEnd (SLTwoFrobenius.frobenius k p f) k).eqLocus (MonoidHom.id _))] :
    DeligneLusztigDatum.unipotentCharacters (SLTwoFrobenius.frobenius k p f) K =
      {fun _ => 1, SLTwoFrobenius.steinberg k K} :=
  SLTwoFrobenius.unipotentCharacters_eq_steinberg k hf K

variable [CharP k 2] {k}

open scoped Classical in
/-- Over the field with two elements, the series of `1` consists of the trivial character and of the
character with the values `2`, `0`, `-1` at the elements of order one, two, three. -/
theorem lusztigSeries_one_glTwo [IsAlgClosed K] [CharZero K]
    (D : DeligneLusztigDatum (GLTwoFrobenius.withFrobenius k 2 1 le_rfl)
      (GLTwoFrobenius.dualWithFrobenius k 2 1 le_rfl) K)
    (hD : D.dualTori = GLTwoFrobenius.dualTori k 2 1) :
    D.lusztigSeries (ConjClasses.mk 1) =
      {fun _ => 1, fun g => if g = 1 then 2 else if g * g = 1 then 0 else -1} := by
  rw [GLTwoFrobenius.lusztigSeries_one D hD, GLTwoFrobenius.unipotentCharacters_eq K]
  congr! with g
  rw [valuesByOrder]
  congr!

variable (k K) in
/-- The group of the invertible matrices of rank two over the field with two elements has an irreducible
character that is not unipotent, the sign character. -/
theorem exists_irreducible_notMem_unipotentCharacters [IsAlgClosed K] [CharZero K] :
    ∃ V : FDRep K ((pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).eqLocus (MonoidHom.id _)),
      Representation.IsIrreducible V.ρ ∧ (∀ g, V.character g = 1 ∨ V.character g = -1) ∧
        V.character ∉ DeligneLusztigDatum.unipotentCharacters (GLTwoFrobenius.frobenius k 2 1) K := by
  have e := GLTwoBlock.fixedEquiv k
  have h : (FDRep.of (signRepresentation e K)).character = valuesByOrder 1 (-1) 1 :=
    character_signRepresentation e K
  refine ⟨FDRep.of (signRepresentation e K), isIrreducible_line _, fun g => ?_, ?_⟩
  · rw [h, valuesByOrder]
    split_ifs <;> simp
  · rw [GLTwoFrobenius.unipotentCharacters_eq K]
    exact character_signRepresentation_notMem e K

end RankTwo

section JordanDecomposition

variable {k : Type} [Field k] [IsAlgClosed k] [CharP k 2] {K : Type} [Field K] [IsAlgClosed K]
  [CharZero K] (D : DeligneLusztigDatum (GLTwoFrobenius.withFrobenius k 2 1 le_rfl)
    (GLTwoFrobenius.dualWithFrobenius k 2 1 le_rfl) K) (hD : D.dualTori = GLTwoFrobenius.dualTori k 2 1)
  {s : (pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).eqLocus (MonoidHom.id _)}

include hD

/-- The group of the invertible matrices of rank two over the field with two elements has a Jordan
decomposition for `1`, and each one maps the trivial character to the trivial character. -/
theorem toEquiv_jordanDecomposition_glTwo
    [Finite (((pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).centralizerRestrict 1).eqLocus
      (MonoidHom.id _))] :
    Nonempty (D.JordanDecomposition 1) ∧ ∀ (J : D.JordanDecomposition 1) (χ), χ.1 = (fun _ => 1) →
      (J.toEquiv χ).1 = fun _ => 1 :=
  ⟨GLTwoFrobenius.nonempty_jordanDecomposition_one hD, fun J _ =>
    GLTwoFrobenius.toEquiv_eq_one hD J⟩

/-- This group has a Jordan decomposition for an element of order three, and each one has the sign `-1`. -/
theorem sign_jordanDecomposition_glTwo (hs : orderOf s = 3)
    [Finite (((pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).centralizerRestrict s).eqLocus
      (MonoidHom.id _))] :
    Nonempty (D.JordanDecomposition s) ∧ ∀ J : D.JordanDecomposition s, J.sign = -1 := by
  refine ⟨GLTwoFrobenius.nonempty_jordanDecomposition_of_orderOf_eq_three hD hs, fun J => ?_⟩
  let _ := Fintype.ofFinite ((pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).eqLocus (MonoidHom.id _))
  let _ := Fintype.ofFinite
    (((pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).centralizerRestrict s).eqLocus (MonoidHom.id _))
  obtain ⟨θ, hθ⟩ := GLTwoFrobenius.exists_isDual hD hs
  have hs1 : (s : Points k (HopfPoint.GLTwo k) k) ≠ 1 := fun h => by
    obtain rfl : s = 1 := Subtype.ext h
    simp at hs
  have hc := GLTwoFrobenius.centralizer_eq_torus hs
  have h1 := centralizerInduction_of_comm (GLTwoFrobenius.frobenius k 2 1) s
    (by rw [hc]; exact (GLTwoFrobenius.nonsplitTorus k).comm) K (GLTwoFrobenius.nonsplitTorus k)
    (hc.le (Subgroup.mem_centralizer_singleton_iff.2 rfl))
  have h2 := GLTwoFrobenius.centralizerUnipotentCharacters_eq K hs
  have h3 (χ) : (J.toEquiv χ).1 = valuesByOrder 1 (-1) 1 :=
    (GLTwoFrobenius.lusztigSeries_of_orderOf_eq_three hD hs).subset (J.toEquiv χ).2
  have h4 := J.multiplicity _ _ _ hθ ⟨fun _ => 1, h2.ge rfl⟩
  have e1 (g : (pointsEnd (GLTwoFrobenius.frobenius k 2 1) k).eqLocus (MonoidHom.id _)) :
      (valuesByOrder 1 (-1) 1 g * valuesByOrder (-1) 1 (-1) g⁻¹ : K) = -1 := by
    rw [valuesByOrder_inv, valuesByOrder, valuesByOrder]
    split_ifs <;> simp
  rw [h3, GLTwoFrobenius.induction_of_ne_one hθ hs1] at h4
  have h5 := h4.trans (congrArg (fun ψ => _ * classFunctionInner _ ψ) h1)
  simp only [classFunctionInner, e1] at h5
  exact (Int.units_eq_one_or J.sign).resolve_left fun h6 =>
    absurd (by simpa [h6] using h5 : (-1 : K) = 1) (by norm_num)

/-- For this group the data of the Jordan decomposition exist for the elements whose order is prime to `ℓ`,
except for those of order two, which are not semisimple. -/
theorem nonempty_jordanDecompositionData_iff_glTwo (ℓ : ℕ) :
    Nonempty (JordanDecompositionData D ℓ s) ↔ IsPRegular ℓ s ∧ orderOf s ≠ 2 := by
  refine ⟨fun ⟨J⟩ => ⟨J.isPRegular, fun hs =>
    (GLTwoFrobenius.isEmpty_jordanDecompositionData_of_orderOf_eq_two hD hs).false J⟩, fun ⟨h, h2⟩ => ?_⟩
  have h3 : orderOf s = 1 ∨ orderOf s = 3 := by
    obtain ⟨g, rfl⟩ := (GLTwoBlock.fixedEquiv k).surjective s
    rw [MulEquiv.orderOf_eq] at h2 ⊢
    have key : ∀ g : Matrix.SpecialLinearGroup (Fin 2) (ZMod 2), g ≠ 1 → g ^ 2 ≠ 1 → g ^ 3 = 1 := by
      decide
    by_cases hg : g = 1
    · simp [hg]
    · have := Fact.mk Nat.prime_three
      exact .inr (orderOf_eq_prime (key g hg fun h => h2 (orderOf_eq_prime h hg)) hg)
  rcases h3 with h3 | h3
  · rw [orderOf_eq_one_iff.1 h3]
    exact nonempty_jordanDecompositionData_one D ℓ
  · exact GLTwoFrobenius.nonempty_jordanDecompositionData_of_orderOf_eq_three hD h3
      (by rwa [IsPRegular, h3] at h)

/-- The linear character of these data is trivial for `1`; the sign character is not trivial on the
unipotent elements. -/
theorem linearCharacter_eq_one_glTwo (ℓ : ℕ) (J : JordanDecompositionData D ℓ 1) :
    J.linearCharacter = 1 :=
  GLTwoFrobenius.linearCharacter_eq_one hD J

end JordanDecomposition

/-- `e_∅ = 0`. -/
theorem seriesIdempotent_empty {Γ : Type*} [Group Γ] [Fintype Γ] :
    seriesIdempotent (∅ : Set (Γ → K)) = 0 :=
  finsum_mem_empty

/-- `e_{1_Γ} = |Γ|⁻¹ Σ_g g`. -/
theorem seriesIdempotent_trivial {Γ : Type*} [Group Γ] [Fintype Γ] :
    seriesIdempotent ({fun _ => 1} : Set (Γ → K)) = ∑ g : Γ, single g (Fintype.card Γ : K)⁻¹ := by
  rw [seriesIdempotent, finsum_mem_singleton]
  simp only [one_div, mul_one]
section Cotangent

variable {k 𝔤 : Type*} [Field k] [AddCommGroup 𝔤] [Module k 𝔤] (Ad : Representation k G 𝔤)

/-- `T*(G/P)` is `G`-stable: `h · (x, ξ) = (h x, ξ ∘ Ad(h)⁻¹)`. -/
theorem cotangentFlag_smul {P : Subgroup G} {𝔭 : Submodule k 𝔤} {x : G ⧸ P}
    {ξ : Module.Dual k 𝔤} (h : G) (hx : (x, ξ) ∈ Ad.cotangentFlag P 𝔭) :
    (h • x, ξ ∘ₗ Ad h⁻¹) ∈ Ad.cotangentFlag P 𝔭 := by
  intro g hg y hy
  have hg' : ((h⁻¹ * g : G) : G ⧸ P) = x := by
    rw [show ((h⁻¹ * g : G) : G ⧸ P) = h⁻¹ • (g : G ⧸ P) from rfl,
      show (g : G ⧸ P) = h • x from hg, inv_smul_smul]
  change ξ (Ad h⁻¹ (Ad g y)) = 0
  rw [← Module.End.mul_apply, ← map_mul]
  exact hx _ hg' y hy

/-- The zero section lies in `T*(G/P)`. -/
theorem zero_mem_cotangentFlag (P : Subgroup G) (𝔭 : Submodule k 𝔤) (x : G ⧸ P) :
    (x, 0) ∈ Ad.cotangentFlag P 𝔭 :=
  fun _ _ _ _ => LinearMap.zero_apply _

end Cotangent

section Character

variable {N H J k : Type*} [Group N] [Group H] [Fintype J] [AddCommGroup k]

/-- `χ_J(x_s(t)) = t` on the root subgroups `U_s⁻`, `s ∈ J`. -/
theorem sumCoordinates_inr (φ : H →* MulAut N) (x : J → Multiplicative k →* H)
    (hx : Function.Bijective (rootCoordinates x)) (s : J) (t : k) :
    SemidirectProduct.sumCoordinates φ x hx (SemidirectProduct.inr (x s (.ofAdd t))) =
      .ofAdd t := by
  classical
  have hv : rootCoordinates x (.ofAdd (Pi.single s t)) = Abelianization.of (x s (.ofAdd t)) := by
    simp only [rootCoordinates, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
    rw [Finset.prod_eq_single s (fun b _ hb => by
      rw [Pi.single_eq_of_ne hb, ofAdd_zero, map_one, map_one])
      (by simp only [Finset.mem_univ, not_true_eq_false, Pi.single_eq_same, IsEmpty.forall_iff]),
      Pi.single_eq_same]
  simp only [SemidirectProduct.sumCoordinates, MonoidHom.coe_comp, Function.comp_apply,
    SemidirectProduct.rightHom_inr, MulEquiv.coe_toMonoidHom, ← hv]
  rw [← MulEquiv.ofBijective_apply _ hx, MulEquiv.symm_apply_apply]
  simp only [AddMonoidHom.toMultiplicative, Equiv.coe_fn_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    toAdd_ofAdd, AddMonoidHom.finsetSum_apply, Pi.evalAddMonoidHom_apply]
  rw [Finset.sum_eq_single s (fun b _ hb => by rw [Pi.single_eq_of_ne hb])
      (by simp only [Finset.mem_univ, not_true_eq_false, Pi.single_eq_same, IsEmpty.forall_iff]),
    Pi.single_eq_same]

/-- `χ_J` is trivial on `Uᴶ`. -/
theorem sumCoordinates_inl (φ : H →* MulAut N) (x : J → Multiplicative k →* H)
    (hx : Function.Bijective (rootCoordinates x)) (n : N) :
    SemidirectProduct.sumCoordinates φ x hx (SemidirectProduct.inl n) = 1 := by
  simp only [SemidirectProduct.sumCoordinates, MulEquiv.toMonoidHom_eq_coe, MonoidHom.coe_comp,
    AddMonoidHom.coe_toMultiplicative, MonoidHom.coe_coe, SemidirectProduct.rightHom_eq_right,
    Function.comp_apply, SemidirectProduct.right_inl, map_one, toAdd_one,
    AddMonoidHom.finsetSum_apply, Pi.evalAddMonoidHom_apply, Pi.zero_apply, Finset.sum_const_zero,
    ofAdd_zero]

end Character

end Tests
