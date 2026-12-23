import Canon.RingTheory.HopfAlgebra.Pointed.Lifting
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.Prime

open Matrix TensorProduct

namespace PointedLiftingSanity

instance : Fact (Nat.Prime 7) := ⟨by norm_num⟩

/-- `2 ∈ 𝔽₇ˣ`, of order `3`. -/
def u2 : (ZMod 7)ˣ := ⟨2, 4, by decide, by decide⟩
/-- `3 ∈ 𝔽₇ˣ`, of order `6`. -/
def u3 : (ZMod 7)ˣ := ⟨3, 5, by decide, by decide⟩
/-- `4 = 2⁻¹ ∈ 𝔽₇ˣ`. -/
def u4 : (ZMod 7)ˣ := ⟨4, 2, by decide, by decide⟩
/-- `6 = -1 ∈ 𝔽₇ˣ`, of order `2`. -/
def u6 : (ZMod 7)ˣ := ⟨6, 6, by decide, by decide⟩

theorem orderOf_u2 : orderOf u2 = 3 := orderOf_eq_prime (by decide) (by decide)
theorem orderOf_u6 : orderOf u6 = 2 := orderOf_eq_prime (by decide) (by decide)
theorem orderOf_u3 : orderOf u3 = 6 := (orderOf_eq_iff (by norm_num)).mpr ⟨by decide, by decide⟩

/-- The Cartan matrix of `A₁ × A₁`. -/
abbrev A1A1 : Matrix (Fin 2) (Fin 2) ℤ := diagonal fun _ => 2
/-- The Cartan matrix of `A₁`. -/
abbrev sl2 : Matrix (Fin 1) (Fin 1) ℤ := diagonal fun _ => 2

theorem fromRel_diagonal_two {n : ℕ} :
    (SimpleGraph.fromRel fun i j : Fin n => (diagonal fun _ => (2 : ℤ)) i j ≠ 0) = ⊥ := by
  ext i j
  simp only [SimpleGraph.fromRel_adj, SimpleGraph.bot_adj, iff_false, not_and]
  intro hij
  simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ (Ne.symm hij)]

/-- `A₁ × A₁` over `𝔽₇ˣ`: `g₁ = g₂ = 2`, `χ₁ = id`, `χ₂ = χ₁⁻¹`. -/
def realizationLink : A1A1.CartanRealization (ZMod 7)ˣ (ZMod 7) where
  g := ![u2, u2]
  χ := ![MonoidHom.id _, invMonoidHom]
  realization := by decide

/-- `A₁ × A₁` over `𝔽₇ˣ`: `g₁ = 2`, `g₂ = 4 = g₁⁻¹`, trivial characters. -/
def realizationTriv : A1A1.CartanRealization (ZMod 7)ˣ (ZMod 7) where
  g := ![u2, u4]
  χ := 1
  realization := by intro i j; simp

/-- `A₁ × A₁` over `𝔽₇ˣ`: `g₁ = 3`, `g₂ = 4`, `χ₁ = id`, `χ₂ = (·)²`. -/
def realizationChi : A1A1.CartanRealization (ZMod 7)ˣ (ZMod 7) where
  g := ![u3, u4]
  χ := ![MonoidHom.id _, powMonoidHom 2]
  realization := by decide

/-- In the two-copy Frobenius–Lusztig example the vertices `1`, `2` are linkable.
Catalogue: rt-def-linkable-vertices. -/
theorem isLinkable_realizationLink : realizationLink.IsLinkable 0 1 := by
  refine ⟨?_, by decide, ?_⟩
  · rw [fromRel_diagonal_two, SimpleGraph.reachable_bot]; decide
  · ext x; simp [realizationLink]

/-- Non-instance: a vertex is never linkable to itself (`i ∼ i`).
Catalogue: rt-def-linkable-vertices. -/
theorem not_isLinkable_self {ι Γ k : Type*} [CommGroup Γ] [Field k] {a : Matrix ι ι ℤ}
    (D : a.CartanRealization Γ k) (i : ι) : ¬D.IsLinkable i i :=
  fun h => h.1 (SimpleGraph.Reachable.refl i)

/-- Characterisation (5.19), first half: linkable `i`, `j` have `χᵢ(gⱼ)χⱼ(gᵢ) = 1`.
Catalogue: rt-def-linkable-vertices. -/
theorem IsLinkable.chi_mul_chi_eq_one {ι Γ k : Type*} [CommGroup Γ] [Field k]
    {a : Matrix ι ι ℤ} (D : a.CartanRealization Γ k) {i j : ι} (h : D.IsLinkable i j) :
    D.χ i (D.g j) * D.χ j (D.g i) = 1 := by
  have hij : i ≠ j := fun e => h.1 (e ▸ SimpleGraph.Reachable.refl i)
  have ha : a i j = 0 := by
    by_contra hne
    exact h.1 (SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj ..).mpr ⟨hij, Or.inl hne⟩))
  rw [D.realization, ha, zpow_zero]

/-- Non-instance (5.17): with `g₁g₂ = 1` the vertices are not linkable, though `1 ≁ 2` and
`χ₁χ₂ = ε`.
Catalogue: rt-def-linkable-vertices. -/
theorem not_isLinkable_realizationTriv : ¬realizationTriv.IsLinkable 0 1 :=
  fun h => h.2.1 (by decide)

/-- Non-instance (5.18): with `χ₁χ₂ = (·)³ ≠ ε` the vertices are not linkable, though `1 ≁ 2`
and `g₁g₂ = 5 ≠ 1`.
Catalogue: rt-def-linkable-vertices. -/
theorem not_isLinkable_realizationChi : ¬realizationChi.IsLinkable 0 1 := fun h => by
  have := congrArg (· u3) h.2.2
  revert this; decide

/-- Instance: the linking datum `λ₁₂ = 1` linking the two copies of `A₁` in `realizationLink`
(`g₁ = g₂ = 2`, `χ₂ = χ₁⁻¹` over `𝔽₇ˣ`): the linked `A₁ × A₁` datum of A–S §5.2, with
`Γ = 𝔽₇ˣ` (order `6`) larger than `⟨g₁⟩` (order `3`). Its `u(D)` is not formed here: `𝔽₇` admits
no braiding of DJ type (every unit has finite order), so no `LusztigRootVectors` exists; and it
would have dimension `6 · 3 · 3 = 54`, so it is not `u_q(sl₂)`.
Catalogue: rt-def-linking-datum. -/
def linkingDatumLink : realizationLink.LinkingDatum where
  scalar i j := if i = 0 ∧ j = 1 then 1 else 0
  scalar_eq_zero i j h := by
    rw [if_neg]; rintro ⟨rfl, rfl⟩; exact h ⟨by decide, isLinkable_realizationLink⟩

/-- The two copies can be linked, `λ₁₂ = 1`.
Catalogue: rt-def-linking-datum. -/
theorem exists_linkingDatum_isLinked : ∃ L : realizationLink.LinkingDatum, L.IsLinked 0 1 :=
  ⟨linkingDatumLink, Or.inl (by simp [linkingDatumLink])⟩

/-- Non-instance: `λᵢⱼ` is only free for `i < j`; `λ₂₁ = 0` though `2` is linkable to `1`.
Catalogue: rt-def-linking-datum. -/
theorem linkingDatum_scalar_one_zero (L : realizationLink.LinkingDatum) : L.scalar 1 0 = 0 :=
  L.scalar_eq_zero 1 0 fun h => absurd h.1 (by decide)

/-- Degenerate: with no linkable pair the only linking datum is `0`.
Catalogue: rt-def-linking-datum. -/
theorem linkingDatum_realizationTriv_eq_zero (L : realizationTriv.LinkingDatum) (i j : Fin 2) :
    L.scalar i j = 0 := by
  refine L.scalar_eq_zero i j fun ⟨hlt, h⟩ => h.2.1 ?_
  revert hlt; fin_cases i <;> fin_cases j <;> decide

/-- Instance: the linking datum of finite Cartan type `A₁ × A₁` over `Γ = 𝔽₇ˣ`, `k = 𝔽₇`, with
`g₁ = g₂ = 2`, `χ₁ = id`, `χ₂ = χ₁⁻¹` (`qᵢᵢ = 2` of order `3`) and `λ₁₂ = 1`: the linked
`A₁ × A₁` datum of A–S §5.2, with `Γ` (order `6`) larger than `⟨g₁⟩` (order `3`). Its `u(D)` is
not formed here: `𝔽₇` admits no braiding of DJ type, so no `LusztigRootVectors` exists; and it
would have dimension `6 · 3 · 3 = 54`, so it is not `u_q(sl₂)`.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
def linkingDatumOfFiniteCartanTypeLink :
    LinkingDatumOfFiniteCartanType A1A1 (ZMod 7)ˣ (ZMod 7) where
  toCartanRealization := realizationLink
  finite := inferInstance
  cartan := ⟨by decide, fun i j hij => by simp [diagonal_apply_ne _ hij], fun i j => by
    rcases eq_or_ne i j with rfl | hij
    · rfl
    · simp [diagonal_apply_ne _ hij, diagonal_apply_ne _ hij.symm]⟩
  cartan_det_pos s := by
    rw [submatrix_diagonal _ _ Subtype.coe_injective, det_diagonal]
    exact Finset.prod_pos fun _ _ => by norm_num
  ne_one := by decide
  odd_orderOf := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [realizationLink, orderOf_u2, Nat.odd_iff]
  coprime_three := by intro i j h; exfalso; revert h; fin_cases i <;> fin_cases j <;> decide
  linking := linkingDatumLink

/-- The two-copy example with `λ₁₂ = 1` is a linking datum of finite Cartan type.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
theorem exists_linkingDatumOfFiniteCartanType :
    ∃ D : LinkingDatumOfFiniteCartanType A1A1 (ZMod 7)ˣ (ZMod 7),
      D.toCartanRealization = realizationLink ∧ D.linking.IsLinked 0 1 :=
  ⟨linkingDatumOfFiniteCartanTypeLink, rfl, Or.inl (by simp [linkingDatumOfFiniteCartanTypeLink,
    linkingDatumLink])⟩

/-- Non-instance (5.5): `sl₂` with `χ(g) = -1` (order `2`) is no linking datum of finite Cartan
type, though it is a realization with `χ(g) ≠ 1`.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
theorem not_exists_linkingDatumOfFiniteCartanType_neg_one :
    ¬∃ D : LinkingDatumOfFiniteCartanType sl2 (ZMod 7)ˣ (ZMod 7),
      D.g 0 = u6 ∧ D.χ 0 = MonoidHom.id _ := by
  rintro ⟨D, hg, hχ⟩
  have h := D.odd_orderOf 0 0
  rw [hg, hχ, MonoidHom.id_apply, orderOf_u6] at h
  exact (by decide : ¬Odd 2) h

/-- Degenerate (`θ = 0`): for every finite `Γ` and field `k` the empty Cartan matrix carries a
linking datum of finite Cartan type (the source's `k[Γ]` case), and its Yetter–Drinfeld module
`V` is `0`.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
theorem exists_linkingDatumOfFiniteCartanType_fin_zero (Γ k : Type*) [CommGroup Γ] [Finite Γ]
    [Field k] :
    ∃ D : LinkingDatumOfFiniteCartanType (0 : Matrix (Fin 0) (Fin 0) ℤ) Γ k,
      ∀ v : Fin 0 →₀ k, v = 0 ∧ D.toCartanRealization.yetterDrinfeldModule.coact v = 0 :=
  ⟨{ g := Fin.elim0
     χ := Fin.elim0
     realization := fun i => i.elim0
     finite := ‹_›
     cartan := ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
     cartan_det_pos := fun s => by simp [Matrix.det_isEmpty]
     ne_one := fun i => i.elim0
     odd_orderOf := fun i => i.elim0
     coprime_three := fun i => i.elim0
     linking := ⟨fun i => i.elim0, fun i => i.elim0⟩ },
    fun v => ⟨Subsingleton.elim _ _, by rw [Subsingleton.elim v 0, map_zero]⟩⟩

section YetterDrinfeld

variable {ι Γ k : Type*} [CommGroup Γ] [Field k] {a : Matrix ι ι ℤ}

/-- Characterisation: `xᵢ ∈ V_{gᵢ}`, `δ(xᵢ) = gᵢ ⊗ xᵢ`.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
theorem coact_yetterDrinfeldModule_single (D : a.CartanRealization Γ k) (i : ι) :
    D.yetterDrinfeldModule.coact (Finsupp.single i 1) =
      MonoidAlgebra.single (D.g i) 1 ⊗ₜ[k] Finsupp.single i (1 : k) := by
  simp [CartanRealization.yetterDrinfeldModule]

/-- Characterisation: `xᵢ ∈ V^{χᵢ}`, `h·xᵢ = χᵢ(h)xᵢ`.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
theorem act_yetterDrinfeldModule_single (D : a.CartanRealization Γ k) (h : Γ) (i : ι) :
    D.yetterDrinfeldModule.act (MonoidAlgebra.single h 1) (Finsupp.single i 1) =
      (D.χ i h : k) • Finsupp.single i (1 : k) := by
  simp [CartanRealization.yetterDrinfeldModule]

/-- Agreement: the Yetter–Drinfeld braiding of `V` is diagonal with matrix `qᵢⱼ = χⱼ(gᵢ)`,
`c(xᵢ ⊗ xⱼ) = qᵢⱼ xⱼ ⊗ xᵢ`.
Catalogue: rt-def-linking-datum-finite-cartan-type. -/
theorem braiding_yetterDrinfeldModule_single (D : a.CartanRealization Γ k) (i j : ι) :
    D.yetterDrinfeldModule.braiding D.yetterDrinfeldModule
        (Finsupp.single i (1 : k) ⊗ₜ[k] Finsupp.single j (1 : k)) =
      D.braidingMatrix i j • (Finsupp.single j (1 : k) ⊗ₜ[k] Finsupp.single i (1 : k)) := by
  simp [YetterDrinfeldModule.braiding, CartanRealization.yetterDrinfeldModule,
    CartanRealization.braidingMatrix, TensorProduct.smul_tmul']

end YetterDrinfeld

section SmallEnveloping

variable {θ : ℕ} {a : Matrix (Fin θ) (Fin θ) ℤ} {Γ k : Type*} [CommGroup Γ] [Field k]
  {J F M N : Type*} [Field F] [CharZero F] [AddCommGroup M] [Module F M] [AddCommGroup N]
  [Module F N] {P : RootPairing J F M N} [P.IsCrystallographic] [Finite J] [P.IsRootSystem]
  [P.IsReduced] {q₀ : Matrix (Fin θ) (Fin θ) k} {b : P.Base} {e : b.support ≃ Fin θ}

/-- Characterisation (5.14): `aᵢaⱼ − χⱼ(gᵢ)aⱼaᵢ = λᵢⱼ(1 − gᵢgⱼ)` in `u(D)` for `i < j`, `i ≁ j`.
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
theorem smallEnveloping_linking (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) {i j : Fin θ} (hij : i < j)
    (hr : ¬(SimpleGraph.fromRel fun i j => a i j ≠ 0).Reachable i j) :
    RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl i)) *
        RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl j)) -
      (D.χ j (D.g i) : k) • (RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl j)) *
        RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl i))) =
      D.linking.scalar i j •
        (1 - RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inr (D.g i * D.g j)))) := by
  have : RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl i) * FreeAlgebra.ι k (Sum.inl j) -
        (D.χ j (D.g i) : k) • (FreeAlgebra.ι k (Sum.inl j) * FreeAlgebra.ι k (Sum.inl i))) =
      RingQuot.mkAlgHom k (D.Rel L)
        (D.linking.scalar i j • (1 - FreeAlgebra.ι k (Sum.inr (D.g i * D.g j)))) :=
    RingQuot.mkAlgHom_rel k (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨i, j, hij, hr, rfl, rfl⟩)))))
  simpa using this

/-- Characterisation (5.10): the root vector relations `a_α^(N_α) = 0` hold in `u(D)`.
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
theorem smallEnveloping_rootVector_pow (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) (α : {j // b.IsPos j}) :
    RingQuot.mkAlgHom k (D.Rel L) ((L.word α).braidedBracket D.braidingMatrix
        (fun i => FreeAlgebra.ι k (Sum.inl i : Fin θ ⊕ Γ)) ^
      orderOf (D.braidingMatrix.diagonalChar (L.root α) (L.root α))) = 0 := by
  rw [← map_zero (RingQuot.mkAlgHom k (D.Rel L))]
  exact RingQuot.mkAlgHom_rel k (Or.inr (Or.inr (Or.inr (Or.inl ⟨α, rfl, rfl⟩))))

/-- Characterisation (5.7)–(5.8): `g ↦ h_g` extends to an algebra map `k[Γ] → u(D)`; in
particular every `h_g` is a unit with inverse `h_(g⁻¹)`.
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
theorem exists_algHom_monoidAlgebra_smallEnveloping (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) :
    ∃ φ : MonoidAlgebra k Γ →ₐ[k] D.SmallEnveloping L, ∀ g : Γ,
      φ (MonoidAlgebra.single g 1) =
        RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inr g)) := by
  let f : Γ →* D.SmallEnveloping L :=
    { toFun := fun g => RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inr g))
      map_one' := (RingQuot.mkAlgHom_rel k (show D.Rel L (FreeAlgebra.ι k (Sum.inr 1)) 1 from
        Or.inl ⟨rfl, rfl⟩)).trans (map_one _)
      map_mul' := fun g g' => (RingQuot.mkAlgHom_rel k (show D.Rel L
        (FreeAlgebra.ι k (Sum.inr g) * FreeAlgebra.ι k (Sum.inr g'))
        (FreeAlgebra.ι k (Sum.inr (g * g'))) from Or.inr (Or.inl ⟨g, g', rfl, rfl⟩))).symm.trans
          (map_mul _ _ _) }
  exact ⟨MonoidAlgebra.lift k (D.SmallEnveloping L) Γ f, fun g => by simp [f]⟩

/-- Characterisation (5.14) with (5.19): for `i < j`, `i ≁ j`, the opposite-order relation
`aⱼaᵢ − χᵢ(gⱼ)aᵢaⱼ = −χᵢ(gⱼ)λᵢⱼ(1 − gᵢgⱼ)` holds in `u(D)`, since `χᵢ(gⱼ)χⱼ(gᵢ) = 1`.
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
theorem smallEnveloping_linking_swap (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) {i j : Fin θ} (hij : i < j)
    (hr : ¬(SimpleGraph.fromRel fun i j => a i j ≠ 0).Reachable i j) :
    RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl j)) *
        RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl i)) -
      (D.χ i (D.g j) : k) • (RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl i)) *
        RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inl j))) =
      -((D.χ i (D.g j) : k) * D.linking.scalar i j) •
        (1 - RingQuot.mkAlgHom k (D.Rel L) (FreeAlgebra.ι k (Sum.inr (D.g i * D.g j)))) := by
  have ha : a i j = 0 := by
    by_contra hne
    exact hr (SimpleGraph.Adj.reachable
      ((SimpleGraph.fromRel_adj ..).mpr ⟨hij.ne, Or.inl hne⟩))
  have hpq : (D.χ i (D.g j) : k) * D.χ j (D.g i) = 1 := by
    rw [← Units.val_mul, D.realization, ha, zpow_zero, Units.val_one]
  have key : ∀ {A : Type _} [Ring A] [Algebra k A] (x y h : A) (p q l : k), p * q = 1 →
      x * y - q • (y * x) = l • (1 - h) → y * x - p • (x * y) = -(p * l) • (1 - h) := by
    intro A _ _ x y h p q l hpq hxy
    rw [neg_smul, mul_smul, ← hxy, smul_sub, smul_smul, hpq, one_smul, neg_sub]
  exact key _ _ _ _ _ _ hpq (smallEnveloping_linking D L hij hr)

/-- Non-degeneracy: `u(D) ≠ 0`, through the counit `aᵢ ↦ 0`, `h ↦ 1` (which needs every `N_α`
finite: `Γ` is finite).
Catalogue: rt-def-u-pointed-hopf-algebra-linking-datum. -/
theorem smallEnveloping_one_ne_zero (D : LinkingDatumOfFiniteCartanType a Γ k)
    (L : LusztigRootVectors q₀ a b e) : (1 : D.SmallEnveloping L) ≠ 0 := by
  have := D.finite
  have hq : ∀ i j, D.braidingMatrix i j ^ Nat.card Γ = 1 := by
    intro i j
    rw [CartanRealization.braidingMatrix, of_apply, ← Units.val_pow_eq_pow_val, ← map_pow,
      pow_card_eq_one', map_one, Units.val_one]
  have hN : ∀ β γ : Fin θ → ℕ, orderOf (D.braidingMatrix.diagonalChar β γ) ≠ 0 := by
    intro β γ
    refine (IsOfFinOrder.orderOf_pos
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨Nat.card Γ, Nat.card_pos, ?_⟩)).ne'
    rw [diagonalChar, ← Finset.prod_pow]
    refine Finset.prod_eq_one fun i _ => ?_
    rw [← Finset.prod_pow]
    refine Finset.prod_eq_one fun j _ => ?_
    rw [← pow_mul, mul_comm, pow_mul, hq, one_pow]
  let φ : FreeAlgebra k (Fin θ ⊕ Γ) →ₐ[k] k := FreeAlgebra.lift k (Sum.elim 0 1)
  have hφ : ∀ w : FreeMagma (Fin θ),
      φ (w.braidedBracket D.braidingMatrix fun i => FreeAlgebra.ι k (Sum.inl i)) = 0 := by
    intro w
    induction w with
    | ih1 i => simp [φ, FreeMagma.braidedBracket]
    | ih2 u w hu hw => simp [FreeMagma.braidedBracket, hu, hw]
  have key : ∀ ⦃u v⦄, D.Rel L u v → φ u = φ v := by
    intro u v h
    simp only [LinkingDatumOfFiniteCartanType.Rel] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨g, g', rfl, rfl⟩ | ⟨g, i, rfl, rfl⟩ | ⟨α, rfl, rfl⟩ |
      ⟨i, j, -, -, rfl, rfl⟩ | ⟨i, j, -, -, rfl, rfl⟩
    · simp [φ]
    · simp [φ]
    · simp [φ]
    · rw [map_pow, hφ, zero_pow (hN _ _), map_zero]
    · rw [hφ, map_zero]
    · simp [φ]
  intro h
  have := congrArg (RingQuot.liftAlgHom k ⟨φ, key⟩) h
  simp at this

end SmallEnveloping

/-- `sl₂` over `𝔽₇ˣ` with `g = u` and `χ = id`. -/
def realizationSl2 (u : (ZMod 7)ˣ) : sl2.CartanRealization (ZMod 7)ˣ (ZMod 7) where
  g := fun _ => u
  χ := fun _ => MonoidHom.id _
  realization := by intro i j; fin_cases i; fin_cases j; simp [sq]

/-- `V = kx`, `x ∈ V_3`, is link-indecomposable, `3` generating `𝔽₇ˣ`.
Catalogue: rt-def-link-indecomposable-yetter-drinfeld-module. -/
theorem isLinkIndecomposable_realizationSl2_u3 :
    (realizationSl2 u3).yetterDrinfeldModule.IsLinkIndecomposable := by
  have h3 : u3 ∈ {g | ∃ v : Fin 1 →₀ ZMod 7, v ≠ 0 ∧
      (realizationSl2 u3).yetterDrinfeldModule.coact v =
      MonoidAlgebra.single g 1 ⊗ₜ[ZMod 7] v} :=
    ⟨Finsupp.single 0 1, by simp, by simp [CartanRealization.yetterDrinfeldModule, realizationSl2]⟩
  have htop : Subgroup.zpowers u3 = ⊤ := Subgroup.eq_top_of_card_eq (H := Subgroup.zpowers u3)
    (by rw [Nat.card_zpowers, orderOf_u3, Nat.card_eq_fintype_card, ZMod.card_units])
  rw [YetterDrinfeldModule.IsLinkIndecomposable, eq_top_iff, ← htop, Subgroup.zpowers_eq_closure]
  exact Subgroup.closure_mono (Set.singleton_subset_iff.mpr h3)

/-- Non-instance: `V = kx`, `x ∈ V_2`, is not link-indecomposable: only `V_2 ≠ 0` and `2` has
order `3` in `𝔽₇ˣ` of order `6`.
Catalogue: rt-def-link-indecomposable-yetter-drinfeld-module. -/
theorem not_isLinkIndecomposable_realizationSl2_u2 :
    ¬(realizationSl2 u2).yetterDrinfeldModule.IsLinkIndecomposable := by
  intro h
  have hsub : {g | ∃ v : Fin 1 →₀ ZMod 7, v ≠ 0 ∧
      (realizationSl2 u2).yetterDrinfeldModule.coact v = MonoidAlgebra.single g 1 ⊗ₜ[ZMod 7] v} ⊆
      {u2} := by
    rintro g ⟨v, hv, hδ⟩
    have hv0 : v 0 ≠ 0 := fun h0 => hv (by ext; simpa using h0)
    have hvs : v = Finsupp.single 0 (v 0) := by ext; simp
    rw [hvs] at hδ
    have := congrArg ((TensorProduct.rid (ZMod 7) (MonoidAlgebra (ZMod 7) (ZMod 7)ˣ)).toLinearMap ∘ₗ
      TensorProduct.map LinearMap.id (Finsupp.lapply 0)) hδ
    have hg : u2 = g := by
      simpa [CartanRealization.yetterDrinfeldModule, realizationSl2,
        MonoidAlgebra.single_left_inj hv0] using this
    exact hg.symm
  have htop : Subgroup.zpowers u2 = ⊤ := by
    rw [Subgroup.zpowers_eq_closure, eq_top_iff, ← h]
    exact Subgroup.closure_mono hsub
  have hc : Nat.card (Subgroup.zpowers u2) = Nat.card (⊤ : Subgroup (ZMod 7)ˣ) := by rw [htop]
  rw [Nat.card_zpowers, orderOf_u2, Subgroup.card_top, Nat.card_eq_fintype_card,
    ZMod.card_units] at hc
  exact absurd hc (by decide)

section LinkIndecomposableDegenerate

variable {k Γ V : Type*} [CommRing k] [Group Γ] [AddCommGroup V] [Module k V]

/-- Degenerate: over a nontrivial group the zero Yetter–Drinfeld module is not
link-indecomposable (no `V_g ≠ 0`, and `⊥ ≠ Γ`).
Catalogue: rt-def-link-indecomposable-yetter-drinfeld-module. -/
theorem not_isLinkIndecomposable_of_subsingleton [Nontrivial Γ] [Subsingleton V]
    (Y : YetterDrinfeldModule k (MonoidAlgebra k Γ) V) : ¬Y.IsLinkIndecomposable := by
  intro h
  have hs : {g | ∃ v : V, v ≠ 0 ∧ Y.coact v = MonoidAlgebra.single g (1 : k) ⊗ₜ[k] v} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨v, hv, _⟩ => hv (Subsingleton.elim v 0)
  rw [YetterDrinfeldModule.IsLinkIndecomposable, hs, Subgroup.closure_empty] at h
  exact bot_ne_top h

/-- Degenerate: over the trivial group every Yetter–Drinfeld module, `0` included, is
link-indecomposable.
Catalogue: rt-def-link-indecomposable-yetter-drinfeld-module. -/
theorem isLinkIndecomposable_of_subsingleton_group [Subsingleton Γ]
    (Y : YetterDrinfeldModule k (MonoidAlgebra k Γ) V) : Y.IsLinkIndecomposable :=
  eq_top_iff.mpr fun g _ => Subsingleton.elim (1 : Γ) g ▸ one_mem _

end LinkIndecomposableDegenerate

section Hopf

variable {k : Type*} [Field k]

/-- The line through a group-like element is a simple subcoalgebra. -/
theorem isSimpleSubcoalgebra_span_groupLike {C : Type*} [AddCommGroup C] [Module k C]
    [Coalgebra k C] {g : C} (hg : IsGroupLikeElem k g) :
    (Submodule.span k {g}).IsSimpleSubcoalgebra := by
  have hsub : (Submodule.span k {g}).IsSubcoalgebra := by
    intro x hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [map_smul, hg.comul_eq_tmul_self]
    exact Submodule.smul_mem _ _ (Submodule.apply_mem_map₂ _
      (Submodule.mem_span_singleton_self g) (Submodule.mem_span_singleton_self g))
  refine ⟨hsub, by simpa [Submodule.span_singleton_eq_bot] using hg.ne_zero, fun E hE _ => ?_⟩
  by_cases hbot : E = ⊥
  · exact Or.inl hbot
  · right
    obtain ⟨x, hxE, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (hE hxE)
    have hc : c ≠ 0 := by rintro rfl; simp at hx0
    exact le_antisymm hE ((Submodule.span_singleton_le_iff_mem _ _).mpr
      ((Submodule.smul_mem_iff E hc).mp hxE))

/-- The trivial Hopf algebra `k` is pointed. -/
theorem isPointed_self : HopfAlgebra.IsPointed k k := by
  have h1 : Submodule.span k {(1 : k)} ≤ Coalgebra.coradical k k := by
    unfold Coalgebra.coradical
    exact le_iSup₂ (f := fun (D : Submodule k k) (_ : D.IsSimpleSubcoalgebra) => D) _
      (isSimpleSubcoalgebra_span_groupLike (IsGroupLikeElem.one (R := k)))
  have htop : Submodule.span k {(1 : k)} = ⊤ := by
    refine eq_top_iff.mpr fun x _ => ?_
    have := Submodule.smul_mem _ x (Submodule.mem_span_singleton_self (1 : k))
    rwa [smul_eq_mul, mul_one] at this
  have hG : {g : k | IsGroupLikeElem k g} = {1} := by ext g; simp
  unfold HopfAlgebra.IsPointed Coalgebra.IsPointed
  rw [hG, htop]
  exact eq_top_iff.mpr (htop ▸ h1)

/-- Degenerate: the trivial Hopf algebra `k` (one group-like, no arrow) is link-indecomposable.
Catalogue: rt-def-link-indecomposable-hopf-algebra. -/
theorem isLinkIndecomposable_self : HopfAlgebra.IsLinkIndecomposable k k := by
  refine ⟨isPointed_self, ?_⟩
  have : Subsingleton (Coalgebra.SkewPrimitiveQuiver k k) := ⟨fun x y => GroupLike.ext
    ((isGroupLikeElem_self.mp (x : GroupLike k k).isGroupLikeElem_val).trans
      (isGroupLikeElem_self.mp (y : GroupLike k k).isGroupLikeElem_val).symm)⟩
  show Subsingleton (Quotient (Quiver.zigzagSetoid _))
  infer_instance

/-- Non-instance: the group algebra `k[G]` of a nontrivial group is pointed but not
link-indecomposable: `P_{g,h}(k[G]) = k(g − h)`, so its quiver has no arrows.
Catalogue: rt-def-link-indecomposable-hopf-algebra. -/
theorem not_isLinkIndecomposable_monoidAlgebra {G : Type*} [Group G] {g : G} (hg : g ≠ 1) :
    ¬HopfAlgebra.IsLinkIndecomposable k (MonoidAlgebra k G) := by
  let c : G → MonoidAlgebra k G →ₗ[k] k := fun a =>
    { toFun := fun x => x.coeff a, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let Φ : G → MonoidAlgebra k G ⊗[k] MonoidAlgebra k G →ₗ[k] MonoidAlgebra k G := fun a =>
    (TensorProduct.lid k _).toLinearMap ∘ₗ TensorProduct.map (c a) LinearMap.id
  have hc : ∀ a x, c a x = x.coeff a := fun _ _ => rfl
  have hΦt : ∀ a (u v : MonoidAlgebra k G), Φ a (u ⊗ₜ v) = u.coeff a • v := by
    intro a u v; simp [Φ, hc]
  have hΦ : ∀ a (y : MonoidAlgebra k G),
      Φ a (Coalgebra.comul y) = y.coeff a • MonoidAlgebra.single a 1 := by
    intro a y
    have : Φ a ∘ₗ Coalgebra.comul = (c a).smulRight (MonoidAlgebra.single a (1 : k)) := by
      ext b
      by_cases hb : b = a
      · subst hb; simp [hΦt, hc, MonoidAlgebra.coeff_single]
      · simp [hΦt, hc, MonoidAlgebra.coeff_single, hb]
    exact LinearMap.congr_fun this y
  have hP : ∀ x y : GroupLike k (MonoidAlgebra k G),
      Coalgebra.skewPrimitive k x y ≤ Submodule.span k {x.val - y.val} := by
    intro x y z hz
    have hz' : Coalgebra.comul (R := k) z = (x : MonoidAlgebra k G) ⊗ₜ[k] z + z ⊗ₜ[k] y.val := hz
    obtain ⟨a, ha⟩ :=
      MonoidAlgebra.isGroupLikeElem_iff_mem_range_single_one.mp x.isGroupLikeElem_val
    simp only at ha
    have h := congrArg (Φ a) hz'
    have h1 : (MonoidAlgebra.single a (1 : k)).coeff a = 1 := by simp
    rw [hΦ, map_add, hΦt, hΦt, ← ha, h1, one_smul] at h
    refine Submodule.mem_span_singleton.mpr ⟨z.coeff a, ?_⟩
    rw [← ha, smul_sub, h, add_sub_cancel_right]
  have hno : ∀ x y : Coalgebra.SkewPrimitiveQuiver k (MonoidAlgebra k G), IsEmpty (x ⟶ y) :=
    fun x y => ⟨fun ⟨hlt⟩ => (hlt.trans_le (hP y x)).false⟩
  have hpath : ∀ {x y : Coalgebra.SkewPrimitiveQuiver k (MonoidAlgebra k G)}
      (_ : @Quiver.Path
        (Quiver.Symmetrify (Coalgebra.SkewPrimitiveQuiver k (MonoidAlgebra k G))) _ x y),
      x = y := by
    intro x y p
    induction p with
    | nil => rfl
    | cons _ e _ => rcases e with e | e <;> exact (hno _ _).elim e
  rintro ⟨-, hs⟩
  let v : G → Coalgebra.SkewPrimitiveQuiver k (MonoidAlgebra k G) := fun γ =>
    (⟨MonoidAlgebra.single γ 1, MonoidAlgebra.isGroupLikeElem_single_one γ⟩ :
      GroupLike k (MonoidAlgebra k G))
  obtain ⟨p⟩ := (Quiver.WeaklyConnectedComponent.eq (v 1) (v g)).mp (@Subsingleton.elim _ hs _ _)
  have := congrArg GroupLike.val (hpath p)
  exact hg ((MonoidAlgebra.single_left_inj one_ne_zero).mp this).symm

/-- Characterisation (one direction): a pointed Hopf algebra in which every group-like `g` is
joined to `1` by an arrow `g → 1` or `1 → g` of its quiver is link-indecomposable.
Catalogue: rt-def-link-indecomposable-hopf-algebra. -/
theorem isLinkIndecomposable_of_arrow {A : Type*} [Ring A] [HopfAlgebra k A]
    (hp : HopfAlgebra.IsPointed k A)
    (h : ∀ g : Coalgebra.SkewPrimitiveQuiver k A,
      let o : Coalgebra.SkewPrimitiveQuiver k A := (1 : GroupLike k A)
      Nonempty (g ⟶ o) ∨ Nonempty (o ⟶ g)) :
    HopfAlgebra.IsLinkIndecomposable k A := by
  let o : Coalgebra.SkewPrimitiveQuiver k A := (1 : GroupLike k A)
  have hc : ∀ g, Quiver.WeaklyConnectedComponent.mk g = Quiver.WeaklyConnectedComponent.mk o := by
    intro g
    refine (Quiver.WeaklyConnectedComponent.eq g o).mpr ?_
    rcases h g with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
    · exact ⟨Quiver.Hom.toPath (V := Quiver.Symmetrify _) (Sum.inl e)⟩
    · exact ⟨Quiver.Hom.toPath (V := Quiver.Symmetrify _) (Sum.inr e)⟩
  refine ⟨hp, ⟨fun x y => ?_⟩⟩
  induction x using Quotient.inductionOn
  induction y using Quotient.inductionOn
  exact (hc _).trans (hc _).symm

end Hopf

end PointedLiftingSanity
