import Canon.RepresentationTheory.FiniteReductive.SylowTorus
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.SpecificGroups.Alternating

noncomputable section

attribute [local instance] arrowAction

namespace SylowTorusSanity

open HopfAlgebra

/-- `q ≡ 1 (mod 4)` gives `d_2(q) = 1`. -/
theorem orderModEll_two_of_mod_four_eq_one (q : ℕ) (hq : q % 4 = 1) :
    Nat.orderModEll 2 q = 1 := by
  rw [Nat.orderModEll, if_pos rfl, ← ZMod.natCast_mod, hq, Nat.cast_one, orderOf_one]

/-- `q ≡ 3 (mod 4)` gives `d_2(q) = 2`. -/
theorem orderModEll_two_of_mod_four_eq_three (q : ℕ) (hq : q % 4 = 3) :
    Nat.orderModEll 2 q = 2 := by
  rw [Nat.orderModEll, if_pos rfl, ← ZMod.natCast_mod, hq]
  exact orderOf_eq_prime (by decide) (by decide)

section Torus

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]
  {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- A closed torus embeds on points: `S(k) → G(k)` is injective. -/
theorem closedTorus_pointsComap_injective (S : ClosedTorus k H Λ) :
    Function.Injective (pointsComap S.incl k) := by
  intro a b h
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  obtain ⟨y, rfl⟩ := S.surjective x
  exact congrArg (fun u : Points k H k => (u : WithConv (H →ₐ[k] k)).ofConv y) h

/-- `S(k)` is commutative. -/
theorem closedTorus_points_comm (S : ClosedTorus k H Λ) {a b : Points k H k}
    (ha : a ∈ S.points) (hb : b ∈ S.points) : a * b = b * a := by
  obtain ⟨a', rfl⟩ := ha
  obtain ⟨b', rfl⟩ := hb
  rw [← map_mul, ← map_mul, mul_comm a' b']

/-- A torus `Spec k[Λ]` is a closed torus of itself, with `S(k) = G(k)`. -/
theorem closedTorus_self_points_eq_top :
    (⟨BialgHom.id k (AddMonoidAlgebra k Λ), fun x => ⟨x, rfl⟩⟩ :
      ClosedTorus k (AddMonoidAlgebra k Λ) Λ).points = ⊤ :=
  eq_top_iff.mpr fun g _ => ⟨g, Units.ext (WithConv.ofConv_injective (AlgHom.ext fun _ => rfl))⟩

omit [CommRing H] [HopfAlgebra k H] in
theorem exists_algebraMap_eq (y : AddMonoidAlgebra k PUnit.{1}) :
    ∃ c, algebraMap k (AddMonoidAlgebra k PUnit.{1}) c = y := by
  induction y using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, map_zero _⟩
  | add f g hf hg =>
    obtain ⟨a, rfl⟩ := hf
    obtain ⟨b, rfl⟩ := hg
    exact ⟨a + b, map_add _ _ _⟩
  | single u c => rcases u; exact ⟨c, by simp⟩

omit [CommRing H] [HopfAlgebra k H] in
theorem subsingleton_points_punit :
    Subsingleton (Points k (AddMonoidAlgebra k PUnit.{1}) k) :=
  ⟨fun y₁ y₂ => Units.ext (WithConv.ext (AlgHom.ext fun z => by
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq z
    rw [AlgHom.commutes, AlgHom.commutes]))⟩

variable (k H) in
/-- The trivial torus `1 ≤ G` (`Λ = 0`), comorphism `k[G] → k → k[0]` (counit, then unit). -/
def trivialTorus : ClosedTorus k H PUnit.{1} where
  incl := (Bialgebra.unitBialgHom k (AddMonoidAlgebra k PUnit)).comp (Bialgebra.counitBialgHom k H)
  surjective := by
    intro y
    obtain ⟨c, rfl⟩ := exists_algebraMap_eq y
    exact ⟨algebraMap k H c, by simp [Bialgebra.unitBialgHom]⟩

/-- Degenerate case `a = 0`: the trivial torus has `S(k) = 1`. -/
theorem trivialTorus_points : (trivialTorus k H).points = ⊥ := by
  have := subsingleton_points_punit (k := k)
  rw [eq_bot_iff]
  rintro _ ⟨y, rfl⟩
  rw [Subsingleton.elim y 1, map_one]
  exact Subgroup.one_mem _

/-- Every closed torus contains the trivial one: `ker ι_{S'}` lies in the augmentation ideal. -/
theorem ker_le_ker_trivialTorus {Λ' : Type*} [AddCommGroup Λ'] [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] (S' : ClosedTorus k H Λ') :
    RingHom.ker S'.incl ≤ RingHom.ker (trivialTorus k H).incl := by
  intro x hx
  rw [RingHom.mem_ker] at hx ⊢
  have hc : Coalgebra.counit (S'.incl x) = Coalgebra.counit (R := k) x :=
    CoalgHomClass.counit_comp_apply S'.incl x
  rw [hx, map_zero] at hc
  simp [trivialTorus, Bialgebra.unitBialgHom, ← hc]

variable [IsAlgClosed k] {ι X Y : Type*} [Finite ι] [AddCommGroup X] [AddCommGroup Y]
  [Module.Finite ℤ X] [Module.Finite ℤ Y] (G : ReductiveGroupWithFrobenius k H ι X Y)

/-- A `1`-torus has `|S^F| = (q - 1)^a`. -/
theorem isDTorus_one_card (S : ClosedTorus k H Λ) (hS : S.IsDTorus G 1) :
    ∃ FS : AddMonoidAlgebra k Λ →ₐc[k] AddMonoidAlgebra k Λ,
      (S.incl : H →ₐ[k] AddMonoidAlgebra k Λ).comp (G.frobenius : H →ₐ[k] H) =
        (FS : AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ).comp S.incl ∧
      ∃ a : ℕ, (Nat.card (fixedPointSubgroup FS) : ℤ) = ((G.q : ℤ) - 1) ^ a := by
  obtain ⟨FS, hc, a, -, δ, -, h⟩ := hS
  refine ⟨FS, hc, a, ?_⟩
  have := h 1 le_rfl (Nat.coprime_one_left _)
  rwa [pow_one, pow_one, Polynomial.eval_pow, Polynomial.cyclotomic_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] at this

/-- A `2`-torus has `|S^F| = (q + 1)^a`. -/
theorem isDTorus_two_card (S : ClosedTorus k H Λ) (hS : S.IsDTorus G 2) :
    ∃ FS : AddMonoidAlgebra k Λ →ₐc[k] AddMonoidAlgebra k Λ,
      (S.incl : H →ₐ[k] AddMonoidAlgebra k Λ).comp (G.frobenius : H →ₐ[k] H) =
        (FS : AddMonoidAlgebra k Λ →ₐ[k] AddMonoidAlgebra k Λ).comp S.incl ∧
      ∃ a : ℕ, (Nat.card (fixedPointSubgroup FS) : ℤ) = ((G.q : ℤ) + 1) ^ a := by
  obtain ⟨FS, hc, a, -, δ, -, h⟩ := hS
  refine ⟨FS, hc, a, ?_⟩
  have := h 1 le_rfl (Nat.coprime_one_left _)
  rwa [pow_one, pow_one, Polynomial.eval_pow, Polynomial.cyclotomic_two, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one] at this

/-- A Sylow `d`-torus is a `d`-torus. -/
theorem isSylowDTorus_isDTorus (S : ClosedTorus k H Λ) {d : ℕ} (hS : S.IsSylowDTorus G d) :
    S.IsDTorus G d := hS.1

/-- Maximality: a `d`-torus containing a Sylow `d`-torus `S` equals `S`. -/
theorem isSylowDTorus_ker_eq (S : ClosedTorus k H Λ) {d : ℕ} (hS : S.IsSylowDTorus G d)
    {Λ' : Type} [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
    (S' : ClosedTorus k H Λ') (hS' : S'.IsDTorus G d)
    (hle : RingHom.ker S'.incl ≤ RingHom.ker S.incl) :
    RingHom.ker S.incl = RingHom.ker S'.incl := hS.2 Λ' S' hS' hle

/-- Sylow-ness depends only on the closed subgroup (the kernel), not on the lattice: a `d`-torus
with the same kernel as a Sylow `d`-torus is Sylow. -/
theorem isSylowDTorus_of_ker_eq {Λ' : Type*} [AddCommGroup Λ'] [Module.Free ℤ Λ']
    [Module.Finite ℤ Λ'] {d : ℕ} {S : ClosedTorus k H Λ} {S' : ClosedTorus k H Λ'}
    (hS : S.IsSylowDTorus G d) (hS' : S'.IsDTorus G d)
    (h : RingHom.ker S.incl = RingHom.ker S'.incl) : S'.IsSylowDTorus G d :=
  ⟨hS', fun Λ'' _ _ _ S'' hS'' hle => h ▸ (hS.2 Λ'' S'' hS'' (h ▸ hle))⟩

/-- Degenerate case `a = 0`: the trivial torus is a `d`-torus for every `d` (`Φ_d^0 = 1`). -/
theorem trivialTorus_isDTorus (d : ℕ) : (trivialTorus k H).IsDTorus G d := by
  refine ⟨BialgHom.id k _, ?_, 0, ?_⟩
  · ext x
    simp [trivialTorus, Bialgebra.unitBialgHom, CoalgHomClass.counit_comp_apply]
  · have := subsingleton_points_punit (k := k)
    refine ⟨by simp, 1, le_rfl, fun m _ _ => ?_⟩
    rw [pow_zero, Polynomial.eval_one, Nat.card_eq_one_iff_unique.2 ⟨inferInstance, inferInstance⟩,
      Nat.cast_one]

/-- The trivial torus is a Sylow `d`-torus iff every `d`-torus has the augmentation kernel. -/
theorem trivialTorus_isSylowDTorus_iff (d : ℕ) :
    (trivialTorus k H).IsSylowDTorus G d ↔
      ∀ (Λ' : Type) [AddCommGroup Λ'] [Module.Free ℤ Λ'] [Module.Finite ℤ Λ']
        (S' : ClosedTorus k H Λ'), S'.IsDTorus G d →
          RingHom.ker S'.incl = RingHom.ker (trivialTorus k H).incl := by
  constructor
  · intro h Λ' _ _ _ S' hS'
    exact (h.2 Λ' S' hS' (ker_le_ker_trivialTorus S')).symm
  · exact fun h => ⟨trivialTorus_isDTorus G d, fun Λ' _ _ _ S' hS' _ => (h Λ' S' hS').symm⟩

/-- `S(k)^F ≤ N_{G^F}(S)`. -/
theorem points_inf_fixed_le_normalizerN (S : ClosedTorus k H Λ) :
    S.points ⊓ fixedPointSubgroup G.frobenius ≤ S.normalizerN G :=
  fun _ hg => Subgroup.mem_inf.mpr ⟨hg.2, Subgroup.le_normalizer hg.1⟩

/-- Degenerate case `S = 1` (condition `A(∞)`): `N_{G^F}(1) = G^F`. -/
theorem normalizerN_trivialTorus :
    (trivialTorus k H).normalizerN G = fixedPointSubgroup G.frobenius := by
  rw [ClosedTorus.normalizerN, trivialTorus_points, Subgroup.normalizer_eq_top, inf_top_eq]

section Embedding

variable {H' : Type*} [CommRing H'] [HopfAlgebra k H'] {ι' X' Y' : Type*} [Finite ι']
  [AddCommGroup X'] [AddCommGroup Y'] [Module.Finite ℤ X'] [Module.Finite ℤ Y']
  (R : RegularEmbedding k H H' ι X Y ι' X' Y') {E : Type*} [Group E]
  (φ : E →* MulAut (Points k H' k))

/-- `G(k) → G̃(k)` maps `G^F` into `G̃^F̃` (`F̃` extends `F`). -/
theorem pointsComap_mem_fixedPointSubgroup {g : Points k H k}
    (hg : g ∈ fixedPointSubgroup R.source.frobenius) :
    pointsComap R.comorphism k g ∈ fixedPointSubgroup R.target.frobenius := by
  have hg' : pointsEnd R.source.frobenius k g = g := hg
  change pointsEnd R.target.frobenius k (pointsComap R.comorphism k g) =
    pointsComap R.comorphism k g
  conv_rhs => rw [← hg']
  refine Units.ext (WithConv.ofConv_injective (AlgHom.ext fun x => ?_))
  exact congrArg (fun y => (g : WithConv (H →ₐ[k] k)).ofConv y)
    (AlgHom.congr_fun R.frobenius_comp x)

/-- The trivial torus: `S̃(k) = 1`. -/
theorem pointsTilde_trivialTorus : (trivialTorus k H).pointsTilde R = ⊥ := by
  rw [ClosedTorus.pointsTilde, trivialTorus_points, Subgroup.map_bot]

/-- `S(k) ≅ S̃(k)`: `G(k) → G̃(k)` is injective (`G ↪ G̃` is a closed embedding), so `S̃(k)` has
the order of `S(k)`. -/
theorem card_pointsTilde (S : ClosedTorus k H Λ) :
    Nat.card (S.pointsTilde R) = Nat.card S.points :=
  Subgroup.card_map_of_injective fun f g h => Units.ext <| WithConv.ofConv_injective <|
    AlgHom.ext fun y => by
      obtain ⟨y', rfl⟩ := R.surjective y
      exact congrArg (fun u : Points k H' k => u.val.ofConv y') h

/-- `N ↪ Ñ`: the image of `N_{G^F}(S)` in `G̃(k) ⋊ E` lies in `N_{G̃^F}(S)`. -/
theorem map_normalizerN_le_normalizerNt (S : ClosedTorus k H Λ) :
    (S.normalizerN R.source).map (SemidirectProduct.inl.comp (pointsComap R.comorphism k)) ≤
      S.normalizerNt R φ := by
  rw [← Subgroup.map_map]
  refine Subgroup.map_mono ?_
  rintro _ ⟨g, hg, rfl⟩
  exact ⟨pointsComap_mem_fixedPointSubgroup R hg.1, Subgroup.le_normalizer_map _ ⟨g, hg.2, rfl⟩⟩

/-- The trivial torus: `Ñ = N_{G̃^F}(1) = G̃^F`. -/
theorem normalizerNt_trivialTorus :
    (trivialTorus k H).normalizerNt R φ =
      (fixedPointSubgroup R.target.frobenius).map SemidirectProduct.inl := by
  rw [ClosedTorus.normalizerNt, ClosedTorus.pointsTilde, trivialTorus_points, Subgroup.map_bot,
    Subgroup.normalizer_eq_top, inf_top_eq]

/-- `C ≤ Ñ`: `C_{G̃^F}(S) ≤ N_{G̃^F}(S)`. -/
theorem centralizerC_le_normalizerNt (S : ClosedTorus k H Λ) :
    S.centralizerC R φ ≤ S.normalizerNt R φ :=
  Subgroup.map_mono (inf_le_inf_left _ (Subgroup.centralizer_le_normalizer _))

/-- `S̃(k)^F̃ ≤ C_{G̃^F}(S)`: the torus centralises itself (`S(k)` is commutative). -/
theorem map_pointsTilde_inf_fixed_le_centralizerC (S : ClosedTorus k H Λ) :
    ((S.pointsTilde R ⊓ fixedPointSubgroup R.target.frobenius).map
      (SemidirectProduct.inl (φ := φ))) ≤ S.centralizerC R φ := by
  rintro _ ⟨x, ⟨⟨a, ha, rfl⟩, hxF⟩, rfl⟩
  refine ⟨_, ⟨hxF, Subgroup.mem_centralizer_iff.mpr ?_⟩, rfl⟩
  rintro _ ⟨b, hb, rfl⟩
  rw [← map_mul, ← map_mul, closedTorus_points_comm S hb ha]

/-- The trivial torus: `C = C_{G̃^F}(1) = G̃^F`. -/
theorem centralizerC_trivialTorus :
    (trivialTorus k H).centralizerC R φ =
      (fixedPointSubgroup R.target.frobenius).map SemidirectProduct.inl := by
  rw [ClosedTorus.centralizerC, ClosedTorus.pointsTilde, trivialTorus_points, Subgroup.map_bot,
    Subgroup.coe_bot, Subgroup.centralizer_eq_top_iff_subset.mpr, inf_top_eq]
  rintro _ rfl
  exact Subgroup.one_mem _

/-- `N ↪ N̂`: the image of `N_{G^F}(S)` in `G̃(k) ⋊ E` lies in `N_{G^F E}(S)`. -/
theorem map_normalizerN_le_normalizerNh (S : ClosedTorus k H Λ) :
    (S.normalizerN R.source).map (SemidirectProduct.inl.comp (pointsComap R.comorphism k)) ≤
      S.normalizerNh R φ := by
  rw [ClosedTorus.normalizerNh]
  refine le_inf (le_sup_of_le_left (Subgroup.map_mono inf_le_left)) ?_
  rw [ClosedTorus.pointsTilde, Subgroup.map_map]
  exact (Subgroup.map_mono inf_le_right).trans (Subgroup.le_normalizer_map _)

/-- The trivial torus: `N̂ = N_{G^F E}(1) = G^F E`. -/
theorem normalizerNh_trivialTorus :
    (trivialTorus k H).normalizerNh R φ =
      (fixedPointSubgroup R.source.frobenius).map
        (SemidirectProduct.inl.comp (pointsComap R.comorphism k)) ⊔
        (SemidirectProduct.inr (φ := φ)).range := by
  rw [ClosedTorus.normalizerNh, ClosedTorus.pointsTilde, trivialTorus_points, Subgroup.map_bot,
    Subgroup.map_bot, Subgroup.normalizer_eq_top, inf_top_eq]

end Embedding

end Torus

/-- The diagonal torus `t ↦ (t, t)`, `𝔾_m ↪ 𝔾_m × 𝔾_m` over `ℂ`, a rank-one closed
subtorus of the split rank-two torus `Spec ℂ[ℤ²]`; comorphism `ℂ[ℤ²] → ℂ[ℤ]`,
`e^{(a, b)} ↦ e^{a + b}`, surjective as `(a, b) ↦ a + b` is. -/
def diagonalClosedTorus :
    ClosedTorus ℂ (AddMonoidAlgebra ℂ (ℤ × ℤ)) ℤ where
  incl := AddMonoidAlgebra.mapDomainBialgHom ℂ ((AddMonoidHom.id ℤ).coprod (AddMonoidHom.id ℤ))
  surjective := by
    intro x
    refine ⟨AddMonoidAlgebra.mapDomainBialgHom ℂ (AddMonoidHom.inl ℤ ℤ) x, ?_⟩
    rw [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom, AddMonoidHom.coprod_comp_inl,
      AddMonoidAlgebra.mapDomainBialgHom_id]
    rfl

/-- The diagonal torus is a proper subtorus: its comorphism kills `e^{(1, 0)} - e^{(0, 1)}`. -/
theorem diagonalClosedTorus_incl_single_sub_single :
    diagonalClosedTorus.incl (AddMonoidAlgebra.single ((1 : ℤ), (0 : ℤ)) 1 -
      AddMonoidAlgebra.single ((0 : ℤ), (1 : ℤ)) 1) = 0 := by
  simp [diagonalClosedTorus]

section QuasiIsolated

variable {k : Type*} [Field k] {H : Type*} [CommRing H] [HopfAlgebra k H]

/-- Central elements are quasi-isolated. -/
theorem isQuasiIsolated_of_mem_center {s : Points k H k} (hs : s ∈ Subgroup.center _) :
    IsQuasiIsolated s := by
  intro Λ _ _ _ S h
  refine eq_top_iff.mpr (le_trans (fun g _ => ?_) h)
  refine Subgroup.mem_centralizer_iff.mpr fun x hx => ?_
  rw [Set.mem_singleton_iff.mp hx]
  exact (Subgroup.mem_center_iff.mp hs g).symm

/-- The identity is quasi-isolated. -/
theorem isQuasiIsolated_one : IsQuasiIsolated (1 : Points k H k) :=
  isQuasiIsolated_of_mem_center (Subgroup.one_mem _)

end QuasiIsolated

section Characters

variable {X : Type*} [Group X]

omit [Group X] in
theorem conj_smul_apply [Group X] (g x : X) (χ : X → ℂ) :
    (ConjAct.toConjAct g • χ) x = χ (g⁻¹ * x * g) := by
  change χ ((ConjAct.toConjAct g)⁻¹ • x) = _
  rw [ConjAct.smul_def, ConjAct.ofConjAct_inv, ConjAct.ofConjAct_toConjAct, inv_inv]

/-- Characters in `Irr(N)` are `N`-class functions on `X`. -/
theorem irrChars_conj {N : Subgroup X} {χ : X → ℂ} (hχ : χ ∈ N.irrChars) {n : X} (hn : n ∈ N)
    (x : X) : χ (n * x * n⁻¹) = χ x := by
  obtain ⟨h0, V, _, _, _, ρ, -, hρ⟩ := hχ
  by_cases hx : x ∈ N
  · have := ρ.char_conj ⟨x, hx⟩ ⟨n, hn⟩
    rw [hρ, hρ] at this
    exact this
  · rw [h0 x hx, h0 _ fun h => hx ?_]
    simpa [mul_assoc] using N.mul_mem (N.mul_mem (N.inv_mem hn) h) hn

/-- The degree `χ(1)` of `χ ∈ Irr(N)` is nonzero. -/
theorem irrChars_apply_one_ne_zero {N : Subgroup X} {χ : X → ℂ} (hχ : χ ∈ N.irrChars) :
    χ 1 ≠ 0 := by
  obtain ⟨-, V, _, _, _, ρ, hirr, hρ⟩ := hχ
  have h1 : χ 1 = Module.finrank ℂ V := by
    rw [← Representation.char_one ρ]
    exact (hρ 1).symm
  rw [h1, Nat.cast_ne_zero]
  intro h0
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  exact bot_ne_top (Subrepresentation.toSubmodule_injective (ρ := ρ)
    (Subsingleton.elim (α := Submodule ℂ V) ⊥ ⊤))

/-- `K_χ ≤ K`. -/
theorem charStabilizer_le (K : Subgroup X) (χ : X → ℂ) : K.charStabilizer χ ≤ K := inf_le_left

/-- For `χ ∈ Irr(N)`, `N ≤ K`: `N ≤ K_χ`. -/
theorem le_charStabilizer {N K : Subgroup X} (hNK : N ≤ K) {χ : X → ℂ} (hχ : χ ∈ N.irrChars) :
    N ≤ K.charStabilizer χ := by
  intro n hn
  refine Subgroup.mem_inf.mpr ⟨hNK hn, ?_⟩
  rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
  funext x
  change (ConjAct.toConjAct n • χ) x = χ x
  rw [conj_smul_apply]
  simpa using irrChars_conj hχ (N.inv_mem hn) x

/-- The inertia group of `χ ∈ Irr(N)` in `N` is `N`. -/
theorem charStabilizer_eq_self {N : Subgroup X} {χ : X → ℂ} (hχ : χ ∈ N.irrChars) :
    N.charStabilizer χ = N :=
  le_antisymm (charStabilizer_le N χ) (le_charStabilizer le_rfl hχ)

theorem conj_eq_of_mem {N : Subgroup X} {χ : X → ℂ} (hχ : χ ∈ N.irrChars) {g : X}
    (hg : g ∈ N) : ConjAct.toConjAct g • χ = χ := by
  have := (Subgroup.mem_inf.mp (le_charStabilizer le_rfl hχ hg)).2
  rwa [Subgroup.mem_comap, MulAction.mem_stabilizer_iff] at this

/-- Degenerate case: condition `A` holds for `N ⊴ N, N`. -/
theorem isConditionA_self (N : Subgroup X) : N.IsConditionA N N := by
  refine ⟨N.irrChars, subset_rfl, fun χ hχ => ⟨1, N.one_mem, ?_⟩,
    fun χ hχ g hg _ => conj_eq_of_mem hχ hg, fun g hg χ hχ => ?_,
    fun χ hχ => ⟨χ, ?_, fun _ _ => rfl⟩⟩
  · rwa [map_one, one_smul]
  · rwa [conj_eq_of_mem hχ hg]
  · rwa [charStabilizer_eq_self hχ]

/-- Condition `A` gives every `χ ∈ Irr(N)` an `Nt`-conjugate extending to its stabiliser in `Nh`. -/
theorem IsConditionA.exists_conj_extends {N Nt Nh : Subgroup X} (hA : N.IsConditionA Nt Nh)
    {χ : X → ℂ} (hχ : χ ∈ N.irrChars) : ∃ g ∈ Nt,
      ∃ ψ ∈ (Nh.charStabilizer (ConjAct.toConjAct g • χ)).irrChars,
        ∀ n ∈ N, ψ n = (ConjAct.toConjAct g • χ) n := by
  obtain ⟨M, -, h1, -, -, h4⟩ := hA
  obtain ⟨g, hg, hgM⟩ := h1 χ hχ
  exact ⟨g, hg, h4 _ hgM⟩

/-- Degenerate case: condition `B` holds for `N = Nt = C` (`Λ = id`). -/
theorem isConditionB_self (G Gt Nh N : Subgroup X) : Subgroup.IsConditionB G Gt N N Nh N := by
  refine ⟨fun K hK χ hχ => ?_, id, fun χ hχ => ⟨?_, fun _ _ => rfl, fun _ _ => rfl,
    fun _ _ _ _ => rfl⟩⟩
  · obtain rfl : K = N := by simpa using hK
    exact ⟨χ, by rwa [charStabilizer_eq_self hχ], fun _ _ => rfl⟩
  · rwa [id, charStabilizer_eq_self hχ]

/-- Condition `B` gives maximal extendibility for `N ◁ Nt`. -/
theorem IsConditionB.extends_of_mem {G Gt N Nt Nh C : Subgroup X}
    (hB : Subgroup.IsConditionB G Gt N Nt Nh C) {χ : X → ℂ} (hχ : χ ∈ N.irrChars) :
    ∃ ψ ∈ (Nt.charStabilizer χ).irrChars, ∀ n ∈ N, ψ n = χ n :=
  hB.1 N (Set.mem_insert _ _) χ hχ

/-- Unfolding of the stabiliser: `g ∈ K_χ` iff `g ∈ K` and `χ(g⁻¹ x g) = χ(x)` for all `x`. -/
theorem mem_charStabilizer_iff {K : Subgroup X} {χ : X → ℂ} {g : X} :
    g ∈ K.charStabilizer χ ↔ g ∈ K ∧ ∀ x, χ (g⁻¹ * x * g) = χ x := by
  rw [Subgroup.charStabilizer, Subgroup.mem_inf, Subgroup.mem_comap, MulAction.mem_stabilizer_iff,
    funext_iff]
  refine and_congr Iff.rfl (forall_congr' fun x => ?_)
  change (ConjAct.toConjAct g • χ) x = χ x ↔ _
  rw [conj_smul_apply]

/-- A character in `Irr(N)` vanishes off `N`. -/
theorem irrChars_eq_zero {N : Subgroup X} {χ : X → ℂ} (hχ : χ ∈ N.irrChars) {x : X}
    (hx : x ∉ N) : χ x = 0 :=
  hχ.1 x hx

/-- `Irr(N)` is nonempty: the trivial character of `N` (extended by `0`) lies in it. -/
theorem indicator_mem_irrChars (N : Subgroup X) : Set.indicator (N : Set X) 1 ∈ N.irrChars := by
  refine ⟨fun x hx => Set.indicator_of_notMem hx _, ℂ, inferInstance, inferInstance,
    inferInstance, Representation.trivial ℂ N ℂ, ?_, fun n => ?_⟩
  · refine { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩, eq_bot_or_eq_top := fun σ => ?_ }
    · exact bot_ne_top (α := Submodule ℂ ℂ) (congrArg Subrepresentation.toSubmodule h)
    · rcases eq_bot_or_eq_top (α := Submodule ℂ ℂ) σ.toSubmodule with h | h
      · exact Or.inl (Subrepresentation.toSubmodule_injective h)
      · exact Or.inr (Subrepresentation.toSubmodule_injective h)
  · rw [Set.indicator_of_mem n.2]
    simp [Representation.character, Representation.trivial]

/-- Degenerate case: the stabiliser form of condition `A(∞)` holds for `N ≤ N, N`. -/
theorem isConditionAStabilizer_self (N : Subgroup X) : N.IsConditionAStabilizer N N := by
  intro χ hχ
  refine ⟨1, N.one_mem, ?_⟩
  rw [map_one, one_smul, sup_idem, charStabilizer_eq_self hχ]
  exact ⟨N.toSubmonoid.coe_mul_self_eq.symm, χ, hχ, fun _ _ => rfl⟩

/-- The trivial character of `1` (extended by `0`) is fixed by every conjugation. -/
theorem conj_indicator_bot (g : X) :
    ConjAct.toConjAct g • Set.indicator ((⊥ : Subgroup X) : Set X) (1 : X → ℂ) =
      Set.indicator ((⊥ : Subgroup X) : Set X) 1 := by
  funext x
  rw [conj_smul_apply]
  have hx : g⁻¹ * x * g ∈ (⊥ : Subgroup X) ↔ x ∈ (⊥ : Subgroup X) := by
    rw [Subgroup.mem_bot, Subgroup.mem_bot]
    constructor
    · intro h
      simpa [mul_assoc] using congrArg (fun y => g * y * g⁻¹) h
    · rintro rfl
      simp
  by_cases h : x ∈ (⊥ : Subgroup X)
  · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr h),
      Set.indicator_of_mem (SetLike.mem_coe.mpr (hx.mpr h))]
    rfl
  · rw [Set.indicator_of_notMem (fun h' => h (SetLike.mem_coe.mp h')),
      Set.indicator_of_notMem (fun h' => h (hx.mp (SetLike.mem_coe.mp h')))]

end Characters

section S3

open Equiv

/-- The point stabiliser of `2` in `S₃`: `{1, (0 1)}`, not normal. -/
abbrev N₂ : Subgroup (Perm (Fin 3)) := MulAction.stabilizer (Perm (Fin 3)) (2 : Fin 3)

/-- The point stabiliser of `0` in `S₃`: `{1, (1 2)}`. -/
abbrev N₀ : Subgroup (Perm (Fin 3)) := MulAction.stabilizer (Perm (Fin 3)) (0 : Fin 3)

theorem mem_N₂ (σ : Perm (Fin 3)) : σ ∈ N₂ ↔ σ 2 = 2 := by
  rw [MulAction.mem_stabilizer_iff, Perm.smul_def]

theorem mem_N₀ (σ : Perm (Fin 3)) : σ ∈ N₀ ↔ σ 0 = 0 := by
  rw [MulAction.mem_stabilizer_iff, Perm.smul_def]

/-- Non-instance: with `Ñ = 1`, condition `A` forces `Irr(N)` to be `N̂`-stable; it fails for
`N̂ = S₃` not normalising `N = Stab(2)`. -/
theorem not_isConditionA_stabilizer : ¬ N₂.IsConditionA ⊥ ⊤ := by
  rintro ⟨M, hMsub, hcover, -, hstab, -⟩
  have h1 : Set.indicator (N₂ : Set (Perm (Fin 3))) 1 ∈ M := by
    obtain ⟨g, hg, hgM⟩ := hcover _ (indicator_mem_irrChars N₂)
    rw [Subgroup.mem_bot] at hg
    subst hg
    simpa using hgM
  have h2 := hMsub (hstab (swap 1 2) (Subgroup.mem_top _) _ h1)
  have h3 := irrChars_eq_zero h2 (x := swap 0 2) (by rw [mem_N₂]; decide)
  rw [conj_smul_apply, Set.indicator_of_mem] at h3
  · exact one_ne_zero h3
  · rw [SetLike.mem_coe, mem_N₂]
    decide

/-- Non-instance: for `N = C = S₃` and `Ñ = 1`, part (a) asks `1_{S₃} ∈ Irr(S₃)` to extend to
`Ñ_θ = 1`; impossible, as a character of the trivial group vanishes at a transposition. -/
theorem not_isConditionB_bot :
    ¬ (⊤ : Subgroup (Perm (Fin 3))).IsConditionB ⊤ ⊤ ⊥ ⊤ ⊤ := by
  rintro ⟨hmax, -⟩
  obtain ⟨ψ, hψ, hext⟩ := hmax ⊤ (by simp) _ (indicator_mem_irrChars ⊤)
  have h0 := irrChars_eq_zero hψ (x := swap 0 1)
    (fun h => by
      have := charStabilizer_le _ _ h
      rw [Subgroup.mem_bot] at this
      exact absurd this (by decide))
  rw [hext _ (Subgroup.mem_top _),
    Set.indicator_of_mem (SetLike.mem_coe.2 (Subgroup.mem_top _))] at h0
  exact one_ne_zero h0

/-- Non-instance: the stabiliser form of `A(∞)` fails for `N = 1`, `Nt = Stab(2)`,
`Nh = Stab(0)` in `S₃`. Every conjugate of `1_1` is `1_1`, whose stabiliser in `Nt ⊔ Nh`
contains the 3-cycle `(1 2)(0 1)`, not in `Nt Nh = {1, (0 1), (1 2), (0 1)(1 2)}`. -/
theorem not_isConditionAStabilizer_bot :
    ¬ (⊥ : Subgroup (Perm (Fin 3))).IsConditionAStabilizer N₂ N₀ := by
  intro h
  obtain ⟨g, -, hprod, -⟩ := h _ (indicator_mem_irrChars ⊥)
  rw [conj_indicator_bot] at hprod
  have hmem : swap (1 : Fin 3) 2 * swap 0 1 ∈
      ((N₂ ⊔ N₀).charStabilizer (Set.indicator ((⊥ : Subgroup (Perm (Fin 3))) : Set _) 1) :
        Set (Perm (Fin 3))) := by
    refine Subgroup.mem_inf.mpr ⟨Subgroup.mul_mem _
      (Subgroup.mem_sup_right ((mem_N₀ _).mpr (by decide)))
      (Subgroup.mem_sup_left ((mem_N₂ _).mpr (by decide))), ?_⟩
    rw [Subgroup.mem_comap, MulAction.mem_stabilizer_iff]
    exact conj_indicator_bot _
  rw [hprod] at hmem
  obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hmem
  have ha' := (mem_N₂ a).mp (charStabilizer_le _ _ ha)
  have hb' := (mem_N₀ b).mp (charStabilizer_le _ _ hb)
  clear ha hb
  revert a b
  decide

end S3

section Hypotheses

open ChevalleyGroup

/-- The cyclic group of order `4`, standing for a centre of order `4`. -/
abbrev C4 := Multiplicative (ZMod 4)

theorem card_top_C4 : Nat.card (⊤ : Subgroup C4) = 4 := by
  rw [Subgroup.card_top]
  exact Nat.card_zmod 4

/-- Degenerate case: the untwisted case `ε = 1` satisfies Hypothesis 5.11. -/
theorem centreOrderGeneric_one {G : Type*} [Group G] (Z₁ Z₂ : Subgroup G) :
    CentreOrderGeneric 1 Z₁ Z₂ := Or.inl rfl

/-- `ε = -1`, `{|Z_1|, |Z_2|} = {1, 4} ≠ {4}`: Hypothesis 5.11 holds. -/
theorem centreOrderGeneric_bot_top : CentreOrderGeneric (-1) (⊥ : Subgroup C4) ⊤ :=
  Or.inr fun h => absurd (Subgroup.card_bot.symm.trans h.1) (by decide)

/-- `ε = -1`, `{|Z_1|, |Z_2|} = {4}`: Hypothesis 5.11 fails. -/
theorem not_centreOrderGeneric_top_top : ¬ CentreOrderGeneric (-1) (⊤ : Subgroup C4) ⊤ := by
  rintro (h | h)
  · exact absurd h (by decide)
  · exact h ⟨card_top_C4, card_top_C4⟩

/-- Hypothesis 5.15 is the complement of Hypothesis 5.11. -/
theorem centreOrderExceptional_iff_not {G : Type*} [Group G] (ε : ℤˣ) (Z₁ Z₂ : Subgroup G) :
    CentreOrderExceptional ε Z₁ Z₂ ↔ ¬ CentreOrderGeneric ε Z₁ Z₂ := by
  unfold CentreOrderExceptional CentreOrderGeneric
  rcases Int.units_eq_one_or ε with rfl | rfl
  · have h : (1 : ℤˣ) ≠ -1 := by decide
    simp [h]
  · have h : (-1 : ℤˣ) ≠ 1 := by decide
    simp [h]

/-- `ε = -1`, `{|Z_1|, |Z_2|} = {4}`: Hypothesis 5.15 holds. -/
theorem centreOrderExceptional_top_top : CentreOrderExceptional (-1) (⊤ : Subgroup C4) ⊤ :=
  ⟨rfl, card_top_C4, card_top_C4⟩

/-- Assumption 6.1 needs `d ≥ 3`. -/
theorem not_isDoublyRegularForBlock_two (l : Fin 2 → ℕ) (ε : Fin 2 → ℤˣ) :
    ¬ IsDoublyRegularForBlock l ε 2 := by
  rintro ⟨j, -, h⟩
  exact absurd h.1 (by decide)

/-- Assumption 6.1 needs some `l_j ≥ 4`. -/
theorem not_isDoublyRegularForBlock_three (ε : Fin 2 → ℤˣ) (d : ℕ) :
    ¬ IsDoublyRegularForBlock ![3, 3] ε d := by
  rintro ⟨j, hj, -⟩
  fin_cases j <;> simp at hj

section DoublyRegularD4

open Module.End Complex

theorem dotProductBilin_four (α : Fin 4 → ℤ) (x : Fin 4 → ℂ) :
    dotProductBilin ℂ ℂ (fun i => (α i : ℂ)) x =
      (α 0 : ℂ) * x 0 + (α 1 : ℂ) * x 1 + (α 2 : ℂ) * x 2 + (α 3 : ℂ) * x 3 := by
  simp only [dotProductBilin_apply_apply, dotProduct, Fin.sum_univ_four]

theorem reflection_apply_four (α : Fin 4 → ℤ) (x : Fin 4 → ℂ) (k : Fin 4) :
    reflection α x k = x k -
      2 / ((α 0 : ℂ) ^ 2 + (α 1 : ℂ) ^ 2 + (α 2 : ℂ) ^ 2 + (α 3 : ℂ) ^ 2) *
        ((α 0 : ℂ) * x 0 + (α 1 : ℂ) * x 1 + (α 2 : ℂ) * x 2 + (α 3 : ℂ) * x 3) * (α k : ℂ) := by
  simp only [reflection, Module.preReflection_apply, LinearMap.smul_apply, Pi.sub_apply,
    Pi.smul_apply, smul_eq_mul, dotProductBilin_four]
  ring

/-- The element `w = s_{e_1-e_2} s_{e_3-e_4} s_{e_1-e_3} s_{e_1+e_3}` of `W(D_4) ⊆ W(B_4)`. -/
abbrev weylEltD4 : Module.End ℂ (Fin 4 → ℂ) :=
  reflection (unitVec 4 0 - unitVec 4 1) * reflection (unitVec 4 2 - unitVec 4 3) *
    reflection (unitVec 4 0 - unitVec 4 2) * reflection (unitVec 4 0 + unitVec 4 2)

/-- `w (x_1, x_2, x_3, x_4) = (x_2, -x_1, x_4, -x_3)`. -/
theorem weylEltD4_apply (x : Fin 4 → ℂ) : weylEltD4 x = ![x 1, -x 0, x 3, -x 2] := by
  funext k
  simp only [weylEltD4, Module.End.mul_apply]
  fin_cases k <;> simp [reflection_apply_four, unitVec] <;> ring

/-- The eigenvector `v = (1, i, 2, 2i)` of `w`. -/
abbrev regularVecD4 : Fin 4 → ℂ := ![1, I, 2, 2 * I]

theorem weylEltD4_regularVecD4 : weylEltD4 regularVecD4 = I • regularVecD4 := by
  rw [weylEltD4_apply]
  funext k
  fin_cases k <;> simp [mul_comm, ← mul_assoc]

/-- `v = (1, i, 2, 2i)` lies on no reflecting hyperplane of `B_4`: its coordinates are non-zero
and `v_j ≠ ± v_k` for `j ≠ k`. -/
theorem dotProductBilin_regularVecD4_ne_zero {α : Fin 4 → ℤ} (hα : α ∈ rootsB 4) :
    dotProductBilin ℂ ℂ (fun i => (α i : ℂ)) regularVecD4 ≠ 0 := by
  rw [dotProductBilin_four]
  intro h
  rw [Complex.ext_iff] at h
  rcases hα with ⟨i, j, hi, hj, hij, a, b, ha, hb, rfl⟩ | ⟨i, hi, rfl | rfl⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> interval_cases i <;>
      interval_cases j <;> first | omega | norm_num [unitVec, regularVecD4,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h
  all_goals interval_cases i <;> norm_num [unitVec, regularVecD4, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.vecHead, Matrix.vecTail] at h

theorem weylEltD4_isZetaRegular {Ψ : Set (Fin 4 → ℤ)} (hΨ : Ψ ⊆ rootsB 4) :
    IsZetaRegular (rootForms (K := ℂ) Ψ) I weylEltD4 := by
  refine ⟨regularVecD4, ⟨Module.End.mem_eigenspace_iff.mpr weylEltD4_regularVecD4, ?_⟩,
    fun α => dotProductBilin_regularVecD4_ne_zero (hΨ α.2)⟩
  intro h
  simpa using congrFun h 0

theorem e1_sub_e2_mem_rootsD : unitVec 4 0 - unitVec 4 1 ∈ rootsD 4 :=
  ⟨0, 1, by norm_num, by norm_num, by norm_num, 1, -1, Or.inl rfl, Or.inr rfl, by decide⟩

theorem e3_sub_e4_mem_rootsD : unitVec 4 2 - unitVec 4 3 ∈ rootsD 4 :=
  ⟨2, 3, by norm_num, by norm_num, by norm_num, 1, -1, Or.inl rfl, Or.inr rfl, by decide⟩

theorem e1_sub_e3_mem_rootsD : unitVec 4 0 - unitVec 4 2 ∈ rootsD 4 :=
  ⟨0, 2, by norm_num, by norm_num, by norm_num, 1, -1, Or.inl rfl, Or.inr rfl, by decide⟩

theorem e1_add_e3_mem_rootsD : unitVec 4 0 + unitVec 4 2 ∈ rootsD 4 :=
  ⟨0, 2, by norm_num, by norm_num, by norm_num, 1, 1, Or.inl rfl, Or.inl rfl, by decide⟩

theorem weylEltD4_mem_reflectionMonoid {Ψ : Set (Fin 4 → ℤ)} (hD : rootsD 4 ⊆ Ψ) :
    weylEltD4 ∈ reflectionMonoid Ψ := by
  have r : ∀ α ∈ rootsD 4, (reflection α : Module.End ℂ (Fin 4 → ℂ)) ∈ reflectionMonoid Ψ :=
    fun α hα => Submonoid.subset_closure ⟨α, hD hα, rfl⟩
  exact mul_mem (mul_mem (mul_mem (r _ e1_sub_e2_mem_rootsD) (r _ e3_sub_e4_mem_rootsD))
    (r _ e1_sub_e3_mem_rootsD)) (r _ e1_add_e3_mem_rootsD)

/-- `d = 4` is doubly regular for the split `D_4(q) ≤ B_4(q)` (`φ₀ = 1`): the element
`w = s_{e_1-e_2} s_{e_3-e_4} s_{e_1-e_3} s_{e_1+e_3}` of `W(D_4) ⊆ W(B_4)` is `i`-regular for
both, with eigenvector `(1, i, 2, 2i)`. -/
theorem isDoublyRegular_four_one_four : IsDoublyRegular 4 1 4 := by
  have hmem : ∀ Ψ : Set (Fin 4 → ℤ), rootsD 4 ⊆ Ψ → Ψ ⊆ rootsB 4 →
      4 ∈ regularNumbers (rootForms (K := ℂ) Ψ) (weylCoset Ψ (twistD 4 1)) := by
    intro Ψ hD hΨ
    refine ⟨by norm_num, weylEltD4, ⟨weylEltD4, weylEltD4_mem_reflectionMonoid hD, ?_⟩, I,
      isPrimitiveRoot_I, weylEltD4_isZetaRegular hΨ⟩
    rw [twistD, if_pos rfl, mul_one]
  exact ⟨by norm_num, hmem _ le_rfl Set.subset_union_left, hmem _ Set.subset_union_left le_rfl⟩

/-- Positive instance: Assumption 6.1 holds for `l = (4, 4)`, `ε = (1, 1)`, `d = 4`
(`l_1 = 4 ≥ 4` and `4` doubly regular for `D_4(q) ≤ B_4(q)`). -/
theorem isDoublyRegularForBlock_four_four : IsDoublyRegularForBlock ![4, 4] ![1, 1] 4 :=
  ⟨0, le_rfl, isDoublyRegular_four_one_four⟩

end DoublyRegularD4

end Hypotheses

end SylowTorusSanity

/-! ### The relative Weyl group -/

namespace ComplementaryLemmas.RelativeWeylGroup

open SylowTorusSanity

section General

variable {X : Type*} [Group X] (T : Subgroup X) (σ : X →* X)

/-- For the trivial character of `T^σ`, the group `N_{G^σ}(T, 1)` is `N_{G^σ}(T)`. -/
theorem characterNormalizer_one : characterNormalizer T σ
    (Set.indicator ((T ⊓ σ.eqLocus (MonoidHom.id X) : Subgroup X) : Set X) 1) =
      σ.eqLocus (MonoidHom.id X) ⊓ Subgroup.normalizer (T : Set X) := by
  refine le_antisymm inf_le_left fun g hg => mem_charStabilizer_iff.2 ⟨hg, fun x => ?_⟩
  have key : g⁻¹ * x * g ∈ T ⊓ σ.eqLocus (MonoidHom.id X) ↔ x ∈ T ⊓ σ.eqLocus (MonoidHom.id X) := by
    simp only [Subgroup.mem_inf]
    refine and_congr (Subgroup.mem_normalizer_iff''.mp hg.2 x).symm ?_
    change σ (g⁻¹ * x * g) = g⁻¹ * x * g ↔ σ x = x
    have hσ : σ g = g := hg.1
    rw [map_mul, map_mul, map_inv, hσ, mul_left_inj, mul_right_inj]
  by_cases hx : x ∈ T ⊓ σ.eqLocus (MonoidHom.id X)
  · rw [Set.indicator_of_mem (SetLike.mem_coe.mpr (key.mpr hx)),
      Set.indicator_of_mem (SetLike.mem_coe.mpr hx)]
    rfl
  · rw [Set.indicator_of_notMem (fun h => hx (key.mp (SetLike.mem_coe.mp h))),
      Set.indicator_of_notMem (fun h => hx (SetLike.mem_coe.mp h))]

variable {σ} in
/-- For `θ ∈ Irr(T^σ)` the group `N_{G^σ}(T, θ)` contains `T^σ`, and the order of `W(θ)` is the
quotient of their orders. -/
theorem card_mul_card {θ : X → ℂ} (hθ : θ ∈ (T ⊓ σ.eqLocus (MonoidHom.id X)).irrChars) :
    Nat.card (T ⊓ σ.eqLocus (MonoidHom.id X) : Subgroup X) * Nat.card (T.relativeWeylGroup σ θ) =
      Nat.card (characterNormalizer T σ θ) := by
  have h : T ⊓ σ.eqLocus (MonoidHom.id X) ≤ characterNormalizer T σ θ :=
    le_charStabilizer (le_inf inf_le_right (inf_le_left.trans T.le_normalizer)) hθ
  rw [← Nat.card_congr (Subgroup.subgroupOfEquivOfLe h).toEquiv]
  exact Subgroup.card_mul_index _

/-- If the group is itself a torus, the relative Weyl group is trivial. -/
theorem subsingleton_top (θ : X → ℂ) :
    Subsingleton ((⊤ : Subgroup X).relativeWeylGroup σ θ) := by
  refine QuotientGroup.subsingleton_iff.2 (Subgroup.subgroupOf_eq_top.2 ?_)
  exact le_inf le_top (inf_le_left.trans inf_le_left)

end General

section Example

open Equiv

/-- Example: in the symmetric group `S₃`, that is `GL₂(𝔽₂)`, the torus of order `3` has a relative
Weyl group of order `2` for the trivial character. -/
theorem card_alternatingGroup_one :
    Nat.card ((alternatingGroup (Fin 3)).relativeWeylGroup (MonoidHom.id _)
      (Set.indicator (alternatingGroup (Fin 3) : Set (Perm (Fin 3))) 1)) = 2 := by
  have hN := characterNormalizer_one (alternatingGroup (Fin 3)) (MonoidHom.id _)
  have h := card_mul_card (σ := MonoidHom.id _) (alternatingGroup (Fin 3))
    (indicator_mem_irrChars _)
  rw [hN, Subgroup.normalizer_eq_top, inf_top_eq, show (MonoidHom.id (Perm (Fin 3))).eqLocus
    (MonoidHom.id _) = ⊤ from top_unique fun _ _ => rfl, Subgroup.card_top, Nat.card_perm,
    inf_top_eq, nat_card_alternatingGroup, Nat.card_fin, show Nat.factorial 3 = 6 from rfl] at h
  omega

/-- Example: a character `θ` of the torus of order `3` of `GL₂(𝔽₂)`, other than the trivial one,
takes different values at a generator `c` and at `c⁻¹`. Its relative Weyl group is trivial. -/
theorem subsingleton_alternatingGroup (θ : Perm (Fin 3) → ℂ)
    (hθ : θ (swap 0 1 * swap 1 2) ≠ θ (swap 0 1 * swap 1 2)⁻¹) :
    Subsingleton ((alternatingGroup (Fin 3)).relativeWeylGroup (MonoidHom.id _) θ) := by
  refine QuotientGroup.subsingleton_iff.2 (Subgroup.subgroupOf_eq_top.2 fun g hg => ?_)
  refine Subgroup.mem_inf.2 ⟨?_, rfl⟩
  by_contra hA
  refine hθ ?_
  have h := (mem_charStabilizer_iff.1 hg).2 (swap 0 1 * swap 1 2)
  rw [← h]
  congr 1
  rw [Equiv.Perm.mem_alternatingGroup] at hA
  clear h hg
  revert g
  decide

end Example

end ComplementaryLemmas.RelativeWeylGroup
