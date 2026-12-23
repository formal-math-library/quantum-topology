import Canon.Other.Proofs.Lemmas.Algebra.IntegralTrace
import Canon.Other.Proofs.Lemmas.Algebra.Laurent.IntegrallyClosed
import Canon.Other.Proofs.Lemmas.QuantumGroup.PBW.WordRoots
import Canon.Other.Proofs.Lemmas.QuantumGroup.PiRMatrix
import Canon.Other.Proofs.Lemmas.QuantumGroup.RMatrixBraiding
import Canon.Other.Proofs.Lemmas.QuantumGroup.WeylLattice
import Canon.Other.Proofs.QuantumInvariant.ColouredModuleInvariant

/-!
# Integrality of the braidings of Weyl modules

A lattice over `ℤ[s, s⁻¹]` spanned by weight vectors and stable under Lusztig's form over
`ℤ[q, q⁻¹]` has a tensor square stable under the R-matrix and under its inverse, which is a weight
scalar times a unipotent operator. So the braid groups keep the tensor powers of the lattice, and
their traces against the pivotal elements are integral.

## Main definitions

* `Canon.LusztigSpecialisation.IsModuleLattice`: such a lattice.
* `Canon.LusztigSpecialisation.squareLattice`, `powerLattice`: its tensor powers.
-/

noncomputable section

open TensorProduct

namespace Canon.LusztigSpecialisation

variable {I : Type*} {D : CartanDatum I} {k : Type*} [Field k] [CharZero k] {ζ : kˣ}
  (hζ : Function.Injective (evalLaurent ζ)) {s : kˣ}
  {V : Type*} [AddCommGroup V] [Module k V] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V]

variable (D V) in
/-- A finitely generated spanning lattice over `ℤ[s, s⁻¹]`, spanned by weight vectors and stable
under Lusztig's form over `ℤ[q, q⁻¹]`. -/
structure IsModuleLattice (L : Submodule (laurentSubring s) V) : Prop where
  generators : ∃ S : Set V, S.Finite ∧ Submodule.span (laurentSubring s) S = L ∧
    ∀ a ∈ S, ∃ μ, a ∈ weightSpace D ζ V μ
  span_top : Submodule.span k (L : Set V) = ⊤
  stable : ∀ u ∈ integerForm D, ∀ a ∈ L, genericAction D hζ V u a ∈ L

variable {L : Submodule (laurentSubring s) V}

/-- The tensor square of a lattice. -/
def squareLattice (L : Submodule (laurentSubring s) V) :
    Submodule (laurentSubring s) (V ⊗[k] V) :=
  Submodule.span (laurentSubring s) {z | ∃ a ∈ L, ∃ b ∈ L, a ⊗ₜ[k] b = z}

omit [CharZero k] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
lemma tmul_mem_squareLattice {a b : V} (ha : a ∈ L) (hb : b ∈ L) :
    a ⊗ₜ[k] b ∈ squareLattice L :=
  Submodule.subset_span ⟨a, ha, b, hb, rfl⟩

omit [CharZero k] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
lemma smul_mem_of_mem_laurentSubring {W : Type*} [AddCommGroup W] [Module k W]
    {M : Submodule (laurentSubring s) W} {c : k} (hc : c ∈ laurentSubring s) {x : W}
    (hx : x ∈ M) : c • x ∈ M :=
  M.smul_mem (⟨c, hc⟩ : laurentSubring s) hx

/-- To map the tensor square of a lattice into a submodule it is enough to map the products of
weight vectors there. -/
lemma IsModuleLattice.map_squareLattice_le (hL : IsModuleLattice D hζ V L) {W : Type*}
    [AddCommGroup W] [Module k W] (T : V ⊗[k] V →ₗ[k] W) {N : Submodule (laurentSubring s) W}
    (h : ∀ μ ν, ∀ a ∈ L, a ∈ weightSpace D ζ V μ → ∀ b ∈ L, b ∈ weightSpace D ζ V ν →
      T (a ⊗ₜ b) ∈ N) : ∀ z ∈ squareLattice L, T z ∈ N := by
  obtain ⟨S, -, hSL, hS⟩ := hL.generators
  intro z hz
  induction hz using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul r p _ hp => rw [LinearMap.map_smul_of_tower]; exact N.smul_mem r hp
  | mem z hz =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hz
    rw [← hSL] at ha hb
    induction ha using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [add_tmul, map_add]; exact add_mem hp hq
    | smul r p _ hp => rw [← smul_tmul', LinearMap.map_smul_of_tower]; exact N.smul_mem r hp
    | mem a ha =>
      induction hb using Submodule.span_induction with
      | zero => simp
      | add p q _ _ hp hq => rw [tmul_add, map_add]; exact add_mem hp hq
      | smul r p _ hp => rw [tmul_smul, LinearMap.map_smul_of_tower]; exact N.smul_mem r hp
      | mem b hb =>
        obtain ⟨μ, hμ⟩ := hS a ha
        obtain ⟨ν, hν⟩ := hS b hb
        exact h μ ν a (hSL ▸ Submodule.subset_span ha) hμ b (hSL ▸ Submodule.subset_span hb) hν

/-- The tensor square of a lattice spans the square of the module. -/
lemma IsModuleLattice.span_squareLattice (hL : IsModuleLattice D hζ V L) :
    Submodule.span k (squareLattice L : Set (V ⊗[k] V)) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun z => ?_
  have hmem : ∀ v : V, v ∈ Submodule.span k (L : Set V) := fun v => hL.span_top ▸ trivial
  induction z using TensorProduct.induction_on with
  | zero => simp
  | add p q hp hq => exact add_mem hp hq
  | tmul a b =>
    induction hmem a using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [add_tmul]; exact add_mem hp hq
    | smul r p _ hp => rw [← smul_tmul']; exact Submodule.smul_mem _ _ hp
    | mem a ha =>
      induction hmem b using Submodule.span_induction with
      | zero => simp
      | add p q _ _ hp hq => rw [tmul_add]; exact add_mem hp hq
      | smul r p _ hp => rw [tmul_smul]; exact Submodule.smul_mem _ _ hp
      | mem b hb => exact Submodule.subset_span (tmul_mem_squareLattice ha hb)

variable [Fintype I]

variable (D) in
/-- The pairing of a weight with `ρ`, scaled to integers. -/
def rhoHeight (μ : I → ℤ) : ℤ :=
  (D.symmetriserGcd : ℤ) * D.weightExponent μ fun _ => 1

lemma rhoHeight_rootHom_pos (hD : D.IsFiniteType) {η : I →₀ ℤ} (h0 : 0 ≤ η) (h : η ≠ 0) :
    0 < rhoHeight D (D.weightLattice.rootHom η) := by
  let f : (I →₀ ℤ) →+ ℤ := AddMonoidHom.mk' (fun η => rhoHeight D (D.weightLattice.rootHom η))
    fun a b => by rw [map_add, rhoHeight, D.weightExponent_add_left, mul_add]; rfl
  have hsingle : ∀ i, f (Finsupp.single i 1) = (D.weightDenominator : ℤ) * D.d i := fun i => by
    show rhoHeight D _ = _
    rw [rhoHeight, D.weightExponent_comm, hD.gcd_mul_weightExponent_root, mul_one]
  have he : f η = ∑ i, η i * ((D.weightDenominator : ℤ) * D.d i) := by
    conv_lhs => rw [← Finsupp.univ_sum_single η]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hsingle, show Finsupp.single i (η i) = η i • Finsupp.single i (1 : ℤ) by simp,
      map_zsmul, smul_eq_mul]
  obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h
  show 0 < f η
  rw [he]
  refine Finset.sum_pos' (fun j _ => mul_nonneg (h0 j) (by positivity))
    ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (h0 i) (Ne.symm hi)) ?_⟩
  have := D.weightDenominator_pos
  have := D.d_pos i
  positivity

variable {word : List I}

lemma rhoHeight_monomialWeight_pos (hD : D.IsFiniteType) (hw : D.IsReducedWord word)
    {m : Fin word.length → ℕ} (hm : m ≠ 0) : 0 < rhoHeight D (monomialWeight D word m) := by
  classical
  have e : monomialWeight D word m =
      D.weightLattice.rootHom (∑ r, m r • D.wordRoot word r) := by
    simp [monomialWeight, map_sum, map_nsmul]
  rw [e]
  have hn := fun r => hw.wordRoot_nonneg hD r
  refine rhoHeight_rootHom_pos hD (Finset.sum_nonneg fun r _ => nsmul_nonneg (hn r) _) fun h0 => ?_
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hm
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => nsmul_nonneg (hn t) (m t)).1 h0 r
    (Finset.mem_univ _)
  refine CartanDatum.wordRoot_ne_zero (D := D) word r ?_
  ext i
  have := DFunLike.congr_fun h1 i
  simp only [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, nsmul_eq_mul, mul_eq_zero,
    Nat.cast_eq_zero] at this
  exact this.resolve_left hr

variable [FiniteDimensional k V]

/-- The part of the tensor square of a lattice whose first factors have height at least `h`. -/
def heightLattice (L : Submodule (laurentSubring s) V) (h : ℤ) :
    Submodule (laurentSubring s) (V ⊗[k] V) :=
  Submodule.span (laurentSubring s) {z | ∃ a ∈ L, ∃ b ∈ L, ∃ μ ν, a ∈ weightSpace D ζ V μ ∧
    b ∈ weightSpace D ζ V ν ∧ h ≤ rhoHeight D μ ∧ a ⊗ₜ[k] b = z}

omit [FiniteDimensional k V] in
lemma heightLattice_le (L : Submodule (laurentSubring s) V) (h : ℤ) :
    heightLattice (D := D) (ζ := ζ) L h ≤ squareLattice L :=
  Submodule.span_mono fun _ ⟨a, ha, b, hb, _, _, _, _, _, e⟩ => ⟨a, ha, b, hb, e⟩

variable {hζ} {R : V ⊗[k] V →ₗ[k] V ⊗[k] V}

/-- The R-matrix is a weight scalar times a unipotent operator, all of which keep the tensor
square of a lattice; so it and its inverse keep it. -/
theorem IsRMatrixAction.map_squareLattice (hD : D.IsFiniteType)
    (hL : IsModuleLattice D hζ V L) (h : IsRMatrixAction D ζ s word V V R) :
    (∀ z ∈ squareLattice L, R z ∈ squareLattice L) ∧
      ∀ z ∈ squareLattice L, ∃ z' ∈ squareLattice L, R z' = z := by
  classical
  obtain ⟨hs, hword, hV, -, hR⟩ := id h
  obtain ⟨S, hSfin, hSL, hS⟩ := hL.generators
  obtain ⟨P, -, hP⟩ := exists_weightScalar hV hV hζ
    fun μ ν => s ^ (D.symmetriserGcd * D.weightExponent μ ν)
  obtain ⟨P', -, hP'⟩ := exists_weightScalar hV hV hζ
    fun μ ν => (s ^ (D.symmetriserGcd * D.weightExponent μ ν))⁻¹
  have hPmem : ∀ z ∈ squareLattice L, P z ∈ squareLattice L :=
    hL.map_squareLattice_le hζ P fun μ ν a ha hμ b hb hν => by
      rw [hP μ ν a hμ b hν]
      exact smul_mem_of_mem_laurentSubring (zpow_mem_laurentSubring _)
        (tmul_mem_squareLattice ha hb)
  have hP'mem : ∀ z ∈ squareLattice L, P' z ∈ squareLattice L :=
    hL.map_squareLattice_le hζ P' fun μ ν a ha hμ b hb hν => by
      rw [hP' μ ν a hμ b hν, ← zpow_neg]
      exact smul_mem_of_mem_laurentSubring (zpow_mem_laurentSubring _)
        (tmul_mem_squareLattice ha hb)
  have hcoef : ∀ m, rMatrixCoefficient D ζ word m ∈ laurentSubring s := fun m => by
    refine prod_mem fun r _ => mul_mem (mul_mem (pow_mem ?_ _) (pow_mem (sub_mem (one_mem _) ?_) _))
      (qFactorial_mem_laurentSubring hs _ _)
    · rw [← zpow_natCast ζ]; exact pow_zpow_mem_laurentSubring hs _
    · rw [← zpow_natCast, ← zpow_natCast ζ, ← zpow_mul, ← zpow_neg]
      exact pow_zpow_mem_laurentSubring hs _
  have hxa : ∀ m, ∀ a ∈ L, ∀ μ, a ∈ weightSpace D ζ V μ →
      ofForm D ζ (formMonomialE D word m) • a ∈ L ∧
        ofForm D ζ (formMonomialE D word m) • a ∈ weightSpace D ζ V (μ + monomialWeight D word m) :=
    fun m a ha μ hμ => by
      rw [← genericAction_coe hζ, coe_formMonomialE]
      exact ⟨hL.stable _ (QuantumGroup.rMatrixMonomialE_mem_integerForm _ _) a ha,
        rMatrixMonomialE_apply_mem hζ hD hword.1 hV m hμ⟩
  have hyb : ∀ m, ∀ b ∈ L, ∀ ν, b ∈ weightSpace D ζ V ν →
      ofForm D ζ (formMonomialF D word m) • b ∈ L ∧
        ofForm D ζ (formMonomialF D word m) • b ∈ weightSpace D ζ V (ν - monomialWeight D word m) :=
    fun m b hb ν hν => by
      rw [← genericAction_coe hζ, coe_formMonomialF]
      exact ⟨hL.stable _ (QuantumGroup.rMatrixMonomialF_mem_integerForm _ _) b hb,
        rMatrixMonomialF_apply_mem hζ hD hword.1 hV m hν⟩
  have hRmem : ∀ z ∈ squareLattice L, R z ∈ squareLattice L :=
    hL.map_squareLattice_le hζ R fun μ ν a ha hμ b hb hν => by
      rw [(hR μ ν a hμ b hν).2]
      exact finsum_induction (p := fun z => z ∈ squareLattice L) (zero_mem _)
        (fun _ _ => add_mem) fun m => smul_mem_of_mem_laurentSubring
          (mul_mem (hcoef m) (zpow_mem_laurentSubring _))
          (tmul_mem_squareLattice (hxa m a ha μ hμ).1 (hyb m b hb ν hν).1)
  refine ⟨hRmem, ?_⟩
  set N : Module.End k (V ⊗[k] V) := P' ∘ₗ R - LinearMap.id with hN
  -- the unipotent part raises the height of the first factor
  have hup : ∀ t, ∀ z ∈ heightLattice (D := D) (ζ := ζ) L t,
      N z ∈ heightLattice (D := D) (ζ := ζ) L (t + 1) := by
    intro t z hz
    induction hz using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | smul r p _ hp => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hp
    | mem z hz =>
      obtain ⟨a, ha, b, hb, μ, ν, hμ, hν, ht, rfl⟩ := hz
      obtain ⟨hfin, e⟩ := hR μ ν a hμ b hν
      have hP'term : ∀ m, P' (rMatrixTerm D ζ s word V V m μ ν a b) =
          rMatrixCoefficient D ζ word m •
            ((ofForm D ζ (formMonomialE D word m) • a) ⊗ₜ[k] (ofForm D ζ (formMonomialF D word m) • b)) := fun m => by
        rw [rMatrixTerm, map_smul,
          hP' _ _ _ (hxa m a ha μ hμ).2 _ (hyb m b hb ν hν).2, smul_smul]
        congr 1
        rw [mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]
      have hfin' : (Function.support fun m =>
          P' (rMatrixTerm D ζ s word V V m μ ν a b)).Finite :=
        hfin.subset (Function.support_comp_subset (map_zero _) _)
      rw [hN, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, e,
        map_finsum _ hfin]
      have hsplit : ∑ᶠ m, P' (rMatrixTerm D ζ s word V V m μ ν a b) - a ⊗ₜ[k] b =
          ∑ᶠ m, if m = 0 then 0 else P' (rMatrixTerm D ζ s word V V m μ ν a b) := by
        have h0 : P' (rMatrixTerm D ζ s word V V 0 μ ν a b) = a ⊗ₜ[k] b := by
          rw [hP'term, formMonomialE_zero, formMonomialF_zero, map_one, one_smul, one_smul]
          simp [rMatrixCoefficient, qFactorial_zero]
        set T := insert 0 hfin'.toFinset
        rw [finsum_eq_sum_of_support_subset (s := T) _ (fun m hm => by simp [T]; exact Or.inr hm),
          finsum_eq_sum_of_support_subset (s := T) _ (fun m hm => by
            rcases eq_or_ne m 0 with rfl | hm0
            · simp [T]
            · simp only [Function.mem_support, if_neg hm0] at hm
              simp [T, hm]),
          ← Finset.add_sum_erase T _ (Finset.mem_insert_self 0 _),
          ← Finset.add_sum_erase T (fun m => if m = 0 then _ else _) (Finset.mem_insert_self 0 _),
          if_pos rfl, zero_add, h0, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun m hm => (if_neg (Finset.ne_of_mem_erase hm)).symm
      rw [hsplit]
      refine finsum_induction (p := fun z => z ∈ heightLattice (D := D) (ζ := ζ) L (t + 1))
        (zero_mem _) (fun _ _ => add_mem) fun m => ?_
      split_ifs with hm
      · exact zero_mem _
      rw [hP'term]
      refine smul_mem_of_mem_laurentSubring (hcoef m) (Submodule.subset_span
        ⟨_, (hxa m a ha μ hμ).1, _, (hyb m b hb ν hν).1, _, _, (hxa m a ha μ hμ).2,
          (hyb m b hb ν hν).2, ?_, rfl⟩)
      have hpos := rhoHeight_monomialWeight_pos hD hword.1 hm
      simp only [rhoHeight, D.weightExponent_add_left, mul_add] at hpos ht ⊢
      omega
  -- heights are bounded
  obtain ⟨B, hB⟩ : ∃ B, ∀ μ, weightSpace D ζ V μ ≠ ⊥ → rhoHeight D μ ≤ B := by
    obtain ⟨B, hB⟩ := ((Submodule.finite_ne_bot_of_iSupIndep
      (iSupIndep_weightSpace (D := D) (ζ := ζ) (V := V))).image (rhoHeight D)).bddAbove
    exact ⟨B, fun μ hμ => hB ⟨μ, hμ, rfl⟩⟩
  obtain ⟨B', hB'⟩ : ∃ B', ∀ μ, weightSpace D ζ V μ ≠ ⊥ → B' ≤ rhoHeight D μ := by
    obtain ⟨B, hB⟩ := ((Submodule.finite_ne_bot_of_iSupIndep
      (iSupIndep_weightSpace (D := D) (ζ := ζ) (V := V))).image (rhoHeight D)).bddBelow
    exact ⟨B, fun μ hμ => hB ⟨μ, hμ, rfl⟩⟩
  have hbot : heightLattice (D := D) (ζ := ζ) L (B + 1) = ⊥ := by
    refine (Submodule.span_eq_bot).2 ?_
    rintro _ ⟨a, -, b, -, μ, ν, hμ, -, ht, rfl⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · have := hB μ ((Submodule.ne_bot_iff _).2 ⟨a, hμ, ha⟩)
      omega
  have hsub : squareLattice L ≤ heightLattice (D := D) (ζ := ζ) L B' := fun z hz => by
    refine hL.map_squareLattice_le hζ LinearMap.id (fun μ ν a ha hμ b hb hν => ?_) z hz
    rcases eq_or_ne a 0 with rfl | ha0
    · rw [LinearMap.id_apply, zero_tmul]; exact zero_mem _
    · exact Submodule.subset_span
        ⟨a, ha, b, hb, μ, ν, hμ, hν, hB' μ ((Submodule.ne_bot_iff _).2 ⟨a, hμ, ha0⟩), rfl⟩
  have hiter : ∀ (n : ℕ), ∀ z ∈ squareLattice L,
      (N ^ n) z ∈ heightLattice (D := D) (ζ := ζ) L (B' + n) := by
    intro n
    induction n with
    | zero => intro z hz; simpa using hsub hz
    | succ n ih =>
      intro z hz
      rw [pow_succ', Module.End.mul_apply, Nat.cast_succ, ← add_assoc]
      exact hup _ _ (ih z hz)
  set K := (B + 1 - B').toNat
  have hnil : N ^ K = 0 := LinearMap.ext_on (hL.span_squareLattice hζ) fun z hz => by
    have hle : heightLattice (D := D) (ζ := ζ) L (B' + K) ≤ heightLattice L (B + 1) :=
      Submodule.span_mono fun _ ⟨a, ha, b, hb, μ, ν, hμ, hν, ht, e⟩ =>
        ⟨a, ha, b, hb, μ, ν, hμ, hν, by omega, e⟩
    simpa [hbot] using hle (hiter K z hz)
  intro z hz
  set Q := ∑ j ∈ Finset.range K, (-N) ^ j with hQ
  have hQ1 : (1 + N) * Q = 1 := by
    have := mul_neg_geom_sum (-N) K
    have h0 : (-N) ^ K = 0 := by
      rw [← neg_one_mul N, (Commute.neg_one_left N).mul_pow, hnil, mul_zero]
    rwa [sub_neg_eq_add, h0, sub_zero] at this
  have hQmem : ∀ w ∈ squareLattice L, Q w ∈ squareLattice L := fun w hw => by
    rw [hQ, LinearMap.sum_apply]
    refine sum_mem fun j hj => ?_
    clear hj
    induction j with
    | zero => simpa using hw
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.neg_apply]
      exact neg_mem (heightLattice_le L _ (hup _ _ (hsub ih)))
  refine ⟨Q (P' z), hQmem _ (hP'mem z hz), ?_⟩
  have e : P' (R (Q (P' z))) = P' z := by
    have := LinearMap.congr_fun hQ1 (P' z)
    rw [Module.End.mul_apply, Module.End.one_apply, LinearMap.add_apply, Module.End.one_apply,
      hN, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.id_apply, add_sub_cancel] at this
    exact this
  have hPP' : P ∘ₗ P' = LinearMap.id := LinearMap.ext_on (hL.span_squareLattice hζ) fun w hw => by
    refine sub_eq_zero.1 ((Submodule.mem_bot (laurentSubring s)).1 ?_)
    exact hL.map_squareLattice_le hζ (P ∘ₗ P' - LinearMap.id) (N := ⊥)
      (fun μ ν a _ hμ b _ hν => by
        simp [hP' μ ν a hμ b hν, hP μ ν a hμ b hν, smul_smul, zpow_ne_zero]) w hw
  have := congrArg P e
  rwa [← LinearMap.comp_apply P P', ← LinearMap.comp_apply P P', hPP'] at this

variable {n : ℕ}

/-- The tensor power of a lattice. -/
def powerLattice (L : Submodule (laurentSubring s) V) (n : ℕ) :
    Submodule (laurentSubring s) (⨂[k] _ : Fin n, V) :=
  Submodule.span (laurentSubring s)
    {z | ∃ v : Fin n → V, (∀ p, v p ∈ L) ∧ PiTensorProduct.tprod k v = z}

omit [Fintype I] [FiniteDimensional k V] [CharZero k] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
/-- An operator on two places keeps the tensor power of a lattice when it keeps the square. -/
lemma pairMap_mem_powerLattice {T : Module.End k (V ⊗[k] V)}
    (hT : ∀ z ∈ squareLattice L, T z ∈ squareLattice L) {i j : Fin n} (hij : i ≠ j)
    {z : ⨂[k] _ : Fin n, V} (hz : z ∈ powerLattice L n) : pairMap T hij z ∈ powerLattice L n := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul r p _ hp => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hp
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    rw [pairMap_tprod]
    have hm := hT _ (tmul_mem_squareLattice (hv i) (hv j))
    generalize T (v i ⊗ₜ[k] v j) = w at hm ⊢
    induction hm using Submodule.span_induction with
    | zero => simp
    | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
    | smul r p _ hp => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hp
    | mem w hw =>
      obtain ⟨a, ha, b, hb, rfl⟩ := hw
      rw [insertPair_tmul]
      refine Submodule.subset_span ⟨_, fun p => ?_, rfl⟩
      simp only [Function.update_apply]
      split_ifs <;> first | exact ha | exact hb | exact hv p

omit [Fintype I] [FiniteDimensional k V] in
/-- The tensor power of a lattice is finitely generated. -/
lemma IsModuleLattice.powerLattice_fg (hL : IsModuleLattice D hζ V L) :
    (powerLattice L n).FG := by
  classical
  obtain ⟨S, hSfin, hSL, -⟩ := hL.generators
  have : Fintype S := hSfin.fintype
  refine Submodule.fg_def.2 ⟨Set.range fun c : Fin n → S => PiTensorProduct.tprod k fun p =>
    (c p : V), Set.finite_range _, le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)⟩
  · rintro _ ⟨c, rfl⟩
    exact Submodule.subset_span ⟨_, fun p => hSL ▸ Submodule.subset_span (c p).2, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    have hv' : ∀ p, ∃ r : S → laurentSubring s, ∑ a, r a • (a : V) = v p := fun p => by
      have := hv p
      rw [← hSL, show Submodule.span (laurentSubring s) S =
        Submodule.span (laurentSubring s) (Set.range ((↑) : S → V)) by simp] at this
      exact (Submodule.mem_span_range_iff_exists_fun _).1 this
    choose r hr using hv'
    let f := ((PiTensorProduct.tprod k : MultilinearMap k (fun _ : Fin n => V) _)).restrictScalars
      (laurentSubring s)
    show f v ∈ _
    rw [← funext hr, f.map_sum]
    refine sum_mem fun c _ => ?_
    rw [f.map_smul_univ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨c, rfl⟩)

omit [Fintype I] [FiniteDimensional k V] in
/-- The tensor power of a lattice spans the tensor power of the module. -/
lemma IsModuleLattice.span_powerLattice (hL : IsModuleLattice D hζ V L) :
    Submodule.span k (powerLattice L n : Set (⨂[k] _ : Fin n, V)) = ⊤ := by
  classical
  obtain ⟨S, hSfin, hSL, -⟩ := hL.generators
  have : Fintype S := hSfin.fintype
  have hspan : Submodule.span k S = ⊤ := by
    rw [← hL.span_top, ← hSL, Submodule.span_span_of_tower]
  refine eq_top_iff.2 ((PiTensorProduct.span_tprod_eq_top (R := k)).ge.trans
    (Submodule.span_le.2 ?_))
  rintro _ ⟨v, rfl⟩
  have hv' : ∀ p, ∃ r : S → k, ∑ a, r a • (a : V) = v p := fun p => by
    have : v p ∈ Submodule.span k (Set.range ((↑) : S → V)) := by simp [hspan]
    exact Submodule.mem_span_range_iff_exists_fun _ |>.1 this
  choose r hr using hv'
  rw [← funext hr, MultilinearMap.map_sum]
  refine sum_mem fun c _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact Submodule.smul_mem _ _ (Submodule.subset_span
    (Submodule.subset_span ⟨_, fun p => hSL ▸ Submodule.subset_span (c p).2, rfl⟩))

omit [Fintype I] [FiniteDimensional k V] in
/-- The tensor powers of a module with a lattice are finite-dimensional. -/
lemma IsModuleLattice.finiteDimensional_power (hL : IsModuleLattice D hζ V L) :
    FiniteDimensional k (⨂[k] _ : Fin n, V) := by
  obtain ⟨T, hT, hspan⟩ := Submodule.fg_def.1 (hL.powerLattice_fg (n := n))
  refine ⟨Submodule.fg_def.2 ⟨T, hT, ?_⟩⟩
  rw [← Submodule.span_span_of_tower (laurentSubring s) k T, hspan, hL.span_powerLattice]

omit [Fintype I] [FiniteDimensional k V] [CharZero k] [Module (LusztigSpecialisation D ζ) V]
  [IsScalarTower k (LusztigSpecialisation D ζ) V] in
/-- A map in every place keeps the tensor power of a lattice when each keeps the lattice. -/
lemma map_mem_powerLattice {f : Fin n → Module.End k V} (hf : ∀ p, ∀ a ∈ L, f p a ∈ L)
    {z : ⨂[k] _ : Fin n, V} (hz : z ∈ powerLattice L n) :
    PiTensorProduct.map f z ∈ powerLattice L n := by
  induction hz using Submodule.span_induction with
  | zero => simp
  | add p q _ _ hp hq => rw [map_add]; exact add_mem hp hq
  | smul r p _ hp => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ _ hp
  | mem z hz =>
    obtain ⟨v, hv, rfl⟩ := hz
    rw [PiTensorProduct.map_tprod]
    exact Submodule.subset_span ⟨_, fun p => hf p _ (hv p), rfl⟩

/-- A representation of the braid group by the R-matrix keeps the tensor power of a lattice. -/
theorem IsRMatrixAction.braidHom_mem_powerLattice (hD : D.IsFiniteType)
    (hL : IsModuleLattice D hζ V L) (h : IsRMatrixAction D ζ s word V V R)
    {ρ : BraidGroup n →* (Module.End k (⨂[k] _ : Fin n, V))ˣ}
    (hρ : ∀ i, (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) =
      pairMap ((TensorProduct.comm k V V).toLinearMap ∘ₗ R)
        (EnhancedYangBaxterOperator.left_ne_right i))
    (β : BraidGroup n) :
    ∀ z ∈ powerLattice L n, (ρ β : Module.End k (⨂[k] _ : Fin n, V)) z ∈ powerLattice L n := by
  obtain ⟨hR, hR'⟩ := h.map_squareLattice hD hL
  obtain ⟨hs, hword, hV, -, -⟩ := id h
  obtain ⟨R₀, hR₀, hbij, -⟩ := exists_isRMatrixAction hζ hD hs hword hV hV
  obtain rfl := h.unique hR₀
  have hswap : ∀ z ∈ squareLattice L, TensorProduct.comm k V V z ∈ squareLattice L :=
    hL.map_squareLattice_le hζ (TensorProduct.comm k V V).toLinearMap fun μ ν a ha _ b hb _ =>
      by rw [LinearEquiv.coe_coe, TensorProduct.comm_tmul]; exact tmul_mem_squareLattice hb ha
  set c : Module.End k (V ⊗[k] V) := (TensorProduct.comm k V V).toLinearMap ∘ₗ R
  let e := LinearEquiv.ofBijective c ((TensorProduct.comm k V V).bijective.comp hbij)
  have he : ∀ z ∈ squareLattice L, e.symm z ∈ squareLattice L := fun z hz => by
    obtain ⟨z', hz', e'⟩ := hR' _ (hswap z hz)
    have : e z' = z := by
      show c z' = z
      simp [c, e']
    rwa [← this, LinearEquiv.symm_apply_apply]
  suffices H : ∀ β : BraidGroup n, ∀ z ∈ powerLattice L n,
      (ρ β : Module.End k (⨂[k] _ : Fin n, V)) z ∈ powerLattice L n ∧
        ((ρ β)⁻¹ : (Module.End k (⨂[k] _ : Fin n, V))ˣ).val z ∈ powerLattice L n from
    fun z hz => (H β z hz).1
  intro β
  have hgen : ∀ i, ∀ z ∈ powerLattice L n,
      (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) z ∈ powerLattice L n ∧
        ((ρ (BraidGroup.σ i))⁻¹ : (Module.End k (⨂[k] _ : Fin n, V))ˣ).val z ∈
          powerLattice L n := fun i z hz => by
    refine ⟨?_, ?_⟩
    · have hc : ∀ w ∈ squareLattice L, c w ∈ squareLattice L := fun w hw => by
        show TensorProduct.comm k V V (R w) ∈ squareLattice L
        exact hswap (R w) (hR w hw)
      rw [hρ]
      exact pairMap_mem_powerLattice hc _ hz
    have e1 : (ρ (BraidGroup.σ i) : Module.End k (⨂[k] _ : Fin n, V)) *
        pairMap e.symm.toLinearMap (EnhancedYangBaxterOperator.left_ne_right i) = 1 := by
      rw [hρ, ← pairMap_mul, ← pairMap_one (M := V) (EnhancedYangBaxterOperator.left_ne_right i)]
      congr 1
      exact LinearMap.ext fun w => e.apply_symm_apply w
    rw [Units.inv_eq_of_mul_eq_one_right e1]
    exact pairMap_mem_powerLattice he _ hz
  induction β using BraidGroup.induction_on with
  | one => simp +contextual
  | σ_mul i a ha =>
    intro z hz
    rw [map_mul, mul_inv_rev, Units.val_mul, Units.val_mul, Module.End.mul_apply,
      Module.End.mul_apply]
    exact ⟨(hgen i _ (ha z hz).1).1, (ha _ (hgen i z hz).2).2⟩
  | inv_σ_mul i a ha =>
    intro z hz
    rw [map_mul, map_inv, mul_inv_rev, inv_inv, Units.val_mul, Units.val_mul, Module.End.mul_apply,
      Module.End.mul_apply]
    exact ⟨(hgen i _ (ha z hz).1).2, (ha _ (hgen i z hz).1).2⟩

end Canon.LusztigSpecialisation

end
