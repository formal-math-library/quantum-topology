import Canon.RingTheory.Perfectoid.SmallAlgebra
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Etale.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.RingHom.Flat

namespace SmallAlgebraSanity

open PerfectoidTorusAlgebra TensorProduct

/-- A nonzero `ℚ`-algebra is never very small over `ℚ` at `p ≠ 0`: `p` is a unit, so the
`p`-adic topology is not Hausdorff. -/
theorem not_isVerySmall_rat {p : ℕ} (hp : p ≠ 0) (R : Type) [CommRing R] [Nontrivial R]
    [Algebra ℚ R] : ¬ Algebra.IsVerySmall p ℚ R := fun h => by
  refine one_ne_zero (h.isAdicComplete.haus' (1 : R) fun n => SModEq.sub_mem.2 ?_)
  have hne : ((p : ℚ)) ^ n ≠ 0 := pow_ne_zero n (Nat.cast_ne_zero.2 hp)
  rw [sub_zero, ← one_smul ℚ (1 : R), ← mul_inv_cancel₀ hne, mul_smul]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow (Ideal.mem_span_singleton_self _) n)
    Submodule.mem_top

lemma subsingleton_of_ringHom {S T : Type*} [CommRing S] [CommRing T] [Subsingleton S]
    (f : S →+* T) : Subsingleton T :=
  subsingleton_of_zero_eq_one (by rw [← map_zero f, ← map_one f, Subsingleton.elim (0 : S) 1])

lemma etale_of_subsingleton {S T : Type*} [CommRing S] [CommRing T] [Subsingleton T]
    (f : S →+* T) : f.Etale := by
  let _ := f.toAlgebra
  have : IsLocalization.Away (0 : S) T :=
    { map_units := fun _ => isUnit_of_subsingleton _
      surj := fun _ => ⟨⟨0, 1⟩, Subsingleton.elim _ _⟩
      exists_of_eq := fun _ => ⟨⟨0, 1, pow_one 0⟩, by simp⟩ }
  exact RingHom.etale_algebraMap.2 (Algebra.Etale.of_isLocalizationAway (0 : S))

lemma torus_empty_surj (B ι : Type*) [CommRing B] [IsEmpty ι] :
    Function.Surjective (algebraMap B (TorusAlgebra B ι)) := by
  intro f
  unfold TorusAlgebra at f ⊢
  refine ⟨f.coeff 0, ?_⟩
  apply AddMonoidAlgebra.coeff_injective
  ext
  rw [Subsingleton.elim (default : ι →₀ ℤ) 0]
  simp [AddMonoidAlgebra.coe_algebraMap, AddMonoidAlgebra.coeff_single]

lemma bij_of_empty {B T ι : Type*} [CommRing B] [CommRing T] [Algebra B T] [IsEmpty ι]
    (f : TorusAlgebra B ι →ₐ[B] T) (hT : Function.Bijective (algebraMap B T)) :
    Function.Bijective f := by
  have hs := torus_empty_surj B ι
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · obtain ⟨a, rfl⟩ := hs x
    obtain ⟨b, rfl⟩ := hs y
    rw [f.commutes, f.commutes] at h
    rw [hT.1 h]
  · obtain ⟨a, rfl⟩ := hT.2 z
    exact ⟨algebraMap _ _ a, f.commutes a⟩

/-- Degenerate: the zero ring (the empty formal scheme) is very small, for every `p` and `O`. -/
theorem isVerySmall_of_subsingleton (p : ℕ) (O R : Type) [CommRing O] [CommRing R]
    [Algebra O R] [Subsingleton R] : Algebra.IsVerySmall p O R := by
  have hT : ∀ n, Subsingleton (TensorProduct O (O ⧸ Ideal.span {(p : O) ^ n}) R) := fun n =>
    subsingleton_of_ringHom
      (Algebra.TensorProduct.includeRight : R →ₐ[O] TensorProduct O (O ⧸ _) R).toRingHom
  refine ⟨{ toIsHausdorff := inferInstance, toIsPrecomplete := inferInstance },
    ⟨0, fun i => i.elim0, fun n => ?_⟩, ⟨0, fun i => i.elim0, fun n => ?_⟩⟩
  · have := hT n
    exact etale_of_subsingleton _
  · have := hT n
    exact fun _ => ⟨0, Subsingleton.elim _ _⟩

/-- A `p`-adically complete `O` is very small over itself (`d = m = 0`). -/
theorem isVerySmall_self (p : ℕ) (O : Type) [CommRing O]
    [h : IsAdicComplete (Ideal.span {(p : O)}) O] : Algebra.IsVerySmall p O O := by
  have hB : ∀ n : ℕ, Function.Bijective (algebraMap (O ⧸ Ideal.span {(p : O) ^ n})
      (TensorProduct O (O ⧸ Ideal.span {(p : O) ^ n}) O)) := fun n => by
    have : ⇑(algebraMap (O ⧸ Ideal.span {(p : O) ^ n})
        (TensorProduct O (O ⧸ Ideal.span {(p : O) ^ n}) O)) =
        (Algebra.TensorProduct.rid O (O ⧸ Ideal.span {(p : O) ^ n})
          (O ⧸ Ideal.span {(p : O) ^ n})).symm := by
      funext b
      simp [Algebra.TensorProduct.algebraMap_apply]
    rw [this]
    exact AlgEquiv.bijective _
  refine ⟨h, ⟨0, fun i => i.elim0, fun n => RingHom.Etale.of_bijective ?_⟩,
    ⟨0, fun i => i.elim0, fun n => ?_⟩⟩
  · unfold TorusAlgebra.chartModPow
    exact bij_of_empty _ (hB n)
  · unfold TorusAlgebra.chartModPow
    exact (bij_of_empty _ (hB n)).2

/-- `𝔽_p` over `ℤ_[p]` (through `ℤ_[p] → 𝔽_p`) is not very small, though it is `p`-adically
complete and a closed immersion with `m = 0`: no chart `(ℤ/p²)[T^{±1}] → 𝔽_p` is étale, since `𝔽_p`
is not flat over `ℤ/p²`. Only the field `small` excludes it. -/
theorem not_isVerySmall_zmod (p : ℕ) [Fact p.Prime] :
    letI := (PadicInt.toZMod (p := p)).toAlgebra
    ¬ Algebra.IsVerySmall p ℤ_[p] (ZMod p) := by
  let _ := (PadicInt.toZMod (p := p)).toAlgebra
  rintro ⟨-, ⟨d, t, ht⟩, -⟩
  let I : Ideal ℤ_[p] := Ideal.span {(p : ℤ_[p]) ^ 2}
  have hflat : (algebraMap (ℤ_[p] ⧸ I) ((ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p)).Flat := by
    have h1 : (algebraMap (ℤ_[p] ⧸ I) (TorusAlgebra (ℤ_[p] ⧸ I) (Fin d))).Flat := by
      have : Module.Free (ℤ_[p] ⧸ I) (TorusAlgebra (ℤ_[p] ⧸ I) (Fin d)) :=
        .of_basis (AddMonoidAlgebra.basis _ _)
      exact RingHom.flat_algebraMap_iff.2 inferInstance
    have e := (TorusAlgebra.lift (A := ℤ_[p] ⧸ I) fun i => Units.map
      (Algebra.TensorProduct.includeRight :
        ZMod p →ₐ[ℤ_[p]] (ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p).toMonoidHom (t i)).comp_algebraMap
    rw [← e]
    exact h1.comp (RingHom.Etale.iff_flat_and_formallyUnramified.1 (ht 2)).1
  rw [RingHom.flat_algebraMap_iff] at hflat
  have hpT : (p : (ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p) = 0 := by
    rw [← map_natCast (Algebra.TensorProduct.includeRight :
      ZMod p →ₐ[ℤ_[p]] (ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p), ZMod.natCast_self, map_zero]
  have hps : ∀ y : (ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p, (p : ℤ_[p] ⧸ I) • y = 0 := fun y => by
    rw [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, hpT, zero_mul]
  have hrel : ∑ _i : Fin 1, (p : ℤ_[p] ⧸ I) • (1 : (ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p) = 0 := by
    simp only [Finset.univ_unique, Finset.sum_singleton, hps]
  obtain ⟨k, a, y, hx, ha⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero hrel
  have h10 : (1 : (ℤ_[p] ⧸ I) ⊗[ℤ_[p]] ZMod p) = 0 := by
    refine (hx 0).trans (Finset.sum_eq_zero fun j _ => ?_)
    have hj : (p : ℤ_[p] ⧸ I) * a 0 j = 0 := by simpa using ha j
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (a 0 j)
    rw [← hb, ← map_natCast (Ideal.Quotient.mk I), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton'] at hj
    obtain ⟨c, hc⟩ := hj
    have hp0 : (p : ℤ_[p]) ≠ 0 := Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero
    have hbc : b = c * p := mul_left_cancel₀ hp0 (by rw [← hc]; ring)
    rw [← hb, hbc, map_mul, map_natCast, mul_comm, mul_smul, hps]
  let q : (ℤ_[p] ⧸ I) →ₐ[ℤ_[p]] ZMod p :=
    Ideal.Quotient.liftₐ I (Algebra.ofId ℤ_[p] (ZMod p)) fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      simp [RingHom.algebraMap_toAlgebra]
  have := congrArg (Algebra.TensorProduct.lift q (AlgHom.id ℤ_[p] (ZMod p))
    fun _ _ => Commute.all _ _) h10
  rw [map_one, map_zero] at this
  exact one_ne_zero this

/-- `ℤ_[2] × ℤ_[2]` over `ℤ_[2]` is not very small at `p = 2`, though it is complete and has the
étale chart `d = 0`: every unit of `ℤ_[2]` is `1` mod `2`, so no chart `𝔽_2[T^{±1}] → 𝔽_2 × 𝔽_2`
by units is onto (units cannot separate two points meeting mod `p`). Only `closedEmbedding`
excludes it. -/
theorem not_isVerySmall_prod : ¬ Algebra.IsVerySmall 2 ℤ_[2] (ℤ_[2] × ℤ_[2]) := by
  rintro ⟨-, -, ⟨m, t, ht⟩⟩
  let _ := (PadicInt.toZMod (p := 2)).toAlgebra
  let I : Ideal ℤ_[2] := Ideal.span {((2 : ℕ) : ℤ_[2]) ^ 1}
  let q : (ℤ_[2] ⧸ I) →ₐ[ℤ_[2]] ZMod 2 :=
    Ideal.Quotient.liftₐ I (Algebra.ofId ℤ_[2] (ZMod 2)) fun x hx => by
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hx
      simp only [Algebra.ofId_apply, RingHom.algebraMap_toAlgebra, map_mul, map_natCast,
        ZMod.natCast_self, pow_one, mul_zero]
  let π : (ℤ_[2] × ℤ_[2] →ₐ[ℤ_[2]] ℤ_[2]) →
      ((ℤ_[2] ⧸ I) ⊗[ℤ_[2]] (ℤ_[2] × ℤ_[2]) →ₐ[ℤ_[2]] ZMod 2) := fun r =>
    Algebra.TensorProduct.lift q ((Algebra.ofId ℤ_[2] (ZMod 2)).comp r) fun _ _ => Commute.all _ _
  have hunit : ∀ x : ZMod 2, IsUnit x → x = 1 := by
    intro x hx
    fin_cases x
    · exact absurd hx not_isUnit_zero
    · rfl
  have key : (π (AlgHom.fst ℤ_[2] ℤ_[2] ℤ_[2])).toRingHom.comp
      (TorusAlgebra.chartModPow 2 ℤ_[2] t 1) =
      (π (AlgHom.snd ℤ_[2] ℤ_[2] ℤ_[2])).toRingHom.comp (TorusAlgebra.chartModPow 2 ℤ_[2] t 1) := by
    refine AddMonoidAlgebra.ringHom_ext (fun b => ?_) (fun g => ?_)
    · have hb : (AddMonoidAlgebra.single 0 b : TorusAlgebra (ℤ_[2] ⧸ I) (Fin m)) =
          algebraMap (ℤ_[2] ⧸ I) _ b := rfl
      simp only [RingHom.comp_apply, hb, TorusAlgebra.chartModPow, AlgHom.toRingHom_eq_coe,
        RingHom.coe_coe]
      erw [AlgHom.commutes]
      simp only [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self,
        RingHom.id_apply, π, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
    · have hg : IsUnit (AddMonoidAlgebra.single g 1 : TorusAlgebra (ℤ_[2] ⧸ I) (Fin m)) :=
        IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (-g) 1) (by
          rw [AddMonoidAlgebra.single_mul_single, add_neg_cancel, mul_one,
            AddMonoidAlgebra.one_def])
      rw [hunit _ (hg.map _), hunit _ (hg.map _)]
  have hall : ∀ z, π (AlgHom.fst ℤ_[2] ℤ_[2] ℤ_[2]) z = π (AlgHom.snd ℤ_[2] ℤ_[2] ℤ_[2]) z :=
    fun z => by
      obtain ⟨w, rfl⟩ := ht 1 z
      exact DFunLike.congr_fun key w
  have := hall (1 ⊗ₜ (1, 0))
  simp only [π, Algebra.TensorProduct.lift_tmul, map_one, AlgHom.comp_apply, AlgHom.fst_apply,
    AlgHom.snd_apply, map_zero, one_mul] at this
  exact one_ne_zero this

/-- The chart map sends the variable `x_s` to the unit `u_s` (not to its inverse). -/
theorem lift_X {A R : Type*} [CommRing A] [CommRing R] [Algebra A R] {σ : Type*}
    (u : σ → Rˣ) (s : σ) : TorusAlgebra.lift (A := A) u (TorusAlgebra.X s) = u s := by
  simp [TorusAlgebra.lift, TorusAlgebra.X, Finsupp.prodChar]

/-- The variables of `S_Σ` are units (it is a Laurent, not a polynomial, ring). -/
theorem isUnit_X {A : Type*} [CommRing A] {σ : Type*} (s : σ) :
    IsUnit (TorusAlgebra.X (A := A) s) :=
  IsUnit.of_mul_eq_one (AddMonoidAlgebra.single (Finsupp.single s (-1)) 1) (by
    rw [TorusAlgebra.X, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add, add_neg_cancel,
      Finsupp.single_zero, mul_one, AddMonoidAlgebra.one_def])

/-- The exponent `1/2 ∈ ℤ[1/2]`. -/
def half : Exponents 2 := ⟨((2 : ℕ) : ℚ)⁻¹, Subring.subset_closure (Set.mem_singleton _)⟩

/-- `x_s^{1/2}` is a square root of `x_s` in `S_∞,Σ` for `p = 2`. -/
theorem monomial_half_sq {A : Type*} [CommRing A] {σ : Type*} (s : σ) :
    monomial (A := A) 2 s half ^ 2 = monomial 2 s 1 := by
  have h : half + half = 1 := Subtype.ext (by norm_num [half])
  rw [monomial, monomial, AddMonoidAlgebra.single_pow, one_pow, two_nsmul, ← Finsupp.single_add, h]

/-- The exponent law `x_s^a x_s^b = x_s^{a+b}` for `a, b ∈ ℤ[1/p]`. -/
theorem monomial_mul {A : Type*} [CommRing A] {σ : Type*} (p : ℕ) (s : σ) (a b : Exponents p) :
    monomial (A := A) p s a * monomial p s b = monomial p s (a + b) := by
  rw [monomial, monomial, monomial, AddMonoidAlgebra.single_mul_single, ← Finsupp.single_add,
    mul_one]

/-- `R_∞,Σ` is `p`-adically complete. -/
theorem perfectoidCover_isAdicComplete (A : Type*) [CommRing A] (σ : Type*) (p : ℕ) (R : Type*)
    [CommRing R] [Algebra (TorusAlgebra A σ) R] :
    IsAdicComplete (Ideal.span {(p : PerfectoidCover.normalization A σ p R)})
      (PerfectoidCover A σ p R) :=
  AdicCompletion.isAdicComplete (Submodule.fg_span_singleton _)

/-- The `p`-power roots `x_s^{k/p^n}` lie in the normalization of `R` in
`(R ⊗_{S_Σ} S_∞,Σ)[1/p]`. -/
theorem root_mem_normalization {A σ : Type} [CommRing A] (p : ℕ) [Fact p.Prime] (R : Type)
    [CommRing R] [Algebra (TorusAlgebra A σ) R] (s : σ) (n : ℕ) (k : ℤ) :
    (Localization.mk ((1 : R) ⊗ₜ[TorusAlgebra A σ] monomial p s ((k : Exponents p) *
        (⟨(p : ℚ)⁻¹, Subring.subset_closure rfl⟩ : Exponents p) ^ n)) 1 :
      Localization.Away (p : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p))) ∈
        PerfectoidCover.normalization A σ p R :=
  (PerfectoidCover.root A σ p R s n (.ofAdd k)).2

/-- Degenerate: the cover of the zero ring is zero. -/
theorem perfectoidCover_punit (A σ : Type) [CommRing A] (p : ℕ) :
    Subsingleton (PerfectoidCover A σ p PUnit.{1}) := by
  have hT : Subsingleton
      (TensorProduct (TorusAlgebra A σ) PUnit.{1} (PerfectoidTorusAlgebra A σ p)) :=
    subsingleton_of_ringHom (Algebra.TensorProduct.includeLeft (R := TorusAlgebra A σ)
      (S := TorusAlgebra A σ) (A := PUnit.{1}) (B := PerfectoidTorusAlgebra A σ p)).toRingHom
  have hL : Subsingleton (Localization.Away
      (p : TensorProduct (TorusAlgebra A σ) PUnit.{1} (PerfectoidTorusAlgebra A σ p))) :=
    inferInstance
  have : Subsingleton (PerfectoidCover.normalization A σ p PUnit.{1}) :=
    ⟨fun a b => Subtype.ext (hL.elim _ _)⟩
  unfold PerfectoidCover AdicCompletion
  exact Subtype.val_injective.subsingleton

/-- The map `S_Σ → A_inf(R_∞,Σ)` sends `x_s` to the Teichmüller lift `[u_s^♭]`. -/
theorem toAinf_X {A σ : Type} [CommRing A] (p : ℕ) [Fact p.Prime] (R : Type) [CommRing R]
    [Algebra (TorusAlgebra A σ) R] [Fact (¬ IsUnit (p : PerfectoidCover A σ p R))]
    [Algebra A (WittVector p (PreTilt (PerfectoidCover A σ p R) p))] (s : σ) :
    PerfectoidCover.toAinf A σ p R (TorusAlgebra.X s) =
      WittVector.teichmuller p (PerfectoidCover.flat A σ p R s (.ofAdd 1)) :=
  lift_X _ s

/-- The topology on `ℤ_p(1)(O)` is at least pointwise with `Oˣ` discrete: each evaluation fibre
`{f | f(x) = u}` is open (false for the indiscrete topology). -/
theorem isOpen_setOf_apply_eq {O : Type*} [CommRing O] (p : ℕ)
    (x : Multiplicative (Exponents p ⧸ (Int.castAddHom (Exponents p)).range)) (u : Oˣ) :
    IsOpen {f : Units.pAdicTateModule O p | f x = u} := by
  letI : TopologicalSpace Oˣ := ⊥
  exact isOpen_induced ((continuous_apply (A := fun _ => Oˣ) x).isOpen_preimage ({u} : Set Oˣ)
    (@isOpen_discrete Oˣ ⊥ ⟨rfl⟩ {u}))

/-- `Γ = ∏ ℤ_p(1)` is a topological group. -/
theorem perfectoidTorusGroup_isTopologicalGroup (O : Type*) [CommRing O] (p : ℕ) (σ : Type*) :
    IsTopologicalGroup (PerfectoidTorusGroup O p σ) :=
  inferInstance

/-- The `Γ`-action on `S_Σ` is the restriction of the action on `S_∞,Σ` along `S_Σ → S_∞,Σ`. -/
theorem toPerfectoid_torusAction {A σ O : Type*} [CommRing A] [CommRing O] (p : ℕ)
    (τ : Units.pAdicTateModule O p →* (Multiplicative (Exponents p) →* Aˣ))
    (γ : PerfectoidTorusGroup O p σ) (x : TorusAlgebra A σ) :
    TorusAlgebra.toPerfectoid p (TorusAlgebra.torusAction p τ γ x) =
      torusAction p τ γ (TorusAlgebra.toPerfectoid p x) := by
  have h : (TorusAlgebra.toPerfectoid p).comp (TorusAlgebra.torusAction p τ γ) =
      (torusAction p τ γ).comp (TorusAlgebra.toPerfectoid (A := A) (σ := σ) p) :=
    AddMonoidAlgebra.algHom_ext (fun g => by
      simp [TorusAlgebra.torusAction, torusAction, twist, TorusAlgebra.toPerfectoid,
        Finsupp.prodChar, Finsupp.sum_mapRange_index, Function.comp_def])
      (Subsingleton.elim _ _)
  exact DFunLike.congr_fun h x

/-- A family of characters acts on `x_s^k` through `χ_s(k)`. -/
theorem twist_monomial {A : Type*} [CommRing A] {σ : Type*} (p : ℕ)
    (χ : σ → Multiplicative (Exponents p) →* Aˣ) (s : σ) (k : Exponents p) :
    twist A σ p χ (monomial p s k) = ((χ s (.ofAdd k) : Aˣ) : A) • monomial p s k := by
  simp [twist, monomial, Finsupp.prodChar]

/-- The generator `γ_s` multiplies `x_s^k` by `τ(ε)(k)`. -/
theorem torusAction_generator_self {A : Type*} [CommRing A] {σ : Type*} [DecidableEq σ] (p : ℕ)
    {O : Type*} [CommRing O] (τ : Units.pAdicTateModule O p →* (Multiplicative (Exponents p) →* Aˣ))
    (ε : Units.pAdicTateModule O p) (s : σ) (k : Exponents p) :
    torusAction p τ (PerfectoidTorusGroup.generator ε s) (monomial p s k) =
      ((τ ε (.ofAdd k) : Aˣ) : A) • monomial p s k := by
  rw [torusAction, MonoidHom.comp_apply, twist_monomial]
  simp [PerfectoidTorusGroup.generator]

/-- The generator `γ_s` fixes `x_t^k` for `t ≠ s`. -/
theorem torusAction_generator_ne {A : Type*} [CommRing A] {σ : Type*} [DecidableEq σ] (p : ℕ)
    {O : Type*} [CommRing O] (τ : Units.pAdicTateModule O p →* (Multiplicative (Exponents p) →* Aˣ))
    (ε : Units.pAdicTateModule O p) {s t : σ} (h : t ≠ s) (k : Exponents p) :
    torusAction p τ (PerfectoidTorusGroup.generator ε s) (monomial p t k) = monomial p t k := by
  rw [torusAction, MonoidHom.comp_apply, twist_monomial]
  simp [PerfectoidTorusGroup.generator, Pi.mulSingle_eq_of_ne h]

/-- `γ ∈ Γ` acts on the root `1 ⊗ x_s^{a/p^n} ∈ N` by the scalar `τ(γ_s)(a/p^n)` (the torus
action carried to the normalization `N` of `R` in `(R ⊗_{S_Σ} S_∞,Σ)[1/p]`). -/
theorem normalizationAction_root {A σ O : Type} [CommRing A] [CommRing O] {p : ℕ}
    [Fact p.Prime] {R : Type} [CommRing R] [Algebra (TorusAlgebra A σ) R]
    (τ : Units.pAdicTateModule O p →* (Multiplicative (Exponents p) →* Aˣ))
    (hτ : ∀ ε (n : ℤ), τ ε (.ofAdd (n : Exponents p)) = 1) (γ : PerfectoidTorusGroup O p σ)
    (s : σ) (n : ℕ) (a : ℤ) :
    (PerfectoidCover.normalizationAction τ hτ γ (PerfectoidCover.root A σ p R s n (.ofAdd a)) :
      Localization.Away (p : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p))) =
      Localization.mk ((1 : R) ⊗ₜ[TorusAlgebra A σ]
        (((τ (γ s) (.ofAdd ((a : Exponents p) *
          (⟨(p : ℚ)⁻¹, Subring.subset_closure rfl⟩ : Exponents p) ^ n)) : Aˣ) : A) •
          monomial p s ((a : Exponents p) *
            (⟨(p : ℚ)⁻¹, Subring.subset_closure rfl⟩ : Exponents p) ^ n))) 1 := by
  have e : torusAction p τ γ (monomial p s ((a : Exponents p) *
      (⟨(p : ℚ)⁻¹, Subring.subset_closure rfl⟩ : Exponents p) ^ n)) =
      ((τ (γ s) (.ofAdd ((a : Exponents p) *
        (⟨(p : ℚ)⁻¹, Subring.subset_closure rfl⟩ : Exponents p) ^ n)) : Aˣ) : A) •
        monomial p s ((a : Exponents p) *
          (⟨(p : ℚ)⁻¹, Subring.subset_closure rfl⟩ : Exponents p) ^ n) := by
    rw [torusAction, MonoidHom.comp_apply]
    simp [twist, monomial, Finsupp.prodChar]
  show PerfectoidCover.localizationAction τ hτ γ (Localization.mk _ 1) = _
  have key : ∀ t : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p),
      PerfectoidCover.localizationAction τ hτ γ (Localization.mk t 1) =
        Localization.mk (Algebra.TensorProduct.map (AlgHom.id R R)
          (PerfectoidCover.torusActionLinear τ hτ γ) t) 1 := fun t =>
    IsLocalization.map_eq
      (M := Submonoid.powers
        (p : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p)))
      (T := Submonoid.powers
        (p : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p)))
      (S := Localization.Away
        (p : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p)))
      (Q := Localization.Away
        (p : TensorProduct (TorusAlgebra A σ) R (PerfectoidTorusAlgebra A σ p)))
      (hy := Submonoid.powers_le.2 ⟨1, (pow_one _).trans (map_natCast
        (Algebra.TensorProduct.map (AlgHom.id R R)
          (PerfectoidCover.torusActionLinear τ hτ γ)).toRingHom p).symm⟩) t
  exact (key _).trans (congrArg (fun t => Localization.mk t 1)
    ((Algebra.TensorProduct.map_tmul _ _ _ _).trans (congrArg _ e)))

/-- Level `n` of `completionMap x ψ` on `x`-adic limits of elements of `N` is `ψ` mod `x^n`. -/
theorem evalₐ_completionMap_of {R N : Type*} [CommRing R] [CommRing N] [Algebra R N] (x : N)
    (ψ : N →ₐ[R] N) (hψ : ψ x = x) (n : ℕ) (y : N) :
    AdicCompletion.evalₐ _ n (PerfectoidCover.completionMap x ψ hψ (AdicCompletion.of _ _ y)) =
      Ideal.Quotient.mk _ (ψ y) := by
  have hI : ∀ n, Ideal.span {x} ^ n ≤ (Ideal.span {x} ^ n).comap ψ := fun n =>
    Ideal.map_le_iff_le_comap.1 (le_of_eq (by
      rw [Ideal.map_pow, Ideal.map_span, Set.image_singleton, hψ]))
  rw [PerfectoidCover.completionMap, AdicCompletion.evalₐ_liftAlgHom]
  · rfl
  · intro m k hmk
    refine AlgHom.ext fun w => ?_
    obtain ⟨c, rfl⟩ := AdicCompletion.mk_surjective _ N w
    have h := SModEq.sub_mem.1 (c.2 hmk).symm
    rw [smul_eq_mul, Ideal.mul_top] at h
    have h' := hI m h
    rw [Ideal.mem_comap, map_sub] at h'
    simp only [AlgHom.coe_comp, Function.comp_apply, AlgHom.coe_restrictScalars',
      AdicCompletion.evalₐ_mk, Ideal.quotient_map_mkₐ, Ideal.Quotient.factorₐ_apply,
      Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.factor_mk, Ideal.Quotient.eq]
    exact h'

/-- The `Γ`-action on `R_∞,Σ` extends the action on `N`: `γ (ι x) = ι (γ x)` for the canonical
map `ι : N → R_∞,Σ`. -/
theorem coverAction_of {A σ O : Type*} [CommRing A] [CommRing O] {p : ℕ} {R : Type*}
    [CommRing R] [Algebra (TorusAlgebra A σ) R]
    (τ : Units.pAdicTateModule O p →* (Multiplicative (Exponents p) →* Aˣ))
    (hτ : ∀ ε (n : ℤ), τ ε (.ofAdd (n : Exponents p)) = 1) (γ : PerfectoidTorusGroup O p σ)
    (x : PerfectoidCover.normalization A σ p R) :
    PerfectoidCover.coverAction (A := A) (σ := σ) (p := p) (R := R) τ hτ γ
        (AdicCompletion.of _ _ x) =
      AdicCompletion.of _ _ (PerfectoidCover.normalizationAction τ hτ γ x) :=
  AdicCompletion.ext_evalₐ fun n =>
    (evalₐ_completionMap_of _ _ (map_natCast _ p) n x).trans (AdicCompletion.evalₐ_of _ n _).symm

/-- Degenerate: with `Σ = ∅`, `Lie Γ` is trivial. -/
theorem lie_pempty (O : Type*) [CommRing O] (p : ℕ) :
    Subsingleton (PerfectoidTorusGroup.Lie O p PEmpty) :=
  ⟨fun a b => Additive.toMul.injective (funext fun i => i.elim)⟩

/-- `exp` sends the additive generator `γ_s ∈ Lie Γ` to `γ_s ∈ Γ` (not to `γ_s⁻¹`). -/
theorem exp_generator {O σ : Type*} [CommRing O] {p : ℕ} [DecidableEq σ]
    (ε : Units.pAdicTateModule O p) (s : σ) :
    PerfectoidTorusGroup.exp (.ofAdd (Additive.ofMul (PerfectoidTorusGroup.generator ε s))) =
      PerfectoidTorusGroup.generator ε s :=
  rfl

/-- `γ_s ≠ 1` in `Γ` when `ε ≠ 1`. -/
theorem generator_ne_one {O σ : Type*} [CommRing O] {p : ℕ} [DecidableEq σ]
    {ε : Units.pAdicTateModule O p} (hε : ε ≠ 1) (s : σ) :
    PerfectoidTorusGroup.generator ε s ≠ 1 := fun h =>
  hε (by simpa [PerfectoidTorusGroup.generator] using congrFun h s)

/-- `n ∈ ℤ^d` acts on `U_j^k` by `χ^{n_j}(k)`. -/
theorem latticeRep_monomial {A : Type*} [CommRing A] (p : ℕ)
    (χ : Multiplicative (Exponents p) →* Aˣ) (d : ℕ) (n : Multiplicative (Fin d → ℤ)) (j : Fin d)
    (k : Exponents p) :
    latticeRep p χ d (ULift.up n) (monomial p j k) =
      (((χ ^ (n.toAdd j)) (.ofAdd k) : Aˣ) : A) • monomial p j k := by
  show twist A (Fin d) p (fun i => χ ^ (n.toAdd i)) (monomial p j k) = _
  rw [twist_monomial]

/-- The basis vector `e_i ∈ ℤ^d` fixes `U_j^k` for `j ≠ i`. -/
theorem latticeRep_single_ne {A : Type*} [CommRing A] (p : ℕ)
    (χ : Multiplicative (Exponents p) →* Aˣ) (d : ℕ) {i j : Fin d} (hji : j ≠ i)
    (k : Exponents p) :
    latticeRep p χ d (ULift.up (.ofAdd (Pi.single i 1))) (monomial p j k) = monomial p j k := by
  rw [latticeRep_monomial]
  simp [Pi.single_eq_of_ne hji]

/-- The degree-0 differential of `D`: `(d⁰ v)(g) = g·v - v`. -/
theorem latticeCochains_d_zero {A : Type} [CommRing A] (p : ℕ)
    (χ : Multiplicative (Exponents p) →* Aˣ) (d : ℕ) (v : PerfectoidTorusAlgebra A (Fin d) p)
    (g : ULift (Multiplicative (Fin d → ℤ))) :
    ((latticeCochains p χ d).d 0 1).hom (fun _ => v) (fun _ => g) = latticeRep p χ d g v - v := by
  unfold latticeCochains
  rw [groupCohomology.inhomogeneousCochains.d_def,
    inhomogeneousCochains.d_hom_apply]
  simp [sub_eq_add_neg]

end SmallAlgebraSanity
