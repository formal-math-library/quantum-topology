import Canon.RingTheory.Noetherian.Module
import Mathlib.Data.Rat.Lemmas
import Mathlib.RingTheory.DedekindDomain.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions

universe u

open IsDedekindDomain

namespace PadicInt.CompatibleSystem

variable (p : ℕ) [hp : Fact p.Prime]

/-- Helper (a fact about `ZMod` only): reduction `ℤ/ℓⁿ⁺¹ → ℤ/ℓⁿ` kills exactly `ℓⁿ · ℤ/ℓⁿ⁺¹`. -/
theorem zmod_castHom_eq_zero_iff (n : ℕ) (x : ZMod (p ^ (n + 1))) :
    ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n)) x = 0 ↔
      ∃ y : ZMod (p ^ (n + 1)), x = p ^ n • y := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  constructor
  · intro h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨k, hk⟩ := h
    exact ⟨k, by rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]⟩
  · rintro ⟨y, rfl⟩
    rw [map_nsmul, nsmul_eq_mul, ZMod.natCast_self, zero_mul]

/-- The system `Mₙ = ℤ/ℓⁿℤ` with the reduction maps. -/
noncomputable abbrev zmodSystem : CompatibleSystem.{0} p where
  obj n := ZMod (p ^ n)
  instAddCommGroup n := (inferInstance : AddCommGroup (ZMod (p ^ n)))
  instModule n := (inferInstance : Module (ZMod (p ^ n)) (ZMod (p ^ n)))
  finite n := by
    have : NeZero p := ⟨hp.out.ne_zero⟩
    show Finite (ZMod (p ^ n))
    infer_instance
  map n := (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom
  map_surjective n := ZMod.castHom_surjective (pow_dvd_pow p n.le_succ)
  map_eq_zero_iff n x := zmod_castHom_eq_zero_iff p n x

/-- Instance: the system `Mₙ = ℤ/2ⁿℤ` with the reduction maps `ℤ/2ⁿ⁺¹ → ℤ/2ⁿ` (`zmodSystem` at the
concrete prime `ℓ = 2`); it presents `ℤ_2` (`zmodSystem_limit_existsUnique`).
Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UP; Sharifi, Homological Algebra, Example 1.4.39; Sharifi, Abstract
Algebra, Example 9.4.37.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
noncomputable def zmodSystemTwo : CompatibleSystem.{0} 2 :=
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  zmodSystem 2

/-- There is a compatible system whose `n`-th term has exactly `ℓⁿ` elements (namely `ℤ/ℓⁿℤ`
with the reductions): condition (b) with kernel `ℓⁿMₙ₊₁` admits it, while kernel `ℓⁿ⁺¹Mₙ₊₁`
would force every term to be zero.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
theorem exists_card_obj_eq_pow : ∃ S : CompatibleSystem.{0} p, ∀ n, Nat.card (S.obj n) = p ^ n :=
  ⟨{ obj := fun n => ZMod (p ^ n)
     instAddCommGroup := fun n => (inferInstance : AddCommGroup (ZMod (p ^ n)))
     instModule := fun n => (inferInstance : Module (ZMod (p ^ n)) (ZMod (p ^ n)))
     finite := fun n => by
       have : NeZero p := ⟨hp.out.ne_zero⟩
       show Finite (ZMod (p ^ n))
       infer_instance
     map := fun n => (ZMod.castHom (pow_dvd_pow p n.le_succ) (ZMod (p ^ n))).toAddMonoidHom
     map_surjective := fun n => ZMod.castHom_surjective (pow_dvd_pow p n.le_succ)
     map_eq_zero_iff := fun n x => zmod_castHom_eq_zero_iff p n x },
    fun n => Nat.card_zmod _⟩

omit hp in
/-- Degenerate index: in every compatible system the term `M₀` is zero (it is a `ℤ/ℓ⁰ℤ = 0`
module), so indexing from `0` adds no information to a system indexed from `1`.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
theorem subsingleton_obj_zero (S : CompatibleSystem.{u} p) : Subsingleton (S.obj 0) := by
  have : Subsingleton (ZMod (p ^ 0)) := ZMod.subsingleton_iff.2 (pow_zero p)
  exact Module.subsingleton (ZMod (p ^ 0)) (S.obj 0)

/-- The system `ℤ/ℓⁿℤ` presents `ℤ_ℓ`: every compatible sequence `(xₙ)` in `lim ℤ/ℓⁿℤ`
is `(a mod ℓⁿ)ₙ` for exactly one `a ∈ ℤ_ℓ`.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
theorem zmodSystem_limit_existsUnique (x : ∀ n : ℕ, ZMod (p ^ n)) (hx : x ∈ (zmodSystem p).limit) :
    ∃! a : ℤ_[p], ∀ n, toZModPow n a = x n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hc : ∀ i, (((x (i + 1)).val : ℕ) : ZMod (p ^ i)) = x i := fun i => by
    rw [← ZMod.cast_eq_val]
    exact hx i
  have hi : ∀ i, (p : ℤ) ^ i ∣
      (fun j => ((x j).val : ℤ)) (i + 1) - (fun j => ((x j).val : ℤ)) i := fun i => by
    have h := (ZMod.intCast_eq_intCast_iff_dvd_sub ((x i).val : ℤ) ((x (i + 1)).val : ℤ)
      (p ^ i)).1 (by simp only [Int.cast_natCast, ZMod.natCast_zmod_val, hc i])
    simpa using h
  have hv : ∀ n, toZModPow n (ofIntSeq _
      (isCauSeq_padicNorm_of_pow_dvd_sub (fun j => ((x j).val : ℤ)) p hi)) = x n :=
    fun n => by
      rw [toZModPow_ofIntSeq_of_pow_dvd_sub (fun j => ((x j).val : ℤ)) p hi n]
      show (((x n).val : ℤ) : ZMod (p ^ n)) = x n
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact ⟨_, hv, fun b hb => ext_of_toZModPow.1 fun n => by rw [hb n, hv n]⟩

/-- Test, the other direction: the system `(M/ℓⁿM)` of `M = ℤ_ℓ` is `ℤ/ℓⁿℤ` termwise, in that its
`n`-th term `ℤ_ℓ/ℓⁿℤ_ℓ` has exactly `ℓⁿ` elements (a quotient by `ℓⁿ⁺¹M` would have `ℓⁿ⁺¹`).
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
theorem card_ofModule_padicInt_obj (n : ℕ) :
    Nat.card ((ofModule p ℤ_[p]).obj n) = p ^ n := by
  have : NeZero p := ⟨hp.out.ne_zero⟩
  show Nat.card (ℤ_[p] ⧸ (Ideal.span {(p : ℤ_[p]) ^ n}) • (⊤ : Submodule ℤ_[p] ℤ_[p])) = p ^ n
  rw [Ideal.smul_eq_mul, Ideal.mul_top, ← ker_toZModPow,
    Nat.card_congr (RingHom.quotientKerEquivOfSurjective
      (ZMod.ringHom_surjective (toZModPow n))).toEquiv, Nat.card_zmod]

omit hp in
/-- Every compatible system has the identity morphism (the family of identity maps), so morphisms
of systems exist.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
theorem exists_hom_app_eq_id (S : CompatibleSystem.{u} p) :
    ∃ f : Hom S S, ∀ n, f.app n = AddMonoidHom.id (S.obj n) :=
  ⟨⟨fun _ => AddMonoidHom.id _, fun _ _ => rfl⟩, fun _ => rfl⟩

/-- Non-instance: a family of additive maps that does not commute with the transition maps is not
a morphism. On `ℤ/ℓⁿℤ`, the identity on `ℤ/ℓ` together with zero on `ℤ/ℓ²` is not one, since
`f₂(1) = 1 ≠ 0` in `ℤ/ℓ`.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
theorem not_exists_hom_app_one_eq_id_app_two_eq_zero :
    ¬ ∃ f : Hom (zmodSystem p) (zmodSystem p), f.app 1 = AddMonoidHom.id _ ∧ f.app 2 = 0 := by
  rintro ⟨f, h1, h2⟩
  have h := f.comm 1 1
  rw [h1, h2] at h
  have : Fact (1 < p ^ 1) := ⟨by rw [pow_one]; exact hp.out.one_lt⟩
  simp at h

/-- Instance: multiplication by `2` on the system `ℤ/2ⁿℤ` (`zmodSystemTwo`), the morphism of
systems that the endomorphism `2 : ℤ_2 → ℤ_2` gives; it commutes with the reductions because they
are additive, and it is nonzero from `n = 2` on.
Original citation: Milne, Lectures on Étale Cohomology, §19.
See more: Stacks Project, Tag 03UP; Sharifi, Homological Algebra, Example 1.4.39; Sharifi, Abstract
Algebra, Example 9.4.37.
Catalogue: nt-def-presentation-of-a-finitely-generated-module-as-a-compatible. -/
noncomputable def zmodSystemTwoMulTwo : Hom zmodSystemTwo zmodSystemTwo where
  app n := 2 • AddMonoidHom.id _
  comm n x := by simp [map_nsmul]

end PadicInt.CompatibleSystem

namespace Module

/-- The prime `(2)` of `ℤ` as a point of the height-one spectrum. -/
def primeTwo : HeightOneSpectrum ℤ :=
  ⟨Ideal.span {2}, (Ideal.span_singleton_prime two_ne_zero).2 Int.prime_two, by simp⟩

/-- For `R = ℤ` and the finite group `M = ℤ/2 × ℤ/2` of order `4`, `|M|_ℤ = (4)`
(the annihilator `(2)` or the radical `(2)` would be wrong).
Catalogue: nt-not-order-ideal-m-r-of-a-finitely-generated-torsion-module-over. -/
theorem orderIdeal_zmod_two_prod : orderIdeal ℤ (ZMod 2 × ZMod 2) = Ideal.span {4} := by
  have h2 : ∀ y : ZMod 2 × ZMod 2, (2 : ℤ) • y = 0 := by
    decide
  have htors : IsTorsion ℤ (ZMod 2 × ZMod 2) := fun y =>
    ⟨⟨2, mem_nonZeroDivisors_of_ne_zero two_ne_zero⟩, h2 y⟩
  rw [orderIdeal, if_pos ⟨inferInstance, htors⟩, finprod_eq_single _ primeTwo]
  · have htop : primeTwo.asIdeal.primaryComponent (ZMod 2 × ZMod 2) = ⊤ := by
      refine eq_top_iff.2 fun y _ => ?_
      rw [Ideal.primaryComponent_mem]
      refine ⟨1, ?_⟩
      rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, ha⟩
      rw [pow_one] at ha
      have ha' : a ∈ Ideal.span ({2} : Set ℤ) := ha
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 ha'
      show (2 * k) • y = 0
      rw [mul_comm, mul_smul, h2, smul_zero]
    have hlen : length ℤ (ZMod 2 × ZMod 2) = 2 := by
      rw [length_eq_of_surjective (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2))),
        length_eq_finrank]
      simp [Module.finrank_prod]
    rw [htop, length_top, hlen]
    show Ideal.span {(2 : ℤ)} ^ (2 : ℕ∞).toNat = Ideal.span {4}
    rw [Ideal.span_singleton_pow]
    norm_num
  · intro v hv
    have hbot : v.asIdeal.primaryComponent (ZMod 2 × ZMod 2) = ⊥ := by
      have hc : IsCoprime v.asIdeal primeTwo.asIdeal :=
        Ideal.isCoprime_of_isMaximal fun h => hv (HeightOneSpectrum.ext h)
      refine eq_bot_iff.2 fun y hy => ?_
      rw [Ideal.primaryComponent_mem] at hy
      obtain ⟨n, hn⟩ := hy
      obtain ⟨i, hi, j, hj, hij⟩ := Ideal.isCoprime_iff_exists.1 (hc.pow_left (m := n))
      have hj' : j ∈ Ideal.span ({2} : Set ℤ) := hj
      obtain ⟨k, rfl⟩ := Ideal.mem_span_singleton.1 hj'
      rw [Submodule.mem_torsionBySet_iff] at hn
      have h1 : i • y = 0 := hn ⟨i, hi⟩
      rw [Submodule.mem_bot]
      calc y = (i + 2 * k) • y := by rw [hij, one_smul]
        _ = 0 := by rw [add_smul, h1, mul_comm, mul_smul, h2, smul_zero, add_zero]
    rw [hbot, length_bot]
    simp

/-- Off the domain: `ℤ` is not torsion over `ℤ`, so `|ℤ|_ℤ = 0`, the Fitting-ideal convention
(a definition without the torsion guard would give `|ℤ|_ℤ = ℤ`, as `ℤ` has no primary part).
Catalogue: nt-not-order-ideal-m-r-of-a-finitely-generated-torsion-module-over. -/
theorem orderIdeal_int : orderIdeal ℤ ℤ = ⊥ := by
  rw [orderIdeal, if_neg]
  rintro ⟨-, h⟩
  obtain ⟨⟨a, ha⟩, h1⟩ := @h 1
  have h0 : a = 0 := by simpa using h1
  exact nonZeroDivisors.ne_zero ha h0

/-- Degenerate case: the zero module has order ideal `R` (the empty product), over any
Dedekind domain.
Catalogue: nt-not-order-ideal-m-r-of-a-finitely-generated-torsion-module-over. -/
theorem orderIdeal_punit (R : Type*) [CommRing R] [IsDedekindDomain R] :
    orderIdeal R PUnit = ⊤ := by
  rw [orderIdeal, if_pos ⟨inferInstance, fun x => ⟨1, Subsingleton.elim _ _⟩⟩]
  simp only [length_eq_zero, ENat.toNat_zero, pow_zero, finprod_one]
  exact Ideal.one_eq_top

end Module

namespace IsFractionRing

/-- Degenerate case: a field is maximal (there is no ring strictly between `K` and `K`); the
source's notion does not exclude fields.
Catalogue: nt-def-maximal-ring-no-intermediate-subrings-to-the-fraction-field. -/
theorem isMaximalRing_self (K : Type*) [Field K] : IsMaximalRing K K :=
  fun _ => Or.inl (eq_bot_iff.2 fun x _ => Algebra.mem_bot.2 ⟨x, rfl⟩)

/-- Instance: `ℤ_p` is maximal in `ℚ_p` (a discrete valuation ring; a subring containing an
element of norm `> 1` contains all of `ℚ_p`).
Catalogue: nt-def-maximal-ring-no-intermediate-subrings-to-the-fraction-field. -/
theorem padicInt_isMaximalRing (p : ℕ) [Fact p.Prime] : IsMaximalRing ℤ_[p] ℚ_[p] := by
  intro B
  by_cases h : ∀ x ∈ B, ‖x‖ ≤ 1
  · exact Or.inl (eq_bot_iff.2 fun x hx =>
      Algebra.mem_bot.2 ⟨⟨x, h x hx⟩, PadicInt.algebraMap_apply _⟩)
  · simp only [not_forall, not_le] at h
    obtain ⟨x, hxB, hx⟩ := h
    have hx0 : x ≠ 0 := by
      rintro rfl
      rw [norm_zero] at hx
      linarith
    refine Or.inr (eq_top_iff.2 fun y _ => ?_)
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt ‖y‖ hx
    have hz : ‖y / x ^ n‖ ≤ 1 := by
      rw [norm_div, norm_pow, div_le_one₀ (pow_pos (norm_pos_iff.2 hx0) n)]
      exact hn.le
    have hy : algebraMap ℤ_[p] ℚ_[p] ⟨y / x ^ n, hz⟩ * x ^ n = y :=
      (congrArg (· * x ^ n) (PadicInt.algebraMap_apply _)).trans
        (div_mul_cancel₀ y (pow_ne_zero n hx0))
    rw [← hy]
    exact B.mul_mem (B.algebraMap_mem _) (B.pow_mem hxB n)

/-- The rationals with odd denominator (the ring `ℤ_(2)`), as a `ℤ`-subalgebra of `ℚ`. -/
def oddDenSubalgebra : Subalgebra ℤ ℚ where
  carrier := {q | Odd q.den}
  mul_mem' {a b} ha hb := (Odd.mul ha hb).of_dvd_nat (Rat.mul_den_dvd a b)
  add_mem' {a b} ha hb := (Odd.mul ha hb).of_dvd_nat (Rat.add_den_dvd a b)
  algebraMap_mem' n := by simp

/-- Non-instance: `ℤ` is not maximal in `ℚ`, since `ℤ ⊊ ℤ_(2) ⊊ ℚ` (`1/3 ∈ ℤ_(2) ∖ ℤ`,
`1/2 ∈ ℚ ∖ ℤ_(2)`).
Catalogue: nt-def-maximal-ring-no-intermediate-subrings-to-the-fraction-field. -/
theorem int_not_isMaximalRing : ¬ IsMaximalRing ℤ ℚ := by
  intro h
  rcases h oddDenSubalgebra with hB | hB
  · have h3 : (3 : ℚ)⁻¹ ∈ oddDenSubalgebra := by
      show Odd ((3 : ℚ)⁻¹).den
      rw [Rat.inv_ofNat_den]
      exact ⟨1, rfl⟩
    rw [hB, Algebra.mem_bot] at h3
    obtain ⟨n, hn⟩ := h3
    have hd := congrArg Rat.den hn
    rw [Rat.inv_ofNat_den] at hd
    simp at hd
  · have h2 : (2 : ℚ)⁻¹ ∈ oddDenSubalgebra := by
      rw [hB]
      exact Algebra.mem_top
    have h2' : Odd ((2 : ℚ)⁻¹).den := h2
    rw [Rat.inv_ofNat_den] at h2'
    exact absurd h2' (by decide)

end IsFractionRing
