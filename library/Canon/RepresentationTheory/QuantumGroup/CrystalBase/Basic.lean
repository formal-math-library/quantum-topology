import Canon.Crystal.CrystalBasis
import Canon.RepresentationTheory.QuantumGroup.CrystalBase.BaseRing
import Mathlib.RingTheory.QuotSMulTop


noncomputable section

namespace QuantumGroup

open Polynomial IsDedekindDomain

variable {k : Type*} [Field k]

theorem algebraMap_mem_crystalBaseRing (p : k[X]) :
    algebraMap k[X] (RatFunc k) p ∈ crystalBaseRing k := by
  rw [mem_crystalBaseRing_iff, HeightOneSpectrum.valuation_of_algebraMap]
  exact (idealX k).intValuation_le_one p

variable (k) in
def crystalBaseRingConst : k →+* crystalBaseRing k :=
  (RatFunc.C : k →+* RatFunc k).codRestrict (crystalBaseRing k) fun c => by
    rw [← RatFunc.algebraMap_C]
    exact algebraMap_mem_crystalBaseRing _

variable (k) in
def crystalBaseRingX : crystalBaseRing k :=
  ⟨RatFunc.X, by
    rw [← RatFunc.algebraMap_X]
    exact algebraMap_mem_crystalBaseRing X⟩

theorem exists_const_add_X_mul (f : crystalBaseRing k) :
    ∃ c : k, ∃ g : crystalBaseRing k, f = crystalBaseRingConst k c + crystalBaseRingX k * g := by
  obtain ⟨p, r, hr, hf⟩ := exists_div_of_mem_crystalBaseRing f.2
  obtain ⟨c, hc⟩ : ∃ c : k, c = p.eval 0 / r.eval 0 := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : X ∣ p - C c * r := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    simp [hc, div_mul_cancel₀ _ hr]
  refine ⟨c, ⟨_, div_mem_crystalBaseRing s r hr⟩, Subtype.ext ?_⟩
  have hr0 : algebraMap k[X] (RatFunc k) r ≠ 0 := by
    refine (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr ?_
    rintro rfl
    simp at hr
  have hp : p = C c * r + X * s := by rw [← hs]; ring
  change (f : RatFunc k) = RatFunc.C c + RatFunc.X * _
  rw [hf, hp, map_add, map_mul, map_mul, RatFunc.algebraMap_C, RatFunc.algebraMap_X]
  field_simp

variable {V : Type*} [AddCommGroup V] [Module (RatFunc k) V]

abbrev crystalReductionModule (L : Submodule (crystalBaseRing k) V) :
    Module k (QuotSMulTop (crystalBaseRingX k) L) :=
  Module.compHom _ (crystalBaseRingConst k)

/-- A crystal lattice of a module `M` over the quantum group `U_q(𝔤)` of a root datum `R`, over
`ℚ(q)`, at `q = 0`: the conditions that the definition of a crystal base `(L, B)` puts on `L`
alone.  Write `ẽ_i`, `f̃_i` for Kashiwara's operators of `M`, `M_ν` for its weight spaces and `A₀`
for the ring of the rational functions regular at `q = 0`.

* `L` is a free `A₀`-submodule of `M` with `ℚ(q) ⊗ L = M`; this is said by asking that `L` be the
  `A₀`-span of a `ℚ(q)`-basis of `M`.
* `L` is the sum of its parts `L ∩ M_ν`.
* `L` is stable under all `ẽ_i` and `f̃_i`.

The operators are `QuantumGroup.Uq.kashiwaraE` and `QuantumGroup.Uq.kashiwaraF`, and `M_ν` is
`QuantumGroup.weightSpace` for the torus of `R`, as in `QuantumGroup.IsCrystalBasis`.

See more: kashiwara-saito-geometric-crystal p.4
Convention: the lattice is taken at `q = 0`, as on the cited page; a source at `q = ∞` has `q⁻¹` for `q`. The source takes `M` integrable; the conditions are stated for every module. -/
structure IsCrystalLattice {I : Type*} {Λ : Type*} [AddCommGroup Λ] {C : CartanDatum I}
    (R : LatticeDatum C Λ) (M : Type*) [AddCommGroup M] [Module (RatFunc ℚ) M]
    [Module (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
    [IsScalarTower (RatFunc ℚ)
      (Uq (RatFunc ℚ) (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R) M]
    (L : Submodule Crystal.regularAtZero M) : Prop where
  /-- `L` is the `A₀`-span of a basis of `M` over `ℚ(q)`. -/
  lattice : ∃ S : Set M, LinearIndependent (RatFunc ℚ) (fun x : S => (x : M)) ∧
    Submodule.span (RatFunc ℚ) S = ⊤ ∧ L = Submodule.span Crystal.regularAtZero S
  /-- `L` is the sum of its parts in the weight spaces. -/
  weight_sum : L = ⨆ wt : Λ →+ ℤ, L ⊓
    (weightSpace (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M wt).restrictScalars
      Crystal.regularAtZero
  /-- `L` is stable under the operators `ẽ_i`. -/
  stable_e : ∀ i, ∀ x ∈ L,
    Uq.kashiwaraE (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x ∈ L
  /-- `L` is stable under the operators `f̃_i`. -/
  stable_f : ∀ i, ∀ x ∈ L,
    Uq.kashiwaraF (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero) R M i x ∈ L

end QuantumGroup
