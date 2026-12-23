import Mathlib.Algebra.Lie.Abelian
import Mathlib.Algebra.Lie.TensorProduct
import Mathlib.RingTheory.Nakayama
import Canon.Lie.RootLength.Sanity
import Canon.QuantumGroup.HadicDeformation
import Canon.QuantumGroup.HadicWeightRepBraiding.Sanity
import Canon.Lemmas.Lie.Sl2Chevalley
import Canon.Lemmas.Lie.Split.FiniteType
import Canon.Lemmas.QuantumGroup.CartanExamples
import Canon.Lemmas.LieAlgebra.Classification.ClassicalA

/-!
# Tests for deformations of modules of a Lie algebra to the h-adic quantum group

The fundamental representation of the h-adic quantum group of `sl₂` on `ℂ⟦X⟧²` is a deformation
of the defining module `ℂ²` of the Lie algebra `sl₂`, along the map that takes constant
coefficients, exactly when the form does not vanish on the fundamental weight, and it is then
the only one up to isomorphism; the zero map and the reduction with the two coordinates
exchanged are not reductions of it.  The form zero gives no quantum group at
all, and for `sl₃` and a form in which the simple roots are orthogonal the trivial
representation is no deformation.  The trivial representation is a deformation of the
trivial module of dimension one, and has no reduction to `ℂ²` or to the zero module.  The
module that a representation deforms is determined up to isomorphism.  For every deformation the
reduction vanishes exactly on `ħ M`, it carries weight vectors to weight vectors, a basis of `M`
reduces to a basis of `V`, so that the rank of `M` is the dimension of `V`; the square lengths
of the simple roots are not zero and symmetrise the matrix of the Chevalley generators, the
form has the Cartan matrix of the Lie algebra, the operators `E i` satisfy the quantum Serre
relations with the exponents `1 - a_ij`, and `K (α i)` is `q_i ^ (h i)`.  The condition on the form agrees with what the relation between
`E i` and `F i` and the reduction give on the weights of `V`, and it holds for half the form
induced by a symmetric invariant form of the Lie algebra, the form of the source.  When the
form is half a form `B'`, the quantum group is the one of the source, with `q = exp (ħ / 2)`
for `B'`, in the action of the operators `K μ` and in the relation between `E i` and `F j`; for
`sl₂` and the form in which the simple root has square length `2`, the operator `K` multiplies
the highest weight vector of the fundamental representation by `exp (ħ / 2)`.  The R-matrix
braiding of two deformations reduces to the flip of the two modules of the Lie algebra.  The
tensor square of every deformation of `ℂ²` has exactly one R-matrix braiding, the flip composed
with `R₀ Θ` in suitable coordinates, and it reduces to the flip of `ℂ² ⊗ ℂ²`.
-/

namespace QuantumGroup.HadicWeightRep

noncomputable section

open PowerSeries LieAlgebra CategoryTheory MonoidalCategory TensorProduct

/-! ### The fundamental representation for a datum of rank one -/

section RankOne

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]

/-- The operator `diag (q ^ c, q ^ (-c))` on `ℂ⟦X⟧²`. -/
def diagK (c : ℂ) : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) :=
  Matrix.toLin' !![(hadicPow c : ℂ⟦X⟧), 0; 0, (hadicPow (-c) : ℂ⟦X⟧)]

theorem diagK_apply (c : ℂ) (v : Fin 2 → ℂ⟦X⟧) :
    diagK c v = ![(hadicPow c : ℂ⟦X⟧) * v 0, (hadicPow (-c) : ℂ⟦X⟧) * v 1] := by
  ext i
  fin_cases i <;> simp [diagK, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The weight vectors of the operators `diag (ω x, -ω x)`: the first coordinate has weight `ω`
and the second has weight `-ω`. -/
theorem mem_weightSpace_fundH_comp (ω : Module.Dual ℂ 𝔥) {l : Module.Dual ℂ 𝔥}
    {v : Fin 2 → ℂ⟦X⟧} :
    v ∈ weightSpace (fun x => fundH (ω x)) l ↔ (v 0 = 0 ∨ l = ω) ∧ (v 1 = 0 ∨ l = -ω) := by
  rw [mem_weightSpace_iff]
  constructor
  · intro h
    constructor
    · by_cases hv : v 0 = 0
      · exact Or.inl hv
      · right
        refine LinearMap.ext fun x => ?_
        have h1 := congrFun (h x) 0
        rw [fundH_apply] at h1
        simp only [Matrix.cons_val_zero, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : (C (ω x) - C (l x)) * v 0 = 0 := by rw [sub_mul, h1, sub_self]
        have h3 := (mul_eq_zero.mp h2).resolve_right hv
        exact (PowerSeries.C_injective (sub_eq_zero.mp h3)).symm
    · by_cases hv : v 1 = 0
      · exact Or.inl hv
      · right
        refine LinearMap.ext fun x => ?_
        have h1 := congrFun (h x) 1
        rw [fundH_apply] at h1
        simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : (C (l x) + C (ω x)) * v 1 = 0 := by rw [add_mul, ← h1, neg_add_cancel]
        have h3 := (mul_eq_zero.mp h2).resolve_right hv
        rw [LinearMap.neg_apply]
        have h4 : (C (l x) : ℂ⟦X⟧) = C (-ω x) := by
          rw [map_neg]
          exact eq_neg_of_add_eq_zero_left h3
        exact PowerSeries.C_injective h4
  · rintro ⟨h0, h1⟩ x
    rw [fundH_apply]
    ext i
    fin_cases i
    · rcases h0 with h0 | h0
      · simp [h0]
      · simp [h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · simp [h1]

/-- The fundamental representation of the h-adic quantum group of a datum of rank one whose
simple root is twice a linear form `ω`, on `ℂ⟦X⟧²`: `H x` acts by `diag (ω x, -ω x)`, `E` sends
the second basis vector to the first, `F` the first to the second, and `K μ` acts by
`diag (q ^ (ω, μ), q ^ (-(ω, μ)))`. -/
def rankOneFund (ω : Module.Dual ℂ 𝔥) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : Unit → Module.Dual ℂ 𝔥) [IsCartanForm B α]
    (hα : ∀ i, α i = (2 : ℂ) • ω) :
    HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ 𝔥)) B α where
  M := Fin 2 → ℂ⟦X⟧
  H :=
    { toFun := fun x => fundH (ω x)
      map_add' := fun x y => LinearMap.ext fun v => funext fun i => by
        fin_cases i <;> simp [fundH_apply, add_mul, add_comm]
      map_smul' := fun c x => LinearMap.ext fun v => funext fun i => by
        fin_cases i <;> simp [fundH_apply, mul_assoc] }
  E := fun _ => fundE
  F := fun _ => fundF
  K := fun μ => diagK (pairing B ω μ)
  iSup_weightSpace := by
    refine eq_top_iff.mpr fun v _ => ?_
    have hv : v = ![v 0, 0] + ![0, v 1] := by
      funext i
      fin_cases i <;> simp
    rw [hv]
    refine Submodule.add_mem _ (Submodule.mem_iSup_of_mem ω ?_)
      (Submodule.mem_iSup_of_mem (-ω) ?_)
    · exact (mem_weightSpace_fundH_comp ω).mpr ⟨Or.inr rfl, Or.inl rfl⟩
    · exact (mem_weightSpace_fundH_comp ω).mpr ⟨Or.inl rfl, Or.inr rfl⟩
  mem_of_weightSpace_ne_bot := fun _ _ => AddSubgroup.mem_top _
  K_apply := by
    intro μ l v hv
    obtain ⟨h0, h1⟩ := (mem_weightSpace_fundH_comp ω).mp hv
    rw [diagK_apply]
    have hneg : pairing B (-ω) μ = -pairing B ω μ := by
      simp only [pairing, map_neg, LinearMap.neg_apply]
      ring
    funext i
    fin_cases i
    · rcases h0 with h0 | h0
      · simp [h0]
      · simp [h0]
    · rcases h1 with h1 | h1
      · simp [h1]
      · simp [h1, hneg]
  lie_H_E := by
    intro x i
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.coe_mk,
      AddHom.coe_mk, fundH_apply, fundE_apply, hα i, LinearMap.smul_apply, smul_eq_mul]
    have hC2 : (C : ℂ →+* ℂ⟦X⟧) 2 = 2 := map_ofNat C 2
    funext j
    fin_cases j
    · simp [hC2]
      ring
    · simp
  lie_H_F := by
    intro x i
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply,
      LinearMap.coe_mk, AddHom.coe_mk, LinearMap.neg_apply, fundH_apply, fundF_apply, hα i, smul_eq_mul]
    have hC2 : (C : ℂ →+* ℂ⟦X⟧) 2 = 2 := map_ofNat C 2
    funext j
    fin_cases j
    · simp
    · simp [hC2]
      ring
  lie_E_F := by
    intro i j
    rw [if_pos (Subsingleton.elim i j)]
    have hB : B (α i) (α i) / 2 = pairing B ω (α i) := by
      simp only [pairing, hα i, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hneg : pairing B ω (-α i) = -pairing B ω (α i) := by
      simp only [pairing, map_neg, LinearMap.neg_apply]
      ring
    refine LinearMap.ext fun v => ?_
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, fundE_apply,
      fundF_apply, diagK_apply, hB, hneg, neg_neg]
    funext k
    fin_cases k
    · simp
      ring
    · simp
      ring
  serre_E := fun i j hij => absurd (Subsingleton.elim i j) hij
  serre_F := fun i j hij => absurd (Subsingleton.elim i j) hij

end RankOne

/-! ### Properties of every deformation -/

section General

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSemisimple ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : LieSubalgebra ℂ g} {Λ : AddSubgroup (Module.Dual ℂ H)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)} {b : LieAlgebra.Basis ι H}
  [IsCartanForm B b.baseSupp] [Fact (∀ i, b.baseSupp i ∈ Λ)]
  {M : HadicWeightRep Λ B b.baseSupp} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}

/-- The reduction of a deformation vanishes exactly on `ħ M`. -/
theorem IsDeformation.apply_eq_zero_iff (h : IsDeformation b M V π) (m : M.M) :
    π m = 0 ↔ ∃ m', m = (X : ℂ⟦X⟧) • m' := by
  refine ⟨h.2.1 m, ?_⟩
  rintro ⟨m', rfl⟩
  rw [π.map_smulₛₗ, constantCoeff_X, zero_smul]

/-- The reduction of a deformation carries a vector of weight `l` of `M` to a vector of weight
`l` of `V`: an element `x` of the Cartan subalgebra multiplies it by `l x`. -/
theorem IsDeformation.lie_apply_of_mem_weightSpace (h : IsDeformation b M V π)
    {l : Module.Dual ℂ H} {m : M.M} (hm : m ∈ weightSpace M.H l) (x : H) :
    ⁅(x : g), π m⁆ = l x • π m := by
  rw [← h.2.2.1 x m, mem_weightSpace_iff.mp hm x, π.map_smulₛₗ, constantCoeff_C]

/-- A deformation has no weights that `V` does not have: every weight space of `M` contains a
vector with a reduction that is not zero, a weight vector of `V` of the same weight. -/
theorem IsDeformation.exists_ne_zero_of_weightSpace_ne_bot (h : IsDeformation b M V π)
    {l : Module.Dual ℂ H} (hl : weightSpace M.H l ≠ ⊥) :
    ∃ v : V, v ≠ 0 ∧ ∀ x : H, ⁅(x : g), v⁆ = l x • v := by
  by_contra hc
  push Not at hc
  refine hl (Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (Ideal.span {(X : ℂ⟦X⟧)})
    (weightSpace M.H l) (IsNoetherian.noetherian _) (fun m hm => ?_) ?_)
  · obtain ⟨m', rfl⟩ := h.2.1 m (by
      by_contra hne
      obtain ⟨x, hx⟩ := hc (π m) hne
      exact hx (h.lie_apply_of_mem_weightSpace hm x))
    refine Submodule.smul_mem_smul (Ideal.mem_span_singleton_self _) ?_
    refine mem_weightSpace_iff.mpr fun x =>
      smul_right_injective M.M (PowerSeries.X_ne_zero (R := ℂ)) ?_
    have h1 := mem_weightSpace_iff.mp hm x
    rw [map_smul] at h1
    change (X : ℂ⟦X⟧) • _ = (X : ℂ⟦X⟧) • (C (l x) • m')
    rw [h1, smul_comm]
  · rw [IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top, Ideal.span_le,
      Set.singleton_subset_iff, SetLike.mem_coe, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      PowerSeries.isUnit_iff_constantCoeff, constantCoeff_X]
    exact not_isUnit_zero

/-- The zero map is not the reduction of a deformation of a nonzero module. -/
theorem not_isDeformation_zero [Nontrivial V] : ¬ IsDeformation b M V 0 := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  obtain ⟨m, hm⟩ := h.1 v
  exact hv (hm.symm.trans (LinearMap.zero_apply m))

/-- If `E i` vanishes on a deformation of `V`, then `e i` acts by zero on `V`. -/
theorem IsDeformation.lie_e_eq_zero_of_E_eq_zero (h : IsDeformation b M V π) (i : ι)
    (hE : M.E i = 0) (v : V) : ⁅b.e i, v⁆ = 0 := by
  obtain ⟨m, rfl⟩ := h.1 v
  rw [← h.2.2.2.1 i m, hE, LinearMap.zero_apply, map_zero]

/-- A basis of a deformation `M` of `V` reduces to a basis of `V`. -/
theorem IsDeformation.exists_basis_apply_eq (h : IsDeformation b M V π) {κ : Type*} [Fintype κ]
    (u : Module.Basis κ ℂ⟦X⟧ M.M) : ∃ e : Module.Basis κ ℂ V, ∀ k, e k = π (u k) := by
  have hsum : ∀ c : κ → ℂ, ∑ k, c k • π (u k) = π (∑ k, C (c k) • u k) := by
    intro c
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [π.map_smulₛₗ, constantCoeff_C]
  have hli : LinearIndependent ℂ fun k => π (u k) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    rw [hsum c] at hc
    obtain ⟨m', hm'⟩ := h.2.1 _ hc
    have h1 := congrArg (fun m => constantCoeff (u.repr m k)) hm'
    have h2 : u.repr (∑ k, C (c k) • u k) k = C (c k) :=
      congrFun (u.repr_sum_self fun k => C (c k)) k
    simp only [h2, constantCoeff_C, map_smul, Finsupp.smul_apply, smul_eq_mul, map_mul,
      constantCoeff_X, zero_mul] at h1
    exact h1
  have hsp : ⊤ ≤ Submodule.span ℂ (Set.range fun k => π (u k)) := by
    intro v _
    obtain ⟨m, rfl⟩ := h.1 v
    rw [← u.sum_repr m, map_sum]
    refine Submodule.sum_mem _ fun k _ => ?_
    rw [π.map_smulₛₗ]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  exact ⟨Module.Basis.mk hli hsp, fun k => Module.Basis.mk_apply hli hsp k⟩

/-- The rank of a deformation `M` of `V` over `ℂ⟦X⟧` is the dimension of `V`. -/
theorem IsDeformation.finrank_eq (h : IsDeformation b M V π) :
    Module.finrank ℂ⟦X⟧ M.M = Module.finrank ℂ V := by
  obtain ⟨e, _⟩ := h.exists_basis_apply_eq (Module.Free.chooseBasis ℂ⟦X⟧ M.M)
  rw [Module.finrank_eq_card_basis (Module.Free.chooseBasis ℂ⟦X⟧ M.M),
    Module.finrank_eq_card_basis e]

/-- The series `q ^ c - q ^ (-c)` is `ħ` times a series with constant coefficient `2 c`. -/
theorem exists_hadicPow_sub_eq (c : ℂ) : ∃ s : ℂ⟦X⟧,
    (hadicPow c : ℂ⟦X⟧) - (hadicPow (-c) : ℂ⟦X⟧) = X * s ∧ constantCoeff s = 2 * c := by
  have hd : (X : ℂ⟦X⟧) ∣ (hadicPow c : ℂ⟦X⟧) - (hadicPow (-c) : ℂ⟦X⟧) := by
    rw [PowerSeries.X_dvd_iff, ← coeff_zero_eq_constantCoeff_apply, map_sub, coeff_hadicPow,
      coeff_hadicPow]
    simp
  obtain ⟨s, hs⟩ := hd
  refine ⟨s, hs, ?_⟩
  have h1 := congrArg (coeff 1) hs
  rw [map_sub, coeff_hadicPow, coeff_hadicPow, show (1 : ℕ) = 0 + 1 from rfl, coeff_succ_X_mul,
    coeff_zero_eq_constantCoeff_apply] at h1
  rw [← h1]
  simp
  ring

omit [LieModule ℂ g V] in
/-- The relation between `E i` and `F i` of the quantum group and the reduction give the last
condition of a deformation on the weights of `V`, whatever the form `B`: if a vector of weight
`l` has a nonzero reduction, then `(α_i, α_i) l(h_i) = 2 (l, α_i)`. -/
theorem form_mul_apply_coroot_smul_of_reduction
    (hH : ∀ (x : H) (m : M.M), π (M.H x m) = ⁅(x : g), π m⁆)
    (hE : ∀ i (m : M.M), π (M.E i m) = ⁅b.e i, π m⁆)
    (hF : ∀ i (m : M.M), π (M.F i m) = ⁅b.f i, π m⁆) (i : ι)
    {l : Module.Dual ℂ H} {m : M.M} (hm : m ∈ weightSpace M.H l) :
    (B (b.baseSupp i) (b.baseSupp i) * l (b.h' i)) • π m =
      (2 * pairing B l (b.baseSupp i)) • π m := by
  obtain ⟨s, hs, hs0⟩ := exists_hadicPow_sub_eq (B (b.baseSupp i) (b.baseSupp i) / 2)
  obtain ⟨t, ht, ht0⟩ := exists_hadicPow_sub_eq (pairing B l (b.baseSupp i))
  have hrel := congrArg (fun f => f m) (M.lie_E_F i i)
  rw [if_pos rfl] at hrel
  simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at hrel
  have hneg : pairing B l (-b.baseSupp i) = -pairing B l (b.baseSupp i) := by
    simp only [pairing, map_neg, LinearMap.neg_apply]
    ring
  rw [M.K_apply _ l m hm, M.K_apply _ l m hm, hneg, ← sub_smul, hs, ht, mul_smul, mul_smul]
    at hrel
  have hcancel : s • (M.E i (M.F i m) - M.F i (M.E i m)) = t • m := by
    have h0 := sub_eq_zero.mpr hrel
    rw [← smul_sub] at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left PowerSeries.X_ne_zero)
  have hπ := congrArg π hcancel
  rw [π.map_smulₛₗ, π.map_smulₛₗ, hs0, ht0, map_sub, hE, hF, hF, hE] at hπ
  have hh : ⁅b.e i, ⁅b.f i, π m⁆⁆ - ⁅b.f i, ⁅b.e i, π m⁆⁆ = l (b.h' i) • π m := by
    have h2 : ⁅((b.h' i : H) : g), π m⁆ = l (b.h' i) • π m := by
      rw [← hH (b.h' i) m, mem_weightSpace_iff.mp hm (b.h' i), π.map_smulₛₗ, constantCoeff_C]
    rw [← h2]
    have h1 := lie_lie (b.e i) (b.f i) (π m)
    rw [(b.sl2 i).lie_e_f] at h1
    exact h1.symm
  rw [hh, smul_smul] at hπ
  rw [← hπ]
  congr 1
  ring

/-- In a deformation the simple roots have square lengths that are not zero in the form of the
quantum group, so that no `q_i` is `1`. -/
theorem IsDeformation.form_ne_zero (h : IsDeformation b M V π) (i : ι) :
    B (b.baseSupp i) (b.baseSupp i) ≠ 0 :=
  (h.2.2.2.2.2 i).2.1

/-- A weight representation of the quantum group of a form in which a simple root has square
length zero is not a deformation of any module, along any map: for such a form the relation
between `E i` and `F i` of the quantum group says nothing. -/
theorem not_isDeformation_of_form_eq_zero {i : ι}
    (hB : B (b.baseSupp i) (b.baseSupp i) = 0) : ¬ IsDeformation b M V π :=
  fun h => h.form_ne_zero i hB

/-- In a deformation the form of the quantum group has the Cartan matrix of the Lie algebra:
`2 (α_j, α_i) / (α_i, α_i)` is the value of `α_j` at the generator `h i`, the entry of the
matrix of the Chevalley generators. -/
theorem IsDeformation.two_mul_pairing_div (h : IsDeformation b M V π) (i j : ι) :
    2 * pairing B (b.baseSupp j) (b.baseSupp i) / B (b.baseSupp i) (b.baseSupp i) = b.A j i := by
  rw [(h.2.2.2.2.2 i).2.2 (b.baseSupp j), b.baseSupp_apply_h']
  field_simp [h.form_ne_zero i]

/-- In a deformation the square lengths of the simple roots symmetrise the matrix of the
Chevalley generators, `(α_i, α_i) a_ji = (α_j, α_j) a_ij`: they are determined up to one scale
on each connected component of the Dynkin diagram, as for an invariant form. -/
theorem IsDeformation.form_mul_cartan_comm (h : IsDeformation b M V π) (i j : ι) :
    B (b.baseSupp i) (b.baseSupp i) * b.A j i = B (b.baseSupp j) (b.baseSupp j) * b.A i j := by
  have h1 := (h.2.2.2.2.2 i).2.2 (b.baseSupp j)
  have h2 := (h.2.2.2.2.2 j).2.2 (b.baseSupp i)
  rw [b.baseSupp_apply_h'] at h1 h2
  have hp : pairing B (b.baseSupp j) (b.baseSupp i) = pairing B (b.baseSupp i) (b.baseSupp j) := by
    simp only [pairing]
    ring
  rw [hp] at h1
  linear_combination 2 * h2 - 2 * h1

/-- In a deformation the operators `E i` satisfy the quantum Serre relations of the Lie algebra,
with the exponents `1 - a_ij` given by the matrix of the Chevalley generators. -/
theorem IsDeformation.qSerre_E (h : IsDeformation b M V π) {i j : ι} (hij : i ≠ j) (n : ℕ)
    (hn : (n : ℂ) = 1 - b.A j i) :
    qSerre ℂ⟦X⟧ (hadicPow (B (b.baseSupp i) (b.baseSupp i) / 2)) n (M.E i) (M.E j) = 0 := by
  refine M.serre_E i j hij n ?_
  have hp : pairing B (b.baseSupp i) (b.baseSupp j) = pairing B (b.baseSupp j) (b.baseSupp i) := by
    simp only [pairing]
    ring
  rw [hn, hp, ← h.two_mul_pairing_div i j]

/-- In a deformation the operator `K (α i)` is `q_i ^ (h i)`: it multiplies the vectors of
weight `l` by `q ^ ((α_i, α_i) / 2 * l(h_i))`. -/
theorem IsDeformation.K_apply (h : IsDeformation b M V π) (i : ι) {l : Module.Dual ℂ H}
    {v : M.M} (hv : v ∈ weightSpace M.H l) :
    M.K (b.baseSupp i) v =
      (hadicPow (B (b.baseSupp i) (b.baseSupp i) / 2 * l (b.h' i)) : ℂ⟦X⟧) • v := by
  rw [M.K_apply _ l v hv, (h.2.2.2.2.2 i).2.2 l]

end General

/-! ### The parameter of the source: half the form gives `q = exp (ħ / 2)` -/

section HalfForm

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B' : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm ((1 / 2 : ℂ) • B') α] [Fact (∀ i, α i ∈ Λ)]

/-- The series `q ^ (c / 2)` of the quantum group, `q = exp ħ`, is the series `exp (ħ / 2)`
rescaled by `c`: the power `q' ^ c` for `q' = exp (ħ / 2)`. -/
theorem hadicPow_half_mul (c : ℂ) :
    (hadicPow (1 / 2 * c) : ℂ⟦X⟧) = rescale c (rescale (1 / 2 : ℂ) (exp ℂ)) := by
  rw [rescale_rescale]
  rfl

/-- When the form of the quantum group is half a form `B'`, the quantum group is the one of the
source, with `q = exp (ħ / 2)` for the form `B'`: the operator `K μ` multiplies the vectors of
weight `l` by `q ^ (l, μ)`, the series `exp (ħ / 2)` rescaled by the pairing `(l, μ)` of `B'`. -/
theorem K_apply_of_half_form (M : HadicWeightRep Λ ((1 / 2 : ℂ) • B') α)
    (μ l : Module.Dual ℂ 𝔥) (v : M.M) (hv : v ∈ weightSpace M.H l) :
    M.K μ v = rescale (pairing B' l μ) (rescale (1 / 2 : ℂ) (exp ℂ)) • v := by
  rw [M.K_apply μ l v hv, ← hadicPow_half_mul]
  congr 3
  simp only [pairing, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- When the form of the quantum group is half a form `B'`, the relation between `E i` and
`F j` is the one of the source at `q = exp (ħ / 2)`:
`(q_i - q_i⁻¹) [E i, F j] = δ_ij (K_i - K_i⁻¹)` with `q_i = q ^ ((α i, α i) / 2)` for `B'`. -/
theorem lie_E_F_of_half_form (M : HadicWeightRep Λ ((1 / 2 : ℂ) • B') α) (i j : ι) :
    (rescale (B' (α i) (α i) / 2) (rescale (1 / 2 : ℂ) (exp ℂ)) -
        rescale (-(B' (α i) (α i) / 2)) (rescale (1 / 2 : ℂ) (exp ℂ))) •
      (M.E i * M.F j - M.F j * M.E i) = if i = j then M.K (α i) - M.K (-α i) else 0 := by
  rw [← hadicPow_half_mul, ← hadicPow_half_mul, ← M.lie_E_F i j]
  congr 4
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    ring
  · simp only [LinearMap.smul_apply, smul_eq_mul]
    ring

end HalfForm

/-! ### The form of the source: half the form induced by an invariant form -/

section InvariantForm

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] {ι : Type*} [Fintype ι]
  {H : LieSubalgebra ℂ g}

/-- Half the form induced on the dual of the Cartan subalgebra by a symmetric invariant form `κ`
of the Lie algebra, whose restriction identifies the Cartan subalgebra with its dual, satisfies
the last condition of a deformation: every simple root has a nonzero square length, and `h i`
is the coroot of `α i`.  This is the form of the source, with `q = exp (ħ / 2)` for `κ`. -/
theorem form_half_dualForm (b : LieAlgebra.Basis ι H) (κ : LinearMap.BilinForm ℂ g)
    (hs : κ.IsSymm) (hinv : κ.lieInvariant g)
    (hκ : Function.Bijective (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g))) (i : ι) :
    ((1 / 2 : ℂ) • H.dualForm κ) (b.baseSupp i) (b.baseSupp i) ≠ 0 ∧
      ∀ l : Module.Dual ℂ H, pairing ((1 / 2 : ℂ) • H.dualForm κ) l (b.baseSupp i) =
        ((1 / 2 : ℂ) • H.dualForm κ) (b.baseSupp i) (b.baseSupp i) / 2 * l (b.h' i) := by
  set c : ℂ := κ (b.e i) (b.f i) with hc
  have h1 : ∀ x : H, κ (b.h i) x = c * b.baseSupp i x := by
    intro x
    have h2 : ⁅b.e i, (x : g)⁆ = -(b.baseSupp i x • b.e i) := by
      rw [b.baseSupp_apply_smul_e i x, ← lie_skew]
      rfl
    rw [← (b.sl2 i).lie_e_f, hinv (b.e i) (b.f i) x, h2, map_neg, neg_neg, map_smul, smul_eq_mul,
      hs.eq (b.f i) (b.e i), mul_comm]
  have hA : b.baseSupp i (b.h' i) = 2 := by
    have h5 := b.baseSupp_apply_smul_e i (b.h' i)
    have h6 : ⁅b.h' i, b.e i⁆ = (2 : ℂ) • b.e i := (b.sl2 i).lie_h_e_smul ℂ
    rw [h6] at h5
    have h7 : (b.baseSupp i (b.h' i) - 2) • b.e i = 0 := by rw [sub_smul, h5, sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h7).resolve_right (b.sl2 i).e_ne_zero)
  have hc0 : c ≠ 0 := by
    intro h0
    have h3 : κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) (b.h' i) = 0 := by
      refine LinearMap.ext fun x => ?_
      change κ (b.h i) x = 0
      rw [h1 x, h0, zero_mul]
    have h4 : b.h' i = 0 := hκ.1 (h3.trans (map_zero _).symm)
    rw [h4, map_zero] at hA
    exact two_ne_zero hA.symm
  have hα : ∀ x : H, κ ((c⁻¹ • b.h' i : H) : g) x = b.baseSupp i x := by
    intro x
    change κ (c⁻¹ • b.h i) x = _
    rw [map_smul, LinearMap.smul_apply, h1 x, smul_eq_mul, inv_mul_cancel_left₀ hc0]
  have hαα : H.dualForm κ (b.baseSupp i) (b.baseSupp i) = 2 * c⁻¹ := by
    rw [LieSubalgebra.dualForm_eq_of_apply_eq H κ hκ hα hα]
    change κ (c⁻¹ • b.h i) ((c⁻¹ • b.h' i : H) : g) = _
    rw [map_smul, LinearMap.smul_apply, h1, map_smul, hA, smul_eq_mul, smul_eq_mul]
    field_simp
  refine ⟨?_, fun l => ?_⟩
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, hαα, smul_eq_mul]
    simpa using hc0
  · obtain ⟨y, rfl⟩ := hκ.2 l
    have hy : ∀ x : H, κ (y : g) x =
        κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) y x := fun _ => rfl
    have e1 : H.dualForm κ (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) y)
        (b.baseSupp i) = c⁻¹ * κ (y : g) (b.h i) := by
      rw [LieSubalgebra.dualForm_eq_of_apply_eq H κ hκ hy hα]
      change κ (y : g) (c⁻¹ • b.h i) = _
      rw [map_smul, smul_eq_mul]
    have e2 : H.dualForm κ (b.baseSupp i)
        (κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) y) = c⁻¹ * κ (y : g) (b.h i) := by
      rw [LieSubalgebra.dualForm_eq_of_apply_eq H κ hκ hα hy]
      change κ (c⁻¹ • b.h i) (y : g) = _
      rw [map_smul, LinearMap.smul_apply, smul_eq_mul, hs.eq]
    have e3 : κ.compl₁₂ (H.incl : H →ₗ[ℂ] g) (H.incl : H →ₗ[ℂ] g) y (b.h' i) =
        κ (y : g) (b.h i) := rfl
    simp only [pairing, LinearMap.smul_apply, smul_eq_mul, e1, e2, e3, hαα]
    field_simp
    ring

end InvariantForm

/-! ### The trivial representation -/

section Trivial

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSemisimple ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : LieSubalgebra ℂ g} {Λ : AddSubgroup (Module.Dual ℂ H)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)}

/-- The constant coefficient, as a map from `ℂ⟦X⟧` to the trivial module of dimension one of a
Lie algebra. -/
noncomputable def constTrivial (g : Type*) [LieRing g] [LieAlgebra ℂ g] :
    ℂ⟦X⟧ →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] TrivialLieModule ℂ g ℂ where
  toFun m := (TrivialLieModule.equiv ℂ g ℂ).symm (constantCoeff m)
  map_add' m m' := by simp
  map_smul' c m := by
    apply (TrivialLieModule.equiv ℂ g ℂ).injective
    simp

theorem constTrivial_apply (m : ℂ⟦X⟧) :
    TrivialLieModule.equiv ℂ g ℂ (constTrivial g m) = constantCoeff m := by
  simp [constTrivial]

theorem constTrivial_surjective : Function.Surjective (constTrivial g) := fun v =>
  ⟨C (TrivialLieModule.equiv ℂ g ℂ v), (TrivialLieModule.equiv ℂ g ℂ).injective (by
    rw [constTrivial_apply, constantCoeff_C])⟩

theorem exists_eq_X_smul_of_constTrivial_eq_zero (m : ℂ⟦X⟧) (h : constTrivial g m = 0) :
    ∃ m' : ℂ⟦X⟧, m = (X : ℂ⟦X⟧) • m' := by
  have h0 : constantCoeff m = 0 := by
    rw [← constTrivial_apply (g := g), h, map_zero]
  exact PowerSeries.X_dvd_iff.2 h0

/-- The trivial representation of the h-adic quantum group is a deformation of the trivial
module of dimension one, along the constant coefficient, for all Chevalley generators and every
form of the Lie algebra. -/
theorem isDeformation_trivial (b : LieAlgebra.Basis ι H) [IsCartanForm B b.baseSupp]
    [Fact (∀ i, b.baseSupp i ∈ Λ)]
    (hB : ∀ i, B (b.baseSupp i) (b.baseSupp i) ≠ 0 ∧ ∀ l : Module.Dual ℂ H,
      pairing B l (b.baseSupp i) = B (b.baseSupp i) (b.baseSupp i) / 2 * l (b.h' i)) :
    IsDeformation b (trivial Λ B b.baseSupp) (TrivialLieModule ℂ g ℂ) (constTrivial g) := by
  refine ⟨constTrivial_surjective, exists_eq_X_smul_of_constTrivial_eq_zero,
    fun x (m : ℂ⟦X⟧) => ?_, fun i (m : ℂ⟦X⟧) => ?_, fun i (m : ℂ⟦X⟧) => ?_,
    fun i => ⟨b.sl2 i, hB i⟩⟩
  · change constTrivial g (0 : ℂ⟦X⟧) = _
    rw [trivial_lie_zero, map_zero]
  · change constTrivial g (0 : ℂ⟦X⟧) = _
    rw [trivial_lie_zero, map_zero]
  · change constTrivial g (0 : ℂ⟦X⟧) = _
    rw [trivial_lie_zero, map_zero]

end Trivial

/-! ### The module that a representation deforms -/

section Determined

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSemisimple ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : LieSubalgebra ℂ g} {Λ : AddSubgroup (Module.Dual ℂ H)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)} {b : LieAlgebra.Basis ι H}
  [IsCartanForm B b.baseSupp] [Fact (∀ i, b.baseSupp i ∈ Λ)]
  {M : HadicWeightRep Λ B b.baseSupp} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
  {V' : Type*} [AddCommGroup V'] [Module ℂ V'] [LieRingModule g V'] [LieModule ℂ g V']
  {π' : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V'}

/-- The module that a weight representation deforms is determined up to isomorphism: two modules
of the Lie algebra that the same representation deforms, along any two maps, are isomorphic. -/
theorem IsDeformation.nonempty_lieModuleEquiv (h : IsDeformation b M V π)
    (h' : IsDeformation b M V' π') : Nonempty (V ≃ₗ⁅ℂ, g⁆ V') := by
  obtain ⟨hsurj, hker, -, hE, hF, -⟩ := h
  obtain ⟨hsurj', hker', -, hE', hF', -⟩ := h'
  have hX : ∀ m : M.M, π' ((X : ℂ⟦X⟧) • m) = 0 := fun m => by
    rw [π'.map_smulₛₗ, constantCoeff_X, zero_smul]
  have hX' : ∀ m : M.M, π ((X : ℂ⟦X⟧) • m) = 0 := fun m => by
    rw [π.map_smulₛₗ, constantCoeff_X, zero_smul]
  have key : ∀ m m₁ : M.M, π m = π m₁ → π' m = π' m₁ := fun m m₁ hm => by
    obtain ⟨m₂, hm₂⟩ := hker (m - m₁) (by rw [map_sub, hm, sub_self])
    have h0 : π' (m - m₁) = 0 := by rw [hm₂, hX]
    rwa [map_sub, sub_eq_zero] at h0
  have key' : ∀ m m₁ : M.M, π' m = π' m₁ → π m = π m₁ := fun m m₁ hm => by
    obtain ⟨m₂, hm₂⟩ := hker' (m - m₁) (by rw [map_sub, hm, sub_self])
    have h0 : π (m - m₁) = 0 := by rw [hm₂, hX']
    rwa [map_sub, sub_eq_zero] at h0
  have hφ : ∀ m : M.M, π' (Function.surjInv hsurj (π m)) = π' m := fun m =>
    key _ _ (Function.surjInv_eq hsurj (π m))
  have hψ : ∀ m : M.M, π (Function.surjInv hsurj' (π' m)) = π m := fun m =>
    key' _ _ (Function.surjInv_eq hsurj' (π' m))
  have hC : ∀ (a : ℂ) (m : M.M), π ((C a : ℂ⟦X⟧) • m) = a • π m := fun a m => by
    rw [π.map_smulₛₗ, constantCoeff_C]
  have hC' : ∀ (a : ℂ) (m : M.M), π' ((C a : ℂ⟦X⟧) • m) = a • π' m := fun a m => by
    rw [π'.map_smulₛₗ, constantCoeff_C]
  let φ : V →ₗ[ℂ] V' :=
    { toFun := fun v => π' (Function.surjInv hsurj v)
      map_add' := fun v w => by
        obtain ⟨m, rfl⟩ := hsurj v
        obtain ⟨m₁, rfl⟩ := hsurj w
        rw [← map_add, hφ, hφ, hφ, map_add]
      map_smul' := fun a v => by
        obtain ⟨m, rfl⟩ := hsurj v
        rw [RingHom.id_apply, ← hC, hφ, hφ, hC'] }
  have hφπ : ∀ m : M.M, φ (π m) = π' m := hφ
  have hgen : ∀ x ∈ Set.range b.e ∪ Set.range b.f, ∀ v, φ ⁅x, v⁆ = ⁅x, φ v⁆ := by
    rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩) v
    · obtain ⟨m, rfl⟩ := hsurj v
      rw [← hE, hφπ, hφπ, hE']
    · obtain ⟨m, rfl⟩ := hsurj v
      rw [← hF, hφπ, hφπ, hF']
  have hall : ∀ x : g, ∀ v, φ ⁅x, v⁆ = ⁅x, φ v⁆ := by
    intro x
    have hx : x ∈ LieSubalgebra.lieSpan ℂ g (Set.range b.e ∪ Set.range b.f) := by
      rw [b.span_ef]
      exact LieSubalgebra.mem_top x
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem u hu => exact hgen u hu
    | zero => intro v; rw [zero_lie, zero_lie, map_zero]
    | add u w _ _ hu hw => intro v; rw [add_lie, add_lie, map_add, hu, hw]
    | smul t u _ hu => intro v; rw [smul_lie, smul_lie, map_smul, hu]
    | lie u w _ _ hu hw => intro v; rw [lie_lie, lie_lie, map_sub, hu, hw, hw, hu]
  exact ⟨{ toFun := φ
           map_add' := φ.map_add
           map_smul' := φ.map_smul
           map_lie' := fun {x v} => hall x v
           invFun := fun w => π (Function.surjInv hsurj' w)
           left_inv := fun v => by
             obtain ⟨m, rfl⟩ := hsurj v
             change π (Function.surjInv hsurj' (φ (π m))) = π m
             rw [hφπ, hψ]
           right_inv := fun w => by
             obtain ⟨m, rfl⟩ := hsurj' w
             change φ (π (Function.surjInv hsurj' (π' m))) = π' m
             rw [hψ, hφπ] }⟩

end Determined

/-! ### Representations of a datum of rank one spanned by two weight vectors -/

section UniqueGeneral

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

/-- Two nonzero vectors on which an operator `H x` acts by `1` and by `-1` are linearly
independent. -/
theorem eq_zero_of_smul_add_smul_eq_zero {M : HadicWeightRep Λ B α} {m₀ m₁ : M.M} (x : 𝔥)
    (h₀ : M.H x m₀ = m₀) (h₁ : M.H x m₁ = -m₁) (hm₀ : m₀ ≠ 0) (hm₁ : m₁ ≠ 0) (a c : ℂ⟦X⟧)
    (hac : a • m₀ + c • m₁ = 0) : a = 0 ∧ c = 0 := by
  have h1 : a • m₀ + -(c • m₁) = 0 := by
    have h2 := congrArg (M.H x) hac
    rw [map_add, map_smul, map_smul, h₀, h₁, smul_neg, map_zero] at h2
    exact h2
  have h2 : ((2 : ℂ⟦X⟧) * a) • m₀ = 0 := by
    calc ((2 : ℂ⟦X⟧) * a) • m₀ = (a • m₀ + c • m₁) + (a • m₀ + -(c • m₁)) := by
          rw [two_mul, add_smul]
          abel
      _ = 0 := by rw [hac, h1, add_zero]
  have h2ne : (2 : ℂ⟦X⟧) ≠ 0 := by
    intro h
    have h3 := congrArg constantCoeff h
    rw [map_ofNat, map_zero] at h3
    exact two_ne_zero h3
  have ha : a = 0 := by
    rcases smul_eq_zero.mp h2 with h3 | h3
    · exact (mul_eq_zero.mp h3).resolve_left h2ne
    · exact absurd h3 hm₀
  rw [ha, zero_smul, zero_add] at hac
  exact ⟨ha, (smul_eq_zero.mp hac).resolve_right hm₁⟩

/-- Nakayama's lemma over `ℂ⟦X⟧`: a submodule of a module of finite type that contains every
element up to a multiple of `ħ` is the whole module. -/
theorem eq_top_of_forall_exists_sub_eq_smul {M : Type*} [AddCommGroup M] [Module ℂ⟦X⟧ M]
    [Module.Finite ℂ⟦X⟧ M] (N : Submodule ℂ⟦X⟧ M)
    (h : ∀ m, ∃ n ∈ N, ∃ m', m - n = (X : ℂ⟦X⟧) • m') : N = ⊤ := by
  have hjac : Ideal.span {(X : ℂ⟦X⟧)} ≤ Ideal.jacobson ⊥ := by
    intro a ha
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [Ideal.mem_jacobson_bot]
    intro y
    rw [PowerSeries.isUnit_iff_constantCoeff]
    simp
  refine eq_top_iff.mpr (Submodule.le_of_le_smul_of_le_jacobson_bot
    (Module.finite_def.mp inferInstance) hjac ?_)
  intro m _
  obtain ⟨n, hn, m', hm'⟩ := h m
  have h1 : m = n + (X : ℂ⟦X⟧) • m' := by
    rw [← hm']
    abel
  rw [h1]
  exact Submodule.add_mem _ (Submodule.mem_sup_left hn) (Submodule.mem_sup_right
    (Submodule.smul_mem_smul (Ideal.subset_span rfl) Submodule.mem_top))

/-- A vector `a • m₀ + c • m₁` on which `H x` acts by a scalar other than `1` and `-1`
vanishes, when `H x` acts by `1` on `m₀` and by `-1` on `m₁`. -/
theorem eq_zero_of_H_apply_eq_smul {M : HadicWeightRep Λ B α} {m₀ m₁ : M.M} (x : 𝔥)
    (h₀ : M.H x m₀ = m₀) (h₁ : M.H x m₁ = -m₁) (hm₀ : m₀ ≠ 0) (hm₁ : m₁ ≠ 0) (a c : ℂ⟦X⟧)
    (k : ℂ) (hk : k ≠ 1) (hk' : k ≠ -1)
    (hv : M.H x (a • m₀ + c • m₁) = (C k : ℂ⟦X⟧) • (a • m₀ + c • m₁)) :
    a • m₀ + c • m₁ = 0 := by
  rw [map_add, map_smul, map_smul, h₀, h₁] at hv
  have h1 : ((C (1 - k) : ℂ⟦X⟧) * a) • m₀ + ((C (-1 - k) : ℂ⟦X⟧) * c) • m₁ = 0 := by
    have h2 : ((C (1 - k) : ℂ⟦X⟧) * a) • m₀ + ((C (-1 - k) : ℂ⟦X⟧) * c) • m₁ =
        (a • m₀ + c • -m₁) - (C k : ℂ⟦X⟧) • (a • m₀ + c • m₁) := by
      simp only [map_sub, map_neg, map_one, sub_mul, neg_mul, one_mul, sub_smul, neg_smul, smul_neg,
        smul_add, mul_smul]
      abel
    rw [h2, hv, sub_self]
  obtain ⟨ha, hc⟩ := eq_zero_of_smul_add_smul_eq_zero x h₀ h₁ hm₀ hm₁ _ _ h1
  have hC : ∀ z : ℂ, z ≠ 0 → (C z : ℂ⟦X⟧) ≠ 0 := fun z hz h0 =>
    hz (PowerSeries.C_injective (h0.trans (map_zero C).symm))
  rw [(mul_eq_zero.mp ha).resolve_left (hC _ (sub_ne_zero.mpr hk.symm)),
    (mul_eq_zero.mp hc).resolve_left (hC _ (sub_ne_zero.mpr hk'.symm)), zero_smul, zero_smul,
    add_zero]

/-- A representation of a datum of rank one that is spanned by a vector `m₀` of weight `ω` and
its image under `F` is isomorphic to the fundamental representation, when `(ω, ω)` is not
zero. -/
theorem exists_iso_rankOneFund (ω : Module.Dual ℂ 𝔥) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : Unit → Module.Dual ℂ 𝔥) [IsCartanForm B α] (hα : ∀ i, α i = (2 : ℂ) • ω) (hB : B ω ω ≠ 0)
    (M : HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ 𝔥)) B α) (x₀ : 𝔥) (hx₀ : ω x₀ = 1)
    (m₀ : M.M) (hm₀ : m₀ ∈ weightSpace M.H ω) (hm₀0 : m₀ ≠ 0) (hm₁0 : M.F () m₀ ≠ 0)
    (hspan : ∀ m, ∃ a c : ℂ⟦X⟧, m = a • m₀ + c • M.F () m₀) :
    ∃ φ : rankOneFund ω B α hα ≅ M,
      ∀ v : Fin 2 → ℂ⟦X⟧, φ.hom.hom v = v 0 • m₀ + v 1 • M.F () m₀ := by
  have hm₁ : M.F () m₀ ∈ weightSpace M.H (-ω) := by
    have h1 := F_mem_weightSpace M () hm₀
    rwa [hα, show ω - (2 : ℂ) • ω = -ω by module] at h1
  have hH₀ : M.H x₀ m₀ = m₀ := by
    have e1 : (C (ω x₀) : ℂ⟦X⟧) = 1 := by
      rw [hx₀]
      exact map_one C
    rw [mem_weightSpace_iff.mp hm₀, e1, one_smul]
  have hH₁ : M.H x₀ (M.F () m₀) = -(M.F () m₀) := by
    have e1 : (C ((-ω) x₀) : ℂ⟦X⟧) = -1 := by
      rw [LinearMap.neg_apply, hx₀]
      exact (map_neg C 1).trans (congrArg Neg.neg (map_one C))
    rw [mem_weightSpace_iff.mp hm₁, e1, neg_smul, one_smul]
  have hE₀ : M.E () m₀ = 0 := by
    obtain ⟨a, c, hac⟩ := hspan (M.E () m₀)
    have hw := mem_weightSpace_iff.mp (E_mem_weightSpace M () hm₀) x₀
    have e3 : (ω + α ()) x₀ = 3 := by
      rw [hα, LinearMap.add_apply, LinearMap.smul_apply, hx₀]
      norm_num
    rw [e3, hac] at hw
    rw [hac]
    exact eq_zero_of_H_apply_eq_smul x₀ hH₀ hH₁ hm₀0 hm₁0 a c 3 (by norm_num) (by norm_num) hw
  have hF₁ : M.F () (M.F () m₀) = 0 := by
    obtain ⟨a, c, hac⟩ := hspan (M.F () (M.F () m₀))
    have hw := mem_weightSpace_iff.mp (F_mem_weightSpace M () hm₁) x₀
    have e3 : (-ω - α ()) x₀ = -3 := by
      rw [hα, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, hx₀]
      norm_num
    rw [e3, hac] at hw
    rw [hac]
    exact eq_zero_of_H_apply_eq_smul x₀ hH₀ hH₁ hm₀0 hm₁0 a c (-3) (by norm_num) (by norm_num) hw
  have hE₁ : M.E () (M.F () m₀) = m₀ := by
    obtain ⟨s, hs, hs0⟩ := exists_hadicPow_sub_eq (B (α ()) (α ()) / 2)
    have hrel := congrArg (fun f => f m₀) (M.lie_E_F () ())
    rw [if_pos rfl] at hrel
    simp only [LinearMap.smul_apply, LinearMap.sub_apply, Module.End.mul_apply] at hrel
    have hp : pairing B ω (α ()) = B (α ()) (α ()) / 2 := by
      simp only [pairing, hα, map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    have hneg : pairing B ω (-α ()) = -(B (α ()) (α ()) / 2) := by
      rw [← hp]
      simp only [pairing, map_neg, LinearMap.neg_apply]
      ring
    rw [M.K_apply _ ω m₀ hm₀, M.K_apply _ ω m₀ hm₀, hp, hneg, ← sub_smul, hE₀, map_zero,
      sub_zero] at hrel
    have hne : (hadicPow (B (α ()) (α ()) / 2) : ℂ⟦X⟧) -
        (hadicPow (-(B (α ()) (α ()) / 2)) : ℂ⟦X⟧) ≠ 0 := by
      rw [hs]
      refine mul_ne_zero PowerSeries.X_ne_zero fun h0 => hB ?_
      rw [h0, map_zero] at hs0
      have h4 : B (α ()) (α ()) = 4 * B ω ω := by
        simp only [hα, map_smul, LinearMap.smul_apply, smul_eq_mul]
        ring
      rw [h4] at hs0
      linear_combination (-1 / 4 : ℂ) * hs0
    have h0 := sub_eq_zero.mpr hrel
    rw [← smul_sub] at h0
    exact sub_eq_zero.mp ((smul_eq_zero.mp h0).resolve_left hne)
  let φ : (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] M.M :=
    (LinearMap.proj 0 : (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧).smulRight m₀ +
      (LinearMap.proj 1 : (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧).smulRight (M.F () m₀)
  have hφ : ∀ v, φ v = v 0 • m₀ + v 1 • M.F () m₀ := fun v => rfl
  have hinj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    obtain ⟨h0, h1⟩ := eq_zero_of_smul_add_smul_eq_zero x₀ hH₀ hH₁ hm₀0 hm₁0 (v 0) (v 1) hv
    funext j
    fin_cases j
    · exact h0
    · exact h1
  have hsurj : Function.Surjective φ := by
    intro m
    obtain ⟨a, c, hac⟩ := hspan m
    exact ⟨![a, c], hac.symm⟩
  let e : (rankOneFund ω B α hα).M ≃ₗ[ℂ⟦X⟧] M.M := LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩
  have he : ∀ v : Fin 2 → ℂ⟦X⟧, e v = v 0 • m₀ + v 1 • M.F () m₀ := fun v => rfl
  refine ⟨isoOfLinearEquiv e ?_ ?_ ?_, fun v => rfl⟩
  · intro x
    refine LinearMap.ext fun (v : Fin 2 → ℂ⟦X⟧) => ?_
    change e (fundH (ω x) v) = M.H x (e v)
    rw [he, he, fundH_apply, map_add, map_smul, map_smul, mem_weightSpace_iff.mp hm₀,
      mem_weightSpace_iff.mp hm₁, LinearMap.neg_apply, map_neg]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_smul,
      neg_smul, smul_neg, mul_comm]
  · intro i
    refine LinearMap.ext fun (v : Fin 2 → ℂ⟦X⟧) => ?_
    change e (fundE v) = M.E () (e v)
    rw [he, he, fundE_apply, map_add, map_smul, map_smul, hE₀, hE₁]
    simp
  · intro i
    refine LinearMap.ext fun (v : Fin 2 → ℂ⟦X⟧) => ?_
    change e (fundF v) = M.F () (e v)
    rw [he, he, fundF_apply, map_add, map_smul, map_smul, hF₁]
    simp

/-- A module with a reduction onto `ℂ²` that vanishes only on `ħ M` is spanned by two vectors
that reduce to the two basis vectors. -/
theorem exists_eq_smul_add_smul_of_apply_eq {M : HadicWeightRep Λ B α}
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ))
    (hker : ∀ m, π m = 0 → ∃ m', m = (X : ℂ⟦X⟧) • m') {m₀ m₁ : M.M} (h₀ : π m₀ = ![1, 0])
    (h₁ : π m₁ = ![0, 1]) (m : M.M) : ∃ a c : ℂ⟦X⟧, m = a • m₀ + c • m₁ := by
  have hN : Submodule.span ℂ⟦X⟧ {m₀, m₁} = ⊤ := by
    refine eq_top_of_forall_exists_sub_eq_smul _ fun m => ?_
    refine ⟨C (π m 0) • m₀ + C (π m 1) • m₁,
      Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp))), hker _ ?_⟩
    rw [map_sub, map_add, π.map_smulₛₗ, π.map_smulₛₗ, h₀, h₁, constantCoeff_C, constantCoeff_C]
    funext j
    fin_cases j <;> simp
  have hm : m ∈ Submodule.span ℂ⟦X⟧ {m₀, m₁} := by
    rw [hN]
    exact Submodule.mem_top
  obtain ⟨a, c, hac⟩ := Submodule.mem_span_pair.mp hm
  exact ⟨a, c, hac.symm⟩

/-- The reduction of `a • m₀ + c • m₁` when `m₀` and `m₁` reduce to the basis vectors of `ℂ²`. -/
theorem apply_smul_add_smul_eq {M : HadicWeightRep Λ B α}
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ)) {m₀ m₁ : M.M}
    (h₀ : π m₀ = ![1, 0]) (h₁ : π m₁ = ![0, 1]) (a c : ℂ⟦X⟧) :
    π (a • m₀ + c • m₁) = ![constantCoeff a, constantCoeff c] := by
  rw [map_add, π.map_smulₛₗ, π.map_smulₛₗ, h₀, h₁]
  funext j
  fin_cases j <;> simp

theorem ne_zero_of_apply_eq {M : HadicWeightRep Λ B α}
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ)) {m : M.M} {w : Fin 2 → ℂ}
    (h : π m = w) (j : Fin 2) (hw : w j ≠ 0) : m ≠ 0 := by
  intro h0
  rw [h0, map_zero] at h
  exact hw (congrFun h j).symm

end UniqueGeneral

/-! ### The fundamental representation of `sl₂` deforms the defining module -/

section Sl2

open Sl2Chevalley SpecialLinear

/-- The fundamental weight of `sl₂`: the linear form on the Cartan subalgebra that takes the
upper left entry of a matrix, so that its value at `h` is `1`. -/
noncomputable def sl2Weight : Module.Dual ℂ (cartan ℂ) where
  toFun x := (x : sl (Fin 2) ℂ).val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- An element of the Cartan subalgebra of `sl₂` is a multiple of `h`. -/
theorem coe_cartan_eq (x : cartan ℂ) : (x : sl (Fin 2) ℂ) = sl2Weight x • h ℂ := by
  have hx : (x : sl (Fin 2) ℂ) ∈ Submodule.span ℂ (Set.range (basis ℂ).h) := by
    rw [← (basis ℂ).coe_cartan_eq_span]
    exact x.property
  have hr : Set.range (basis ℂ).h = {h ℂ} := Set.range_const
  rw [hr, Submodule.mem_span_singleton] at hx
  obtain ⟨c, hc⟩ := hx
  have h00 : (h ℂ).val 0 0 = 1 := by simp [h, val_singleSubSingle]
  have hw : sl2Weight x = c := by
    change (x : sl (Fin 2) ℂ).val 0 0 = c
    rw [← hc]
    change c * (h ℂ).val 0 0 = c
    rw [h00, mul_one]
  rw [hw, hc]

/-- The simple root of `sl₂` is twice the fundamental weight. -/
theorem baseSupp_basis (i : Unit) : (basis ℂ).baseSupp i = (2 : ℂ) • sl2Weight := by
  refine LinearMap.ext fun x => ?_
  have h1 := (basis ℂ).baseSupp_apply_smul_e i x
  have h2 : ⁅x, (basis ℂ).e i⁆ = ((2 : ℂ) * sl2Weight x) • e ℂ := by
    change ⁅(x : sl (Fin 2) ℂ), e ℂ⁆ = _
    rw [coe_cartan_eq, smul_lie, lie_h_e, smul_smul, mul_comm]
  rw [h2] at h1
  have he : e ℂ ≠ 0 := by
    intro h0
    have h3 := congrArg (fun z : sl (Fin 2) ℂ => z.val 0 1) h0
    simp [e, val_single] at h3
  have h4 : ((basis ℂ).baseSupp i x - 2 * sl2Weight x) • e ℂ = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr h1
  rw [LinearMap.smul_apply, smul_eq_mul]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h4).resolve_right he)

/-- The fundamental weight of `sl₂` takes the value `1` at the generator `h`. -/
theorem sl2Weight_h' : sl2Weight ((basis ℂ).h' ()) = 1 := by
  change (h ℂ).val 0 0 = 1
  simp [h, val_singleSubSingle]

/-- The dual of the Cartan subalgebra of `sl₂` is spanned by the fundamental weight. -/
theorem dual_cartan_eq (l : Module.Dual ℂ (cartan ℂ)) :
    l = l ((basis ℂ).h' ()) • sl2Weight := by
  refine LinearMap.ext fun x => ?_
  have hx : x = sl2Weight x • (basis ℂ).h' () := Subtype.ext (coe_cartan_eq x)
  conv_lhs => rw [hx]
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, mul_comm]

/-- The fundamental representation of the h-adic quantum group of `sl₂`, for the Cartan
subalgebra and the simple root of the Lie algebra `sl₂` and any form `B` on the dual of the
Cartan subalgebra. -/
def sl2Deform (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (cartan ℂ)))
    [IsCartanForm B (basis ℂ).baseSupp] :
    HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) B (basis ℂ).baseSupp :=
  rankOneFund sl2Weight B (basis ℂ).baseSupp baseSupp_basis

/-- The reduction modulo `ħ` of `ℂ⟦X⟧²`: the constant coefficients of the two coordinates. -/
noncomputable def constPi : (Fin 2 → ℂ⟦X⟧) →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ) where
  toFun v := fun i => constantCoeff (v i)
  map_add' v w := by
    funext i
    simp
  map_smul' a v := by
    funext i
    simp

theorem constPi_apply (v : Fin 2 → ℂ⟦X⟧) (i : Fin 2) : constPi v i = constantCoeff (v i) :=
  rfl

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (cartan ℂ)))

/-- The square length of the simple root of `sl₂` is four times that of the fundamental
weight. -/
theorem form_baseSupp_basis (i : Unit) :
    B ((basis ℂ).baseSupp i) ((basis ℂ).baseSupp i) = 4 * B sl2Weight sl2Weight := by
  simp only [baseSupp_basis, map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- The weights, a form `B` and the simple root of `sl₂` are those of the Cartan matrix `(2)`
exactly when `B` does not vanish on the fundamental weight; in particular the form zero gives
none. -/
theorem isCartanForm_basis_iff :
    IsCartanForm B (basis ℂ).baseSupp ↔
      B sl2Weight sl2Weight ≠ 0 := by
  constructor
  · intro h h0
    exact h.root_self_ne_zero () (by rw [form_baseSupp_basis, h0, mul_zero])
  · intro h
    refine ⟨⟨fun l m => ?_⟩, ?_, fun i => ?_,
      fun i => exists_coroot_of_finiteDimensional _ (by
        rw [form_baseSupp_basis]
        exact mul_ne_zero (by norm_num) h),
      fun i j hij => absurd (Subsingleton.elim i j) hij⟩
    · rw [dual_cartan_eq l, dual_cartan_eq m]
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
      ring
    · refine Fintype.linearIndependent_iff.mpr fun c hc i => ?_
      have h1 := LinearMap.congr_fun hc ((basis ℂ).h' ())
      simpa [baseSupp_basis, sl2Weight_h'] using h1
    · rw [form_baseSupp_basis]
      exact mul_ne_zero (by norm_num) h

/-- The form zero on the dual of the Cartan subalgebra of `sl₂` gives no quantum group. -/
theorem not_isCartanForm_basis_zero :
    ¬ IsCartanForm 0 (basis ℂ).baseSupp :=
  fun h => (isCartanForm_basis_iff 0).mp h rfl

/-- Every form on the dual of the Cartan subalgebra of `sl₂` that does not vanish on the
fundamental weight is a form of the Lie algebra, in the sense of the last condition of a
deformation: the simple root has a nonzero square length and `h` is its coroot. -/
theorem form_basis (hB : B sl2Weight sl2Weight ≠ 0) (i : Unit) :
    B ((basis ℂ).baseSupp i) ((basis ℂ).baseSupp i) ≠ 0 ∧ ∀ l : Module.Dual ℂ (cartan ℂ),
      pairing B l ((basis ℂ).baseSupp i) =
        B ((basis ℂ).baseSupp i) ((basis ℂ).baseSupp i) / 2 * l ((basis ℂ).h' i) := by
  refine ⟨?_, fun l => ?_⟩
  · rw [form_baseSupp_basis]
    exact mul_ne_zero (by norm_num) hB
  · rw [form_baseSupp_basis]
    conv_lhs => rw [dual_cartan_eq l]
    simp only [pairing, baseSupp_basis, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring

variable [IsCartanForm B (basis ℂ).baseSupp]

/-- The fundamental representation of the h-adic quantum group of `sl₂` is a deformation of the
defining module `ℂ²` of `sl₂`, along the map of constant coefficients, for every form that does
not vanish on the fundamental weight. -/
theorem isDeformation_sl2Deform (hB : B sl2Weight sl2Weight ≠ 0) :
    IsDeformation (basis ℂ) (sl2Deform B) (Fin 2 → ℂ) constPi := by
  refine ⟨?_, ?_, ?_, ?_, ?_, fun i => ⟨(basis ℂ).sl2 i, form_basis B hB i⟩⟩
  · intro w
    refine ⟨fun i => C (w i), ?_⟩
    funext i
    exact constantCoeff_C (w i)
  · intro (m : Fin 2 → ℂ⟦X⟧) hm
    have h0 : ∀ i, constantCoeff (m i) = 0 := fun i => congrFun hm i
    have hX : ∀ i, (X : ℂ⟦X⟧) ∣ m i := fun i => PowerSeries.X_dvd_iff.mpr (h0 i)
    choose a ha using hX
    refine ⟨a, ?_⟩
    funext i
    rw [ha i]
    rfl
  · intro x (m : Fin 2 → ℂ⟦X⟧)
    change constPi (fundH (sl2Weight x) m) = ⁅(x : sl (Fin 2) ℂ), constPi m⁆
    rw [coe_cartan_eq, smul_lie, h_lie_apply, fundH_apply]
    funext i
    fin_cases i <;> simp [constPi_apply]
  · intro i (m : Fin 2 → ℂ⟦X⟧)
    change constPi (fundE m) = ⁅e ℂ, constPi m⁆
    rw [e_lie_apply, fundE_apply]
    funext i
    fin_cases i <;> simp [constPi_apply]
  · intro i (m : Fin 2 → ℂ⟦X⟧)
    change constPi (fundF m) = ⁅f ℂ, constPi m⁆
    rw [f_lie_apply, fundF_apply]
    funext i
    fin_cases i <;> simp [constPi_apply]

/-- The form `(l, m) = l(h) m(h) / 2` on the dual of the Cartan subalgebra of `sl₂`: the form in
which the simple root has square length `2`. -/
def sl2CartanForm : LinearMap.BilinForm ℂ (Module.Dual ℂ (cartan ℂ)) :=
  (1 / 2 : ℂ) • (LinearMap.mul ℂ ℂ).compl₁₂ (Module.Dual.eval ℂ (cartan ℂ) ((basis ℂ).h' ()))
    (Module.Dual.eval ℂ (cartan ℂ) ((basis ℂ).h' ()))

theorem sl2CartanForm_apply (l m : Module.Dual ℂ (cartan ℂ)) :
    sl2CartanForm l m = l ((basis ℂ).h' ()) * m ((basis ℂ).h' ()) / 2 := by
  simp only [sl2CartanForm, LinearMap.smul_apply, LinearMap.compl₁₂_apply, Module.Dual.eval_apply,
    LinearMap.mul_apply', smul_eq_mul]
  ring

/-- In the form `sl2CartanForm` the simple root of `sl₂` has square length `2`. -/
theorem sl2CartanForm_baseSupp (i : Unit) :
    sl2CartanForm ((basis ℂ).baseSupp i) ((basis ℂ).baseSupp i) = 2 := by
  rw [sl2CartanForm_apply, baseSupp_basis, LinearMap.smul_apply, sl2Weight_h']
  norm_num

/-- Half the form `sl2CartanForm` gives the quantum group of `sl₂`. -/
instance isCartanForm_half_sl2CartanForm :
    IsCartanForm ((1 / 2 : ℂ) • sl2CartanForm)
      (basis ℂ).baseSupp := by
  refine (isCartanForm_basis_iff _).mpr ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sl2CartanForm_apply, sl2Weight_h']
  norm_num

/-- The case of the source for `sl₂`: for half the form in which the simple root has square
length `2`, so that `q = exp (ħ / 2)` and `q_i = q`, the fundamental representation is a
deformation of the defining module. -/
theorem isDeformation_sl2Deform_half_sl2CartanForm :
    IsDeformation (basis ℂ) (sl2Deform ((1 / 2 : ℂ) • sl2CartanForm)) (Fin 2 → ℂ) constPi := by
  refine isDeformation_sl2Deform _ ?_
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sl2CartanForm_apply, sl2Weight_h']
  norm_num

/-- In the case of the source for `sl₂` the operator `K` of the simple root multiplies the
highest weight vector by `q = exp (ħ / 2)`. -/
theorem K_sl2Deform_half_sl2CartanForm :
    ((sl2Deform ((1 / 2 : ℂ) • sl2CartanForm)).K ((basis ℂ).baseSupp ()) :
      Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧)) ![1, 0] =
      (rescale (1 / 2 : ℂ) (exp ℂ) : ℂ⟦X⟧) • (![1, 0] : Fin 2 → ℂ⟦X⟧) := by
  have hp : pairing ((1 / 2 : ℂ) • sl2CartanForm) sl2Weight ((basis ℂ).baseSupp ()) = 1 / 2 := by
    simp only [pairing, LinearMap.smul_apply, sl2CartanForm_apply, baseSupp_basis, sl2Weight_h',
      smul_eq_mul]
    norm_num
  change diagK (pairing ((1 / 2 : ℂ) • sl2CartanForm) sl2Weight ((basis ℂ).baseSupp ()))
    ![1, 0] = _
  rw [hp, diagK_apply]
  funext j
  fin_cases j
  · simp
    rfl
  · simp

/-- The trivial representation of the quantum group of `sl₂`, for half the form in which the
simple root has square length `2`, is a deformation of the trivial module of dimension one. -/
theorem isDeformation_trivial_half_sl2CartanForm :
    IsDeformation (basis ℂ)
      (trivial (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) ((1 / 2 : ℂ) • sl2CartanForm)
        (basis ℂ).baseSupp)
      (TrivialLieModule ℂ (sl (Fin 2) ℂ) ℂ) (constTrivial (sl (Fin 2) ℂ)) := by
  refine isDeformation_trivial (basis ℂ) (form_basis _ ?_)
  rw [LinearMap.smul_apply, LinearMap.smul_apply, sl2CartanForm_apply, sl2Weight_h']
  norm_num

/-- The rank of every deformation of the defining module of `sl₂` is two. -/
theorem IsDeformation.finrank_eq_two
    {M : HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) B (basis ℂ).baseSupp}
    {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ)}
    (h : IsDeformation (basis ℂ) M (Fin 2 → ℂ) π) : Module.finrank ℂ⟦X⟧ M.M = 2 := by
  rw [h.finrank_eq, Module.finrank_fin_fun]

/-- The map that takes constant coefficients and exchanges the two coordinates. -/
noncomputable def swapPi : (Fin 2 → ℂ⟦X⟧) →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ) where
  toFun v := ![constantCoeff (v 1), constantCoeff (v 0)]
  map_add' v w := by
    funext i
    fin_cases i <;> simp
  map_smul' a v := by
    funext i
    fin_cases i <;> simp

/-- The fundamental representation does not deform the defining module along the map that
exchanges the two coordinates: it would carry `E` to the action of `f`. -/
theorem not_isDeformation_sl2Deform_swapPi :
    ¬ IsDeformation (basis ℂ) (sl2Deform B) (Fin 2 → ℂ) swapPi := by
  intro h
  have h1 := h.2.2.2.1 () (![0, 1] : Fin 2 → ℂ⟦X⟧)
  change swapPi (fundE ![0, 1]) = ⁅e ℂ, swapPi ![0, 1]⁆ at h1
  rw [e_lie_apply, fundE_apply] at h1
  have h2 := congrFun h1 1
  simp [swapPi] at h2

/-- The trivial representation of the quantum group of `sl₂` is not a deformation of the
defining module `ℂ²`, along any map. -/
theorem not_isDeformation_trivial
    (π : (trivial (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) B (basis ℂ).baseSupp).M
      →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ)) :
    ¬ IsDeformation (basis ℂ) (trivial ⊤ B (basis ℂ).baseSupp) (Fin 2 → ℂ) π := by
  intro h
  have h1 : ⁅e ℂ, (![0, 1] : Fin 2 → ℂ)⁆ = 0 := h.lie_e_eq_zero_of_E_eq_zero () rfl ![0, 1]
  rw [e_lie_apply] at h1
  have h2 := congrFun h1 0
  simp at h2

/-- The trivial representation, of rank one, is not a deformation of the zero module, along any
map: a reduction vanishes only on `ħ M`. -/
theorem not_isDeformation_trivial_bot
    (π : (trivial (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) B (basis ℂ).baseSupp).M
      →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (⊥ : LieSubmodule ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ))) :
    ¬ IsDeformation (basis ℂ) (trivial ⊤ B (basis ℂ).baseSupp)
      (⊥ : LieSubmodule ℂ (sl (Fin 2) ℂ) (Fin 2 → ℂ)) π := by
  intro h
  obtain ⟨(m' : ℂ⟦X⟧), hm'⟩ := h.2.1 (1 : ℂ⟦X⟧) (Subsingleton.elim _ _)
  have h1 : constantCoeff (1 : ℂ⟦X⟧) = constantCoeff ((X : ℂ⟦X⟧) * m') :=
    congrArg constantCoeff hm'
  rw [map_mul, constantCoeff_X, zero_mul, map_one] at h1
  exact one_ne_zero h1

/-! ### Uniqueness of the deformation of the defining module of `sl₂` -/

variable {B}
variable {M : HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) B (basis ℂ).baseSupp}
  {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ)}

/-- In a deformation of the defining module of `sl₂` the first coordinate of every reduction is
the reduction of a vector of the fundamental weight. -/
theorem IsDeformation.exists_mem_weightSpace_sl2_first
    (hd : IsDeformation (basis ℂ) M (Fin 2 → ℂ) π) (m : M.M) :
    ∃ m' ∈ weightSpace M.H sl2Weight, π m' = ![π m 0, 0] := by
  have hm : m ∈ ⨆ l, weightSpace M.H l := by
    rw [M.iSup_weightSpace]
    exact Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem l v hv =>
    have h1 : ⁅h ℂ, π v⁆ = l ((basis ℂ).h' ()) • π v :=
      hd.lie_apply_of_mem_weightSpace hv ((basis ℂ).h' ())
    rw [h_lie_apply] at h1
    have h10 := congrFun h1 0
    have h11 := congrFun h1 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Pi.smul_apply, smul_eq_mul] at h10 h11
    by_cases hl : l = sl2Weight
    · refine ⟨v, hl ▸ hv, ?_⟩
      rw [hl, sl2Weight_h', one_mul] at h11
      have h2 : π v 1 = 0 := by linear_combination (-1 / 2 : ℂ) * h11
      funext j
      fin_cases j
      · rfl
      · exact h2
    · refine ⟨0, Submodule.zero_mem _, ?_⟩
      have hne : l ((basis ℂ).h' ()) ≠ 1 := by
        intro h1'
        apply hl
        rw [dual_cartan_eq l, h1', one_smul]
      have h2 : (1 - l ((basis ℂ).h' ())) * π v 0 = 0 := by linear_combination h10
      have h3 : π v 0 = 0 := (mul_eq_zero.mp h2).resolve_left (sub_ne_zero.mpr hne.symm)
      rw [map_zero, h3]
      funext j
      fin_cases j <;> rfl
  | zero =>
    refine ⟨0, Submodule.zero_mem _, ?_⟩
    rw [map_zero]
    funext j
    fin_cases j <;> rfl
  | add a c _ _ ha hc =>
    obtain ⟨a', ha', ha''⟩ := ha
    obtain ⟨c', hc', hc''⟩ := hc
    refine ⟨a' + c', Submodule.add_mem _ ha' hc', ?_⟩
    rw [map_add, ha'', hc'', map_add]
    funext j
    fin_cases j <;> simp

/-- In a deformation of the defining module of `sl₂` the first basis vector is the reduction of
a vector of the fundamental weight. -/
theorem IsDeformation.exists_mem_weightSpace_sl2
    (hd : IsDeformation (basis ℂ) M (Fin 2 → ℂ) π) :
    ∃ m₀ ∈ weightSpace M.H sl2Weight, π m₀ = ![1, 0] := by
  obtain ⟨m, hm⟩ := hd.1 ![1, 0]
  obtain ⟨m₀, hm₀, hm₀'⟩ := hd.exists_mem_weightSpace_sl2_first m
  refine ⟨m₀, hm₀, ?_⟩
  rw [hm₀', hm]
  rfl

/-- In a deformation of a module of `sl₂` the form does not vanish on the fundamental weight. -/
theorem IsDeformation.form_sl2Weight_ne_zero {V : Type*} [AddCommGroup V] [Module ℂ V]
    [LieRingModule (sl (Fin 2) ℂ) V] [LieModule ℂ (sl (Fin 2) ℂ) V]
    {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V} (hd : IsDeformation (basis ℂ) M V π) :
    B sl2Weight sl2Weight ≠ 0 := by
  intro hB
  refine hd.form_ne_zero () ?_
  rw [form_baseSupp_basis, hB, mul_zero]

/-- The deformation of the defining module of `sl₂` is unique: every deformation is isomorphic to
the fundamental representation, by an isomorphism that respects the reductions. -/
theorem IsDeformation.exists_iso_sl2Deform (hd : IsDeformation (basis ℂ) M (Fin 2 → ℂ) π) :
    ∃ φ : sl2Deform B ≅ M, ∀ v : Fin 2 → ℂ⟦X⟧, π (φ.hom.hom v) = constPi v := by
  have hB := hd.form_sl2Weight_ne_zero
  obtain ⟨m₀, hm₀, hπ₀⟩ := hd.exists_mem_weightSpace_sl2
  have hπ₁ : π (M.F () m₀) = ![0, 1] := by
    rw [hd.2.2.2.2.1 () m₀, hπ₀]
    change ⁅f ℂ, (![1, 0] : Fin 2 → ℂ)⁆ = _
    rw [f_lie_apply]
    rfl
  have hm₀0 : m₀ ≠ 0 := ne_zero_of_apply_eq π hπ₀ 0 (by simp)
  have hm₁0 : M.F () m₀ ≠ 0 := ne_zero_of_apply_eq π hπ₁ 1 (by simp)
  obtain ⟨φ, hφ⟩ := exists_iso_rankOneFund sl2Weight B (basis ℂ).baseSupp baseSupp_basis hB M
    ((basis ℂ).h' ()) sl2Weight_h' m₀ hm₀ hm₀0 hm₁0
    (exists_eq_smul_add_smul_of_apply_eq π hd.2.1 hπ₀ hπ₁)
  refine ⟨φ, fun v => (congrArg π (hφ v)).trans ?_⟩
  rw [apply_smul_add_smul_eq π hπ₀ hπ₁]
  funext j
  fin_cases j <;> rfl

end Sl2

/-! ### The R-matrix braiding of deformations reduces to the flip -/

section Link

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)] {M N : HadicWeightRep Λ B α} {V W : Type*} [AddCommGroup V]
  [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The reduction modulo `ħ` of a tensor product over `ℂ⟦X⟧`, from the reductions `π` and `π'`
of the factors: the additive map `m ⊗ n ↦ π m ⊗ π' n`. -/
def tensorReduction (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) : M.M ⊗[ℂ⟦X⟧] N.M →+ V ⊗[ℂ] W :=
  TensorProduct.liftAddHom
    { toFun := fun m =>
        { toFun := fun n => π m ⊗ₜ[ℂ] π' n
          map_zero' := by rw [map_zero, tmul_zero]
          map_add' := fun n n' => by rw [map_add, tmul_add] }
      map_zero' := by
        ext n
        simp
      map_add' := fun m m' => by
        ext n
        simp [add_tmul] }
    (fun r m n => by
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, π.map_smulₛₗ, π'.map_smulₛₗ]
      exact smul_tmul _ _ _)

theorem tensorReduction_tmul (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) (m : M.M) (n : N.M) :
    tensorReduction π π' (m ⊗ₜ[ℂ⟦X⟧] n) = π m ⊗ₜ[ℂ] π' n :=
  rfl

theorem tensorReduction_smul (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) (a : ℂ⟦X⟧) (t : M.M ⊗[ℂ⟦X⟧] N.M) :
    tensorReduction π π' (a • t) = constantCoeff a • tensorReduction π π' t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    rw [TensorProduct.smul_tmul', tensorReduction_tmul, tensorReduction_tmul, π.map_smulₛₗ,
      TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]

/-- A map that is semilinear over the constant coefficient does not see the operators `K μ`:
they are congruent to the identity modulo `ħ`. -/
theorem apply_K_eq (M : HadicWeightRep Λ B α) (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (μ : Module.Dual ℂ 𝔥) (m : M.M) : π (M.K μ m) = π m := by
  have hm : m ∈ ⨆ l, weightSpace M.H l := by
    rw [M.iSup_weightSpace]
    exact Submodule.mem_top
  induction hm using Submodule.iSup_induction' with
  | mem l v hv => rw [M.K_apply μ l v hv, π.map_smulₛₗ, constantCoeff_hadicPow, one_smul]
  | zero => rw [map_zero, map_zero]
  | add v w _ _ hv hw => rw [map_add, map_add, hv, hw, map_add]

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [LieRingModule g V] [LieModule ℂ g V]
  [LieRingModule g W] [LieModule ℂ g W]

/-- The reduction of the action of `F i` on a tensor product, through the coproduct, is the
action of an element `y` of the Lie algebra on the tensor product of the reductions, when the
reductions carry `F i` to the action of `y`. -/
theorem tensorReduction_tensorF (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) (i : ι) (y : g)
    (hπ : ∀ m, π (M.F i m) = ⁅y, π m⁆) (hπ' : ∀ n, π' (N.F i n) = ⁅y, π' n⁆)
    (t : M.M ⊗[ℂ⟦X⟧] N.M) :
    tensorReduction π π' (tensorF M N i t) = ⁅y, tensorReduction π π' t⁆ := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul m n =>
    simp only [tensorF, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
      map_add, tensorReduction_tmul, hπ, hπ', apply_K_eq, TensorProduct.LieModule.lie_tmul_right]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, lie_add]

theorem tensorReduction_apply_aux (cm : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M)
    (hF : ∀ i, cm ∘ₗ tensorF M N i = tensorF N M i ∘ₗ cm)
    (hhw : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
        cm (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v))
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) (f : ι → g)
    (hπ : ∀ i m, π (M.F i m) = ⁅f i, π m⁆) (hπ' : ∀ i n, π' (N.F i n) = ⁅f i, π' n⁆)
    (hM : Submodule.span ℂ⟦X⟧ {u : M.M | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M) (js : List ι),
      v ∈ weightSpace M.H l ∧ (∀ i, M.E i v = 0) ∧ u = (js.map M.F).prod v} = ⊤)
    (m : M.M) (n : N.M) :
    tensorReduction π' π (cm (m ⊗ₜ[ℂ⟦X⟧] n)) = π' n ⊗ₜ[ℂ] π m := by
  have key : ∀ (js : List ι) (l : Module.Dual ℂ 𝔥) (v : M.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → ∃ l', (js.map M.F).prod v ∈ weightSpace M.H l' ∧
        ∀ w, tensorReduction π' π (cm ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w)) =
          π' w ⊗ₜ[ℂ] π ((js.map M.F).prod v) := by
    intro js
    induction js with
    | nil =>
      intro l v hv hE
      refine ⟨l, hv, fun w => ?_⟩
      rw [List.map_nil, List.prod_nil, Module.End.one_apply]
      have hw : w ∈ ⨆ l, weightSpace N.H l := by
        rw [N.iSup_weightSpace]
        exact Submodule.mem_top
      induction hw using Submodule.iSup_induction' with
      | mem m' w hw =>
        rw [hhw l m' v w hv hE hw, tensorReduction_smul, constantCoeff_hadicPow, one_smul,
          tensorReduction_tmul]
      | zero => rw [tmul_zero, map_zero, map_zero, map_zero, zero_tmul]
      | add a b _ _ ha hb => rw [tmul_add, map_add, map_add, ha, hb, map_add, add_tmul]
    | cons i js ih =>
      intro l v hv hE
      obtain ⟨l', hl', h⟩ := ih l v hv hE
      rw [List.map_cons, List.prod_cons, Module.End.mul_apply]
      refine ⟨l' - α i, F_mem_weightSpace M i hl', fun w => ?_⟩
      have e1 : M.F i ((js.map M.F).prod v) ⊗ₜ[ℂ⟦X⟧] w =
          tensorF M N i ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w) -
            (hadicPow (pairing B l' (-α i)) : ℂ⟦X⟧) •
              ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] N.F i w) := by
        simp only [tensorF, LinearMap.add_apply, TensorProduct.map_tmul, Module.End.one_apply,
          M.K_apply (-α i) l' _ hl', TensorProduct.smul_tmul']
        abel
      have e2 := LinearMap.congr_fun (hF i) ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w)
      simp only [LinearMap.comp_apply] at e2
      rw [e1, map_sub, map_sub, map_smul, tensorReduction_smul, constantCoeff_hadicPow, one_smul,
        e2, tensorReduction_tensorF π' π i (f i) (hπ' i) (hπ i), h w, h (N.F i w),
        TensorProduct.LieModule.lie_tmul_right, hπ' i, hπ i]
      abel
  have hm : m ∈ Submodule.span ℂ⟦X⟧ {u : M.M | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M)
      (js : List ι), v ∈ weightSpace M.H l ∧ (∀ i, M.E i v = 0) ∧ u = (js.map M.F).prod v} := by
    rw [hM]
    exact Submodule.mem_top
  induction hm using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, v, js, hv, hE, rfl⟩ := hu
    obtain ⟨_, -, h⟩ := key js l v hv hE
    exact h n
  | zero => rw [zero_tmul, map_zero, map_zero, map_zero, tmul_zero]
  | add a b _ _ ha hb => rw [add_tmul, map_add, map_add, ha, hb, map_add, tmul_add]
  | smul r a _ ha =>
    rw [← TensorProduct.smul_tmul', map_smul, tensorReduction_smul, ha, π.map_smulₛₗ,
      TensorProduct.tmul_smul]

/-- The R-matrix braiding `M ⊗ N ⟶ N ⊗ M` reduces to the flip modulo `ħ`, for reductions `π` of
`M` and `π'` of `N` that carry each `F i` to the action of an element `f i` of a Lie algebra. -/
theorem IsRMatrixBraiding.tensorReduction_apply {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c)
    (π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V)
    (π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W) (f : ι → g)
    (hπ : ∀ i m, π (M.F i m) = ⁅f i, π m⁆) (hπ' : ∀ i n, π' (N.F i n) = ⁅f i, π' n⁆)
    (m : M.M) (n : N.M) :
    tensorReduction π' π (c.hom (m ⊗ₜ[ℂ⟦X⟧] n)) = π' n ⊗ₜ[ℂ] π m :=
  tensorReduction_apply_aux c.hom c.comm_F hc.1 π π' f hπ hπ' (span_highestWeight_eq_top M) m n

end Link

section LinkDeformation

variable {g : Type*} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g] [LieAlgebra.IsSemisimple ℂ g] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {H : LieSubalgebra ℂ g} {Λ : AddSubgroup (Module.Dual ℂ H)}
  {B : LinearMap.BilinForm ℂ (Module.Dual ℂ H)} {b : LieAlgebra.Basis ι H}
  [IsCartanForm B b.baseSupp] [Fact (∀ i, b.baseSupp i ∈ Λ)] {M N : HadicWeightRep Λ B b.baseSupp} {V W : Type*} [AddCommGroup V] [Module ℂ V]
  [LieRingModule g V] [LieModule ℂ g V] [AddCommGroup W] [Module ℂ W] [LieRingModule g W]
  [LieModule ℂ g W] {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] V}
  {π' : N.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] W}

/-- The R-matrix braiding `M ⊗ N ⟶ N ⊗ M` of a deformation `M` of `V` and a deformation `N` of
`W` reduces to the flip `V ⊗ W → W ⊗ V` of the modules of the Lie algebra. -/
theorem IsDeformation.tensorReduction_braiding (hM : IsDeformation b M V π)
    (hN : IsDeformation b N W π') {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c)
    (m : M.M) (n : N.M) :
    tensorReduction π' π (c.hom (m ⊗ₜ[ℂ⟦X⟧] n)) = π' n ⊗ₜ[ℂ] π m :=
  hc.tensorReduction_apply π π' b.f hM.2.2.2.2.1 hN.2.2.2.2.1 m n

end LinkDeformation

section LinkSl2

open Sl2Chevalley SpecialLinear

variable (B : LinearMap.BilinForm ℂ (Module.Dual ℂ (cartan ℂ)))
  [IsCartanForm B (basis ℂ).baseSupp]

/-- Every R-matrix braiding of the tensor square of the fundamental representation of the
quantum group of `sl₂` reduces, along the constant coefficients, to the flip of `ℂ² ⊗ ℂ²`. -/
theorem IsRMatrixBraiding.tensorReduction_sl2Deform (hB : B sl2Weight sl2Weight ≠ 0)
    {c : sl2Deform B ⊗ sl2Deform B ⟶ sl2Deform B ⊗ sl2Deform B} (hc : IsRMatrixBraiding c)
    (v w : Fin 2 → ℂ⟦X⟧) :
    tensorReduction (M := sl2Deform B) (N := sl2Deform B) constPi constPi
      (c.hom (v ⊗ₜ[ℂ⟦X⟧] w)) = constPi w ⊗ₜ[ℂ] constPi v :=
  (isDeformation_sl2Deform B hB).tensorReduction_braiding (isDeformation_sl2Deform B hB) hc
    v w

end LinkSl2

/-! ### The R-matrix braiding of a deformation of the defining module of `sl₂` -/

section FundBraiding

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥]

theorem hadicPow_mul_hadicPow_neg (c : ℂ) :
    (hadicPow c : ℂ⟦X⟧) * (hadicPow (-c) : ℂ⟦X⟧) = 1 := by
  rw [← Units.val_mul, ← hadicPow_add, add_neg_cancel, hadicPow_zero, Units.val_one]

theorem hadicPow_two_mul (c : ℂ) :
    (hadicPow (2 * c) : ℂ⟦X⟧) = (hadicPow c : ℂ⟦X⟧) * (hadicPow c : ℂ⟦X⟧) := by
  rw [← Units.val_mul, ← hadicPow_add, two_mul]

theorem hadicPow_neg_two_mul (c : ℂ) :
    (hadicPow (-(2 * c)) : ℂ⟦X⟧) = (hadicPow (-c) : ℂ⟦X⟧) * (hadicPow (-c) : ℂ⟦X⟧) := by
  rw [← Units.val_mul, ← hadicPow_add]
  congr 2
  ring

theorem diagK_neg_apply (c : ℂ) (v : Fin 2 → ℂ⟦X⟧) :
    diagK (-c) v = ![(hadicPow (-c) : ℂ⟦X⟧) * v 0, (hadicPow c : ℂ⟦X⟧) * v 1] := by
  rw [diagK_apply, neg_neg]

/-- The braiding of the fundamental representation of a datum of rank one with itself, as a
linear map, when `(ω, ω) = c`: the flip composed with `R₀ Θ`, where `Θ = 1 + (q_i - q_i⁻¹) E ⊗ F`
with `q_i = q ^ (2 c)` and `R₀` multiplies `v ⊗ w` by `q ^ (l, m)` for `v` of weight `l` and `w`
of weight `m`. -/
def rankOneBraidMap (c : ℂ) : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
    (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) :=
  (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap ∘ₗ
    (TensorProduct.map fundProjPlus (diagK c) + TensorProduct.map fundProjMinus (diagK (-c))) ∘ₗ
    (LinearMap.id + ((hadicPow (2 * c) : ℂ⟦X⟧) - (hadicPow (-(2 * c)) : ℂ⟦X⟧)) •
      TensorProduct.map fundE fundF)

theorem rankOneBraidMap_tmul (c : ℂ) (v w : Fin 2 → ℂ⟦X⟧) :
    rankOneBraidMap c (v ⊗ₜ[ℂ⟦X⟧] w) =
      ![(hadicPow c : ℂ⟦X⟧) * w 0, (hadicPow (-c) : ℂ⟦X⟧) * w 1] ⊗ₜ[ℂ⟦X⟧] ![v 0, 0] +
        ![(hadicPow (-c) : ℂ⟦X⟧) * w 0, (hadicPow c : ℂ⟦X⟧) * w 1] ⊗ₜ[ℂ⟦X⟧] ![0, v 1] +
        ((hadicPow c : ℂ⟦X⟧) * (hadicPow c : ℂ⟦X⟧) -
          (hadicPow (-c) : ℂ⟦X⟧) * (hadicPow (-c) : ℂ⟦X⟧)) •
          (![0, (hadicPow (-c) : ℂ⟦X⟧) * w 0] ⊗ₜ[ℂ⟦X⟧] ![v 1, 0]) := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [rankOneBraidMap, fundCoord_tmul, fundE_apply, fundF_apply, diagK_apply,
    fundProjPlus_apply, fundProjMinus_apply, hadicPow_two_mul, hadicPow_neg_two_mul,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]

theorem rankOneBraidMap_comp_H (c y : ℂ) :
    rankOneBraidMap c ∘ₗ (TensorProduct.map (fundH y) 1 + TensorProduct.map 1 (fundH y)) =
      (TensorProduct.map (fundH y) 1 + TensorProduct.map 1 (fundH y)) ∘ₗ rankOneBraidMap c := by
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [rankOneBraidMap_tmul, fundCoord_tmul, fundH_apply, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff] <;> ring

theorem rankOneBraidMap_comp_E (c : ℂ) :
    rankOneBraidMap c ∘ₗ
        (TensorProduct.map fundE (diagK (2 * c)) + TensorProduct.map 1 fundE) =
      (TensorProduct.map fundE (diagK (2 * c)) + TensorProduct.map 1 fundE) ∘ₗ
        rankOneBraidMap c := by
  have hst := hadicPow_mul_hadicPow_neg c
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [rankOneBraidMap_tmul, fundCoord_tmul, fundE_apply, diagK_apply, hadicPow_two_mul,
    hadicPow_neg_two_mul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

theorem rankOneBraidMap_comp_F (c : ℂ) :
    rankOneBraidMap c ∘ₗ
        (TensorProduct.map fundF 1 + TensorProduct.map (diagK (-(2 * c))) fundF) =
      (TensorProduct.map fundF 1 + TensorProduct.map (diagK (-(2 * c))) fundF) ∘ₗ
        rankOneBraidMap c := by
  have hst := hadicPow_mul_hadicPow_neg c
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [rankOneBraidMap_tmul, fundCoord_tmul, fundF_apply, diagK_apply, hadicPow_two_mul,
    hadicPow_neg_two_mul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

theorem rankOneBraidMap_comp_E' (c k : ℂ) (h : k = 2 * c) :
    rankOneBraidMap c ∘ₗ
        (TensorProduct.map fundE (diagK k) + TensorProduct.map 1 fundE) =
      (TensorProduct.map fundE (diagK k) + TensorProduct.map 1 fundE) ∘ₗ
        rankOneBraidMap c := by
  subst h
  exact rankOneBraidMap_comp_E c

theorem rankOneBraidMap_comp_F' (c k : ℂ) (h : k = -(2 * c)) :
    rankOneBraidMap c ∘ₗ
        (TensorProduct.map fundF 1 + TensorProduct.map (diagK k) fundF) =
      (TensorProduct.map fundF 1 + TensorProduct.map (diagK k) fundF) ∘ₗ
        rankOneBraidMap c := by
  subst h
  exact rankOneBraidMap_comp_F c

/-- The braiding of the fundamental representation of a datum of rank one with itself, as a
morphism of weight representations: the flip composed with `R₀ Θ`. -/
def rankOneBraiding (ω : Module.Dual ℂ 𝔥) (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (α : Unit → Module.Dual ℂ 𝔥) [IsCartanForm B α]
    (hα : ∀ i, α i = (2 : ℂ) • ω) :
    rankOneFund ω B α hα ⊗ rankOneFund ω B α hα ⟶
      rankOneFund ω B α hα ⊗ rankOneFund ω B α hα where
  hom := rankOneBraidMap (B ω ω)
  comm_H := fun x => rankOneBraidMap_comp_H (B ω ω) (ω x)
  comm_E := fun i => rankOneBraidMap_comp_E' (B ω ω) (pairing B ω (α i)) (by
    simp only [pairing, hα i, map_smul, LinearMap.smul_apply, smul_eq_mul]
    ring)
  comm_F := fun i => rankOneBraidMap_comp_F' (B ω ω) (pairing B ω (-α i)) (by
    simp only [pairing, hα i, map_smul, map_neg, LinearMap.smul_apply, LinearMap.neg_apply,
      smul_eq_mul]
    ring)

theorem rankOneBraidMap_highest_aux (ω : Module.Dual ℂ 𝔥)
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (x₀ : 𝔥) (hx₀ : ω x₀ = 1)
    (l m : Module.Dual ℂ 𝔥) (v w : Fin 2 → ℂ⟦X⟧)
    (hv : v ∈ weightSpace (fun x => fundH (ω x)) l) (hE : fundE v = 0)
    (hw : w ∈ weightSpace (fun x => fundH (ω x)) m) :
    rankOneBraidMap (B ω ω) (v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  have hv1 : v 1 = 0 := by
    have h := congrFun hE 0
    rw [fundE_apply] at h
    exact h
  have hne : ω ≠ -ω := by
    intro h
    have h1 := LinearMap.congr_fun h x₀
    rw [LinearMap.neg_apply, hx₀] at h1
    norm_num at h1
  have hpp : pairing B ω ω = B ω ω := by
    simp only [pairing]
    ring
  have hpm : pairing B ω (-ω) = -B ω ω := by
    simp only [pairing, map_neg, LinearMap.neg_apply]
    ring
  obtain ⟨hv0, -⟩ := (mem_weightSpace_fundH_comp ω).mp hv
  obtain ⟨hw0, hw1⟩ := (mem_weightSpace_fundH_comp ω).mp hw
  rcases hv0 with hv0 | hl
  · have hvz : v = 0 := by
      funext i
      fin_cases i
      · exact hv0
      · exact hv1
    rw [hvz, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
  · rcases hw0 with hw0 | hm
    · rcases hw1 with hw1 | hm
      · have hwz : w = 0 := by
          funext i
          fin_cases i
          · exact hw0
          · exact hw1
        rw [hwz, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]
      · rw [hl, hm, hpm]
        refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
        simp [rankOneBraidMap_tmul, fundCoord_tmul, hv1, hw0, mul_assoc]
    · have hw1' : w 1 = 0 := by
        rcases hw1 with hw1 | hm'
        · exact hw1
        · exact absurd (hm.symm.trans hm') hne
      rw [hl, hm, hpp]
      refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
      simp [rankOneBraidMap_tmul, fundCoord_tmul, hv1, hw1', mul_assoc]

/-- The flip composed with `R₀ Θ` is an R-matrix braiding of the fundamental representation of a
datum of rank one with itself, when the fundamental weight `ω` is not zero. -/
theorem isRMatrixBraiding_rankOneBraiding (ω : Module.Dual ℂ 𝔥)
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)) (α : Unit → Module.Dual ℂ 𝔥)
    [IsCartanForm B α]
    (hα : ∀ i, α i = (2 : ℂ) • ω) (x₀ : 𝔥) (hx₀ : ω x₀ = 1) :
    IsRMatrixBraiding (rankOneBraiding ω B α hα) :=
  (isRMatrixBraiding_iff _).mpr fun l m v w hv hE hw =>
    rankOneBraidMap_highest_aux ω B x₀ hx₀ l m v w hv (hE ()) hw

end FundBraiding

section BraidingSl2

open Sl2Chevalley SpecialLinear

variable {B : LinearMap.BilinForm ℂ (Module.Dual ℂ (cartan ℂ))}
  [IsCartanForm B (basis ℂ).baseSupp]
  {M : HadicWeightRep (⊤ : AddSubgroup (Module.Dual ℂ (cartan ℂ))) B (basis ℂ).baseSupp}
  {π : M.M →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] (Fin 2 → ℂ)}

/-- The tensor square of a deformation `M` of the defining module `ℂ²` of `sl₂` has exactly one
R-matrix braiding, and this braiding reduces to the flip of `ℂ² ⊗ ℂ²`. -/
theorem IsDeformation.exists_isRMatrixBraiding_sl2
    (hd : IsDeformation (basis ℂ) M (Fin 2 → ℂ) π) :
    ∃ c : M ⊗ M ⟶ M ⊗ M, IsRMatrixBraiding c ∧ (∀ c', IsRMatrixBraiding c' → c' = c) ∧
      ∀ m n : M.M, tensorReduction π π (c.hom (m ⊗ₜ[ℂ⟦X⟧] n)) = π n ⊗ₜ[ℂ] π m := by
  obtain ⟨φ, -⟩ := hd.exists_iso_sl2Deform
  have hc := (isRMatrixBraiding_rankOneBraiding sl2Weight B (basis ℂ).baseSupp baseSupp_basis
    ((basis ℂ).h' ()) sl2Weight_h').conj φ φ
  exact ⟨_, hc, fun c' hc' => hc'.unique hc, fun m n => hd.tensorReduction_braiding hd hc m n⟩

end BraidingSl2

/-! ### A form with another Cartan matrix -/

section OtherCartanMatrix

/-- The Lie algebra `sl₃` over `ℂ` is semisimple: it has Chevalley generators of type `A₂`. -/
instance isSemisimple_sl3 : LieAlgebra.IsSemisimple ℂ (SpecialLinear.sl (Fin 3) ℂ) := by
  obtain ⟨H, b, hA⟩ := SpecialLinear.exists_basis_cartanMatrix_A (K := ℂ) (k := 2)
  have hb : ∀ i j, b.A i j = (CartanDatum.typeA 2).cartan j i := fun i j => by
    rw [hA]
    fin_cases i <;> fin_cases j <;> decide
  have : LieAlgebra.IsKilling ℂ (SpecialLinear.sl (Fin 3) ℂ) :=
    b.isKilling (CartanDatum.typeA 2) hb (b.isFiniteType_of_field (CartanDatum.typeA 2) hb)
  infer_instance

/-- The form of a quantum group has to have the Cartan matrix of the Lie algebra: for `sl₃` and a
form in which the two simple roots are orthogonal, the data of the Cartan matrix of type
`A₁ × A₁`, the trivial representation deforms no module along any map. -/
theorem exists_form_not_isDeformation_sl3 :
    ∃ (H : LieSubalgebra ℂ (SpecialLinear.sl (Fin 3) ℂ)) (b : LieAlgebra.Basis (Fin 2) H)
      (B : LinearMap.BilinForm ℂ (Module.Dual ℂ H))
      (_ : IsCartanForm B b.baseSupp),
      ∀ (π : (trivial (⊤ : AddSubgroup (Module.Dual ℂ H)) B b.baseSupp).M
          →ₛₗ[(constantCoeff : ℂ⟦X⟧ →+* ℂ)] TrivialLieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) ℂ),
        ¬ IsDeformation b (trivial ⊤ B b.baseSupp)
          (TrivialLieModule ℂ (SpecialLinear.sl (Fin 3) ℂ) ℂ) π := by
  obtain ⟨H, b, hA⟩ := SpecialLinear.exists_basis_cartanMatrix_A (K := ℂ) (k := 2)
  let c₀ : Module.Dual ℂ H →ₗ[ℂ] ℂ :=
    (1 / 3 : ℂ) • ((2 : ℂ) • LinearMap.applyₗ (b.h' 0) + LinearMap.applyₗ (b.h' 1))
  let c₁ : Module.Dual ℂ H →ₗ[ℂ] ℂ :=
    (1 / 3 : ℂ) • (LinearMap.applyₗ (b.h' 0) + (2 : ℂ) • LinearMap.applyₗ (b.h' 1))
  let B : LinearMap.BilinForm ℂ (Module.Dual ℂ H) :=
    (LinearMap.mul ℂ ℂ).compl₁₂ c₀ c₀ + (LinearMap.mul ℂ ℂ).compl₁₂ c₁ c₁
  have h₀ : c₀ (b.baseSupp 0) = 1 ∧ c₀ (b.baseSupp 1) = 0 := by
    constructor <;> simp [c₀, b.baseSupp_apply_h', hA, CartanMatrix.A] <;> norm_num
  have h₁ : c₁ (b.baseSupp 0) = 0 ∧ c₁ (b.baseSupp 1) = 1 := by
    constructor <;> simp [c₁, b.baseSupp_apply_h', hA, CartanMatrix.A] <;> norm_num
  have hB_apply : ∀ l m, B l m = c₀ l * c₀ m + c₁ l * c₁ m := fun l m => rfl
  clear_value B c₀ c₁
  have hG : ∀ i j : Fin 2, B (b.baseSupp i) (b.baseSupp j) = if i = j then 1 else 0 := by
    intro i j
    rw [hB_apply]
    fin_cases i <;> fin_cases j <;> simp [h₀.1, h₀.2, h₁.1, h₁.2]
  have hB : IsCartanForm B b.baseSupp := by
    refine ⟨⟨fun l m => ?_⟩, ?_, fun i => ?_,
      fun i => exists_coroot_of_finiteDimensional _ (by simp [hG]), fun i j hij => ⟨0, ?_⟩⟩
    · rw [hB_apply, hB_apply]
      ring
    · refine Fintype.linearIndependent_iff.mpr fun t ht i => ?_
      have e := LinearMap.congr_fun (congrArg B ht) (b.baseSupp i)
      rw [map_sum, map_zero, LinearMap.zero_apply, LinearMap.sum_apply] at e
      simpa [hG] using e
    · simp [hG]
    · simp [hG, hij]
  refine ⟨H, b, B, hB, fun π h => ?_⟩
  have h2 := h.two_mul_pairing_div 0 1
  simp [pairing, hG, hA, CartanMatrix.A] at h2

end OtherCartanMatrix

end

end QuantumGroup.HadicWeightRep
