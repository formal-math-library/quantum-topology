import Canon.QuantumGroup.HadicWeightRepBraiding
import Canon.QuantumGroup.HadicWeightRep.Sanity
import Canon.QuantumGroup.RMatrixBraiding
import Mathlib.CategoryTheory.Monoidal.Braided.Basic
import Mathlib.RingTheory.Nakayama
import Canon.Lemmas.QuantumGroup.HadicBraidingSeries
import Canon.Lemmas.QuantumGroup.HadicHighestGeneration
import Canon.Lemmas.QuantumGroup.HadicRankOne
import Canon.Lemmas.QuantumGroup.HadicRescaleBraiding
import Canon.Lemmas.QuantumGroup.Sl2Braiding
import Canon.Lemmas.QuantumGroup.TensorAction
import Canon.Lemmas.FurtherTheory.FockRosly.UniversalBraiding

/-!
# Tests for the tensor category of weight representations and its R-matrix braidings

The unit, the tensor product of morphisms and the constraints of the monoidal category of weight
representations of the h-adic quantum group are computed, and the braidings given by the universal
R-matrix are tested:

* for every Cartan datum each representation is spanned by the vectors obtained from highest
  weight vectors by the operators `F i`, so that their underlying linear maps, those that commute
  with the action of the quantum group through the coproduct and have the prescribed values on
  highest weight vectors, are determined;
* they are natural, satisfy the first hexagon identity, and are the unit constraints on the
  unit;
* on a one-dimensional representation of weight `l` the only one is the flip composed with the
  action of `K_l`;
* there is at most one on each pair of representations;
* for every Cartan datum there is one on each pair of representations, and they make the weight
  representations a braided category;
* multiplying the form by a non-zero number `c` replaces `ħ` by `c ħ` in them;
* on the tensor square of the fundamental representation `V` of the quantum group of `sl₂` the
  only one is the flip composed with `R₀ (1 + (q - q⁻¹) E ⊗ F)`; its values on the four basis
  tensors and its quadratic relation are computed, it satisfies the braid relation on
  `(V ⊗ V) ⊗ V` and the second hexagon identity, it is the flip at `ħ = 0` and not an
  involution, and its inverse and the multiplication by `q ^ (1/2)` are morphisms that are not
  R-matrix braidings;
* its matrix in the basis `v_i ⊗ v_j` is, over the field of fractions of `ℂ⟦X⟧`, the matrix of
  the braiding `QuantumGroup.IsRMatrixBraiding` of the two-dimensional module of the quantum group
  of `sl₂` over a field, at the parameter `s = q ^ (1/2)`;
* the series of the R-matrix along a simple root follows from the other properties; its first
  two terms are computed on the tensors `F_i v ⊗ w`, and its term `n = 2` on the tensor square of
  `V ⊗ V`, which has an R-matrix braiding with itself by the two hexagon identities;
* when the second vector is killed by every `F j`, only the factor `R₀` of the R-matrix
  contributes;
* when there is one simple root the value of this braiding on any two weight vectors is the
  terminating series of the R-matrix: the counterpart, for formal `q = exp ħ`, of Exercise 8.3.13
  of Etingof et al., whose `q` is a number;
* the four terms of the series, up to `n = 3`, are computed on the four-dimensional strings of
  highest weight `3`, and such a string occurs in `V ⊗ (V ⊗ V)`.
-/

namespace QuantumGroup.HadicWeightRep

noncomputable section

open PowerSeries CategoryTheory MonoidalCategory TensorProduct

section General

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

theorem comp_hom {M N P : HadicWeightRep Λ B α} (f : M ⟶ N) (g : N ⟶ P) :
    (f ≫ g).hom = g.hom ∘ₗ f.hom :=
  rfl

theorem tensorUnit_H (x : 𝔥) : (𝟙_ (HadicWeightRep Λ B α)).H x = 0 :=
  rfl

theorem tensorUnit_E (i : ι) : (𝟙_ (HadicWeightRep Λ B α)).E i = 0 :=
  rfl

theorem tensorUnit_F (i : ι) : (𝟙_ (HadicWeightRep Λ B α)).F i = 0 :=
  rfl

theorem tensorUnit_K (μ : Module.Dual ℂ 𝔥) : (𝟙_ (HadicWeightRep Λ B α)).K μ = 1 :=
  rfl

theorem tensorObj_E (M N : HadicWeightRep Λ B α) (i : ι) :
    (M ⊗ N).E i = TensorProduct.map (M.E i) (N.K (α i)) + TensorProduct.map 1 (N.E i) :=
  rfl

theorem tensorObj_F (M N : HadicWeightRep Λ B α) (i : ι) :
    (M ⊗ N).F i = TensorProduct.map (M.F i) 1 + TensorProduct.map (M.K (-α i)) (N.F i) :=
  rfl

theorem tensorObj_H (M N : HadicWeightRep Λ B α) (x : 𝔥) :
    (M ⊗ N).H x = TensorProduct.map (M.H x) 1 + TensorProduct.map 1 (N.H x) :=
  rfl

theorem tensorHom_hom {M M' N N' : HadicWeightRep Λ B α} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ g).hom = TensorProduct.map f.hom g.hom :=
  rfl

theorem whiskerLeft_hom (M : HadicWeightRep Λ B α) {N N' : HadicWeightRep Λ B α} (g : N ⟶ N') :
    (M ◁ g).hom = TensorProduct.map LinearMap.id g.hom :=
  rfl

theorem whiskerRight_hom {M M' : HadicWeightRep Λ B α} (f : M ⟶ M') (N : HadicWeightRep Λ B α) :
    (f ▷ N).hom = TensorProduct.map f.hom LinearMap.id :=
  rfl

theorem associator_hom_hom (M N P : HadicWeightRep Λ B α) :
    (α_ M N P).hom.hom = (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).toLinearMap :=
  rfl

theorem associator_inv_hom (M N P : HadicWeightRep Λ B α) :
    (α_ M N P).inv.hom = (TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).symm.toLinearMap :=
  rfl

theorem leftUnitor_hom_hom (M : HadicWeightRep Λ B α) :
    (λ_ M).hom.hom = (TensorProduct.lid ℂ⟦X⟧ M.M).toLinearMap :=
  rfl

theorem rightUnitor_inv_hom (M : HadicWeightRep Λ B α) :
    (ρ_ M).inv.hom = (TensorProduct.rid ℂ⟦X⟧ M.M).symm.toLinearMap :=
  rfl

/-- Every weight representation is spanned by the vectors obtained by products of the operators
`F i` from the weight vectors killed by every `E i`, so prescribed values on those weight vectors
leave no freedom to a morphism. -/
theorem span_highestWeight_eq_top (M : HadicWeightRep Λ B α) :
    Submodule.span ℂ⟦X⟧ {u : M.M | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M) (js : List ι),
      v ∈ weightSpace M.H l ∧ (∀ i, M.E i v = 0) ∧ u = (js.map M.F).prod v} = ⊤ :=
  highestSpan_eq_top M

/-- The series along a simple root follows from the other property. A morphism
`c : M ⊗ N ⟶ N ⊗ M` is the R-matrix braiding exactly when it sends `v ⊗ w` to
`q ^ (l, m) • w ⊗ v` for `v` of weight `l` killed by every `E i` and `w` of weight `m`: a morphism
with these values commutes with the `F i` through the coproduct, which gives its values on the
tensors `F_i ^ k v ⊗ w`. -/
theorem isRMatrixBraiding_iff {M N : HadicWeightRep Λ B α} (c : M ⊗ N ⟶ N ⊗ M) :
    IsRMatrixBraiding c ↔
      ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
        (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
          c.hom (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) :=
  ⟨fun hc => hc.1, fun h => ⟨h, fun i l _ v _ k hv hE hw =>
    apply_pow_F_tmul_eq_comm_sum M N c.hom i (c.comm_F i) hv (hE i)
      (fun m w hw => h l m v w hv hE hw) k hw⟩⟩

/-- **The braiding follows the rescaling of `ħ`.**  The representations `M` for the form `B` and the
representations `Φ M` for the form `c B` correspond to each other by the replacement of `ħ` by
`c ħ`, and a morphism `M ⊗ N ⟶ N ⊗ M` is the braiding exactly when the morphism
`Φ M ⊗ Φ N ⟶ Φ N ⊗ Φ M` given by the same map is. -/
theorem exists_isRMatrixBraiding_smul_iff (c : ℂˣ) [IsCartanForm ((c : ℂ) • B) α] :
    ∃ (Φ : HadicWeightRep Λ B α → HadicWeightRep Λ ((c : ℂ) • B) α)
      (e : ∀ M : HadicWeightRep Λ B α, M.M →ₛₗ[rescale (c : ℂ)] (Φ M).M),
      (∀ M, Function.Bijective (e M) ∧ (∀ x v, e M (M.H x v) = (Φ M).H x (e M v)) ∧
        (∀ i v, e M (M.E i v) = (Φ M).E i (e M v)) ∧ ∀ i v, e M (M.F i v) = (Φ M).F i (e M v)) ∧
      ∀ (M N : HadicWeightRep Λ B α) (f : M ⊗ N ⟶ N ⊗ M), ∃ f' : Φ M ⊗ Φ N ⟶ Φ N ⊗ Φ M,
        (∀ t, f'.hom (TensorProduct.map (e M) (e N) t) = TensorProduct.map (e N) (e M) (f.hom t)) ∧
          (IsRMatrixBraiding f' ↔ IsRMatrixBraiding f) := by
  refine ⟨rescaled c fun _ _ => rfl, fun M => toRescaled c M.M, fun M =>
    ⟨⟨fun _ _ h => h, fun v => ⟨v, rfl⟩⟩, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
    fun M N f => ⟨rescaledFlipHom (fun _ _ => rfl) f,
      rescaledFlip_tensorToRescaled c (V := M.M) (W := N.M) f.hom, ?_⟩⟩
  rw [isRMatrixBraiding_iff, isRMatrixBraiding_iff]
  exact ⟨fun H l m v w hv hE hw => (rescaledFlipHom_tmul_eq_iff _ f l m v w).1 (H l m _ _
      ((toRescaled_mem_weightSpace_iff c M.H).2 hv) hE
      ((toRescaled_mem_weightSpace_iff c N.H).2 hw)),
    fun H l m v w hv hE hw => (rescaledFlipHom_tmul_eq_iff _ f l m v w).2 (H l m _ _
      ((toRescaled_mem_weightSpace_iff c M.H).1 hv) hE
      ((toRescaled_mem_weightSpace_iff c N.H).1 hw))⟩

/-- The quantum factorials at `q_i` are invertible power series, so that the division by
`[n]_{q_i}!` in the series of the R-matrix is a division. -/
theorem qFactorial_hadicPow_mul_inv (c : ℂ) (n : ℕ) :
    qFactorial (hadicPow c) n * (qFactorial (hadicPow c) n)⁻¹ = 1 :=
  PowerSeries.mul_inv_cancel _ (constantCoeff_qFactorial_hadicPow_ne_zero c n)

/-- The first two terms of the series. An R-matrix braiding `c` sends `F_i v ⊗ w`, for a vector
`v` of weight `l` killed by every `E j` and a vector `w` of weight `m`, to
`q ^ (l - α_i, m) • w ⊗ F_i v + (q ^ (l, α_i) - q ^ (-(l, α_i))) q ^ (l, m - α_i) • F_i w ⊗ v`:
the second term comes from the term `(q_i - q_i⁻¹) E_i ⊗ F_i` of the R-matrix, as
`(q_i - q_i⁻¹) E_i F_i v = (q ^ (l, α_i) - q ^ (-(l, α_i))) v`. -/
theorem IsRMatrixBraiding.apply_F_tmul {M N : HadicWeightRep Λ B α} {c : M ⊗ N ⟶ N ⊗ M}
    (hc : IsRMatrixBraiding c) (i : ι) {l m : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M}
    (hv : v ∈ weightSpace M.H l) (hE : ∀ j, M.E j v = 0) (hw : w ∈ weightSpace N.H m) :
    c.hom (M.F i v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing B (l - α i) m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] M.F i v) +
        (((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) - (hadicPow (-pairing B l (α i)) : ℂ⟦X⟧)) *
          (hadicPow (pairing B l (m - α i)) : ℂ⟦X⟧)) • (N.F i w ⊗ₜ[ℂ⟦X⟧] v) := by
  have h := hc.2 i l m v w 1 hv hE hw
  have hEF := smul_E_F_apply M i hv
  rw [hE i, map_zero, smul_zero, zero_add, cartanScalar] at hEF
  have h0 : qFactorial (hadicPow (B (α i) (α i) / 2)) 0 = 1 := Finset.prod_range_zero _
  have h1 : qFactorial (hadicPow (B (α i) (α i) / 2)) 1 = 1 := by
    simp [qFactorial, qInt]
  rw [pow_one] at h
  change (_ : N.M ⊗[ℂ⟦X⟧] M.M) = _
  rw [h, Finset.sum_range_succ, Finset.sum_range_one, map_add, map_smul, map_smul,
    TensorProduct.comm_tmul, TensorProduct.comm_tmul, h0, h1, inv_one]
  simp only [Nat.zero_mul, Nat.sub_self, Nat.zero_div, pow_zero, pow_one, Module.End.one_apply,
    zero_smul, one_smul, add_zero, sub_zero, sub_add_cancel, one_mul, mul_one]
  rw [add_right_inj, mul_comm, mul_smul, ← TensorProduct.tmul_smul, hEF, TensorProduct.tmul_smul,
    smul_smul, mul_comm]

/-- When the second vector is killed by every `F j`, of the R-matrix only the factor `R₀`
contributes on every vector of the spanning set of `M`: an R-matrix braiding `c` sends `u ⊗ w` to
`q ^ (l - α_{j₁} - ⋯ - α_{j_r}, m) • w ⊗ u` for `u = F_{j₁} ⋯ F_{j_r} v`, where `v` is a vector of
weight `l` killed by every `E i` and `w` is a vector of weight `m` killed by every `F j`. -/
theorem IsRMatrixBraiding.apply_prod_F_tmul_of_F_eq_zero {M N : HadicWeightRep Λ B α}
    {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c) {l m : Module.Dual ℂ 𝔥} {v : M.M} {w : N.M}
    (hv : v ∈ weightSpace M.H l) (hE : ∀ i, M.E i v = 0) (hw : w ∈ weightSpace N.H m)
    (hF : ∀ j, N.F j w = 0) (js : List ι) :
    c.hom ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing B (l - (js.map α).sum) m) : ℂ⟦X⟧) •
        (w ⊗ₜ[ℂ⟦X⟧] (js.map M.F).prod v) := by
  induction js with
  | nil => simpa using hc.1 l m v w hv hE hw
  | cons j js ih =>
    have h1 : tensorF M N j ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w) =
        M.F j ((js.map M.F).prod v) ⊗ₜ[ℂ⟦X⟧] w := by
      rw [tensorF, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, hF j,
        TensorProduct.tmul_zero, add_zero, Module.End.one_apply]
    have h3 : tensorF N M j (w ⊗ₜ[ℂ⟦X⟧] (js.map M.F).prod v) =
        (hadicPow (pairing B m (-α j)) : ℂ⟦X⟧) •
          (w ⊗ₜ[ℂ⟦X⟧] M.F j ((js.map M.F).prod v)) := by
      rw [tensorF, LinearMap.add_apply, TensorProduct.map_tmul, TensorProduct.map_tmul, hF j,
        TensorProduct.zero_tmul, zero_add, N.K_apply _ _ _ hw, TensorProduct.smul_tmul']
    have h2 : c.hom (tensorF M N j ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w)) =
        tensorF N M j (c.hom ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w)) :=
      LinearMap.congr_fun (c.comm_F j) ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w)
    rw [h1, ih, map_smul, h3, smul_smul, ← Units.val_mul, ← hadicPow_add] at h2
    rw [List.map_cons, List.prod_cons, Module.End.mul_apply, h2, List.map_cons, List.sum_cons]
    congr 3
    rw [pairing_neg_right, pairing_comm B m, ← sub_sub, pairing_sub_left, pairing_sub_left,
      pairing_sub_left]
    ring

/-- The linear map `f : M ⊗ N → N ⊗ M` commutes with the action of the quantum group on the two
tensor products through the coproduct `Δ H = H ⊗ 1 + 1 ⊗ H`, `Δ E_i = E_i ⊗ K_i + 1 ⊗ E_i`,
`Δ F_i = F_i ⊗ 1 + K_i⁻¹ ⊗ F_i`. -/
def CommutesWithCoproduct (M N : HadicWeightRep Λ B α)
    (f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M) : Prop :=
  (∀ x, f ∘ₗ (TensorProduct.map (M.H x) LinearMap.id + TensorProduct.map LinearMap.id (N.H x)) =
      (TensorProduct.map (N.H x) LinearMap.id + TensorProduct.map LinearMap.id (M.H x)) ∘ₗ f) ∧
    (∀ i, f ∘ₗ (TensorProduct.map (M.E i) (N.K (α i)) + TensorProduct.map LinearMap.id (N.E i)) =
      (TensorProduct.map (N.E i) (M.K (α i)) + TensorProduct.map LinearMap.id (M.E i)) ∘ₗ f) ∧
    ∀ i, f ∘ₗ (TensorProduct.map (M.F i) LinearMap.id + TensorProduct.map (M.K (-α i)) (N.F i)) =
      (TensorProduct.map (N.F i) LinearMap.id + TensorProduct.map (N.K (-α i)) (M.F i)) ∘ₗ f

/-- A linear map `f : M ⊗ N → N ⊗ M` underlies an R-matrix braiding exactly when it commutes with
the action of the quantum group through the coproduct and sends `v ⊗ w` to
`q ^ (l, m) • w ⊗ v` for `v` of weight `l` killed by every `E i` and `w` of weight `m`: these
are the conditions that determine the map in `QuantumGroup.IsRMatrixBraiding`, for the quantum
group over a field. -/
theorem exists_isRMatrixBraiding_hom_eq_iff {M N : HadicWeightRep Λ B α}
    (f : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M) :
    (∃ c : M ⊗ N ⟶ N ⊗ M, IsRMatrixBraiding c ∧ c.hom = f) ↔
      CommutesWithCoproduct M N f ∧
        ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
          (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m →
            f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact ⟨⟨c.comm_H, c.comm_E, c.comm_F⟩, hc.1⟩
  · rintro ⟨⟨hH, hE, hF⟩, h⟩
    exact ⟨⟨f, hH, hE, hF⟩, (isRMatrixBraiding_iff _).mpr h, rfl⟩

/-- The R-matrix braiding is natural for isomorphisms. -/
theorem IsRMatrixBraiding.conj {M M' N N' : HadicWeightRep Λ B α} (f : M ≅ M') (g : N ≅ N')
    {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c) :
    IsRMatrixBraiding ((f.inv ⊗ₘ g.inv) ≫ c ≫ (g.hom ⊗ₘ f.hom)) := by
  refine (isRMatrixBraiding_iff _).mpr fun l m v w hv hE hw => ?_
  have hv' : f.inv.hom v ∈ weightSpace M.H l := Hom.map_mem_weightSpace f.inv hv
  have hw' : g.inv.hom w ∈ weightSpace N.H m := Hom.map_mem_weightSpace g.inv hw
  have hE' : ∀ i, M.E i (f.inv.hom v) = 0 := by
    intro i
    have h := LinearMap.congr_fun (f.inv.comm_E i) v
    simp only [LinearMap.comp_apply] at h
    rw [← h, hE i, map_zero]
  have hf : f.hom.hom (f.inv.hom v) = v := by
    have h := congrArg (fun k => k.hom v) f.inv_hom_id
    exact h
  have hg : g.hom.hom (g.inv.hom w) = w := by
    have h := congrArg (fun k => k.hom w) g.inv_hom_id
    exact h
  change TensorProduct.map g.hom.hom f.hom.hom
    (c.hom (TensorProduct.map f.inv.hom g.inv.hom (v ⊗ₜ[ℂ⟦X⟧] w))) = _
  rw [TensorProduct.map_tmul, hc.1 l m _ _ hv' hE' hw', map_smul, TensorProduct.map_tmul, hf,
    hg]

theorem hexagon_aux (M N P : HadicWeightRep Λ B α)
    (f₁ : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] N.M ⊗[ℂ⟦X⟧] M.M)
    (f₂ : M.M ⊗[ℂ⟦X⟧] P.M →ₗ[ℂ⟦X⟧] P.M ⊗[ℂ⟦X⟧] M.M) (l m : Module.Dual ℂ 𝔥) (v : M.M)
    (h₁ : ∀ l₁ n, n ∈ weightSpace N.H l₁ →
      f₁ (v ⊗ₜ[ℂ⟦X⟧] n) = (hadicPow (pairing B l l₁) : ℂ⟦X⟧) • (n ⊗ₜ[ℂ⟦X⟧] v))
    (h₂ : ∀ l₂ p, p ∈ weightSpace P.H l₂ →
      f₂ (v ⊗ₜ[ℂ⟦X⟧] p) = (hadicPow (pairing B l l₂) : ℂ⟦X⟧) • (p ⊗ₜ[ℂ⟦X⟧] v))
    (z : N.M ⊗[ℂ⟦X⟧] P.M) (hz : z ∈ tensorWeightSpan N P m) :
    (TensorProduct.assoc ℂ⟦X⟧ N.M P.M M.M).symm (TensorProduct.map LinearMap.id f₂
        ((TensorProduct.assoc ℂ⟦X⟧ N.M M.M P.M) (TensorProduct.map f₁ LinearMap.id
          ((TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M).symm (v ⊗ₜ[ℂ⟦X⟧] z))))) =
        (hadicPow (pairing B l m) : ℂ⟦X⟧) • (z ⊗ₜ[ℂ⟦X⟧] v) := by
  induction hz using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨l₁, l₂, n, p, hn, hp, rfl, rfl⟩ := hz
    simp only [TensorProduct.assoc_symm_tmul, TensorProduct.assoc_tmul, TensorProduct.map_tmul,
      LinearMap.id_apply, h₁ l₁ n hn, h₂ l₂ p hp, ← TensorProduct.smul_tmul',
      TensorProduct.tmul_smul, map_smul, smul_smul]
    rw [pairing_add_right, hadicPow_add, Units.val_mul, mul_comm]
  | zero => simp
  | add z z' _ _ hz hz' =>
    simp only [TensorProduct.tmul_add, TensorProduct.add_tmul, map_add, smul_add, hz, hz']
  | smul a z _ hz =>
    simp only [TensorProduct.tmul_smul, map_smul, hz, ← TensorProduct.smul_tmul']
    rw [smul_comm]

/-- The first hexagon identity: the braiding of `M` with a tensor product `N ⊗ P` is the braiding
with `N` followed by the braiding with `P`. -/
theorem IsRMatrixBraiding.hexagon {M N P : HadicWeightRep Λ B α} {c₁ : M ⊗ N ⟶ N ⊗ M}
    {c₂ : M ⊗ P ⟶ P ⊗ M} (h₁ : IsRMatrixBraiding c₁) (h₂ : IsRMatrixBraiding c₂) :
    IsRMatrixBraiding
      ((α_ M N P).inv ≫ (c₁ ▷ P) ≫ (α_ N M P).hom ≫ (N ◁ c₂) ≫ (α_ N P M).inv) := by
  refine (isRMatrixBraiding_iff _).mpr fun l m v z hv hE hz => ?_
  have hz' : z ∈ tensorWeightSpan N P m := by
    rw [← weightSpace_tensorH]
    exact hz
  exact hexagon_aux M N P c₁.hom c₂.hom l m v (fun l₁ n hn => h₁.1 l l₁ v n hv hE hn)
    (fun l₂ p hp => h₂.1 l l₂ v p hv hE hp) z hz'

theorem tensorUnit_aux {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V]
    (H : 𝔥 → Module.End ℂ⟦X⟧ V) (hH : ⨆ l, weightSpace H l = ⊤)
    (B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥))
    (f : ℂ⟦X⟧ ⊗[ℂ⟦X⟧] V →ₗ[ℂ⟦X⟧] V ⊗[ℂ⟦X⟧] ℂ⟦X⟧) :
    (∀ (l m : Module.Dual ℂ 𝔥) (v : ℂ⟦X⟧) (w : V),
      v ∈ weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) l → w ∈ weightSpace H m →
        f (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing B l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v)) ↔
      ∀ w : V, f ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w) = w ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) := by
  constructor
  · intro hc w
    have h1 : (1 : ℂ⟦X⟧) ∈ weightSpace (fun _ : 𝔥 => (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) 0 := by
      rw [weightSpace_zero_zero]
      exact Submodule.mem_top
    have key : f ∘ₗ TensorProduct.mk ℂ⟦X⟧ ℂ⟦X⟧ V 1 =
        (TensorProduct.mk ℂ⟦X⟧ V ℂ⟦X⟧).flip 1 := by
      refine ext_of_iSup_weightSpace hH fun m w hw => ?_
      have h := hc 0 m 1 w h1 hw
      rw [pairing_zero_left, hadicPow_zero, Units.val_one, one_smul] at h
      exact h
    exact LinearMap.congr_fun key w
  · intro hc l m v w hv hw
    by_cases hl : l = 0
    · subst hl
      have h2 : (v ⊗ₜ[ℂ⟦X⟧] w : ℂ⟦X⟧ ⊗[ℂ⟦X⟧] V) = v • ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [pairing_zero_left, hadicPow_zero, Units.val_one, one_smul, h2, map_smul, hc w,
        ← TensorProduct.tmul_smul, smul_eq_mul, mul_one]
    · have hv0 : v = 0 := by
        rw [weightSpace_zero_of_ne hl] at hv
        exact (Submodule.mem_bot _).mp hv
      rw [hv0, TensorProduct.zero_tmul, TensorProduct.tmul_zero, map_zero, smul_zero]

/-- A morphism `𝟙 ⊗ N ⟶ N ⊗ 𝟙` is the R-matrix braiding exactly when it sends `1 ⊗ w` to
`w ⊗ 1`. -/
theorem isRMatrixBraiding_tensorUnit_iff (N : HadicWeightRep Λ B α)
    (c : 𝟙_ (HadicWeightRep Λ B α) ⊗ N ⟶ N ⊗ 𝟙_ (HadicWeightRep Λ B α)) :
    IsRMatrixBraiding c ↔
      ∀ w : N.M, c.hom ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w) = w ⊗ₜ[ℂ⟦X⟧] (1 : ℂ⟦X⟧) := by
  refine Iff.trans ?_ (tensorUnit_aux N.H N.iSup_weightSpace B c.hom)
  exact ⟨fun hc l m v w hv hw => hc.1 l m v w hv (fun _ => rfl) hw,
    fun hc => (isRMatrixBraiding_iff c).mpr fun l m v w hv _ hw => hc l m v w hv hw⟩

/-- The braiding of the unit with `N` is the composite of the unit constraints. -/
theorem isRMatrixBraiding_leftUnitor_hom_comp_rightUnitor_inv (N : HadicWeightRep Λ B α) :
    IsRMatrixBraiding ((λ_ N).hom ≫ (ρ_ N).inv) := by
  rw [isRMatrixBraiding_tensorUnit_iff]
  intro w
  change (TensorProduct.rid ℂ⟦X⟧ N.M).symm (TensorProduct.lid ℂ⟦X⟧ N.M ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w)) = _
  rw [TensorProduct.lid_tmul, one_smul, TensorProduct.rid_symm_apply]

theorem flipK_comp_map {V : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] (k b b' : Module.End ℂ⟦X⟧ V)
    (a : Module.End ℂ⟦X⟧ ℂ⟦X⟧) (h : k * b = b' * k) :
    ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id k) ∘ₗ
        TensorProduct.map a b =
      TensorProduct.map b' a ∘ₗ
        ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ V).toLinearMap ∘ₗ TensorProduct.map LinearMap.id k) := by
  refine TensorProduct.ext' fun r w => ?_
  have h' := LinearMap.congr_fun h w
  simp only [Module.End.mul_apply] at h'
  simp only [LinearMap.comp_apply, TensorProduct.map_tmul, LinearMap.id_apply,
    LinearEquiv.coe_coe, TensorProduct.comm_tmul, h']

theorem charBraiding_comm_H (N : HadicWeightRep Λ B α) (l : Module.Dual ℂ 𝔥) (x : 𝔥) :
    ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (N.K l)) ∘ₗ
        (TensorProduct.map (C (l x) • (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) 1 +
          TensorProduct.map 1 (N.H x)) =
      (TensorProduct.map (N.H x) 1 +
          TensorProduct.map 1 (C (l x) • (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧))) ∘ₗ
        ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (N.K l)) := by
  rw [LinearMap.comp_add, LinearMap.add_comp, flipK_comp_map (N.K l) 1 1 _ rfl,
    flipK_comp_map (N.K l) (N.H x) (N.H x) 1 (K_mul_H N l x), add_comm]

theorem charBraiding_comm_E (N : HadicWeightRep Λ B α) (l : Module.Dual ℂ 𝔥)
    (hα : ∀ i, pairing B l (α i) = 0) (i : ι) :
    ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (N.K l)) ∘ₗ
        (TensorProduct.map (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧) (N.K (α i)) +
          TensorProduct.map 1 (N.E i)) =
      (TensorProduct.map (N.E i) ((hadicPow (pairing B l (α i)) : ℂ⟦X⟧) •
            (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) +
          TensorProduct.map 1 (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) ∘ₗ
        ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (N.K l)) := by
  have h : N.K l * N.E i = N.E i * N.K l := by
    rw [K_mul_E, pairing_comm, hα i, hadicPow_zero, Units.val_one, one_smul]
  rw [hα i, hadicPow_zero, Units.val_one, one_smul, TensorProduct.map_zero_left,
    TensorProduct.map_zero_right, zero_add, add_zero, flipK_comp_map (N.K l) _ _ 1 h]

theorem charBraiding_comm_F (N : HadicWeightRep Λ B α) (l : Module.Dual ℂ 𝔥)
    (hα : ∀ i, pairing B l (α i) = 0) (i : ι) :
    ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ
        TensorProduct.map LinearMap.id (N.K l)) ∘ₗ
        (TensorProduct.map (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧) 1 +
          TensorProduct.map ((hadicPow (pairing B l (-α i)) : ℂ⟦X⟧) •
            (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) (N.F i)) =
      (TensorProduct.map (N.F i) 1 +
          TensorProduct.map (N.K (-α i)) (0 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) ∘ₗ
        ((TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id (N.K l)) := by
  have h : N.K l * N.F i = N.F i * N.K l := by
    rw [K_mul_F, pairing_comm, hα i, neg_zero, hadicPow_zero, Units.val_one, one_smul]
  rw [pairing_neg_right, hα i, neg_zero, hadicPow_zero, Units.val_one, one_smul,
    TensorProduct.map_zero_left, TensorProduct.map_zero_right, zero_add, add_zero,
    flipK_comp_map (N.K l) _ _ 1 h]

/-- The braiding of the one-dimensional representation of weight `l` with a weight representation
`N`: the flip composed with the action of `K_l` on `N`, so that `a ⊗ w` goes to
`q ^ (l, m) • w ⊗ a` for `w` of weight `m`. -/
def charBraiding (l : Module.Dual ℂ 𝔥) (hl : l ∈ Λ) (hα : ∀ i, pairing B l (α i) = 0)
    (N : HadicWeightRep Λ B α) : charRep l hl hα ⊗ N ⟶ N ⊗ charRep l hl hα where
  hom := (TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M).toLinearMap ∘ₗ TensorProduct.map LinearMap.id (N.K l)
  comm_H := charBraiding_comm_H N l
  comm_E := charBraiding_comm_E N l hα
  comm_F := charBraiding_comm_F N l hα

theorem charBraiding_apply_aux (N : HadicWeightRep Λ B α) (l l' m : Module.Dual ℂ 𝔥) (v : ℂ⟦X⟧)
    (w : N.M) (hv : v ∈ weightSpace (fun x : 𝔥 => C (l x) • (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) l')
    (hw : w ∈ weightSpace N.H m) :
    (TensorProduct.comm ℂ⟦X⟧ ℂ⟦X⟧ N.M) (TensorProduct.map LinearMap.id (N.K l)
      (v ⊗ₜ[ℂ⟦X⟧] w)) = (hadicPow (pairing B l' m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  rw [TensorProduct.map_tmul, TensorProduct.comm_tmul, N.K_apply l m w hw, LinearMap.id_apply,
    TensorProduct.smul_tmul']
  by_cases hv0 : v = 0
  · rw [hv0, TensorProduct.tmul_zero, TensorProduct.tmul_zero]
  · rw [eq_of_mem_weightSpace_smul_one hv hv0, pairing_comm]

theorem ext_one_tmul_aux {V W : Type*} [AddCommGroup V] [Module ℂ⟦X⟧ V] [AddCommGroup W]
    [Module ℂ⟦X⟧ W] (H : 𝔥 → Module.End ℂ⟦X⟧ V) (hH : ⨆ l, weightSpace H l = ⊤)
    (f g : ℂ⟦X⟧ ⊗[ℂ⟦X⟧] V →ₗ[ℂ⟦X⟧] W)
    (h : ∀ m, ∀ w ∈ weightSpace H m, f ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w) = g ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w)) :
    f = g := by
  have key : f ∘ₗ TensorProduct.mk ℂ⟦X⟧ ℂ⟦X⟧ V 1 = g ∘ₗ TensorProduct.mk ℂ⟦X⟧ ℂ⟦X⟧ V 1 :=
    ext_of_iSup_weightSpace hH fun m w hw => h m w hw
  refine TensorProduct.ext' fun a w => ?_
  have h2 : (a ⊗ₜ[ℂ⟦X⟧] w : ℂ⟦X⟧ ⊗[ℂ⟦X⟧] V) = a • ((1 : ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] w) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  have h3 := LinearMap.congr_fun key w
  simp only [LinearMap.comp_apply, TensorProduct.mk_apply] at h3
  rw [h2, map_smul, map_smul, h3]

/-- The flip composed with the action of `K_l` is the R-matrix braiding of the one-dimensional
representation of weight `l` with `N`. -/
theorem isRMatrixBraiding_charBraiding (l : Module.Dual ℂ 𝔥) (hl : l ∈ Λ)
    (hα : ∀ i, pairing B l (α i) = 0) (N : HadicWeightRep Λ B α) :
    IsRMatrixBraiding (charBraiding l hl hα N) :=
  (isRMatrixBraiding_iff _).mpr fun l' m v w hv _ hw => charBraiding_apply_aux N l l' m v w hv hw

/-- The R-matrix braiding of the one-dimensional representation of weight `l` with `N` is
unique: it is the flip composed with the action of `K_l`. -/
theorem isRMatrixBraiding_charRep_iff (l : Module.Dual ℂ 𝔥) (hl : l ∈ Λ)
    (hα : ∀ i, pairing B l (α i) = 0) (N : HadicWeightRep Λ B α)
    (c : charRep l hl hα ⊗ N ⟶ N ⊗ charRep l hl hα) :
    IsRMatrixBraiding c ↔ c = charBraiding l hl hα N := by
  constructor
  · intro hc
    have h1 : (1 : ℂ⟦X⟧) ∈ weightSpace (fun x : 𝔥 => C (l x) • (1 : Module.End ℂ⟦X⟧ ℂ⟦X⟧)) l := by
      rw [weightSpace_smul_one_self]
      exact Submodule.mem_top
    exact Hom.ext (ext_one_tmul_aux N.H N.iSup_weightSpace c.hom (charBraiding l hl hα N).hom
      fun m w hw => (hc.1 l m (1 : ℂ⟦X⟧) w h1 (fun _ => rfl) hw).trans
        (charBraiding_apply_aux N l l m 1 w h1 hw).symm)
  · rintro rfl
    exact isRMatrixBraiding_charBraiding l hl hα N

theorem eq_of_span_aux (M N : HadicWeightRep Λ B α) {P : Type*} [AddCommGroup P]
    [Module ℂ⟦X⟧ P] (FP : ι → Module.End ℂ⟦X⟧ P) (f f' : M.M ⊗[ℂ⟦X⟧] N.M →ₗ[ℂ⟦X⟧] P)
    (hF : ∀ i, f ∘ₗ tensorF M N i = FP i ∘ₗ f) (hF' : ∀ i, f' ∘ₗ tensorF M N i = FP i ∘ₗ f')
    (hhw : ∀ (l m : Module.Dual ℂ 𝔥) (v : M.M) (w : N.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → w ∈ weightSpace N.H m → f (v ⊗ₜ[ℂ⟦X⟧] w) = f' (v ⊗ₜ[ℂ⟦X⟧] w)) :
    f = f' := by
  have key : ∀ (js : List ι) (l : Module.Dual ℂ 𝔥) (v : M.M), v ∈ weightSpace M.H l →
      (∀ i, M.E i v = 0) → ∃ l', (js.map M.F).prod v ∈ weightSpace M.H l' ∧
        ∀ w, f ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w) = f' ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w) := by
    intro js
    induction js with
    | nil =>
      intro l v hv hE
      refine ⟨l, hv, fun w => ?_⟩
      have h : f ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v = f' ∘ₗ TensorProduct.mk ℂ⟦X⟧ M.M N.M v :=
        ext_of_iSup_weightSpace N.iSup_weightSpace fun m w hw => hhw l m v w hv hE hw
      exact LinearMap.congr_fun h w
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
      have e3 := LinearMap.congr_fun (hF' i) ((js.map M.F).prod v ⊗ₜ[ℂ⟦X⟧] w)
      simp only [LinearMap.comp_apply] at e2 e3
      rw [e1, map_sub, map_sub, map_smul, map_smul, e2, e3, h w, h (N.F i w)]
  refine TensorProduct.ext' fun u w => ?_
  have hu : u ∈ Submodule.span ℂ⟦X⟧ {u : M.M | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M)
      (js : List ι), v ∈ weightSpace M.H l ∧ (∀ i, M.E i v = 0) ∧ u = (js.map M.F).prod v} := by
    rw [span_highestWeight_eq_top M]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, v, js, hv, hE, rfl⟩ := hu
    obtain ⟨_, -, h⟩ := key js l v hv hE
    exact h w
  | zero => rw [TensorProduct.zero_tmul, map_zero, map_zero]
  | add a b _ _ ha hb => rw [TensorProduct.add_tmul, map_add, map_add, ha, hb]
  | smul r a _ ha => rw [← TensorProduct.smul_tmul', map_smul, map_smul, ha]

/-- There is at most one R-matrix braiding `M ⊗ N ⟶ N ⊗ M`: two morphisms with the prescribed
values on the tensors `v ⊗ w`, `v` a highest weight vector, agree on the tensors `u ⊗ w` for `u`
obtained from `v` by products of the operators `F i`, and these `u` span every `M`. -/
theorem IsRMatrixBraiding.unique {M N : HadicWeightRep Λ B α} {c c' : M ⊗ N ⟶ N ⊗ M}
    (hc : IsRMatrixBraiding c) (hc' : IsRMatrixBraiding c') : c = c' :=
  Hom.ext (eq_of_span_aux M N (tensorF N M) c.hom c'.hom c.comm_F c'.comm_F
    fun l m v w hv hE hw => (hc.1 l m v w hv hE hw).trans (hc'.1 l m v w hv hE hw).symm)

/-- The R-matrix braidings are natural: for morphisms `f : M ⟶ M'` and `g : N ⟶ N'` the R-matrix
braiding of `M'` with `N'` after `f ⊗ g` is `g ⊗ f` after the R-matrix braiding of `M` with
`N`. -/
theorem IsRMatrixBraiding.naturality {M M' N N' : HadicWeightRep Λ B α} {c : M ⊗ N ⟶ N ⊗ M}
    {c' : M' ⊗ N' ⟶ N' ⊗ M'} (hc : IsRMatrixBraiding c) (hc' : IsRMatrixBraiding c')
    (f : M ⟶ M') (g : N ⟶ N') : (f ⊗ₘ g) ≫ c' = c ≫ (g ⊗ₘ f) := by
  refine Hom.ext (eq_of_span_aux M N (tensorF N' M') _ _ ((f ⊗ₘ g) ≫ c').comm_F
    (c ≫ (g ⊗ₘ f)).comm_F fun l m v w hv hE hw => ?_)
  have hE' : ∀ i, M'.E i (f.hom v) = 0 := by
    intro i
    have h := LinearMap.congr_fun (f.comm_E i) v
    simp only [LinearMap.comp_apply] at h
    rw [← h, hE i, map_zero]
  change c'.hom (TensorProduct.map f.hom g.hom (v ⊗ₜ[ℂ⟦X⟧] w)) =
    TensorProduct.map g.hom f.hom (c.hom (v ⊗ₜ[ℂ⟦X⟧] w))
  rw [TensorProduct.map_tmul, hc'.1 l m _ _ (Hom.map_mem_weightSpace f hv) hE'
    (Hom.map_mem_weightSpace g hw), hc.1 l m v w hv hE hw, map_smul, TensorProduct.map_tmul]

/-- For every Cartan datum any two weight representations have an R-matrix braiding, and these
braidings make the weight representations a braided category, in exactly one way. -/
theorem existsUnique_braidedCategory_isRMatrixBraiding :
    ∃! b : BraidedCategory (HadicWeightRep Λ B α),
      ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (b.braiding M N).hom :=
  FurtherTheory.FockRosly.existsUnique_braidedCategory Λ B α

end General

section RankOne

variable {𝔥 : Type*} [AddCommGroup 𝔥] [Module ℂ 𝔥] {ι : Type*} [DecidableEq ι] [Unique ι]
  {Λ : AddSubgroup (Module.Dual ℂ 𝔥)} {B : LinearMap.BilinForm ℂ (Module.Dual ℂ 𝔥)}
  {α : ι → Module.Dual ℂ 𝔥} [IsCartanForm B α] [Fact (∀ i, α i ∈ Λ)]

theorem exists_isRMatrixBraiding_aux (M N : HadicWeightRep Λ B α) :
    ∃ (K : ℕ) (c : M ⊗ N ⟶ N ⊗ M),
      M.E default ^ K = 0 ∧ IsRMatrixBraiding c ∧ c.hom = flipSeries M N default K := by
  obtain ⟨K₀, hK₀⟩ := exists_pow_E_eq_zero M default
  have hK : M.E default ^ (K₀ + 1) = 0 := by rw [pow_succ, hK₀, zero_mul]
  refine ⟨K₀ + 1, ⟨flipSeries M N default (K₀ + 1), flipSeries_comp_H M N default _,
    fun i => ?_, fun i => ?_⟩, hK,
    (isRMatrixBraiding_iff _).mpr fun l m v w hv hE hw => ?_, rfl⟩
  · rw [Unique.eq_default i]
    exact flipSeries_comp_tensorE M N default hK
  · rw [Unique.eq_default i]
    exact flipSeries_comp_tensorF M N default hK
  · change flipSeries M N default (K₀ + 1) (v ⊗ₜ[ℂ⟦X⟧] w) = _
    rw [flipSeries_apply M N default _ hv hw, Finset.sum_range_succ', Finset.sum_eq_zero]
    · simp [flipCoeff, seriesCoeff, qFactorial]
    · intro n _
      rw [pow_succ (M.E default), Module.End.mul_apply, hE default, map_zero,
        TensorProduct.tmul_zero, smul_zero]

/-- With one simple root any two weight representations have exactly one R-matrix braiding. -/
theorem existsUnique_isRMatrixBraiding_of_unique (M N : HadicWeightRep Λ B α) :
    ∃! c : M ⊗ N ⟶ N ⊗ M, IsRMatrixBraiding c := by
  obtain ⟨K, c, -, hc, -⟩ := exists_isRMatrixBraiding_aux M N
  exact ⟨c, hc, fun c' hc' => hc'.unique hc⟩

omit [Unique ι] in
theorem flipSeries_apply_eq_sum (M N : HadicWeightRep Λ B α) (i : ι) {l m : Module.Dual ℂ 𝔥}
    {u : M.M} {w : N.M} (hu : u ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) {K K' : ℕ}
    (hK : (M.E i ^ K) u = 0) (hK' : M.E i ^ K' = 0) :
    flipSeries M N i K' (u ⊗ₜ[ℂ⟦X⟧] w) = ∑ n ∈ Finset.range K,
      ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ (n * (n - 1) / 2) *
          ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
            (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) ^ n *
          (qFactorial (hadicPow (B (α i) (α i) / 2)) n)⁻¹ *
          (hadicPow (pairing B (l + n • α i) (m - n • α i)) : ℂ⟦X⟧)) •
        ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) := by
  rw [flipSeries_apply M N i K' hu hw]
  have hkill : ∀ a b, (M.E i ^ a) u = 0 → a ≤ b → (M.E i ^ b) u = 0 := by
    intro a b ha hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    rw [add_comm, pow_add, Module.End.mul_apply, ha, map_zero]
  rcases le_total K K' with h | h
  · rw [← Finset.sum_subset (Finset.range_mono h) fun n _ hn => by
      rw [hkill K n hK (by simpa using hn), TensorProduct.tmul_zero, smul_zero]]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [flipCoeff, seriesCoeff, qDiff]
    congr 1
    ring
  · rw [Finset.sum_subset (Finset.range_mono h) fun n _ hn => by
      rw [hkill K' n (by rw [hK']; rfl) (by simpa using hn), TensorProduct.tmul_zero, smul_zero]]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [flipCoeff, seriesCoeff, qDiff]
    congr 1
    ring

/-- With one simple root the R-matrix braiding is the flip composed with the terminating series
`R₀ ∑ q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]! E ^ n ⊗ F ^ n` on every pair of weight
vectors: `u ⊗ w`, for `u` of weight `l` with `E ^ K u = 0` and `w` of weight `m`, goes to the sum
over `n < K` of `q_i ^ (n (n - 1) / 2) (q_i - q_i⁻¹) ^ n / [n]! q ^ (l + n α, m - n α)` times
`F ^ n w ⊗ E ^ n u`. -/
theorem IsRMatrixBraiding.apply_tmul_of_unique {M N : HadicWeightRep Λ B α}
    {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c) (i : ι) {l m : Module.Dual ℂ 𝔥} {u : M.M}
    {w : N.M} (hu : u ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) {K : ℕ}
    (hK : (M.E i ^ K) u = 0) :
    c.hom (u ⊗ₜ[ℂ⟦X⟧] w) = ∑ n ∈ Finset.range K,
      ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) ^ (n * (n - 1) / 2) *
          ((hadicPow (B (α i) (α i) / 2) : ℂ⟦X⟧) -
            (hadicPow (-(B (α i) (α i) / 2)) : ℂ⟦X⟧)) ^ n *
          (qFactorial (hadicPow (B (α i) (α i) / 2)) n)⁻¹ *
          (hadicPow (pairing B (l + n • α i) (m - n • α i)) : ℂ⟦X⟧)) •
        ((N.F i ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.E i ^ n) u) := by
  obtain ⟨K', c', hK', hc', he⟩ := exists_isRMatrixBraiding_aux M N
  obtain rfl : i = default := Unique.eq_default i
  rw [hc.unique hc']
  exact (LinearMap.congr_fun he _).trans (flipSeries_apply_eq_sum M N default hu hw hK hK')

omit [DecidableEq ι] [Unique ι] in
theorem flipCoeff_sub_one_mem_span (i : ι) (l m : Module.Dual ℂ 𝔥) (n : ℕ) :
    flipCoeff B α i l m n - (if n = 0 then 1 else 0) ∈ Ideal.span {(X : ℂ⟦X⟧)} := by
  rw [Ideal.mem_span_singleton, X_dvd_iff]
  rcases n with _ | n
  · simp [flipCoeff, seriesCoeff, qFactorial, constantCoeff_coe_hadicPow]
  · have h : constantCoeff (qDiff B α i) = 0 := by
      simp [qDiff, constantCoeff_coe_hadicPow]
    simp [flipCoeff, pow_succ, h]

/-- With one simple root the R-matrix braiding is bijective: at `ħ = 0` it is the flip. -/
theorem IsRMatrixBraiding.bijective_of_unique {M N : HadicWeightRep Λ B α} {c : M ⊗ N ⟶ N ⊗ M}
    (hc : IsRMatrixBraiding c) : Function.Bijective c.hom := by
  obtain ⟨K, c', hK, hc', he⟩ := exists_isRMatrixBraiding_aux M N
  rw [hc.unique hc']
  rw [he]
  set f := (TensorProduct.comm ℂ⟦X⟧ N.M M.M).toLinearMap ∘ₗ flipSeries M N default K with hf
  have hsub : ∀ z, z - f z ∈ Ideal.span {(X : ℂ⟦X⟧)} • (⊤ : Submodule ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M)) := by
    intro z
    suffices h : (Submodule.mkQ _).comp (LinearMap.id - f) =
        (0 : _ →ₗ[ℂ⟦X⟧] _ ⧸ Ideal.span {(X : ℂ⟦X⟧)} • (⊤ : Submodule ℂ⟦X⟧ (M.M ⊗[ℂ⟦X⟧] N.M))) from
      (Submodule.Quotient.mk_eq_zero _).mp (LinearMap.congr_fun h z)
    refine ext_tmul_weight M N fun l m u w hu hw => ?_
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    rcases K with _ | K
    · have h0 : u = 0 := by simpa using LinearMap.congr_fun hK u
      simp [h0]
    have h0 := flipCoeff_sub_one_mem_span (B := B) (α := α) default l m 0
    simp only [LinearMap.sub_apply, LinearMap.id_apply, hf, LinearMap.comp_apply,
      flipSeries_apply M N default _ hu hw, Finset.sum_range_succ', map_add, map_sum, map_smul,
      LinearEquiv.coe_coe, TensorProduct.comm_tmul, pow_zero, Module.End.one_apply, ← sub_sub]
    rw [sub_right_comm]
    refine sub_mem ?_ (Submodule.sum_mem _ fun n _ => ?_)
    · rw [← one_smul ℂ⟦X⟧ (u ⊗ₜ[ℂ⟦X⟧] w), smul_smul, ← sub_smul, mul_one, ← neg_sub, neg_smul]
      exact neg_mem (Submodule.smul_mem_smul (by simpa using h0) Submodule.mem_top)
    · exact Submodule.smul_mem_smul
        (by simpa using flipCoeff_sub_one_mem_span (B := B) (α := α) default l m (n + 1))
        Submodule.mem_top
  have hsurj : Function.Surjective f := LinearMap.range_eq_top.mp <| top_le_iff.mp <|
    Submodule.le_of_le_smul_of_le_jacobson_bot (Module.Finite.fg_top (R := ℂ⟦X⟧))
      (show Ideal.span {(X : ℂ⟦X⟧)} ≤ Ideal.jacobson ⊥ from (Ideal.span_singleton_le_iff_mem _).mpr
        (Ideal.mem_jacobson_bot.mpr fun y => by simp [isUnit_iff_constantCoeff]))
      fun z _ => Submodule.mem_sup.mpr ⟨f z, ⟨z, rfl⟩, z - f z, hsub z, by abel⟩
  have hbij : Function.Bijective f :=
    ⟨OrzechProperty.injective_of_surjective_endomorphism f hsurj, hsurj⟩
  exact ((TensorProduct.comm ℂ⟦X⟧ N.M M.M).bijective.of_comp_iff' _).mp hbij

theorem eq_of_tmul_eq_aux (M N P : HadicWeightRep Λ B α) {Q : Type*} [AddCommGroup Q]
    [Module ℂ⟦X⟧ Q] (FQ : Module.End ℂ⟦X⟧ Q)
    (f f' : (M.M ⊗[ℂ⟦X⟧] N.M) ⊗[ℂ⟦X⟧] P.M →ₗ[ℂ⟦X⟧] Q)
    (hF : f ∘ₗ (TensorProduct.map (tensorF M N default) 1 +
      TensorProduct.map (tensorK M N (-α default)) (P.F default)) = FQ ∘ₗ f)
    (hF' : f' ∘ₗ (TensorProduct.map (tensorF M N default) 1 +
      TensorProduct.map (tensorK M N (-α default)) (P.F default)) = FQ ∘ₗ f')
    (h : ∀ (l : Module.Dual ℂ 𝔥) (v : M.M), v ∈ weightSpace M.H l → M.E default v = 0 →
      ∀ (w : N.M) (x : P.M), f ((v ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x) = f' ((v ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x)) :
    f = f' := by
  have key : ∀ (k : ℕ) (l : Module.Dual ℂ 𝔥) (v : M.M), v ∈ weightSpace M.H l →
      M.E default v = 0 → ∀ (w : N.M) (x : P.M),
        f ((((M.F default ^ k) v) ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x) =
          f' ((((M.F default ^ k) v) ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x) := by
    intro k
    induction k with
    | zero =>
      intro l v hv hE w x
      simpa using h l v hv hE w x
    | succ k ih =>
      intro l v hv hE w x
      have hk := pow_F_mem_weightSpace M default hv k
      set u := (M.F default ^ k) v
      set s := (hadicPow (pairing B (l - k • α default) (-α default)) : ℂ⟦X⟧)
      have hs : ∀ w x, f ((u ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x) = f' ((u ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x) :=
        ih l v hv hE
      have e1 := LinearMap.congr_fun hF ((u ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x)
      have e2 := LinearMap.congr_fun hF' ((u ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x)
      simp only [LinearMap.comp_apply, LinearMap.add_apply, TensorProduct.map_tmul, tensorF,
        tensorK, Module.End.one_apply, M.K_apply _ _ _ hk, ← TensorProduct.smul_tmul',
        TensorProduct.add_tmul, map_add, map_smul, hs] at e1 e2
      rw [pow_succ', Module.End.mul_apply]
      exact add_right_cancel (add_right_cancel (e1.trans e2.symm))
  refine TensorProduct.ext_threefold fun u w x => ?_
  have hu : u ∈ Submodule.span ℂ⟦X⟧ {u : M.M | ∃ (l : Module.Dual ℂ 𝔥) (v : M.M)
      (js : List ι), v ∈ weightSpace M.H l ∧ (∀ i, M.E i v = 0) ∧ u = (js.map M.F).prod v} := by
    rw [span_highestWeight_eq_top M]
    exact Submodule.mem_top
  induction hu using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨l, v, js, hv, hE, rfl⟩ := hu
    have hjs : (js.map M.F).prod = M.F default ^ js.length := by
      rw [← List.prod_replicate]
      congr 1
      exact List.eq_replicate_iff.mpr ⟨List.length_map _, fun f hf => by
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hf
        rw [Unique.eq_default j]⟩
    rw [hjs]
    exact key _ l v hv (hE default) w x
  | zero => simp only [TensorProduct.zero_tmul, map_zero]
  | add a b _ _ ha hb => simp only [TensorProduct.add_tmul, map_add, ha, hb]
  | smul r a _ ha => simp only [← TensorProduct.smul_tmul', map_smul, ha]

omit [Unique ι] in
theorem hexagon_reverse_aux {M N P : HadicWeightRep Λ B α}
    (f₁ : N.M ⊗[ℂ⟦X⟧] P.M →ₗ[ℂ⟦X⟧] P.M ⊗[ℂ⟦X⟧] N.M)
    (f₂ : M.M ⊗[ℂ⟦X⟧] P.M →ₗ[ℂ⟦X⟧] P.M ⊗[ℂ⟦X⟧] M.M) (K : ℕ) (a b : ℕ → ℂ⟦X⟧)
    (v : M.M) (w : N.M) (x : P.M) (y : ℕ → N.M) (z : ℕ → P.M)
    (h₁ : f₁ (w ⊗ₜ[ℂ⟦X⟧] x) = ∑ n ∈ Finset.range K, a n • (z n ⊗ₜ[ℂ⟦X⟧] y n))
    (h₂ : ∀ n, f₂ (v ⊗ₜ[ℂ⟦X⟧] z n) = b n • (z n ⊗ₜ[ℂ⟦X⟧] v)) :
    (TensorProduct.assoc ℂ⟦X⟧ P.M M.M N.M) (TensorProduct.map f₂ LinearMap.id
        ((TensorProduct.assoc ℂ⟦X⟧ M.M P.M N.M).symm (TensorProduct.map LinearMap.id f₁
          ((TensorProduct.assoc ℂ⟦X⟧ M.M N.M P.M) ((v ⊗ₜ[ℂ⟦X⟧] w) ⊗ₜ[ℂ⟦X⟧] x))))) =
      ∑ n ∈ Finset.range K, (a n * b n) • (z n ⊗ₜ[ℂ⟦X⟧] (v ⊗ₜ[ℂ⟦X⟧] y n)) := by
  simp only [TensorProduct.assoc_tmul, TensorProduct.map_tmul, LinearMap.id_apply, h₁,
    TensorProduct.tmul_sum, map_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [TensorProduct.tmul_smul, map_smul, TensorProduct.assoc_symm_tmul,
    TensorProduct.map_tmul, LinearMap.id_apply, h₂, ← TensorProduct.smul_tmul',
    TensorProduct.assoc_tmul, smul_smul]

/-- The second hexagon identity, with one simple root: the braiding of a tensor product `M ⊗ N`
with `P` is the braiding of `N` with `P` followed by the braiding of `M` with `P`. -/
theorem IsRMatrixBraiding.hexagon_reverse_of_unique {M N P : HadicWeightRep Λ B α}
    {c₁ : N ⊗ P ⟶ P ⊗ N} {c₂ : M ⊗ P ⟶ P ⊗ M} (h₁ : IsRMatrixBraiding c₁)
    (h₂ : IsRMatrixBraiding c₂) :
    IsRMatrixBraiding
      ((α_ M N P).hom ≫ (M ◁ c₁) ≫ (α_ M P N).inv ≫ (c₂ ▷ N) ≫ (α_ P M N).hom) := by
  obtain ⟨c, hc, -⟩ := existsUnique_isRMatrixBraiding_of_unique (M ⊗ N) P
  suffices h : (α_ M N P).hom ≫ (M ◁ c₁) ≫ (α_ M P N).inv ≫ (c₂ ▷ N) ≫ (α_ P M N).hom = c by
    rwa [h]
  set Φ := (α_ M N P).hom ≫ (M ◁ c₁) ≫ (α_ M P N).inv ≫ (c₂ ▷ N) ≫ (α_ P M N).hom
  refine Hom.ext (eq_of_tmul_eq_aux M N P (tensorF P (M ⊗ N) default) Φ.hom c.hom
    (Φ.comm_F default) (c.comm_F default) fun l v hv hE w x => ?_)
  suffices h : Φ.hom ∘ₗ TensorProduct.map (TensorProduct.mk ℂ⟦X⟧ M.M N.M v) LinearMap.id =
      c.hom ∘ₗ TensorProduct.map (TensorProduct.mk ℂ⟦X⟧ M.M N.M v) LinearMap.id from
    LinearMap.congr_fun h (w ⊗ₜ[ℂ⟦X⟧] x)
  refine ext_tmul_weight N P fun μ ν w x hw hx => ?_
  obtain ⟨K₁, hK₁⟩ := exists_pow_E_eq_zero N default
  have hEn : ∀ n, (tensorE M N default ^ n) (v ⊗ₜ[ℂ⟦X⟧] w) =
      v ⊗ₜ[ℂ⟦X⟧] (N.E default ^ n) w := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, ih, tensorE, LinearMap.add_apply,
        TensorProduct.map_tmul, TensorProduct.map_tmul, hE, TensorProduct.zero_tmul, zero_add,
        Module.End.one_apply, pow_succ', Module.End.mul_apply]
  have hK : (tensorE M N default ^ K₁) (v ⊗ₜ[ℂ⟦X⟧] w) = 0 := by
    rw [hEn, hK₁, LinearMap.zero_apply, TensorProduct.tmul_zero]
  have hE' : ∀ i, M.E i v = 0 := fun i => by rwa [Unique.eq_default i]
  have e₁ := h₁.apply_tmul_of_unique default hw hx (by rw [hK₁, LinearMap.zero_apply])
  have e := hc.apply_tmul_of_unique default
    (show v ⊗ₜ[ℂ⟦X⟧] w ∈ weightSpace (M ⊗ N).H (l + μ) from tmul_mem_weightSpace M N hv hw)
    hx hK
  refine (hexagon_reverse_aux c₁.hom c₂.hom K₁ _ _ v w x _ _ e₁
    (fun n => h₂.1 l _ v _ hv hE' (pow_F_mem_weightSpace P default hx n))).trans
    (Eq.trans (Finset.sum_congr rfl fun n _ => ?_) e.symm)
  refine congrArg₂ (· • ·) ?_ (congrArg _ (hEn n).symm)
  simp only [pairing_add_left, add_assoc, hadicPow_add, Units.val_mul]
  ring

/-- With one simple root the weight representations are a braided category, with the braiding
given by the R-matrix. -/
theorem exists_braidedCategory_isRMatrixBraiding :
    ∃ b : BraidedCategory (HadicWeightRep Λ B α),
      ∀ M N : HadicWeightRep Λ B α, IsRMatrixBraiding (b.braiding M N).hom := by
  choose K c hK hc he using exists_isRMatrixBraiding_aux (Λ := Λ) (B := B) (α := α)
  let β : ∀ M N : HadicWeightRep Λ B α, M ⊗ N ≅ N ⊗ M := fun M N =>
    isoOfLinearEquiv (LinearEquiv.ofBijective (c M N).hom (hc M N).bijective_of_unique)
      (c M N).comm_H (c M N).comm_E (c M N).comm_F
  have hβ : ∀ M N, IsRMatrixBraiding (β M N).hom := hc
  refine ⟨{ braiding := β, braiding_naturality_right := ?_, braiding_naturality_left := ?_,
            hexagon_forward := ?_, hexagon_reverse := ?_ }, hβ⟩
  · intro M N N' g
    rw [← id_tensorHom, ← tensorHom_id]
    exact (hβ M N).naturality (hβ M N') (𝟙 M) g
  · intro M M' f N
    rw [← id_tensorHom, ← tensorHom_id]
    exact (hβ M N).naturality (hβ M' N) f (𝟙 N)
  · intro M N P
    rw [(hβ M (N ⊗ P)).unique ((hβ M N).hexagon (hβ M P))]
    simp
  · intro M N P
    rw [(hβ (M ⊗ N) P).unique ((hβ N P).hexagon_reverse_of_unique (hβ M P))]
    simp

end RankOne

section Fundamental

/-- The coordinate `v ⊗ w ↦ v i * w j` on the tensor square of `ℂ⟦X⟧²`. -/
def fundCoord (i j : Fin 2) :
    (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  (TensorProduct.lid ℂ⟦X⟧ ℂ⟦X⟧).toLinearMap ∘ₗ
    TensorProduct.map (LinearMap.proj i) (LinearMap.proj j)

theorem fundCoord_tmul (i j : Fin 2) (v w : Fin 2 → ℂ⟦X⟧) :
    fundCoord i j (v ⊗ₜ[ℂ⟦X⟧] w) = v i * w j := by
  simp [fundCoord]

theorem repr_eq_fundCoord (i j : Fin 2) (z : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :
    ((Pi.basisFun ℂ⟦X⟧ (Fin 2)).tensorProduct (Pi.basisFun ℂ⟦X⟧ (Fin 2))).repr z (i, j) =
      fundCoord i j z := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul v w =>
    rw [Module.Basis.tensorProduct_repr_tmul_apply, fundCoord_tmul]
    simp [mul_comm]
  | add a b ha hb => rw [map_add, map_add, Finsupp.add_apply, ha, hb]

theorem fundCoord_ext {x y : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)}
    (h00 : fundCoord 0 0 x = fundCoord 0 0 y) (h01 : fundCoord 0 1 x = fundCoord 0 1 y)
    (h10 : fundCoord 1 0 x = fundCoord 1 0 y) (h11 : fundCoord 1 1 x = fundCoord 1 1 y) :
    x = y := by
  refine ((Pi.basisFun ℂ⟦X⟧ (Fin 2)).tensorProduct (Pi.basisFun ℂ⟦X⟧ (Fin 2))).repr.injective
    (Finsupp.ext ?_)
  rintro ⟨i, j⟩
  rw [repr_eq_fundCoord, repr_eq_fundCoord]
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · exact h11

/-- The series `q ^ (1/2) = exp (ħ / 2)`. -/
def qHalf : ℂ⟦X⟧ := hadicPow (1 / 2)

/-- The series `q ^ (-1/2) = exp (-ħ / 2)`. -/
def qHalfInv : ℂ⟦X⟧ := hadicPow (-(1 / 2))

theorem qHalf_mul_qHalfInv : qHalf * qHalfInv = 1 := by
  rw [qHalf, qHalfInv, ← Units.val_mul, ← hadicPow_add, add_neg_cancel, hadicPow_zero,
    Units.val_one]

theorem hadicPow_one_eq : (hadicPow 1 : ℂ⟦X⟧) = qHalf * qHalf := by
  rw [qHalf, ← Units.val_mul, ← hadicPow_add]
  norm_num

theorem hadicPow_neg_one_eq : (hadicPow (-1) : ℂ⟦X⟧) = qHalfInv * qHalfInv := by
  rw [qHalfInv, ← Units.val_mul, ← hadicPow_add]
  norm_num

theorem constantCoeff_hadicPow (a : ℂ) :
    PowerSeries.constantCoeff (hadicPow a : ℂ⟦X⟧) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [hadicPow, PowerSeries.coeff_rescale]

/-- The projection of `ℂ⟦X⟧²` to the line of the first basis vector, of weight `x ↦ x`. -/
def fundProjPlus : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![1, 0; 0, 0]

/-- The projection of `ℂ⟦X⟧²` to the line of the second basis vector, of weight `x ↦ -x`. -/
def fundProjMinus : Module.End ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) := Matrix.toLin' !![0, 0; 0, 1]

theorem fundProjPlus_apply (v : Fin 2 → ℂ⟦X⟧) : fundProjPlus v = ![v 0, 0] := by
  ext i
  fin_cases i <;> simp [fundProjPlus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem fundProjMinus_apply (v : Fin 2 → ℂ⟦X⟧) : fundProjMinus v = ![0, v 1] := by
  ext i
  fin_cases i <;> simp [fundProjMinus, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- The braiding of the fundamental representation of the quantum group of `sl₂` with itself, as
a linear map: the flip composed with `R₀ Θ`, where `Θ = 1 + (q - q⁻¹) E ⊗ F` and `R₀` multiplies
`v ⊗ w` by `q ^ (l, m)` for `v` of weight `l` and `w` of weight `m`; here `R₀` is written as the
sum of the projections to the two weight spaces of the first factor tensored with the action of
the matching `K_l` on the second. -/
def fundBraidMap : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
    (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) :=
  (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap ∘ₗ
    (TensorProduct.map fundProjPlus (fundK LinearMap.id) +
      TensorProduct.map fundProjMinus (fundK (-LinearMap.id))) ∘ₗ
    (LinearMap.id + ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
      TensorProduct.map fundE fundF)

theorem fundK_id_apply (v : Fin 2 → ℂ⟦X⟧) :
    fundK LinearMap.id v = ![qHalf * v 0, qHalfInv * v 1] := by
  rw [fundK_apply, LinearMap.id_apply]
  rfl

theorem fundK_neg_id_apply (v : Fin 2 → ℂ⟦X⟧) :
    fundK (-LinearMap.id) v = ![qHalfInv * v 0, qHalf * v 1] := by
  rw [fundK_apply, LinearMap.neg_apply, LinearMap.id_apply, neg_div, neg_neg]
  rfl

theorem fundK_root_apply (v : Fin 2 → ℂ⟦X⟧) :
    fundK (sl2Root ()) v = ![qHalf * qHalf * v 0, qHalfInv * qHalfInv * v 1] := by
  have h1 : sl2Root () 1 / 2 = 1 := by
    rw [sl2Root_apply]
    norm_num
  rw [fundK_apply, h1, hadicPow_one_eq, hadicPow_neg_one_eq]

theorem fundK_neg_root_apply (v : Fin 2 → ℂ⟦X⟧) :
    fundK (-sl2Root ()) v = ![qHalfInv * qHalfInv * v 0, qHalf * qHalf * v 1] := by
  have h1 : (-sl2Root ()) 1 / 2 = -1 := by
    rw [LinearMap.neg_apply, sl2Root_apply]
    norm_num
  rw [fundK_apply, h1, neg_neg, hadicPow_one_eq, hadicPow_neg_one_eq]

theorem fundBraidMap_tmul (v w : Fin 2 → ℂ⟦X⟧) :
    fundBraidMap (v ⊗ₜ[ℂ⟦X⟧] w) =
      ![qHalf * w 0, qHalfInv * w 1] ⊗ₜ[ℂ⟦X⟧] ![v 0, 0] +
        ![qHalfInv * w 0, qHalf * w 1] ⊗ₜ[ℂ⟦X⟧] ![0, v 1] +
        (qHalf * qHalf - qHalfInv * qHalfInv) •
          (![0, qHalfInv * w 0] ⊗ₜ[ℂ⟦X⟧] ![v 1, 0]) := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap, fundCoord_tmul, fundE_apply, fundF_apply, fundK_id_apply,
    fundK_neg_id_apply, fundProjPlus_apply, fundProjMinus_apply, hadicPow_one_eq,
    hadicPow_neg_one_eq, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]

theorem fundBraidMap_comp_H (x : ℂ) :
    fundBraidMap ∘ₗ (TensorProduct.map (fundH x) 1 + TensorProduct.map 1 (fundH x)) =
      (TensorProduct.map (fundH x) 1 + TensorProduct.map 1 (fundH x)) ∘ₗ fundBraidMap := by
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap_tmul, fundCoord_tmul, fundH_apply, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff] <;> ring

theorem fundBraidMap_comp_E :
    fundBraidMap ∘ₗ (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE) =
      (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE) ∘ₗ
        fundBraidMap := by
  have hst := qHalf_mul_qHalfInv
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap_tmul, fundCoord_tmul, fundE_apply, fundK_root_apply,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

theorem fundBraidMap_comp_F :
    fundBraidMap ∘ₗ (TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF) =
      (TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF) ∘ₗ
        fundBraidMap := by
  have hst := qHalf_mul_qHalfInv
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap_tmul, fundCoord_tmul, fundF_apply, fundK_neg_root_apply,
    -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

/-- The inverse of `fundBraidMap`: the inverse of `R₀ Θ` composed with the flip, where
`Θ⁻¹ = 1 - (q - q⁻¹) E ⊗ F` on the tensor square of the fundamental representation. -/
def fundBraidInvMap : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
    (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) :=
  (LinearMap.id - ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
      TensorProduct.map fundE fundF) ∘ₗ
    (TensorProduct.map fundProjPlus (fundK (-LinearMap.id)) +
      TensorProduct.map fundProjMinus (fundK LinearMap.id)) ∘ₗ
    (TensorProduct.comm ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap

theorem fundBraidInvMap_tmul (v w : Fin 2 → ℂ⟦X⟧) :
    fundBraidInvMap (v ⊗ₜ[ℂ⟦X⟧] w) =
      ![w 0, 0] ⊗ₜ[ℂ⟦X⟧] ![qHalfInv * v 0, qHalf * v 1] +
        ![0, w 1] ⊗ₜ[ℂ⟦X⟧] ![qHalf * v 0, qHalfInv * v 1] -
        (qHalf * qHalf - qHalfInv * qHalfInv) •
          (![w 1, 0] ⊗ₜ[ℂ⟦X⟧] ![0, qHalf * v 0]) := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidInvMap, fundCoord_tmul, fundE_apply, fundF_apply, fundK_id_apply,
    fundK_neg_id_apply, fundProjPlus_apply, fundProjMinus_apply, hadicPow_one_eq,
    hadicPow_neg_one_eq, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]

theorem fundBraidMap_comp_fundBraidInvMap : fundBraidMap ∘ₗ fundBraidInvMap = LinearMap.id := by
  have hst := qHalf_mul_qHalfInv
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap_tmul, fundBraidInvMap_tmul, fundCoord_tmul, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff] <;> grind

theorem fundBraidInvMap_comp_fundBraidMap : fundBraidInvMap ∘ₗ fundBraidMap = LinearMap.id := by
  have hst := qHalf_mul_qHalfInv
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap_tmul, fundBraidInvMap_tmul, fundCoord_tmul, -mul_eq_mul_left_iff,
    -mul_eq_mul_right_iff] <;> grind

/-- The braiding of the fundamental representation `V` of the quantum group of `sl₂` with itself,
as an isomorphism `V ⊗ V ≅ V ⊗ V` of weight representations: the flip composed with `R₀ Θ`. -/
def fundBraiding : sl2Fund ⊗ sl2Fund ≅ sl2Fund ⊗ sl2Fund :=
  isoOfLinearEquiv (M := sl2Fund ⊗ sl2Fund) (N := sl2Fund ⊗ sl2Fund)
    (LinearEquiv.ofLinearMap fundBraidMap fundBraidInvMap fundBraidMap_comp_fundBraidInvMap
      fundBraidInvMap_comp_fundBraidMap)
    fundBraidMap_comp_H (fun _ => fundBraidMap_comp_E) (fun _ => fundBraidMap_comp_F)

theorem fundBraiding_hom_hom : fundBraiding.hom.hom = fundBraidMap :=
  rfl

theorem fundBraiding_inv_hom : fundBraiding.inv.hom = fundBraidInvMap :=
  rfl

theorem fundBraidMap_highest_aux (l m : Module.Dual ℂ ℂ) (v w : Fin 2 → ℂ⟦X⟧)
    (hv : v ∈ weightSpace fundH l) (hE : fundE v = 0) (hw : w ∈ weightSpace fundH m) :
    fundBraidMap (v ⊗ₜ[ℂ⟦X⟧] w) = (hadicPow (pairing sl2Form l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  have hv1 : v 1 = 0 := by
    have h := congrFun hE 0
    rw [fundE_apply] at h
    exact h
  obtain ⟨hv0, -⟩ := mem_weightSpace_fundH.mp hv
  obtain ⟨hw0, hw1⟩ := mem_weightSpace_fundH.mp hw
  rw [pairing_sl2Form]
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
      · have hq : (hadicPow (l 1 * m 1 / 2) : ℂ⟦X⟧) = qHalfInv := by
          rw [hl, hm, qHalfInv]
          norm_num
        rw [hq]
        refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
        simp [fundBraidMap_tmul, fundCoord_tmul, hv1, hw0, mul_assoc]
    · have hq : (hadicPow (l 1 * m 1 / 2) : ℂ⟦X⟧) = qHalf := by
        rw [hl, hm, qHalf]
        norm_num
      have hw1' : w 1 = 0 := by
        rcases hw1 with hw1 | hm'
        · exact hw1
        · rw [hm] at hm'
          norm_num at hm'
      rw [hq]
      refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
      simp [fundBraidMap_tmul, fundCoord_tmul, hv1, hw1', mul_assoc]

/-- The flip composed with `R₀ Θ` is the R-matrix braiding of the fundamental representation of
the quantum group of `sl₂` with itself. -/
theorem isRMatrixBraiding_fundBraiding : IsRMatrixBraiding fundBraiding.hom :=
  (isRMatrixBraiding_iff _).mpr fun l m v w hv hE hw =>
    fundBraidMap_highest_aux l m v w hv (hE ()) hw

/-- The flip composed with `R₀ Θ` is the underlying linear map of a morphism that is the R-matrix
braiding of the fundamental representation with itself. -/
theorem exists_hom_eq_fundBraidMap_and_isRMatrixBraiding :
    ∃ c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund, c.hom = fundBraidMap ∧ IsRMatrixBraiding c :=
  ⟨fundBraiding.hom, rfl, isRMatrixBraiding_fundBraiding⟩

/-- On the tensor square of the fundamental representation of the quantum group of `sl₂` the
R-matrix braiding is unique: it is the flip composed with `R₀ Θ`. -/
theorem isRMatrixBraiding_sl2Fund_iff (c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund) :
    IsRMatrixBraiding c ↔ c = fundBraiding.hom :=
  ⟨fun hc => hc.unique isRMatrixBraiding_fundBraiding,
    fun h => h ▸ isRMatrixBraiding_fundBraiding⟩

theorem fundBraidMap_plus_tmul_plus :
    fundBraidMap ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      qHalf • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) := by
  rw [fundBraidMap_tmul]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul]

theorem fundBraidMap_plus_tmul_minus :
    fundBraidMap ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      qHalfInv • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) := by
  rw [fundBraidMap_tmul]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul]

theorem fundBraidMap_minus_tmul_plus :
    fundBraidMap ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      qHalfInv • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) +
        (qHalf * qHalf - qHalfInv * qHalfInv) •
          ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) := by
  rw [fundBraidMap_tmul]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul]
  ring

theorem fundBraidMap_minus_tmul_minus :
    fundBraidMap ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      qHalf • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) := by
  rw [fundBraidMap_tmul]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul]

/-- Every R-matrix braiding of the fundamental representation with itself multiplies the tensor
square of the highest weight vector by `q ^ (1/2)`. -/
theorem IsRMatrixBraiding.apply_plus_tmul_plus {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    c.hom ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      (hadicPow (1 / 2) : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  exact fundBraidMap_plus_tmul_plus

theorem IsRMatrixBraiding.apply_plus_tmul_minus {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    c.hom ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      (hadicPow (-(1 / 2)) : ℂ⟦X⟧) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  exact fundBraidMap_plus_tmul_minus

/-- Every R-matrix braiding of the fundamental representation with itself sends `v₋ ⊗ v₊` to
`q ^ (-1/2) • (v₊ ⊗ v₋ + (q - q⁻¹) • v₋ ⊗ v₊)`: the second term comes from the term
`(q - q⁻¹) E ⊗ F` of the R-matrix. -/
theorem IsRMatrixBraiding.apply_minus_tmul_plus {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    c.hom ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      (hadicPow (-(1 / 2)) : ℂ⟦X⟧) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) +
          ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
            ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc, hadicPow_one_eq, hadicPow_neg_one_eq]
  exact fundBraidMap_minus_tmul_plus

theorem IsRMatrixBraiding.apply_minus_tmul_minus {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    c.hom ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      (hadicPow (1 / 2) : ℂ⟦X⟧) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  exact fundBraidMap_minus_tmul_minus

theorem qHalf_ne_qHalfInv : qHalf ≠ qHalfInv := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  simp only [qHalf, qHalfInv, hadicPow, PowerSeries.coeff_rescale, PowerSeries.coeff_exp] at h1
  norm_num at h1

theorem qHalf_ne_zero : qHalf ≠ 0 := by
  intro h
  have h1 := qHalf_mul_qHalfInv
  rw [h, zero_mul] at h1
  exact zero_ne_one h1

/-- The inverse of the R-matrix braiding of the fundamental representation with itself is a
morphism, and it is not the R-matrix braiding: it multiplies the tensor square of the highest
weight vector by `q ^ (-1/2)`. -/
theorem not_isRMatrixBraiding_fundBraiding_inv : ¬ IsRMatrixBraiding fundBraiding.inv := by
  intro h
  have h1 : fundBraidInvMap ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      qHalf • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) :=
    h.apply_plus_tmul_plus
  rw [fundBraidInvMap_tmul] at h1
  have h2 := congrArg (fundCoord 0 0) h1
  simp [fundCoord_tmul] at h2
  exact qHalf_ne_qHalfInv h2.symm

/-- The multiplication by `q ^ (1/2)` is a morphism of the tensor square of the fundamental
representation that agrees with the R-matrix braiding on the square of the highest weight vector,
and it is not the R-matrix braiding. -/
theorem not_isRMatrixBraiding_smul_id :
    ¬ IsRMatrixBraiding ((hadicPow (1 / 2) : ℂ⟦X⟧) • 𝟙 (sl2Fund ⊗ sl2Fund)) := by
  intro h
  have h1 : qHalf • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      qHalfInv • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) :=
    h.apply_plus_tmul_minus
  have h2 := congrArg (fundCoord 0 1) h1
  simp [fundCoord_tmul] at h2
  exact qHalf_ne_zero h2

theorem hadicPow_neg_three_half_eq :
    (hadicPow (-(3 / 2)) : ℂ⟦X⟧) = qHalfInv * qHalfInv * qHalfInv := by
  rw [qHalfInv, ← Units.val_mul, ← Units.val_mul, ← hadicPow_add, ← hadicPow_add]
  norm_num

theorem fundBraidMap_comp_self :
    fundBraidMap ∘ₗ fundBraidMap =
      (qHalf - qHalfInv * qHalfInv * qHalfInv) • fundBraidMap +
        (qHalfInv * qHalfInv) • LinearMap.id := by
  have hst := qHalf_mul_qHalfInv
  refine TensorProduct.ext' fun v w => fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundBraidMap_tmul, fundCoord_tmul, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
  grind

/-- The Hecke relation: an R-matrix braiding `c` of the fundamental representation with itself
satisfies `(c - q ^ (1/2)) (c + q ^ (-3/2)) = 0`, that is `c² = (q ^ (1/2) - q ^ (-3/2)) c +
q⁻¹`. -/
theorem IsRMatrixBraiding.comp_self_sl2Fund {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    c ≫ c = ((hadicPow (1 / 2) : ℂ⟦X⟧) - (hadicPow (-(3 / 2)) : ℂ⟦X⟧)) • c +
      (hadicPow (-1) : ℂ⟦X⟧) • 𝟙 (sl2Fund ⊗ sl2Fund) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc, hadicPow_neg_three_half_eq, hadicPow_neg_one_eq]
  exact Hom.ext fundBraidMap_comp_self

/-- The coordinate `(x ⊗ y) ⊗ z ↦ x i * y j * z k` on the tensor cube of `ℂ⟦X⟧²`. -/
def fundCoord3 (i j k : Fin 2) :
    ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
  (TensorProduct.lid ℂ⟦X⟧ ℂ⟦X⟧).toLinearMap ∘ₗ
    TensorProduct.map (fundCoord i j) (LinearMap.proj k)

theorem fundCoord3_tmul (i j k : Fin 2) (x y z : Fin 2 → ℂ⟦X⟧) :
    fundCoord3 i j k ((x ⊗ₜ[ℂ⟦X⟧] y) ⊗ₜ[ℂ⟦X⟧] z) = x i * y j * z k := by
  simp [fundCoord3, fundCoord_tmul]

theorem fundCoord3_ext
    {a b : ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)}
    (h : ∀ i j k, fundCoord3 i j k a = fundCoord3 i j k b) : a = b := by
  have key : ∀ (i j k : Fin 2)
      (z : ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)),
      (((Pi.basisFun ℂ⟦X⟧ (Fin 2)).tensorProduct (Pi.basisFun ℂ⟦X⟧ (Fin 2))).tensorProduct
        (Pi.basisFun ℂ⟦X⟧ (Fin 2))).repr z ((i, j), k) = fundCoord3 i j k z := by
    intro i j k z
    induction z using TensorProduct.induction_on with
    | zero => rw [LinearEquiv.map_zero, LinearMap.map_zero, Finsupp.zero_apply]
    | tmul w u =>
      rw [Module.Basis.tensorProduct_repr_tmul_apply, repr_eq_fundCoord]
      simp [fundCoord3, mul_comm]
    | add a b ha hb => rw [map_add, map_add, Finsupp.add_apply, ha, hb]
  refine (((Pi.basisFun ℂ⟦X⟧ (Fin 2)).tensorProduct (Pi.basisFun ℂ⟦X⟧ (Fin 2))).tensorProduct
    (Pi.basisFun ℂ⟦X⟧ (Fin 2))).repr.injective (Finsupp.ext ?_)
  rintro ⟨⟨i, j⟩, k⟩
  rw [key, key]
  exact h i j k

/-- The braid relation for the flip composed with `R₀ Θ` on the tensor cube of the fundamental
representation. -/
theorem fundBraidMap_braid :
    TensorProduct.map fundBraidMap LinearMap.id ∘ₗ
        ((TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id fundBraidMap ∘ₗ
          (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
            (Fin 2 → ℂ⟦X⟧)).toLinearMap) ∘ₗ
        TensorProduct.map fundBraidMap LinearMap.id =
      ((TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id fundBraidMap ∘ₗ
          (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
            (Fin 2 → ℂ⟦X⟧)).toLinearMap) ∘ₗ
        TensorProduct.map fundBraidMap LinearMap.id ∘ₗ
        ((TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).symm.toLinearMap ∘ₗ
          TensorProduct.map LinearMap.id fundBraidMap ∘ₗ
          (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
            (Fin 2 → ℂ⟦X⟧)).toLinearMap) := by
  have hst := qHalf_mul_qHalfInv
  refine TensorProduct.ext_threefold fun x y z => fundCoord3_ext fun i j k => ?_
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.id_apply,
    fundBraidMap_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul, smul_add,
    fundCoord3_tmul, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

/-- For a morphism `c` of `V ⊗ V`, `V` the fundamental representation, the morphism `c₂₃` of
`(V ⊗ V) ⊗ V`: the morphism `1 ⊗ c` of `V ⊗ (V ⊗ V)` carried over by the associativity
constraint. -/
def fundTwoThree (c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund) :
    (sl2Fund ⊗ sl2Fund) ⊗ sl2Fund ⟶ (sl2Fund ⊗ sl2Fund) ⊗ sl2Fund :=
  (α_ sl2Fund sl2Fund sl2Fund).hom ≫ (sl2Fund ◁ c) ≫ (α_ sl2Fund sl2Fund sl2Fund).inv

/-- The braid relation: an R-matrix braiding `c` of the fundamental representation `V` with
itself satisfies `c₁₂ c₂₃ c₁₂ = c₂₃ c₁₂ c₂₃` on `(V ⊗ V) ⊗ V`, where `c₁₂ = c ⊗ 1` and `c₂₃` is
`1 ⊗ c` carried over by the associativity constraint. -/
theorem IsRMatrixBraiding.braid_sl2Fund {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    (c ▷ sl2Fund) ≫ fundTwoThree c ≫ (c ▷ sl2Fund) =
      fundTwoThree c ≫ (c ▷ sl2Fund) ≫ fundTwoThree c := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  exact Hom.ext (LinearMap.ext fun x => LinearMap.congr_fun fundBraidMap_braid x)

theorem eq_sum_fundCoord (v : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :
    v = fundCoord 0 0 v • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
      fundCoord 0 1 v • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) +
      fundCoord 1 0 v • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
      fundCoord 1 1 v • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul]

/-- The linear map `(V ⊗ V) ⊗ V → V ⊗ (V ⊗ V)` of the second hexagon identity for the flip
composed with `R₀ Θ`: the braiding of the third factor past the second and then past the
first. -/
def fundHexagonMap :
    ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧) →ₗ[ℂ⟦X⟧]
      (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) :=
  (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap ∘ₗ
    TensorProduct.map fundBraidMap LinearMap.id ∘ₗ
    (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).symm.toLinearMap ∘ₗ
    TensorProduct.map LinearMap.id fundBraidMap ∘ₗ
    (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)).toLinearMap

theorem fundHexagonMap_plus_plus_tmul (w : Fin 2 → ℂ⟦X⟧) :
    fundHexagonMap (((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) ⊗ₜ[ℂ⟦X⟧] w) =
      (![qHalf * qHalf * w 0, qHalfInv * qHalfInv * w 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) := by
  have hst := qHalf_mul_qHalfInv
  refine (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
    (Fin 2 → ℂ⟦X⟧)).symm.injective (fundCoord3_ext fun i j k => ?_)
  simp only [fundHexagonMap, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.id_apply,
    fundBraidMap_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul, smul_add,
    fundCoord3_tmul, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

theorem fundHexagonMap_singlet_tmul (w : Fin 2 → ℂ⟦X⟧) :
    fundHexagonMap (((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) -
        (qHalf * qHalf) • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)))
          ⊗ₜ[ℂ⟦X⟧] w) =
      w ⊗ₜ[ℂ⟦X⟧] ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) -
        (qHalf * qHalf) • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) := by
  have hst := qHalf_mul_qHalfInv
  refine (TensorProduct.assoc ℂ⟦X⟧ (Fin 2 → ℂ⟦X⟧) (Fin 2 → ℂ⟦X⟧)
    (Fin 2 → ℂ⟦X⟧)).symm.injective (fundCoord3_ext fun i j k => ?_)
  simp only [fundHexagonMap, LinearMap.comp_apply, LinearEquiv.coe_coe, TensorProduct.map_tmul,
    TensorProduct.assoc_tmul, TensorProduct.assoc_symm_tmul, LinearMap.id_apply,
    TensorProduct.sub_tmul, TensorProduct.tmul_sub, map_sub,
    fundBraidMap_tmul, TensorProduct.add_tmul, TensorProduct.tmul_add,
    ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, map_add, map_smul, smul_add,
    fundCoord3_tmul, Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
  simp [-mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;> grind

theorem fundHexagonMap_highest_aux (l m : Module.Dual ℂ ℂ)
    (v : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (w : Fin 2 → ℂ⟦X⟧)
    (hv : v ∈ weightSpace (fun x : ℂ => (TensorProduct.map (fundH x) 1 +
      TensorProduct.map 1 (fundH x) :
        Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))) l)
    (hE : (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) v = 0)
    (hw : w ∈ weightSpace fundH m) :
    fundHexagonMap (v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (pairing sl2Form l m) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] v) := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d : ℂ⟦X⟧,
      v = a • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
        b • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) +
        c • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
        d • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) :=
    ⟨_, _, _, _, eq_sum_fundCoord v⟩
  have hE00 := congrArg (fundCoord 0 0) hE
  have hE10 := congrArg (fundCoord 1 0) hE
  simp [fundCoord_tmul, fundE_apply, fundK_root_apply] at hE00 hE10
  rw [mem_weightSpace_iff] at hv
  have hv1 := hv 1
  have h00 := congrArg (fundCoord 0 0) hv1
  have h10 := congrArg (fundCoord 1 0) hv1
  simp [fundCoord_tmul, fundH_apply] at h00 h10
  obtain ⟨hw0, hw1⟩ := mem_weightSpace_fundH.mp hw
  rw [pairing_sl2Form]
  subst hE10
  have hb : b = -(c * (qHalf * qHalf)) := by linear_combination hE00
  subst hb
  have hvσ : a • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
        (-(c * (qHalf * qHalf))) • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) +
        c • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
        (0 : ℂ⟦X⟧) • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      a • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) +
        c • ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) -
          (qHalf * qHalf) • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) := by
    refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul]
  rw [hvσ, TensorProduct.add_tmul, ← TensorProduct.smul_tmul', ← TensorProduct.smul_tmul',
    map_add, map_smul, map_smul, fundHexagonMap_plus_plus_tmul, fundHexagonMap_singlet_tmul,
    TensorProduct.tmul_add, TensorProduct.tmul_smul, TensorProduct.tmul_smul, smul_add]
  by_cases hl : l 1 = 0
  · have ha : a = 0 := by
      rw [hl, map_zero, zero_mul] at h00
      have h2 : (2 : ℂ) • a = 0 := by rw [two_smul, h00]
      exact (smul_eq_zero.mp h2).resolve_left two_ne_zero
    subst ha
    rw [hl, zero_mul, zero_div, hadicPow_zero, Units.val_one, one_smul]
    simp
  · have hc : c = 0 := h10.resolve_left hl
    subst hc
    simp only [zero_smul, smul_zero, add_zero]
    by_cases ha : a = 0
    · subst ha
      simp
    · have hl2 : l 1 = 2 := by
        have h2 : (C (2 - l 1) : ℂ⟦X⟧) * a = 0 := by
          have hC : (C (2 - l 1) : ℂ⟦X⟧) = 2 - C (l 1) := by rw [map_sub, map_ofNat]
          rw [hC, sub_mul, two_mul, h00, sub_self]
        have h3 := (mul_eq_zero.mp h2).resolve_right ha
        have h4 : 2 - l 1 = 0 := PowerSeries.C_injective (by rw [h3, map_zero])
        linear_combination -h4
      rw [smul_comm _ a, TensorProduct.smul_tmul' (hadicPow (l 1 * m 1 / 2) : ℂ⟦X⟧) w]
      congr 2
      rcases hw0 with hw0 | hm
      · rcases hw1 with hw1 | hm
        · funext i
          fin_cases i <;> simp [hw0, hw1]
        · have hq : (hadicPow (l 1 * m 1 / 2) : ℂ⟦X⟧) = qHalfInv * qHalfInv := by
            rw [hl2, hm, ← hadicPow_neg_one_eq]
            norm_num
          rw [hq]
          funext i
          fin_cases i <;> simp [hw0]
      · have hw1' : w 1 = 0 := by
          rcases hw1 with hw1 | hm'
          · exact hw1
          · rw [hm] at hm'
            norm_num at hm'
        have hq : (hadicPow (l 1 * m 1 / 2) : ℂ⟦X⟧) = qHalf * qHalf := by
          rw [hl2, hm, ← hadicPow_one_eq]
          norm_num
        rw [hq]
        funext i
        fin_cases i <;> simp [hw1']

theorem fundTensorE_plus_tmul_plus :
    (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) = 0 := by
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;>
  simp [fundCoord_tmul, fundE_apply, fundK_root_apply]

/-- The second hexagon identity on the fundamental representation `V`: for an R-matrix braiding
`c` of `V` with itself, the braiding of the third factor of `(V ⊗ V) ⊗ V` past the second and
then past the first is an R-matrix braiding of `V ⊗ V` with `V`.  The vectors of `V ⊗ V` that
have a weight and are killed by `E` are the multiples of `v₊ ⊗ v₊` and the multiples of
`v₋ ⊗ v₊ - q • v₊ ⊗ v₋`, which is not a pure tensor and is exchanged with `V` by the flip. -/
theorem IsRMatrixBraiding.hexagon_reverse_sl2Fund {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) :
    IsRMatrixBraiding (fundTwoThree c ≫ (c ▷ sl2Fund) ≫ (α_ sl2Fund sl2Fund sl2Fund).hom) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  exact (isRMatrixBraiding_iff _).mpr fun l m v w hv hE hw =>
    fundHexagonMap_highest_aux l m v w hv (hE ()) hw

/-- There is an R-matrix braiding of `V ⊗ V` with itself, by the two hexagon identities: the
braiding of `V ⊗ V` with `V` followed by the braiding of `V ⊗ V` with `V`. -/
theorem exists_isRMatrixBraiding_sl2Fund_tensor_sl2Fund :
    ∃ c : (sl2Fund ⊗ sl2Fund) ⊗ (sl2Fund ⊗ sl2Fund) ⟶ (sl2Fund ⊗ sl2Fund) ⊗ (sl2Fund ⊗ sl2Fund),
      IsRMatrixBraiding c :=
  ⟨_, isRMatrixBraiding_fundBraiding.hexagon_reverse_sl2Fund.hexagon
    isRMatrixBraiding_fundBraiding.hexagon_reverse_sl2Fund⟩

/-- In `V ⊗ V`: `F (v₊ ⊗ v₊) = v₋ ⊗ v₊ + q⁻¹ • v₊ ⊗ v₋`. -/
theorem fundTensorF_plus_tmul_plus :
    (TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) =
      (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
        (hadicPow (-1) : ℂ⟦X⟧) •
          ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) := by
  rw [hadicPow_neg_one_eq]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul, fundF_apply, fundK_neg_root_apply]

/-- In `V ⊗ V`: `F ^ 2 (v₊ ⊗ v₊) = (q + q⁻¹) • v₋ ⊗ v₋`. -/
theorem fundTensorF_fundTensorF_plus_tmul_plus :
    (TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
          (hadicPow (-1) : ℂ⟦X⟧) •
            ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) =
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) := by
  rw [hadicPow_neg_one_eq, hadicPow_one_eq]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul, fundF_apply, fundK_neg_root_apply]
  ring

/-- In `V ⊗ V`: `E (v₋ ⊗ v₋) = v₋ ⊗ v₊ + q⁻¹ • v₊ ⊗ v₋`. -/
theorem fundTensorE_minus_tmul_minus :
    (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) =
      (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
        (hadicPow (-1) : ℂ⟦X⟧) •
          ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) := by
  rw [hadicPow_neg_one_eq]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul, fundE_apply, fundK_root_apply]

/-- In `V ⊗ V`: `E (v₋ ⊗ v₊ + q⁻¹ • v₊ ⊗ v₋) = (q + q⁻¹) • v₊ ⊗ v₊`. -/
theorem fundTensorE_fundTensorF_plus_tmul_plus :
    (TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
        ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
          (hadicPow (-1) : ℂ⟦X⟧) •
            ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) =
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) •
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) := by
  rw [hadicPow_neg_one_eq, hadicPow_one_eq]
  refine fundCoord_ext ?_ ?_ ?_ ?_ <;> simp [fundCoord_tmul, fundE_apply, fundK_root_apply]

/-- The vector `v₊ ⊗ v₊` of `V ⊗ V` has the weight `α`. -/
theorem plus_tmul_plus_mem_weightSpace :
    (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) ∈
      weightSpace (sl2Fund ⊗ sl2Fund).H (sl2Root ()) := by
  have hp : (![1, 0] : Fin 2 → ℂ⟦X⟧) ∈ weightSpace sl2Fund.H LinearMap.id :=
    mem_weightSpace_fundH.mpr ⟨Or.inr rfl, Or.inl rfl⟩
  have h := tmul_mem_weightSpace sl2Fund sl2Fund hp hp
  have h2 : (LinearMap.id : Module.Dual ℂ ℂ) + LinearMap.id = sl2Root () := by
    rw [sl2Root, two_smul]
  rw [h2] at h
  exact h

/-- The term `n = 2` of the series. Every R-matrix braiding of `V ⊗ V` with itself sends
`(v₋ ⊗ v₋) ⊗ (v₊ ⊗ v₊)` to the sum of `q⁻² • (v₊ ⊗ v₊) ⊗ (v₋ ⊗ v₋)`, of `(q - q⁻¹) • u ⊗ u` and of
`q⁻¹ (q - q⁻¹) ^ 2 (q + q⁻¹) • (v₋ ⊗ v₋) ⊗ (v₊ ⊗ v₊)`,
with `u = F (v₊ ⊗ v₊) = v₋ ⊗ v₊ + q⁻¹ • v₊ ⊗ v₋`. As `F ^ 2 (v₊ ⊗ v₊) = [2]_q • v₋ ⊗ v₋`, the three
terms are those of `1`, of `(q - q⁻¹) E ⊗ F` and of `q (q - q⁻¹) ^ 2 / [2]_q! E ^ 2 ⊗ F ^ 2`, where
`E F ^ 2 (v₊ ⊗ v₊) = [2]_q • u` and `E ^ 2 F ^ 2 (v₊ ⊗ v₊) = [2]_q ^ 2 • v₊ ⊗ v₊`. -/
theorem IsRMatrixBraiding.apply_minus_minus_tmul_plus_plus
    {c : (sl2Fund ⊗ sl2Fund) ⊗ (sl2Fund ⊗ sl2Fund) ⟶ (sl2Fund ⊗ sl2Fund) ⊗ (sl2Fund ⊗ sl2Fund)}
    (hc : IsRMatrixBraiding c) :
    c.hom (((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) ⊗ₜ[ℂ⟦X⟧]
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      (hadicPow (-2) : ℂ⟦X⟧) •
          (((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) ⊗ₜ[ℂ⟦X⟧]
            ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) +
        ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) •
          (((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
              (hadicPow (-1) : ℂ⟦X⟧) •
                ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧))) ⊗ₜ[ℂ⟦X⟧]
            ((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
              (hadicPow (-1) : ℂ⟦X⟧) •
                ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)))) +
        ((hadicPow (-1) : ℂ⟦X⟧) * ((hadicPow 1 : ℂ⟦X⟧) - (hadicPow (-1) : ℂ⟦X⟧)) ^ 2 *
            ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧))) •
          (((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) ⊗ₜ[ℂ⟦X⟧]
            ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) := by
  have hu := plus_tmul_plus_mem_weightSpace
  have hE : ∀ j : Unit, (sl2Fund ⊗ sl2Fund).E j
      ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)) = 0 :=
    fun _ => fundTensorE_plus_tmul_plus
  obtain ⟨f, hf⟩ : ∃ f : ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ⊗[ℂ⟦X⟧]
      ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) →ₗ[ℂ⟦X⟧]
      ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) ⊗[ℂ⟦X⟧]
      ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)), f = c.hom := ⟨c.hom, rfl⟩
  have h : f ((((TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
      Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) ^ 2)
        ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) ⊗ₜ[ℂ⟦X⟧]
          ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      TensorProduct.comm ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))
        ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) (∑ n ∈ Finset.range (2 + 1),
          ((hadicPow (sl2Form (sl2Root ()) (sl2Root ()) / 2) : ℂ⟦X⟧) ^ (n * (n - 1) / 2) *
              ((hadicPow (sl2Form (sl2Root ()) (sl2Root ()) / 2) : ℂ⟦X⟧) -
                (hadicPow (-(sl2Form (sl2Root ()) (sl2Root ()) / 2)) : ℂ⟦X⟧)) ^ n *
              (qFactorial (hadicPow (sl2Form (sl2Root ()) (sl2Root ()) / 2)) n)⁻¹ *
              (hadicPow (pairing sl2Form (sl2Root () - 2 • sl2Root () + n • sl2Root ())
                (sl2Root () - n • sl2Root ())) : ℂ⟦X⟧)) •
            (((TensorProduct.map fundE (fundK (sl2Root ())) + TensorProduct.map 1 fundE :
                Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) ^ n)
              (((TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
                Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) ^ 2)
                  ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) ⊗ₜ[ℂ⟦X⟧]
              ((TensorProduct.map fundF 1 + TensorProduct.map (fundK (-sl2Root ())) fundF :
                Module.End ℂ⟦X⟧ ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧))) ^ n)
                  ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧)))) :=
    (DFunLike.congr_fun hf _).trans (hc.2 () (sl2Root ()) (sl2Root ()) _ _ 2 hu hE hu)
  refine (DFunLike.congr_fun hf _).symm.trans ?_
  change f (((![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) ⊗ₜ[ℂ⟦X⟧]
    ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) = _
  clear hf hc hu hE
  have hB : sl2Form (sl2Root ()) (sl2Root ()) / 2 = 1 := by
    rw [sl2Form_apply, sl2Root_apply]
    norm_num
  have p0 : pairing sl2Form (sl2Root () - 2 • sl2Root () + 0 • sl2Root ())
      (sl2Root () - 0 • sl2Root ()) = -2 := by
    rw [pairing_sl2Form]
    simp [sl2Root]
    norm_num
  have p1 : pairing sl2Form (sl2Root () - 2 • sl2Root () + 1 • sl2Root ())
      (sl2Root () - 1 • sl2Root ()) = 0 := by
    rw [pairing_sl2Form]
    simp [sl2Root]
  have p2 : pairing sl2Form (sl2Root () - 2 • sl2Root () + 2 • sl2Root ())
      (sl2Root () - 2 • sl2Root ()) = -2 := by
    rw [pairing_sl2Form]
    simp [sl2Root]
    norm_num
  have q0 : qFactorial (hadicPow 1) 0 = (1 : ℂ⟦X⟧) := Finset.prod_range_zero _
  have q1 : qFactorial (hadicPow 1) 1 = (1 : ℂ⟦X⟧) := by
    simp [qFactorial, qInt]
  have q2 : qFactorial (hadicPow 1) 2 = (hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧) := by
    simp [qFactorial, qInt, Finset.prod_range_succ, Finset.sum_range_succ, hadicPow_neg]
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [pow_zero, pow_one, pow_two, Module.End.one_apply, Module.End.mul_apply,
    fundTensorF_plus_tmul_plus, fundTensorF_fundTensorF_plus_tmul_plus, map_smul,
    fundTensorE_minus_tmul_minus, fundTensorE_fundTensorF_plus_tmul_plus] at h
  rw [hB, p0, p1, p2, q0, q1, q2] at h
  have ht : ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧))⁻¹ *
      ((hadicPow 1 : ℂ⟦X⟧) + (hadicPow (-1) : ℂ⟦X⟧)) = 1 :=
    PowerSeries.inv_mul_cancel _ (by
      rw [map_add, constantCoeff_coe_hadicPow, constantCoeff_coe_hadicPow]
      norm_num)
  have hz : (hadicPow 1 : ℂ⟦X⟧) * (hadicPow (-1) : ℂ⟦X⟧) = 1 := by
    rw [← Units.val_mul, ← hadicPow_add]
    norm_num [hadicPow_zero]
  have hz2 : (hadicPow (-2) : ℂ⟦X⟧) = (hadicPow (-1) : ℂ⟦X⟧) * (hadicPow (-1) : ℂ⟦X⟧) := by
    rw [← Units.val_mul, ← hadicPow_add]
    norm_num
  have h0 : (hadicPow 0 : ℂ⟦X⟧) = 1 := by
    rw [hadicPow_zero, Units.val_one]
  rw [hz2, h0] at h
  rw [hz2]
  generalize (hadicPow 1 : ℂ⟦X⟧) = z at *
  generalize (hadicPow (-1) : ℂ⟦X⟧) = zi at *
  generalize (z + zi)⁻¹ = r at *
  generalize (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) +
    zi • ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧)) = a at *
  generalize (![0, 1] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![0, 1] : Fin 2 → ℂ⟦X⟧) = b at *
  generalize (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) = u at *
  have key : f (b ⊗ₜ[ℂ⟦X⟧] u) = r • f (((z + zi) • b) ⊗ₜ[ℂ⟦X⟧] u) := by
    rw [← TensorProduct.smul_tmul', map_smul, smul_smul, ht, one_smul]
  have e1 : r * (zi * zi * (z + zi)) = zi * zi := by
    linear_combination (zi * zi) * ht
  have e2 : r * ((z - zi) * (z + zi)) = z - zi := by
    linear_combination (z - zi) * ht
  have e3 : r * (z * ((z - zi) * (z - zi)) * r * (zi * zi) * ((z + zi) * ((z + zi) * (z + zi)))) =
      zi * (z - zi) ^ 2 * (z + zi) := by
    linear_combination (z * zi ^ 2 * (z - zi) ^ 2 * (z + zi) * (r * (z + zi) + 1)) * ht +
      (zi * (z - zi) ^ 2 * (z + zi)) * hz
  rw [key, h]
  simp only [Nat.zero_div, Nat.sub_self, Nat.mul_zero, pow_zero, one_mul, mul_one, inv_one,
    map_add, TensorProduct.comm_tmul, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
    smul_smul, smul_add, Nat.reduceSub, Nat.reduceDiv, pow_one]
  rw [e1, e2, e3]

/-- An R-matrix braiding of the fundamental representation with itself is an isomorphism. -/
theorem IsRMatrixBraiding.isIso_sl2Fund {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) : IsIso c := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  infer_instance

/-- An R-matrix braiding of the fundamental representation with itself is not an involution: it
multiplies the tensor square of the highest weight vector by `q ^ (1/2)`, and its square by `q`,
which is not `1`. -/
theorem IsRMatrixBraiding.comp_self_ne_id_sl2Fund {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) : c ≫ c ≠ 𝟙 (sl2Fund ⊗ sl2Fund) := by
  intro h
  have h1 : fundBraidMap (fundBraidMap
      ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) =
      (![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧) := by
    rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc] at h
    exact congrArg (fun k : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund =>
      k.hom ((![1, 0] : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧] (![1, 0] : Fin 2 → ℂ⟦X⟧))) h
  rw [fundBraidMap_plus_tmul_plus, map_smul, fundBraidMap_plus_tmul_plus, smul_smul] at h1
  have h2 := congrArg (fundCoord 0 0) h1
  simp only [map_smul, fundCoord_tmul, Matrix.cons_val_zero, mul_one, smul_eq_mul] at h2
  have h3 : qHalf = qHalfInv := by
    have h4 := qHalf_mul_qHalfInv
    calc qHalf = qHalf * (qHalf * qHalfInv) := by rw [h4, mul_one]
      _ = qHalf * qHalf * qHalfInv := by ring
      _ = qHalfInv := by rw [h2, one_mul]
  exact qHalf_ne_qHalfInv h3

/-- At `ħ = 0` an R-matrix braiding of the fundamental representation with itself is the flip:
every coordinate of the image of `v ⊗ w` has the constant coefficient of the same coordinate
of `w ⊗ v`. -/
theorem IsRMatrixBraiding.constantCoeff_sl2Fund {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund}
    (hc : IsRMatrixBraiding c) (v w : Fin 2 → ℂ⟦X⟧) (i j : Fin 2) :
    PowerSeries.constantCoeff (fundCoord i j (c.hom (v ⊗ₜ[ℂ⟦X⟧] w))) =
      PowerSeries.constantCoeff (fundCoord i j (w ⊗ₜ[ℂ⟦X⟧] v)) := by
  have h1 : PowerSeries.constantCoeff qHalf = 1 := constantCoeff_hadicPow _
  have h2 : PowerSeries.constantCoeff qHalfInv = 1 := constantCoeff_hadicPow _
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc]
  change PowerSeries.constantCoeff (fundCoord i j (fundBraidMap (v ⊗ₜ[ℂ⟦X⟧] w))) = _
  rw [fundBraidMap_tmul]
  fin_cases i <;> fin_cases j <;> simp [fundCoord_tmul, h1, h2]

/-- The image of `q ^ (1/2) = exp (ħ / 2)` in the field of fractions of `ℂ⟦X⟧`, as a unit. -/
def fracQHalf : (FractionRing ℂ⟦X⟧)ˣ :=
  Units.map (algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) : ℂ⟦X⟧ →* FractionRing ℂ⟦X⟧) (hadicPow (1 / 2))

theorem fracQHalf_pow_ne_one (m : ℕ) (hm : m ≠ 0) : fracQHalf ^ m ≠ 1 := by
  intro h
  rw [fracQHalf, ← map_pow, ← hadicPow_nat_mul] at h
  have h1 := congrArg Units.val h
  rw [Units.coe_map, Units.val_one, MonoidHom.coe_coe] at h1
  have h2 : (hadicPow (m * (1 / 2)) : ℂ⟦X⟧) = 1 :=
    IsFractionRing.injective ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) (by rw [h1, map_one])
  rw [← hadicPow_zero_coe] at h2
  have h3 := hadicPow_coe_injective h2
  have : (m : ℂ) = 0 := by simpa using h3
  exact hm (by exact_mod_cast this)

/-- The two-dimensional module of the quantum group of `sl₂` over the field of fractions of
`ℂ⟦X⟧`, at the parameter `s ^ 2` for `s` the image of `q ^ (1/2)`; its basis is
`Sl2Braiding.e fracQHalf fracQHalf_pow_ne_one i`, `i = 0, 1`, the first vector of highest
weight. -/
abbrev fracFund : Type :=
  Sl2Braiding.V fracQHalf fracQHalf_pow_ne_one

theorem eq_braid_of_isRMatrixBraiding
    (c' : fracFund ⊗[FractionRing ℂ⟦X⟧] fracFund →ₗ[FractionRing ℂ⟦X⟧]
      fracFund ⊗[FractionRing ℂ⟦X⟧] fracFund)
    (hc' : _root_.QuantumGroup.IsRMatrixBraiding Sl2Braiding.datum fracQHalf c') :
    c' = Sl2Braiding.braid fracQHalf fracQHalf_pow_ne_one := by
  have hF := ((isRepHom_tensorRep_iff Sl2Braiding.datum fracQHalf c').1 hc'.2.2.2.2.1).2.1
  have h := hc'.2.2.2.2.2.1
  refine Sl2Braiding.eq_braid _ _ c' (hF ()) ?_ ?_
  · have h1 := h (fun _ => 1) (fun _ => 1) (Sl2Braiding.e _ _ 0) (Sl2Braiding.e _ _ 0)
      (Sl2Braiding.e_zero_mem_weightSpace _ _)
      (fun _ => Sl2Braiding.E_smul_e_zero) (Sl2Braiding.e_zero_mem_weightSpace _ _)
    rw [Sl2Braiding.scaledWeightForm_datum, mul_one, zpow_one] at h1
    exact h1
  · have h1 := h (fun _ => 1) (fun _ => -1) (Sl2Braiding.e _ _ 0) (Sl2Braiding.e _ _ 1)
      (Sl2Braiding.e_zero_mem_weightSpace _ _) (fun _ => Sl2Braiding.E_smul_e_zero)
      (Sl2Braiding.e_one_mem_weightSpace _ _)
    rw [Sl2Braiding.scaledWeightForm_datum, one_mul, zpow_neg, zpow_one] at h1
    exact h1

theorem algebraMap_qHalf :
    algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) qHalf = (fracQHalf : FractionRing ℂ⟦X⟧) := rfl

theorem algebraMap_qHalfInv :
    algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧) qHalfInv =
      ((fracQHalf⁻¹ : (FractionRing ℂ⟦X⟧)ˣ) : FractionRing ℂ⟦X⟧) := by
  rw [fracQHalf, ← map_inv, ← hadicPow_neg]
  rfl

theorem algebraMap_fundCoord_fundBraidMap (i j k l : Fin 2) :
    algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)
        (fundCoord k l (fundBraidMap ((Pi.single i 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (Pi.single j 1 : Fin 2 → ℂ⟦X⟧)))) =
      ((Sl2Braiding.basis fracQHalf fracQHalf_pow_ne_one).tensorProduct
          (Sl2Braiding.basis fracQHalf fracQHalf_pow_ne_one)).repr
        (Sl2Braiding.braid fracQHalf fracQHalf_pow_ne_one
          (Sl2Braiding.e fracQHalf fracQHalf_pow_ne_one i ⊗ₜ[FractionRing ℂ⟦X⟧]
            Sl2Braiding.e fracQHalf fracQHalf_pow_ne_one j)) (k, l) := by
  rw [Sl2Braiding.braid_tmul, fundBraidMap_tmul]
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals
    simp [fundCoord_tmul, ← Sl2Braiding.basis_apply, Module.Basis.tensorProduct_repr_tmul_apply,
      algebraMap_qHalf, algebraMap_qHalfInv, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  ring

/-- The two notions of R-matrix braiding agree on the fundamental representation of `sl₂`.  Over
the field of fractions of `ℂ⟦X⟧`, with `s` the image of `q ^ (1/2) = exp (ħ / 2)`, so that the
parameter `s ^ 2` of the quantum group is the image of `q = exp ħ`, every R-matrix braiding of the
two-dimensional module with itself has, in the basis `e_i ⊗ e_j`, the matrix of every R-matrix
braiding of the fundamental representation over `ℂ⟦X⟧` in the basis `v_i ⊗ v_j`. -/
theorem IsRMatrixBraiding.algebraMap_fundCoord_eq_repr_sl2Fund
    {c : sl2Fund ⊗ sl2Fund ⟶ sl2Fund ⊗ sl2Fund} (hc : IsRMatrixBraiding c)
    {c' : fracFund ⊗[FractionRing ℂ⟦X⟧] fracFund →ₗ[FractionRing ℂ⟦X⟧]
      fracFund ⊗[FractionRing ℂ⟦X⟧] fracFund}
    (hc' : _root_.QuantumGroup.IsRMatrixBraiding Sl2Braiding.datum fracQHalf c')
    (i j k l : Fin 2) :
    algebraMap ℂ⟦X⟧ (FractionRing ℂ⟦X⟧)
        (fundCoord k l (c.hom ((Pi.single i 1 : Fin 2 → ℂ⟦X⟧) ⊗ₜ[ℂ⟦X⟧]
          (Pi.single j 1 : Fin 2 → ℂ⟦X⟧)))) =
      ((Sl2Braiding.basis fracQHalf fracQHalf_pow_ne_one).tensorProduct
          (Sl2Braiding.basis fracQHalf fracQHalf_pow_ne_one)).repr
        (c' (Sl2Braiding.e fracQHalf fracQHalf_pow_ne_one i ⊗ₜ[FractionRing ℂ⟦X⟧]
          Sl2Braiding.e fracQHalf fracQHalf_pow_ne_one j)) (k, l) := by
  rw [(isRMatrixBraiding_sl2Fund_iff c).mp hc, eq_braid_of_isRMatrixBraiding c' hc']
  exact algebraMap_fundCoord_fundBraidMap i j k l

theorem sl2Form_sl2Root_self : sl2Form (sl2Root ()) (sl2Root ()) / 2 = 1 := by
  rw [sl2Form_apply, sl2Root_apply]
  norm_num

theorem constantCoeff_qInt_hadicPow_three :
    constantCoeff (qInt (hadicPow 1) 3) = 3 := by
  have h := constantCoeff_qInt_hadicPow_succ (1 : ℂ) 2
  norm_num at h
  exact h

/-- The terms of the series up to `n = 3`. For highest weight vectors `v` and `w` of weight `3`
every R-matrix braiding sends `F ^ 3 v ⊗ w` to
`q ^ (-9/2) w ⊗ F ^ 3 v + (q - q⁻¹) [3] q ^ (-1/2) F w ⊗ F ^ 2 v +
(q - q⁻¹) ^ 2 [2] [3] q ^ (1/2) F ^ 2 w ⊗ F v + (q - q⁻¹) ^ 3 [2] [3] q ^ (-3/2) F ^ 3 w ⊗ v`. -/
theorem IsRMatrixBraiding.apply_pow_three_F_tmul {M N : HadicWeightRep sl2Lattice sl2Form sl2Root}
    {c : M ⊗ N ⟶ N ⊗ M} (hc : IsRMatrixBraiding c) {l m : Module.Dual ℂ ℂ} {v : M.M} {w : N.M}
    (hv : v ∈ weightSpace M.H l) (hw : w ∈ weightSpace N.H m) (hl : l 1 = 3) (hm : m 1 = 3)
    (hE : M.E () v = 0) :
    c.hom ((M.F () ^ 3) v ⊗ₜ[ℂ⟦X⟧] w) =
      (hadicPow (-(9 / 2)) : ℂ⟦X⟧) • (w ⊗ₜ[ℂ⟦X⟧] (M.F () ^ 3) v) +
      (qDiff sl2Form sl2Root () * qInt (hadicPow 1) 3 * (hadicPow (-(1 / 2)) : ℂ⟦X⟧)) •
        (N.F () w ⊗ₜ[ℂ⟦X⟧] (M.F () ^ 2) v) +
      (qDiff sl2Form sl2Root () ^ 2 * qInt (hadicPow 1) 2 * qInt (hadicPow 1) 3 *
          (hadicPow (1 / 2) : ℂ⟦X⟧)) •
        ((N.F () ^ 2) w ⊗ₜ[ℂ⟦X⟧] M.F () v) +
      (qDiff sl2Form sl2Root () ^ 3 * qInt (hadicPow 1) 2 * qInt (hadicPow 1) 3 *
          (hadicPow (-(3 / 2)) : ℂ⟦X⟧)) •
        ((N.F () ^ 3) w ⊗ₜ[ℂ⟦X⟧] v) := by
  set Q := qDiff sl2Form sl2Root () with hQ
  set A := qInt (hadicPow (1 : ℂ)) 2 with hA
  set T := qInt (hadicPow (1 : ℂ)) 3 with hT
  have hd := sl2Form_sl2Root_self
  have hl2 : 2 * pairing sl2Form l (sl2Root ()) = (3 : ℕ) * sl2Form (sl2Root ()) (sl2Root ()) := by
    rw [pairing_sl2Form, sl2Form_apply, sl2Root_apply, hl]
    norm_num
  have s1 : lowerScalar sl2Form sl2Root () l 1 = Q * T := by
    rw [lowerScalar_succ_eq sl2Form sl2Root () l hl2 (show 0 < 3 by omega), hd, hQ, hT]
    simp
  have s2 : lowerScalar sl2Form sl2Root () l 2 = Q * (A * A) := by
    rw [lowerScalar_succ_eq sl2Form sl2Root () l hl2 (show 1 < 3 by omega), hd, hQ, hA]
    norm_num
  have s3 : lowerScalar sl2Form sl2Root () l 3 = Q * T := by
    rw [lowerScalar_succ_eq sl2Form sl2Root () l hl2 (show 2 < 3 by omega), hd, hQ, hT]
    norm_num
  have hfac2 : qFactorial (hadicPow (1 : ℂ)) 2 = A := by
    simp [qFactorial, Finset.prod_range_succ, hA]
  have hfac3 : qFactorial (hadicPow (1 : ℂ)) 3 = A * T := by
    simp [qFactorial, Finset.prod_range_succ, hA, hT]
  have c1 : seriesCoeff sl2Form sl2Root () 1 = 1 := by
    simp [seriesCoeff, qFactorial]
  have c2 : seriesCoeff sl2Form sl2Root () 2 * A = (hadicPow 1 : ℂ⟦X⟧) := by
    rw [seriesCoeff, hd, hfac2, mul_assoc, PowerSeries.inv_mul_cancel _ (by
      rw [← hfac2]; exact constantCoeff_qFactorial_hadicPow_ne_zero 1 2), mul_one]
    norm_num
  have c3 : seriesCoeff sl2Form sl2Root () 3 * (A * T) = (hadicPow 3 : ℂ⟦X⟧) := by
    rw [seriesCoeff, hd, hfac3, mul_assoc, PowerSeries.inv_mul_cancel _ (by
      rw [← hfac3]; exact constantCoeff_qFactorial_hadicPow_ne_zero 1 3), mul_one,
      ← Units.val_pow_eq_pow_val, ← hadicPow_nat_mul]
    norm_num
  have hp : ∀ n : ℕ, pairing sl2Form (l - 3 • sl2Root () + n • sl2Root ()) (m - n • sl2Root ()) =
      (2 * n - 3) * (3 - 2 * n) / 2 := fun n => by
    rw [pairing_sl2Form]
    simp [sl2Root_apply, hl, hm]
    ring
  have h : c.hom ((M.F () ^ 3) v ⊗ₜ[ℂ⟦X⟧] w) = ∑ n ∈ Finset.range (3 + 1),
      seriesScalar sl2Form sl2Root () l m 3 n • ((N.F () ^ n) w ⊗ₜ[ℂ⟦X⟧] (M.F () ^ (3 - n)) v) :=
    apply_pow_F_tmul_eq_sum_seriesScalar M N c.hom () (c.comm_F ()) hv
      (fun m w hw => hc.1 l m v w hv (fun _ => hE) hw) 3 m w hw
  refine h.trans ?_
  have t0 : seriesScalar sl2Form sl2Root () l m 3 0 = (hadicPow (-(9 / 2)) : ℂ⟦X⟧) := by
    rw [seriesScalar, hp 0]
    norm_num [seriesCoeff, qFactorial]
  have t1 : seriesScalar sl2Form sl2Root () l m 3 1 = Q * T * (hadicPow (-(1 / 2)) : ℂ⟦X⟧) := by
    rw [seriesScalar, hp 1, c1, Finset.prod_range_one, Nat.sub_zero, s3]
    norm_num
  have t2 : seriesScalar sl2Form sl2Root () l m 3 2 =
      Q ^ 2 * A * T * (hadicPow (1 / 2) : ℂ⟦X⟧) := by
    rw [seriesScalar, hp 2, Finset.prod_range_succ, Finset.prod_range_one, Nat.sub_zero, s3,
      show 3 - 1 = 2 from rfl, s2]
    have e : (hadicPow 1 : ℂ⟦X⟧) * (hadicPow ((2 * ((2 : ℕ) : ℂ) - 3) * (3 - 2 * ((2 : ℕ) : ℂ)) / 2)
        : ℂ⟦X⟧) = (hadicPow (1 / 2) : ℂ⟦X⟧) := by
      rw [← Units.val_mul, ← hadicPow_add]
      norm_num
    linear_combination (Q ^ 2 * T * A * (hadicPow ((2 * ((2 : ℕ) : ℂ) - 3) * (3 - 2 * ((2 : ℕ) : ℂ))
      / 2) : ℂ⟦X⟧)) * c2 + (Q ^ 2 * T * A) * e
  have t3 : seriesScalar sl2Form sl2Root () l m 3 3 =
      Q ^ 3 * A * T * (hadicPow (-(3 / 2)) : ℂ⟦X⟧) := by
    rw [seriesScalar, hp 3, Finset.prod_range_succ, Finset.prod_range_succ, Finset.prod_range_one,
      Nat.sub_zero, s3, show 3 - 1 = 2 from rfl, s2, show 3 - 2 = 1 from rfl, s1]
    have e : (hadicPow 3 : ℂ⟦X⟧) * (hadicPow ((2 * ((3 : ℕ) : ℂ) - 3) * (3 - 2 * ((3 : ℕ) : ℂ)) / 2)
        : ℂ⟦X⟧) = (hadicPow (-(3 / 2)) : ℂ⟦X⟧) := by
      rw [← Units.val_mul, ← hadicPow_add]
      norm_num
    linear_combination (Q ^ 3 * T * A * (hadicPow ((2 * ((3 : ℕ) : ℂ) - 3) * (3 - 2 * ((3 : ℕ) : ℂ))
      / 2) : ℂ⟦X⟧)) * c3 + (Q ^ 3 * T * A) * e
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    t0, t1, t2, t3]
  simp
  rfl

/-- A string of highest weight `3` with `n = 3` occurs: `v₊ ⊗ (v₊ ⊗ v₊)` in `V ⊗ (V ⊗ V)` has
weight `3`, is killed by `E` and not by `F ^ 3`, and there is an R-matrix braiding of
`V ⊗ (V ⊗ V)` with itself. -/
theorem exists_highest_three_pow_F_ne_zero :
    ∃ (M : HadicWeightRep sl2Lattice sl2Form sl2Root) (v : M.M) (l : Module.Dual ℂ ℂ)
      (c : M ⊗ M ⟶ M ⊗ M), l 1 = 3 ∧ v ∈ weightSpace M.H l ∧ M.E () v = 0 ∧
        (M.F () ^ 3) v ≠ 0 ∧ IsRMatrixBraiding c := by
  have hp : (![1, 0] : Fin 2 → ℂ⟦X⟧) ∈ weightSpace sl2Fund.H LinearMap.id :=
    mem_weightSpace_fundH.mpr ⟨Or.inr rfl, Or.inl rfl⟩
  have hEp : fundE (![1, 0] : Fin 2 → ℂ⟦X⟧) = 0 := by simp [fundE_apply]
  let p : Fin 2 → ℂ⟦X⟧ := ![1, 0]
  let v : (sl2Fund ⊗ (sl2Fund ⊗ sl2Fund)).M := p ⊗ₜ[ℂ⟦X⟧] (p ⊗ₜ[ℂ⟦X⟧] p)
  have hv : v ∈ weightSpace (sl2Fund ⊗ (sl2Fund ⊗ sl2Fund)).H
      (LinearMap.id + sl2Root ()) :=
    tmul_mem_weightSpace sl2Fund (sl2Fund ⊗ sl2Fund) hp plus_tmul_plus_mem_weightSpace
  have hE : (sl2Fund ⊗ (sl2Fund ⊗ sl2Fund)).E () v = 0 := by
    have h2 : fundE p ⊗ₜ[ℂ⟦X⟧] fundK (sl2Root ()) p + p ⊗ₜ[ℂ⟦X⟧] fundE p =
        (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) := by
      simp [p, hEp]
    change fundE p ⊗ₜ[ℂ⟦X⟧]
        TensorProduct.map (fundK (sl2Root ())) (fundK (sl2Root ())) (p ⊗ₜ[ℂ⟦X⟧] p) +
      p ⊗ₜ[ℂ⟦X⟧] (fundE p ⊗ₜ[ℂ⟦X⟧] fundK (sl2Root ()) p + p ⊗ₜ[ℂ⟦X⟧] fundE p) =
        (0 : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)))
    rw [h2, show fundE p = 0 from hEp, TensorProduct.zero_tmul, TensorProduct.tmul_zero, add_zero]
  have hne : v ≠ 0 := by
    intro h
    let f : (Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] ((Fin 2 → ℂ⟦X⟧) ⊗[ℂ⟦X⟧] (Fin 2 → ℂ⟦X⟧)) →ₗ[ℂ⟦X⟧] ℂ⟦X⟧ :=
      (TensorProduct.lid ℂ⟦X⟧ ℂ⟦X⟧).toLinearMap ∘ₗ
        TensorProduct.map (LinearMap.proj (R := ℂ⟦X⟧) (0 : Fin 2)) (fundCoord 0 0)
    have h1 : f (p ⊗ₜ[ℂ⟦X⟧] (p ⊗ₜ[ℂ⟦X⟧] p)) = 0 :=
      (congrArg f (show p ⊗ₜ[ℂ⟦X⟧] (p ⊗ₜ[ℂ⟦X⟧] p) = 0 from h)).trans (map_zero f)
    simp [f, p, fundCoord_tmul] at h1
  obtain ⟨n, hn, hFn, -⟩ := exists_natCast_of_F_E (sl2Fund ⊗ (sl2Fund ⊗ sl2Fund)) () hv
    (by rw [hE, map_zero]) hne
  have hn3 : n = 3 := by
    rw [pairing_sl2Form, sl2Form_apply] at hn
    simp [sl2Root_apply] at hn
    have h3 : (n : ℂ) = 3 := by linear_combination (-1 / 2 : ℂ) * hn
    exact_mod_cast h3
  subst hn3
  obtain ⟨c, hc, -⟩ := existsUnique_isRMatrixBraiding_of_unique
    (sl2Fund ⊗ (sl2Fund ⊗ sl2Fund)) (sl2Fund ⊗ (sl2Fund ⊗ sl2Fund))
  exact ⟨_, v, _, c, by simp [sl2Root_apply]; norm_num, hv, hE, hFn, hc⟩


end Fundamental

end

end QuantumGroup.HadicWeightRep
