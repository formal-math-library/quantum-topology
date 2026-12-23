import Canon.Skein.PoissonOrder.Frobenius
import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Algebra.Quaternion
import Mathlib.RingTheory.Bialgebra.SymmetricAlgebra
import Mathlib.RingTheory.Bialgebra.TensorProduct

noncomputable section

open TensorProduct

namespace PoissonOrderFrobeniusSanity

variable {k H U Z Aq : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [Ring U] [Bialgebra k U]
  [CommRing Z] [Algebra k Z] [Ring Aq] [Algebra k Aq]
  {fr : H →ₐ[k] U} {δ : U →ₗ[k] U ⊗[k] U} {P : PoissonAlgebra k Z}
  {MA : Bialgebra.ModuleAlgebra k H Aq} (O : FrobeniusPoissonOrder fr δ P MA)

/-- For a primitive `x` (`Δx = x ⊗ 1 + 1 ⊗ x`) with `δx = y ⊗ w`, the Poisson action satisfies
`x.{a, b} = {x.a, b} + {a, x.b} + (y.a)(w.b)` (GJS Proposition 2.8's formula).
Catalogue: qt-def-frobenius-poisson-order. -/
theorem act_bracket_of_primitive (x y w : U)
    (hx : Coalgebra.comul (R := k) x = x ⊗ₜ 1 + 1 ⊗ₜ x) (hδ : δ x = y ⊗ₜ w) (a b : Z) :
    O.actZ.act x (P.bracket a b) = P.bracket (O.actZ.act x a) b + P.bracket a (O.actZ.act x b) +
      O.actZ.act y a * O.actZ.act w b := by
  rw [O.act_bracket, hx, hδ]
  simp only [map_add, lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply,
    AlgHom.toLinearMap_apply, map_one, Module.End.one_apply, LinearMap.mul_apply_apply]

/-- Degenerate case `x = 1`: as `Δ1 = 1 ⊗ 1`, the Poisson-action law forces the cobracket term
of `1` to vanish, `(δ1)'.a (δ1)''.b = 0`.
Catalogue: qt-def-frobenius-poisson-order. -/
theorem act_bracket_one (a b : Z) :
    lift ((LinearMap.mul k Z).compl₁₂ (O.actZ.act.toLinearMap.flip a)
      (O.actZ.act.toLinearMap.flip b)) (δ 1) = 0 := by
  have e := O.act_bracket 1 a b
  simp only [map_one, Module.End.one_apply, Bialgebra.comul_one, Algebra.TensorProduct.one_def,
    lift.tmul, LinearMap.compl₁₂_apply, LinearMap.flip_apply, AlgHom.toLinearMap_apply,
    left_eq_add] at e
  exact e

/-- The embedding sends `Z^G` to `fr`-twisted invariants: `h.i(z) = ε(fr h) i(z)` for `z ∈ Z^G`.
Catalogue: qt-def-frobenius-poisson-order. -/
theorem act_toAlgHom_of_mem_invariants (z : Z) (hz : z ∈ O.invariants) (h : H) :
    MA.act h (O.toAlgHom z) = Coalgebra.counit (R := k) (fr h) • O.toAlgHom z := by
  have e := (Submodule.mem_iInf _).1 hz (fr h)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
    LinearMap.id_apply] at e
  rw [← O.toAlgHom_act, e, map_smul]

variable {H' OG : Type*} [Ring H'] [Algebra k H'] [CommRing OG] [Algebra k OG]
  {S : HopfAlgebra.MomentMapSetup k H H'} {incl : OG →ₐ[k] H'}

/-- The classical moment map `μ^*` of a Frobenius quantum moment map is determined by `μ_q`.
Catalogue: qt-def-frobenius-quantum-moment-map. -/
theorem classical_eq_of_toAlgHom_eq (Φ Ψ : O.FrobeniusQuantumMomentMap S incl)
    (e : Φ.toAlgHom = Ψ.toAlgHom) : Φ.classical = Ψ.classical := by
  ext h
  apply O.injective
  rw [← Φ.toAlgHom_incl, ← Ψ.toAlgHom_incl, e]

/-- For `h ∈ O(G)`, `μ_q(h) = 0` if and only if `μ^*(h) = 0`.
Catalogue: qt-def-frobenius-quantum-moment-map. -/
theorem toAlgHom_incl_eq_zero_iff (Φ : O.FrobeniusQuantumMomentMap S incl) (h : OG) :
    Φ.toAlgHom (incl h) = 0 ↔ Φ.classical h = 0 := by
  rw [Φ.toAlgHom_incl]
  exact O.injective.eq_iff' (map_zero _)

/-- Degenerate case: where `O(G) → O_q(G)` lands in the scalars, `incl h = c · 1`, the classical
moment map is the constant `μ^*(h) = c · 1`.
Catalogue: qt-def-frobenius-quantum-moment-map. -/
theorem classical_eq_algebraMap_of_incl_eq (Φ : O.FrobeniusQuantumMomentMap S incl) (h : OG)
    (c : k) (hc : incl h = algebraMap k H' c) : Φ.classical h = algebraMap k Z c := by
  apply O.injective
  rw [← Φ.toAlgHom_incl, hc, AlgHom.commutes, AlgHom.commutes]

variable {MG : Bialgebra.ModuleAlgebra k U OG} {dr : OG →ₗ[k] OG ⊗[k] U}

/-- If the dressing tensor of `h` is `f ⊗ x`, then `{μ^* h, a} = μ^*(f) (x.a)` (equation (2.1),
bracket with `μ^* h` on the left).
Catalogue: qt-def-weakly-g-hamiltonian-frobenius-poisson-order. -/
theorem bracket_classical_of_dr_eq (W : O.WeaklyHamiltonian S incl MG dr) (h f : OG) (x : U)
    (e : dr h = f ⊗ₜ x) (a : Z) :
    P.bracket (W.classical h) a = W.classical f * O.actZ.act x a := by
  rw [W.classical_bracket, e]
  simp only [lift.tmul, LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply, LinearMap.flip_apply,
    LinearMap.mul_apply_apply]

/-- Degenerate case: where the dressing tensor of `h` vanishes, `μ^* h` is a Casimir,
`{μ^* h, a} = 0`.
Catalogue: qt-def-weakly-g-hamiltonian-frobenius-poisson-order. -/
theorem bracket_classical_eq_zero_of_dr_eq_zero (W : O.WeaklyHamiltonian S incl MG dr) (h : OG)
    (hdr : dr h = 0) (a : Z) : P.bracket (W.classical h) a = 0 := by
  rw [W.classical_bracket, hdr, map_zero]

/-- `μ^*` sends conjugation-invariant functions on `G` to `Z^G`.
Catalogue: qt-def-weakly-g-hamiltonian-frobenius-poisson-order. -/
theorem classical_mem_invariants (W : O.WeaklyHamiltonian S incl MG dr) (h : OG)
    (hh : ∀ x : U, MG.act x h = Coalgebra.counit (R := k) x • h) :
    W.classical h ∈ O.invariants := by
  refine (Submodule.mem_iInf _).2 fun x => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero, LinearMap.smul_apply,
    LinearMap.id_apply, ← W.classical_act, hh, map_smul]

/-- Degenerate case: the unit of `Z` lies in `Z^G`.
Catalogue: qt-def-g-hamiltonian-frobenius-poisson-order. -/
theorem one_mem_invariants : (1 : Z) ∈ O.invariants := by
  refine (Submodule.mem_iInf _).2 fun x => ?_
  rw [LinearMap.mem_ker, LinearMap.sub_apply, O.actZ.act_one, LinearMap.smul_apply,
    LinearMap.id_apply, sub_self]

/-- For `z ∈ Z^G`, `D(z)` preserves the quantum moment map ideal `I_q` (GJS, proof of
Proposition 3.20).
Catalogue: qt-def-g-hamiltonian-frobenius-poisson-order. -/
theorem derivation_mem_reductionIdeal (W : O.Hamiltonian S incl MG dr) (ξq : H' →ₐ[k] k)
    (z : Z) (hz : z ∈ O.invariants) {a : Aq} (ha : a ∈ W.reductionIdeal ξq) :
    O.derivation z a ∈ W.reductionIdeal ξq := by
  unfold HopfAlgebra.QuantumMomentMap.reductionIdeal at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, -, rfl⟩ := hx
    rw [W.derivation_toAlgHom z hz h]
    exact Submodule.zero_mem _
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x hx' hx =>
    rw [smul_eq_mul, O.derivation_mul]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ hx') (Submodule.smul_mem _ r hx)

/-- For `z ∈ Z^G`, `D(z)` preserves the invariance condition defining `A_q ⫽ U_q^L(𝔤)`:
if `x.a - ε(x) a ∈ I_q` for all `x`, then so does `D(z)(a)`.
Catalogue: qt-def-g-hamiltonian-frobenius-poisson-order. -/
theorem derivation_invariant (W : O.Hamiltonian S incl MG dr) (ξq : H' →ₐ[k] k) (z : Z)
    (hz : z ∈ O.invariants) (a : Aq)
    (ha : ∀ x : H, MA.act x a - Coalgebra.counit (R := k) x • a ∈ W.reductionIdeal ξq) (x : H) :
    MA.act x (O.derivation z a) - Coalgebra.counit (R := k) x • O.derivation z a ∈
      W.reductionIdeal ξq := by
  rw [← W.derivation_act z hz, ← map_smul, ← map_sub]
  exact derivation_mem_reductionIdeal O W ξq z hz (ha x)

/-- `I ⊆ I_q`: the embedding sends the moment map ideal `I ⊆ Z` into `I_q`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem toAlgHom_mem_reductionIdeal (W : O.WeaklyHamiltonian S incl MG dr) (ξq : H' →ₐ[k] k)
    {z : Z} (hz : z ∈ W.momentIdeal ξq) : O.toAlgHom z ∈ W.reductionIdeal ξq := by
  unfold FrobeniusPoissonOrder.WeaklyHamiltonian.momentIdeal at hz
  unfold HopfAlgebra.QuantumMomentMap.reductionIdeal
  induction hz using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl⟩ := hx
    rw [← W.toAlgHom_incl]
    exact Submodule.subset_span ⟨incl h, hh, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul r x _ hx => rw [smul_eq_mul, map_mul]; exact Submodule.smul_mem _ _ hx

/-- Degenerate case: for `u = k · 1` (the Hopf kernel of an injective `fr`, `botKernelSubalgebra`)
every class is `u`-invariant, `E^ξ = A_q / I_q`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem smallReduction_bot (W : O.WeaklyHamiltonian S incl MG dr) (ξq : H' →ₐ[k] k)
    (u : HopfAlgebra.KernelSubalgebra fr) (hu : u.toSubalgebra = ⊥) :
    W.smallReduction ξq u = ⊤ := by
  refine eq_top_iff.2 fun y _ => ?_
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ y
  refine ⟨a, (Submodule.mem_iInf _).2 fun ⟨h, hh⟩ => ?_, rfl⟩
  rw [hu] at hh
  obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hh
  simp only [AlgHom.commutes, Bialgebra.counit_algebraMap, Submodule.mem_comap,
    LinearMap.sub_apply, Module.algebraMap_end_apply, LinearMap.smul_apply, LinearMap.id_coe,
    id_eq, sub_self, zero_mem]

/-- `i(Z)` commutes with the action of `u ⊆ ker fr`: `h.(i(z) a) = i(z) (h.a)` for `h ∈ u`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem act_toAlgHom_mul (u : HopfAlgebra.KernelSubalgebra fr) {h : H}
    (hh : h ∈ u.toSubalgebra) (z : Z) (a : Aq) :
    MA.act h (O.toAlgHom z * a) = O.toAlgHom z * MA.act h a := by
  obtain ⟨t, ht⟩ := u.comul_mem h hh
  have key : ∀ t : u.toSubalgebra ⊗[k] u.toSubalgebra,
      LinearMap.mul' k Aq (map (lift MA.act.toLinearMap) (lift MA.act.toLinearMap)
        (tensorTensorTensorComm k H H Aq Aq
          (map u.toSubalgebra.val.toLinearMap u.toSubalgebra.val.toLinearMap t ⊗ₜ
            (O.toAlgHom z ⊗ₜ a)))) =
      O.toAlgHom z * MA.act (TensorProduct.lid k H (LinearMap.rTensor H
        (Coalgebra.counit (R := k)) (map u.toSubalgebra.val.toLinearMap
          u.toSubalgebra.val.toLinearMap t))) a := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero => simp only [map_zero, zero_tmul, LinearMap.zero_apply, mul_zero]
    | tmul p q =>
      simp only [map_tmul, AlgHom.toLinearMap_apply, Subalgebra.coe_val,
        tensorTensorTensorComm_tmul, lift.tmul, ← O.toAlgHom_act, u.fr_eq p p.2,
        AlgHom.commutes, Module.algebraMap_end_apply, map_smul, LinearMap.mul'_apply,
        Algebra.smul_mul_assoc, LinearMap.rTensor_tmul, lid_tmul, LinearMap.smul_apply,
        Algebra.mul_smul_comm]
    | add t₁ t₂ h₁ h₂ =>
      simp only [map_add, add_tmul, h₁, h₂, LinearMap.add_apply, mul_add]
  rw [MA.act_mul, ← ht, key, ht, Coalgebra.rTensor_counit_comul, lid_tmul, one_smul]

/-- `E^ξ` is stable under `i(Z)`: `i(z) · E^ξ ⊆ E^ξ` (with `toAlgHom_smul_eq_zero`, `E^ξ` is a
`Z / I`-module, i.e. a sheaf over `μ⁻¹(ξ) = Spec(Z / I)`).
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem toAlgHom_smul_mem_smallReduction (W : O.WeaklyHamiltonian S incl MG dr)
    (ξq : H' →ₐ[k] k) (u : HopfAlgebra.KernelSubalgebra fr) (z : Z)
    {e : Aq ⧸ W.reductionIdeal ξq} (he : e ∈ W.smallReduction ξq u) :
    O.toAlgHom z • e ∈ W.smallReduction ξq u := by
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 he
  refine Submodule.mem_map.2 ⟨O.toAlgHom z * a, (Submodule.mem_iInf _).2 fun h => ?_, rfl⟩
  have hh := (Submodule.mem_iInf _).1 ha h
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply] at hh ⊢
  rw [act_toAlgHom_mul O u h.2, ← mul_smul_comm, ← mul_sub]
  exact (W.reductionIdeal ξq).smul_mem (O.toAlgHom z) hh

/-- `i(I)` acts by zero on `A_q / I_q`, so `Z` acts on `E^ξ` through `Z / I`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem toAlgHom_smul_eq_zero (W : O.WeaklyHamiltonian S incl MG dr) (ξq : H' →ₐ[k] k)
    {z : Z} (hz : z ∈ W.momentIdeal ξq) (e : Aq ⧸ W.reductionIdeal ξq) :
    O.toAlgHom z • e = 0 := by
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ e
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
    (O.commute z a).eq]
  exact (W.reductionIdeal ξq).smul_mem a (toAlgHom_mem_reductionIdeal O W ξq hz)

/-- For `ξ_q` `H`-linear, `I_q` is `H`-stable, so `H` acts on `A_q / I_q`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem act_mem_reductionIdeal (W : O.WeaklyHamiltonian S incl MG dr) (ξq : H' →ₐ[k] k)
    (hξ : ∀ h x, ξq (S.action h x) = Coalgebra.counit (R := k) h * ξq x) (h : H) {a : Aq}
    (ha : a ∈ W.reductionIdeal ξq) : MA.act h a ∈ W.reductionIdeal ξq := by
  revert h
  unfold HopfAlgebra.QuantumMomentMap.reductionIdeal at ha ⊢
  induction ha using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨y, hy, rfl⟩ := hx
    intro h
    have e := W.map_smul h y
    rw [AlgHom.toLinearMap_apply] at e
    rw [← e]
    refine Submodule.subset_span ⟨S.action h y, ?_, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker] at hy ⊢
    rw [hξ, hy, mul_zero]
  | zero => intro h; rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => intro h; rw [map_add]; exact Submodule.add_mem _ (hx h) (hy h)
  | smul r x _ hx =>
    intro h
    rw [smul_eq_mul, MA.act_mul]
    induction Coalgebra.comul (R := k) h using TensorProduct.induction_on with
    | zero => simp only [zero_tmul, map_zero, zero_mem]
    | tmul p q =>
      simpa only [tensorTensorTensorComm_tmul, map_tmul, lift.tmul, AlgHom.toLinearMap_apply,
        LinearMap.mul'_apply, smul_eq_mul] using Submodule.smul_mem _ (MA.act p r) (hx q)
    | add c₁ c₂ h₁ h₂ =>
      rw [add_tmul, map_add, map_add, map_add]
      exact Submodule.add_mem _ h₁ h₂

/-- `A^ξ = A_q ⫽ U_q^L(𝔤)` is contained in `E^ξ = (A_q / I_q)^u` for every `u`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem hamiltonianReduction_le_smallReduction (W : O.WeaklyHamiltonian S incl MG dr)
    (ξq : H' →ₐ[k] k)
    (hξ : ∀ h x, ξq (S.action h x) = Coalgebra.counit (R := k) h * ξq x)
    (u : HopfAlgebra.KernelSubalgebra fr) :
    HopfAlgebra.QuantumMomentMap.hamiltonianReduction MA W.toQuantumMomentMap ξq hξ ≤
      W.smallReduction ξq u :=
  Submodule.map_mono (le_iInf fun h => iInf_le _ (h : H))

/-- `A^ξ ≅ π_*(E^ξ)^G` on global sections: `A^ξ` is the `H`-invariant part of `E^ξ`, the classes
of `E^ξ` all of whose representatives `a` have `h.a - ε(h) a ∈ I_q` for every `h ∈ H` (`G` acting
on `E^ξ` through `H / u`).
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem mem_hamiltonianReduction_iff (W : O.WeaklyHamiltonian S incl MG dr) (ξq : H' →ₐ[k] k)
    (hξ : ∀ h x, ξq (S.action h x) = Coalgebra.counit (R := k) h * ξq x)
    (u : HopfAlgebra.KernelSubalgebra fr) (e : Aq ⧸ W.reductionIdeal ξq) :
    e ∈ HopfAlgebra.QuantumMomentMap.hamiltonianReduction MA W.toQuantumMomentMap ξq hξ ↔
      e ∈ W.smallReduction ξq u ∧ ∀ a : Aq, Submodule.Quotient.mk a = e → ∀ h : H,
        MA.act h a - Coalgebra.counit (R := k) h • a ∈ W.reductionIdeal ξq := by
  constructor
  · intro he
    refine ⟨hamiltonianReduction_le_smallReduction O W ξq hξ u he, ?_⟩
    unfold HopfAlgebra.QuantumMomentMap.hamiltonianReduction at he
    obtain ⟨b, hb, rfl⟩ := Submodule.mem_map.1 he
    intro a hab h
    have hb' := (Submodule.mem_iInf _).1 hb h
    rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply] at hb'
    have hab' : a - b ∈ W.reductionIdeal ξq := (Submodule.Quotient.eq _).1 hab
    have e : MA.act h a - Coalgebra.counit (R := k) h • a = (MA.act h b -
        Coalgebra.counit (R := k) h • b) +
        (MA.act h (a - b) - Coalgebra.counit (R := k) h • (a - b)) := by
      rw [map_sub, smul_sub]
      abel
    rw [e]
    exact Submodule.add_mem _ hb' (Submodule.sub_mem _ (act_mem_reductionIdeal O W ξq hξ h hab')
      (Submodule.smul_of_tower_mem _ (Coalgebra.counit (R := k) h) hab'))
  · rintro ⟨he, hall⟩
    unfold FrobeniusPoissonOrder.WeaklyHamiltonian.smallReduction at he
    unfold HopfAlgebra.QuantumMomentMap.hamiltonianReduction
    obtain ⟨a, -, rfl⟩ := Submodule.mem_map.1 he
    exact Submodule.mem_map.2 ⟨a, (Submodule.mem_iInf _).2 fun h => hall a rfl h, rfl⟩

/-- For injective `fr`, the scalars `k ⊆ H` are the Hopf kernel of `fr`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
def botKernelSubalgebra (hfr : Function.Injective fr) : HopfAlgebra.KernelSubalgebra fr where
  toSubalgebra := ⊥
  comul_mem h hh := by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hh
    refine ⟨c • (1 ⊗ₜ 1), ?_⟩
    rw [map_smul, map_tmul, Algebra.algebraMap_eq_smul_one, map_smul, Bialgebra.comul_one,
      Algebra.TensorProduct.one_def]
    rfl
  fr_eq h hh := by
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hh
    rw [AlgHom.commutes]
    congr 1
    rw [Algebra.algebraMap_eq_smul_one c, map_smul, Bialgebra.counit_one, smul_eq_mul, mul_one]
  ker_eq := by
    rw [(RingHom.injective_iff_ker_eq_bot fr).1 hfr, Ideal.span_eq_bot]
    rintro h ⟨hh, hε⟩
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hh
    rw [Algebra.algebraMap_eq_smul_one c, map_smul, Bialgebra.counit_one, smul_eq_mul,
      mul_one] at hε
    rw [hε, map_zero]

/-- DEGENERATE: `u = k = H = U`, `fr = id` (the scalars of the trivial Hopf algebra `ℚ`).
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
def kernelSubalgebraScalars : HopfAlgebra.KernelSubalgebra (AlgHom.id ℚ ℚ) :=
  botKernelSubalgebra Function.injective_id

section TrivialG

variable {k H Z Aq : Type*} [CommRing k] [Ring H] [HopfAlgebra k H] [CommRing Z] [Algebra k Z]
  [Ring Aq] [Algebra k Aq] {δ : k →ₗ[k] k ⊗[k] k} {P : PoissonAlgebra k Z}
  {MA : Bialgebra.ModuleAlgebra k H Aq}
  (O : FrobeniusPoissonOrder (Bialgebra.counitAlgHom k H) δ P MA)
  {H' OG : Type*} [Ring H'] [Algebra k H'] [CommRing OG] [Algebra k OG]
  {S : HopfAlgebra.MomentMapSetup k H H'} {incl : OG →ₐ[k] H'}
  {MG : Bialgebra.ModuleAlgebra k k OG} {dr : OG →ₗ[k] OG ⊗[k] k}

/-- `G` trivial (`U = k`, `fr = ε`): the exact sequence forces `u = H`, and GJS (3.4) reads
`A^ξ = (E^ξ)^G = E^ξ`, i.e. `A_q ⫽ H = (A_q / I_q)^u`.
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
theorem hamiltonianReduction_eq_smallReduction_of_counit (W : O.WeaklyHamiltonian S incl MG dr)
    (ξq : H' →ₐ[k] k) (hξ : ∀ h x, ξq (S.action h x) = Coalgebra.counit (R := k) h * ξq x)
    (u : HopfAlgebra.KernelSubalgebra (Bialgebra.counitAlgHom k H)) :
    HopfAlgebra.QuantumMomentMap.hamiltonianReduction MA W.toQuantumMomentMap ξq hξ =
      W.smallReduction ξq u := by
  refine le_antisymm (hamiltonianReduction_le_smallReduction O W ξq hξ u) fun e he => ?_
  unfold FrobeniusPoissonOrder.WeaklyHamiltonian.smallReduction at he
  unfold HopfAlgebra.QuantumMomentMap.hamiltonianReduction
  obtain ⟨a, ha, rfl⟩ := Submodule.mem_map.1 he
  refine Submodule.mem_map.2 ⟨a, (Submodule.mem_iInf _).2 fun x => ?_, rfl⟩
  have key : ∀ y ∈ Ideal.span {h : H | h ∈ u.toSubalgebra ∧ Coalgebra.counit (R := k) h = 0},
      MA.act y a ∈ W.reductionIdeal ξq := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem h hh =>
      have hh' := (Submodule.mem_iInf _).1 ha ⟨h, hh.1⟩
      rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply,
        LinearMap.id_apply] at hh'
      simpa only [hh.2, zero_smul, sub_zero, Submodule.restrictScalars_mem] using hh'
    | zero => rw [map_zero, LinearMap.zero_apply]; exact zero_mem _
    | add y z _ _ hy hz => rw [map_add, LinearMap.add_apply]; exact add_mem hy hz
    | smul r y _ hy =>
      rw [smul_eq_mul, map_mul, Module.End.mul_apply]
      exact act_mem_reductionIdeal O W ξq hξ r hy
  have hx : x - algebraMap k H (Coalgebra.counit (R := k) x) ∈
      RingHom.ker (Bialgebra.counitAlgHom k H) := by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Bialgebra.counitAlgHom_apply,
      Algebra.algebraMap_self, RingHom.id_apply, sub_self]
  have hxa := key _ (u.ker_eq ▸ hx)
  rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, Module.algebraMap_end_apply] at hxa
  rw [Submodule.mem_comap, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply]
  exact hxa

end TrivialG

end PoissonOrderFrobeniusSanity

namespace PoissonOrderFrobeniusSanity

open Coalgebra MonoidAlgebra MvPolynomial

open scoped Quaternion

namespace QPlane

/-- `ℚ[x, y]`. -/
abbrev R2 : Type := MvPolynomial (Fin 2) ℚ

lemma pderiv_comm (i j : Fin 2) (f : R2) : pderiv i (pderiv j f) = pderiv j (pderiv i f) := by
  classical
  have hc : ∀ (m : Fin 2) (q : Prop) [Decidable q], pderiv m (if q then (1 : R2) else 0) = 0 := by
    intro m q _
    split_ifs <;> simp
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n h =>
    simp only [pderiv_mul, map_add, pderiv_X, Pi.single_apply, hc, mul_zero, add_zero, h]
    ring

/-- The Euler derivation `Xᵢ ∂ᵢ` of `ℚ[X, Y]`. -/
def euler (i : Fin 2) (f : R2) : R2 := X i * pderiv i f

lemma euler_apply (i : Fin 2) (f : R2) : euler i f = X i * pderiv i f := rfl

@[simp] lemma euler_add (i : Fin 2) (f g : R2) : euler i (f + g) = euler i f + euler i g := by
  simp only [euler_apply, map_add]; ring

@[simp] lemma euler_sub (i : Fin 2) (f g : R2) : euler i (f - g) = euler i f - euler i g := by
  simp only [euler_apply, map_sub]; ring

@[simp] lemma euler_zero (i : Fin 2) : euler i 0 = 0 := by simp [euler_apply]

@[simp] lemma euler_smul (i : Fin 2) (c : ℚ) (f : R2) : euler i (c • f) = c • euler i f := by
  simp only [euler_apply, smul_eq_C_mul, pderiv_mul, pderiv_C, zero_mul, zero_add]; ring

lemma euler_mul (i : Fin 2) (f g : R2) : euler i (f * g) = euler i f * g + f * euler i g := by
  simp only [euler_apply, pderiv_mul]; ring

@[simp] lemma euler_C (i : Fin 2) (r : ℚ) : euler i (C r) = 0 := by simp [euler_apply]

@[simp] lemma euler_C_mul (i : Fin 2) (c : ℚ) (f : R2) : euler i (C c * f) = C c * euler i f := by
  rw [euler_mul, euler_C, zero_mul, zero_add]

@[simp] lemma euler_four (i : Fin 2) : euler i 4 = 0 := by
  rw [← map_ofNat C 4, euler_C]

@[simp] lemma euler_one (i : Fin 2) : euler i 1 = 0 := by simp [euler_apply]

@[simp] lemma euler_X_self (i : Fin 2) : euler i (X i) = X i := by simp [euler_apply]

@[simp] lemma euler_zero_X_one : euler 0 (X 1 : R2) = 0 := by simp [euler_apply, pderiv_X]

@[simp] lemma euler_one_X_zero : euler 1 (X 0 : R2) = 0 := by simp [euler_apply, pderiv_X]

lemma euler_comm (f : R2) : euler 0 (euler 1 f) = euler 1 (euler 0 f) := by
  simp only [euler_apply, pderiv_mul, pderiv_comm 0 1]
  simp [pderiv_X]
  ring

/-- The log-canonical bracket `{f, g} = ℓ² (Y∂ᵧf · X∂ₓg − X∂ₓf · Y∂ᵧg)`, `ℓ = 2`: `{Y, X} = 4XY`. -/
def logFun (f g : R2) : R2 := 4 * (euler 1 f * euler 0 g - euler 0 f * euler 1 g)

/-- The quantum plane `ℚ_{-1}[x, y]` (`xy = -yx`) as the quaternion algebra `ℍ[ℚ[X, Y], X, Y]`
over its centre `ℚ[X, Y] = ℚ[x², y²]`: `x = i`, `y = j`, `xy = k`. -/
abbrev QP : Type := ℍ[R2, X 0, X 1]

/-- `σ_s : f(X, Y) ↦ f(sX, Y)`, the point `s` of `G_m` acting on `ℚ[X, Y]` (`X` of weight `1`). -/
def scale (s : ℚ) : R2 →ₐ[ℚ] R2 := aeval ![C s * X 0, X 1]

@[simp] lemma scale_X0 (s : ℚ) : scale s (X 0) = C s * X 0 := by simp [scale]

@[simp] lemma scale_X1 (s : ℚ) : scale s (X 1) = X 1 := by simp [scale]

@[simp] lemma scale_C (s r : ℚ) : scale s (C r) = C r := by simp [scale]

lemma scale_euler (s : ℚ) (i : Fin 2) (f : R2) : scale s (euler i f) = euler i (scale s f) := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p n h =>
    rw [euler_mul, map_add, map_mul, map_mul, h, map_mul, euler_mul]
    congr 2
    fin_cases i <;> fin_cases n <;> simp

lemma scale_scale (s t : ℚ) (f : R2) : scale s (scale t f) = scale (s * t) f := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp [C_mul]
  ring

lemma scale_one (f : R2) : scale 1 f = f := by
  rw [← AlgHom.id_apply (R := ℚ) f]
  congr 1
  refine MvPolynomial.algHom_ext fun i => ?_
  fin_cases i <;> simp

/-- `s ↦ σ_s`, the `ℚˣ`-action on `ℚ[X, Y]`. -/
def scaleHom : ℚˣ →* Module.End ℚ R2 where
  toFun s := (scale s).toLinearMap
  map_one' := LinearMap.ext fun f => by simp [scale_one]
  map_mul' s t := LinearMap.ext fun f => by simp [scale_scale]

/-- The Euler derivation `X∂ₓ` as an endomorphism. -/
def eulerEnd : Module.End ℚ R2 where
  toFun := euler 0
  map_add' := euler_add 0
  map_smul' := euler_smul 0

/-- `U = ℚ[ℚˣ] ⊗ U(Lie G_m)`, `U(Lie G_m) = Sym(ℚ)`: the points and the Lie algebra of `G_m`. -/
abbrev UG : Type := MonoidAlgebra ℚ ℚˣ ⊗[ℚ] SymmetricAlgebra ℚ ℚ

/-- The generator `e = ι 1` of `Lie G_m` acting by `X∂ₓ`. -/
def symAct : SymmetricAlgebra ℚ ℚ →ₐ[ℚ] Module.End ℚ R2 :=
  (Polynomial.aeval (R := ℚ) eulerEnd).comp (SymmetricAlgebra.lift
    (LinearMap.toSpanSingleton ℚ (Polynomial ℚ) Polynomial.X))

lemma symAct_ι (c : ℚ) : symAct (SymmetricAlgebra.ι ℚ ℚ c) = c • eulerEnd := by
  simp [symAct, SymmetricAlgebra.lift_ι_apply]

lemma scale_comm_euler (s : ℚ) : Commute (scale s).toLinearMap eulerEnd :=
  LinearMap.ext fun f => by simp [eulerEnd, scale_euler]

/-- `U` acting on `ℚ[X, Y]`: `s ⊗ e^n ↦ σ_s (X∂ₓ)^n`. -/
def uAct : UG →ₐ[ℚ] Module.End ℚ R2 :=
  Algebra.TensorProduct.lift (MonoidAlgebra.lift ℚ (Module.End ℚ R2) ℚˣ scaleHom) symAct
    (fun x y => by
      induction y using SymmetricAlgebra.induction with
      | algebraMap r => rw [AlgHom.commutes]; exact Algebra.commute_algebraMap_right r _
      | ι c =>
        rw [symAct_ι]
        refine Commute.smul_right ?_ c
        induction x using MonoidAlgebra.induction_linear with
        | zero => simp
        | add x y hx hy => rw [map_add]; exact hx.add_left hy
        | single s c' =>
          rw [MonoidAlgebra.lift_single]
          exact (scale_comm_euler _).smul_left c'
      | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
      | add a b ha hb => rw [map_add]; exact ha.add_right hb)

lemma uAct_single (s : ℚˣ) (f : R2) :
    uAct (MonoidAlgebra.single s 1 ⊗ₜ 1) f = scale s f := by
  simp [uAct, Algebra.TensorProduct.lift_tmul, MonoidAlgebra.lift_single, scaleHom]

lemma uAct_ι (f : R2) : uAct (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) f = euler 0 f := by
  simp [uAct, Algebra.TensorProduct.lift_tmul, symAct_ι, eulerEnd]

/-- `U` is generated by the points `s ⊗ 1` and `1 ⊗ e`. -/
lemma ug_induction (S : Subalgebra ℚ UG) (hs : ∀ s : ℚˣ, MonoidAlgebra.single s 1 ⊗ₜ 1 ∈ S)
    (he : (1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1 ∈ S) (x : UG) : x ∈ S := by
  induction x using TensorProduct.induction_on with
  | zero => exact S.zero_mem
  | add x y hx hy => exact S.add_mem hx hy
  | tmul u v =>
    rw [show u ⊗ₜ[ℚ] v = (u ⊗ₜ 1) * (1 ⊗ₜ v) by simp [Algebra.TensorProduct.tmul_mul_tmul]]
    refine S.mul_mem ?_ ?_
    · induction u using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy => rw [TensorProduct.add_tmul]; exact S.add_mem hx hy
      | single s c =>
        rw [show MonoidAlgebra.single s c = c • MonoidAlgebra.single s (1 : ℚ) by simp,
          ← TensorProduct.smul_tmul']
        exact S.smul_mem (hs s) c
    · induction v using SymmetricAlgebra.induction with
      | algebraMap r =>
        rw [← Algebra.TensorProduct.algebraMap_apply']
        exact S.algebraMap_mem r
      | ι c =>
        rw [show SymmetricAlgebra.ι ℚ ℚ c = c • SymmetricAlgebra.ι ℚ ℚ 1 by
          rw [← map_smul, smul_eq_mul, mul_one], TensorProduct.tmul_smul]
        exact S.smul_mem he c
      | mul a b ha hb =>
        rw [show (1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] (a * b) = (1 ⊗ₜ a) * (1 ⊗ₜ b) by
          simp [Algebra.TensorProduct.tmul_mul_tmul]]
        exact S.mul_mem ha hb
      | add a b ha hb => rw [TensorProduct.tmul_add]; exact S.add_mem ha hb

lemma comul_gen_s (s : ℚˣ) : Coalgebra.comul (R := ℚ)
    (MonoidAlgebra.single s (1 : ℚ) ⊗ₜ[ℚ] (1 : SymmetricAlgebra ℚ ℚ)) =
      (MonoidAlgebra.single s 1 ⊗ₜ 1) ⊗ₜ (MonoidAlgebra.single s 1 ⊗ₜ 1) := by
  simp [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul]

lemma comul_gen_e : Coalgebra.comul (R := ℚ)
    ((1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1) =
      (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) ⊗ₜ (1 ⊗ₜ 1) +
        (1 ⊗ₜ 1) ⊗ₜ (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) := by
  simp [Algebra.TensorProduct.one_def, AlgebraTensorModule.tensorTensorTensorComm_tmul,
    SymmetricAlgebra.comul_ι, TensorProduct.tmul_add]

lemma counit_gen_s (s : ℚˣ) : Coalgebra.counit (R := ℚ)
    (MonoidAlgebra.single s (1 : ℚ) ⊗ₜ[ℚ] (1 : SymmetricAlgebra ℚ ℚ)) = 1 := by
  simp

lemma counit_gen_e : Coalgebra.counit (R := ℚ)
    ((1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ[ℚ] SymmetricAlgebra.ι ℚ ℚ 1) = 0 := by
  simp [SymmetricAlgebra.counit_ι]

lemma uAct_one_tmul (f : R2) : uAct ((1 : MonoidAlgebra ℚ ℚˣ) ⊗ₜ 1) f = f := by
  rw [← Algebra.TensorProduct.one_def, map_one, Module.End.one_apply]

section Law

variable {V M : Type*} [Ring V] [Bialgebra ℚ V] [AddCommGroup M] [Module ℚ M]
  (act : V →ₐ[ℚ] Module.End ℚ M) (β : M →ₗ[ℚ] M →ₗ[ℚ] M)

/-- `act ⊗ act : V ⊗ V → End(M ⊗ M)`. -/
def act2 : V ⊗[ℚ] V →ₐ[ℚ] Module.End ℚ (M ⊗[ℚ] M) :=
  (Module.endTensorEndAlgHom (R := ℚ) (S := ℚ) (A := ℚ)).comp
    (Algebra.TensorProduct.map act act)

lemma lift_compl₁₂_eq (w : V ⊗[ℚ] V) (a b : M) :
    lift (β.compl₁₂ (act.toLinearMap.flip a) (act.toLinearMap.flip b)) w =
      lift β (act2 act w (a ⊗ₜ b)) := by
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul u v => simp [act2, Module.endTensorEndAlgHom_apply]
  | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]

/-- The elements `x` with `x.β(a, b) = β(x₍₁₎.a, x₍₂₎.b)`. -/
def lawSub : Subalgebra ℚ V where
  carrier := {x | act x ∘ₗ lift β = lift β ∘ₗ act2 act (Bialgebra.comulAlgHom ℚ V x)}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, map_mul, Module.End.mul_eq_comp, Module.End.mul_eq_comp,
      LinearMap.comp_assoc, hy, ← LinearMap.comp_assoc, hx, LinearMap.comp_assoc]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, map_add, map_add, LinearMap.add_comp, LinearMap.comp_add, hx, hy]
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq, AlgHom.commutes, Module.algebraMap_end_eq_smul_id,
      LinearMap.smul_comp, LinearMap.comp_smul, LinearMap.id_comp, LinearMap.comp_id]

lemma mem_lawSub_iff (x : V) : x ∈ lawSub act β ↔ ∀ a b, act x (β a b) =
    lift (β.compl₁₂ (act.toLinearMap.flip a) (act.toLinearMap.flip b)) (Coalgebra.comul x) := by
  simp only [lift_compl₁₂_eq]
  constructor
  · intro h a b
    simpa using LinearMap.congr_fun h (a ⊗ₜ b)
  · intro h
    exact TensorProduct.ext' fun a b => by simpa using h a b

/-- The elements `x` with `x.m = ε(x) m`. -/
def fixSub (m : M) : Subalgebra ℚ V where
  carrier := {x | act x m = Bialgebra.counitAlgHom ℚ V x • m}
  mul_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_mul, map_mul, Module.End.mul_apply, hy, map_smul, hx, smul_smul, mul_comm]
  add_mem' {x y} hx hy := by
    simp only [Set.mem_ofPred_eq] at *
    rw [map_add, map_add, LinearMap.add_apply, hx, hy, add_smul]
  algebraMap_mem' c := by
    simp [Module.algebraMap_end_eq_smul_id]

lemma mem_fixSub_iff (m : M) (x : V) :
    x ∈ fixSub act m ↔ act x m = Coalgebra.counit (R := ℚ) x • m := Iff.rfl

end Law

/-- `t ∈ ℚˣ` on `ℚ_{-1}[x, y]`: `x ↦ t x`, `y ↦ y` (so `X = x² ↦ t² X`). -/
def qpEndFun (t : ℚ) (a : QP) : QP :=
  ⟨scale (t ^ 2) a.re, C t * scale (t ^ 2) a.imI, scale (t ^ 2) a.imJ, C t * scale (t ^ 2) a.imK⟩

/-- `t ∈ ℚˣ` on `ℚ_{-1}[x, y]`, as an endomorphism. -/
def qpEnd (t : ℚ) : Module.End ℚ QP where
  toFun := qpEndFun t
  map_add' a b := by refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEndFun] <;> ring
  map_smul' c a := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEndFun, smul_eq_C_mul] <;> ring

lemma qpEnd_apply (t : ℚ) (a : QP) : qpEnd t a = qpEndFun t a := rfl

lemma qpEnd_mul (t : ℚ) (a b : QP) : qpEnd t (a * b) = qpEnd t a * qpEnd t b := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun, C_pow] <;> ring

lemma qpEnd_one (t : ℚ) : qpEnd t 1 = 1 := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun]

/-- `t ↦ (x ↦ t x, y ↦ y)`. -/
def qpHom : ℚˣ →* Module.End ℚ QP where
  toFun t := qpEnd t
  map_one' := LinearMap.ext fun a => by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun, scale_one]
  map_mul' s t := LinearMap.ext fun a => by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpEnd_apply, qpEndFun, scale_scale, C_mul, mul_pow] <;> ring

lemma qpHom_apply (t : ℚˣ) : qpHom t = qpEnd t := rfl

lemma qpAct_single (t : ℚˣ) (c : ℚ) (a : QP) :
    MonoidAlgebra.lift ℚ (Module.End ℚ QP) ℚˣ qpHom (MonoidAlgebra.single t c) a =
      c • qpEnd t a := by
  simp [MonoidAlgebra.lift_single, qpHom_apply]

/-- The quantum Frobenius `fr : ℚ[ℚˣ] → U`, `t ↦ t² ⊗ 1` (the isogeny `t ↦ t^ℓ`, `ℓ = 2`). -/
def frG : MonoidAlgebra ℚ ℚˣ →ₐ[ℚ] UG :=
  (Algebra.TensorProduct.includeLeft (R := ℚ) (S := ℚ)).comp
    (MonoidAlgebra.mapDomainAlgHom ℚ ℚ (powMonoidHom 2 : ℚˣ →* ℚˣ))

lemma frG_single (t : ℚˣ) (c : ℚ) :
    frG (MonoidAlgebra.single t c) = c • (MonoidAlgebra.single (t ^ 2) 1 ⊗ₜ 1) := by
  simp [frG, MonoidAlgebra.mapDomainAlgHom_apply, TensorProduct.smul_tmul']

/-- `K = -1 ∈ ℚˣ`, acting on `ℚ_{-1}[x, y]` by `q^{wt} = (-1)^{wt}`. -/
abbrev Kq : MonoidAlgebra ℚ ℚˣ := MonoidAlgebra.single (-1 : ℚˣ) 1

/-- The coaction `O_q → H ⊗ O_q`, `z ↦ K ⊗ z`, on `O_q = ℚ[z]`. -/
def coactQ : Polynomial ℚ →ₐ[ℚ] MonoidAlgebra ℚ ℚˣ ⊗[ℚ] Polynomial ℚ :=
  Polynomial.aeval (Kq ⊗ₜ Polynomial.X)

lemma coactQ_X_pow (n : ℕ) : coactQ (Polynomial.X ^ n) =
    MonoidAlgebra.single ((-1 : ℚˣ) ^ n) 1 ⊗ₜ (Polynomial.X ^ n) := by
  rw [map_pow, coactQ, Polynomial.aeval_X, Algebra.TensorProduct.tmul_pow, MonoidAlgebra.single_pow,
    one_pow]

lemma polyLin_ext {M : Type*} [AddCommGroup M] [Module ℚ M] {f g : Polynomial ℚ →ₗ[ℚ] M}
    (h : ∀ n : ℕ, f (Polynomial.X ^ n) = g (Polynomial.X ^ n)) : f = g :=
  Polynomial.lhom_ext' fun n => LinearMap.ext_ring (by
    simpa [← Polynomial.C_mul_X_pow_eq_monomial] using h n)

/-- `y = j ∈ ℚ_{-1}[x, y]`. -/
def jq : QP := ⟨0, 0, 1, 0⟩

/-- `t ↦ (x ↦ t x, y ↦ y)` as algebra maps. -/
def qpAlgHom (t : ℚ) : QP →ₐ[ℚ] QP :=
  AlgHom.ofLinearMap (qpEnd t) (qpEnd_one t) (qpEnd_mul t)

lemma qpEnd_jq (t : ℚ) : qpEnd t jq = jq := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;> simp [qpEnd_apply, qpEndFun, jq]

lemma jq_mul (a : QP) : jq * a = qpHom (-1) a * jq := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [qpHom_apply, qpEnd_apply, qpEndFun, jq, scale_one]

lemma jq_pow_mul (n : ℕ) (a : QP) : jq ^ n * a = qpHom ((-1) ^ n) a * jq ^ n := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc, jq_mul, ← mul_assoc, ih, mul_assoc, pow_succ, map_mul,
      Module.End.mul_apply]

/-- `μ_q : ℚ[z] → ℚ_{-1}[x, y]`, `z ↦ y`. -/
def muQP : Polynomial ℚ →ₐ[ℚ] QP := Polynomial.aeval jq

lemma muQP_C (c : ℚ) : muQP (Polynomial.C c) = algebraMap ℚ QP c := Polynomial.aeval_C _ _

lemma qpAlgHom_muQP (t : ℚ) (x : Polynomial ℚ) : qpAlgHom t (muQP x) = muQP x := by
  rw [← AlgHom.comp_apply]
  congr 1
  refine Polynomial.algHom_ext ?_
  simp [muQP, qpAlgHom, qpEnd_jq]

/-- `O(G) → O_q(G)`, `w ↦ z^ℓ = z²` (on `ℚ[w] ⊂ ℚ[z]`). -/
def inclQ : Polynomial ℚ →ₐ[ℚ] Polynomial ℚ := Polynomial.aeval (Polynomial.X ^ 2)

/-- `μ^* : ℚ[w] → ℚ[X, Y]`, `w ↦ Y = y²`. -/
def classicalQ : Polynomial ℚ →ₐ[ℚ] R2 := Polynomial.aeval (X 1)

/-- The dressing tensor `dr(h) = ℓ² w ∂_w h ⊗ e` (`ã(e*) = ℓ² w∂_w` on `O(G_m)`). -/
def drQ : Polynomial ℚ →ₗ[ℚ] Polynomial ℚ ⊗[ℚ] UG :=
  (TensorProduct.mk ℚ (Polynomial ℚ) UG).flip (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1) ∘ₗ
    LinearMap.mulLeft ℚ (4 * Polynomial.X) ∘ₗ Polynomial.derivative

lemma euler_zero_classicalQ (h : Polynomial ℚ) : euler 0 (classicalQ h) = 0 := by
  simp [euler_apply, classicalQ, Derivation.map_aeval, pderiv_X]

lemma euler_one_classicalQ (h : Polynomial ℚ) :
    euler 1 (classicalQ h) = X 1 * classicalQ (Polynomial.derivative h) := by
  simp [euler_apply, classicalQ, Derivation.map_aeval, pderiv_X]

lemma scale_classicalQ (s : ℚ) (h : Polynomial ℚ) : scale s (classicalQ h) = classicalQ h := by
  rw [← AlgHom.comp_apply]
  congr 1
  exact Polynomial.algHom_ext (by simp [classicalQ])

lemma classicalQ_mem_fixSub (h : Polynomial ℚ) (x : UG) : x ∈ fixSub uAct (classicalQ h) := by
  refine ug_induction _ (fun s => ?_) ?_ x <;> rw [mem_fixSub_iff]
  · simp [uAct_single, scale_classicalQ]
  · simp [uAct_ι, euler_zero_classicalQ]

section GroupKernel

variable {k G G' : Type*} [CommRing k] [Group G] [Group G'] (f : G →* G')

/-- `k[ker f] ⊆ k[G]`, the image of `k[ker f] → k[G]`. -/
abbrev groupKernelAlg : Subalgebra k (MonoidAlgebra k G) :=
  (mapDomainAlgHom k k f.ker.subtype).range

lemma mapDomainAlgHom_ker_subtype (x : MonoidAlgebra k f.ker) :
    mapDomainAlgHom k k f (mapDomainAlgHom k k f.ker.subtype x) =
      algebraMap k (MonoidAlgebra k G') (counit (R := k) x) := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add]
  | single n c =>
    simp [mapDomainAlgHom_apply, counit_single, MonoidAlgebra.coe_algebraMap,
      (MonoidHom.mem_ker.1 n.2)]

lemma counit_mapDomainAlgHom_ker_subtype (x : MonoidAlgebra k f.ker) :
    counit (R := k) (mapDomainAlgHom k k f.ker.subtype x) = counit (R := k) x := by
  induction x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]
  | single n c => simp [mapDomainAlgHom_apply, counit_single]

end GroupKernel

/-- The log-canonical Poisson algebra `ℚ[X, Y]`, `{Y, X} = 4XY`: the semiclassical limit of the
quantum plane `xy = q yx` over its centre `ℚ[x², y²]` at `q = -1`. -/
def logCanonical : PoissonAlgebra ℚ R2 where
  bracket := LinearMap.mk₂ ℚ logFun
    (fun f f' g => by unfold logFun; rw [euler_add, euler_add]; ring)
    (fun c f g => by unfold logFun; rw [euler_smul, euler_smul, smul_mul_assoc, smul_mul_assoc,
      ← smul_sub, mul_smul_comm])
    (fun f g g' => by unfold logFun; rw [euler_add, euler_add]; ring)
    (fun c f g => by unfold logFun; rw [euler_smul, euler_smul, mul_smul_comm, mul_smul_comm,
      ← smul_sub, mul_smul_comm])
  bracket_self f := by rw [LinearMap.mk₂_apply]; unfold logFun; ring
  leibniz f g h := by
    simp only [LinearMap.mk₂_apply]
    unfold logFun
    rw [euler_mul, euler_mul]
    ring
  jacobi f g h := by
    simp only [LinearMap.mk₂_apply]
    unfold logFun
    simp only [euler_mul, euler_sub, euler_comm]
    ring

lemma logCanonical_bracket (f g : R2) :
    logCanonical.bracket f g = 4 * (euler 1 f * euler 0 g - euler 0 f * euler 1 g) := rfl

/-- `D_z` on the quantum plane: `{z, ·}` on the centre, `D_z x = 2 Y∂ᵧz · x`,
`D_z y = -2 X∂ₓz · y`; on monomials `D_z a = ω(deg z, deg a) z a`, `ω(m, n) = m₂n₁ - m₁n₂`. -/
def qpDerivFun (z : R2) (a : QP) : QP :=
  ⟨logCanonical.bracket z a.re,
    logCanonical.bracket z a.imI + 2 * euler 1 z * a.imI,
    logCanonical.bracket z a.imJ - 2 * euler 0 z * a.imJ,
    logCanonical.bracket z a.imK + 2 * (euler 1 z - euler 0 z) * a.imK⟩

/-- `D : ℚ[X, Y] → Der(ℚ_{-1}[x, y])`. -/
def qpDeriv : R2 →ₗ[ℚ] QP →ₗ[ℚ] QP :=
  LinearMap.mk₂ ℚ qpDerivFun
    (fun z z' a => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket] <;> ring)
    (fun c z a => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket, smul_eq_C_mul] <;> ring)
    (fun z a b => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket] <;> ring)
    (fun c z a => by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDerivFun, logCanonical_bracket, smul_eq_C_mul] <;> ring)

lemma qpDeriv_apply (z : R2) (a : QP) : qpDeriv z a = qpDerivFun z a := rfl

/-- The quantum plane at `q = -1` as a Poisson order over its centre `ℚ[x², y²]`. -/
def qpOrder : PoissonOrder logCanonical QP where
  toAlgHom := (Algebra.ofId R2 QP).restrictScalars ℚ
  injective z z' h := by
    have := congrArg QuaternionAlgebra.re h
    simpa using this
  commute z a := Algebra.commutes z a
  finite := by
    classical
    let e : Fin 4 → QP := ![⟨1, 0, 0, 0⟩, ⟨0, 1, 0, 0⟩, ⟨0, 0, 1, 0⟩, ⟨0, 0, 0, 1⟩]
    refine ⟨Finset.univ.image e, fun a =>
      ⟨fun x => x.re * a.re + x.imI * a.imI + x.imJ * a.imJ + x.imK * a.imK, ?_⟩⟩
    rw [Finset.sum_image]
    · ext <;> simp [e, Fin.sum_univ_four, Algebra.ofId_apply, QuaternionAlgebra.coe_algebraMap]
    · intro i _ j _ h
      fin_cases i <;> fin_cases j <;> simp_all [e, QuaternionAlgebra.ext_iff]
  derivation := qpDeriv
  derivation_mul z a b := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpDeriv_apply, qpDerivFun, logCanonical_bracket, euler_mul, mul_add, add_mul,
        mul_sub, sub_mul] <;> ring
  derivation_toAlgHom f g := by
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpDeriv_apply, qpDerivFun, Algebra.ofId_apply,
        QuaternionAlgebra.coe_algebraMap]

lemma scale_bracket (s : ℚ) (f g : R2) :
    scale s (logCanonical.bracket f g) = logCanonical.bracket (scale s f) (scale s g) := by
  simp [logCanonical_bracket, scale_euler, map_ofNat]

/-- `ℚ[X, Y]` as a `U`-module algebra. -/
def zModuleAlgebra : Bialgebra.ModuleAlgebra ℚ UG R2 where
  act := uAct
  act_mul h a b := by
    have hh : h ∈ lawSub uAct (LinearMap.mul ℚ R2) := by
      refine ug_induction _ (fun s => ?_) ?_ h <;> rw [mem_lawSub_iff] <;> intro a b
      · rw [comul_gen_s]; simp [uAct_single]
      · rw [comul_gen_e]; simp [uAct_ι, uAct_one_tmul, euler_mul]
    have e := (mem_lawSub_iff _ _ h).1 hh a b
    rw [LinearMap.mul_apply'] at e
    rw [e]
    induction (Coalgebra.comul (R := ℚ) h) using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  act_one h := by
    have hh : h ∈ fixSub uAct (1 : R2) := by
      refine ug_induction _ (fun s => ?_) ?_ h <;> rw [mem_fixSub_iff]
      · simp [uAct_single]
      · simp [uAct_ι]
    exact hh

/-- `A_q = ℚ_{-1}[x, y]` in `Rep_q(G_m)`: a `ℚ[ℚˣ]`-module algebra. -/
def qpModuleAlgebra : Bialgebra.ModuleAlgebra ℚ (MonoidAlgebra ℚ ℚˣ) QP where
  act := MonoidAlgebra.lift ℚ (Module.End ℚ QP) ℚˣ qpHom
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, TensorProduct.add_tmul]
    | single u c =>
      rw [MonoidAlgebra.comul_single, CommSemiring.comul_apply]
      simp only [tensorTensorTensorComm_tmul, TensorProduct.map_tmul, TensorProduct.lift.tmul,
        lsingle_apply, AlgHom.toLinearMap_apply, LinearMap.mul'_apply, qpAct_single, one_smul,
        qpEnd_mul]
      rw [mul_smul_comm]
  act_one h := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, add_smul]
    | single u c => simp [qpHom_apply, qpEnd_one]

lemma bracket_mem_lawSub (x : UG) : x ∈ lawSub uAct logCanonical.bracket := by
  refine ug_induction _ (fun s => ?_) ?_ x <;> rw [mem_lawSub_iff] <;> intro a b
  · rw [comul_gen_s]; simp [uAct_single, scale_bracket]
  · rw [comul_gen_e]
    simp [uAct_ι, uAct_one_tmul, logCanonical_bracket, euler_mul, euler_comm]
    ring

/-- `O_q = ℚ[z]` as an `H`-comodule algebra, `z ↦ K ⊗ z`. -/
def comoduleQ : Bialgebra.ComoduleAlgebra ℚ (MonoidAlgebra ℚ ℚˣ) (Polynomial ℚ) where
  coact := coactQ
  coassoc := polyLin_ext fun n => by
    simp [coactQ_X_pow]
  counit_coact := polyLin_ext fun n => by
    simp [coactQ_X_pow]

/-- `ℚ[ℚˣ]` acting on `B` through its counit (the trivial action). -/
def counitModuleAlgebraG (B : Type) [CommRing B] [Algebra ℚ B] :
    Bialgebra.ModuleAlgebra ℚ (MonoidAlgebra ℚ ℚˣ) B where
  act := (Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ _)
  act_mul h a b := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂, TensorProduct.add_tmul]
    | single x c =>
      simp [MonoidAlgebra.comul_single, Algebra.smul_def]
      ring
  act_one h := by simp [Algebra.smul_def]

/-- The setup `(H, O_q) = (ℚ[ℚˣ], ℚ[z])`: coaction `z ↦ K ⊗ z`, trivial action. -/
def qpSetup : HopfAlgebra.MomentMapSetup ℚ (MonoidAlgebra ℚ ℚˣ) (Polynomial ℚ) :=
  ⟨comoduleQ, counitModuleAlgebraG (Polynomial ℚ)⟩

/-- `z ↦ y` is a quantum moment map: `y a = (K.a) y`. -/
def qpQuantumMomentMap :
    HopfAlgebra.QuantumMomentMap qpSetup.coaction qpSetup.action
      qpModuleAlgebra.act.toLinearMap where
  toAlgHom := muQP
  map_smul h x := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp [HopfAlgebra.MomentMapSetup.action, qpSetup, counitModuleAlgebraG]
    | add g₁ g₂ h₁ h₂ => simp only [map_add, LinearMap.add_apply, h₁, h₂]
    | single t c =>
      have e := qpAlgHom_muQP (t : ℚ) x
      simp only [qpAlgHom, AlgHom.ofLinearMap_apply] at e
      simp [HopfAlgebra.MomentMapSetup.action, qpSetup, counitModuleAlgebraG, qpModuleAlgebra,
        qpHom_apply, e, muQP_C, Algebra.smul_def]
  mul_eq x a := by
    induction x using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, add_mul, hp, hq]
    | monomial n c =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul']
      simp only [map_smul, smul_mul_assoc]
      congr 1
      simp [HopfAlgebra.MomentMapSetup.coaction, qpSetup, comoduleQ, coactQ_X_pow, muQP,
        qpModuleAlgebra, jq_pow_mul]

lemma muQP_inclQ (h : Polynomial ℚ) :
    muQP (inclQ h) = qpOrder.toAlgHom (classicalQ h) := by
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply]
  congr 1
  refine Polynomial.algHom_ext ?_
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp [inclQ, classicalQ, muQP, jq, pow_two, qpOrder, Algebra.ofId_apply,
      QuaternionAlgebra.coe_algebraMap]

/-- `U` acting on `O(G) = ℚ[w]` by conjugation (trivially, `G_m` being commutative). -/
def counitModuleAlgebraU (B : Type) [CommRing B] [Algebra ℚ B] :
    Bialgebra.ModuleAlgebra ℚ UG B where
  act := (Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ UG)
  act_mul h a b := by
    have hh : h ∈ lawSub ((Algebra.ofId ℚ (Module.End ℚ B)).comp (Bialgebra.counitAlgHom ℚ UG))
        (LinearMap.mul ℚ B) := by
      refine ug_induction _ (fun s => ?_) ?_ h <;> rw [mem_lawSub_iff] <;> intro a b
      · rw [comul_gen_s]; simp [Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id]
      · rw [comul_gen_e]
        simp [Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id, SymmetricAlgebra.counit_ι]
    have e := (mem_lawSub_iff _ _ h).1 hh a b
    rw [LinearMap.mul_apply'] at e
    rw [e]
    induction (Coalgebra.comul (R := ℚ) h) using TensorProduct.induction_on with
    | zero => simp
    | tmul u v => simp
    | add x y hx hy => simp only [map_add, hx, hy, TensorProduct.add_tmul]
  act_one h := by simp [Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id]

lemma bracket_C_mul (z f : R2) (c : ℚ) :
    logCanonical.bracket z (C c * f) = C c * logCanonical.bracket z f := by
  simp [logCanonical_bracket]; ring

lemma qpDeriv_mul (z : R2) (a b : QP) : qpDeriv z (a * b) = qpDeriv z a * b + a * qpDeriv z b :=
  qpOrder.derivation_mul z a b

lemma qpDeriv_muQP {z : R2} (hz : euler 0 z = 0) (h : Polynomial ℚ) : qpDeriv z (muQP h) = 0 := by
  induction h using Polynomial.induction_on with
  | C a =>
    rw [muQP_C, IsScalarTower.algebraMap_apply ℚ R2 QP, QuaternionAlgebra.coe_algebraMap,
      MvPolynomial.algebraMap_eq]
    refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
      simp [qpDeriv_apply, qpDerivFun, logCanonical_bracket]
  | add p q hp hq => rw [map_add, map_add, hp, hq, add_zero]
  | monomial n a h =>
    rw [pow_succ, ← mul_assoc, map_mul, qpDeriv_mul, h, zero_mul, zero_add]
    have hj : qpDeriv z (muQP Polynomial.X) = 0 := by
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpDeriv_apply, qpDerivFun, muQP, jq, logCanonical_bracket, hz]
    rw [hj, mul_zero]

lemma qpModuleAlgebra_act_single (t : ℚˣ) (c : ℚ) (a : QP) :
    qpModuleAlgebra.act (MonoidAlgebra.single t c) a = c • qpEnd t a :=
  qpAct_single t c a

lemma qpDeriv_qpEnd {z : R2} {t : ℚ} (hs : scale (t ^ 2) z = z) (a : QP) :
    qpDeriv z (qpEnd t a) = qpEnd t (qpDeriv z a) := by
  refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
    simp only [qpDeriv_apply, qpDerivFun, qpEnd_apply, qpEndFun, bracket_C_mul,
      scale_bracket, scale_euler, hs, map_add, map_sub, map_mul, map_ofNat] <;> ring

section GroupKernel

variable {k G G' : Type*} [CommRing k] [Group G] [Group G'] (f : G →* G')

/-- The Hopf kernel of `k[f] : k[G] → k[G']` for a surjective group hom `f`: the group algebra
`k[ker f] ⊆ k[G]`, the classical exact sequence `k[ker f] → k[G] → k[G']`. -/
def groupKernelSubalgebra (hf : Function.Surjective f) :
    HopfAlgebra.KernelSubalgebra (mapDomainAlgHom k k f) where
  toSubalgebra := groupKernelAlg f
  comul_mem h hh := by
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hh
    set φ := mapDomainAlgHom k k f.ker.subtype
    refine ⟨TensorProduct.map φ.rangeRestrict.toLinearMap φ.rangeRestrict.toLinearMap
      (comul (R := k) x), ?_⟩
    rw [← LinearMap.comp_apply, ← TensorProduct.map_comp]
    exact CoalgHomClass.map_comp_comul_apply (mapDomainBialgHom k f.ker.subtype) x
  fr_eq h hh := by
    obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hh
    rw [mapDomainAlgHom_ker_subtype, counit_mapDomainAlgHom_ker_subtype]
  ker_eq := by
    refine le_antisymm (Ideal.span_le.2 ?_) fun a ha => ?_
    · rintro h ⟨hh, hε⟩
      obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).1 hh
      rw [SetLike.mem_coe, RingHom.mem_ker, mapDomainAlgHom_ker_subtype,
        ← counit_mapDomainAlgHom_ker_subtype, hε, map_zero]
    set s := Function.surjInv hf
    have key : ∀ b : MonoidAlgebra k G, b - mapDomain s (mapDomainAlgHom k k f b) ∈
        Ideal.span {h | h ∈ groupKernelAlg f ∧ counit (R := k) h = 0} := by
      intro b
      induction b using MonoidAlgebra.induction_linear with
      | zero => simp
      | add x y hx hy =>
        rw [map_add, mapDomain_add, add_sub_add_comm]
        exact add_mem hx hy
      | single g c =>
        have hn : (s (f g))⁻¹ * g ∈ f.ker := by
          rw [MonoidHom.mem_ker, map_mul, map_inv, Function.surjInv_eq hf, inv_mul_cancel]
        have e : single g c - mapDomain s (mapDomainAlgHom k k f (single g c)) =
            single (s (f g)) (1 : k) * (single ((s (f g))⁻¹ * g) c - single 1 c) := by
          rw [mapDomainAlgHom_apply, mapDomain_single, mapDomain_single, mul_sub,
            single_mul_single, single_mul_single, mul_inv_cancel_left, mul_one, one_mul]
        rw [e]
        refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨⟨single ⟨_, hn⟩ c - single 1 c, ?_⟩, ?_⟩)
        · rw [map_sub]
          simp [mapDomainAlgHom_apply, mapDomain_single]
        · simp [counit_single]
    have h0 : mapDomain s (mapDomainAlgHom k k f a) = 0 := by
      rw [RingHom.mem_ker] at ha
      rw [ha, mapDomain_zero]
    simpa only [h0, sub_zero] using key a

end GroupKernel

end QPlane

open QPlane

/-- NON-DEGENERATE: `ℚ[K^{±2}] ⊆ ℚ[K^{±1}]`, the Hopf kernel of `fr : ℚ[ℤ] → ℚ[ℤ/2]`, `K ↦ σ`:
`u` is infinite-dimensional, `fr` is neither injective nor the counit 
Catalogue: qt-con-sheaves-of-reduced-algebras-over-the-moment-map-fiber-and-it. -/
def kernelZ2_prepWitness :
    HopfAlgebra.KernelSubalgebra (mapDomainAlgHom ℚ ℚ
      (AddMonoidHom.toMultiplicative (Int.castAddHom (ZMod 2)))) :=
  groupKernelSubalgebra _ (ZMod.intCast_surjective (n := 2))

/-- NON-DEGENERATE: the quantum plane `ℚ_{-1}[x, y]` over its centre `ℚ[x², y²]`, for `G = G_m`
(`x` of weight `1`, `y` of weight `0`) with the quantum Frobenius `t ↦ t²` and zero cobracket
(`Lie G_m` is one-dimensional): a Frobenius Poisson order with `A_q` noncommutative, `Z = ℚ[X, Y]`
log-canonical (`{Y, X} = 4XY ≠ 0`) and `G_m` acting non-trivially on `Z`.
Catalogue: qt-def-frobenius-poisson-order. -/
def frobOrder_prepWitness :
    FrobeniusPoissonOrder frG (0 : UG →ₗ[ℚ] UG ⊗[ℚ] UG) logCanonical qpModuleAlgebra where
  toPoissonOrder := qpOrder
  actZ := zModuleAlgebra
  act_bracket x a b := by
    rw [LinearMap.zero_apply, map_zero, add_zero]
    exact (mem_lawSub_iff _ _ x).1 (bracket_mem_lawSub x) a b
  toAlgHom_act h z := by
    induction h using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single t c =>
      change qpOrder.toAlgHom (uAct (frG _) z) = qpModuleAlgebra.act _ (qpOrder.toAlgHom z)
      rw [frG_single, map_smul, LinearMap.smul_apply, uAct_single, qpModuleAlgebra]
      simp only [qpAct_single]
      refine QuaternionAlgebra.ext ?_ ?_ ?_ ?_ <;>
        simp [qpOrder, qpEnd_apply, qpEndFun, Algebra.ofId_apply,
          QuaternionAlgebra.coe_algebraMap]

/-- NON-DEGENERATE: `z ↦ y` is a Frobenius quantum moment map on the quantum plane, along the
injective `incl : w ↦ z²`: `μ_q(z²) = y² = Y`, so `μ^*(w) = Y` is non-constant.
Catalogue: qt-def-frobenius-quantum-moment-map. -/
def qpMM_prepWitness : frobOrder_prepWitness.FrobeniusQuantumMomentMap qpSetup inclQ where
  toQuantumMomentMap := qpQuantumMomentMap
  classical := classicalQ
  toAlgHom_incl h := muQP_inclQ h

/-- NON-DEGENERATE: the Frobenius quantum moment map is weakly `G_m`-Hamiltonian, with non-zero
dressing tensor: `μ = Y` is a moment map, `{Y, a} = ℓ² Y · (X∂ₓ a)`.
Catalogue: qt-def-weakly-g-hamiltonian-frobenius-poisson-order. -/
def qpWeaklyHam_prepWitness : frobOrder_prepWitness.WeaklyHamiltonian qpSetup inclQ
    (counitModuleAlgebraU (Polynomial ℚ)) drQ where
  toFrobeniusQuantumMomentMap := qpMM_prepWitness
  classical_act x h := by
    change classicalQ _ = uAct x (classicalQ h)
    rw [(mem_fixSub_iff _ _ x).1 (classicalQ_mem_fixSub h x)]
    simp [counitModuleAlgebraU, Algebra.ofId_apply, Module.algebraMap_end_eq_smul_id]
  classical_bracket h a := by
    change logCanonical.bracket (classicalQ h) a = _
    simp only [drQ, LinearMap.coe_comp, Function.comp_apply, LinearMap.mulLeft_apply,
      TensorProduct.mk_apply, LinearMap.flip_apply, TensorProduct.lift.tmul,
      LinearMap.compl₁₂_apply, AlgHom.toLinearMap_apply]
    change _ = _ * uAct _ a
    rw [uAct_ι, logCanonical_bracket, euler_zero_classicalQ, euler_one_classicalQ]
    change _ = classicalQ _ * _
    simp [classicalQ, map_ofNat]
    ring

namespace QPlane

lemma invariant_euler {z : R2} (hz : z ∈ frobOrder_prepWitness.invariants) :
    euler 0 z = 0 := by
  have := (Submodule.mem_iInf _).1 hz (1 ⊗ₜ SymmetricAlgebra.ι ℚ ℚ 1)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, counit_gen_e, zero_smul,
    sub_zero] at this
  exact (uAct_ι z).symm.trans this

lemma invariant_scale {z : R2} (hz : z ∈ frobOrder_prepWitness.invariants) (s : ℚˣ) :
    scale s z = z := by
  have := (Submodule.mem_iInf _).1 hz (MonoidAlgebra.single s 1 ⊗ₜ 1)
  rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply, counit_gen_s, one_smul,
    sub_eq_zero] at this
  exact (uAct_single s z).symm.trans this

end QPlane

/-- NON-DEGENERATE: the weakly Hamiltonian quantum plane is `G_m`-Hamiltonian: for
`z ∈ Z^G = ℚ[Y]`, `D_z(y) = 0` and `D_z` commutes with the `G_m`-action.
Catalogue: qt-def-g-hamiltonian-frobenius-poisson-order. -/
def qpHamiltonian_prepWitness : frobOrder_prepWitness.Hamiltonian qpSetup inclQ
    (counitModuleAlgebraU (Polynomial ℚ)) drQ where
  toWeaklyHamiltonian := qpWeaklyHam_prepWitness
  derivation_toAlgHom z hz h := qpDeriv_muQP (invariant_euler hz) h
  derivation_act z hz x a := by
    change qpDeriv z (qpModuleAlgebra.act x a) = qpModuleAlgebra.act x (qpDeriv z a)
    induction x using MonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy => simp only [map_add, LinearMap.add_apply, hx, hy]
    | single t c =>
      have hs := invariant_scale hz (t ^ 2)
      rw [Units.val_pow_eq_pow_val] at hs
      rw [qpModuleAlgebra_act_single, qpModuleAlgebra_act_single, map_smul, qpDeriv_qpEnd hs]

/-- `PoissonOrder` agrees with the source's definition (Brown–Gordon; GJS Definition 3.13): a
Poisson order structure on `A` over the Poisson algebra `Z` exists iff there are a central
embedding `φ : Z ↪ A` making `A` a finitely generated `Z`-module and a map `D : Z → Der(A)` with
`D(z₁)(φ z₂) = φ {z₁, z₂}`.
Catalogue: qt-def-poisson-order. -/
theorem poissonOrder_agreement {k Z A : Type*} [CommRing k] [CommRing Z] [Algebra k Z] [Ring A]
    [Algebra k A] (P : PoissonAlgebra k Z) :
    Nonempty (PoissonOrder P A) ↔ ∃ φ : Z →ₐ[k] A, Function.Injective φ ∧
      (∀ z a, Commute (φ z) a) ∧
      (letI : Module Z A := Module.compHom A φ.toRingHom; Module.Finite Z A) ∧
      ∃ D : Z →ₗ[k] A →ₗ[k] A, (∀ z a b, D z (a * b) = D z a * b + a * D z b) ∧
        ∀ z₁ z₂, D z₁ (φ z₂) = φ (P.bracket z₁ z₂) := by
  have hfin : ∀ φ : Z →ₐ[k] A, (letI : Module Z A := Module.compHom A φ.toRingHom
      Module.Finite Z A) ↔ ∃ s : Finset A, ∀ a : A, ∃ c : A → Z, a = ∑ x ∈ s, φ (c x) * x := by
    intro φ
    letI : Module Z A := Module.compHom A φ.toRingHom
    rw [Module.finite_def]
    unfold Submodule.FG
    refine exists_congr fun s => ?_
    rw [Submodule.eq_top_iff']
    refine forall_congr' fun a => ?_
    rw [Submodule.mem_span_finset]
    constructor
    · rintro ⟨f, -, hf⟩
      exact ⟨f, hf.symm⟩
    · rintro ⟨c, hc⟩
      classical
      refine ⟨fun x => if x ∈ s then c x else 0, fun x hx => ?_, ?_⟩
      · by_contra h
        exact hx (if_neg h)
      · rw [hc]
        refine Finset.sum_congr rfl fun x hx => ?_
        show (if x ∈ s then c x else 0) • x = φ (c x) * x
        rw [if_pos hx]
        rfl
  constructor
  · rintro ⟨O⟩
    exact ⟨O.toAlgHom, O.injective, O.commute, (hfin _).2 O.finite, O.derivation,
      O.derivation_mul, O.derivation_toAlgHom⟩
  · rintro ⟨φ, h₁, h₂, h₃, D, h₄, h₅⟩
    exact ⟨⟨φ, h₁, h₂, (hfin φ).1 h₃, D, h₄, h₅⟩⟩

end PoissonOrderFrobeniusSanity

