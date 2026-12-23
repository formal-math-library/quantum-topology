import Canon.RepresentationTheory.Smooth.LGroup.Basic
import Canon.RepresentationTheory.Smooth.ParabolicLevi.BernsteinZelevinsky
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.RepresentationTheory.Coinvariants

open MeasureTheory Representation

noncomputable section

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The action `δ` of `G` on `X = P\G` (quotient topology), `δ(g)(Ph) = Phg⁻¹`, by homeomorphisms.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-the-g-space-x-p-g-with-its-quotient-action. -/
def rightCosetAction (P : Subgroup G) :
    G →* (Quotient (QuotientGroup.rightRel P) ≃ₜ Quotient (QuotientGroup.rightRel P)) :=
  have hr (a : G) (x y : G) (h : (QuotientGroup.rightRel P).r x y) :
      (QuotientGroup.rightRel P).r (x * a) (y * a) := by
    have h' : y * x⁻¹ ∈ P := QuotientGroup.rightRel_apply.1 h
    refine QuotientGroup.rightRel_apply.2 ?_
    rwa [mul_inv_rev, ← mul_assoc, mul_inv_cancel_right]
  { toFun := fun g =>
      { toFun := Quotient.map' (· * g⁻¹) (hr g⁻¹)
        invFun := Quotient.map' (· * g) (hr g)
        left_inv := fun x => Quotient.inductionOn' x fun h =>
          congrArg Quotient.mk'' (inv_mul_cancel_right h g)
        right_inv := fun x => Quotient.inductionOn' x fun h =>
          congrArg Quotient.mk'' (mul_inv_cancel_right h g)
        continuous_toFun := (continuous_mul_const _).quotient_map' _
        continuous_invFun := (continuous_mul_const _).quotient_map' _ }
    map_one' := Homeomorph.ext fun x => Quotient.inductionOn' x fun h =>
      congrArg Quotient.mk'' (by group)
    map_mul' := fun a b => Homeomorph.ext fun x => Quotient.inductionOn' x fun h =>
      congrArg Quotient.mk'' (by group) }

variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- The automorphism `h ↦ khk⁻¹` of a subgroup `H` normalised by `k`, as a topological group
isomorphism (the automorphism whose Haar modulus is `mod_H(k)`).
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def conjContinuousMulEquiv (H : Subgroup K) {k : K} (hk : k ∈ normalizer (H : Set K)) :
    H ≃ₜ* H where
  toFun h := ⟨k * h * k⁻¹, (mem_normalizer_iff.1 hk h).1 h.2⟩
  invFun h := ⟨k⁻¹ * h * k, (mem_normalizer_iff''.1 hk h).1 h.2⟩
  left_inv h := Subtype.ext (show k⁻¹ * (k * (h : K) * k⁻¹) * k = h by group)
  right_inv h := Subtype.ext (show k * (k⁻¹ * (h : K) * k) * k⁻¹ = h by group)
  map_mul' a b := Subtype.ext (show k * ((a : K) * b) * k⁻¹ = k * a * k⁻¹ * (k * b * k⁻¹) by group)
  continuous_toFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  continuous_invFun :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _

variable [MeasurableSpace K] [BorelSpace K]

/-- `mod_H^{1/2} ∘ φ : M →* ℂˣ`, `m ↦ mod_H(φ m)^{1/2}`, where `mod_H(k)` is the factor by which
`h ↦ khk⁻¹` scales a Haar measure of `H` (`mulEquivHaarChar`), for `φ(M)` normalising `H`.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def sqrtConjModulus (H : Subgroup K) [LocallyCompactSpace H] {M : Type*} [Group M] (φ : M →* K)
    (hφ : ∀ m, φ m ∈ normalizer (H : Set K)) : M →* ℂˣ where
  toFun m := Units.mk0 ((NNReal.sqrt (mulEquivHaarChar (H.conjContinuousMulEquiv (hφ m))) : ℝ) : ℂ)
    (Complex.ofReal_ne_zero.2 (NNReal.coe_ne_zero.2
      (NNReal.sqrt_pos.2 (mulEquivHaarChar_pos _)).ne'))
  map_one' := Units.ext <| by
    rw [Units.val_mk0, show H.conjContinuousMulEquiv (hφ 1) = ContinuousMulEquiv.refl H from
      ContinuousMulEquiv.ext fun h => Subtype.ext (by
        simp only [conjContinuousMulEquiv, map_one, one_mul, inv_one, mul_one, Subtype.coe_eta,
          ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          ContinuousMulEquiv.refl_apply])]
    simp only [mulEquivHaarChar_refl, NNReal.sqrt_one, NNReal.coe_one, Complex.ofReal_one,
      Units.val_one]
  map_mul' a b := Units.ext <| by
    rw [Units.val_mul, Units.val_mk0, Units.val_mk0, Units.val_mk0,
      show H.conjContinuousMulEquiv (hφ (a * b)) =
        (H.conjContinuousMulEquiv (hφ b)).trans (H.conjContinuousMulEquiv (hφ a)) from
      ContinuousMulEquiv.ext fun h => Subtype.ext (by
        simp only [conjContinuousMulEquiv, map_mul, mul_assoc, mul_inv_rev,
          ContinuousMulEquiv.coe_mk, MulEquiv.coe_mk, Equiv.coe_fn_mk,
          ContinuousMulEquiv.trans_apply]),
      mulEquivHaarChar_trans, NNReal.sqrt_mul, NNReal.coe_mul, Complex.ofReal_mul, mul_comm]

end Subgroup

namespace MonoidHom

variable {P M : Type*} [Group P] [Group M]

/-- The extension of a character `θ` of `U = ker π`, normalised by `M`, to `P = U ⋊ M`:
`θ(um) = θ(u)`, i.e. `p ↦ θ(p · π(p)⁻¹)` for the section `ι` of `π`.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def kerCharExtend (π : P →* M) (ι : M →* P) (hπ : ∀ m, π (ι m) = m) (θ : π.ker →* ℂˣ)
    (hθ : ∀ (m : M) (u : π.ker), θ (MulAut.conjNormal (ι m) u) = θ u) : P →* ℂˣ :=
  have hu (p : P) : p * (ι (π p))⁻¹ ∈ π.ker := by
    rw [mem_ker, map_mul, map_inv, hπ, mul_inv_cancel]
  { toFun := fun p => θ ⟨_, hu p⟩
    map_one' := (congrArg θ (Subtype.ext (by
      simp only [map_one, inv_one, mul_one, OneMemClass.coe_one]))).trans θ.map_one
    map_mul' := fun p q => by
      rw [← hθ (π p) ⟨_, hu q⟩, ← map_mul]
      exact congrArg θ (Subtype.ext (by
        simp only [map_mul, mul_inv_rev, Subgroup.coe_mul, MulAut.conjNormal_apply]; group)) }

end MonoidHom

namespace Representation

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G]
  [BorelSpace G] {L L' W : Type*} [AddCommGroup L] [Module ℂ L] [AddCommGroup L'] [Module ℂ L']
  [AddCommGroup W] [Module ℂ W] {P M N V : Subgroup G} (hMP : M ≤ P) (π : P →* M)
  (hπ : ∀ m, π (Subgroup.inclusion hMP m) = m) [LocallyCompactSpace π.ker] (θ : π.ker →* ℂˣ)
  (hθ : ∀ (m : M) (u : π.ker), θ (MulAut.conjNormal (Subgroup.inclusion hMP m) u) = θ u)
  (hNV : N ≤ Subgroup.normalizer (V : Set G)) [LocallyCompactSpace V] (ψ : V →* ℂˣ)
  (hψ : ∀ (n : N) (v : V),
    ψ ⟨n * v * (n : G)⁻¹, (Subgroup.mem_normalizer_iff.1 (hNV n.2) v).1 v.2⟩ = ψ v)

/-- `i_{U,θ}(ρ) = c-Ind_P^G(σ)`, `σ(um) = θ(u) mod_U^{1/2}(m) ρ(m)` (`U = ker π`), with `G`
acting by right translation on the smooth `f` with `f(pg) = σ(p) f(g)`, compact support mod `P`.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def normalizedCompactInduction (ρ : Representation ℂ M L) :=
  P.compactInducedRep (twist (ρ.comp π) (π.kerCharExtend (Subgroup.inclusion hMP) hπ θ hθ *
    (π.ker.sqrtConjModulus (Subgroup.inclusion hMP) fun _ => by
      rw [Subgroup.normalizer_eq_top]; exact Subgroup.mem_top _).comp π))

/-- `r_{V,ψ}(T)`: `E/E(V,ψ)`, `E(V,ψ)` spanned by the `T(v)ξ - ψ(v)ξ` (the coinvariants of
`v ↦ ψ(v)⁻¹T(v)`), with `n ∈ N` acting by `mod_V^{-1/2}(n) T(n)`.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def normalizedTwistedJacquet (T : Representation ℂ G W) :
    Representation ℂ N (Coinvariants (Representation.twist (T.comp V.subtype) ψ⁻¹)) :=
  twist (V := Coinvariants (twist (T.comp V.subtype) ψ⁻¹))
    (quotient (T.comp N.subtype) (Coinvariants.ker _) fun n => Submodule.span_le.2 <| by
      rintro _ ⟨⟨v, f⟩, rfl⟩
      have hv := (Subgroup.mem_normalizer_iff.1 (hNV n.2) v).1 v.2
      have key : T (n * v * (n : G)⁻¹) (T n f) = T n (T v f) := by
        rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel_right, map_mul, Module.End.mul_apply]
      refine Coinvariants.mem_ker_of_eq ⟨_, hv⟩ (T n f) _ ?_
      simp only [twist_apply, MonoidHom.comp_apply, Subgroup.coe_subtype, LinearMap.smul_apply,
        MonoidHom.inv_apply, hψ, key, map_sub, map_smul])
    (V.sqrtConjModulus N.subtype fun n => hNV n.2)⁻¹

/-- The composition functor `F = r_{V,ψ} ∘ i_{U,θ} : Alg M → Alg N` on objects.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def compositionFunctor (ρ : Representation ℂ M L) :=
  normalizedTwistedJacquet hNV ψ hψ (normalizedCompactInduction hMP π hπ θ hθ ρ)

/-- `F` on intertwining maps: `T : ρ → ρ'` gives `f ↦ T ∘ f` on `i_{U,θ}`, then the induced map
on the `(V,ψ)`-coinvariants.
See more: bernstein-zelevinsky-induced, 5.1.
Catalogue: nt-con-composition-functor-f-r-v-i-u. -/
def compositionFunctorMap {ρ : Representation ℂ M L} {ρ' : Representation ℂ M L'}
    (T : ρ.IntertwiningMap ρ') :
    (compositionFunctor hMP π hπ θ hθ hNV ψ hψ ρ).IntertwiningMap
      (compositionFunctor hMP π hπ θ hθ hNV ψ hψ ρ') :=
  let Φ : (normalizedCompactInduction hMP π hπ θ hθ ρ).IntertwiningMap
      (normalizedCompactInduction hMP π hπ θ hθ ρ') :=
    { toLinearMap := (LinearMap.compLeft T.toLinearMap G).restrict
        fun f ⟨hf, ⟨K, hK, hfK⟩, C, hC, hfC⟩ => ⟨fun p g => by
          simp only [LinearMap.compLeft_apply, Function.comp_apply, hf p g, twist_apply,
            LinearMap.smul_apply, map_smul, MonoidHom.comp_apply, IntertwiningMap.coe_toLinearMap,
            T.isIntertwining], ⟨K, hK, fun g k hk => by
          simp only [LinearMap.compLeft_apply, Function.comp_apply, hfK g k hk]⟩, C, hC,
          (Function.support_comp_subset (map_zero T) f).trans hfC⟩
      isIntertwining' := fun _ => rfl }
  let Ψ : (twist ((normalizedCompactInduction hMP π hπ θ hθ ρ).comp V.subtype) ψ⁻¹).IntertwiningMap
      (twist ((normalizedCompactInduction hMP π hπ θ hθ ρ').comp V.subtype) ψ⁻¹) :=
    { toLinearMap := Φ.toLinearMap
      isIntertwining' := fun v => LinearMap.ext fun f => Subtype.ext <| funext fun x => by
        simp only [normalizedCompactInduction, twist_apply, MonoidHom.inv_apply,
          Units.val_inv_eq_inv_val, MonoidHom.coe_comp, Subgroup.coe_subtype, Function.comp_apply,
          LinearMap.coe_comp, LinearMap.coe_smul, Pi.smul_apply, map_smul, SetLike.val_smul,
          LinearMap.coe_restrict_apply, LinearMap.compLeft_apply, IntertwiningMap.coe_toLinearMap,
          ne_eq, inv_eq_zero, Units.ne_zero, not_false_eq_true, smul_right_inj, Φ]
        rfl }
  { toLinearMap := Coinvariants.map _ _ Ψ
    isIntertwining' := fun n => Coinvariants.hom_ext <| LinearMap.ext fun f =>
      (map_smul (Coinvariants.map _ _ Ψ)
        _ (Coinvariants.mk _ (normalizedCompactInduction hMP π hπ θ hθ ρ n f))).trans rfl }

end Representation
