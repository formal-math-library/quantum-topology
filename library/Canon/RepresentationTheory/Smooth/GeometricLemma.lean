import Canon.RepresentationTheory.FiniteGroup.Constructions
import Canon.RepresentationTheory.Smooth.JacquetModule
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.MeasureTheory.Measure.Haar.Unique

open MeasureTheory MeasureTheory.Measure
open scoped Pointwise NNReal

noncomputable section

namespace Representation

variable {H : Type*} [Group H] {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `I_c^∞(σ|H, X)`: locally constant `f : X → U` with `f(h • x) = σ(h) f(x)` whose support lies
in `H • C` for a compact `C` (compact support modulo `H`).
See more: casselman-admissible-representations, §6.1, unnumbered.
Catalogue: nt-def-compactly-supported-locally-constant-sections-i-c-h-x. -/
def compactSections (σ : Representation ℂ H U) (X : Type*) [TopologicalSpace X]
    [MulAction H X] : Submodule ℂ (X → U) where
  carrier := {f | IsLocallyConstant f ∧ (∀ (h : H) (x : X), f (h • x) = σ h (f x)) ∧
    ∃ C : Set X, IsCompact C ∧ Function.support f ⊆ ⋃ h : H, h • C}
  zero_mem' := ⟨IsLocallyConstant.const 0, fun _ _ => by simp only [Pi.zero_apply, map_zero], ∅,
    isCompact_empty, by
      simp only [Function.support_zero, Set.smul_set_empty, Set.iUnion_empty, Std.le_refl]⟩
  add_mem' := by
    rintro f f' ⟨hf, hfσ, C, hC, hfC⟩ ⟨hf', hfσ', C', hC', hfC'⟩
    refine ⟨hf.add hf', fun h x => by simp only [Pi.add_apply, hfσ, hfσ', map_add],
      C ∪ C', hC.union hC', ?_⟩
    refine (Function.support_add _ _).trans (Set.union_subset (hfC.trans ?_) (hfC'.trans ?_)) <;>
      exact Set.iUnion_mono fun h => Set.smul_set_mono
        (by simp only [Set.subset_union_left, Set.subset_union_right])
  smul_mem' := by
    rintro c f ⟨hf, hfσ, C, hC, hfC⟩
    exact ⟨hf.comp (c • ·), fun h x => by simp only [Pi.smul_apply, hfσ, map_smul], C, hC,
      (Function.support_const_smul_subset c f).trans hfC⟩

end Representation

namespace DoubleCoset

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- The closure order on `P\G/Q`: `c ≤ d` when the double coset `C(c)` lies in the closure of
`C(d)`.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-def-bruhat-order-on-double-cosets. -/
def ClosureLE (P Q : Subgroup G) (c d : Quotient (P : Set G) Q) : Prop :=
  {g | mk P Q g = c} ⊆ closure {g | mk P Q g = d}

/-- `G_w`: the union of the double cosets `C(x)` with `w ≤ x` in the closure order.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-con-open-sets-g-w-and-g-r-attached-to-the-double-coset-closure-o. -/
def openAbove (P Q : Subgroup G) (w : Quotient (P : Set G) Q) : Set G :=
  {g | ClosureLE P Q w (mk P Q g)}

/-- `G_R = ⋃_{w ∈ R} G_w` for a set `R` of double cosets.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-con-open-sets-g-w-and-g-r-attached-to-the-double-coset-closure-o. -/
def openAboveUnion (P Q : Subgroup G) (R : Set (Quotient (P : Set G) Q)) : Set G :=
  ⋃ w ∈ R, openAbove P Q w

/-- `G_n = G_R` for `R = {w | d(w) ≥ n}`, for a dimension function `d` on `P\G/Q` (the source's
`d(w) = dim P\PwQ`).
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-def-dimension-function-d-w-and-the-sets-g-n. -/
def dimensionStratum (P Q : Subgroup G) (d : Quotient (P : Set G) Q → ℕ) (n : ℕ) : Set G :=
  openAboveUnion P Q {w | n ≤ d w}

/-- The double coset `C(w) = PwQ` as a subset of `G` stable under left multiplication by `P`.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-def-the-p-representation-j-w-attached-to-a-double-coset. -/
def toSubMulAction (P Q : Subgroup G) (w : Quotient (P : Set G) Q) : SubMulAction P G where
  carrier := {g | mk P Q g = w}
  smul_mem' p g hg := ((eq P Q (p • g) g).2 ⟨(p : G)⁻¹, P.inv_mem p.2, 1, Q.one_mem,
    by simp only [Subgroup.smul_def, smul_eq_mul, inv_mul_cancel_left, mul_one]⟩).trans hg

end DoubleCoset

namespace Subgroup

section Weyl
variable {G : Type*} [Group G] {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `W(σ)`, through its preimage in `N_G(M)`: the `n ∈ N_G(M)` with `nσ ≅ σ`, where
`(nσ)(m) = σ(n⁻¹mn)`; its image in `W = N_G(M)/M` is the source's `W(σ) ⊆ W(Θ,Θ)`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-def-regular-representation-trivial-weyl-stabilizer. -/
def weylStabilizer (M : Subgroup G) (σ : Representation ℂ M U) : Set G :=
  {n | ∃ hn : n ∈ normalizer (M : Set G), Nonempty (Representation.Equiv (σ.comp
    (((MulAut.conj n⁻¹ : G →* G).comp M.subtype).codRestrict M fun m => by
      simpa using (mem_normalizer_iff''.1 hn (m : G)).1 m.2)) σ)}

/-- `σ` is regular: `W(σ) = {1}`, i.e. every `n ∈ N_G(M)` with `nσ ≅ σ` lies in `M`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-def-regular-representation-trivial-weyl-stabilizer. -/
def IsWeylRegular (M : Subgroup G) (σ : Representation ℂ M U) : Prop :=
  ∀ n ∈ M.weylStabilizer σ, n ∈ M

end Weyl
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {U : Type*} [AddCommGroup U] [Module ℂ U]

/-- `I_R ⊆ i_P^G σ`: the induced functions supported in `G_R` (`I_w` is `R = {w}`).
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-con-filtration-of-i-p-g-by-subspaces-supported-on-the-open-sets. -/
def bruhatFiltration (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (Q : Subgroup G) (σ : Representation ℂ (P ⧸ N) U)
    (R : Set (DoubleCoset.Quotient (P : Set G) Q)) :
    Submodule ℂ (P.smoothInductionSpace (P.normalizedInducingRep N σ)) where
  carrier := {f | Function.support f.1 ⊆ DoubleCoset.openAboveUnion P Q R}
  zero_mem' := by
    simp only [Function.support_subset_iff, ne_eq, Set.mem_ofPred_eq, ZeroMemClass.coe_zero,
      Pi.zero_apply, not_true_eq_false, IsEmpty.forall_iff, implies_true]
  add_mem' hf hf' := (Function.support_add _ _).trans (Set.union_subset hf hf')
  smul_mem' c f hf := (Function.support_const_smul_subset c f.1).trans hf

/-- `ˣ⁻¹(σδ^{1/2})`: the representation `q ↦ σδ_P^{1/2}(xqx⁻¹)` of `x⁻¹Px`, i.e. the conjugate
representation `Representation.conjugate x⁻¹` of `σδ_P^{1/2}`.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-def-conjugate-twisted-representation. -/
def conjugateInducingRep (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (σ : Representation ℂ (P ⧸ N) U) (x : G) :
    Representation ℂ (P.map (MulAut.conj x⁻¹ : G →* G)) U :=
  Representation.conjugate x⁻¹ (P.normalizedInducingRep N σ)

/-- `J_w = I_c^∞(σδ_P^{1/2} | P, PwQ)`, with `Q` acting by right translation `(q·f)(y) = f(yq)`.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-def-the-p-representation-j-w-attached-to-a-double-coset. -/
def bruhatCellRep (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (Q : Subgroup G) (σ : Representation ℂ (P ⧸ N) U) (w : DoubleCoset.Quotient (P : Set G) Q) :
    Representation ℂ Q ((P.normalizedInducingRep N σ).compactSections
      (DoubleCoset.toSubMulAction P Q w)) where
  toFun q := (LinearMap.funLeft ℂ U fun y : DoubleCoset.toSubMulAction P Q w =>
      (⟨y.1 * q, ((DoubleCoset.eq P Q (y.1 * q) y.1).2 ⟨1, P.one_mem, q⁻¹, Q.inv_mem q.2,
        by rw [one_mul, mul_inv_cancel_right]⟩).trans y.2⟩ :
        DoubleCoset.toSubMulAction P Q w)).restrict fun f hf => by
    obtain ⟨hf, hfσ, C, hC, hfC⟩ := hf
    have hr : ∀ q' : Q, Continuous fun y : DoubleCoset.toSubMulAction P Q w =>
        (⟨y.1 * q', ((DoubleCoset.eq P Q (y.1 * q') y.1).2 ⟨1, P.one_mem, q'⁻¹, Q.inv_mem q'.2,
          by rw [one_mul, mul_inv_cancel_right]⟩).trans y.2⟩ : DoubleCoset.toSubMulAction P Q w) :=
      fun q' => (continuous_subtype_val.mul continuous_const).subtype_mk _
    refine ⟨hf.comp_continuous (hr q), fun p y => (congrArg f (Subtype.ext
      (mul_assoc (p : G) y.1 q))).trans (hfσ p _), _, hC.image (hr q⁻¹), fun y hy => ?_⟩
    obtain ⟨p, c, hc, hpc⟩ := Set.mem_iUnion.1 (hfC hy)
    refine Set.mem_iUnion.2 ⟨p, _, ⟨c, hc, rfl⟩, Subtype.ext ?_⟩
    have := congrArg Subtype.val hpc
    simp only [SubMulAction.val_smul, Subgroup.smul_def, smul_eq_mul] at this ⊢
    rw [← mul_assoc, this, Subgroup.coe_inv, mul_inv_cancel_right]
  map_one' := by ext f y; exact congrArg f.1 (Subtype.ext (mul_one _))
  map_mul' a b := by ext f y; exact congrArg f.1 (Subtype.ext (mul_assoc _ _ _).symm)

/-- `J_x = c-Ind_{x⁻¹Px ∩ Q}^Q ˣ⁻¹(σδ_P^{1/2})`, a representation of `Q`.
See more: casselman-admissible-representations, §6.3, unnumbered.
Catalogue: nt-def-the-p-representation-j-x-attached-to-a-group-element-x. -/
def bruhatCellInducedRep (P : Subgroup G) [LocallyCompactSpace P] (N : Subgroup P) [N.Normal]
    (Q : Subgroup G) (σ : Representation ℂ (P ⧸ N) U) (x : G) :=
  ((P.map (MulAut.conj x⁻¹ : G →* G)).subgroupOf Q).compactInducedRep
    ((P.conjugateInducingRep N σ x).comp
      ((Q.subtype.comp ((P.map (MulAut.conj x⁻¹ : G →* G)).subgroupOf Q).subtype).codRestrict
        _ fun h => h.2))

/-- `δ_α(x)`: the modulus of `Ad x : N_α ≃ₜ* N_β`, `n ↦ xnx⁻¹` (`xN_αx⁻¹ = N_β`),
`d(xnx⁻¹) = δ_α(x) dn`, i.e. `μ_β(xEx⁻¹) = δ_α(x) μ_α(E)` for fixed Haar measures `μ_α`, `μ_β`.
See more: casselman-admissible-representations, §6.4, unnumbered.
Catalogue: nt-not-the-modulus-factor-x-of-ad-x-on-n. -/
def conjModulus [MeasurableSpace G] [BorelSpace G] (Nα Nβ : Subgroup G) (x : G)
    (hx : Nα.map (MulAut.conj x : G →* G) = Nβ) (μα : Measure Nα) (μβ : Measure Nβ)
    [IsHaarMeasure μα] [IsHaarMeasure μβ] : ℝ≥0 :=
  haarScalarFactor (μβ.map ({
      toMulEquiv := (MulEquiv.subgroupMap (MulAut.conj x) Nα).trans (MulEquiv.subgroupCongr hx)
      continuous_toFun := continuous_induced_rng.2 <|
        (continuous_const.mul continuous_subtype_val).mul continuous_const
      continuous_invFun := continuous_induced_rng.2 <|
        (continuous_const.mul continuous_subtype_val).mul continuous_const } : Nα ≃ₜ* Nβ).symm) μα

end Subgroup
