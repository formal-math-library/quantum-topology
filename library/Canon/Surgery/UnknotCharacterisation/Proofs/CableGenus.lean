/-
A cable of genus at most the degree of its Alexander polynomial, of a knot with Alexander
polynomial one, has the unknot as companion.
-/
import Canon.Bridge.Proofs.Knot.ParallelPower
import Canon.Lemmas.GroupTheory.CableAmalgam
import Canon.Lemmas.Knot.Cable.AlexanderPolynomial
import Canon.Lemmas.Knot.Cable.Group
import Canon.Lemmas.Knot.Cable.Level
import Canon.Lemmas.Knot.GenusPolynomialBound
import Canon.Lemmas.Knot.SeifertGroupInjective

/-!
# The companion of a cable of least possible genus

Let `C` be the curve of type `(p, q)` in a zero-framed tube of a knot `K` with Alexander
polynomial one, and suppose that the genus of `C` is at most the degree of its Alexander
polynomial.  The group of `C` maps to `⟨x, c | x ^ p = c ^ q⟩` injectively on rational Alexander
modules, hence injectively on a Seifert surface of least genus.  A loop of the surface in the
outer shell that runs `k ≠ 0` times along the core is therefore trivial in the group of `C`, so
`λ ^ k = 1` in the group of `K`, and `K` is the unknot.

## Main results

* `Knot.isotopicB_unknot_of_cable_genus`
-/

noncomputable section

open Metric LaurentPolynomial FundamentalGroup
open scoped Manifold LaurentPolynomial unitInterval Real commutatorElement

namespace Alexander

/-- When the order of the Alexander module of `G` is a unit, an element of the commutator
subgroup of the group of a cable whose image in the torus knot group is in the second derived
subgroup has a non-zero power in the second derived subgroup. -/
theorem exists_zpow_mem_commutator_commutator_of_cableHom {G P : Type} [Group G] [Group P]
    {φ₁ : G →* Multiplicative ℤ} {μ m : G} {j : G →* P} {c : P} {p q : ℤ}
    {ψ : P →* PresentedGroup {FreeGroup.zpowRelator p q}}
    (hψj : ∀ g, ψ (j g) = PresentedGroup.of 0 ^ (φ₁ g).toAdd) (hψc : ψ c = PresentedGroup.of 1)
    (hP : IsCablePushout j c m q) (hφ₁ : Function.Surjective φ₁)
    (hμ : φ₁ μ = Multiplicative.ofAdd 1) (hker : φ₁.ker = commutator G)
    (hm : φ₁ m = Multiplicative.ofAdd p) (hm0 : crossClass φ₁ hφ₁ μ hμ m = 0)
    (hpq : IsCoprime p q) (hq : q ≠ 0) {Δ : ℤ[T;T⁻¹]}
    (hΔ : _root_.Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ₁ hφ₁) Δ) (hu : IsUnit Δ) :
    ∀ x ∈ commutator P,
      ψ x ∈ ⁅commutator (PresentedGroup {FreeGroup.zpowRelator p q}),
        commutator (PresentedGroup {FreeGroup.zpowRelator p q})⁆ →
      ∃ n : ℤ, n ≠ 0 ∧ x ^ n ∈ ⁅commutator P, commutator P⁆ := by
  intro x hx hx'
  have hφ := cableHom_surjective hψj hψc hμ hpq
  have hkerC := ker_cableHom hψj hψc hP hμ hker hm hpq
  obtain ⟨n, hn, hkill⟩ :=
    exists_intCast_smul_eq_zero_of_cableHom hψj hψc hP hφ₁ hμ hm hm0 hpq hq hΔ hu hφ
  refine ⟨n, hn, ?_⟩
  have h0 := hkill ⟨x, hkerC ▸ hx⟩ ((Module.mk_eq_zero_iff _ _ _).2 (by
    change ψ x ∈ ⁅(torusGroupHom p q).ker, (torusGroupHom p q).ker⁆
    rw [ker_torusGroupHom hpq]
    exact hx'))
  rw [← hkerC]
  exact (Module.zsmul_mk_eq_zero_iff _ hφ ⟨x, hkerC ▸ hx⟩ n).1 h0

end Alexander

namespace Knot

variable {K C : Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- **The companion of a cable of least possible genus is the unknot.**  Let `C` be the curve
of type `(p, q)` in a zero-framed tube of a knot `K` with Alexander polynomial one.  If the genus
of `C` is at most the exponent of some term of its Alexander polynomial, `K` is the unknot. -/
theorem isotopicB_unknot_of_cable_genus {T : Tube K} (hT : T.IsZeroFramed) {p q : ℕ}
    (hp : p ≠ 0) (hq : q ≠ 0) (hpq : p.Coprime q) (h : T.IsTorusCurve (p : ℤ) (q : ℤ) C)
    (hK : Alexander.IsNormalizedAlexanderPolynomial K.complement 1) {Δ : ℤ[T;T⁻¹]}
    (hC : Alexander.IsNormalizedAlexanderPolynomial C.complement Δ)
    {i₀ : ℤ} (hi₀ : (genus C : ℤ) ≤ i₀) (hne₀ : Δ.coeff i₀ ≠ 0) :
    K.IsotopicB unknot.toSphere := by
  have hne : Δ.coeff (genus C : ℤ) ≠ 0 := by
    rwa [← le_antisymm (le_genus_of_coeff_ne_zero C hC hne₀) hi₀]
  obtain ⟨φ, hφ, hker, hμ, hlc⟩ := hT.exists_monoidHom_meridianClass
  have hl : φ (T.parallelClass 0) = 1 := MonoidHom.mem_ker.1 (hker.symm ▸ hlc)
  obtain ⟨F₀, hF₀⟩ := exists_isSeifertSurface_sphere C
  obtain ⟨F, hF, hg⟩ := exists_isSeifertSurface_genus hF₀
  have hpq' : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.2 hpq
  have hp' : (p : ℤ) ≠ 0 := by exact_mod_cast hp
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq
  obtain ⟨c, hrel, hex, hext⟩ := h.exists_pushout (by omega)
  have hP : Alexander.IsCablePushout (FundamentalGroup.map h.outerPush (T.basePoint 0)) c
      (T.meridianClass 0 ^ (p : ℤ) * T.parallelClass 0 ^ (q : ℤ)) (q : ℤ) := ⟨hrel, hex, hext⟩
  set j := FundamentalGroup.map h.outerPush (T.basePoint 0)
  have hm : φ (T.meridianClass 0 ^ (p : ℤ) * T.parallelClass 0 ^ (q : ℤ)) =
      Multiplicative.ofAdd (p : ℤ) := by
    rw [map_mul, map_zpow, map_zpow, hμ, hl, one_zpow, mul_one, ← Int.ofAdd_mul, one_mul]
  have := finite_alexanderModule φ hφ
  have hm0 := Alexander.crossClass_zpow_mul_zpow_eq_zero φ hφ _ hμ hker
    (show Commute (T.meridianClass 0) (T.parallelClass 0) from
      T.torus_commute 0 (T.torusLoop 0) (fun _ _ _ => rfl) 1 0 0 1) (p : ℤ) (q : ℤ)
  obtain ⟨ψ, hψj, hψc⟩ := Alexander.exists_cableHom hP hm
  have := PresentedGroup.isFreeGroup_commutator_zpowRelator hp' hq'
  -- the loop of the surface in the shell
  obtain ⟨x, hx, hx01, k, hk, hwind⟩ := h.exists_loop_seifertSurface hq' hF
  have hxC : ∀ s, T 0 (x s) ∉ C.carrier := fun s hy => by
    obtain ⟨i, u, hu⟩ := Set.mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    rw [h u] at hu
    have h1 := (hx s).1
    have e : _ = (x s).2 := (T.injective hu).2.1
    rw [← e, Complex.norm_exp_ofReal_mul_I] at h1
    exact lt_irrefl _ h1
  have hloop : T 0 (x 1) = T 0 (x 0) :=
    T.apply_eq_iff.2 ⟨rfl, hx01, k, hwind⟩
  let b : ↥(F \ C.carrier) := ⟨T 0 (x 0), (hx 0).2, hxC 0⟩
  let l : Path b b :=
    { toFun := fun s => ⟨T 0 (x s), (hx s).2, hxC s⟩
      continuous_toFun := ((T.continuous 0).comp x.continuous).subtype_mk _
      source' := rfl
      target' := Subtype.ext hloop }
  let jF : C(↥(F \ C.carrier), ↥C.complement) :=
    ⟨fun z => ⟨z, z.2.2⟩, continuous_subtype_val.subtype_mk _⟩
  let γ : Path (jF b) (jF b) := l.map jF.continuous
  obtain ⟨δ, i, hδ⟩ := h.exists_transport_shell_eq γ x (fun s => (hx s).1) (fun _ => rfl) k hwind
  have hmap : FundamentalGroup.map jF b (fromPath (Path.Homotopic.Quotient.mk l)) =
      fromPath (Path.Homotopic.Quotient.mk γ) := rfl
  have hmem : j (T.meridianClass 0 ^ i * T.parallelClass 0 ^ k) ∈ commutator _ := by
    rw [← hδ, ← hmap, MulEquiv.mem_commutator_iff]
    exact (hF.of_map_mem_commutator_commutator hg hC hne jF (fun _ => rfl) _).1
  -- it does not turn around the core
  have hi : i = 0 := by
    rw [← Alexander.ker_cableHom hψj hψc hP hμ hker hm hpq', MonoidHom.mem_ker,
      MonoidHom.comp_apply, Alexander.torusGroupHom_cableHom_apply hψj, ofAdd_eq_one] at hmem
    have hdeg : (φ (T.meridianClass 0 ^ i * T.parallelClass 0 ^ k)).toAdd = i := by
      rw [map_mul, map_zpow, map_zpow, hμ, hl, one_zpow, mul_one, ← Int.ofAdd_mul, one_mul,
        toAdd_ofAdd]
    rw [hdeg] at hmem
    exact (mul_eq_zero.1 hmem).resolve_left hq'
  rw [hi, zpow_zero, one_mul] at hδ
  -- so it is trivial in the group of the cable
  obtain ⟨cl, hcl⟩ := FundamentalGroup.exists_circleMap l
  have hrep : FundamentalGroup.RepresentsLoop (j (T.parallelClass 0 ^ k)) (jF.comp cl) := by
    rw [← hδ, FundamentalGroup.representsLoop_mulEquivOfPath_iff, ← hmap]
    exact (FundamentalGroup.representsLoop_fromPath l cl hcl).map jF
  have hone : j (T.parallelClass 0 ^ k) = 1 := by
    refine (hF.eq_one_of_coeff_ne_zero hg hC hne jF (fun _ => rfl) ψ
      (Alexander.exists_zpow_mem_commutator_commutator_of_cableHom hψj hψc hP hφ hμ hker hm hm0
        hpq' hq' (isOrderB_module_of_invert_eq hφ hker hK.1 hK.2.1) isUnit_one) cl hrep ?_).1
    rw [hψj, map_zpow, hl, one_zpow, toAdd_one, zpow_zero]
  refine T.isotopicB_unknot_toSphere_of_parallelClass_zpow_eq_one hk
    (hP.injective (fun hfin => hp' ?_) hq' (hone.trans (map_one j).symm))
  have h1 := MonoidHom.isOfFinOrder φ hfin
  rw [hm] at h1
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.1 h1
  rw [← ofAdd_nsmul, ofAdd_eq_one, smul_eq_zero] at hpow
  exact hpow.resolve_left hn.ne'

end Knot
