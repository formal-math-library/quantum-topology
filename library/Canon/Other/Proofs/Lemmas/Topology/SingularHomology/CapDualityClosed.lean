import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapDualityIso
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.CapPairing

/-!
# Duality by capping with a cycle

When capping with a cycle of a compact Hausdorff space is acyclic on the whole space, a cocycle
whose cap product with the cycle bounds is a coboundary, and every cycle is homologous to the cap
product of the cycle with a cocycle. The duality is stated on the space itself rather than on its
whole subset, and with the cycle in place of its late subdivisions.

## Main results

* `Canon.EdgeTwist.exists_coboundary_eq_of_cap_eq_boundary`
* `Canon.EdgeTwist.exists_cap_sub_eq_boundary`
-/

noncomputable section

open Finsupp Set Filter

namespace Canon.EdgeTwist

variable {X : Type} [TopologicalSpace X] {R : Type} [CommRing R] {n k j : ℕ}

/-- The points of a space as points of the whole subset. -/
private def toWhole (X : Type) [TopologicalSpace X] : C(X, (univ : Set X)) :=
  ⟨fun x ↦ ⟨x, trivial⟩, by fun_prop⟩

/-- The points of the whole subset as points of the space. -/
private def ofWhole (X : Type) [TopologicalSpace X] : C((univ : Set X), X) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- A chain sent to the whole subset and back is itself. -/
private lemma push_ofWhole_toWhole (c : TwistedChains X R n) :
    pushTwisted R (ofWhole X) n (pushTwisted R (toWhole X) n c) = c := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a => simp only [pushTwisted_single]; rfl

/-- Capping the part in the whole subset is capping on the space. -/
private lemma cap_restrictChain_univ (h : k + j = n) (φ : SingularSimplex X k → R)
    (c : TwistedChains X R n) :
    (EdgeTwist.trivial (univ : Set X) R).cap h (fun σ ↦ φ ((ofWhole X).comp σ))
        (restrictChain R univ n c) =
      pushTwisted R (toWhole X) j ((EdgeTwist.trivial X R).cap h φ c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add a b ha hb => simp only [map_add, ha, hb]
  | single σ a =>
    rw [show σ = inclSimplex univ ((toWhole X).comp σ) from rfl, restrictChain_incl,
      ← smul_single_one _ a, ← smul_single_one (inclSimplex univ _) a]
    simp only [map_smul, cap_single, realize_single, one_zsmul, pushTwisted_single]
    rfl

/-- Capping with a cocycle carries boundaries to boundaries. -/
private lemma cap_boundary_mem_range {N : ℕ} (h : k + j = N) {φ : SingularSimplex X k → R}
    (hφ : (EdgeTwist.trivial X R).coboundary k φ = 0) (w : TwistedChains X R (N + 1)) :
    (EdgeTwist.trivial X R).cap h φ ((EdgeTwist.trivial X R).boundary N w) ∈
      LinearMap.range ((EdgeTwist.trivial X R).boundary j) := by
  subst h
  refine ⟨(-1 : R) ^ k • (EdgeTwist.trivial X R).cap
    (show k + (j + 1) = k + j + 1 by omega) φ w, ?_⟩
  rw [map_smul, boundary_cap, trivial_inv, hφ, map_zero, LinearMap.zero_apply, sub_zero, smul_smul,
    ← mul_pow, neg_one_mul, neg_neg, one_pow, one_smul]

/-- Capping a cycle and capping a subdivision of it differ by a boundary. -/
private lemma cap_sub_subdivisions_mem_range (h : k + j = n + 1) {φ : SingularSimplex X k → R}
    (hφ : (EdgeTwist.trivial X R).coboundary k φ = 0) {μ : TwistedChains X R (n + 1)}
    (hμ : (EdgeTwist.trivial X R).boundary n μ = 0) (r : ℕ) :
    (EdgeTwist.trivial X R).cap h φ μ - (EdgeTwist.trivial X R).cap h φ (subdivisions μ r) ∈
      LinearMap.range ((EdgeTwist.trivial X R).boundary j) := by
  have e := (EdgeTwist.trivial X R).boundary_iterateHomotopy r μ
  rw [hμ, map_zero, add_zero] at e
  rw [← map_sub, subdivisions, ← e]
  exact cap_boundary_mem_range h hφ _

variable [T2Space X] [CompactSpace X] {B : Set X} {μ : TwistedChains X R (n + 1)}
  (hμ0 : (EdgeTwist.trivial X R).boundary n μ = 0)
  {hμ : (EdgeTwist.trivial X R).boundary n μ ∈ twistedWithin R B n}
  (hac : ((EdgeTwist.trivial (univ : Set X) R).capTheory μ isOpen_univ hμ).IsAcyclicOn univ)

include hμ0 hac in
/-- Injectivity of duality: a cocycle whose cap product with the cycle bounds is a coboundary. -/
theorem exists_coboundary_eq_of_cap_eq_boundary (h : k + 1 + j = n + 1)
    {φ : SingularSimplex X (k + 1) → R} (hφ : (EdgeTwist.trivial X R).coboundary (k + 1) φ = 0)
    (hb : (EdgeTwist.trivial X R).cap h φ μ ∈
      LinearMap.range ((EdgeTwist.trivial X R).boundary j)) :
    ∃ g, (EdgeTwist.trivial X R).coboundary k g = φ := by
  set θ := EdgeTwist.trivial (univ : Set X) R
  let φ' : SingularSimplex (univ : Set X) (k + 1) → R := fun σ ↦ φ ((ofWhole X).comp σ)
  have hφ' : φ' ∈ θ.supportedCocycles (k + 1) :=
    ⟨by rw [compl_univ, locallyZero_empty]; trivial, LinearMap.mem_ker.2 (by
      rw [trivial_inv]
      exact funext fun σ ↦ (coboundary_trivial_comp (ofWhole X) φ σ).trans (congrFun hφ _))⟩
  have hzero : θ.capCocycle isOpen_univ hμ h ⟨φ', hφ'⟩ = 0 := by
    refine (θ.capCocycle_spec isOpen_univ hμ h _).unique θ ?_
    filter_upwards [θ.capCocycle_spec isOpen_univ hμ h ⟨φ', hφ'⟩] with r ⟨hr, _⟩
    refine ⟨hr, relClass_eq_zero.2 ?_⟩
    obtain ⟨w, hw⟩ := sub_mem hb (cap_sub_subdivisions_mem_range h hφ hμ0 r)
    rw [sub_sub_cancel] at hw
    refine ⟨pushTwisted R (toWhole X) (j + 1) w, twistedWithin_univ (R := R).ge trivial, ?_⟩
    have e : θ.cap h φ' (restrictChain R univ (n + 1) (subdivisions μ r)) =
        θ.boundary j (pushTwisted R (toWhole X) (j + 1) w) := by
      rw [cap_restrictChain_univ h φ, ← hw]
      exact (θ.boundary_pushTwisted (toWhole X) w)
    show θ.cap h φ' (restrictChain R univ (n + 1) (subdivisions μ r)) - _ ∈ _
    rw [e, sub_self]
    exact zero_mem _
  have h0 : (Submodule.Quotient.mk (⟨φ', hφ'⟩ : θ.supportedCocycles (k + 1)) :
      θ.SupportedCohomology (k + 1)) = 0 :=
    (θ.capHomology_bijective isOpen_univ hμ hac h).1 (hzero.trans (map_zero _).symm)
  obtain ⟨ψ, -, hψ⟩ := (Submodule.Quotient.mk_eq_zero _).1 h0
  rw [trivial_inv] at hψ
  exact ⟨fun σ ↦ ψ ((toWhole X).comp σ), funext fun σ ↦
    (coboundary_trivial_comp (toWhole X) ψ σ).trans (congrFun hψ _)⟩

include hμ0 hac in
/-- Surjectivity of duality: every cycle is homologous to a cap product of the cycle. -/
theorem exists_cap_sub_eq_boundary (h : k + (j + 1) = n + 1) (hB : B = ∅)
    {z : TwistedChains X R (j + 1)} (hz : (EdgeTwist.trivial X R).boundary j z = 0) :
    ∃ φ : SingularSimplex X k → R, (EdgeTwist.trivial X R).coboundary k φ = 0 ∧
      (EdgeTwist.trivial X R).cap h φ μ - z ∈
        LinearMap.range ((EdgeTwist.trivial X R).boundary (j + 1)) := by
  subst hB
  set θ := EdgeTwist.trivial (univ : Set X) R
  have hz' : θ.boundary j (pushTwisted R (toWhole X) (j + 1) z) = 0 := by
    rw [← θ.boundary_pushTwisted (toWhole X) z]
    exact (congrArg _ hz).trans (map_zero _)
  obtain ⟨q, hq⟩ := (θ.capHomology_bijective isOpen_univ hμ hac h).2
    (relClass _ _ _ (j + 1) ⟨pushTwisted R (toWhole X) (j + 1) z,
      twistedWithin_univ (R := R).ge trivial, Submodule.mem_comap.2 (by
        rw [hz']; exact zero_mem _)⟩)
  obtain ⟨⟨φ', hφ'⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let φ : SingularSimplex X k → R := fun σ ↦ φ' ((toWhole X).comp σ)
  have hd' : θ.coboundary k φ' = 0 := by
    have h2 := LinearMap.mem_ker.1 hφ'.2
    rwa [trivial_inv] at h2
  have hφ : (EdgeTwist.trivial X R).coboundary k φ = 0 :=
    funext fun σ ↦ (coboundary_trivial_comp (toWhole X) φ' σ).trans (congrFun hd' _)
  obtain ⟨r, hr, hcl⟩ := (θ.capCocycle_spec isOpen_univ hμ h ⟨φ', hφ'⟩).exists
  have hq' := hcl.trans hq
  rw [← sub_eq_zero, ← map_sub, relClass_eq_zero] at hq'
  obtain ⟨w, -, hw⟩ := hq'
  simp only [preimage_empty, twistedWithin_empty, Submodule.mem_bot, sub_eq_zero] at hw
  have e := congrArg (pushTwisted R (ofWhole X) (j + 1)) hw
  simp only [Submodule.coe_sub, map_sub] at e
  rw [show φ' = fun σ ↦ φ ((ofWhole X).comp σ) from rfl, cap_restrictChain_univ h φ,
    push_ofWhole_toWhole, push_ofWhole_toWhole] at e
  refine ⟨φ, hφ, ?_⟩
  have hmem : (EdgeTwist.trivial X R).cap h φ (subdivisions μ r) - z ∈
      LinearMap.range ((EdgeTwist.trivial X R).boundary (j + 1)) :=
    ⟨pushTwisted R (ofWhole X) (j + 1 + 1) w, e.trans
      ((EdgeTwist.trivial X R).boundary_pushTwisted (ofWhole X) w) |>.symm⟩
  simpa using add_mem (cap_sub_subdivisions_mem_range h hφ hμ0 r) hmem

end Canon.EdgeTwist

end
